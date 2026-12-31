import PaperL3.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Acyclic move programs and cycle cancellation

Proves that every legal pebbling execution admits an acyclic integer move
program with the same signed balance, bounded pointwise by the original move
multiplicities, and realizable in topological order.
-/

namespace PaperL3.Acyclic

open PaperL3

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Directed support predicate of a move-multiplicity table. -/
def Arc (f : V → V → ℕ) (u v : V) : Prop := 0 < f u v

/-- Total incoming move multiplicity at vertex `v`. -/
def incoming (f : V → V → ℕ) (v : V) : ℕ := ∑ u, f u v

/-- Total outgoing move multiplicity from vertex `u`. -/
def outgoing (f : V → V → ℕ) (u : V) : ℕ := ∑ v, f u v

/-- Acyclicity of the positive-multiplicity directed support. -/
def Acyclic (f : V → V → ℕ) : Prop := ∀ v, ¬ Relation.TransGen (Arc f) v v

/-- Signed pebbling balance condition `C(v) + incoming(v) ≥ 2 * outgoing(v) + d(v)`. -/
def Balance (f : V → V → ℕ) (C d : Config V) : Prop :=
  ∀ v, (C v : ℤ) + (incoming f v : ℤ) ≥ 2 * (outgoing f v : ℤ) + (d v : ℤ)

/-- Edge multiplicity table extracted from an ordered move list. -/
def traceMultiplicity (moves : List (V × V)) (u v : V) : ℕ :=
  moves.count (u, v)

/-- Total number of moves in a multiplicity table. -/
def totalMultiplicity (f : V → V → ℕ) : ℕ := ∑ u, ∑ v, f u v

/-- Pointwise subtraction of two multiplicity tables. -/
def removeMultiplicity (f g : V → V → ℕ) : V → V → ℕ :=
  fun u v => f u v - g u v

omit [Fintype V] in
theorem traceMultiplicity_nil (u v : V) : traceMultiplicity ([] : List (V × V)) u v = 0 := rfl

omit [Fintype V] in
theorem traceMultiplicity_cons (a b u v : V) (ms : List (V × V)) :
    traceMultiplicity ((a, b) :: ms) u v =
      (if a = u ∧ b = v then 1 else 0) + traceMultiplicity ms u v := by
  simp only [traceMultiplicity, List.count_cons, beq_iff_eq, Prod.mk.injEq]
  by_cases h : a = u ∧ b = v
  · rcases h with ⟨rfl, rfl⟩; simp [Nat.add_comm]
  · simp [h]

theorem incoming_trace_cons (a b v : V) (ms : List (V × V)) :
    incoming (traceMultiplicity ((a, b) :: ms)) v =
      (if b = v then 1 else 0) + incoming (traceMultiplicity ms) v := by
  unfold incoming
  simp_rw [traceMultiplicity_cons]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hbv : b = v
  · subst hbv; simp [Finset.sum_ite_eq]
  · simp [hbv]

theorem outgoing_trace_cons (a b u : V) (ms : List (V × V)) :
    outgoing (traceMultiplicity ((a, b) :: ms)) u =
      (if a = u then 1 else 0) + outgoing (traceMultiplicity ms) u := by
  unfold outgoing
  simp_rw [traceMultiplicity_cons]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hau : a = u
  · subst hau; simp [Finset.sum_ite_eq]
  · simp [hau]

omit [Fintype V] in
theorem moveTrace_mem_adj {G : SimpleGraph V} {C D : Config V} {moves : List (V × V)}
    (htrace : MoveTrace G C moves D) {u v : V} (hmem : (u, v) ∈ moves) : G.Adj u v := by
  induction htrace with
  | nil _ => simp at hmem
  | cons adj _ _ ih =>
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; exact adj
    · exact ih htail

theorem moveTrace_countProgram_balance {G : SimpleGraph V} {C D d : Config V}
    {moves : List (V × V)} (htrace : MoveTrace G C moves D) (hfinal : ∀ v, d v ≤ D v) :
    Balance (traceMultiplicity moves) C d := by
  induction htrace with
  | nil C =>
    intro v
    have hv := hfinal v
    simp [incoming, outgoing, traceMultiplicity_nil]
    omega
  | @cons C E u v ms adj stock _ ih =>
    have htail := ih hfinal
    have hne : u ≠ v := G.ne_of_adj adj
    intro w
    have hw := htail w
    rw [incoming_trace_cons, outgoing_trace_cons]
    by_cases hwu : w = u
    · subst w
      have hsrc := stepUpdate_source C u v
      have hvu : v ≠ u := Ne.symm hne
      simp only [hsrc, hvu, ite_true, ite_false] at hw ⊢
      omega
    · by_cases hwv : w = v
      · subst w
        have hdst := stepUpdate_target C hne
        simp only [hdst, hne, ite_true, ite_false] at hw ⊢
        omega
      · have hoth := stepUpdate_other C hwu hwv
        simp only [hoth, Ne.symm hwu, Ne.symm hwv, ite_false] at hw ⊢
        omega

/-! ### Cycle extraction and cancellation via minimal cyclic indexings -/

private def CyclicArc (R : V → V → Prop) (n : ℕ) (hn : 0 < n) (vs : Fin n → V) : Prop :=
  ∀ i : Fin n, R (vs i) (vs ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)

private inductive NonemptyChain (R : V → V → Prop) : V → V → List V → Prop where
  | single {a b : V} (h : R a b) : NonemptyChain R a b [a]
  | cons {a b c : V} {rest : List V} (h : R a b) (tail : NonemptyChain R b c rest) :
      NonemptyChain R a c (a :: rest)

omit [Fintype V] [DecidableEq V] in
private theorem chain_snoc {R : V → V → Prop} {a x y : V} {l : List V}
    (hl : NonemptyChain R a x l) (hxy : R x y) :
    ∃ l' : List V, NonemptyChain R a y l' := by
  induction hl with
  | single hpq => exact ⟨[_, _], NonemptyChain.cons hpq (NonemptyChain.single hxy)⟩
  | cons hpq _ ih =>
    obtain ⟨l', hl'⟩ := ih hxy
    exact ⟨_ :: l', NonemptyChain.cons hpq hl'⟩

omit [Fintype V] [DecidableEq V] in
private theorem transGen_to_chain {R : V → V → Prop} {a b : V}
    (h : Relation.TransGen R a b) : ∃ l : List V, NonemptyChain R a b l := by
  induction h with
  | single hab => exact ⟨[a], NonemptyChain.single hab⟩
  | tail _ hxy ih =>
    obtain ⟨l, hl⟩ := ih
    exact chain_snoc hl hxy

omit [Fintype V] [DecidableEq V] in
private theorem chain_length_pos {R : V → V → Prop} {a b : V} {l : List V}
    (h : NonemptyChain R a b l) : 0 < l.length := by
  cases h <;> simp

omit [Fintype V] [DecidableEq V] in
private theorem chain_head {R : V → V → Prop} {a b : V} {l : List V}
    (h : NonemptyChain R a b l) : l[0]'(chain_length_pos h) = a := by
  cases h <;> rfl

omit [Fintype V] [DecidableEq V] in
private theorem chain_step {R : V → V → Prop} {a b : V} {l : List V}
    (h : NonemptyChain R a b l) (i : ℕ) (hi : i < l.length) :
    R l[i] (if h' : i + 1 < l.length then l[i + 1] else b) := by
  induction h generalizing i with
  | single hab =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using hab
  | @cons p q s rest hpq tail ih =>
    cases i with
    | zero =>
      have hpos : 0 < rest.length := chain_length_pos tail
      simp only [List.length_cons, Nat.zero_add, List.getElem_cons_zero]
      rw [dite_eq_left (by omega)]
      simpa [chain_head tail] using hpq
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      have ihk := ih k hk
      simp only [List.length_cons, List.getElem_cons_succ]
      by_cases h' : k + 1 < rest.length
      · simp only [show k + 1 + 1 < rest.length + 1 by omega, dite_true]
        simp only [h', dite_true] at ihk
        exact ihk
      · simp only [show ¬ (k + 1 + 1 < rest.length + 1) by omega, dite_false]
        simp only [h', dite_false] at ihk
        exact ihk

private theorem exists_simple_cyclic_arc {R : V → V → Prop}
    (hcyc : ∃ v : V, Relation.TransGen R v v) :
    ∃ (n : ℕ) (hn : 0 < n) (vs : Fin n → V), Function.Injective vs ∧ CyclicArc R n hn vs := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : 0 < n, ∃ vs : Fin n → V, CyclicArc R n hn vs := by
    obtain ⟨a, ha⟩ := hcyc
    obtain ⟨l, hl⟩ := transGen_to_chain ha
    have hpos : 0 < l.length := chain_length_pos hl
    refine ⟨l.length, hpos, fun i => l[i.val], ?_⟩
    intro i
    have hst := chain_step hl i.val i.isLt
    by_cases hlt : i.val + 1 < l.length
    · simp only [hlt, dite_true] at hst
      have hmod : (i.val + 1) % l.length = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using hst
    · simp only [hlt, dite_false] at hst
      have hmod : (i.val + 1) % l.length = 0 := by
        have : i.val + 1 = l.length := by omega
        rw [this, Nat.mod_self]
      simpa [hmod, chain_head hl] using hst
  let m := Nat.find hex
  obtain ⟨hm_pos, vs, hvs⟩ := Nat.find_spec hex
  refine ⟨m, hm_pos, vs, ?_, hvs⟩
  intro i j hij
  by_contra hne
  have hlt_or_gt : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  suffices hcut : ∀ (a b : Fin m), a.val < b.val → vs a = vs b → False by
    rcases hlt_or_gt with h1 | h2
    · exact hcut i j h1 hij
    · exact hcut j i h2 hij.symm
  intro a b hab heq
  let d := b.val - a.val
  have hd_pos : 0 < d := by omega
  have hd_lt : d < m := by omega
  let ws : Fin d → V := fun k => vs ⟨a.val + k.val, by omega⟩
  have hws : CyclicArc R d hd_pos ws := by
    intro k
    have hk := hvs ⟨a.val + k.val, by omega⟩
    by_cases hlast : k.val + 1 < d
    · have hmod_lt : (k.val + 1) % d < d := Nat.mod_lt _ hd_pos
      have heq_rhs : (⟨a.val + (k.val + 1) % d, by omega⟩ : Fin m) =
          ⟨(a.val + k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ :=
        Fin.ext (by
          dsimp
          rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (show a.val + k.val + 1 < m by omega)]
          omega)
      change R (vs ⟨a.val + k.val, _⟩) (vs ⟨a.val + (k.val + 1) % d, _⟩)
      rw [heq_rhs]
      exact hk
    · have heqk : k.val + 1 = d := by omega
      have hmod0 : (k.val + 1) % d = 0 := by rw [heqk, Nat.mod_self]
      have h1 : (⟨a.val + (k.val + 1) % d, by omega⟩ : Fin m) = a :=
        Fin.ext (by dsimp; rw [hmod0]; omega)
      have h2 : (⟨(a.val + k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = b :=
        Fin.ext (by
          dsimp
          rw [show a.val + k.val + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt])
      change R (vs ⟨a.val + k.val, _⟩) (vs ⟨a.val + (k.val + 1) % d, _⟩)
      rw [h1, heq]
      rw [show vs b = vs ⟨(a.val + k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ from congrArg vs h2.symm]
      exact hk
  exact Nat.find_min hex hd_lt ⟨hd_pos, ws, hws⟩

omit [DecidableEq V] in
private theorem sum_sub_of_le (f g : V → ℕ) (h : ∀ x, g x ≤ f x) :
    (∑ x, (f x - g x)) = (∑ x, f x) - (∑ x, g x) := by
  have hsum : (∑ x, (f x - g x)) + (∑ x, g x) = ∑ x, f x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (h x)
  omega

/-- Every feasible finite integer move program contains an acyclic subprogram
with the same signed balance and pointwise bounded multiplicities. -/
theorem exists_acyclic_subprogram (f : V → V → ℕ) (C d : Config V)
    (hbal : Balance f C d) :
    ∃ g : V → V → ℕ, (∀ u v, g u v ≤ f u v) ∧ Acyclic g ∧ Balance g C d := by
  suffices h : ∀ n, ∀ f : V → V → ℕ, totalMultiplicity f = n → Balance f C d →
      ∃ g : V → V → ℕ, (∀ u v, g u v ≤ f u v) ∧ Acyclic g ∧ Balance g C d
    from h (totalMultiplicity f) f rfl hbal
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f htotal hbal
    by_cases hacyc : Acyclic f
    · exact ⟨f, fun _ _ => Nat.le_refl _, hacyc, hbal⟩
    · have hcyc : ∃ v : V, Relation.TransGen (Arc f) v v := by
        simpa [Acyclic] using hacyc
      obtain ⟨m, hm, vs, hinj, hvs⟩ := exists_simple_cyclic_arc hcyc
      let next : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
      have hnext_inj : Function.Injective next := by
        intro i j hij
        have hval : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
        by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; exact Fin.ext (by omega)
        · have hjm : j.val + 1 = m := by omega
          rw [Nat.mod_eq_of_lt hi, hjm, Nat.mod_self] at hval; omega
        · have him : i.val + 1 = m := by omega
          rw [him, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
        · exact Fin.ext (by omega)
      have hnext_surj : Function.Surjective next := Finite.surjective_of_injective hnext_inj
      let c : V → V → ℕ := fun u v =>
        if ∃ i : Fin m, vs i = u ∧ vs (next i) = v then 1 else 0
      have hcle : ∀ u v, c u v ≤ f u v := by
        intro u v
        dsimp [c]
        split_ifs with h
        · obtain ⟨i, rfl, rfl⟩ := h
          exact hvs i
        · exact Nat.zero_le _
      have hout_c : ∀ u, outgoing c u = if ∃ i : Fin m, vs i = u then 1 else 0 := by
        intro u
        unfold outgoing
        by_cases hu : ∃ i : Fin m, vs i = u
        · simp only [hu, ite_true]
          obtain ⟨i, rfl⟩ := hu
          rw [Finset.sum_eq_single (vs (next i))]
          · dsimp [c]; simp [show ∃ j : Fin m, vs j = vs i ∧ vs (next j) = vs (next i) from ⟨i, rfl, rfl⟩]
          · intro v _ hv
            dsimp [c]
            have hnot : ¬ ∃ j : Fin m, vs j = vs i ∧ vs (next j) = v := by
              rintro ⟨j, hj1, hj2⟩
              have hji : j = i := hinj hj1
              subst hji; exact hv hj2.symm
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hu, ite_false]
          apply Finset.sum_eq_zero
          intro v _
          dsimp [c]
          have hnot : ¬ ∃ j : Fin m, vs j = u ∧ vs (next j) = v := fun ⟨j, hj1, _⟩ => hu ⟨j, hj1⟩
          simp [hnot]
      have hin_c : ∀ v, incoming c v = if ∃ i : Fin m, vs i = v then 1 else 0 := by
        intro v
        unfold incoming
        by_cases hv : ∃ i : Fin m, vs i = v
        · simp only [hv, ite_true]
          obtain ⟨k, rfl⟩ := hv
          obtain ⟨i, hi⟩ := hnext_surj k
          subst hi
          rw [Finset.sum_eq_single (vs i)]
          · dsimp [c]; simp [show ∃ j : Fin m, vs j = vs i ∧ vs (next j) = vs (next i) from ⟨i, rfl, rfl⟩]
          · intro u _ hu
            dsimp [c]
            have hnot : ¬ ∃ j : Fin m, vs j = u ∧ vs (next j) = vs (next i) := by
              rintro ⟨j, hj1, hj2⟩
              have hji : j = i := hnext_inj (hinj hj2)
              subst hji; exact hu hj1.symm
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hv, ite_false]
          apply Finset.sum_eq_zero
          intro u _
          dsimp [c]
          have hnot : ¬ ∃ j : Fin m, vs j = u ∧ vs (next j) = v := fun ⟨j, _, hj2⟩ => hv ⟨next j, hj2⟩
          simp [hnot]
      let f' := removeMultiplicity f c
      have hf'_le : ∀ u v, f' u v ≤ f u v := fun u v => Nat.sub_le _ _
      have hbal' : Balance f' C d := by
        intro v
        have hb := hbal v
        have hi : incoming f' v = incoming f v - incoming c v :=
          sum_sub_of_le (fun u => f u v) (fun u => c u v) (fun u => hcle u v)
        have ho : outgoing f' v = outgoing f v - outgoing c v :=
          sum_sub_of_le (fun w => f v w) (fun w => c v w) (fun w => hcle v w)
        have hile : incoming c v ≤ incoming f v := Finset.sum_le_sum fun u _ => hcle u v
        have hole : outgoing c v ≤ outgoing f v := Finset.sum_le_sum fun w _ => hcle v w
        have hceq : incoming c v = outgoing c v := by rw [hin_c, hout_c]
        omega
      have htot_eq : totalMultiplicity f' + totalMultiplicity c = totalMultiplicity f := by
        unfold totalMultiplicity f' removeMultiplicity
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hcle u v)
      have hc_pos : 0 < totalMultiplicity c := by
        let i0 : Fin m := ⟨0, hm⟩
        have h0 : c (vs i0) (vs (next i0)) = 1 := by
          dsimp [c]; simp [show ∃ j : Fin m, vs j = vs i0 ∧ vs (next j) = vs (next i0) from ⟨i0, rfl, rfl⟩]
        have h1 : c (vs i0) (vs (next i0)) ≤ ∑ v, c (vs i0) v :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have h2 : (∑ v, c (vs i0) v) ≤ totalMultiplicity c :=
          Finset.single_le_sum (f := fun x => ∑ v, c x v)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (vs i0))
        omega
      have hdrop : totalMultiplicity f' < n := by omega
      obtain ⟨g, hgf', hacyc_g, hbal_g⟩ := ih (totalMultiplicity f') hdrop f' rfl hbal'
      exact ⟨g, fun u v => Nat.le_trans (hgf' u v) (hf'_le u v), hacyc_g, hbal_g⟩

/-! ### Topological execution of an acyclic program -/

omit [Fintype V] in
private theorem execute_outgoing_batch {G : SimpleGraph V} (u : V)
    (s : Finset V) (f : V → V → ℕ) (C : Config V)
    (hu : u ∉ s) (hedge : ∀ v ∈ s, 0 < f u v → G.Adj u v)
    (hstock : 2 * (∑ v ∈ s, f u v) ≤ C u) :
    ∃ D moves, MoveTrace G C moves D ∧
      D u = C u - 2 * (∑ v ∈ s, f u v) ∧
      (∀ w, w ≠ u → D w = C w + (if w ∈ s then f u w else 0)) ∧
      (∀ a v, moves.count (a, v) =
        if a = u then (if v ∈ s then f u v else 0) else 0) := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨C, [], MoveTrace.nil C, by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  | @insert x s hxs ih =>
    have hxsU : u ∉ s := fun h => hu (Finset.mem_insert_of_mem h)
    let k := f u x
    have hsum : (∑ v ∈ insert x s, f u v) = k + ∑ v ∈ s, f u v :=
      Finset.sum_insert hxs
    have hfirst : ∃ D moves, MoveTrace G C moves D ∧
        D u = C u - 2 * k ∧ D x = C x + k ∧
        (∀ w, w ≠ u → w ≠ x → D w = C w) ∧
        (∀ a v, moves.count (a, v) =
          if a = u then (if v = x then k else 0) else 0) := by
      by_cases hk : k = 0
      · exact ⟨C, [], MoveTrace.nil C, by simp [hk], by simp [hk],
          fun _ _ _ => rfl, fun _ _ => by simp [hk]⟩
      · have hadj : G.Adj u x := hedge x (Finset.mem_insert_self x s) (Nat.pos_of_ne_zero hk)
        have htr : ∀ (m : ℕ) (C0 : Config V), 2 * m ≤ C0 u →
            ∃ D, MoveTrace G C0 (List.replicate m (u, x)) D ∧
              D u = C0 u - 2 * m ∧ D x = C0 x + m ∧
              ∀ w, w ≠ u → w ≠ x → D w = C0 w := by
          intro m
          induction m with
          | zero => intro C0 _; exact ⟨C0, MoveTrace.nil C0, by simp, by simp, fun _ _ _ => rfl⟩
          | succ m ihm =>
            intro C0 hm
            let C1 := stepUpdate C0 u x
            have h1 : 2 * m ≤ C1 u := by simp [C1, stepUpdate_source]; omega
            obtain ⟨D, htail, huD, hxD, hothD⟩ := ihm C1 h1
            refine ⟨D, ?_, ?_, ?_, ?_⟩
            · simpa [List.replicate_succ] using MoveTrace.cons hadj (by omega) htail
            · rw [huD]; simp [C1, stepUpdate_source]; omega
            · rw [hxD]; simp [C1, stepUpdate_target C0 (G.ne_of_adj hadj)]; omega
            · intro w hwu hwx; rw [hothD w hwu hwx]; simp [C1, stepUpdate_other C0 hwu hwx]
        obtain ⟨D, htrace, huD, hxD, hothD⟩ := htr k C (by rw [hsum] at hstock; omega)
        refine ⟨D, List.replicate k (u, x), htrace, huD, hxD, hothD, ?_⟩
        intro a v
        rw [List.count_replicate]
        by_cases ha : a = u <;> by_cases hv : v = x
        · subst ha hv; simp
        · subst ha; simp [hv, Ne.symm hv]
        · subst hv; simp [ha, Ne.symm ha]
        · simp [ha, Ne.symm ha]
    obtain ⟨C1, m1, ht1, hu1, hx1, hoth1, hc1⟩ := hfirst
    have hrestStock : 2 * (∑ v ∈ s, f u v) ≤ C1 u := by
      rw [hu1]; rw [hsum] at hstock; omega
    obtain ⟨D, m2, ht2, huD, hothD, hc2⟩ := ih C1 hxsU
      (fun v hv hp => hedge v (Finset.mem_insert_of_mem hv) hp) hrestStock
    refine ⟨D, m1 ++ m2, MoveTrace.append ht1 ht2, ?_, ?_, ?_⟩
    · rw [huD, hu1, hsum]; omega
    · intro w hwu
      rw [hothD w hwu]
      by_cases hwx : w = x
      · subst w; simp [hxs, hx1, k]
      · simp [hwx, hoth1 w hwu hwx]
    · intro a v
      rw [List.count_append, hc1 a v, hc2 a v]
      by_cases hau : a = u <;> by_cases hvx : v = x <;> simp [hau, hvx, hxs, k]

private noncomputable def predecessors (f : V → V → ℕ) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => Relation.TransGen (Arc f) u v

private noncomputable def ancestryRank (f : V → V → ℕ) (v : V) : ℕ :=
  (predecessors f v).card

omit [DecidableEq V] in
private theorem ancestryRank_strict {f : V → V → ℕ} (hacyc : Acyclic f) {u v : V}
    (huv : Arc f u v) : ancestryRank f u < ancestryRank f v := by
  classical
  have hsub : predecessors f u ⊆ predecessors f v := by
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.tail huv⟩
  have huvMem : u ∈ predecessors f v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huv⟩
  have huNot : u ∉ predecessors f u :=
    fun hx => hacyc u (Finset.mem_filter.mp hx).2
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => huNot (h ▸ huvMem)⟩)

private theorem execute_acyclic_aux {G : SimpleGraph V} (f : V → V → ℕ)
    (C d : Config V) (hacyc : Acyclic f) (hloop : ∀ v, f v v = 0)
    (hedge : ∀ u v, 0 < f u v → G.Adj u v) (hbal : Balance f C d) :
    ∀ (k : ℕ) (P todo : Finset V) (cur : Config V),
      todo.card = k →
      P ∪ todo = Finset.univ →
      Disjoint P todo →
      (∀ u ∈ todo, ∀ v ∈ P, f u v = 0) →
      (∀ v ∈ P, d v ≤ cur v) →
      (∀ v ∈ todo, cur v = C v + ∑ u ∈ P, f u v) →
      ∃ D moves, MoveTrace G cur moves D ∧
        (∀ a v, moves.count (a, v) = if a ∈ todo then f a v else 0) ∧
        ∀ v, d v ≤ D v := by
  intro k
  induction k with
  | zero =>
    intro P todo cur hcard hcov _ _ hdone _
    have hempty : todo = ∅ := Finset.card_eq_zero.mp hcard
    subst hempty
    refine ⟨cur, [], MoveTrace.nil cur, fun _ _ => by simp, fun v => ?_⟩
    exact hdone v (by have hmem : v ∈ P ∪ ∅ := hcov.symm ▸ Finset.mem_univ v; simpa using hmem)
  | succ k ih =>
    intro P todo cur hcard hcov hdisj hfuture hdone hcur
    have hne : todo.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huTodo, hmin⟩ := Finset.exists_min_image todo (ancestryRank f) hne
    have huP : u ∉ P := fun h => (Finset.disjoint_left.mp hdisj) h huTodo
    have hno_in_todo : ∀ w ∈ todo, f w u = 0 := by
      intro w hw
      by_contra hpos
      have hlt := ancestryRank_strict hacyc (Nat.pos_of_ne_zero hpos)
      have hle := hmin w hw
      omega
    have hin : incoming f u = ∑ w ∈ P, f w u := by
      unfold incoming
      symm
      apply Finset.sum_subset (Finset.subset_univ P)
      intro w _ hwNotP
      have hw : w ∈ P ∪ todo := by rw [hcov]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hw with h | h
      · exact (hwNotP h).elim
      · exact hno_in_todo w h
    have hout : outgoing f u = ∑ v ∈ Finset.univ.erase u, f u v := by
      unfold outgoing
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), hloop u, Nat.add_zero]
    have hneed : 2 * outgoing f u + d u ≤ cur u := by
      have hb := hbal u
      have hc := hcur u huTodo
      rw [hin] at hb
      omega
    obtain ⟨after, bm, hbt, huA, hothA, hbc⟩ :=
      execute_outgoing_batch u (Finset.univ.erase u) f cur (by simp)
        (fun v _ hp => hedge u v hp) (by rw [← hout]; omega)
    have hdone' : ∀ v ∈ insert u P, d v ≤ after v := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvP
      · rw [huA, ← hout]; omega
      · have hvu : v ≠ u := fun h => huP (h ▸ hvP)
        rw [hothA v hvu, show (if v ∈ Finset.univ.erase u then f u v else 0) = f u v by
          simp [hvu], hfuture u huTodo v hvP, Nat.add_zero]
        exact hdone v hvP
    let todo' := todo.erase u
    have hcur' : ∀ v ∈ todo', after v = C v + ∑ w ∈ insert u P, f w v := by
      intro v hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      have hvT : v ∈ todo := (Finset.mem_erase.mp hv).2
      rw [hothA v hvu, show (if v ∈ Finset.univ.erase u then f u v else 0) = f u v by
        simp [hvu], hcur v hvT, Finset.sum_insert huP]
      omega
    have hcov' : insert u P ∪ todo' = Finset.univ := by
      ext v
      have := Finset.ext_iff.mp hcov v
      simp only [Finset.mem_union, Finset.mem_insert, todo', Finset.mem_erase,
        Finset.mem_univ, iff_true] at this ⊢
      by_cases hvu : v = u
      · left; left; exact hvu
      · rcases this with h | h
        · left; right; exact h
        · right; exact ⟨hvu, h⟩
    have hdisj' : Disjoint (insert u P) todo' := by
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvu : v ≠ u := (Finset.mem_erase.mp hv2).1
      have hvT : v ∈ todo := (Finset.mem_erase.mp hv2).2
      rcases Finset.mem_insert.mp hv1 with rfl | hvP
      · exact hvu rfl
      · exact (Finset.disjoint_left.mp hdisj) hvP hvT
    have hfuture' : ∀ a ∈ todo', ∀ v ∈ insert u P, f a v = 0 := by
      intro a ha v hv
      have haT : a ∈ todo := (Finset.mem_erase.mp ha).2
      rcases Finset.mem_insert.mp hv with rfl | hvP
      · exact hno_in_todo a haT
      · exact hfuture a haT v hvP
    have hcard' : todo'.card = k := by
      rw [Finset.card_erase_of_mem huTodo, hcard]; omega
    obtain ⟨D, tm, htt, htc, hfin⟩ :=
      ih (insert u P) todo' after hcard' hcov' hdisj' hfuture' hdone' hcur'
    refine ⟨D, bm ++ tm, MoveTrace.append hbt htt, ?_, hfin⟩
    intro a v
    rw [List.count_append, hbc a v, htc a v]
    by_cases hau : a = u
    · subst a
      have hnot : u ∉ todo' := Finset.notMem_erase u todo
      by_cases hvu : v = u
      · subst v; simp [hnot, hloop u]
      · simp [huTodo, hnot, hvu]
    · by_cases haT : a ∈ todo
      · have haT' : a ∈ todo' := Finset.mem_erase.mpr ⟨hau, haT⟩
        simp [hau, haT, haT']
      · have haT' : a ∉ todo' := fun h => haT (Finset.mem_erase.mp h).2
        simp [hau, haT, haT']

/-- Every acyclic edge-supported balanced move program admits an exact-multiplicity
legal execution. -/
theorem realize_acyclic_program {G : SimpleGraph V} (f : V → V → ℕ)
    (C d : Config V) (hedge : ∀ u v, 0 < f u v → G.Adj u v)
    (hacyc : Acyclic f) (hbal : Balance f C d) :
    ∃ D moves, MoveTrace G C moves D ∧
      (∀ u v, moves.count (u, v) = f u v) ∧ ∀ v, d v ≤ D v := by
  have hloop : ∀ v, f v v = 0 := fun v => by
    by_contra hne; exact G.loopless.irrefl v (hedge v v (Nat.pos_of_ne_zero hne))
  obtain ⟨D, moves, htrace, hcnt, hfin⟩ :=
    execute_acyclic_aux f C d hacyc hloop hedge hbal Finset.univ.card ∅ Finset.univ C
      rfl (by simp) (by simp) (by simp) (by simp) (fun v _ => by simp)
  exact ⟨D, moves, htrace, fun u v => by simpa using hcnt u v, hfin⟩

/-- Every legal execution yields an acyclic exact-count trace bounded pointwise
by the original move multiplicities. -/
theorem Steps.exists_acyclic_count_witness {G : SimpleGraph V} {C d : Config V}
    (h : ∃ D, Steps G C D ∧ ∀ v, d v ≤ D v) :
    ∃ f : V → V → ℕ, ∃ E moves,
      Acyclic f ∧ Balance f C d ∧ MoveTrace G C moves E ∧
        (∀ u v, moves.count (u, v) = f u v) ∧ ∀ v, d v ≤ E v := by
  obtain ⟨D, hsteps, hfin⟩ := h
  obtain ⟨orig, htrace⟩ := steps_to_moveTrace hsteps
  have hbal := moveTrace_countProgram_balance htrace hfin
  obtain ⟨f, hle, hacyc, hbalf⟩ := exists_acyclic_subprogram (traceMultiplicity orig) C d hbal
  have hedge : ∀ u v, 0 < f u v → G.Adj u v := fun u v hp =>
    moveTrace_mem_adj htrace (List.count_pos_iff.mp (lt_of_lt_of_le hp (hle u v)))
  obtain ⟨E, moves, hreal, hcnt, hwin⟩ := realize_acyclic_program f C d hedge hacyc hbalf
  exact ⟨f, E, moves, hacyc, hbalf, hreal, hcnt, hwin⟩

end PaperL3.Acyclic
