import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Core definitions, flow-balance equivalence, and finite allocation helpers
for ordinary unweighted graph pebbling over `SimpleGraph`. -/

namespace PaperY2

abbrev Config (V : Type*) := V → ℕ

def mass {V : Type*} [Fintype V] (C : Config V) : ℕ :=
  ∑ v, C v

/-- A single legal pebbling move along an edge `u ~ v` removes two pebbles
from `u` and places one pebble at `v`. -/
inductive PebblingStep {V : Type*} (G : SimpleGraph V) : Config V → Config V → Prop
  | move (u v : V) (C D : Config V)
      (hadj : G.Adj u v) (hstock : 2 ≤ C u)
      (hsource : D u = C u - 2)
      (htarget : D v = C v + 1)
      (hother : ∀ w, w ≠ u → w ≠ v → D w = C w) :
      PebblingStep G C D

/-- Reflexive-transitive closure of legal pebbling moves. -/
inductive Steps {V : Type*} (G : SimpleGraph V) : Config V → Config V → Prop
  | refl (C : Config V) : Steps G C C
  | step {C M D : Config V} : PebblingStep G C M → Steps G M D → Steps G C D

theorem Steps.trans {V : Type*} {G : SimpleGraph V} {C M D : Config V}
    (h1 : Steps G C M) (h2 : Steps G M D) : Steps G C D := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact Steps.step hs (ih h2)

theorem Steps.mono_graph {V : Type*} {G H : SimpleGraph V}
    (hle : ∀ u v, G.Adj u v → H.Adj u v) {C D : Config V}
    (h : Steps G C D) : Steps H C D := by
  induction h with
  | refl => exact Steps.refl _
  | step hs _ ih =>
    cases hs with
    | move u v _ _ hadj hstock hsource htarget hother =>
      exact Steps.step
        (PebblingStep.move u v _ _ (hle u v hadj) hstock hsource htarget hother) ih

theorem Steps.add_right {V : Type*} {G : SimpleGraph V} {C D : Config V}
    (h : Steps G C D) (R : Config V) :
    Steps G (fun v => C v + R v) (fun v => D v + R v) := by
  induction h with
  | refl => exact Steps.refl _
  | @step C0 M0 _ hs _ ih =>
    cases hs with
    | move u v _ _ hadj hstock hsource htarget hother =>
      refine Steps.step (PebblingStep.move u v _ _ hadj (by omega) ?_ ?_ ?_) ih
      · simp [hsource]; omega
      · simp [htarget]; omega
      · intro w hwu hwv; simp [hother w hwu hwv]

def transportConfig {α β : Type*} (e : α ≃ β) (C : Config α) : Config β :=
  fun v => C (e.symm v)

theorem steps_transport_equiv {α β : Type*}
    {G : SimpleGraph α} {H : SimpleGraph β} (e : α ≃ β)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    {C D : Config α} (h : Steps G C D) :
    Steps H (transportConfig e C) (transportConfig e D) := by
  induction h with
  | refl => exact Steps.refl _
  | step hs _ ih =>
    cases hs with
    | move u v _ _ adj stock source target other =>
      refine Steps.step (PebblingStep.move (e u) (e v) _ _ ((hadj u v).mp adj) ?_ ?_ ?_ ?_) ih
      · simpa [transportConfig] using stock
      · simpa [transportConfig] using source
      · simpa [transportConfig] using target
      · intro w hwu hwv
        apply other (e.symm w)
        · intro heq; apply hwu; simpa using congrArg e heq
        · intro heq; apply hwv; simpa using congrArg e heq

/-- `C` covers demand `D` on `G` if some legal sequence ends at a configuration
dominating `D` coordinatewise. -/
def Covers {V : Type*} (G : SimpleGraph V) (C D : Config V) : Prop :=
  ∃ E, Steps G C E ∧ ∀ v, D v ≤ E v

def CanReachK {V : Type*} (G : SimpleGraph V) (C : Config V) (r : V) (q : ℕ) : Prop :=
  ∃ E, Steps G C E ∧ q ≤ E r

/-- Guarded reachability asks for at least `q` pebbles at `r` while retaining
all final reserves `g` at every vertex (temporary borrowing is allowed). -/
def GuardedReach {V : Type*} (G : SimpleGraph V) (C g : Config V) (r : V) (q : ℕ) : Prop :=
  ∃ E, Steps G C E ∧ q ≤ E r ∧ ∀ v, g v ≤ E v

/-! ### Edge-supported integer-balance characterization -/

def incoming {V : Type*} [Fintype V] (f : V → V → ℕ) (v : V) : ℕ :=
  ∑ u, f u v

def outgoing {V : Type*} [Fintype V] (f : V → V → ℕ) (v : V) : ℕ :=
  ∑ w, f v w

def totalFlow {V : Type*} [Fintype V] (f : V → V → ℕ) : ℕ :=
  ∑ u, ∑ v, f u v

def Balance {V : Type*} [Fintype V] (f : V → V → ℕ) (C D : Config V) : Prop :=
  ∀ v, (D v : ℤ) + 2 * (outgoing f v : ℤ) ≤ (C v : ℤ) + (incoming f v : ℤ)

theorem sum_incoming_eq_sum_outgoing {V : Type*} [Fintype V] (f : V → V → ℕ) :
    (∑ v, incoming f v) = ∑ v, outgoing f v := by
  unfold incoming outgoing
  exact Finset.sum_comm

private theorem add_arc_outgoing {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℕ) (u v x : V) :
    outgoing (fun a b => f a b + if a = u ∧ b = v then 1 else 0) x =
      outgoing f x + if x = u then 1 else 0 := by
  unfold outgoing
  rw [Finset.sum_add_distrib]
  by_cases hxu : x = u
  · subst hxu; simp
  · simp [hxu]

private theorem add_arc_incoming {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℕ) (u v x : V) :
    incoming (fun a b => f a b + if a = u ∧ b = v then 1 else 0) x =
      incoming f x + if x = v then 1 else 0 := by
  unfold incoming
  rw [Finset.sum_add_distrib]
  by_cases hxv : x = v
  · subst hxv; simp
  · simp [hxv]

/-- Any legal pebbling execution induces an edge-supported integer move table. -/
theorem steps_imply_edgeSupported_balance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C D : Config V}
    (h : Covers G C D) :
    ∃ f : V → V → ℕ, (∀ u v, 0 < f u v → G.Adj u v) ∧ Balance f C D := by
  rcases h with ⟨E, hsteps, hdom⟩
  induction hsteps with
  | refl C0 =>
    refine ⟨fun _ _ => 0, fun _ _ hp => absurd hp (Nat.not_lt_zero _), ?_⟩
    intro v
    have := hdom v
    simp [incoming, outgoing]; omega
  | @step C0 M0 _ hs _ ih =>
    cases hs with
    | move u v _ _ hadj hstock hsource htarget hother =>
      have huv : u ≠ v := G.ne_of_adj hadj
      obtain ⟨f, hfadj, hfbal⟩ := ih hdom
      let f' : V → V → ℕ := fun a b => f a b + if a = u ∧ b = v then 1 else 0
      refine ⟨f', ?_, ?_⟩
      · intro a b hp
        by_cases hpair : a = u ∧ b = v
        · rcases hpair with ⟨rfl, rfl⟩; exact hadj
        · simp [f', hpair] at hp; exact hfadj a b hp
      · intro w
        have hb := hfbal w
        have hout := add_arc_outgoing f u v w
        have hin := add_arc_incoming f u v w
        change (D w : ℤ) + 2 * (outgoing f' w : ℤ) ≤ (C0 w : ℤ) + (incoming f' w : ℤ)
        rw [hout, hin]
        by_cases hwu : w = u
        · subst hwu
          have hwv : w ≠ v := huv
          simp [hwv] at hb ⊢
          omega
        · by_cases hwv : w = v
          · subst hwv
            simp [hwu] at hb ⊢
            omega
          · have hsame : M0 w = C0 w := hother w hwu hwv
            simp [hwu, hwv, hsame] at hb ⊢
            exact hb

/-- Given a finite simple cycle (injective vertex sequence closing back on itself),
subtracting 1 from each cycle arc preserves `Balance` (in fact improves it by +1
on the cycle) and strictly decreases `totalFlow`. -/
private theorem cancel_simple_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C D : Config V} (f : V → V → ℕ)
    (hadj : ∀ u v, 0 < f u v → G.Adj u v)
    (hbal : Balance f C D)
    {k : ℕ} (hk : 0 < k) (cyc : Fin k → V) (hinj : Function.Injective cyc)
    (harc : ∀ i : Fin k, 0 < f (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)) :
    ∃ f' : V → V → ℕ,
      (∀ u v, 0 < f' u v → G.Adj u v) ∧
      Balance f' C D ∧
      totalFlow f' < totalFlow f := by
  let next : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
  let onCyc : V → V → Prop := fun a b => ∃ i : Fin k, a = cyc i ∧ b = cyc (next i)
  let f' : V → V → ℕ := fun a b => f a b - if onCyc a b then 1 else 0
  have hle : ∀ a b, f' a b ≤ f a b := fun a b => Nat.sub_le _ _
  have hpos_of_cyc : ∀ a b, onCyc a b → 0 < f a b := by
    rintro a b ⟨i, rfl, rfl⟩
    exact harc i
  have hsub_add : ∀ a b, f' a b + (if onCyc a b then 1 else 0) = f a b := by
    intro a b
    by_cases h : onCyc a b
    · have hp := hpos_of_cyc a b h
      simp [f', h]; omega
    · simp [f', h]
  have hout_diff : ∀ v, outgoing f v = outgoing f' v + if ∃ i : Fin k, v = cyc i then 1 else 0 := by
    intro v
    have hsum : (∑ w, f' v w) + (∑ w, if onCyc v w then 1 else 0) = ∑ w, f v w := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro w _; exact hsub_add v w
    by_cases hv : ∃ i : Fin k, v = cyc i
    · rcases hv with ⟨i0, rfl⟩
      have heq : (∑ w, if onCyc (cyc i0) w then (1 : ℕ) else 0) = 1 := by
        have huniq : ∀ w, onCyc (cyc i0) w ↔ w = cyc (next i0) := by
          intro w; constructor
          · rintro ⟨i, hi, hw⟩
            have : i = i0 := hinj hi.symm
            subst this; exact hw
          · rintro rfl; exact ⟨i0, rfl, rfl⟩
        calc
          (∑ w, if onCyc (cyc i0) w then (1 : ℕ) else 0) =
              ∑ w, if w = cyc (next i0) then 1 else 0 := by
            apply Finset.sum_congr rfl; intro w _; simp [huniq w]
          _ = 1 := by simp
      unfold outgoing
      rw [← hsum, heq, ite_eq_left ⟨i0, rfl⟩]
    · have hzero : (∑ w, if onCyc v w then (1 : ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        have hnot : ¬ onCyc v w := by rintro ⟨i, hi, _⟩; exact hv ⟨i, hi⟩
        simp [hnot]
      unfold outgoing
      rw [← hsum, hzero, ite_eq_right hv]
  have hin_diff : ∀ v, incoming f v = incoming f' v + if ∃ i : Fin k, v = cyc i then 1 else 0 := by
    intro v
    have hsum : (∑ u, f' u v) + (∑ u, if onCyc u v then 1 else 0) = ∑ u, f u v := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; exact hsub_add u v
    by_cases hv : ∃ i : Fin k, v = cyc i
    · rcases hv with ⟨i0, rfl⟩
      let prev0 : Fin k := ⟨(i0.val + k - 1) % k, Nat.mod_lt _ hk⟩
      have hnext_prev : next prev0 = i0 := by
        apply Fin.ext
        dsimp [next, prev0]
        have hi0 : i0.val < k := i0.isLt
        by_cases h0 : i0.val = 0
        · rw [h0]
          have h1 : (0 + k - 1) % k = k - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : k - 1 + 1 = k := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (i0.val + k - 1) % k = i0.val - 1 := by
            have : i0.val + k - 1 = (i0.val - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : i0.val - 1 + 1 = i0.val := by omega
          rw [h2, Nat.mod_eq_of_lt hi0]
      have huniq : ∀ u, onCyc u (cyc i0) ↔ u = cyc prev0 := by
        intro u; constructor
        · rintro ⟨i, hu, hni⟩
          have hni' : next i = i0 := hinj hni.symm
          have hi_eq : i = prev0 := by
            apply Fin.ext
            have h1 : (i.val + 1) % k = i0.val := congrArg Fin.val hni'
            have h2 : (prev0.val + 1) % k = i0.val := congrArg Fin.val hnext_prev
            have hia := i.isLt
            have hpa := prev0.isLt
            by_cases hi1 : i.val + 1 = k
            · rw [hi1, Nat.mod_self] at h1
              by_cases hp1 : prev0.val + 1 = k
              · omega
              · have := Nat.mod_eq_of_lt (show prev0.val + 1 < k by omega); omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h1
              by_cases hp1 : prev0.val + 1 = k
              · rw [hp1, Nat.mod_self] at h2; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          rw [hu, hi_eq]
        · rintro rfl; exact ⟨prev0, rfl, congrArg cyc hnext_prev.symm⟩
      have heq : (∑ u, if onCyc u (cyc i0) then (1 : ℕ) else 0) = 1 := by
        calc
          (∑ u, if onCyc u (cyc i0) then (1 : ℕ) else 0) =
              ∑ u, if u = cyc prev0 then 1 else 0 := by
            apply Finset.sum_congr rfl; intro u _; simp [huniq u]
          _ = 1 := by simp
      unfold incoming
      rw [← hsum, heq, ite_eq_left ⟨i0, rfl⟩]
    · have hzero : (∑ u, if onCyc u v then (1 : ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro u _
        have hnot : ¬ onCyc u v := by
          rintro ⟨i, _, hw⟩; exact hv ⟨next i, hw⟩
        simp [hnot]
      unfold incoming
      rw [← hsum, hzero, ite_eq_right hv]
  refine ⟨f', ?_, ?_, ?_⟩
  · intro u v hp
    exact hadj u v (lt_of_lt_of_le hp (hle u v))
  · intro v
    have hb := hbal v
    rw [hout_diff v, hin_diff v] at hb
    by_cases hv : ∃ i : Fin k, v = cyc i
    · simp [hv] at hb ⊢; omega
    · simp [hv] at hb ⊢; exact hb
  · have hsum_out : totalFlow f = ∑ v, outgoing f v := rfl
    have hsum_out' : totalFlow f' = ∑ v, outgoing f' v := rfl
    rw [hsum_out, hsum_out']
    have hlt_at : outgoing f' (cyc ⟨0, hk⟩) < outgoing f (cyc ⟨0, hk⟩) := by
      have := hout_diff (cyc ⟨0, hk⟩)
      rw [ite_eq_left ⟨⟨0, hk⟩, rfl⟩] at this
      omega
    have hle_all : ∀ v, outgoing f' v ≤ outgoing f v := by
      intro v; have := hout_diff v; omega
    exact Finset.sum_lt_sum (fun v _ => hle_all v) ⟨cyc ⟨0, hk⟩, Finset.mem_univ _, hlt_at⟩

/-- Every nonempty finite set where each element has a successor inside the set
contains a simple directed cycle. -/
private theorem exists_simple_cycle_of_step {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (s : Finset V) (hne : s.Nonempty)
    (hstep : ∀ x ∈ s, ∃ y ∈ s, adj x y) :
    ∃ (k : ℕ) (hk : 0 < k) (cyc : Fin k → V),
      Function.Injective cyc ∧
      ∀ i : Fin k, adj (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩) := by
  classical
  let next : {x : V // x ∈ s} → {x : V // x ∈ s} := fun x =>
    ⟨Classical.choose (hstep x.val x.property),
     (Classical.choose_spec (hstep x.val x.property)).1⟩
  have hnext : ∀ x : {x : V // x ∈ s}, adj x.val (next x).val := fun x =>
    (Classical.choose_spec (hstep x.val x.property)).2
  let x0 : {x : V // x ∈ s} := ⟨hne.choose, hne.choose_spec⟩
  let seq : ℕ → {x : V // x ∈ s} := fun n => next^[n] x0
  have hseq_step : ∀ n, adj (seq n).val (seq (n + 1)).val := by
    intro n
    dsimp [seq]
    have hcomm : next^[n] (next x0) = next (next^[n] x0) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [hcomm]
    exact hnext (next^[n] x0)
  -- Find a repeat among the first |s|+1 terms.
  have hex_rep : ∃ b : ℕ, ∃ a < b, seq a = seq b := by
    let t : Finset ℕ := Finset.range (s.card + 1)
    have hmaps : ∀ n ∈ t, (seq n).val ∈ s := fun n _ => (seq n).property
    have hcard : s.card < t.card := by simp [t]
    obtain ⟨i, _, j, _, hij, hEq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j, i, hlt, Subtype.ext hEq⟩
    · exact ⟨i, j, hgt, Subtype.ext hEq.symm⟩
  let b := Nat.find hex_rep
  obtain ⟨a, hab, hEqab⟩ := Nat.find_spec hex_rep
  have hmin : ∀ b' < b, ∀ a' < b', seq a' ≠ seq b' := by
    intro b' hb' a' ha' hEq
    exact Nat.find_min hex_rep hb' ⟨a', ha', hEq⟩
  let k := b - a
  have hk : 0 < k := Nat.sub_pos_of_lt hab
  let cyc : Fin k → V := fun i => (seq (a + i.val)).val
  have hinj : Function.Injective cyc := by
    intro i j hij
    have hseqEq : seq (a + i.val) = seq (a + j.val) := Subtype.ext hij
    by_contra hneij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hneij) with hlt | hgt
    · exact hmin (a + j.val) (by omega) (a + i.val) (by omega) hseqEq
    · exact hmin (a + i.val) (by omega) (a + j.val) (by omega) hseqEq.symm
  refine ⟨k, hk, cyc, hinj, ?_⟩
  intro i
  dsimp [cyc]
  by_cases hlast : i.val + 1 = k
  · have hmod : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
    rw [hmod, add_zero]
    have hstepi := hseq_step (a + i.val)
    have hbi : a + i.val + 1 = b := by omega
    rw [hbi, ← hEqab] at hstepi
    exact hstepi
  · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hstepi := hseq_step (a + i.val)
    simpa [Nat.add_assoc] using hstepi

/-- Edge-supported integer balance implies actual reachability via legal moves.
Proved directly by strong induction on `totalFlow`: either fire a positive arc
with source stock `≥ 2`, or cancel a simple directed cycle in the remaining
positive-flow subgraph (which exists by handshaking when every active source
has stock `≤ 1`). -/
theorem edgeSupported_balance_imply_steps {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C D : Config V}
    (f : V → V → ℕ)
    (hadj : ∀ u v, 0 < f u v → G.Adj u v)
    (hbal : Balance f C D) :
    Covers G C D := by
  suffices ∀ n, ∀ (C : Config V) (f : V → V → ℕ),
      totalFlow f = n →
      (∀ u v, 0 < f u v → G.Adj u v) →
      Balance f C D →
      Covers G C D from this (totalFlow f) C f rfl hadj hbal
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro C f htot hadj hbal
    by_cases hzero : n = 0
    · subst hzero
      have hf0 : ∀ u v, f u v = 0 := by
        intro u v
        have h1 : f u v ≤ ∑ w, f u w :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have h2 : ∑ w, f u w ≤ totalFlow f :=
          Finset.single_le_sum (f := fun a => ∑ w, f a w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      refine ⟨C, Steps.refl C, fun v => ?_⟩
      have hb := hbal v
      have hin0 : incoming f v = 0 := Finset.sum_eq_zero fun u _ => hf0 u v
      have hout0 : outgoing f v = 0 := Finset.sum_eq_zero fun w _ => hf0 v w
      rw [hin0, hout0] at hb; omega
    · by_cases hfire : ∃ u v, 0 < f u v ∧ 2 ≤ C u
      · obtain ⟨u, v, hpos, hstock⟩ := hfire
        have huv : u ≠ v := G.ne_of_adj (hadj u v hpos)
        let C' : Config V := Function.update (Function.update C u (C u - 2)) v (C v + 1)
        let f' : V → V → ℕ := fun a b => f a b - if a = u ∧ b = v then 1 else 0
        have hstep : PebblingStep G C C' := by
          refine PebblingStep.move u v C C' (hadj u v hpos) hstock ?_ ?_ ?_
          · simp [C', huv]
          · simp [C']
          · intro w hwu hwv; simp [C', hwu, hwv]
        have hf_add : ∀ a b, f a b = f' a b + if a = u ∧ b = v then 1 else 0 := by
          intro a b
          by_cases hp : a = u ∧ b = v
          · rcases hp with ⟨rfl, rfl⟩; simp [f']; omega
          · simp [f', hp]
        have hout' : ∀ w, outgoing f w = outgoing f' w + if w = u then 1 else 0 := by
          intro w
          have h := Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => hf_add w b)
          unfold outgoing at h ⊢
          rw [Finset.sum_add_distrib] at h
          by_cases hwu : w = u
          · subst hwu; simpa using h
          · simpa [hwu] using h
        have hin' : ∀ w, incoming f w = incoming f' w + if w = v then 1 else 0 := by
          intro w
          have h := Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hf_add a w)
          unfold incoming at h ⊢
          rw [Finset.sum_add_distrib] at h
          by_cases hwv : w = v
          · subst hwv; simpa using h
          · simpa [hwv] using h
        have hbal' : Balance f' C' D := by
          intro w
          have hb := hbal w
          rw [hout' w, hin' w] at hb
          by_cases hwu : w = u
          · subst hwu
            simp [C', Function.update, huv] at hb ⊢; omega
          · by_cases hwv : w = v
            · subst hwv
              simp [C'] at hb ⊢; omega
            · simp [C', hwu, hwv] at hb ⊢; exact hb
        have hadj' : ∀ a b, 0 < f' a b → G.Adj a b := fun a b hp =>
          hadj a b (lt_of_lt_of_le hp (Nat.sub_le _ _))
        have hlt : totalFlow f' < n := by
          rw [← htot]
          have heq1 : totalFlow f = ∑ w, outgoing f w := rfl
          have heq2 : totalFlow f' = ∑ w, outgoing f' w := rfl
          rw [heq1, heq2]
          exact Finset.sum_lt_sum (fun w _ => by have := hout' w; omega)
            ⟨u, Finset.mem_univ _, by have := hout' u; simp at this; omega⟩
        obtain ⟨E, hsteps', hdom⟩ := ih (totalFlow f') hlt C' f' rfl hadj' hbal'
        exact ⟨E, Steps.step hstep hsteps', hdom⟩
      · -- Every vertex with positive out-flow has stock ≤ 1.
        have hsmall : ∀ u, 0 < outgoing f u → C u ≤ 1 := by
          intro u houtpos
          by_contra hbig
          have h2 : 2 ≤ C u := by omega
          have hex : ∃ v, 0 < f u v := by
            by_contra hno
            have h0 : outgoing f u = 0 := Finset.sum_eq_zero fun v _ => by
              by_contra hv; exact hno ⟨v, Nat.pos_of_ne_zero hv⟩
            omega
          obtain ⟨v, hv⟩ := hex
          exact hfire ⟨u, v, hv, h2⟩
        have hle_io : ∀ u, outgoing f u ≤ incoming f u := by
          intro u
          by_cases hp : 0 < outgoing f u
          · have hb := hbal u
            have hs := hsmall u hp
            omega
          · omega
        have hsum_eq : (∑ u, outgoing f u) = ∑ u, incoming f u :=
          (sum_incoming_eq_sum_outgoing f).symm
        have heq_io : ∀ u, outgoing f u = incoming f u := by
          intro u
          by_contra hne
          have hlt : outgoing f u < incoming f u := Nat.lt_of_le_of_ne (hle_io u) hne
          have := Finset.sum_lt_sum (fun w _ => hle_io w) ⟨u, Finset.mem_univ _, hlt⟩
          omega
        let s : Finset V := Finset.univ.filter fun u => 0 < outgoing f u
        have hsne : s.Nonempty := by
          by_contra hemp
          have : (∑ u, outgoing f u) = 0 := Finset.sum_eq_zero fun u _ => by
            by_contra hu
            exact hemp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hu⟩⟩
          exact hzero (htot.symm.trans this)
        have hstep_s : ∀ x ∈ s, ∃ y ∈ s, 0 < f x y := by
          intro x hx
          have hox : 0 < outgoing f x := (Finset.mem_filter.mp hx).2
          have hex : ∃ y, 0 < f x y := by
            by_contra hno
            have h0 : outgoing f x = 0 := Finset.sum_eq_zero fun y _ => by
              by_contra hy; exact hno ⟨y, Nat.pos_of_ne_zero hy⟩
            omega
          obtain ⟨y, hy⟩ := hex
          have hiy : 0 < incoming f y :=
            lt_of_lt_of_le hy (Finset.single_le_sum (f := fun a => f a y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
          have hoy : 0 < outgoing f y := by rw [heq_io y]; exact hiy
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoy⟩, hy⟩
        obtain ⟨k, hk, cyc, hinj, harc⟩ :=
          exists_simple_cycle_of_step (fun a b => 0 < f a b) s hsne hstep_s
        obtain ⟨f', hadj', hbal', hlt⟩ :=
          cancel_simple_cycle f hadj hbal hk cyc hinj harc
        rw [htot] at hlt
        exact ih (totalFlow f') hlt C f' rfl hadj' hbal'

/-- Exact equivalence between legal pebbling reachability on a finite `SimpleGraph`
and existence of an edge-supported integer balance witness. -/
theorem steps_iff_edgeSupported_integerBalance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C D : Config V) :
    Covers G C D ↔
      ∃ f : V → V → ℕ, (∀ u v, 0 < f u v → G.Adj u v) ∧ Balance f C D :=
  ⟨steps_imply_edgeSupported_balance, fun ⟨f, ha, hb⟩ => edgeSupported_balance_imply_steps f ha hb⟩

/-! ### Finite allocation and full transportation helpers -/

/-- Given capacities on a finite set `s` summing to at least `total`, there
exists an allocation supported on `s` bounded by `cap` summing to `total`. -/
theorem exists_bounded_allocation_on {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (cap : ι → ℕ) (total : ℕ)
    (hsum : total ≤ ∑ i ∈ s, cap i) :
    ∃ x : ι → ℕ,
      (∀ i ∈ s, x i ≤ cap i) ∧
      (∀ i ∉ s, x i = 0) ∧
      (∑ i ∈ s, x i) = total := by
  induction s using Finset.induction_on generalizing total with
  | empty =>
    have ht : total = 0 := by simpa using hsum
    subst ht
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hsum
    let xa := min total (cap a)
    let rem := total - xa
    have hrem : rem ≤ ∑ i ∈ t, cap i := by dsimp [rem, xa]; omega
    obtain ⟨x0, hx0cap, hx0out, hx0sum⟩ := ih rem hrem
    let x : ι → ℕ := fun i => if i = a then xa else x0 i
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simp [x, xa]
      · have hia : i ≠ a := fun h => ha (h ▸ hit)
        simp [x, hia, hx0cap i hit]
    · intro i hi
      have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a t)
      have hit : i ∉ t := fun h => hi (Finset.mem_insert_of_mem h)
      simp [x, hia, hx0out i hit]
    · rw [Finset.sum_insert ha]
      have hrest : (∑ i ∈ t, x i) = ∑ i ∈ t, x0 i :=
        Finset.sum_congr rfl fun i hi => by
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [x, hia]
      simp only [x, ite_true, hrest, hx0sum]
      dsimp [rem, xa]; omega

/-- Any two finite nonnegative margin vectors with equal total admit an exact
nonnegative integer transportation matrix. -/
theorem exists_full_transport {R U : Type*} [Fintype R] [DecidableEq R]
    [Fintype U] [DecidableEq U]
    (rows : R → ℕ) (cols : U → ℕ)
    (htotal : (∑ r, rows r) = ∑ u, cols u) :
    ∃ m : R → U → ℕ,
      (∀ r, (∑ u, m r u) = rows r) ∧
      (∀ u, (∑ r, m r u) = cols u) := by
  suffices ∀ n, ∀ (rows : R → ℕ) (cols : U → ℕ),
      (∑ r, rows r) = n → (∑ r, rows r) = ∑ u, cols u →
      ∃ m : R → U → ℕ,
        (∀ r, (∑ u, m r u) = rows r) ∧
        (∀ u, (∑ r, m r u) = cols u) from this (∑ r, rows r) rows cols rfl htotal
  intro n
  induction n with
  | zero =>
    intro rows cols h0 heq
    have hr0 : ∀ r, rows r = 0 := fun r => by
      have := Finset.single_le_sum (s := Finset.univ) (f := rows) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    have hc0 : ∀ u, cols u = 0 := fun u => by
      have := Finset.single_le_sum (s := Finset.univ) (f := cols) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      omega
    exact ⟨fun _ _ => 0, fun r => by simp [hr0 r], fun u => by simp [hc0 u]⟩
  | succ n ih =>
    intro rows cols hsum heq
    have hexR : ∃ r0, 0 < rows r0 := by
      by_contra hno
      have : (∑ r, rows r) = 0 := Finset.sum_eq_zero fun r _ => by
        by_contra hr; exact hno ⟨r, Nat.pos_of_ne_zero hr⟩
      omega
    have hexU : ∃ u0, 0 < cols u0 := by
      by_contra hno
      have : (∑ u, cols u) = 0 := Finset.sum_eq_zero fun u _ => by
        by_contra hu; exact hno ⟨u, Nat.pos_of_ne_zero hu⟩
      omega
    obtain ⟨r0, hr0⟩ := hexR
    obtain ⟨u0, hu0⟩ := hexU
    let rows' : R → ℕ := fun r => if r = r0 then rows r - 1 else rows r
    let cols' : U → ℕ := fun u => if u = u0 then cols u - 1 else cols u
    have hsumR' : (∑ r, rows' r) = n := by
      have h1 := Finset.add_sum_erase Finset.univ rows (Finset.mem_univ r0)
      have h2 := Finset.add_sum_erase Finset.univ rows' (Finset.mem_univ r0)
      have her : (∑ r ∈ Finset.univ.erase r0, rows' r) = ∑ r ∈ Finset.univ.erase r0, rows r :=
        Finset.sum_congr rfl fun r hr => by simp [rows', (Finset.mem_erase.mp hr).1]
      rw [her] at h2
      have hr0' : rows' r0 = rows r0 - 1 := by simp [rows']
      rw [hr0'] at h2; omega
    have hsumU' : (∑ u, cols' u) = n := by
      have h1 := Finset.add_sum_erase Finset.univ cols (Finset.mem_univ u0)
      have h2 := Finset.add_sum_erase Finset.univ cols' (Finset.mem_univ u0)
      have her : (∑ u ∈ Finset.univ.erase u0, cols' u) = ∑ u ∈ Finset.univ.erase u0, cols u :=
        Finset.sum_congr rfl fun u hu => by simp [cols', (Finset.mem_erase.mp hu).1]
      rw [her] at h2
      have hu0' : cols' u0 = cols u0 - 1 := by simp [cols']
      rw [hu0'] at h2; omega
    obtain ⟨m', hrm', hcm'⟩ := ih rows' cols' hsumR' (hsumR'.trans hsumU'.symm)
    let m : R → U → ℕ := fun r u => m' r u + if r = r0 ∧ u = u0 then 1 else 0
    refine ⟨m, ?_, ?_⟩
    · intro r
      unfold m
      rw [Finset.sum_add_distrib, hrm' r]
      by_cases hrr : r = r0
      · subst hrr; simp [rows']; omega
      · simp [rows', hrr]
    · intro u
      unfold m
      rw [Finset.sum_add_distrib, hcm' u]
      by_cases huu : u = u0
      · subst huu; simp [cols']; omega
      · simp [cols', huu]

end PaperY2
