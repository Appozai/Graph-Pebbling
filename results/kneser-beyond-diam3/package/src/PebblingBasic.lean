import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

namespace PaperJ2

/-- A pebble configuration assigning a natural number of pebbles to each vertex. -/
abbrev Board (V : Type*) := V → ℕ

/-- Pointwise sum of two configurations. -/
def addBoard {V : Type*} (A B : Board V) : Board V := fun v => A v + B v

/-- Pointwise ordering on configurations. -/
def leBoard {V : Type*} (A B : Board V) : Prop := ∀ v, A v ≤ B v

/-- A configuration placing `c` pebbles at vertex `x` and `0` elsewhere. -/
noncomputable def single {V : Type*} (x : V) (c : ℕ) : Board V :=
  fun v => if v = x then c else 0

/-- A single legal pebbling move along an edge of a `SimpleGraph`. -/
def Step {V : Type*} (G : SimpleGraph V) (C D : Board V) : Prop :=
  ∃ x y : V, G.Adj x y ∧ 2 ≤ C x ∧ D x = C x - 2 ∧ D y = C y + 1 ∧
    ∀ z : V, z ≠ x → z ≠ y → D z = C z

/-- Reachability by a finite sequence of legal pebbling moves. -/
def Reach {V : Type*} (G : SimpleGraph V) : Board V → Board V → Prop :=
  Relation.ReflTransGen (Step G)

/-- A configuration solves root `r` if some legal move sequence places a pebble on `r`. -/
def Solves {V : Type*} (G : SimpleGraph V) (C : Board V) (r : V) : Prop :=
  ∃ D : Board V, Reach G C D ∧ 1 ≤ D r

/-- A configuration loses at root `r`. -/
def Miss {V : Type*} (G : SimpleGraph V) (C : Board V) (r : V) : Prop :=
  ¬ Solves G C r

/-- Total number of pebbles on a finite board. -/
def mass {V : Type*} [Fintype V] (C : Board V) : ℕ := ∑ v : V, C v

/-- Total number of disjoint pairs of pebbles on a finite board. -/
def pairSum {V : Type*} [Fintype V] (C : Board V) : ℕ := ∑ v : V, C v / 2

/-- Rooted Class 0 property: every board of mass at least `|V|` solves `r`,
while mass `|V| - 1` does not suffice. -/
def IsClassZeroAt {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) : Prop :=
  (∀ C : Board V, Fintype.card V ≤ mass C → Solves G C r) ∧
  (∃ C : Board V, mass C = Fintype.card V - 1 ∧ Miss G C r)

/-- Global Class 0 property: Class 0 at every root. -/
def IsClassZero {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ r : V, IsClassZeroAt G r

section BasicLemmas

variable {V : Type*} {G : SimpleGraph V} {A B C D E : Board V} {x y r : V}

theorem reach_refl (C : Board V) : Reach G C C := Relation.ReflTransGen.refl

theorem reach_step (h : Step G C D) : Reach G C D := Relation.ReflTransGen.single h

theorem reach_trans (h₁ : Reach G A B) (h₂ : Reach G B C) : Reach G A C :=
  Relation.ReflTransGen.trans h₁ h₂

theorem step_add_left (E : Board V) (h : Step G C D) :
    Step G (addBoard E C) (addBoard E D) := by
  obtain ⟨x, y, hadj, hcx, hdx, hdy, hrest⟩ := h
  refine ⟨x, y, hadj, ?_, ?_, ?_, ?_⟩
  · dsimp [addBoard]; omega
  · dsimp [addBoard]; omega
  · dsimp [addBoard]; omega
  · intro z hzx hzy; dsimp [addBoard]; rw [hrest z hzx hzy]

theorem step_add_right (E : Board V) (h : Step G C D) :
    Step G (addBoard C E) (addBoard D E) := by
  have heq1 : addBoard C E = addBoard E C := by funext v; simp [addBoard, Nat.add_comm]
  have heq2 : addBoard D E = addBoard E D := by funext v; simp [addBoard, Nat.add_comm]
  rw [heq1, heq2]
  exact step_add_left E h

theorem reach_add_left (E : Board V) (h : Reach G C D) :
    Reach G (addBoard E C) (addBoard E D) := by
  induction h with
  | refl => exact reach_refl _
  | tail _ hstep ih => exact reach_trans ih (reach_step (step_add_left E hstep))

theorem reach_add_right (E : Board V) (h : Reach G C D) :
    Reach G (addBoard C E) (addBoard D E) := by
  induction h with
  | refl => exact reach_refl _
  | tail _ hstep ih => exact reach_trans ih (reach_step (step_add_right E hstep))

theorem reach_add (h₁ : Reach G A B) (h₂ : Reach G C D) :
    Reach G (addBoard A C) (addBoard B D) :=
  reach_trans (reach_add_right C h₁) (reach_add_left B h₂)

theorem step_edge_push (hadj : G.Adj x y) : Step G (single x 2) (single y 1) := by
  have hne : x ≠ y := G.ne_of_adj hadj
  refine ⟨x, y, hadj, ?_, ?_, ?_, ?_⟩
  · simp [single]
  · simp [single, hne]
  · simp [single, hne.symm]
  · intro z hzx hzy; simp [single, hzx, hzy]

theorem reach_edge_push (hadj : G.Adj x y) : Reach G (single x 2) (single y 1) :=
  reach_step (step_edge_push hadj)

theorem solves_mono (hle : leBoard A B) (h : Solves G A r) : Solves G B r := by
  obtain ⟨D, hreach, hr⟩ := h
  have heq : addBoard A (fun v => B v - A v) = B := by
    funext v; dsimp [addBoard]; have := hle v; omega
  refine ⟨addBoard D (fun v => B v - A v), ?_, ?_⟩
  · have hr := reach_add_right (fun v => B v - A v) hreach
    simpa only [heq] using hr
  · dsimp [addBoard]; omega

theorem miss_of_step (hmiss : Miss G C r) (hstep : Step G C D) : Miss G D r := by
  intro ⟨E, hr, hpos⟩
  exact hmiss ⟨E, reach_trans (reach_step hstep) hr, hpos⟩

theorem miss_of_reach (hmiss : Miss G C r) (hreach : Reach G C D) : Miss G D r := by
  intro ⟨E, hr, hpos⟩
  exact hmiss ⟨E, reach_trans hreach hr, hpos⟩

theorem miss_root_zero (hmiss : Miss G C r) : C r = 0 := by
  by_contra h
  exact hmiss ⟨C, reach_refl C, Nat.pos_of_ne_zero h⟩

theorem miss_neighbor_le_one (hmiss : Miss G C r) (hadj : G.Adj x r) : C x ≤ 1 := by
  by_contra h
  have hge : 2 ≤ C x := by omega
  have hne : x ≠ r := G.ne_of_adj hadj
  let D : Board V := fun v => if v = x then C x - 2 else if v = r then C r + 1 else C v
  have hstep : Step G C D := by
    refine ⟨x, r, hadj, hge, ?_, ?_, ?_⟩
    · simp [D]
    · simp [D, hne.symm]
    · intro z hzx hzr; simp [D, hzx, hzr]
  exact hmiss ⟨D, reach_step hstep, by simp [D, hne.symm]⟩

theorem move_from_miss (hmiss : Miss G C r) (hadj : G.Adj x y) (hge : 2 ≤ C x) :
    ∃ D : Board V, Miss G D r ∧ D x = C x - 2 ∧ D y = C y + 1 ∧
      ∀ z, z ≠ x → z ≠ y → D z = C z := by
  have hne : x ≠ y := G.ne_of_adj hadj
  let D : Board V := fun v => if v = x then C x - 2 else if v = y then C y + 1 else C v
  have hstep : Step G C D := by
    refine ⟨x, y, hadj, hge, ?_, ?_, ?_⟩
    · simp [D]
    · simp [D, hne.symm]
    · intro z hzx hzy; simp [D, hzx, hzy]
  exact ⟨D, miss_of_step hmiss hstep, by simp [D], by simp [D, hne.symm],
    fun z hzx hzy => by simp [D, hzx, hzy]⟩

theorem mass_add [Fintype V] (A B : Board V) : mass (addBoard A B) = mass A + mass B := by
  simp [mass, addBoard, Finset.sum_add_distrib]

theorem mass_single [Fintype V] (x : V) (c : ℕ) : mass (single x c) = c := by
  simp [mass, single]

theorem mass_zero [Fintype V] : mass (fun _ : V => 0) = 0 := by
  simp [mass]

theorem mass_mono [Fintype V] (hle : leBoard A B) : mass A ≤ mass B :=
  Finset.sum_le_sum (fun v _ => hle v)

theorem step_mass [Fintype V] (h : Step G C D) : mass D + 1 = mass C := by
  obtain ⟨x, y, hadj, hcx, hdx, hdy, hrest⟩ := h
  have hne : x ≠ y := G.ne_of_adj hadj
  have hsplit : ∀ f : Board V, mass f = f x + f y + ∑ z ∈ (Finset.univ.erase x).erase y, f z := by
    intro f
    have hx : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
    have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩
    have h1 := (Finset.add_sum_erase Finset.univ f hx).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase x) f hy).symm
    rw [mass, h1, h2]
    omega
  rw [hsplit D, hsplit C]
  have hsum : ∑ z ∈ (Finset.univ.erase x).erase y, D z =
      ∑ z ∈ (Finset.univ.erase x).erase y, C z := by
    apply Finset.sum_congr rfl
    intro z hz
    have hy' : z ≠ y := (Finset.mem_erase.mp hz).1
    have hx' : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    exact hrest z hx' hy'
  rw [hsum, hdx, hdy]
  omega

/-- Every step preserves `0` on a board where all vertices have at most `1` pebble. -/
theorem singleton_misses [Fintype V] (G : SimpleGraph V) (r : V) :
    ∃ C : Board V, mass C = Fintype.card V - 1 ∧ Miss G C r := by
  let C : Board V := fun v => if v = r then 0 else 1
  refine ⟨C, ?_, ?_⟩
  · have hsum : mass C = ∑ v ∈ Finset.univ.erase r, 1 := by
      unfold mass
      have h1 := (Finset.add_sum_erase Finset.univ C (Finset.mem_univ r)).symm
      rw [h1]
      simp only [C, ↓reduceIte, zero_add]
      apply Finset.sum_congr rfl
      intro z hz
      simp [(Finset.mem_erase.mp hz).1]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
  · intro ⟨D, hreach, hpos⟩
    have hno : ∀ E, Reach G C E → E = C := by
      intro E hr
      induction hr with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        obtain ⟨x, _, _, hge, _⟩ := hstep
        dsimp [C] at hge
        split_ifs at hge <;> omega
    have hDC := hno D hreach
    subst hDC
    simp [C] at hpos

theorem isClassZeroAt_of_upper [Fintype V] (G : SimpleGraph V) (r : V)
    (hupper : ∀ C : Board V, Fintype.card V ≤ mass C → Solves G C r) :
    IsClassZeroAt G r :=
  ⟨hupper, singleton_misses G r⟩

/-- Decomposition of a losing board's mass into group stocks, loose pairs,
loose count, and even loose count. -/
theorem mass_decomp_of_miss [Fintype V] (r : V) (inGroup : V → Prop)
    (hr_not_group : ¬ inGroup r) (C : Board V) (hcr : C r = 0) :
    mass C + (Finset.univ.filter (fun v => v ≠ r ∧ ¬ inGroup v ∧ C v % 2 = 0)).card =
      (∑ v ∈ Finset.univ.filter inGroup, C v) +
      2 * (∑ v ∈ Finset.univ.filter (fun v => v ≠ r ∧ ¬ inGroup v), C v / 2) +
      (Finset.univ.filter (fun v => v ≠ r ∧ ¬ inGroup v)).card := by
  let L := Finset.univ.filter (fun v => v ≠ r ∧ ¬ inGroup v)
  let Gf := Finset.univ.filter inGroup
  have hpart : mass C = (∑ v ∈ Gf, C v) + (∑ v ∈ L, C v) := by
    have hunion : Gf ∪ L = Finset.univ.erase r := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Gf, L]
      by_cases hvr : v = r
      · subst hvr; simp [hr_not_group]
      · simp [hvr, em]
    have hdisj : Disjoint Gf L := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_filter.mp hv2).2.2 (Finset.mem_filter.mp hv1).2
    have h1 := (Finset.add_sum_erase Finset.univ C (Finset.mem_univ r)).symm
    rw [mass, h1, hcr, zero_add, ← hunion, Finset.sum_union hdisj]
  have hloose :
      (∑ v ∈ L, C v) + (L.filter (fun v => C v % 2 = 0)).card =
      2 * (∑ v ∈ L, C v / 2) + L.card := by
    have hpt : ∀ v ∈ L, C v + (if C v % 2 = 0 then 1 else 0) = 2 * (C v / 2) + 1 := by
      intro v _; split_ifs <;> omega
    have h2 : ∑ x ∈ L, 2 * (C x / 2) = 2 * ∑ x ∈ L, C x / 2 := by
      simp_rw [Nat.two_mul, Finset.sum_add_distrib]
    have hs := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hs
    rw [h2] at hs
    rw [Finset.card_filter]
    exact hs
  have hf_eq : Finset.univ.filter (fun v => v ≠ r ∧ ¬ inGroup v ∧ C v % 2 = 0) =
      L.filter (fun v => C v % 2 = 0) := by
    ext v; simp [L, and_assoc]
  rw [hpart, hf_eq]
  change (∑ v ∈ Gf, C v) + (∑ v ∈ L, C v) + (L.filter (fun v => C v % 2 = 0)).card =
    (∑ v ∈ Gf, C v) + 2 * (∑ v ∈ L, C v / 2) + L.card
  omega

end BasicLemmas

/-! ### Kneser graphs as `SimpleGraph` -/

/-- Vertex type of the Kneser graph `K(n, k)`: `k`-element subsets of `Fin n`. -/
abbrev KneserV (n k : ℕ) := { S : Finset (Fin n) // S.card = k }

/-- The Kneser graph `K(n, k)` on `k`-subsets of `Fin n`, with disjointness adjacency. -/
def kneserGraph (n k : ℕ) (hk : 1 ≤ k) : SimpleGraph (KneserV n k) where
  Adj x y := Disjoint x.val y.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    have h0 : x.val = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun a ha => Finset.disjoint_left.mp h ha ha)
    have hc := x.property
    rw [h0, Finset.card_empty] at hc
    omega⟩

theorem kneserV_card (n k : ℕ) : Fintype.card (KneserV n k) = Nat.choose n k := by
  have heq : Fintype.card (KneserV n k) = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_fin]

/-- Along any edge of `K(2k+s, k)`, outside sizes `|x ∩ I|` and `|y ∩ I|` sum to
between `k` and `k + s`. -/
theorem kneser_outside_step {k s : ℕ} (hk : 1 ≤ k) (r x y : KneserV (2 * k + s) k)
    (hadj : (kneserGraph (2 * k + s) k hk).Adj x y) :
    let I := r.valᶜ
    k ≤ (x.val ∩ I).card + (y.val ∩ I).card ∧
    (x.val ∩ I).card + (y.val ∩ I).card ≤ k + s := by
  intro I
  have hI : I.card = k + s := by
    rw [Finset.card_compl, Fintype.card_fin, r.property]; omega
  have hA : r.val.card = k := r.property
  have hdisj : Disjoint (x.val ∩ I) (y.val ∩ I) :=
    hadj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisjA : Disjoint (x.val ∩ r.val) (y.val ∩ r.val) :=
    hadj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hpartx : (x.val ∩ r.val).card + (x.val ∩ I).card = k := by
    have := Finset.card_inter_add_card_sdiff x.val r.val
    rw [x.property] at this
    have heq : x.val \ r.val = x.val ∩ I := by ext a; simp [I]
    rw [heq] at this; exact this
  have hparty : (y.val ∩ r.val).card + (y.val ∩ I).card = k := by
    have := Finset.card_inter_add_card_sdiff y.val r.val
    rw [y.property] at this
    have heq : y.val \ r.val = y.val ∩ I := by ext a; simp [I]
    rw [heq] at this; exact this
  have hupI : (x.val ∩ I).card + (y.val ∩ I).card ≤ I.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hupA : (x.val ∩ r.val).card + (y.val ∩ r.val).card ≤ r.val.card := by
    rw [← Finset.card_union_of_disjoint hdisjA]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  omega

/-- Outside-size bounds along any walk ending at `x` in `K(2k+s, k)`. -/
theorem kneser_walk_outside_bound_aux {k s : ℕ} (hk : 1 ≤ k) (r : KneserV (2 * k + s) k)
    {x y : KneserV (2 * k + s) k}
    (w : (kneserGraph (2 * k + s) k hk).Walk x y) :
    ∀ (t : ℕ),
      (if t % 2 = 0 then (y.val ∩ r.valᶜ).card ≤ (t / 2) * s
       else k ≤ (y.val ∩ r.valᶜ).card + (t / 2) * s) →
      (if (w.length + t) % 2 = 0 then (x.val ∩ r.valᶜ).card ≤ ((w.length + t) / 2) * s
       else k ≤ (x.val ∩ r.valᶜ).card + ((w.length + t) / 2) * s) := by
  induction w with
  | nil =>
    intro t ht; simpa using ht
  | @cons a b c hadj p ih =>
    intro t ht
    have hnext := ih t ht
    have hstep := kneser_outside_step hk r a b hadj
    dsimp only at hstep
    rw [SimpleGraph.Walk.length_cons]
    by_cases hm : (p.length + t) % 2 = 0
    · have hm1 : (p.length + 1 + t) % 2 = 1 := by omega
      have hd1 : (p.length + 1 + t) / 2 = (p.length + t) / 2 := by omega
      simp only [hm, ↓reduceIte] at hnext
      simp only [hm1, Nat.one_ne_zero, ↓reduceIte, hd1]
      omega
    · have hm1 : (p.length + 1 + t) % 2 = 0 := by omega
      have hd1 : (p.length + 1 + t) / 2 = (p.length + t) / 2 + 1 := by omega
      simp only [hm, ↓reduceIte] at hnext
      simp only [hm1, ↓reduceIte, hd1, Nat.add_mul, Nat.one_mul]
      omega

/-- Outside-size bounds after `w.length` steps from root `r` in `K(2k+s, k)`. -/
theorem kneser_walk_outside_bound {k s : ℕ} (hk : 1 ≤ k) (r x : KneserV (2 * k + s) k)
    (w : (kneserGraph (2 * k + s) k hk).Walk x r) :
    if w.length % 2 = 0 then (x.val ∩ r.valᶜ).card ≤ (w.length / 2) * s
    else k ≤ (x.val ∩ r.valᶜ).card + (w.length / 2) * s := by
  have h := kneser_walk_outside_bound_aux hk r w 0 (by
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.zero_mul]
    have h0 : r.val ∩ r.valᶜ = ∅ := by ext a; simp
    rw [h0, Finset.card_empty])
  simpa using h

/-- Helper: existence of a vertex with prescribed outside intersection size `j`. -/
theorem exists_kneser_with_outside {k s j : ℕ} (r : KneserV (2 * k + s) k)
    (hj1 : j ≤ k) (hj2 : j ≤ k + s) :
    ∃ x : KneserV (2 * k + s) k, (x.val ∩ r.valᶜ).card = j := by
  have hI : r.valᶜ.card = k + s := by
    rw [Finset.card_compl, Fintype.card_fin, r.property]; omega
  obtain ⟨S, hSI, hSc⟩ := Finset.exists_subset_card_eq (hI ▸ hj2)
  obtain ⟨T, hTA, hTc⟩ := Finset.exists_subset_card_eq (r.property.symm ▸ (Nat.sub_le k j))
  have hdisj : Disjoint T S :=
    disjoint_compl_right.mono hTA hSI
  refine ⟨⟨T ∪ S, ?_⟩, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hTc, hSc]; omega
  · have heq : (T ∪ S) ∩ r.valᶜ = S := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · rintro ⟨haT | haS, haR⟩
        · exact absurd (hTA haT) haR
        · exact haS
      · intro haS
        exact ⟨Or.inr haS, Finset.mem_compl.mp (hSI haS)⟩
    rw [heq, hSc]

/-- If `k ≥ 3s + 2` in `K(2k+s, k)`, a vertex with `2s + 1` elements outside `r`
cannot be reached from `r` in at most `4` steps; hence `diam(K(2k+s, k)) ≥ 5`. -/
theorem kneser_diam_gt_4_of_ge {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hbig : 3 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k) :
    ∃ x : KneserV (2 * k + s) k, ∀ w : (kneserGraph (2 * k + s) k hk).Walk x r, 5 ≤ w.length := by
  obtain ⟨x, hx⟩ := exists_kneser_with_outside r (j := 2 * s + 1) (by omega) (by omega)
  refine ⟨x, fun w => ?_⟩
  by_contra hlt
  have hb := kneser_walk_outside_bound hk r x w
  rw [hx] at hb
  have hle : w.length ≤ 4 := by omega
  interval_cases hm : w.length <;> simp_all <;> omega

/-- Unbounded-diameter witness: for `k = 2s(s+1)+1`, a vertex with outside size `k / 2`
requires distance growing linearly in `s`. -/
theorem kneser_unbounded_dist {s : ℕ} (hs : 1 ≤ s) :
    let k := 2 * s * (s + 1) + 1
    let r : KneserV (2 * k + s) k :=
      ⟨Finset.univ.filter (fun i : Fin (2 * k + s) => i.val < k), by
        have h : (Finset.univ.filter (fun i : Fin (2 * k + s) => i.val < k)).card = k := by
          have : Finset.univ.filter (fun i : Fin (2 * k + s) => i.val < k) =
              Finset.image (fun i : Fin k => Fin.castLE (by omega) i) Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩; exact j.isLt
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro a b hab
            have hv : a.val = b.val := by simpa using congrArg Fin.val hab
            exact Fin.ext hv
        exact h⟩
    ∃ x : KneserV (2 * k + s) k,
      ∀ w : (kneserGraph (2 * k + s) k (by omega)).Walk x r, 2 * s + 1 ≤ w.length := by
  intro k r
  have hj1 : s * (s + 1) ≤ k := by dsimp [k]; nlinarith
  have hj2 : s * (s + 1) ≤ k + s := by dsimp [k]; nlinarith
  obtain ⟨x, hx⟩ := exists_kneser_with_outside r (j := s * (s + 1)) hj1 hj2
  refine ⟨x, fun w => ?_⟩
  by_contra hlt
  have hb := kneser_walk_outside_bound (by omega : 1 ≤ k) r x w
  rw [hx] at hb
  by_cases hm : w.length % 2 = 0
  · simp only [hm, ↓reduceIte] at hb
    have hdiv : w.length / 2 ≤ s := by omega
    have : (w.length / 2) * s ≤ s * s := Nat.mul_le_mul_right s hdiv
    nlinarith
  · simp only [hm, ↓reduceIte] at hb
    have hdiv : w.length / 2 ≤ s := by omega
    have : (w.length / 2) * s ≤ s * s := Nat.mul_le_mul_right s hdiv
    change 2 * s * (s + 1) + 1 ≤ s * (s + 1) + w.length / 2 * s at hb
    nlinarith

end PaperJ2
