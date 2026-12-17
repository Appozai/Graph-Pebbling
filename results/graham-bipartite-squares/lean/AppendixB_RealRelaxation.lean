import AppendixB_Farkas

/-!
# Paper A, Appendix B (Part 2): Path-Packing Duality, Rectangle Lemma, and Universal Product Theorem

Completes Appendix B of Paper A (`main.tex`, `lem:packing`, `lem:rect`, `thm:rho-product`),
importing the exact rational Farkas lemma, real-move flow relaxation, ordered-field invariance,
and cut characterization `prop_rho_cut` from `AppendixB_Farkas.lean`.

Proves with zero `sorry`, zero custom axioms, and zero compiler shortcuts:
1. `lem_packing`: Path-packing dual characterization of `τ(G, s, t, k)` via an integral
   min-cost circulation network, positive-flow path decomposition, negative-residual-cycle
   elimination, Bellman-Ford integer potentials, and complementary slackness.
2. `rectangle_lemma`: The `a × b` marked-grid Rectangle Lemma (`lem:rect`).
3. `thm_rho_product`: Universal product inequality
     `ρ(G □ H, (a, b)) ≤ ρ(G, a) * ρ(H, b) ≤ π(G, a) * π(H, b)`
   over every `OrderedField K` (including `ℚ` and `ℝ`).
-/

namespace GraphPebbling.PaperA.AppendixB

open BipartiteSquare

/-! ## Section 1: Integer/Nat List Sums and Nodup Counting Helpers -/

section Helpers

def sumIntList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: r, f => f a + sumIntList r f

def sumNatList {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: r, f => f a + sumNatList r f

theorem sumIntList_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumIntList (l₁ ++ l₂) f = sumIntList l₁ f + sumIntList l₂ f := by
  induction l₁ with
  | nil => simp [sumIntList]
  | cons a r ih => simp [sumIntList, ih, Int.add_assoc]

theorem sumIntList_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumIntList l f = sumIntList l g := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [sumIntList]
    rw [h a (List.Mem.head r), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem sumIntList_add {α : Type} (l : List α) (f g : α → Int) :
    sumIntList l (fun x => f x + g x) = sumIntList l f + sumIntList l g := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [sumIntList, ih]; omega

theorem sumIntList_sub {α : Type} (l : List α) (f g : α → Int) :
    sumIntList l (fun x => f x - g x) = sumIntList l f - sumIntList l g := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [sumIntList, ih]; omega

theorem sumIntList_zero {α : Type} (l : List α) : sumIntList l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [sumIntList, ih]

theorem sumIntList_const {α : Type} (l : List α) (c : Int) :
    sumIntList l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumIntList]
  | cons _ r ih =>
    simp only [sumIntList, List.length_cons, ih]
    have h1 : ((r.length + 1 : Nat) : Int) = (r.length : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumIntList_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumIntList l (fun x => c * f x) = c * sumIntList l f := by
  induction l with
  | nil => simp [sumIntList]
  | cons a r ih => simp only [sumIntList, ih, Int.mul_add]

theorem sumIntList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumIntList l₁ (fun a => sumIntList l₂ (fun b => f a b)) =
    sumIntList l₂ (fun b => sumIntList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [sumIntList, sumIntList_zero]
  | cons a r ih =>
    simp only [sumIntList, ih]
    rw [← sumIntList_add]

theorem sumIntList_ofNat {α : Type} (l : List α) (f : α → Nat) :
    sumIntList l (fun x => (f x : Int)) = (sumNatList l f : Int) := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [sumIntList, sumNatList, ih]; omega

theorem sumIntList_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumIntList l f ≤ sumIntList l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a r ih =>
    simp only [sumIntList]
    have h1 := h a (List.Mem.head r)
    have h2 := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem sumNatList_eq_total {α : Type} (l : List α) (f : α → Nat) :
    sumNatList l f = BipartiteBalance.total l f := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [sumNatList, ih]

theorem sumNatList_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    sumNatList (l₁ ++ l₂) f = sumNatList l₁ f + sumNatList l₂ f := by
  induction l₁ with
  | nil => simp [sumNatList]
  | cons a r ih => simp [sumNatList, ih, Nat.add_assoc]

theorem sumNatList_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumNatList l f = sumNatList l g := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [sumNatList]
    rw [h a (List.Mem.head r), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem sumNatList_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : sumNatList l f ≤ sumNatList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a r ih =>
    simp only [sumNatList]
    have h1 := h a (List.Mem.head r)
    have h2 := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem sumNatList_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumNatList l (fun x => f x * c) = sumNatList l f * c := by
  induction l with
  | nil => simp [sumNatList]
  | cons a r ih => simp [sumNatList, ih, Nat.add_mul]

theorem sumNatList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumNatList l (fun x => c * f x) = c * sumNatList l f := by
  induction l with
  | nil => simp [sumNatList]
  | cons a r ih => simp [sumNatList, ih, Nat.mul_add]

theorem sumNatList_filter_one {α : Type} (l : List α) (p : α → Bool) :
    sumNatList l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.filter_cons]; simp only [sumNatList]
    cases p a <;> simp [ih] <;> omega

theorem sumIntList_filter_one {α : Type} (l : List α) (p : α → Bool) :
    sumIntList l (fun x => if p x then (1 : Int) else 0) = ((l.filter p).length : Int) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.filter_cons]; simp only [sumIntList]
    cases p a <;> simp [ih] <;> omega

theorem nodup_subset_len {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.Mem.head r)
    have hsplit : ∃ l₂' : List α, l₂'.length + 1 = l₂.length ∧ ∀ x ∈ l₂, x ≠ a → x ∈ l₂' := by
      clear ih hsub hnd r
      induction l₂ with
      | nil => cases ha
      | cons b s ihs =>
        rcases List.mem_cons.mp ha with rfl | hmem
        · refine ⟨s, by simp, fun x hx hne => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hs
          · exact absurd rfl hne
          · exact hs
        · rcases ihs hmem with ⟨s', hslen, hs'⟩
          refine ⟨b :: s', by simp; omega, fun x hx hne => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hs
          · exact List.Mem.head _
          · exact List.Mem.tail _ (hs' x hs hne)
    rcases hsplit with ⟨l₂', hl₂', hmem'⟩
    have hsub' : ∀ x ∈ r, x ∈ l₂' := fun x hx =>
      hmem' x (hsub x (List.Mem.tail a hx)) (fun h => hnd.1 (h ▸ hx))
    have := ih hnd.2 hsub'
    simp; omega

theorem filter_len_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.filter_cons, List.filter_cons]
    cases p a <;> simp <;> omega

theorem nodup_filter_mono {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a r ih =>
    rw [List.filter_cons, List.filter_cons]
    have ihr := ih (fun x hx => h x (List.Mem.tail a hx))
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq := h a (List.Mem.head r) hp
      simp [hq]; omega

theorem filter_len_disjoint_add {α : Type} (l : List α) (p q r : α → Bool)
    (hp : ∀ x ∈ l, p x = true → r x = true)
    (hq : ∀ x ∈ l, q x = true → r x = true)
    (hdisj : ∀ x ∈ l, p x = true → q x = false) :
    (l.filter p).length + (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    have ihr := ih (fun x hx => hp x (List.Mem.tail a hx))
                   (fun x hx => hq x (List.Mem.tail a hx))
                   (fun x hx => hdisj x (List.Mem.tail a hx))
    cases hpa : p a
    · cases hqa : q a
      · cases r a <;> simp <;> omega
      · have hra := hq a (List.Mem.head rest) hqa
        simp [hra]; omega
    · have hqa := hdisj a (List.Mem.head rest) hpa
      have hra := hp a (List.Mem.head rest) hpa
      simp [hqa, hra]; omega

theorem filter_or_le_add {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a r ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm (nodup_subset_len h1 (fun x hx => (hiff x).mp hx))
                  (nodup_subset_len h2 (fun x hx => (hiff x).mpr hx))

theorem filter_nodup {α : Type} {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := h.filter p

theorem nodup_mem_unique {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem sumIntList_indicator {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x0 : α} (hm : x0 ∈ l) (c : Int) :
    sumIntList l (fun x => if x = x0 then c else 0) = c := by
  induction l with
  | nil => cases hm
  | cons a r ih =>
    rw [List.nodup_cons] at hnd; simp only [sumIntList]
    rcases List.mem_cons.mp hm with rfl | hmr
    · have h0 : ∀ r' : List α, x0 ∉ r' → sumIntList r' (fun x => if x = x0 then c else 0) = 0 := by
        intro r' hnx; induction r' with
        | nil => rfl
        | cons y ys ihy =>
          simp only [sumIntList]
          have hyx : y ≠ x0 := fun h => hnx (h ▸ List.Mem.head ys)
          simp [hyx, ihy (fun h => hnx (List.Mem.tail y h))]
      simp [h0 r hnd.1]
    · have hxa : a ≠ x0 := fun h => hnd.1 (h ▸ hmr)
      simp [hxa, ih hnd.2 hmr]

theorem sumNatList_indicator {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x0 : α} (hm : x0 ∈ l) (c : Nat) :
    sumNatList l (fun x => if x = x0 then c else 0) = c := by
  induction l with
  | nil => cases hm
  | cons a r ih =>
    rw [List.nodup_cons] at hnd; simp only [sumNatList]
    rcases List.mem_cons.mp hm with rfl | hmr
    · have h0 : ∀ r' : List α, x0 ∉ r' → sumNatList r' (fun x => if x = x0 then c else 0) = 0 := by
        intro r' hnx; induction r' with
        | nil => rfl
        | cons y ys ihy =>
          simp only [sumNatList]
          have hyx : y ≠ x0 := fun h => hnx (h ▸ List.Mem.head ys)
          simp [hyx, ihy (fun h => hnx (List.Mem.tail y h))]
      simp [h0 r hnd.1]
    · have hxa : a ≠ x0 := fun h => hnd.1 (h ▸ hmr)
      simp [hxa, ih hnd.2 hmr]

theorem filter_drop_one {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {p q : α → Bool} {a : α} (ha : a ∈ l) (hpa : p a = true) (hqa : q a = false)
    (hother : ∀ x ∈ l, x ≠ a → p x = q x) :
    (l.filter p).length = (l.filter q).length + 1 := by
  induction l with
  | nil => cases ha
  | cons b r ih =>
    rw [List.nodup_cons] at hnd; rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | har
    · simp only [hpa, hqa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have heq : r.filter p = r.filter q :=
        List.filter_congr fun x hx => hother x (List.Mem.tail a hx) (fun h => hnd.1 (h ▸ hx))
      rw [heq]
    · have hba : b ≠ a := fun h => hnd.1 (h ▸ har)
      have hsame := hother b (List.Mem.head r) hba
      rw [hsame]
      have ihr := ih hnd.2 har (fun x hx hne => hother x (List.Mem.tail b hx) hne)
      cases q b <;> simp <;> omega

theorem filter_drop_two {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {p q : α → Bool} {s t : α} (hst : s ≠ t) (hs : s ∈ l) (ht : t ∈ l)
    (hps : p s = true) (hpt : p t = true) (hqs : q s = false) (hqt : q t = false)
    (hother : ∀ x ∈ l, x ≠ s → x ≠ t → p x = q x) :
    (l.filter p).length = (l.filter q).length + 2 := by
  let mid : α → Bool := fun x => if x = s then false else p x
  have h1 : (l.filter p).length = (l.filter mid).length + 1 :=
    filter_drop_one hnd hs hps (by simp [mid]) (fun x _ hne => by simp [mid, hne])
  have h2 : (l.filter mid).length = (l.filter q).length + 1 :=
    filter_drop_one hnd ht (by simp [mid, Ne.symm hst, hpt]) hqt
      (fun x hx hne => by
        by_cases hxs : x = s
        · subst hxs; simp [mid, hqs]
        · simp [mid, hxs, hother x hx hxs hne])
  omega

theorem count_ne_pair {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {s t : α} (hst : s ≠ t) (hs : s ∈ l) (ht : t ∈ l) :
    (l.filter (fun v => decide (v ≠ s ∧ v ≠ t))).length + 2 = l.length := by
  have hall : (l.filter (fun _ => true)).length = l.length := by
    have : l.filter (fun _ => true) = l := by
      induction l with | nil => rfl | cons a r ih => simp
    rw [this]
  have h := filter_drop_two (p := fun _ => true) (q := fun v => decide (v ≠ s ∧ v ≠ t))
    hnd hst hs ht rfl rfl (by simp) (by simp)
    (fun x _ h1 h2 => by simp [h1, h2])
  rw [hall] at h; omega

theorem nodup_of_getElem_inj {α : Type} {l : List α}
    (hinj : ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a r ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih fun i j hi hj heq => ?_⟩
    · intro hm
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hka⟩
      have := hinj 0 (k + 1) (by simp) (by simp; omega) (by simpa using hka.symm)
      omega
    · have := hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using heq)
      omega

end Helpers

/-! ## Section 2: Path-Packing Dual of `τ` (`lem:packing`) -/

section PathPacking

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type} [DecidableEq V]

/-- Vertices covered by a finite list of simple `s`--`t` paths. -/
def pathListUnion (G : Graph V) {s t : V} (ps : List (SimplePath G s t)) : List V :=
  G.verts.filter (fun v => decide (∃ P ∈ ps, v ∈ P.verts))

/-- Objective of a path packing `(P₁, …, Pᵣ)` in Lemma `lem:packing`. -/
def packingScore (G : Graph V) {s t : V} (k : Nat) (ps : List (SimplePath G s t)) : Int :=
  ((pathListUnion G ps).length : Int) - sumIntList ps (fun P => (P.len : Int) - (k : Int))

/-- Easy direction of `lem:packing`: every valid marked set `T` upper-bounds `packingScore`. -/
theorem packingScore_le_marked {G : Graph V} {s t : V} {k : Nat} {T : List V}
    (hT : ValidMarkedSet G s t k T) (ps : List (SimplePath G s t)) :
    packingScore G k ps ≤ (T.length : Int) := by
  -- Step 1: every `P ∈ ps` has at most `P.len - k` vertices outside `T`.
  have hP_out : ∀ P : SimplePath G s t,
      ((P.verts.filter (fun v => decide (v ∉ T))).length : Int) ≤ (P.len : Int) - (k : Int) := by
    intro P
    have hP_in := hT.2.2.2 P
    have hsum := filter_len_add_not P.verts (fun v => decide (v ∈ T))
    have hnot_eq : (P.verts.filter (fun v => !decide (v ∈ T))).length =
        (P.verts.filter (fun v => decide (v ∉ T))).length := by
      congr 1; apply List.filter_congr; intro x _
      by_cases h : x ∈ T <;> simp [h]
    have hpos : 1 ≤ P.verts.length := by
      cases h : P.verts with
      | nil => exact absurd h P.ne_nil
      | cons _ _ => simp
    unfold SimplePath.len
    omega
  -- Step 2: union vertices outside `T` are bounded by `∑ (P.len - k)`.
  have hunion_out : ∀ (l : List (SimplePath G s t)),
      (((pathListUnion G l).filter (fun v => decide (v ∉ T))).length : Int) ≤
      sumIntList l (fun P => (P.len : Int) - (k : Int)) := by
    intro l; induction l with
    | nil =>
      simp only [pathListUnion, sumIntList, List.not_mem_nil, false_and, exists_false, decide_false]
      have hnil : ∀ xs : List V, xs.filter (fun _ => false) = [] := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
      rw [hnil]; simp
    | cons P rest ih =>
      simp only [sumIntList]
      have hsub_len : ((pathListUnion G (P :: rest)).filter (fun v => decide (v ∉ T))).length ≤
          (P.verts.filter (fun v => decide (v ∉ T))).length +
          ((pathListUnion G rest).filter (fun v => decide (v ∉ T))).length := by
        let pP : V → Bool := fun v => decide (v ∈ P.verts ∧ v ∉ T)
        let pR : V → Bool := fun v => decide ((∃ Q ∈ rest, v ∈ Q.verts) ∧ v ∉ T)
        have h1 : ((pathListUnion G (P :: rest)).filter (fun v => decide (v ∉ T))).length ≤
            (G.verts.filter (fun v => pP v || pR v)).length := by
          apply nodup_subset_len (filter_nodup (filter_nodup G.nodup _) _)
          intro v hv
          rw [List.mem_filter] at hv; rcases hv with ⟨hu, hvT⟩
          rw [List.mem_filter] at hu; rcases hu with ⟨hvG, hex⟩
          simp only [decide_eq_true_eq] at hvT hex
          rw [List.mem_filter]; refine ⟨hvG, ?_⟩
          rcases hex with ⟨Q, hQ, hvQ⟩
          rcases List.mem_cons.mp hQ with rfl | hQr
          · simp [pP, hvQ, hvT]
          · simp [pR, hvT]; right; exact ⟨Q, hQr, hvQ⟩
        have h2 := filter_or_le_add G.verts pP pR
        have h3 : (G.verts.filter pP).length ≤ (P.verts.filter (fun v => decide (v ∉ T))).length := by
          apply nodup_subset_len (filter_nodup G.nodup _)
          intro v hv; rw [List.mem_filter] at hv; simp only [pP, decide_eq_true_eq] at hv
          rw [List.mem_filter]; exact ⟨hv.2.1, decide_eq_true hv.2.2⟩
        have h4 : (G.verts.filter pR).length ≤ ((pathListUnion G rest).filter (fun v => decide (v ∉ T))).length := by
          apply nodup_subset_len (filter_nodup G.nodup _)
          intro v hv; rw [List.mem_filter] at hv; simp only [pR, decide_eq_true_eq] at hv
          rw [List.mem_filter, pathListUnion, List.mem_filter]
          exact ⟨⟨hv.1, decide_eq_true hv.2.1⟩, decide_eq_true hv.2.2⟩
        omega
      have hP := hP_out P
      omega
  -- Step 3: union vertices inside `T` have length `≤ T.length`.
  have hunion_in : ((pathListUnion G ps).filter (fun v => decide (v ∈ T))).length ≤ T.length := by
    apply nodup_subset_len (filter_nodup (filter_nodup G.nodup _) _)
    intro v hv; rw [List.mem_filter] at hv; exact of_decide_eq_true hv.2
  have hsplit := filter_len_add_not (pathListUnion G ps) (fun v => decide (v ∈ T))
  have hnot_eq : ((pathListUnion G ps).filter (fun v => !decide (v ∈ T))).length =
      ((pathListUnion G ps).filter (fun v => decide (v ∉ T))).length := by
    congr 1; apply List.filter_congr; intro x _
    by_cases h : x ∈ T <;> simp [h]
  have hout := hunion_out ps
  unfold packingScore
  omega

/-- Outgoing and incoming edge-flow totals on the split circulation network. -/
def outFlow (G : Graph V) (e : V → V → Nat) (u : V) : Nat :=
  BipartiteBalance.total G.verts (fun v => e u v)

def inFlow (G : Graph V) (e : V → V → Nat) (v : V) : Nat :=
  BipartiteBalance.total G.verts (fun u => e u v)

/-- Integral circulation in the split vertex-capacity network for `(G, s, t)`. -/
structure Circulation (G : Graph V) (s t : V) where
  free : V → Nat
  paid : V → Nat
  edge : V → V → Nat
  ret  : Nat
  free_cap : ∀ v, free v ≤ if v ≠ s ∧ v ≠ t then 1 else 0
  paid_int : ∀ v, ¬(v ≠ s ∧ v ≠ t) → paid v = 0
  edge_ok  : ∀ u v, (¬G.adj u v ∨ u = t ∨ v = s) → edge u v = 0
  bal_s    : outFlow G edge s = ret
  bal_t    : inFlow G edge t = ret
  bal_vin  : ∀ v, v ≠ s → v ≠ t → inFlow G edge v = free v + paid v
  bal_vout : ∀ v, v ≠ s → v ≠ t → outFlow G edge v = free v + paid v

def Circulation.zero (G : Graph V) (s t : V) : Circulation G s t where
  free := fun _ => 0
  paid := fun _ => 0
  edge := fun _ _ => 0
  ret  := 0
  free_cap := fun _ => Nat.zero_le _
  paid_int := fun _ _ => rfl
  edge_ok  := fun _ _ _ => rfl
  bal_s    := by
    unfold outFlow; have h : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => rw [total_cons, ih]
    exact h G.verts
  bal_t    := by
    unfold inFlow; have h : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => rw [total_cons, ih]
    exact h G.verts
  bal_vin  := fun _ _ _ => by
    unfold inFlow; have h : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => rw [total_cons, ih]
    exact h G.verts
  bal_vout := fun _ _ _ => by
    unfold outFlow; have h : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => rw [total_cons, ih]
    exact h G.verts

def Circulation.cost {G : Graph V} {s t : V} (f : Circulation G s t) (k : Nat) : Int :=
  (BipartiteBalance.total G.verts f.paid : Int) - ((k - 1 : Nat) : Int) * (f.ret : Int)

/-- Positive-edge directed reachability from `s` in a circulation `f`. -/
inductive PosReach {G : Graph V} {s t : V} (f : Circulation G s t) : V → V → Prop where
  | refl (v : V) : PosReach f v v
  | step {u v w : V} : 1 ≤ f.edge u v → PosReach f v w → PosReach f u w

theorem PosReach.trans {G : Graph V} {s t : V} {f : Circulation G s t} {u v w : V}
    (h1 : PosReach f u v) (h2 : PosReach f v w) : PosReach f u w := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact PosReach.step he (ih h2)

/-- If `f.ret ≥ 1`, there is a simple `s`--`t` path carrying positive `edge` flow on every arc. -/
theorem circulation_extract_path {G : Graph V} {s t : V} (hst : s ≠ t)
    (f : Circulation G s t) (hret : 1 ≤ f.ret) :
    ∃ P : SimplePath G s t,
      ∀ i : Nat, (h : i + 1 < P.verts.length) →
        1 ≤ f.edge (P.verts[i]'(by omega)) (P.verts[i + 1]'h) := by
  -- First show `PosReach f s t` by cut conservation across `R = {v | PosReach f s v}`!
  have hreach : PosReach f s t := by
    apply Classical.byContradiction; intro hnt
    let R := G.verts.filter (fun v => decide (PosReach f s v))
    have hsR : s ∈ R := List.mem_filter.mpr ⟨G.complete s, decide_eq_true (PosReach.refl s)⟩
    have hR_nd : R.Nodup := filter_nodup G.nodup _
    -- Every `u ∈ R` has `u ≠ t`!
    have hR_net : ∀ u ∈ R, u ≠ t := fun u hu h => by
      have hr : PosReach f s u := of_decide_eq_true (List.mem_filter.mp hu).2
      rw [h] at hr; exact hnt hr
    -- `inFlow G f.edge s = 0`:
    have hin_s : inFlow G f.edge s = 0 := by
      unfold inFlow
      have h0 : ∀ l : List V, BipartiteBalance.total l (fun u => f.edge u s) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a r ih => rw [total_cons, f.edge_ok a s (Or.inr (Or.inr rfl)), ih]
      exact h0 G.verts
    -- Sum of `outFlow` over `R` equals `f.ret +` sum of `inFlow` over `R`!
    have hsum_out_in : BipartiteBalance.total R (fun u => outFlow G f.edge u) =
        f.ret + BipartiteBalance.total R (fun u => inFlow G f.edge u) := by
      have haux : ∀ l : List V, l.Nodup → (∀ u ∈ l, u ≠ t) →
          BipartiteBalance.total l (fun u => outFlow G f.edge u) =
            (if s ∈ l then f.ret else 0) + BipartiteBalance.total l (fun u => inFlow G f.edge u) := by
        intro l; induction l with
        | nil => intro _ _; simp
        | cons a rest ih =>
          intro hnd hnt'
          rw [List.nodup_cons] at hnd
          have ihr := ih hnd.2 (fun u hu => hnt' u (List.Mem.tail a hu))
          rw [total_cons, total_cons, ihr]
          by_cases has : a = s
          · subst has
            have hns : a ∉ rest := hnd.1
            simp only [List.mem_cons, true_or, ↓reduceIte, hns, hin_s, f.bal_s]
          · have hat : a ≠ t := hnt' a (List.Mem.head rest)
            have heq : outFlow G f.edge a = inFlow G f.edge a := by
              rw [f.bal_vout a has hat, f.bal_vin a has hat]
            have hmem : (s ∈ a :: rest) ↔ (s ∈ rest) := by simp [Ne.symm has]
            by_cases hsr : s ∈ rest
            · simp only [hmem, hsr, ↓reduceIte]; omega
            · simp only [hmem, hsr, ↓reduceIte]; omega
      have := haux R hR_nd hR_net
      simpa [hsR] using this
    -- On the other hand, every arc leaving `R` with positive flow enters `R`!
    have hsum_le : BipartiteBalance.total R (fun u => outFlow G f.edge u) ≤
        BipartiteBalance.total R (fun v => inFlow G f.edge v) := by
      -- Express both sums via `sumNatList` and double-sum swap!
      have h1 : BipartiteBalance.total R (fun u => outFlow G f.edge u) =
          sumNatList R (fun u => sumNatList R (fun v => f.edge u v)) := by
        rw [← sumNatList_eq_total]
        apply sumNatList_congr; intro u hu
        have huR : PosReach f s u := of_decide_eq_true (List.mem_filter.mp hu).2
        unfold outFlow; rw [← sumNatList_eq_total]
        -- `G.verts` splits into `R` and outside `R` (where `f.edge u v = 0`)!
        have hfilt : ∀ l : List V, (∀ v ∈ l, ¬PosReach f s v → f.edge u v = 0) →
            sumNatList l (fun v => f.edge u v) =
            sumNatList (l.filter (fun v => decide (PosReach f s v))) (fun v => f.edge u v) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a rest ih =>
            intro hzero
            rw [List.filter_cons]; simp only [sumNatList]
            by_cases hp : PosReach f s a
            · simp only [hp, decide_true, ↓reduceIte, sumNatList]
              rw [ih (fun v hv => hzero v (List.Mem.tail a hv))]
            · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [hzero a (List.Mem.head rest) hp, Nat.zero_add]
              exact ih (fun v hv => hzero v (List.Mem.tail a hv))
        exact hfilt G.verts (fun v _ hnv =>
          Classical.byContradiction fun hne => hnv (huR.trans (PosReach.step (by omega) (PosReach.refl v))))
      have hswap : ∀ (l₁ l₂ : List V),
          sumNatList l₁ (fun u => sumNatList l₂ (fun v => f.edge u v)) =
          sumNatList l₂ (fun v => sumNatList l₁ (fun u => f.edge u v)) := by
        intro l₁ l₂; induction l₁ with
        | nil =>
          simp only [sumNatList]
          induction l₂ with | nil => rfl | cons _ _ ih2 => simp only [sumNatList]; rw [← ih2]
        | cons a r ih =>
          simp only [sumNatList, ih]
          clear ih
          induction l₂ with
          | nil => rfl
          | cons b s ihs => simp only [sumNatList]; omega
      have h2 : sumNatList R (fun v => sumNatList R (fun u => f.edge u v)) ≤
          BipartiteBalance.total R (fun v => inFlow G f.edge v) := by
        rw [← sumNatList_eq_total]
        apply sumNatList_le; intro v _
        unfold inFlow; rw [← sumNatList_eq_total]
        have hsub : ∀ l : List V,
            sumNatList (l.filter (fun u => decide (PosReach f s u))) (fun u => f.edge u v) ≤
            sumNatList l (fun u => f.edge u v) := by
          intro l; induction l with
          | nil => exact Nat.le_refl 0
          | cons a r ih =>
            rw [List.filter_cons]; simp only [sumNatList]
            by_cases hp : PosReach f s a
            · simp only [hp, decide_true, ↓reduceIte, sumNatList]; omega
            · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        exact hsub G.verts
      rw [h1, hswap]; exact h2
    omega
  -- Now erase loops from `PosReach f s t` to produce a `SimplePath G s t` of positive edges!
  have herase : ∀ {u w : V}, PosReach f u w →
      ∃ l : List V, ∃ hne : l ≠ [], l.Nodup ∧ l.head hne = u ∧ l.getLast hne = w ∧
        ∀ i : Nat, (h : i + 1 < l.length) → 1 ≤ f.edge (l[i]'(by omega)) (l[i + 1]'h) := by
    intro u w hr; induction hr with
    | refl v =>
      refine ⟨[v], by simp, (by simp), rfl, rfl, fun i hi => by simp at hi⟩
    | @step a b _ he _ ih =>
      rcases ih with ⟨l, hne, hnd, hhd, hlt, hedge⟩
      by_cases ha : a ∈ l
      · -- Take suffix of `l` starting at `a`!
        have hsuf : ∀ (xs : List V) (hxs : xs ≠ []), a ∈ xs → xs.Nodup →
            (∀ i, (h : i + 1 < xs.length) → 1 ≤ f.edge (xs[i]'(by omega)) (xs[i + 1]'h)) →
            ∃ suf : List V, ∃ hsuf : suf ≠ [], suf.Nodup ∧ suf.head hsuf = a ∧ suf.getLast hsuf = xs.getLast hxs ∧
              ∀ i, (h : i + 1 < suf.length) → 1 ≤ f.edge (suf[i]'(by omega)) (suf[i + 1]'h) := by
          intro xs; induction xs with
          | nil => intro h; exact absurd rfl h
          | cons c r ihr =>
            intro hxs hm hnd' he'
            rcases List.mem_cons.mp hm with rfl | hmr
            · exact ⟨a :: r, hxs, hnd', rfl, rfl, he'⟩
            · have hrne : r ≠ [] := fun h => by subst h; cases hmr
              rw [List.nodup_cons] at hnd'
              have he'' : ∀ i, (h : i + 1 < r.length) → 1 ≤ f.edge (r[i]'(by omega)) (r[i + 1]'h) :=
                fun i hi => he' (i + 1) (by simp at hi ⊢; omega)
              rcases ihr hrne hmr hnd'.2 he'' with ⟨suf, hs, hnd2, hhd2, hlt2, he2⟩
              refine ⟨suf, hs, hnd2, hhd2, ?_, he2⟩
              rw [hlt2]; cases r with | nil => exact absurd rfl hrne | cons _ _ => rfl
        rcases hsuf l hne ha hnd hedge with ⟨suf, hs, hnd2, hhd2, hlt2, he2⟩
        exact ⟨suf, hs, hnd2, hhd2, by rw [hlt2, hlt], he2⟩
      · refine ⟨a :: l, by simp, List.nodup_cons.mpr ⟨ha, hnd⟩, rfl, ?_, ?_⟩
        · cases hl : l with
          | nil => exact absurd hl hne
          | cons c cs => simp only [List.getLast_cons_cons]; simpa [hl] using hlt
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h0 : l[0]'(by simp at hi; omega) = b := by
              rw [← List.head_eq_getElem hne]; exact hhd
            rw [h0]; exact he
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hedge i' (by simp at hi; omega)
  rcases herase hreach with ⟨l, hne, hnd, hhd, hlt, hedge⟩
  have hadj : ∀ i : Nat, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h) := by
    intro i hi
    have h1 := hedge i hi
    exact Classical.byContradiction fun hna => by
      have := f.edge_ok _ _ (Or.inl hna); omega
  exact ⟨{ verts := l, ne_nil := hne, nodup := hnd, head_eq := hhd, last_eq := hlt, adj_chain := hadj }, hedge⟩

/-- Helper: indicator of whether directed edge `(u, v)` is a consecutive edge of `P`. -/
def onPathEdge {G : Graph V} {s t : V} (P : SimplePath G s t) (u v : V) : Prop :=
  ∃ i : Nat, ∃ h : i + 1 < P.verts.length, P.verts[i]'(by omega) = u ∧ P.verts[i + 1]'h = v

/-- Internal vertices of a simple path `P` are `P.verts.filter (v ≠ s ∧ v ≠ t)`. -/
def intUnion (G : Graph V) (s t : V) (ps : List (SimplePath G s t)) : List V :=
  G.verts.filter (fun v => decide (v ≠ s ∧ v ≠ t ∧ ∃ P ∈ ps, v ∈ P.verts))

/-- Subtract 1 unit of flow along a positive-edge simple `s`--`t` path `P` (decrementing `paid` before `free`). -/
theorem circulation_peel_path {G : Graph V} {s t : V} (hst : s ≠ t)
    (f : Circulation G s t) (hret : 1 ≤ f.ret)
    (P : SimplePath G s t)
    (hP : ∀ i : Nat, (h : i + 1 < P.verts.length) →
      1 ≤ f.edge (P.verts[i]'(by omega)) (P.verts[i + 1]'h)) :
    ∃ f' : Circulation G s t,
      f'.ret + 1 = f.ret ∧
      (∀ v, f'.free v ≤ f.free v ∧ f'.paid v ≤ f.paid v) ∧
      (∀ v, v ≠ s → v ≠ t → v ∈ P.verts → 1 ≤ f.free v + f.paid v) ∧
      (∀ v, v ≠ s → v ≠ t → v ∈ P.verts → f.paid v = 0 → f'.free v = 0 ∧ f'.paid v = 0) ∧
      BipartiteBalance.total G.verts f'.paid +
        (G.verts.filter (fun v => decide (v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v))).length =
        BipartiteBalance.total G.verts f.paid := by
  have hP_pos : 2 ≤ P.verts.length := by
    cases h : P.verts with
    | nil => exact absurd h P.ne_nil
    | cons a r =>
      cases r with
      | nil =>
        have hs : a = s := by simpa [h] using P.head_eq
        have ht : a = t := by simpa [h] using P.last_eq
        exact absurd (hs.symm.trans ht) hst
      | cons _ _ => simp
  -- Every vertex `u` has at most one outgoing edge on `P`, and exact out/in degree on `P`!
  have hout_onP : ∀ u : V,
      BipartiteBalance.total G.verts (fun v => if onPathEdge P u v then 1 else 0) =
        if u ∈ P.verts ∧ u ≠ t then 1 else 0 := by
    intro u
    rw [← sumNatList_eq_total]
    have hidx : ∀ v : V, onPathEdge P u v ↔
        ∃ i : Nat, ∃ h : i + 1 < P.verts.length, P.verts[i]'(by omega) = u ∧ P.verts[i + 1]'h = v :=
      fun _ => Iff.rfl
    by_cases hu : u ∈ P.verts ∧ u ≠ t
    · rcases List.mem_iff_getElem.mp hu.1 with ⟨i, hi, hui⟩
      have hi1 : i + 1 < P.verts.length := by
        by_cases hlast : i + 1 = P.verts.length
        · exfalso; apply hu.2; rw [← hui]
          have hlt := P.last_eq
          rw [List.getLast_eq_getElem] at hlt
          have hi_eq : i = P.verts.length - 1 := by omega
          simpa [hi_eq] using hlt
        · omega
      let w := P.verts[i + 1]'hi1
      have huniq : ∀ v : V, onPathEdge P u v ↔ v = w := by
        intro v; constructor
        · rintro ⟨j, hj, huj, hvj⟩
          have hij : j = i := nodup_mem_unique P.nodup (by omega) hi (huj.trans hui.symm)
          subst hij; exact hvj.symm
        · rintro rfl; exact ⟨i, hi1, hui, rfl⟩
      have hsum1 : sumNatList G.verts (fun v => if onPathEdge P u v then 1 else 0) = 1 := by
        have hc : sumNatList G.verts (fun v => if onPathEdge P u v then 1 else 0) =
            sumNatList G.verts (fun v => if v = w then 1 else 0) :=
          sumNatList_congr fun v _ => by
            by_cases h : v = w
            · subst h
              rw [ite_eq_left_iff.mpr (fun hn => absurd ((huniq w).mpr rfl) hn),
                  ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
            · have hno : ¬onPathEdge P u v := fun hm => h ((huniq v).mp hm)
              simp [h, hno]
        rw [hc]; exact sumNatList_indicator G.nodup (G.complete w) 1
      simp [hu, hsum1]
    · have hnone : ∀ v : V, ¬onPathEdge P u v := by
        intro v ⟨i, hi, hui, _⟩
        apply hu; refine ⟨hui ▸ List.getElem_mem (by omega), ?_⟩
        intro hut
        have hlast : P.verts[P.verts.length - 1]'(by omega) = t := by
          rw [← List.getLast_eq_getElem P.ne_nil]; exact P.last_eq
        have heq := nodup_mem_unique P.nodup (by omega) (by omega) (hui.trans (hut.trans hlast.symm))
        omega
      have h0 : ∀ l : List V, sumNatList l (fun v => if onPathEdge P u v then 1 else 0) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a r ih => simp [sumNatList, hnone a, ih]
      simp [hu, h0 G.verts]
  have hin_onP : ∀ v : V,
      BipartiteBalance.total G.verts (fun u => if onPathEdge P u v then 1 else 0) =
        if v ∈ P.verts ∧ v ≠ s then 1 else 0 := by
    intro v
    rw [← sumNatList_eq_total]
    by_cases hv : v ∈ P.verts ∧ v ≠ s
    · rcases List.mem_iff_getElem.mp hv.1 with ⟨j, hj, hvj⟩
      have hj0 : 1 ≤ j := by
        by_cases hz : j = 0
        · exfalso; apply hv.2; subst hz; rw [← hvj]
          have := P.head_eq; rw [List.head_eq_getElem] at this; exact this
        · omega
      let w := P.verts[j - 1]'(by omega)
      have huniq : ∀ u : V, onPathEdge P u v ↔ u = w := by
        intro u; constructor
        · rintro ⟨i, hi, hui, hvi⟩
          have hij : i + 1 = j := nodup_mem_unique P.nodup hi hj (hvi.trans hvj.symm)
          have : i = j - 1 := by omega
          subst this; exact hui.symm
        · rintro rfl; exact ⟨j - 1, by omega, rfl, by simpa [show j - 1 + 1 = j by omega] using hvj⟩
      have hsum1 : sumNatList G.verts (fun u => if onPathEdge P u v then 1 else 0) = 1 := by
        have hc : sumNatList G.verts (fun u => if onPathEdge P u v then 1 else 0) =
            sumNatList G.verts (fun u => if u = w then 1 else 0) :=
          sumNatList_congr fun u _ => by
            by_cases h : u = w
            · subst h
              rw [ite_eq_left_iff.mpr (fun hn => absurd ((huniq w).mpr rfl) hn),
                  ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
            · have hno : ¬onPathEdge P u v := fun hm => h ((huniq u).mp hm)
              simp [h, hno]
        rw [hc]; exact sumNatList_indicator G.nodup (G.complete w) 1
      simp [hv, hsum1]
    · have hnone : ∀ u : V, ¬onPathEdge P u v := by
        intro u ⟨i, hi, _, hvi⟩
        apply hv; refine ⟨hvi ▸ List.getElem_mem hi, ?_⟩
        intro hvs
        have hhd : P.verts[0]'(by omega) = s := by
          rw [← List.head_eq_getElem P.ne_nil]; exact P.head_eq
        have heq := nodup_mem_unique P.nodup hi (by omega) (hvi.trans (hvs.trans hhd.symm))
        omega
      have h0 : ∀ l : List V, sumNatList l (fun u => if onPathEdge P u v then 1 else 0) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a r ih => simp [sumNatList, hnone a, ih]
      simp [hv, h0 G.verts]
  -- Every internal vertex of `P` has `f.free v + f.paid v ≥ 1`!
  have hint_pos : ∀ v, v ≠ s → v ≠ t → v ∈ P.verts → 1 ≤ f.free v + f.paid v := by
    intro v hvs hvt hvP
    have hout := hout_onP v
    have hle : BipartiteBalance.total G.verts (fun w => if onPathEdge P v w then 1 else 0) ≤ outFlow G f.edge v := by
      unfold outFlow; rw [← sumNatList_eq_total, ← sumNatList_eq_total]
      apply sumNatList_le; intro w _
      by_cases h : onPathEdge P v w
      · rcases h with ⟨i, hi, hui, hwi⟩
        simp only [show onPathEdge P v w from ⟨i, hi, hui, hwi⟩, ↓reduceIte]
        have := hP i hi; rwa [hui, hwi] at this
      · simp [h]
    rw [f.bal_vout v hvs hvt] at hle
    have hcond : v ∈ P.verts ∧ v ≠ t := ⟨hvP, hvt⟩
    rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)] at hout
    omega
  -- Define peeled circulation `f'`!
  let edge' : V → V → Nat := fun u v => if onPathEdge P u v then f.edge u v - 1 else f.edge u v
  let paid' : V → Nat := fun v =>
    if v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v then f.paid v - 1 else f.paid v
  let free' : V → Nat := fun v =>
    if v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ f.paid v = 0 then f.free v - 1 else f.free v
  have hsub_tot : ∀ (l : List V) (a b : V → Nat), (∀ x ∈ l, b x ≤ a x) →
      BipartiteBalance.total l (fun x => a x - b x) + BipartiteBalance.total l b = BipartiteBalance.total l a := by
    intro l a b hle; induction l with
    | nil => rfl
    | cons x r ih =>
      rw [total_cons, total_cons, total_cons]
      have hx := hle x (List.Mem.head r)
      have ihr := ih (fun y hy => hle y (List.Mem.tail x hy))
      omega
  have hout' : ∀ u, outFlow G edge' u + (if u ∈ P.verts ∧ u ≠ t then 1 else 0) = outFlow G f.edge u := by
    intro u; rw [← hout_onP u]; unfold outFlow
    have heq : (fun v => edge' u v) = (fun v => f.edge u v - (if onPathEdge P u v then 1 else 0)) := by
      funext v; dsimp only [edge']; by_cases h : onPathEdge P u v <;> simp [h]
    rw [heq]; apply hsub_tot; intro v _
    by_cases h : onPathEdge P u v
    · rcases h with ⟨i, hi, hui, hvi⟩
      simp only [show onPathEdge P u v from ⟨i, hi, hui, hvi⟩, ↓reduceIte]
      have := hP i hi; rwa [hui, hvi] at this
    · simp [h]
  have hin' : ∀ v, inFlow G edge' v + (if v ∈ P.verts ∧ v ≠ s then 1 else 0) = inFlow G f.edge v := by
    intro v; rw [← hin_onP v]; unfold inFlow
    have heq : (fun u => edge' u v) = (fun u => f.edge u v - (if onPathEdge P u v then 1 else 0)) := by
      funext u; dsimp only [edge']; by_cases h : onPathEdge P u v <;> simp [h]
    rw [heq]; apply hsub_tot; intro u _
    by_cases h : onPathEdge P u v
    · rcases h with ⟨i, hi, hui, hvi⟩
      simp only [show onPathEdge P u v from ⟨i, hi, hui, hvi⟩, ↓reduceIte]
      have := hP i hi; rwa [hui, hvi] at this
    · simp [h]
  let f' : Circulation G s t := {
    free := free'
    paid := paid'
    edge := edge'
    ret  := f.ret - 1
    free_cap := fun v => by
      dsimp only [free']; have hc := f.free_cap v
      split <;> omega
    paid_int := fun v h => by
      dsimp only [paid']; have hp := f.paid_int v h
      split <;> omega
    edge_ok := fun u v h => by
      dsimp only [edge']; have he := f.edge_ok u v h
      split <;> omega
    bal_s := by
      have h1 := hout' s
      have hsP : s ∈ P.verts ∧ s ≠ t := ⟨P.mem_head, hst⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hsP hn), f.bal_s] at h1
      omega
    bal_t := by
      have h1 := hin' t
      have htP : t ∈ P.verts ∧ t ≠ s := ⟨P.mem_last, Ne.symm hst⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd htP hn), f.bal_t] at h1
      omega
    bal_vin := fun v hvs hvt => by
      have h1 := hin' v; rw [f.bal_vin v hvs hvt] at h1
      dsimp only [free', paid']
      by_cases hvP : v ∈ P.verts
      · have hpos := hint_pos v hvs hvt hvP
        have hcond : v ∈ P.verts ∧ v ≠ s := ⟨hvP, hvs⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)] at h1
        by_cases hp : f.paid v = 0
        · have hc1 : v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ f.paid v = 0 := ⟨hvs, hvt, hvP, hp⟩
          have hc2 : ¬(v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v) := fun h => by omega
          rw [ite_eq_left_iff.mpr (fun hn => absurd hc1 hn), ite_eq_right_iff.mpr (fun h => absurd h hc2)]
          omega
        · have hc1 : ¬(v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ f.paid v = 0) := fun h => hp h.2.2.2
          have hc2 : v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v := ⟨hvs, hvt, hvP, by omega⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), ite_eq_left_iff.mpr (fun hn => absurd hc2 hn)]
          omega
      · simp [hvP] at h1 ⊢; exact h1
    bal_vout := fun v hvs hvt => by
      have h1 := hout' v; rw [f.bal_vout v hvs hvt] at h1
      dsimp only [free', paid']
      by_cases hvP : v ∈ P.verts
      · have hpos := hint_pos v hvs hvt hvP
        have hcond : v ∈ P.verts ∧ v ≠ t := ⟨hvP, hvt⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)] at h1
        by_cases hp : f.paid v = 0
        · have hc1 : v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ f.paid v = 0 := ⟨hvs, hvt, hvP, hp⟩
          have hc2 : ¬(v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v) := fun h => by omega
          rw [ite_eq_left_iff.mpr (fun hn => absurd hc1 hn), ite_eq_right_iff.mpr (fun h => absurd h hc2)]
          omega
        · have hc1 : ¬(v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ f.paid v = 0) := fun h => hp h.2.2.2
          have hc2 : v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v := ⟨hvs, hvt, hvP, by omega⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), ite_eq_left_iff.mpr (fun hn => absurd hc2 hn)]
          omega
      · simp [hvP] at h1 ⊢; exact h1
  }
  refine ⟨f', by dsimp only [f']; omega, ?_, hint_pos, ?_, ?_⟩
  · intro v; dsimp only [f', free', paid']; constructor <;> (split <;> omega)
  · intro v hvs hvt hvP hp0
    have hfc := f.free_cap v
    have hi : v ≠ s ∧ v ≠ t := ⟨hvs, hvt⟩
    rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn)] at hfc
    have hc1 : v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ f.paid v = 0 := ⟨hvs, hvt, hvP, hp0⟩
    have hc2 : ¬(v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v) := fun h => by omega
    dsimp only [f', free', paid']
    rw [ite_eq_left_iff.mpr (fun hn => absurd hc1 hn), ite_eq_right_iff.mpr (fun h => absurd h hc2)]
    omega
  · dsimp only [f', paid']
    let hpred : V → Bool := fun v => decide (v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v)
    change BipartiteBalance.total G.verts (fun v => if v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v then f.paid v - 1 else f.paid v) +
      (G.verts.filter hpred).length = BipartiteBalance.total G.verts f.paid
    rw [← sumNatList_filter_one G.verts hpred, sumNatList_eq_total]
    have heq : (fun v => if v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v then f.paid v - 1 else f.paid v) =
        (fun v => f.paid v - (if hpred v then 1 else 0)) := by
      funext v; dsimp only [hpred]; by_cases h : v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v <;> simp [h]
    rw [heq]
    apply hsub_tot; intro v _
    dsimp only [hpred]
    by_cases h : v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v
    · simp [h]
    · simp [h]

/-- Exact path decomposition of any integral circulation `f`: extracts `f.ret` simple `s`--`t` paths
    covering `intUnion` with `|intUnion| + total paid ≥ ∑ (P.len - 1)`. -/
theorem circulation_decompose {G : Graph V} {s t : V} (hst : s ≠ t) :
    ∀ (r : Nat) (f : Circulation G s t), f.ret = r →
      ∃ ps : List (SimplePath G s t),
        ps.length = r ∧
        (∀ P ∈ ps, ∀ v ∈ P.verts, v ≠ s → v ≠ t → 1 ≤ f.free v + f.paid v) ∧
        sumNatList ps (fun P => P.len - 1) ≤
          (intUnion G s t ps).length + BipartiteBalance.total G.verts f.paid := by
  intro r; induction r with
  | zero =>
    intro f _
    refine ⟨[], rfl, (fun _ h => by cases h), ?_⟩
    simp [sumNatList]
  | succ r ih =>
    intro f hret
    rcases circulation_extract_path hst f (by omega) with ⟨P, hP⟩
    rcases circulation_peel_path hst f (by omega) P hP with ⟨f', hf'ret, hle, hintP, hfree0, hpaid_eq⟩
    rcases ih f' (by omega) with ⟨ps', hps'len, hps'pos, hps'bd⟩
    refine ⟨P :: ps', by simp [hps'len], ?_, ?_⟩
    · intro Q hQ v hvQ hvs hvt
      rcases List.mem_cons.mp hQ with rfl | hQr
      · exact hintP v hvs hvt hvQ
      · have h1 := hps'pos Q hQr v hvQ hvs hvt
        have h2 := hle v; omega
    · simp only [sumNatList]
      -- Partition internal vertices of `P` into `A_paid` (`1 ≤ f.paid v`) and `A_free` (`f.paid v = 0`).
      let pIntP : V → Bool := fun v => decide (v ≠ s ∧ v ≠ t ∧ v ∈ P.verts)
      let pPaid : V → Bool := fun v => decide (v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ 1 ≤ f.paid v)
      let pFree : V → Bool := fun v => decide (v ≠ s ∧ v ≠ t ∧ v ∈ P.verts ∧ f.paid v = 0)
      let pU'   : V → Bool := fun v => decide (v ≠ s ∧ v ≠ t ∧ ∃ Q ∈ ps', v ∈ Q.verts)
      let pU    : V → Bool := fun v => decide (v ≠ s ∧ v ≠ t ∧ ∃ Q ∈ (P :: ps'), v ∈ Q.verts)
      -- Count internal vertices of `P`: `(G.verts.filter pIntP).length = P.len - 1`!
      have hIntP_len : (G.verts.filter pIntP).length = P.len - 1 := by
        have h1 : (G.verts.filter pIntP).length = (P.verts.filter (fun v => decide (v ≠ s ∧ v ≠ t))).length := by
          apply nodup_length_eq_of_iff (filter_nodup G.nodup _) (filter_nodup P.nodup _)
          intro v; simp only [List.mem_filter, pIntP, decide_eq_true_eq]
          constructor
          · rintro ⟨_, h1, h2, h3⟩; exact ⟨h3, h1, h2⟩
          · rintro ⟨h3, h1, h2⟩; exact ⟨G.complete v, h1, h2, h3⟩
        rw [h1]
        have h2 := count_ne_pair P.nodup hst P.mem_head P.mem_last
        unfold SimplePath.len; omega
      -- `pIntP` splits cleanly into `pPaid` and `pFree`:
      have hsplit_P : (G.verts.filter pPaid).length + (G.verts.filter pFree).length =
          (G.verts.filter pIntP).length := by
        have haux : ∀ l : List V, (l.filter pPaid).length + (l.filter pFree).length =
            (l.filter pIntP).length := by
          intro l; induction l with
          | nil => rfl
          | cons a rest ih =>
            rw [List.filter_cons, List.filter_cons, List.filter_cons]
            by_cases hi : a ≠ s ∧ a ≠ t ∧ a ∈ P.verts
            · by_cases hp0 : f.paid a = 0
              · have h1 : pIntP a = true := decide_eq_true hi
                have h2 : pPaid a = false := decide_eq_false (fun h => by omega)
                have h3 : pFree a = true := decide_eq_true ⟨hi.1, hi.2.1, hi.2.2, hp0⟩
                simp [h1, h2, h3]; omega
              · have h1 : pIntP a = true := decide_eq_true hi
                have h2 : pPaid a = true := decide_eq_true ⟨hi.1, hi.2.1, hi.2.2, by omega⟩
                have h3 : pFree a = false := decide_eq_false (fun h => hp0 h.2.2.2)
                simp [h1, h2, h3]; omega
            · have h1 : pIntP a = false := decide_eq_false hi
              have h2 : pPaid a = false := decide_eq_false (fun h => hi ⟨h.1, h.2.1, h.2.2.1⟩)
              have h3 : pFree a = false := decide_eq_false (fun h => hi ⟨h.1, h.2.1, h.2.2.1⟩)
              simp [h1, h2, h3]; omega
        exact haux G.verts
      -- `pU'` and `pFree` are DISJOINT and both imply `pU`!
      have hunion_add : (G.verts.filter pU').length + (G.verts.filter pFree).length ≤
          (G.verts.filter pU).length := by
        apply filter_len_disjoint_add G.verts pU' pFree pU
        · intro v _ hv
          simp only [pU', pU, decide_eq_true_eq] at hv ⊢
          rcases hv with ⟨h1, h2, Q, hQ, hvQ⟩
          exact ⟨h1, h2, Q, List.Mem.tail P hQ, hvQ⟩
        · intro v _ hv
          simp only [pFree, pU, decide_eq_true_eq] at hv ⊢
          exact ⟨hv.1, hv.2.1, P, List.Mem.head ps', hv.2.2.1⟩
        · intro v _ hv
          simp only [pU', decide_eq_true_eq] at hv
          simp only [pFree, decide_eq_false_iff_not]
          rintro ⟨h1, h2, hvP, hp0⟩
          rcases hv with ⟨_, _, Q, hQ, hvQ⟩
          have hpos := hps'pos Q hQ v hvQ h1 h2
          have hfz := hfree0 v h1 h2 hvP hp0
          omega
      change BipartiteBalance.total G.verts f'.paid + (G.verts.filter pPaid).length = BipartiteBalance.total G.verts f.paid at hpaid_eq
      change sumNatList ps' (fun P => P.len - 1) ≤ (G.verts.filter pU').length + BipartiteBalance.total G.verts f'.paid at hps'bd
      change P.len - 1 + sumNatList ps' (fun P => P.len - 1) ≤ (G.verts.filter pU).length + BipartiteBalance.total G.verts f.paid
      omega

/-- Global lower bound on circulation cost: `-(|V(G)| : Int) ≤ f.cost k`. -/
theorem circulation_cost_lower_bound {G : Graph V} {s t : V} {d k : Nat}
    (hst : s ≠ t) (hd : HasDist G s t d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (f : Circulation G s t) :
    -(G.verts.length : Int) ≤ f.cost k := by
  rcases circulation_decompose hst f.ret f rfl with ⟨ps, hlen, _, hbd⟩
  have hsum_ge : f.ret * (k - 1) ≤ sumNatList ps (fun P => P.len - 1) := by
    have h1 : ∀ P ∈ ps, k - 1 ≤ P.len - 1 := by
      intro P _
      have hdl := hd.2 P.len (simplePath_to_walkLen P)
      omega
    have h2 : sumNatList ps (fun _ => k - 1) ≤ sumNatList ps (fun P => P.len - 1) :=
      sumNatList_le h1
    have h3 : ∀ l : List (SimplePath G s t), sumNatList l (fun _ => k - 1) = l.length * (k - 1) := by
      intro l; induction l with
      | nil => simp [sumNatList]
      | cons _ r ih => simp only [sumNatList, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [h3, hlen] at h2; exact h2
  have hu_le : (intUnion G s t ps).length ≤ G.verts.length :=
    nodup_subset_len (filter_nodup G.nodup _) (fun v hv => (List.mem_filter.mp hv).1)
  unfold Circulation.cost
  have hmul : ((k - 1 : Nat) : Int) * (f.ret : Int) = ((f.ret * (k - 1) : Nat) : Int) := by
    rw [Nat.mul_comm]; rfl
  rw [hmul]; omega

/-- From any circulation `f` we obtain a path list with `2 - f.cost k ≤ packingScore G k ps`. -/
theorem circulation_to_packingScore {G : Graph V} {s t : V} {d k : Nat}
    (hst : s ≠ t) (hd : HasDist G s t d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (f : Circulation G s t) :
    ∃ ps : List (SimplePath G s t), 2 - f.cost k ≤ packingScore G k ps := by
  by_cases hret : f.ret = 0
  · -- Zero return flow: `f.cost k ≥ 0`, so a single shortest `s`--`t` path has score `k + 1 ≥ 2 ≥ 2 - f.cost k`!
    rcases walkLen_to_simplePath d hd.1 with ⟨P, hPlen⟩
    refine ⟨[P], ?_⟩
    have hu_eq : (pathListUnion G [P]).length = P.verts.length := by
      apply nodup_length_eq_of_iff (filter_nodup G.nodup _) P.nodup
      intro v; simp only [List.mem_filter, List.mem_singleton, exists_eq_left, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨G.complete v, h⟩⟩
    have hpos : 1 ≤ P.verts.length := by
      cases h : P.verts with | nil => exact absurd h P.ne_nil | cons _ _ => simp
    have hcost_nn : (0 : Int) ≤ f.cost k := by unfold Circulation.cost; simp [hret]
    unfold packingScore SimplePath.len at *; simp only [sumIntList, hu_eq]; omega
  · -- Positive return flow: decompose into `f.ret ≥ 1` simple `s`--`t` paths!
    rcases circulation_decompose hst f.ret f rfl with ⟨ps, hlen, _, hbd⟩
    refine ⟨ps, ?_⟩
    have hne : ps ≠ [] := fun h => hret (by rw [← hlen, h]; rfl)
    obtain ⟨P0, hP0⟩ : ∃ P0, P0 ∈ ps := by
      cases ps with | nil => exact absurd rfl hne | cons P _ => exact ⟨P, List.Mem.head _⟩
    -- `(pathListUnion G ps).length = (intUnion G s t ps).length + 2` (since `s, t` both belong to `P0`!)
    have hu_eq : (pathListUnion G ps).length = (intUnion G s t ps).length + 2 := by
      let pAll : V → Bool := fun v => decide (∃ P ∈ ps, v ∈ P.verts)
      let pInt : V → Bool := fun v => decide (v ≠ s ∧ v ≠ t ∧ ∃ P ∈ ps, v ∈ P.verts)
      have hsAll : pAll s = true := decide_eq_true ⟨P0, hP0, P0.mem_head⟩
      have htAll : pAll t = true := decide_eq_true ⟨P0, hP0, P0.mem_last⟩
      exact filter_drop_two G.nodup hst (G.complete s) (G.complete t) hsAll htAll
        (decide_eq_false (fun h => h.1 rfl)) (decide_eq_false (fun h => h.2.1 rfl))
        (fun x _ hxs hxt => by simp [hxs, hxt])
    -- Rewrite `sumIntList ps (P.len - k)` in terms of `sumNatList ps (P.len - 1)`!
    have hsum_eq : sumIntList ps (fun P => (P.len : Int) - (k : Int)) =
        (sumNatList ps (fun P => P.len - 1) : Int) - ((k - 1 : Nat) : Int) * (f.ret : Int) := by
      have haux : ∀ l : List (SimplePath G s t),
          sumIntList l (fun P => (P.len : Int) - (k : Int)) =
            (sumNatList l (fun P => P.len - 1) : Int) - ((k - 1 : Nat) : Int) * (l.length : Int) := by
        intro l; induction l with
        | nil => simp [sumIntList, sumNatList]
        | cons P r ih =>
          have hPge : 1 ≤ P.len := by
            have := hd.2 P.len (simplePath_to_walkLen P); omega
          simp only [sumIntList, sumNatList, List.length_cons, ih]
          have hlen1 : ((r.length + 1 : Nat) : Int) = (r.length : Int) + 1 := by omega
          rw [hlen1, Int.mul_add, Int.mul_one]; omega
      rw [haux ps, hlen]
    unfold packingScore Circulation.cost
    rw [hu_eq, hsum_eq]; omega

/-! ### Split Network Nodes, Residual Arcs, Negative-Cycle Augmentation, and Bellman-Ford -/

inductive NetNode (V : Type) where
  | src : NetNode V
  | snk : NetNode V
  | vin (v : V) : NetNode V
  | vout (v : V) : NetNode V
  deriving DecidableEq

def nodeIn (s t v : V) : NetNode V :=
  if v = t then .snk else if v = s then .src else .vin v

def nodeOut (s t v : V) : NetNode V :=
  if v = s then .src else if v = t then .snk else .vout v

def allNetNodes (G : Graph V) (s t : V) : List (NetNode V) :=
  let intV := G.verts.filter (fun v => decide (v ≠ s ∧ v ≠ t))
  .src :: .snk :: (intV.map NetNode.vin ++ intV.map NetNode.vout)

inductive ResArc (V : Type) where
  | freeFwd (v : V) : ResArc V
  | freeBwd (v : V) : ResArc V
  | paidFwd (v : V) : ResArc V
  | paidBwd (v : V) : ResArc V
  | edgeFwd (u v : V) : ResArc V
  | edgeBwd (u v : V) : ResArc V
  | retFwd : ResArc V
  | retBwd : ResArc V
  deriving DecidableEq

def ResArc.fromNode (s t : V) : ResArc V → NetNode V
  | .freeFwd v => .vin v
  | .freeBwd v => .vout v
  | .paidFwd v => .vin v
  | .paidBwd v => .vout v
  | .edgeFwd u _ => nodeOut s t u
  | .edgeBwd _ v => nodeIn s t v
  | .retFwd => .snk
  | .retBwd => .src

def ResArc.toNode (s t : V) : ResArc V → NetNode V
  | .freeFwd v => .vout v
  | .freeBwd v => .vin v
  | .paidFwd v => .vout v
  | .paidBwd v => .vin v
  | .edgeFwd _ v => nodeIn s t v
  | .edgeBwd u _ => nodeOut s t u
  | .retFwd => .src
  | .retBwd => .snk

def ResArc.cost (k : Nat) : ResArc V → Int
  | .freeFwd _ => 0
  | .freeBwd _ => 0
  | .paidFwd _ => 1
  | .paidBwd _ => -1
  | .edgeFwd _ _ => 0
  | .edgeBwd _ _ => 0
  | .retFwd => -((k - 1 : Nat) : Int)
  | .retBwd => ((k - 1 : Nat) : Int)

def ResArc.avail {G : Graph V} {s t : V} (f : Circulation G s t) : ResArc V → Prop
  | .freeFwd v => v ≠ s ∧ v ≠ t ∧ f.free v = 0
  | .freeBwd v => v ≠ s ∧ v ≠ t ∧ 1 ≤ f.free v
  | .paidFwd v => v ≠ s ∧ v ≠ t
  | .paidBwd v => v ≠ s ∧ v ≠ t ∧ 1 ≤ f.paid v
  | .edgeFwd u v => G.adj u v ∧ u ≠ t ∧ v ≠ s
  | .edgeBwd u v => G.adj u v ∧ u ≠ t ∧ v ≠ s ∧ 1 ≤ f.edge u v
  | .retFwd => True
  | .retBwd => 1 ≤ f.ret

/-- Explicit finite enumeration of all available residual arcs for `f`. -/
def allResArcs (G : Graph V) (s t : V) (f : Circulation G s t) : List (ResArc V) :=
  let intV := G.verts.filter (fun v => decide (v ≠ s ∧ v ≠ t))
  let pairs := G.verts.flatMap (fun u => G.verts.map (fun v => (u, v)))
  let cand : List (ResArc V) :=
    intV.map ResArc.freeFwd ++
    intV.map ResArc.freeBwd ++
    intV.map ResArc.paidFwd ++
    intV.map ResArc.paidBwd ++
    pairs.map (fun p => ResArc.edgeFwd p.1 p.2) ++
    pairs.map (fun p => ResArc.edgeBwd p.1 p.2) ++
    [.retFwd, .retBwd]
  cand.filter (fun a => decide (a.avail f))

theorem mem_allResArcs_iff {G : Graph V} {s t : V} (f : Circulation G s t) (a : ResArc V) :
    a ∈ allResArcs G s t f ↔ a.avail f := by
  unfold allResArcs
  rw [List.mem_filter]
  constructor
  · intro h; exact of_decide_eq_true h.2
  · intro ha; refine ⟨?_, decide_eq_true ha⟩
    cases a with
    | freeFwd v =>
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      left; left; left; left; left; left; exact ⟨v, ⟨G.complete v, ha.1, ha.2.1⟩, rfl⟩
    | freeBwd v =>
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      left; left; left; left; left; right; exact ⟨v, ⟨G.complete v, ha.1, ha.2.1⟩, rfl⟩
    | paidFwd v =>
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      left; left; left; left; right; exact ⟨v, ⟨G.complete v, ha.1, ha.2⟩, rfl⟩
    | paidBwd v =>
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      left; left; left; right; exact ⟨v, ⟨G.complete v, ha.1, ha.2.1⟩, rfl⟩
    | edgeFwd u v =>
      simp only [List.mem_append, List.mem_map, List.mem_flatMap]
      left; left; right; exact ⟨(u, v), ⟨u, G.complete u, v, G.complete v, rfl⟩, rfl⟩
    | edgeBwd u v =>
      simp only [List.mem_append, List.mem_map, List.mem_flatMap]
      left; right; exact ⟨(u, v), ⟨u, G.complete u, v, G.complete v, rfl⟩, rfl⟩
    | retFwd => simp
    | retBwd => simp

theorem avail_endpoints_mem {G : Graph V} {s t : V} (hst : s ≠ t) {f : Circulation G s t}
    {a : ResArc V} (ha : a.avail f) :
    a.fromNode s t ∈ allNetNodes G s t ∧ a.toNode s t ∈ allNetNodes G s t := by
  have hmem_in : ∀ v, nodeIn s t v ∈ allNetNodes G s t := fun v => by
    unfold nodeIn allNetNodes
    by_cases ht : v = t
    · simp [ht]
    · by_cases hs : v = s
      · subst hs; simp [hst]
      · simp [ht, hs, G.complete v]
  have hmem_out : ∀ v, nodeOut s t v ∈ allNetNodes G s t := fun v => by
    unfold nodeOut allNetNodes
    by_cases hs : v = s
    · simp [hs]
    · by_cases ht : v = t
      · subst ht; simp [Ne.symm hst]
      · simp [hs, ht, G.complete v]
  cases a with
  | freeFwd v => simp [ResArc.fromNode, ResArc.toNode, allNetNodes, G.complete v, ha.1, ha.2.1]
  | freeBwd v => simp [ResArc.fromNode, ResArc.toNode, allNetNodes, G.complete v, ha.1, ha.2.1]
  | paidFwd v => simp [ResArc.fromNode, ResArc.toNode, allNetNodes, G.complete v, ha.1, ha.2]
  | paidBwd v => simp [ResArc.fromNode, ResArc.toNode, allNetNodes, G.complete v, ha.1, ha.2.1]
  | edgeFwd u v => exact ⟨hmem_out u, hmem_in v⟩
  | edgeBwd u v => exact ⟨hmem_in v, hmem_out u⟩
  | retFwd => simp [ResArc.fromNode, ResArc.toNode, allNetNodes]
  | retBwd => simp [ResArc.fromNode, ResArc.toNode, allNetNodes]

/-- A vertex-simple directed residual cycle of available arcs. -/
def IsSimpleResCycle {G : Graph V} {s t : V} (f : Circulation G s t) (C : List (ResArc V)) : Prop :=
  C ≠ [] ∧
  (C.map (ResArc.fromNode s t)).Nodup ∧
  (∀ a ∈ C, a.avail f) ∧
  (∀ i : Nat, (h : i + 1 < C.length) → (C[i]'(by omega)).toNode s t = (C[i + 1]'h).fromNode s t) ∧
  ∀ hne : C ≠ [], (C.getLast hne).toNode s t = (C.head hne).fromNode s t

/-- Augmenting a circulation `f` by 1 unit along a vertex-simple residual cycle `C` yields
    a valid circulation `f'` with `f'.cost k = f.cost k + sumIntList C (ResArc.cost k)`. -/
theorem augment_simple_res_cycle {G : Graph V} {s t : V} {k : Nat} (hst : s ≠ t)
    (f : Circulation G s t) (C : List (ResArc V)) (hC : IsSimpleResCycle f C) :
    ∃ f' : Circulation G s t, f'.cost k = f.cost k + sumIntList C (ResArc.cost k) := by
  rcases hC with ⟨hCne, hCnd, hCavail, hCchain, hCclose⟩
  -- Net delta on each variable from cycle `C`:
  let dfree (v : V) : Int := sumIntList C (fun a => if a = .freeFwd v then 1 else if a = .freeBwd v then -1 else 0)
  let dpaid (v : V) : Int := sumIntList C (fun a => if a = .paidFwd v then 1 else if a = .paidBwd v then -1 else 0)
  let dedge (u v : V) : Int := sumIntList C (fun a => if a = .edgeFwd u v then 1 else if a = .edgeBwd u v then -1 else 0)
  let dret : Int := sumIntList C (fun a => if a = .retFwd then 1 else if a = .retBwd then -1 else 0)
  -- Helper: since `(C.map fromNode).Nodup`, any arc `a0` appears at most once in `C`!
  have hcount_arc : ∀ a0 : ResArc V,
      sumIntList C (fun a => if a = a0 then (1 : Int) else 0) = if a0 ∈ C then 1 else 0 := by
    intro a0
    have hC_nd : C.Nodup := by
      have haux : ∀ l : List (ResArc V), (l.map (ResArc.fromNode s t)).Nodup → l.Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x r ih =>
          rw [List.map_cons, List.nodup_cons, List.nodup_cons]
          intro ⟨hx, hr⟩
          exact ⟨fun h => hx (List.mem_map.mpr ⟨x, h, rfl⟩), ih hr⟩
      exact haux C hCnd
    have haux : ∀ l : List (ResArc V), l.Nodup →
        sumIntList l (fun a => if a = a0 then (1 : Int) else 0) = if a0 ∈ l then 1 else 0 := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x r ih =>
        intro hnd; rw [List.nodup_cons] at hnd; simp only [sumIntList]
        by_cases hx : x = a0
        · subst hx
          have h0 : ∀ r' : List (ResArc V), x ∉ r' → sumIntList r' (fun a => if a = x then (1 : Int) else 0) = 0 := by
            intro r' hnx; induction r' with
            | nil => rfl
            | cons y ys ihy =>
              simp only [sumIntList]
              have hyx : y ≠ x := fun h => hnx (h ▸ List.Mem.head ys)
              simp [hyx, ihy (fun h => hnx (List.Mem.tail y h))]
          simp [h0 r hnd.1]
        · have hmem : (a0 ∈ x :: r) ↔ (a0 ∈ r) := by simp [Ne.symm hx]
          simp [hx, hmem, ih hnd.2]
    exact haux C hC_nd
  have hdiff : ∀ a1 a2 : ResArc V, a1 ≠ a2 →
      sumIntList C (fun a => if a = a1 then (1 : Int) else if a = a2 then -1 else 0) =
      (if a1 ∈ C then (1 : Int) else 0) - (if a2 ∈ C then (1 : Int) else 0) := by
    intro a1 a2 hne
    have h1 : sumIntList C (fun a => if a = a1 then (1 : Int) else if a = a2 then -1 else 0) =
        sumIntList C (fun a => (if a = a1 then (1 : Int) else 0) - (if a = a2 then (1 : Int) else 0)) := by
      apply sumIntList_congr; intro a _
      by_cases h1 : a = a1
      · subst h1; simp [hne]
      · by_cases h2 : a = a2
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [h1, sumIntList_sub, hcount_arc a1, hcount_arc a2]
  -- Bounds on new values (nonnegative, free ≤ 1, support preserved)!
  have hfree_ok : ∀ v, 0 ≤ (f.free v : Int) + dfree v ∧
      (f.free v : Int) + dfree v ≤ if v ≠ s ∧ v ≠ t then 1 else 0 := by
    intro v
    have hd : dfree v = (if ResArc.freeFwd v ∈ C then (1 : Int) else 0) -
        (if ResArc.freeBwd v ∈ C then 1 else 0) := hdiff _ _ (by intro h; cases h)
    rw [hd]; have hfc := f.free_cap v
    by_cases h1 : ResArc.freeFwd v ∈ C <;> by_cases h2 : ResArc.freeBwd v ∈ C
    · have ha1 := hCavail _ h1; have ha2 := hCavail _ h2
      dsimp only [ResArc.avail] at ha1 ha2; omega
    · have ha1 := hCavail _ h1; dsimp only [ResArc.avail] at ha1
      have hi : v ≠ s ∧ v ≠ t := ⟨ha1.1, ha1.2.1⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn)] at hfc ⊢
      simp only [h1, h2, ↓reduceIte]; omega
    · have ha2 := hCavail _ h2; dsimp only [ResArc.avail] at ha2
      have hi : v ≠ s ∧ v ≠ t := ⟨ha2.1, ha2.2.1⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn)] at hfc ⊢
      simp only [h1, h2, ↓reduceIte]; omega
    · by_cases hi : v ≠ s ∧ v ≠ t
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn)] at hfc ⊢
        simp only [h1, h2, ↓reduceIte]; omega
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hi)] at hfc ⊢
        simp only [h1, h2, ↓reduceIte]; omega
  have hpaid_nn : ∀ v, 0 ≤ (f.paid v : Int) + dpaid v := by
    intro v
    have hd : dpaid v = (if ResArc.paidFwd v ∈ C then (1 : Int) else 0) -
        (if ResArc.paidBwd v ∈ C then 1 else 0) := hdiff _ _ (by intro h; cases h)
    rw [hd]
    by_cases h2 : ResArc.paidBwd v ∈ C
    · have ha2 := hCavail _ h2; dsimp only [ResArc.avail] at ha2
      by_cases h1 : ResArc.paidFwd v ∈ C <;> simp [h1, h2] <;> omega
    · by_cases h1 : ResArc.paidFwd v ∈ C <;> simp [h1, h2] <;> omega
  have hpaid_int : ∀ v, ¬(v ≠ s ∧ v ≠ t) → (f.paid v : Int) + dpaid v = 0 := by
    intro v hni
    have hd : dpaid v = (if ResArc.paidFwd v ∈ C then (1 : Int) else 0) -
        (if ResArc.paidBwd v ∈ C then 1 else 0) := hdiff _ _ (by intro h; cases h)
    have h1 : ResArc.paidFwd v ∉ C := fun hm => hni (hCavail _ hm)
    have h2 : ResArc.paidBwd v ∉ C := fun hm => hni ⟨(hCavail _ hm).1, (hCavail _ hm).2.1⟩
    rw [hd, f.paid_int v hni]; simp [h1, h2]
  have hedge_nn : ∀ u v, 0 ≤ (f.edge u v : Int) + dedge u v := by
    intro u v
    have hd : dedge u v = (if ResArc.edgeFwd u v ∈ C then (1 : Int) else 0) -
        (if ResArc.edgeBwd u v ∈ C then 1 else 0) := hdiff _ _ (by intro h; cases h)
    rw [hd]
    by_cases h2 : ResArc.edgeBwd u v ∈ C
    · have ha2 := hCavail _ h2; dsimp only [ResArc.avail] at ha2
      by_cases h1 : ResArc.edgeFwd u v ∈ C <;> simp [h1, h2] <;> omega
    · by_cases h1 : ResArc.edgeFwd u v ∈ C <;> simp [h1, h2] <;> omega
  have hedge_ok : ∀ u v, (¬G.adj u v ∨ u = t ∨ v = s) → (f.edge u v : Int) + dedge u v = 0 := by
    intro u v hbad
    have hd : dedge u v = (if ResArc.edgeFwd u v ∈ C then (1 : Int) else 0) -
        (if ResArc.edgeBwd u v ∈ C then 1 else 0) := hdiff _ _ (by intro h; cases h)
    have h1 : ResArc.edgeFwd u v ∉ C := fun hm => by
      have ha := hCavail _ hm; dsimp only [ResArc.avail] at ha
      rcases hbad with h | h | h
      · exact h ha.1
      · exact ha.2.1 h
      · exact ha.2.2 h
    have h2 : ResArc.edgeBwd u v ∉ C := fun hm => by
      have ha := hCavail _ hm; dsimp only [ResArc.avail] at ha
      rcases hbad with h | h | h
      · exact h ha.1
      · exact ha.2.1 h
      · exact ha.2.2.1 h
    rw [hd, f.edge_ok u v hbad]; simp [h1, h2]
  have hret_nn : 0 ≤ (f.ret : Int) + dret := by
    have hd : dret = (if ResArc.retFwd ∈ C then (1 : Int) else 0) -
        (if ResArc.retBwd ∈ C then 1 else 0) := hdiff _ _ (by intro h; cases h)
    rw [hd]
    by_cases h2 : ResArc.retBwd ∈ C
    · have ha2 := hCavail _ h2; dsimp only [ResArc.avail] at ha2
      by_cases h1 : ResArc.retFwd ∈ C <;> simp [h1, h2] <;> omega
    · by_cases h1 : ResArc.retFwd ∈ C <;> simp [h1, h2] <;> omega
  -- Key cycle-conservation identity: for EVERY node `x : NetNode V`,
  -- `#{a ∈ C | a.fromNode = x} = #{a ∈ C | a.toNode = x}`!
  have hcyc_bal : ∀ x : NetNode V,
      sumIntList C (fun a => (if a.fromNode s t = x then (1 : Int) else 0) -
                             (if a.toNode s t = x then (1 : Int) else 0)) = 0 := by
    intro x
    have hchain_sum : ∀ (l : List (ResArc V)) (hne : l ≠ []),
        (∀ i : Nat, (h : i + 1 < l.length) → (l[i]'(by omega)).toNode s t = (l[i + 1]'h).fromNode s t) →
        sumIntList l (fun a => (if a.fromNode s t = x then (1 : Int) else 0) -
                               (if a.toNode s t = x then (1 : Int) else 0)) =
          (if (l.head hne).fromNode s t = x then (1 : Int) else 0) -
          (if (l.getLast hne).toNode s t = x then (1 : Int) else 0) := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a r ih =>
        intro hne hch
        cases r with
        | nil => exact Int.add_zero _
        | cons b bs =>
          have hch' : ∀ i : Nat, (h : i + 1 < (b :: bs).length) →
              ((b :: bs)[i]'(by omega)).toNode s t = ((b :: bs)[i + 1]'h).fromNode s t :=
            fun i hi => hch (i + 1) (by simp at hi ⊢; omega)
          have ihr := ih (by simp) hch'
          have h0 : a.toNode s t = b.fromNode s t := hch 0 (by simp)
          have hlast_eq : (a :: b :: bs).getLast hne = (b :: bs).getLast (by simp) := List.getLast_cons_cons
          change ((if a.fromNode s t = x then (1 : Int) else 0) - (if a.toNode s t = x then (1 : Int) else 0)) +
              sumIntList (b :: bs) _ = _
          rw [ihr, h0, hlast_eq]
          change ((if a.fromNode s t = x then (1 : Int) else 0) - (if b.fromNode s t = x then (1 : Int) else 0)) +
              ((if b.fromNode s t = x then (1 : Int) else 0) - (if ((b :: bs).getLast (by simp)).toNode s t = x then (1 : Int) else 0)) =
              (if a.fromNode s t = x then (1 : Int) else 0) - (if ((b :: bs).getLast (by simp)).toNode s t = x then (1 : Int) else 0)
          omega
    rw [hchain_sum C hCne hCchain, hCclose hCne]; omega
  -- Helper: sum of `dedge u v` over `G.verts` equals `sumIntList C` of indicator!
  have hsum_dedge_out : ∀ u : V,
      sumIntList G.verts (fun v => dedge u v) =
        sumIntList C (fun a => if (∃ v, a = .edgeFwd u v) then (1 : Int) else
                               if (∃ v, a = .edgeBwd u v) then -1 else 0) := by
    intro u; dsimp only [dedge]; rw [sumIntList_swap]
    apply sumIntList_congr; intro a _
    cases a with
    | edgeFwd u' v' =>
      by_cases hu : u' = u
      · subst hu
        have heq : (fun v => if ResArc.edgeFwd u' v' = ResArc.edgeFwd u' v then (1 : Int)
                             else if ResArc.edgeFwd u' v' = ResArc.edgeBwd u' v then -1 else 0) =
                   (fun v => if v = v' then (1 : Int) else 0) := by
          funext v
          have hne : ResArc.edgeFwd u' v' ≠ ResArc.edgeBwd u' v := fun h => by cases h
          by_cases hv : v = v'
          · subst hv; simp
          · have hne1 : ResArc.edgeFwd u' v' ≠ ResArc.edgeFwd u' v := fun h => by cases h; exact hv rfl
            simp [hv, hne1, hne]
        rw [heq, sumIntList_indicator G.nodup (G.complete v') 1]; simp
      · have heq : (fun v => if ResArc.edgeFwd u' v' = ResArc.edgeFwd u v then (1 : Int)
                             else if ResArc.edgeFwd u' v' = ResArc.edgeBwd u v then -1 else 0) =
                   (fun _ => (0 : Int)) := by
          funext v
          have hne1 : ResArc.edgeFwd u' v' ≠ ResArc.edgeFwd u v := fun h => by cases h; exact hu rfl
          have hne2 : ResArc.edgeFwd u' v' ≠ ResArc.edgeBwd u v := fun h => by cases h
          simp [hne1, hne2]
        have hno1 : ¬∃ v, ResArc.edgeFwd u' v' = ResArc.edgeFwd u v := fun ⟨_, h⟩ => by cases h; exact hu rfl
        have hno2 : ¬∃ v, ResArc.edgeFwd u' v' = ResArc.edgeBwd u v := fun ⟨_, h⟩ => by cases h
        rw [heq, sumIntList_zero, ite_eq_right_iff.mpr (fun h => absurd h hno1), ite_eq_right_iff.mpr (fun h => absurd h hno2)]
    | edgeBwd u' v' =>
      by_cases hu : u' = u
      · subst hu
        have heq : (fun v => if ResArc.edgeBwd u' v' = ResArc.edgeFwd u' v then (1 : Int)
                             else if ResArc.edgeBwd u' v' = ResArc.edgeBwd u' v then -1 else 0) =
                   (fun v => if v = v' then (-1 : Int) else 0) := by
          funext v
          have hne : ResArc.edgeBwd u' v' ≠ ResArc.edgeFwd u' v := fun h => by cases h
          by_cases hv : v = v'
          · subst hv; simp [hne]
          · have hne2 : ResArc.edgeBwd u' v' ≠ ResArc.edgeBwd u' v := fun h => by cases h; exact hv rfl
            simp [hv, hne, hne2]
        rw [heq, sumIntList_indicator G.nodup (G.complete v') (-1)]; simp
      · have heq : (fun v => if ResArc.edgeBwd u' v' = ResArc.edgeFwd u v then (1 : Int)
                             else if ResArc.edgeBwd u' v' = ResArc.edgeBwd u v then -1 else 0) =
                   (fun _ => (0 : Int)) := by
          funext v
          have hne1 : ResArc.edgeBwd u' v' ≠ ResArc.edgeFwd u v := fun h => by cases h
          have hne2 : ResArc.edgeBwd u' v' ≠ ResArc.edgeBwd u v := fun h => by cases h; exact hu rfl
          simp [hne1, hne2]
        have hno1 : ¬∃ v, ResArc.edgeBwd u' v' = ResArc.edgeFwd u v := fun ⟨_, h⟩ => by cases h
        have hno2 : ¬∃ v, ResArc.edgeBwd u' v' = ResArc.edgeBwd u v := fun ⟨_, h⟩ => by cases h; exact hu rfl
        rw [heq, sumIntList_zero, ite_eq_right_iff.mpr (fun h => absurd h hno1), ite_eq_right_iff.mpr (fun h => absurd h hno2)]
    | freeFwd _ => simp [sumIntList_zero]
    | freeBwd _ => simp [sumIntList_zero]
    | paidFwd _ => simp [sumIntList_zero]
    | paidBwd _ => simp [sumIntList_zero]
    | retFwd => simp [sumIntList_zero]
    | retBwd => simp [sumIntList_zero]
  have hsum_dedge_in : ∀ v : V,
      sumIntList G.verts (fun u => dedge u v) =
        sumIntList C (fun a => if (∃ u, a = .edgeFwd u v) then (1 : Int) else
                               if (∃ u, a = .edgeBwd u v) then -1 else 0) := by
    intro v; dsimp only [dedge]; rw [sumIntList_swap]
    apply sumIntList_congr; intro a _
    cases a with
    | edgeFwd u' v' =>
      by_cases hv : v' = v
      · subst hv
        have heq : (fun u => if ResArc.edgeFwd u' v' = ResArc.edgeFwd u v' then (1 : Int)
                             else if ResArc.edgeFwd u' v' = ResArc.edgeBwd u v' then -1 else 0) =
                   (fun u => if u = u' then (1 : Int) else 0) := by
          funext u
          have hne : ResArc.edgeFwd u' v' ≠ ResArc.edgeBwd u v' := fun h => by cases h
          by_cases hu : u = u'
          · subst hu; simp
          · have hne1 : ResArc.edgeFwd u' v' ≠ ResArc.edgeFwd u v' := fun h => by cases h; exact hu rfl
            simp [hu, hne1, hne]
        rw [heq, sumIntList_indicator G.nodup (G.complete u') 1]; simp
      · have heq : (fun u => if ResArc.edgeFwd u' v' = ResArc.edgeFwd u v then (1 : Int)
                             else if ResArc.edgeFwd u' v' = ResArc.edgeBwd u v then -1 else 0) =
                   (fun _ => (0 : Int)) := by
          funext u
          have hne1 : ResArc.edgeFwd u' v' ≠ ResArc.edgeFwd u v := fun h => by cases h; exact hv rfl
          have hne2 : ResArc.edgeFwd u' v' ≠ ResArc.edgeBwd u v := fun h => by cases h
          simp [hne1, hne2]
        have hno1 : ¬∃ u, ResArc.edgeFwd u' v' = ResArc.edgeFwd u v := fun ⟨_, h⟩ => by cases h; exact hv rfl
        have hno2 : ¬∃ u, ResArc.edgeFwd u' v' = ResArc.edgeBwd u v := fun ⟨_, h⟩ => by cases h
        rw [heq, sumIntList_zero, ite_eq_right_iff.mpr (fun h => absurd h hno1), ite_eq_right_iff.mpr (fun h => absurd h hno2)]
    | edgeBwd u' v' =>
      by_cases hv : v' = v
      · subst hv
        have heq : (fun u => if ResArc.edgeBwd u' v' = ResArc.edgeFwd u v' then (1 : Int)
                             else if ResArc.edgeBwd u' v' = ResArc.edgeBwd u v' then -1 else 0) =
                   (fun u => if u = u' then (-1 : Int) else 0) := by
          funext u
          have hne : ResArc.edgeBwd u' v' ≠ ResArc.edgeFwd u v' := fun h => by cases h
          by_cases hu : u = u'
          · subst hu; simp [hne]
          · have hne2 : ResArc.edgeBwd u' v' ≠ ResArc.edgeBwd u v' := fun h => by cases h; exact hu rfl
            simp [hu, hne, hne2]
        rw [heq, sumIntList_indicator G.nodup (G.complete u') (-1)]; simp
      · have heq : (fun u => if ResArc.edgeBwd u' v' = ResArc.edgeFwd u v then (1 : Int)
                             else if ResArc.edgeBwd u' v' = ResArc.edgeBwd u v then -1 else 0) =
                   (fun _ => (0 : Int)) := by
          funext u
          have hne1 : ResArc.edgeBwd u' v' ≠ ResArc.edgeFwd u v := fun h => by cases h
          have hne2 : ResArc.edgeBwd u' v' ≠ ResArc.edgeBwd u v := fun h => by cases h; exact hv rfl
          simp [hne1, hne2]
        have hno1 : ¬∃ u, ResArc.edgeBwd u' v' = ResArc.edgeFwd u v := fun ⟨_, h⟩ => by cases h
        have hno2 : ¬∃ u, ResArc.edgeBwd u' v' = ResArc.edgeBwd u v := fun ⟨_, h⟩ => by cases h; exact hv rfl
        rw [heq, sumIntList_zero, ite_eq_right_iff.mpr (fun h => absurd h hno1), ite_eq_right_iff.mpr (fun h => absurd h hno2)]
    | freeFwd _ => simp [sumIntList_zero]
    | freeBwd _ => simp [sumIntList_zero]
    | paidFwd _ => simp [sumIntList_zero]
    | paidBwd _ => simp [sumIntList_zero]
    | retFwd => simp [sumIntList_zero]
    | retBwd => simp [sumIntList_zero]
  -- Deduce the 4 flow-delta conservation equations from `hcyc_bal`!
  have hbal_ds : sumIntList G.verts (fun v => dedge s v) = dret := by
    have hb := hcyc_bal .src
    rw [hsum_dedge_out s]; dsimp only [dret]
    have hdiff_eq : sumIntList C (fun a => if (∃ v, a = .edgeFwd s v) then (1 : Int) else
                                           if (∃ v, a = .edgeBwd s v) then -1 else 0) -
        sumIntList C (fun a => if a = .retFwd then 1 else if a = .retBwd then -1 else 0) =
        sumIntList C (fun a => (if a.fromNode s t = .src then (1 : Int) else 0) -
                               (if a.toNode s t = .src then (1 : Int) else 0)) := by
      rw [← sumIntList_sub]; apply sumIntList_congr; intro a ha
      have hav := hCavail a ha
      cases a with
      | freeFwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | freeBwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | paidFwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | paidBwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | retFwd => simp [ResArc.fromNode, ResArc.toNode]
      | retBwd => simp [ResArc.fromNode, ResArc.toNode]
      | edgeFwd u v =>
        dsimp only [ResArc.avail] at hav
        have hnv : nodeIn s t v ≠ .src := by unfold nodeIn; by_cases ht : v = t <;> simp [ht, hav.2.2]
        by_cases hu : u = s
        · subst hu; simp [ResArc.fromNode, ResArc.toNode, nodeOut, hnv]
        · have hnu : nodeOut s t u ≠ .src := by unfold nodeOut; by_cases ht : u = t <;> simp [hu, ht, Ne.symm hst]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnv, hu]
      | edgeBwd u v =>
        dsimp only [ResArc.avail] at hav
        have hnv : nodeIn s t v ≠ .src := by unfold nodeIn; by_cases ht : v = t <;> simp [ht, hav.2.2.1]
        by_cases hu : u = s
        · subst hu; simp [ResArc.fromNode, ResArc.toNode, nodeOut, hnv]
        · have hnu : nodeOut s t u ≠ .src := by unfold nodeOut; by_cases ht : u = t <;> simp [hu, ht, Ne.symm hst]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnv, hu]
    omega
  have hbal_dt : sumIntList G.verts (fun u => dedge u t) = dret := by
    have hb := hcyc_bal .snk
    rw [hsum_dedge_in t]; dsimp only [dret]
    have hdiff_eq : sumIntList C (fun a => if a = .retFwd then 1 else if a = .retBwd then -1 else 0) -
        sumIntList C (fun a => if (∃ u, a = .edgeFwd u t) then (1 : Int) else
                               if (∃ u, a = .edgeBwd u t) then -1 else 0) =
        sumIntList C (fun a => (if a.fromNode s t = .snk then (1 : Int) else 0) -
                               (if a.toNode s t = .snk then (1 : Int) else 0)) := by
      rw [← sumIntList_sub]; apply sumIntList_congr; intro a ha
      have hav := hCavail a ha
      cases a with
      | freeFwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | freeBwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | paidFwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | paidBwd _ => simp [ResArc.fromNode, ResArc.toNode]
      | retFwd => simp [ResArc.fromNode, ResArc.toNode]
      | retBwd => simp [ResArc.fromNode, ResArc.toNode]
      | edgeFwd u v =>
        dsimp only [ResArc.avail] at hav
        have hnu : nodeOut s t u ≠ .snk := by unfold nodeOut; by_cases hs : u = s <;> simp [hs, hav.2.1]
        by_cases hv : v = t
        · subst hv; simp [ResArc.fromNode, ResArc.toNode, nodeIn, hnu]
        · have hnv : nodeIn s t v ≠ .snk := by unfold nodeIn; by_cases hs : v = s <;> simp [hv, hs, hst]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnv, hv]
      | edgeBwd u v =>
        dsimp only [ResArc.avail] at hav
        have hnu : nodeOut s t u ≠ .snk := by unfold nodeOut; by_cases hs : u = s <;> simp [hs, hav.2.1]
        by_cases hv : v = t
        · subst hv; simp [ResArc.fromNode, ResArc.toNode, nodeIn, hnu]
        · have hnv : nodeIn s t v ≠ .snk := by unfold nodeIn; by_cases hs : v = s <;> simp [hv, hs, hst]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnv, hv]
    omega
  have hbal_dvin : ∀ v, v ≠ s → v ≠ t →
      sumIntList G.verts (fun u => dedge u v) = dfree v + dpaid v := by
    intro v hvs hvt
    have hb := hcyc_bal (.vin v)
    rw [hsum_dedge_in v]; dsimp only [dfree, dpaid]
    have hdiff_eq : (sumIntList C (fun a => if a = .freeFwd v then 1 else if a = .freeBwd v then -1 else 0) +
        sumIntList C (fun a => if a = .paidFwd v then 1 else if a = .paidBwd v then -1 else 0)) -
        sumIntList C (fun a => if (∃ u, a = .edgeFwd u v) then (1 : Int) else
                               if (∃ u, a = .edgeBwd u v) then -1 else 0) =
        sumIntList C (fun a => (if a.fromNode s t = .vin v then (1 : Int) else 0) -
                               (if a.toNode s t = .vin v then (1 : Int) else 0)) := by
      rw [← sumIntList_add, ← sumIntList_sub]; apply sumIntList_congr; intro a _
      cases a with
      | freeFwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | freeBwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | paidFwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | paidBwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | retFwd => simp [ResArc.fromNode, ResArc.toNode]
      | retBwd => simp [ResArc.fromNode, ResArc.toNode]
      | edgeFwd u w =>
        have hnu : nodeOut s t u ≠ .vin v := by unfold nodeOut; split <;> (try split) <;> simp
        by_cases h : w = v
        · subst h; simp [ResArc.fromNode, ResArc.toNode, nodeIn, hvs, hvt, hnu]
        · have hnw : nodeIn s t w ≠ .vin v := by unfold nodeIn; split <;> (try split) <;> simp [h]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnw, h]
      | edgeBwd u w =>
        have hnu : nodeOut s t u ≠ .vin v := by unfold nodeOut; split <;> (try split) <;> simp
        by_cases h : w = v
        · subst h; simp [ResArc.fromNode, ResArc.toNode, nodeIn, hvs, hvt, hnu]
        · have hnw : nodeIn s t w ≠ .vin v := by unfold nodeIn; split <;> (try split) <;> simp [h]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnw, h]
    omega
  have hbal_dvout : ∀ v, v ≠ s → v ≠ t →
      sumIntList G.verts (fun w => dedge v w) = dfree v + dpaid v := by
    intro v hvs hvt
    have hb := hcyc_bal (.vout v)
    rw [hsum_dedge_out v]; dsimp only [dfree, dpaid]
    have hdiff_eq : sumIntList C (fun a => if (∃ w, a = .edgeFwd v w) then (1 : Int) else
                                           if (∃ w, a = .edgeBwd v w) then -1 else 0) -
        (sumIntList C (fun a => if a = .freeFwd v then 1 else if a = .freeBwd v then -1 else 0) +
         sumIntList C (fun a => if a = .paidFwd v then 1 else if a = .paidBwd v then -1 else 0)) =
        sumIntList C (fun a => (if a.fromNode s t = .vout v then (1 : Int) else 0) -
                               (if a.toNode s t = .vout v then (1 : Int) else 0)) := by
      rw [← sumIntList_add, ← sumIntList_sub]; apply sumIntList_congr; intro a _
      cases a with
      | freeFwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | freeBwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | paidFwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | paidBwd w => by_cases h : w = v <;> simp [h, ResArc.fromNode, ResArc.toNode]
      | retFwd => simp [ResArc.fromNode, ResArc.toNode]
      | retBwd => simp [ResArc.fromNode, ResArc.toNode]
      | edgeFwd u w =>
        have hnw : nodeIn s t w ≠ .vout v := by unfold nodeIn; split <;> (try split) <;> simp
        by_cases h : u = v
        · subst h; simp [ResArc.fromNode, ResArc.toNode, nodeOut, hvs, hvt, hnw]
        · have hnu : nodeOut s t u ≠ .vout v := by unfold nodeOut; split <;> (try split) <;> simp [h]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnw, h]
      | edgeBwd u w =>
        have hnw : nodeIn s t w ≠ .vout v := by unfold nodeIn; split <;> (try split) <;> simp
        by_cases h : u = v
        · subst h; simp [ResArc.fromNode, ResArc.toNode, nodeOut, hvs, hvt, hnw]
        · have hnu : nodeOut s t u ≠ .vout v := by unfold nodeOut; split <;> (try split) <;> simp [h]
          simp [ResArc.fromNode, ResArc.toNode, hnu, hnw, h]
    omega
  -- Helper: `Int.toNat` preserves sums when every term is nonnegative!
  have htoNat_tot : ∀ (l : List V) (g : V → Int), (∀ x ∈ l, 0 ≤ g x) →
      (BipartiteBalance.total l (fun x => (g x).toNat) : Int) = sumIntList l g := by
    intro l g hnn; induction l with
    | nil => rfl
    | cons a r ih =>
      rw [total_cons]; simp only [sumIntList]
      have ha := hnn a (List.Mem.head r)
      have ihr := ih (fun x hx => hnn x (List.Mem.tail a hx))
      omega
  -- Build the augmented circulation `f'`!
  let f' : Circulation G s t := {
    free := fun v => ((f.free v : Int) + dfree v).toNat
    paid := fun v => ((f.paid v : Int) + dpaid v).toNat
    edge := fun u v => ((f.edge u v : Int) + dedge u v).toNat
    ret  := ((f.ret : Int) + dret).toNat
    free_cap := fun v => by
      have := hfree_ok v
      by_cases hi : v ≠ s ∧ v ≠ t
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn)] at this ⊢; omega
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hi)] at this ⊢; omega
    paid_int := fun v h => by have := hpaid_int v h; omega
    edge_ok := fun u v h => by have := hedge_ok u v h; omega
    bal_s := by
      have h1 : (outFlow G (fun u v => ((f.edge u v : Int) + dedge u v).toNat) s : Int) =
          (outFlow G f.edge s : Int) + sumIntList G.verts (fun v => dedge s v) := by
        unfold outFlow; rw [htoNat_tot G.verts _ (fun v _ => hedge_nn s v), sumIntList_add, sumIntList_ofNat, sumNatList_eq_total]
      have h2 := f.bal_s; omega
    bal_t := by
      have h1 : (inFlow G (fun u v => ((f.edge u v : Int) + dedge u v).toNat) t : Int) =
          (inFlow G f.edge t : Int) + sumIntList G.verts (fun u => dedge u t) := by
        unfold inFlow; rw [htoNat_tot G.verts _ (fun u _ => hedge_nn u t), sumIntList_add, sumIntList_ofNat, sumNatList_eq_total]
      have h2 := f.bal_t; omega
    bal_vin := fun v hvs hvt => by
      have h1 : (inFlow G (fun u w => ((f.edge u w : Int) + dedge u w).toNat) v : Int) =
          (inFlow G f.edge v : Int) + sumIntList G.verts (fun u => dedge u v) := by
        unfold inFlow; rw [htoNat_tot G.verts _ (fun u _ => hedge_nn u v), sumIntList_add, sumIntList_ofNat, sumNatList_eq_total]
      have h2 := f.bal_vin v hvs hvt
      have h3 := hbal_dvin v hvs hvt
      have h4 := (hfree_ok v).1; have h5 := hpaid_nn v; omega
    bal_vout := fun v hvs hvt => by
      have h1 : (outFlow G (fun u w => ((f.edge u w : Int) + dedge u w).toNat) v : Int) =
          (outFlow G f.edge v : Int) + sumIntList G.verts (fun w => dedge v w) := by
        unfold outFlow; rw [htoNat_tot G.verts _ (fun w _ => hedge_nn v w), sumIntList_add, sumIntList_ofNat, sumNatList_eq_total]
      have h2 := f.bal_vout v hvs hvt
      have h3 := hbal_dvout v hvs hvt
      have h4 := (hfree_ok v).1; have h5 := hpaid_nn v; omega
  }
  refine ⟨f', ?_⟩
  -- Compute `f'.cost k = f.cost k + sumIntList C (ResArc.cost k)`!
  have hpaid_tot : (BipartiteBalance.total G.verts f'.paid : Int) =
      (BipartiteBalance.total G.verts f.paid : Int) + sumIntList G.verts dpaid := by
    dsimp only [f']
    rw [htoNat_tot G.verts _ (fun v _ => hpaid_nn v), sumIntList_add, sumIntList_ofNat, sumNatList_eq_total]
  have hdpaid_sum : sumIntList G.verts dpaid =
      sumIntList C (fun a => match a with | .paidFwd _ => (1 : Int) | .paidBwd _ => -1 | _ => 0) := by
    dsimp only [dpaid]; rw [sumIntList_swap]
    apply sumIntList_congr; intro a _
    cases a with
    | paidFwd v' =>
      have heq : (fun v => if ResArc.paidFwd v' = ResArc.paidFwd v then (1 : Int)
                           else if ResArc.paidFwd v' = ResArc.paidBwd v then -1 else 0) =
                 (fun v => if v = v' then (1 : Int) else 0) := by
        funext v
        have hne2 : ResArc.paidFwd v' ≠ ResArc.paidBwd v := fun h => by cases h
        by_cases hv : v = v'
        · subst hv; simp
        · have hne1 : ResArc.paidFwd v' ≠ ResArc.paidFwd v := fun h => by cases h; exact hv rfl
          simp [hv, hne1, hne2]
      rw [heq, sumIntList_indicator G.nodup (G.complete v') 1]
    | paidBwd v' =>
      have heq : (fun v => if ResArc.paidBwd v' = ResArc.paidFwd v then (1 : Int)
                           else if ResArc.paidBwd v' = ResArc.paidBwd v then -1 else 0) =
                 (fun v => if v = v' then (-1 : Int) else 0) := by
        funext v
        have hne1 : ResArc.paidBwd v' ≠ ResArc.paidFwd v := fun h => by cases h
        by_cases hv : v = v'
        · subst hv; simp [hne1]
        · have hne2 : ResArc.paidBwd v' ≠ ResArc.paidBwd v := fun h => by cases h; exact hv rfl
          simp [hv, hne1, hne2]
      rw [heq, sumIntList_indicator G.nodup (G.complete v') (-1)]
    | freeFwd _ => simp [sumIntList_zero]
    | freeBwd _ => simp [sumIntList_zero]
    | edgeFwd _ _ => simp [sumIntList_zero]
    | edgeBwd _ _ => simp [sumIntList_zero]
    | retFwd => simp [sumIntList_zero]
    | retBwd => simp [sumIntList_zero]
  have hcost_C : sumIntList C (ResArc.cost k) =
      sumIntList G.verts dpaid - ((k - 1 : Nat) : Int) * dret := by
    rw [hdpaid_sum]; dsimp only [dret]
    rw [← sumIntList_mul_left, ← sumIntList_sub]
    apply sumIntList_congr; intro a _
    cases a <;> simp [ResArc.cost]
  unfold Circulation.cost
  have hret_eq : ((f'.ret : Nat) : Int) = (f.ret : Int) + dret := by
    dsimp only [f']; omega
  rw [hpaid_tot, hret_eq, hcost_C, Int.mul_add]; omega

/-- Existence of a minimum-cost integral circulation `f*` (no negative simple residual cycles!). -/
theorem exists_min_cost_circulation {G : Graph V} {s t : V} {d k : Nat}
    (hst : s ≠ t) (hd : HasDist G s t d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∃ f : Circulation G s t, ∀ g : Circulation G s t, f.cost k ≤ g.cost k := by
  have hwf : ∀ m : Nat, (∃ f : Circulation G s t, (f.cost k + G.verts.length).toNat ≤ m) →
      ∃ f : Circulation G s t, ∀ g : Circulation G s t, f.cost k ≤ g.cost k := by
    intro m; induction m with
    | zero =>
      rintro ⟨f, hf⟩
      refine ⟨f, fun g => ?_⟩
      have hlb := circulation_cost_lower_bound hst hd hk1 hkd g
      have hlb' := circulation_cost_lower_bound hst hd hk1 hkd f
      omega
    | succ r ih =>
      rintro ⟨f, hf⟩
      by_cases hex : ∃ g : Circulation G s t, (g.cost k + G.verts.length).toNat ≤ r
      · exact ih hex
      · refine ⟨f, fun g => ?_⟩
        have hlb_f := circulation_cost_lower_bound hst hd hk1 hkd f
        have hlb_g := circulation_cost_lower_bound hst hd hk1 hkd g
        have hgt : r < (g.cost k + G.verts.length).toNat :=
          Classical.byContradiction fun h => hex ⟨g, by omega⟩
        omega
  exact hwf G.verts.length ⟨Circulation.zero G s t, by
    unfold Circulation.cost Circulation.zero
    have h0 : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => rw [total_cons, ih]
    rw [h0 G.verts]; simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero]; omega⟩

/-- Bellman-Ford shortest-path relaxation table over the residual network. -/
def bfTable (G : Graph V) (s t : V) (f : Circulation G s t) (k : Nat) : Nat → NetNode V → Int
  | 0, _ => 0
  | r + 1, y =>
    let prev := bfTable G s t f k r
    let incoming := (allResArcs G s t f).filter (fun a => decide (a.toNode s t = y))
    incoming.foldl (fun acc a => min acc (prev (a.fromNode s t) + a.cost k)) (prev y)

/-- Directed residual walk ending at `y` of available arcs. -/
def IsResWalk {G : Graph V} {s t : V} (f : Circulation G s t) : List (ResArc V) → NetNode V → Prop
  | [], _ => True
  | [a], y => a.avail f ∧ a.toNode s t = y
  | a :: b :: rest, y => a.avail f ∧ a.toNode s t = b.fromNode s t ∧ IsResWalk f (b :: rest) y

theorem isResWalk_append {G : Graph V} {s t : V} {f : Circulation G s t}
    {W : List (ResArc V)} {a : ResArc V} {y : NetNode V}
    (hW : IsResWalk f W (a.fromNode s t)) (ha : a.avail f) (hto : a.toNode s t = y) :
    IsResWalk f (W ++ [a]) y := by
  induction W with
  | nil => exact ⟨ha, hto⟩
  | cons x r ih =>
    cases r with
    | nil =>
      rcases hW with ⟨hx, hxto⟩
      exact ⟨hx, hxto, ha, hto⟩
    | cons z zs =>
      rcases hW with ⟨hx, hxz, hr⟩
      exact ⟨hx, hxz, ih hr⟩

/-- Bellman-Ford yields integer potentials `d` satisfying `d(to) ≤ d(from) + cost` on every available residual arc
    when no negative vertex-simple residual cycle exists! -/
theorem bellman_ford_potentials {G : Graph V} {s t : V} {k : Nat} (hst : s ≠ t)
    (f : Circulation G s t)
    (hno_neg : ∀ C : List (ResArc V), IsSimpleResCycle f C → 0 ≤ sumIntList C (ResArc.cost k)) :
    ∃ d : NetNode V → Int,
      ∀ a : ResArc V, a.avail f → d (a.toNode s t) ≤ d (a.fromNode s t) + a.cost k := by
  let nodes := allNetNodes G s t
  let N := nodes.length
  have hNpos : 1 ≤ N := by simp [N, nodes, allNetNodes]
  -- Helper properties of `List.foldl min`:
  have hfold_le_init : ∀ (l : List (ResArc V)) (g : ResArc V → Int) (init : Int),
      l.foldl (fun acc a => min acc (g a)) init ≤ init := by
    intro l g; induction l with
    | nil => intro init; exact Int.le_refl init
    | cons a r ih =>
      intro init; simp only [List.foldl_cons]
      exact Int.le_trans (ih _) (Int.min_le_left _ _)
  have hfold_le_mem : ∀ (l : List (ResArc V)) (g : ResArc V → Int) (init : Int) (a : ResArc V),
      a ∈ l → l.foldl (fun acc x => min acc (g x)) init ≤ g a := by
    intro l g; induction l with
    | nil => intro _ _ h; cases h
    | cons b r ih =>
      intro init a hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hmr
      · exact Int.le_trans (hfold_le_init r g _) (Int.min_le_right _ _)
      · exact ih _ a hmr
  have hfold_cases : ∀ (l : List (ResArc V)) (g : ResArc V → Int) (init : Int),
      l.foldl (fun acc a => min acc (g a)) init = init ∨
      ∃ a ∈ l, l.foldl (fun acc x => min acc (g x)) init = g a := by
    intro l g; induction l with
    | nil => intro init; exact Or.inl rfl
    | cons b r ih =>
      intro init; simp only [List.foldl_cons]
      rcases ih (min init (g b)) with heq | ⟨a, ha, heq⟩
      · by_cases hle : init ≤ g b
        · left; rw [heq, Int.min_eq_left hle]
        · right; refine ⟨b, List.Mem.head r, ?_⟩
          rw [heq, Int.min_eq_right (by omega)]
      · exact Or.inr ⟨a, List.Mem.tail b ha, heq⟩
  -- Property 1: monotonicity `bfTable (r + 1) y ≤ bfTable r y` and one-step relaxation!
  have hbf_mono : ∀ r y, bfTable G s t f k (r + 1) y ≤ bfTable G s t f k r y := fun r y => by
    simp only [bfTable]; exact hfold_le_init _ _ _
  have hbf_step : ∀ r (a : ResArc V), a.avail f →
      bfTable G s t f k (r + 1) (a.toNode s t) ≤ bfTable G s t f k r (a.fromNode s t) + a.cost k := by
    intro r a ha; simp only [bfTable]
    apply hfold_le_mem
    rw [List.mem_filter]; exact ⟨(mem_allResArcs_iff f a).mpr ha, decide_eq_true rfl⟩
  -- Property 2: EVERY residual walk `W` of length `≤ r` ending at `y` has cost `≥ bfTable r y`!
  have hwalk_ge_bf : ∀ (r : Nat) (W : List (ResArc V)) (y : NetNode V),
      W.length ≤ r → IsResWalk f W y → bfTable G s t f k r y ≤ sumIntList W (ResArc.cost k) := by
    intro r; induction r with
    | zero =>
      intro W y hlen _
      cases W with
      | nil => exact Int.le_refl 0
      | cons _ _ => simp at hlen
    | succ r ih =>
      intro W y hlen hW
      cases hWrev : W.reverse with
      | nil =>
        have hnil : W = [] := List.reverse_eq_nil_iff.mp hWrev
        subst hnil
        have hle0 : ∀ m y, bfTable G s t f k m y ≤ 0 := by
          intro m; induction m with
          | zero => intro _; exact Int.le_refl 0
          | succ m' ihm => intro y; exact Int.le_trans (hbf_mono m' y) (ihm y)
        exact hle0 (r + 1) y
      | cons last prefRev =>
        have hWsplit : W = prefRev.reverse ++ [last] := by
          have := congrArg List.reverse hWrev
          simpa using this
        -- Extract `IsResWalk f prefRev.reverse (last.fromNode)` and `last.avail f ∧ last.toNode = y`!
        have hsplit_walk : ∀ (p : List (ResArc V)) (a : ResArc V),
            IsResWalk f (p ++ [a]) y →
            IsResWalk f p (a.fromNode s t) ∧ a.avail f ∧ a.toNode s t = y := by
          intro p; induction p with
          | nil => intro a h; exact ⟨trivial, h.1, h.2⟩
          | cons x xs ihp =>
            intro a h
            cases xs with
            | nil =>
              rcases h with ⟨hx, hxa, ha, hto⟩
              exact ⟨⟨hx, hxa⟩, ha, hto⟩
            | cons z zs =>
              rcases h with ⟨hx, hxz, hrest⟩
              rcases ihp a hrest with ⟨hpr, ha, hto⟩
              exact ⟨⟨hx, hxz, hpr⟩, ha, hto⟩
        rw [hWsplit] at hW hlen ⊢
        rcases hsplit_walk prefRev.reverse last hW with ⟨hpref, hlast_av, hlast_to⟩
        have hplen : prefRev.reverse.length ≤ r := by simp only [List.length_append, List.length_singleton] at hlen; omega
        have hih := ih prefRev.reverse (last.fromNode s t) hplen hpref
        have hstep := hbf_step r last hlast_av
        rw [hlast_to] at hstep
        rw [sumIntList_append]; simp only [sumIntList]
        omega
  -- Property 3: realizability — for every `r` and `y`, there exists a residual walk `W` of length `≤ r`
  -- ending at `y` with `sumIntList W cost = bfTable r y`!
  have hbf_realize : ∀ (r : Nat) (y : NetNode V),
      ∃ W : List (ResArc V), W.length ≤ r ∧ IsResWalk f W y ∧
        sumIntList W (ResArc.cost k) = bfTable G s t f k r y := by
    intro r; induction r with
    | zero => intro y; exact ⟨[], Nat.le_refl 0, trivial, rfl⟩
    | succ r ih =>
      intro y
      have hcases := hfold_cases ((allResArcs G s t f).filter (fun a => decide (a.toNode s t = y)))
        (fun a => bfTable G s t f k r (a.fromNode s t) + a.cost k) (bfTable G s t f k r y)
      rcases hcases with heq | ⟨a, ha, heq⟩
      · rcases ih y with ⟨W, hWlen, hW, hWc⟩
        refine ⟨W, by omega, hW, ?_⟩
        change _ = (List.foldl _ _ _)
        rw [heq]; exact hWc
      · rw [List.mem_filter] at ha
        have hav : a.avail f := (mem_allResArcs_iff f a).mp ha.1
        have hto : a.toNode s t = y := of_decide_eq_true ha.2
        rcases ih (a.fromNode s t) with ⟨W, hWlen, hW, hWc⟩
        refine ⟨W ++ [a], by simp; omega, isResWalk_append hW hav hto, ?_⟩
        rw [sumIntList_append]; simp only [sumIntList, hWc]
        change _ = (List.foldl _ _ _)
        rw [heq]; omega
  -- Property 4: Pigeonhole + minimal cycle extraction — every walk of length `N` contains a
  -- vertex-simple residual cycle `C` whose removal leaves a shorter walk `W'` ending at `y`!
  have hpeel_cycle : ∀ (W : List (ResArc V)) (y : NetNode V),
      N ≤ W.length → IsResWalk f W y →
      ∃ C W' : List (ResArc V),
        IsSimpleResCycle f C ∧
        W'.length < W.length ∧
        IsResWalk f W' y ∧
        sumIntList W (ResArc.cost k) = sumIntList W' (ResArc.cost k) + sumIntList C (ResArc.cost k) := by
    -- Helper: extract node sequence of length `W.length + 1` and chain properties of `IsResWalk`!
    have hwalk_props : ∀ (W : List (ResArc V)) (y : NetNode V), IsResWalk f W y →
        (∀ a ∈ W, a.avail f) ∧
        (∀ i : Nat, (h : i + 1 < W.length) → (W[i]'(by omega)).toNode s t = (W[i + 1]'h).fromNode s t) ∧
        (∀ hne : W ≠ [], (W.getLast hne).toNode s t = y) := by
      intro W; induction W with
      | nil => intro y _; exact ⟨(fun _ h => by cases h), (fun _ h => by simp at h), (fun h => absurd rfl h)⟩
      | cons a r ih =>
        intro y hW
        cases r with
        | nil =>
          rcases hW with ⟨ha, hto⟩
          refine ⟨(fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact ha; cases h),
                  (fun i hi => by simp at hi),
                  (fun _ => hto)⟩
        | cons b bs =>
          rcases hW with ⟨ha, hab, hr⟩
          rcases ih y hr with ⟨hrav, hrch, hrlast⟩
          refine ⟨(fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact ha; exact hrav x h),
                  (fun i hi => by
                    cases i with
                    | zero => exact hab
                    | succ i' => exact hrch i' (by simp at hi ⊢; omega)),
                  (fun _ => hrlast (by simp))⟩
    -- Helper: rebuild `IsResWalk` from chain properties!
    have hmk_walk : ∀ (W : List (ResArc V)) (y : NetNode V),
        (∀ a ∈ W, a.avail f) →
        (∀ i : Nat, (h : i + 1 < W.length) → (W[i]'(by omega)).toNode s t = (W[i + 1]'h).fromNode s t) →
        (∀ hne : W ≠ [], (W.getLast hne).toNode s t = y) →
        IsResWalk f W y := by
      intro W; induction W with
      | nil => intro _ _ _ _; trivial
      | cons a r ih =>
        intro y hav hch hlast
        cases r with
        | nil => exact ⟨hav a (List.Mem.head _), hlast (by simp)⟩
        | cons b bs =>
          refine ⟨hav a (List.Mem.head _), hch 0 (by simp), ?_⟩
          exact ih y (fun x hx => hav x (List.Mem.tail a hx))
            (fun i hi => hch (i + 1) (by simp at hi ⊢; omega))
            (fun _ => hlast (by simp))
    intro W y hWlen hW
    rcases hwalk_props W y hW with ⟨hWav, hWch, hWlast⟩
    -- Node list `vs` of length `W.length + 1 ≥ N + 1`, all in `nodes` (length `N`)!
    let vs : List (NetNode V) := W.map (ResArc.fromNode s t) ++ [y]
    have hvs_in : ∀ x ∈ vs, x ∈ nodes := by
      intro x hx
      rw [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩ | hy
      · exact (avail_endpoints_mem hst (hWav a ha)).1
      · rw [List.mem_singleton] at hy; subst hy
        have hWne : W ≠ [] := by intro h; subst h; simp at hWlen; omega
        have hlast_in : W.getLast hWne ∈ W := List.getLast_mem hWne
        rw [← hWlast hWne]
        exact (avail_endpoints_mem hst (hWav _ hlast_in)).2
    -- Since `vs.length = W.length + 1 > N = nodes.length`, `vs` cannot be `Nodup`!
    have hnot_nd : ¬ vs.Nodup := by
      intro hnd
      have hle := nodup_subset_len hnd hvs_in
      have hlen : vs.length = W.length + 1 := by simp [vs]
      omega
    -- Any non-Nodup list has a minimal-span duplicate pair `i < j` (so the slice `[i, j)` IS `Nodup`!)
    have hmin_dup : ∀ (l : List (NetNode V)), ¬ l.Nodup →
        ∃ i j : Nat, ∃ hi : i < j, ∃ hj : j < l.length,
          l[i]'(by omega) = l[j]'hj ∧ ((l.drop i).take (j - i)).Nodup := by
      -- First prove existence of SOME duplicate pair `(i, j)` with `i < j`!
      have hex_dup : ∀ (l : List (NetNode V)), ¬ l.Nodup →
          ∃ i j : Nat, ∃ hi : i < j, ∃ hj : j < l.length, l[i]'(by omega) = l[j]'hj := by
        intro l; induction l with
        | nil => intro h; exact absurd List.nodup_nil h
        | cons a r ih =>
          intro hnd
          by_cases ha : a ∈ r
          · rcases List.mem_iff_getElem.mp ha with ⟨k, hk, hka⟩
            exact ⟨0, k + 1, by omega, by simp; omega, by simpa using hka.symm⟩
          · have hrnd : ¬ r.Nodup := fun hr => hnd (List.nodup_cons.mpr ⟨ha, hr⟩)
            rcases ih hrnd with ⟨i, j, hij, hj, heq⟩
            exact ⟨i + 1, j + 1, by omega, by simp; omega, by simpa using heq⟩
      intro l hnd
      -- Choose a duplicate pair `(i, j)` minimizing `span = j - i`!
      have hwf_span : ∀ span : Nat,
          (∃ i j : Nat, j - i ≤ span ∧ ∃ hi : i < j, ∃ hj : j < l.length, l[i]'(by omega) = l[j]'hj) →
          ∃ i j : Nat, ∃ hi : i < j, ∃ hj : j < l.length,
            l[i]'(by omega) = l[j]'hj ∧ ((l.drop i).take (j - i)).Nodup := by
        intro span; induction span with
        | zero => rintro ⟨i, j, hle, hij, _⟩; omega
        | succ s ihs =>
          rintro ⟨i, j, hle, hij, hj, heq⟩
          by_cases hsmaller : ∃ i' j' : Nat, j' - i' ≤ s ∧ ∃ hi' : i' < j', ∃ hj' : j' < l.length, l[i']'(by omega) = l[j']'hj'
          · exact ihs hsmaller
          · refine ⟨i, j, hij, hj, heq, ?_⟩
            apply Classical.byContradiction; intro hslice_nd
            rcases hex_dup ((l.drop i).take (j - i)) hslice_nd with ⟨p, q, hpq, hq, heqpq⟩
            have hq_lt : q < j - i := by
              have : ((l.drop i).take (j - i)).length = j - i := by simp; omega
              omega
            have heq' : l[i + p]'(by omega) = l[i + q]'(by omega) := by
              simpa [List.getElem_take, List.getElem_drop] using heqpq
            exact hsmaller ⟨i + p, i + q, by omega, by omega, by omega, heq'⟩
      rcases hex_dup l hnd with ⟨i, j, hij, hj, heq⟩
      exact hwf_span (j - i) ⟨i, j, Nat.le_refl _, hij, hj, heq⟩
    rcases hmin_dup vs hnot_nd with ⟨i, j, hij, hj, heqij, hslice_nd⟩
    have hjW : j ≤ W.length := by simp [vs] at hj; omega
    -- Extract `C := (W.drop i).take (j - i)` and `W' := W.take i ++ W.drop j`!
    let C := (W.drop i).take (j - i)
    let W' := W.take i ++ W.drop j
    have hClen : C.length = j - i := by simp [C]; omega
    have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen; omega
    have hW_split : W = W.take i ++ C ++ W.drop j := by
      have h1 := (List.take_append_drop i W).symm
      have h2 := (List.take_append_drop (j - i) (W.drop i)).symm
      rw [List.drop_drop] at h2
      have hadd : i + (j - i) = j := by omega
      rw [hadd] at h2
      rw [List.append_assoc, ← h2]; exact h1
    -- Identify `vs[k]` for `k ≤ W.length`!
    have hvs_lt : ∀ k : Nat, (hk : k < W.length) → vs[k]'(by simp [vs]; omega) = (W[k]'hk).fromNode s t := by
      intro k hk
      have hlt : k < (W.map (ResArc.fromNode s t)).length := by simp; omega
      simp only [vs, List.getElem_append_left hlt, List.getElem_map]
    have hvs_last : vs[W.length]'(by simp [vs]) = y := by
      have hge : (W.map (ResArc.fromNode s t)).length ≤ W.length := by simp
      simp only [vs, List.getElem_append_right hge, List.length_map, Nat.sub_self, List.getElem_singleton]
    have hCget : ∀ k : Nat, (hk : k < C.length) → C[k]'hk = W[i + k]'(by omega) := by
      intro k hk; simp [C]
    -- Show `C` is a vertex-simple residual cycle!
    have hC_cyc : IsSimpleResCycle f C := by
      refine ⟨hCne, ?_, ?_, ?_, ?_⟩
      · -- `(C.map fromNode) = (vs.drop i).take (j - i)`!
        have hmap_eq : C.map (ResArc.fromNode s t) = (vs.drop i).take (j - i) := by
          apply List.ext_getElem
          · simp [C, vs]; omega
          · intro k hk1 hk2
            rw [List.getElem_map, hCget k (by simp at hk1; exact hk1)]
            rw [List.getElem_take, List.getElem_drop, hvs_lt (i + k) (by simp [C] at hk1; omega)]
        rw [hmap_eq]; exact hslice_nd
      · intro a ha
        have : a ∈ W := by rw [hW_split]; simp [ha]
        exact hWav a this
      · intro k hk
        rw [hCget k (by omega), hCget (k + 1) hk]
        have := hWch (i + k) (by omega)
        simpa [Nat.add_assoc] using this
      · intro hne'
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        rw [hCget (C.length - 1) (by omega), hCget 0 (by omega)]
        have hidx1 : i + (C.length - 1) = j - 1 := by omega
        have hidx2 : i + 0 = i := by omega
        simp only [hidx1, hidx2]
        have h1 : (W[j - 1]'(by omega)).toNode s t = vs[j]'hj := by
          by_cases hjeq : j = W.length
          · subst hjeq
            rw [hvs_last]
            have hWne : W ≠ [] := by intro h; subst h; simp at hWlen; omega
            have := hWlast hWne
            rw [List.getLast_eq_getElem] at this; exact this
          · have hlt : j < W.length := by omega
            rw [hvs_lt j hlt]
            have := hWch (j - 1) (by omega)
            simpa [show j - 1 + 1 = j by omega] using this
        rw [h1, ← heqij, hvs_lt i (by omega)]
    -- Show `W'` is a valid residual walk ending at `y`!
    have hW'_walk : IsResWalk f W' y := by
      apply hmk_walk
      · intro a ha
        rw [List.mem_append] at ha
        rcases ha with h1 | h2
        · exact hWav a (List.mem_of_mem_take h1)
        · exact hWav a (List.mem_of_mem_drop h2)
      · intro k hk
        have htlen : (W.take i).length = i := by simp; omega
        by_cases hk1 : k + 1 < i
        · simp only [W', List.getElem_append_left (by omega : k < (W.take i).length),
                     List.getElem_append_left (by omega : k + 1 < (W.take i).length), List.getElem_take]
          exact hWch k (by omega)
        · by_cases hk2 : k + 1 = i
          · -- Junction between `W[i - 1]` and `W[j]`!
            have hk_lt : k < (W.take i).length := by omega
            have hk1_ge : (W.take i).length ≤ k + 1 := by omega
            simp only [W', List.getElem_append_left hk_lt, List.getElem_append_right hk1_ge,
                       List.getElem_take, List.getElem_drop, htlen, show k + 1 - i = 0 by omega, Nat.add_zero]
            have hjlt : j < W.length := by simp [W', htlen] at hk; omega
            have hstep := hWch k (by omega)
            have hki : k + 1 = i := hk2
            rw [show (W[k + 1]'(by omega)).fromNode s t = vs[i]'(by simp [vs]; omega) by
              simp only [hki]; exact (hvs_lt i (by omega)).symm] at hstep
            rw [hstep, heqij, hvs_lt j hjlt]
          · -- Inside `W.drop j`!
            have hk_ge : (W.take i).length ≤ k := by omega
            have hk1_ge : (W.take i).length ≤ k + 1 := by omega
            simp only [W', List.getElem_append_right hk_ge, List.getElem_append_right hk1_ge,
                       List.getElem_drop, htlen]
            have := hWch (j + (k - i)) (by simp [W', htlen] at hk; omega)
            simpa [show j + (k - i) + 1 = j + (k + 1 - i) by omega] using this
      · intro hne'
        by_cases hdrop : W.drop j = []
        · -- `j = W.length`! Then `W' = W.take i`, last element is `W[i - 1]`, whose `toNode` is `vs[i] = vs[W.length] = y`!
          have hjeq : j = W.length := by
            have := congrArg List.length hdrop; simp at this; omega
          have hi0 : 1 ≤ i := by
            by_cases hz : i = 0
            · subst hz; simp [W', hdrop] at hne'
            · omega
          have hW'eq : W' = W.take i := by simp [W', hdrop]
          have hlast_eq : (W'.getLast hne') = W[i - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp only [W', hdrop, List.append_nil, List.getElem_take, List.length_take, Nat.min_eq_left (by omega : i ≤ W.length)]
          rw [hlast_eq]
          have hstep := hWch (i - 1) (by omega)
          have h1 : (W[i - 1 + 1]'(by omega)).fromNode s t = vs[i]'(by simp [vs]; omega) := by
            simpa [show i - 1 + 1 = i by omega] using (hvs_lt i (by omega)).symm
          rw [hstep, h1, heqij]; subst hjeq; exact hvs_last
        · -- `W.drop j ≠ []`, so last element of `W'` is last element of `W`!
          have hWne : W ≠ [] := by intro h; subst h; simp at hdrop
          have hlast_eq : W'.getLast hne' = W.getLast hWne := by
            simp only [W', List.getLast_append_of_ne_nil _ hdrop]
            rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
            congr 1; simp; have : (W.drop j).length ≠ 0 := by intro h; exact hdrop (List.eq_nil_of_length_eq_zero h)
            simp at this; omega
          rw [hlast_eq]; exact hWlast hWne
    refine ⟨C, W', hC_cyc, ?_, hW'_walk, ?_⟩
    · simp [W']; omega
    · have hsumW : sumIntList W (ResArc.cost k) = sumIntList (W.take i ++ C ++ W.drop j) (ResArc.cost k) :=
        congrArg (fun l => sumIntList l (ResArc.cost k)) hW_split
      rw [hsumW, sumIntList_append, sumIntList_append]
      dsimp only [W']; rw [sumIntList_append]; omega
  -- Now prove Bellman-Ford stabilizes at step `N - 1`!
  have hstab : ∀ y : NetNode V, bfTable G s t f k N y = bfTable G s t f k (N - 1) y := by
    intro y
    have hle : bfTable G s t f k N y ≤ bfTable G s t f k (N - 1) y := by
      have := hbf_mono (N - 1) y
      simpa [show N - 1 + 1 = N by omega] using this
    have hge : bfTable G s t f k (N - 1) y ≤ bfTable G s t f k N y := by
      rcases hbf_realize N y with ⟨W, hWlen, hW, hWc⟩
      by_cases hlt : W.length ≤ N - 1
      · rw [← hWc]; exact hwalk_ge_bf (N - 1) W y hlt hW
      · rcases hpeel_cycle W y (by omega) hW with ⟨C, W', hCcyc, hW'lt, hW', hcost_eq⟩
        have hW'ge := hwalk_ge_bf (N - 1) W' y (by omega) hW'
        have hCnn := hno_neg C hCcyc
        omega
    omega
  refine ⟨bfTable G s t f k (N - 1), fun a ha => ?_⟩
  have h1 := hbf_step (N - 1) a ha
  rw [show N - 1 + 1 = N by omega, hstab] at h1
  exact h1

/-- Complete Path-Packing Duality (`lem:packing`, Appendix B of `main.tex`, eq. `eq:packing`):
    for any connected `G`, `s ≠ t`, `1 ≤ k ≤ dist(s, t)`, and `τ = τ(G, s, t, k)`:
    1. Every finite list `ps` of simple `s`--`t` paths satisfies `packingScore G k ps ≤ τ`;
    2. Some finite list `ps` attains `packingScore G k ps = τ`! -/
theorem lem_packing {G : Graph V} {s t : V} {d k τ : Nat}
    (hst : s ≠ t) (hd : HasDist G s t d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (htau : HasTau G s t k τ) :
    (∀ ps : List (SimplePath G s t), packingScore G k ps ≤ (τ : Int)) ∧
    ∃ ps : List (SimplePath G s t), packingScore G k ps = (τ : Int) := by
  have hupper : ∀ ps : List (SimplePath G s t), packingScore G k ps ≤ (τ : Int) := by
    intro ps
    rcases htau.1 with ⟨T, hT, hTlen⟩
    have := packingScore_le_marked hT ps
    omega
  refine ⟨hupper, ?_⟩
  -- Obtain min-cost integral circulation `f*` and Bellman-Ford potentials `pot`!
  rcases exists_min_cost_circulation hst hd hk1 hkd with ⟨f, hfmin⟩
  have hno_neg : ∀ C : List (ResArc V), IsSimpleResCycle f C → 0 ≤ sumIntList C (ResArc.cost k) := by
    intro C hC
    rcases augment_simple_res_cycle (k := k) hst f C hC with ⟨f', hf'⟩
    have := hfmin f'; omega
  rcases bellman_ford_potentials (k := k) hst f hno_neg with ⟨pot, hpot⟩
  -- Key potential inequalities:
  have hpot_ret : ((k - 1 : Nat) : Int) ≤ pot .snk - pot .src := by
    have h := hpot .retFwd trivial
    simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at h; omega
  have hpot_paid : ∀ v, v ≠ s → v ≠ t → pot (.vout v) - pot (.vin v) ≤ 1 := by
    intro v hvs hvt
    have h := hpot (.paidFwd v) ⟨hvs, hvt⟩
    simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at h; omega
  have hpot_edge : ∀ u v, G.adj u v → u ≠ t → v ≠ s →
      pot (nodeIn s t v) ≤ pot (nodeOut s t u) := by
    intro u v hadj hut hvs
    have h := hpot (.edgeFwd u v) ⟨hadj, hut, hvs⟩
    simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at h; omega
  -- Define marked set `M_int` and `T := s :: t :: M_int`!
  let M_int : List V := G.verts.filter (fun v => decide (v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1))
  let T : List V := s :: t :: M_int
  have hs_nM : s ∉ M_int := by simp [M_int]
  have ht_nM : t ∉ M_int := by simp [M_int]
  have hT_nd : T.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨ht_nM, filter_nodup G.nodup _⟩⟩
    intro hm; rcases List.mem_cons.mp hm with h | h
    · exact hst h
    · exact hs_nM h
  -- Step A: `ValidMarkedSet G s t k T` by telescoping `pot` along any simple `s`--`t` path `P`!
  have hT_valid : ValidMarkedSet G s t k T := by
    refine ⟨hT_nd, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), fun P => ?_⟩
    -- Prove by induction on prefix length that `pot (nodeIn P[r]) - pot .src ≤ #(internal vertices in P[1..r-1] ∩ M_int)`!
    have htele : ∀ (r : Nat), (hr : r < P.verts.length) → 1 ≤ r →
        pot (nodeIn s t (P.verts[r]'hr)) - pot .src ≤
          (((P.verts.take r).filter (fun v => decide (v ∈ M_int))).length : Int) := by
      intro r; induction r with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm1 _
        have hstep_adj : G.adj (P.verts[m]'(by omega)) (P.verts[m + 1]'hm1) := P.adj_chain m hm1
        have hu_net : P.verts[m]'(by omega) ≠ t := by
          intro h
          have hlast : P.verts[P.verts.length - 1]'(by omega) = t := by
            rw [← List.getLast_eq_getElem P.ne_nil]; exact P.last_eq
          have heq := nodup_mem_unique P.nodup (by omega) (by omega) (h.trans hlast.symm)
          omega
        have hv_nes : P.verts[m + 1]'hm1 ≠ s := by
          intro h
          have hhd : P.verts[0]'(by omega) = s := by
            rw [← List.head_eq_getElem P.ne_nil]; exact P.head_eq
          have heq := nodup_mem_unique P.nodup hm1 (by omega) (h.trans hhd.symm)
          omega
        have hedge_le := hpot_edge _ _ hstep_adj hu_net hv_nes
        cases m with
        | zero =>
          have hu_s : P.verts[0]'(by omega) = s := by
            rw [← List.head_eq_getElem P.ne_nil]; exact P.head_eq
          rw [hu_s] at hedge_le
          have hout_s : nodeOut s t s = .src := by simp [nodeOut]
          rw [hout_s] at hedge_le
          have hnn : (0 : Int) ≤ (((P.verts.take 1).filter (fun v => decide (v ∈ M_int))).length : Int) := by omega
          omega
        | succ m' =>
          let u := P.verts[m' + 1]'(by omega)
          have hu_nes : u ≠ s := by
            intro h
            have hhd : P.verts[0]'(by omega) = s := by
              rw [← List.head_eq_getElem P.ne_nil]; exact P.head_eq
            have heq := nodup_mem_unique P.nodup (by omega) (by omega) (h.trans hhd.symm)
            omega
          have hu_net' : u ≠ t := hu_net
          have hih := ih (by omega) (by omega)
          have hin_u : nodeIn s t u = .vin u := by simp [nodeIn, hu_net', hu_nes]
          have hout_u : nodeOut s t u = .vout u := by simp [nodeOut, hu_net', hu_nes]
          rw [hin_u] at hih; rw [hout_u] at hedge_le
          have htake : P.verts.take (m' + 2) = P.verts.take (m' + 1) ++ [u] := by
            have := List.take_succ_eq_append_getElem (l := P.verts) (i := m' + 1) (by omega)
            exact this
          rw [htake, List.filter_append, List.length_append]
          have hjump : pot (.vout u) - pot (.vin u) ≤ if u ∈ M_int then (1 : Int) else 0 := by
            by_cases huM : u ∈ M_int
            · have h1 := hpot_paid u hu_nes hu_net; simp [huM, h1]
            · simp only [huM, ↓reduceIte]
              have h1 := hpot_paid u hu_nes hu_net
              have hne1 : pot (.vout u) - pot (.vin u) ≠ 1 := fun h =>
                huM (List.mem_filter.mpr ⟨G.complete u, decide_eq_true ⟨hu_nes, hu_net, h⟩⟩)
              omega
          have hfilt_u : (([u].filter (fun v => decide (v ∈ M_int))).length : Int) =
              if u ∈ M_int then 1 else 0 := by
            by_cases huM : u ∈ M_int <;> simp [huM]
          omega
    have hP2 : 2 ≤ P.verts.length := by
      cases h : P.verts with
      | nil => exact absurd h P.ne_nil
      | cons a r =>
        cases r with
        | nil =>
          have hs : a = s := by simpa [h] using P.head_eq
          have ht : a = t := by simpa [h] using P.last_eq
          exact absurd (hs.symm.trans ht) hst
        | cons _ _ => simp
    have hfin := htele (P.verts.length - 1) (by omega) (by omega)
    have hlast_t : P.verts[P.verts.length - 1]'(by omega) = t := by
      rw [← List.getLast_eq_getElem P.ne_nil]; exact P.last_eq
    rw [hlast_t] at hfin
    have hin_t : nodeIn s t t = .snk := by simp [nodeIn]
    rw [hin_t] at hfin
    -- `P.verts.take (len - 1)` filtered by `M_int` is a subset of `P.verts.filter (· ∈ M_int)`!
    have hsub_M : ((P.verts.take (P.verts.length - 1)).filter (fun v => decide (v ∈ M_int))).length ≤
        (P.verts.filter (fun v => decide (v ∈ M_int))).length := by
      apply nodup_subset_len (filter_nodup (P.nodup.sublist (List.take_sublist _ _)) _)
      intro v hv; rw [List.mem_filter] at hv ⊢
      exact ⟨List.mem_of_mem_take hv.1, hv.2⟩
    -- And `P.verts.filter (· ∈ T)` has length `(P.verts.filter (· ∈ M_int)).length + 2` (since `s, t ∈ P.verts` and `s, t ∉ M_int`)!
    have hT_vs_M : (P.verts.filter (fun v => decide (v ∈ M_int))).length + 2 ≤
        (P.verts.filter (fun v => decide (v ∈ T))).length := by
      have hdisj : (P.verts.filter (fun v => decide (v ∈ M_int))).length +
          (P.verts.filter (fun v => decide (v = s ∨ v = t))).length ≤
          (P.verts.filter (fun v => decide (v ∈ T))).length := by
        apply filter_len_disjoint_add
        · intro v _ hv; simp only [decide_eq_true_eq] at hv ⊢
          exact List.Mem.tail s (List.Mem.tail t hv)
        · intro v _ hv; simp only [decide_eq_true_eq] at hv ⊢
          rcases hv with rfl | rfl
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.head _)
        · intro v _ hv; simp only [decide_eq_true_eq] at hv
          simp only [decide_eq_false_iff_not]; rintro (rfl | rfl)
          · exact hs_nM hv
          · exact ht_nM hv
      have hst_len : 2 ≤ (P.verts.filter (fun v => decide (v = s ∨ v = t))).length := by
        have hsub : ([s, t] : List V).length ≤ (P.verts.filter (fun v => decide (v = s ∨ v = t))).length := by
          apply nodup_subset_len (List.nodup_cons.mpr ⟨by simp [hst], (by simp)⟩)
          intro v hv; rw [List.mem_filter]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨P.mem_head, decide_eq_true (Or.inl rfl)⟩
          · exact ⟨P.mem_last, decide_eq_true (Or.inr rfl)⟩
        simpa using hsub
      omega
    omega
  -- Step B: Complementary slackness gives `f.cost k = -(M_int.length : Int)`!
  have hcomp : f.cost k = -(M_int.length : Int) := by
    -- Compute reduced costs of every original arc type:
    have hrc_free : ∀ v, (f.free v : Int) * (pot (.vin v) - pot (.vout v)) =
        if v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1 then -1 else 0 := by
      intro v
      by_cases hi : v ≠ s ∧ v ≠ t
      · by_cases h1 : pot (.vout v) - pot (.vin v) = 1
        · -- `freeFwd v` cannot be available, so `f.free v = 1`!
          have hf1 : f.free v = 1 := by
            have hfc := f.free_cap v
            rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn)] at hfc
            have hne0 : f.free v ≠ 0 := fun hz => by
              have h := hpot (.freeFwd v) ⟨hi.1, hi.2, hz⟩
              simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at h; omega
            omega
          simp [hi, h1, hf1]; omega
        · simp only [h1, and_false, ↓reduceIte]
          by_cases hf0 : f.free v = 0
          · simp [hf0]
          · have hfb := hpot (.freeBwd v) ⟨hi.1, hi.2, by omega⟩
            simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at hfb
            have hpd := hpot_paid v hi.1 hi.2
            have hzero : pot (.vin v) - pot (.vout v) = 0 := by omega
            rw [hzero, Int.mul_zero]
      · have hfc := f.free_cap v; simp only [hi, ↓reduceIte] at hfc
        have hf0 : f.free v = 0 := by omega
        have hfalse : ¬(v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1) := fun h => hi ⟨h.1, h.2.1⟩
        simp [hf0, hfalse]
    have hrc_paid : ∀ v, (f.paid v : Int) * (1 + pot (.vin v) - pot (.vout v)) = 0 := by
      intro v
      by_cases hp0 : f.paid v = 0
      · simp [hp0]
      · have hi : v ≠ s ∧ v ≠ t := Classical.byContradiction fun h => hp0 (f.paid_int v h)
        have h1 := hpot_paid v hi.1 hi.2
        have h2 := hpot (.paidBwd v) ⟨hi.1, hi.2, by omega⟩
        simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at h2
        have hzero : 1 + pot (.vin v) - pot (.vout v) = 0 := by omega
        rw [hzero, Int.mul_zero]
    have hrc_edge : ∀ u v, (f.edge u v : Int) * (pot (nodeOut s t u) - pot (nodeIn s t v)) = 0 := by
      intro u v
      by_cases he0 : f.edge u v = 0
      · simp [he0]
      · have hok : G.adj u v ∧ u ≠ t ∧ v ≠ s := by
          refine ⟨Classical.byContradiction fun h => he0 (f.edge_ok u v (Or.inl h)),
                  fun h => he0 (f.edge_ok u v (Or.inr (Or.inl h))),
                  fun h => he0 (f.edge_ok u v (Or.inr (Or.inr h)))⟩
        have h1 := hpot_edge u v hok.1 hok.2.1 hok.2.2
        have h2 := hpot (.edgeBwd u v) ⟨hok.1, hok.2.1, hok.2.2, by omega⟩
        simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at h2
        have hzero : pot (nodeOut s t u) - pot (nodeIn s t v) = 0 := by omega
        rw [hzero, Int.mul_zero]
    have hrc_ret : (f.ret : Int) * (-((k - 1 : Nat) : Int) + pot .snk - pot .src) = 0 := by
      by_cases hr0 : f.ret = 0
      · simp [hr0]
      · have h2 := hpot .retBwd (by dsimp only [ResArc.avail]; omega)
        simp only [ResArc.toNode, ResArc.fromNode, ResArc.cost] at h2
        have hzero : -((k - 1 : Nat) : Int) + pot .snk - pot .src = 0 := by omega
        rw [hzero, Int.mul_zero]
    -- Now sum all reduced costs and cancel every `pot` term by flow conservation!
    have hsum_fp : sumIntList G.verts (fun v =>
        (f.free v : Int) * (pot (.vin v) - pot (.vout v)) +
        (f.paid v : Int) * (1 + pot (.vin v) - pot (.vout v))) = -(M_int.length : Int) := by
      have heq : sumIntList G.verts (fun v =>
          (f.free v : Int) * (pot (.vin v) - pot (.vout v)) +
          (f.paid v : Int) * (1 + pot (.vin v) - pot (.vout v))) =
        sumIntList G.verts (fun v =>
          -(if v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1 then (1 : Int) else 0)) := by
        apply sumIntList_congr; intro v _
        rw [hrc_free v, hrc_paid v, Int.add_zero]
        by_cases h : v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1 <;> simp [h]
      rw [heq]
      have hneg : ∀ (l : List V) (g : V → Int), sumIntList l (fun x => -g x) = -sumIntList l g := by
        intro l g; induction l with | nil => rfl | cons a r ih => simp only [sumIntList, ih]; omega
      rw [hneg]
      have hlen := sumIntList_filter_one G.verts (fun v => decide (v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1))
      have hcongr : sumIntList G.verts (fun v => if v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1 then (1 : Int) else 0) =
          sumIntList G.verts (fun v => if decide (v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1) then (1 : Int) else 0) := by
        apply sumIntList_congr; intro v _; by_cases h : v ≠ s ∧ v ≠ t ∧ pot (.vout v) - pot (.vin v) = 1 <;> simp [h]
      rw [hcongr, hlen]
    -- Double-sum of edge reduced costs = 0:
    have hsum_edge : sumIntList G.verts (fun u => sumIntList G.verts (fun v =>
        (f.edge u v : Int) * (pot (nodeOut s t u) - pot (nodeIn s t v)))) = 0 := by
      have h0 : ∀ u ∈ G.verts, sumIntList G.verts (fun v =>
          (f.edge u v : Int) * (pot (nodeOut s t u) - pot (nodeIn s t v))) = 0 := fun u _ => by
        rw [sumIntList_congr (fun v _ => hrc_edge u v), sumIntList_zero]
      rw [sumIntList_congr h0, sumIntList_zero]
    -- Expand `hsum_edge` into `∑_u outFlow u * pot(nodeOut u) - ∑_v inFlow v * pot(nodeIn v)`!
    have hsum_edge_exp : sumIntList G.verts (fun u => sumIntList G.verts (fun v =>
        (f.edge u v : Int) * (pot (nodeOut s t u) - pot (nodeIn s t v)))) =
      sumIntList G.verts (fun u => (outFlow G f.edge u : Int) * pot (nodeOut s t u)) -
      sumIntList G.verts (fun v => (inFlow G f.edge v : Int) * pot (nodeIn s t v)) := by
      have h1 : ∀ u, sumIntList G.verts (fun v =>
          (f.edge u v : Int) * (pot (nodeOut s t u) - pot (nodeIn s t v))) =
          (outFlow G f.edge u : Int) * pot (nodeOut s t u) -
          sumIntList G.verts (fun v => (f.edge u v : Int) * pot (nodeIn s t v)) := fun u => by
        have hmul : sumIntList G.verts (fun v =>
            (f.edge u v : Int) * (pot (nodeOut s t u) - pot (nodeIn s t v))) =
            sumIntList G.verts (fun v => (f.edge u v : Int) * pot (nodeOut s t u)) -
            sumIntList G.verts (fun v => (f.edge u v : Int) * pot (nodeIn s t v)) := by
          rw [← sumIntList_sub]; apply sumIntList_congr; intro v _; rw [Int.mul_sub]
        rw [hmul]; congr 1
        have hcomm : sumIntList G.verts (fun v => (f.edge u v : Int) * pot (nodeOut s t u)) =
            pot (nodeOut s t u) * sumIntList G.verts (fun v => (f.edge u v : Int)) := by
          rw [← sumIntList_mul_left]; apply sumIntList_congr; intro v _; rw [Int.mul_comm]
        rw [hcomm, sumIntList_ofNat, sumNatList_eq_total, Int.mul_comm]; rfl
      rw [sumIntList_congr (fun u _ => h1 u), sumIntList_sub]; congr 1
      rw [sumIntList_swap]
      apply sumIntList_congr; intro v _
      have hcomm : sumIntList G.verts (fun u => (f.edge u v : Int) * pot (nodeIn s t v)) =
          pot (nodeIn s t v) * sumIntList G.verts (fun u => (f.edge u v : Int)) := by
        rw [← sumIntList_mul_left]; apply sumIntList_congr; intro u _; rw [Int.mul_comm]
      rw [hcomm, sumIntList_ofNat, sumNatList_eq_total, Int.mul_comm]; rfl
    -- Now combine `hsum_fp + hsum_edge + hrc_ret = -(M_int.length : Int)`!
    -- Show vertex-by-vertex that all potential terms cancel at every `v ∈ G.verts`!
    have hin_s : inFlow G f.edge s = 0 := by
      unfold inFlow; have h0 : ∀ l : List V, BipartiteBalance.total l (fun u => f.edge u s) = 0 := by
        intro l; induction l with | nil => rfl | cons a r ih => rw [total_cons, f.edge_ok a s (Or.inr (Or.inr rfl)), ih]
      exact h0 G.verts
    have hout_t : outFlow G f.edge t = 0 := by
      unfold outFlow; have h0 : ∀ l : List V, BipartiteBalance.total l (fun v => f.edge t v) = 0 := by
        intro l; induction l with | nil => rfl | cons a r ih => rw [total_cons, f.edge_ok t a (Or.inr (Or.inl rfl)), ih]
      exact h0 G.verts
    have hpot_cancel : sumIntList G.verts (fun v =>
        ((f.free v : Int) * (pot (.vin v) - pot (.vout v)) +
         (f.paid v : Int) * (1 + pot (.vin v) - pot (.vout v))) +
        ((outFlow G f.edge v : Int) * pot (nodeOut s t v) -
         (inFlow G f.edge v : Int) * pot (nodeIn s t v))) =
      (BipartiteBalance.total G.verts f.paid : Int) + (f.ret : Int) * (pot .src - pot .snk) := by
      have hv_term : ∀ v : V,
          ((f.free v : Int) * (pot (.vin v) - pot (.vout v)) +
           (f.paid v : Int) * (1 + pot (.vin v) - pot (.vout v))) +
          ((outFlow G f.edge v : Int) * pot (nodeOut s t v) -
           (inFlow G f.edge v : Int) * pot (nodeIn s t v)) =
          (f.paid v : Int) + (if v = s then (f.ret : Int) * pot .src else 0) +
          (if v = t then -((f.ret : Int) * pot .snk) else 0) := fun v => by
        by_cases hvs : v = s
        · subst hvs
          have hfc := f.free_cap v; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hfc
          have hf0 : f.free v = 0 := by omega
          have hp0 : f.paid v = 0 := f.paid_int v (fun h => h.1 rfl)
          simp only [hf0, hp0, hin_s, f.bal_s, nodeOut, hst, ↓reduceIte]; omega
        · by_cases hvt : v = t
          · subst hvt
            have hfc := f.free_cap v; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hfc
            have hf0 : f.free v = 0 := by omega
            have hp0 : f.paid v = 0 := f.paid_int v (fun h => h.2 rfl)
            simp only [hf0, hp0, hout_t, f.bal_t, nodeIn, hvs, ↓reduceIte]; omega
          · have hbin := f.bal_vin v hvs hvt
            have hbout := f.bal_vout v hvs hvt
            simp only [nodeIn, nodeOut, hvs, hvt, ↓reduceIte, hbin, hbout]
            have hsum_cast : ((f.free v + f.paid v : Nat) : Int) = (f.free v : Int) + (f.paid v : Int) := by omega
            rw [hsum_cast, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one]
            omega
      rw [sumIntList_congr (fun v _ => hv_term v), sumIntList_add, sumIntList_add]
      rw [sumIntList_ofNat, sumNatList_eq_total]
      rw [sumIntList_indicator G.nodup (G.complete s) _, sumIntList_indicator G.nodup (G.complete t) _]
      rw [Int.mul_sub]; omega
    rw [sumIntList_add, sumIntList_sub, ← hsum_edge_exp, hsum_edge, hsum_fp, Int.add_zero] at hpot_cancel
    have hret_exp : (f.ret : Int) * (-((k - 1 : Nat) : Int) + pot .snk - pot .src) =
        -((k - 1 : Nat) : Int) * (f.ret : Int) - (f.ret : Int) * (pot .src - pot .snk) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_comm (f.ret : Int) (-((k - 1 : Nat) : Int))]
      omega
    rw [hret_exp, Int.neg_mul] at hrc_ret
    unfold Circulation.cost; omega
  -- Step C: Combine `hT_valid`, `hcomp`, and `circulation_to_packingScore`!
  have htau_le : (τ : Int) ≤ (T.length : Int) := by
    have := htau.2 T hT_valid; omega
  have hT_len : (T.length : Int) = 2 - f.cost k := by
    simp only [T, List.length_cons]; omega
  rcases circulation_to_packingScore hst hd hk1 hkd f with ⟨ps, hps⟩
  have hup := hupper ps
  exact ⟨ps, by omega⟩

end

end PathPacking

/-! ## Section 3: The Rectangle Lemma (`lem:rect`) -/

section RectangleLemma

/-- Explicit list of all cells `(i, j)` in an `a × b` grid (`0 ≤ i < a`, `0 ≤ j < b`). -/
def gridCells (a b : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap (fun i => (List.range b).map (fun j => (i, j)))

theorem gridCells_nodup (a b : Nat) : (gridCells a b).Nodup := by
  have haux : ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup →
      (l₁.flatMap (fun i => l₂.map (fun j => (i, j)))).Nodup := by
    intro l₁ l₂ h1 h2; induction l₁ with
    | nil => exact List.nodup_nil
    | cons x r ih =>
      rw [List.nodup_cons] at h1
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) h2, ih h1.2, ?_⟩
      intro p hp q hq heq; subst heq
      rw [List.mem_map] at hp; rcases hp with ⟨j1, _, rfl⟩
      rw [List.mem_flatMap] at hq; rcases hq with ⟨i2, hi2, hm⟩
      rw [List.mem_map] at hm; rcases hm with ⟨j2, _, hp2⟩
      exact h1.1 ((Prod.mk.inj hp2).1 ▸ hi2)
  exact haux (List.range a) (List.range b) List.nodup_range List.nodup_range

theorem mem_gridCells_iff {a b : Nat} (p : Nat × Nat) :
    p ∈ gridCells a b ↔ p.1 < a ∧ p.2 < b := by
  unfold gridCells
  rw [List.mem_flatMap]; constructor
  · rintro ⟨i, hi, hm⟩
    rw [List.mem_map] at hm; rcases hm with ⟨j, hj, rfl⟩
    exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, List.mem_range.mpr h1, List.mem_map.mpr ⟨p.2, List.mem_range.mpr h2, by cases p; rfl⟩⟩

/-- A monotone lattice path (`GridChain`) in an `a × b` grid (`a, b ≥ 1`): length `a + b - 1`,
    cells inside `[0, a) × [0, b)`, each step increments either the first or second coordinate by `1`. -/
def GridChain (a b : Nat) (ch : List (Nat × Nat)) : Prop :=
  ch.length = a + b - 1 ∧
  (∀ p ∈ ch, p.1 < a ∧ p.2 < b) ∧
  (∀ i : Nat, (h : i + 1 < ch.length) →
    let p := ch[i]'(by omega)
    let q := ch[i + 1]'h
    (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1))

theorem gridChain_coord_sum {a b : Nat} {ch : List (Nat × Nat)}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hch : GridChain a b ch) :
    ∀ k : Nat, (hk : k < ch.length) → (ch[k]'hk).1 + (ch[k]'hk).2 = k := by
  have hstep_sum : ∀ k : Nat, (hk : k < ch.length) →
      (ch[k]'hk).1 + (ch[k]'hk).2 = (ch[0]'(by omega)).1 + (ch[0]'(by omega)).2 + k := by
    intro k; induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hst := hch.2.2 k hk
      rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hlast_idx : ch.length - 1 < ch.length := by have := hch.1; omega
  have hlast_bd := hch.2.1 (ch[ch.length - 1]'hlast_idx) (List.getElem_mem hlast_idx)
  have hlast_eq := hstep_sum (ch.length - 1) hlast_idx
  have h0_zero : (ch[0]'(by have := hch.1; omega)).1 + (ch[0]'(by have := hch.1; omega)).2 = 0 := by
    have := hch.1; omega
  intro k hk; have := hstep_sum k hk; omega

theorem gridChain_nodup {a b : Nat} {ch : List (Nat × Nat)}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hch : GridChain a b ch) : ch.Nodup :=
  nodup_of_getElem_inj fun i j hi hj heq => by
    have h1 := gridChain_coord_sum ha hb hch i hi
    have h2 := gridChain_coord_sum ha hb hch j hj
    rw [heq] at h1; omega

theorem gridChain_endpoints {a b : Nat} {ch : List (Nat × Nat)}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hch : GridChain a b ch) :
    ch[0]'(by have := hch.1; omega) = (0, 0) ∧
    ch[ch.length - 1]'(by have := hch.1; omega) = (a - 1, b - 1) := by
  have hlen := hch.1
  have hlt0 : 0 < ch.length := by omega
  have hlt : ch.length - 1 < ch.length := by omega
  have h0 := gridChain_coord_sum ha hb hch 0 hlt0
  have hl := gridChain_coord_sum ha hb hch (ch.length - 1) hlt
  have hlb := hch.2.1 _ (List.getElem_mem hlt)
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

/-- Rectangle Lemma (`lem:rect`, Appendix B of `main.tex`):
    if every monotone chain in an `a × b` grid contains at most `δ + ε` unmarked cells,
    then the grid contains at least `(a - δ) * (b - ε)` marked cells (with `Nat` truncated subtraction `x_+`). -/
theorem rectangle_lemma (a b δ ε : Nat) (mark : Nat → Nat → Bool)
    (hchain : ∀ ch : List (Nat × Nat), GridChain a b ch →
      (ch.filter (fun p => !mark p.1 p.2)).length ≤ δ + ε) :
    (a - δ) * (b - ε) ≤ ((gridCells a b).filter (fun p => mark p.1 p.2)).length := by
  induction a generalizing b mark with
  | zero => simp
  | succ a' ih =>
    by_cases htriv : a' + 1 ≤ δ ∨ b ≤ ε
    · rcases htriv with h | h
      · have : a' + 1 - δ = 0 := by omega
        rw [this, Nat.zero_mul]; exact Nat.zero_le _
      · have : b - ε = 0 := by omega
        rw [this, Nat.mul_zero]; exact Nat.zero_le _
    · have ha_gt : δ ≤ a' := by omega
      have hb_pos : 1 ≤ b := by omega
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hb_gt : ε ≤ b' := by omega
      -- First row + last column `L` forms a `GridChain (a' + 1) (b' + 1)`!
      let L : List (Nat × Nat) :=
        (List.range (b' + 1)).map (fun j => (0, j)) ++
        (List.range a').map (fun i => (i + 1, b'))
      have hL_chain : GridChain (a' + 1) (b' + 1) L := by
        refine ⟨by simp [L]; omega, ?_, ?_⟩
        · intro p hp; simp only [L, List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact ⟨by omega, by omega⟩
        · intro k hk
          let L1 := (List.range (b' + 1)).map (fun j => (0, j))
          let L2 := (List.range a').map (fun i => (i + 1, b'))
          have hlen1 : L1.length = b' + 1 := by simp [L1]
          have hlen12 : (L1 ++ L2).length = a' + b' + 1 := by simp [L1, L2]; omega
          have hk' : k + 1 < (L1 ++ L2).length := hk
          by_cases hk1 : k + 1 < b' + 1
          · have hg1 : L[k]'(by omega) = (0, k) := by
              change (L1 ++ L2)[k]'(by omega) = _
              rw [List.getElem_append_left (by omega : k < L1.length)]
              simp [L1]
            have hg2 : L[k + 1]'hk = (0, k + 1) := by
              change (L1 ++ L2)[k + 1]'hk' = _
              rw [List.getElem_append_left (by omega : k + 1 < L1.length)]
              simp [L1]
            dsimp only; rw [hg1, hg2]; exact Or.inr ⟨rfl, rfl⟩
          · by_cases hk2 : k + 1 = b' + 1
            · have hg1 : L[k]'(by omega) = (0, b') := by
                change (L1 ++ L2)[k]'(by omega) = _
                rw [List.getElem_append_left (by omega : k < L1.length)]
                simp [L1]; omega
              have hg2 : L[k + 1]'hk = (1, b') := by
                change (L1 ++ L2)[k + 1]'hk' = _
                rw [List.getElem_append_right (by omega : L1.length ≤ k + 1)]
                simp [L2, hlen1, show k + 1 - (b' + 1) = 0 by omega]
              dsimp only; rw [hg1, hg2]; exact Or.inl ⟨rfl, rfl⟩
            · have hg1 : L[k]'(by omega) = (k - b', b') := by
                change (L1 ++ L2)[k]'(by omega) = _
                rw [List.getElem_append_right (by omega : L1.length ≤ k)]
                simp [L2, hlen1]; omega
              have hg2 : L[k + 1]'hk = (k + 1 - b', b') := by
                change (L1 ++ L2)[k + 1]'hk' = _
                rw [List.getElem_append_right (by omega : L1.length ≤ k + 1)]
                simp [L2, hlen1]; omega
              dsimp only; rw [hg1, hg2]; exact Or.inl ⟨by omega, rfl⟩
      have hL_unmark := hchain L hL_chain
      have hL_split := filter_len_add_not L (fun p => mark p.1 p.2)
      have hL_len : L.length = a' + b' + 1 := by simp [L]; omega
      have hL_mark : a' + b' + 1 ≤ (L.filter (fun p => mark p.1 p.2)).length + δ + ε := by omega
      -- Remaining `a' × b'` subgrid shifted by `(+1, 0)`!
      let sub : List (Nat × Nat) := (gridCells a' b').map (fun p => (p.1 + 1, p.2))
      have hL_nd : L.Nodup := gridChain_nodup (by omega) (by omega) hL_chain
      have hsub_nd : sub.Nodup :=
        nodup_map_inj (fun p q h => by
          cases p; cases q; have h1 := Prod.mk.inj h; exact Prod.ext (by omega) h1.2) (gridCells_nodup a' b')
      -- `L` and `sub` are disjoint subsets of `gridCells (a' + 1) (b' + 1)`!
      have hdisj_add : (L.filter (fun p => mark p.1 p.2)).length + (sub.filter (fun p => mark p.1 p.2)).length ≤
          ((gridCells (a' + 1) (b' + 1)).filter (fun p => mark p.1 p.2)).length := by
        have hnd_app : (L.filter (fun p => mark p.1 p.2) ++ sub.filter (fun p => mark p.1 p.2)).Nodup := by
          rw [List.nodup_append]
          refine ⟨filter_nodup hL_nd _, filter_nodup hsub_nd _, ?_⟩
          intro p hp q hq heq; subst heq
          rw [List.mem_filter] at hp hq
          have h1 := hp.1; have h2 := hq.1
          simp only [L, sub, List.mem_append, List.mem_map, List.mem_range] at h1 h2
          rcases h2 with ⟨r, hr, rfl⟩
          have hr' := (mem_gridCells_iff r).mp hr
          rcases h1 with ⟨j, _, h⟩ | ⟨i, _, h⟩
          · have := (Prod.mk.inj h).1; omega
          · have := (Prod.mk.inj h).2; omega
        have hsub_full : ∀ p ∈ L.filter (fun p => mark p.1 p.2) ++ sub.filter (fun p => mark p.1 p.2),
            p ∈ (gridCells (a' + 1) (b' + 1)).filter (fun p => mark p.1 p.2) := by
          intro p hp; rw [List.mem_append] at hp; rw [List.mem_filter]
          rcases hp with h1 | h2
          · rw [List.mem_filter] at h1
            exact ⟨(mem_gridCells_iff p).mpr (hL_chain.2.1 p h1.1), h1.2⟩
          · rw [List.mem_filter] at h2
            simp only [sub, List.mem_map] at h2
            rcases h2.1 with ⟨r, hr, rfl⟩
            have hr' := (mem_gridCells_iff r).mp hr
            exact ⟨(mem_gridCells_iff _).mpr ⟨by omega, by omega⟩, h2.2⟩
        have := nodup_subset_len hnd_app hsub_full
        rw [List.length_append] at this; exact this
      -- Bound `(sub.filter mark).length ≥ (a' - δ) * (b' - ε)` via IH!
      have hsub_mark : (a' - δ) * (b' - ε) ≤ (sub.filter (fun p => mark p.1 p.2)).length := by
        by_cases h0 : a' = 0 ∨ b' = 0
        · rcases h0 with rfl | rfl <;> simp
        · have ha'pos : 1 ≤ a' := by omega
          have hb'pos : 1 ≤ b' := by omega
          let mark' : Nat → Nat → Bool := fun i j => mark (i + 1) j
          have hsub_eq : (sub.filter (fun p => mark p.1 p.2)).length =
              ((gridCells a' b').filter (fun p => mark' p.1 p.2)).length := by
            simp only [sub, List.filter_map, List.length_map]; rfl
          rw [hsub_eq]
          apply ih b' mark'
          intro ch' hch'
          -- Extend `ch'` to `(0, 0) :: ch'.map (+1, 0) ++ [(a', b')]`!
          let ext : List (Nat × Nat) := (0, 0) :: (ch'.map (fun p => (p.1 + 1, p.2)) ++ [(a', b')])
          have hext_chain : GridChain (a' + 1) (b' + 1) ext := by
            have hend := gridChain_endpoints ha'pos hb'pos hch'
            have hclen := hch'.1
            refine ⟨by simp [ext, hclen]; omega, ?_, ?_⟩
            · intro p hp; simp only [ext, List.mem_cons, List.mem_append, List.mem_map] at hp
              rcases hp with rfl | (⟨q, hq, rfl⟩ | hlast)
              · exact ⟨by omega, by omega⟩
              · have := hch'.2.1 q hq; exact ⟨by omega, by omega⟩
              · rcases hlast with rfl | hnil
                · exact ⟨by omega, by omega⟩
                · cases hnil
            · intro k hk
              let M := ch'.map (fun p => (p.1 + 1, p.2))
              have hMlen : M.length = ch'.length := by simp [M]
              have hM1len : (M ++ [(a', b')]).length = ch'.length + 1 := by simp [M]
              cases k with
              | zero =>
                have hget1 : ext[1]'hk = (1, 0) := by
                  change (M ++ [(a', b')])[0]'(by omega) = (1, 0)
                  rw [List.getElem_append_left (by omega : 0 < M.length)]
                  simp [M, hend.1]
                have hget0 : ext[0]'(by omega) = (0, 0) := rfl
                dsimp only; rw [hget0, hget1]; exact Or.inl ⟨rfl, rfl⟩
              | succ k' =>
                have hk'lt : k' + 1 < (M ++ [(a', b')]).length := by simp [ext] at hk; omega
                by_cases hlast : k' + 1 < ch'.length
                · have h1 : ext[k' + 1]'(by omega) = ((ch'[k']'(by omega)).1 + 1, (ch'[k']'(by omega)).2) := by
                    change (M ++ [(a', b')])[k']'(by omega) = _
                    rw [List.getElem_append_left (by omega : k' < M.length)]; simp [M]
                  have h2 : ext[k' + 2]'hk = ((ch'[k' + 1]'hlast).1 + 1, (ch'[k' + 1]'hlast).2) := by
                    change (M ++ [(a', b')])[k' + 1]'hk'lt = _
                    rw [List.getElem_append_left (by omega : k' + 1 < M.length)]; simp [M]
                  dsimp only; rw [h1, h2]
                  rcases hch'.2.2 k' hlast with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
                  · exact Or.inl ⟨by omega, ha2⟩
                  · exact Or.inr ⟨by omega, ha2⟩
                · have hk'eq : k' = ch'.length - 1 := by simp [ext] at hk; omega
                  have h1 : ext[k' + 1]'(by omega) = (a', b' - 1) := by
                    change (M ++ [(a', b')])[k']'(by omega) = _
                    rw [List.getElem_append_left (by omega : k' < M.length)]
                    simp only [M, List.getElem_map]
                    have hch_end : ch'[k']'(by omega) = (a' - 1, b' - 1) := by
                      simpa [hk'eq] using hend.2
                    rw [hch_end]; exact Prod.ext (by omega) rfl
                  have h2 : ext[k' + 2]'hk = (a', b') := by
                    change (M ++ [(a', b')])[k' + 1]'hk'lt = _
                    rw [List.getElem_append_right (by omega : M.length ≤ k' + 1)]
                    simp [hMlen, show k' + 1 - ch'.length = 0 by omega]
                  dsimp only; rw [h1, h2]; exact Or.inr ⟨rfl, by omega⟩
          have hext_bd := hchain ext hext_chain
          have hsub_un : (ch'.filter (fun p => !mark' p.1 p.2)).length ≤
              (ext.filter (fun p => !mark p.1 p.2)).length := by
            have h1 : (ch'.filter (fun p => !mark' p.1 p.2)).length =
                ((ch'.map (fun p => (p.1 + 1, p.2))).filter (fun p => !mark p.1 p.2)).length := by
              simp [List.filter_map]; rfl
            rw [h1]; dsimp only [ext]
            rw [List.filter_cons, List.filter_append]
            cases (!mark 0 0) <;> simp <;> omega
          omega
      -- Combine algebraically: `(a' + 1 - δ) * (b' + 1 - ε) = (a' - δ) * (b' - ε) + (a' - δ) + (b' - ε) + 1`!
      have halg : (a' + 1 - δ) * (b' + 1 - ε) =
          (a' - δ) * (b' - ε) + (a' - δ) + (b' - ε) + 1 := by
        have h1 : a' + 1 - δ = (a' - δ) + 1 := by omega
        have h2 : b' + 1 - ε = (b' - ε) + 1 := by omega
        rw [h1, h2, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega

end RectangleLemma

/-! ## Section 4: Universal Product Inequality for `ρ` (`thm:rho-product`) -/

section ProductTheorem

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- Rooted ordinary pebbling upper bound `π(G, t) ≤ P`. -/
def HasRootedUpperPrice (G : Graph V) (t : V) (P : Nat) : Prop :=
  ∀ C : Board V, P ≤ mass G C → Solves G C t

omit [DecidableEq V] in
theorem hasUpperPrice_implies_rooted {G : Graph V} {P : Nat} (h : HasUpperPrice G P) (t : V) :
    HasRootedUpperPrice G t P := fun C hC => h C t hC

/-- `ρ(G, t) ≤ π(G, t)` for any `OrderedField K`. -/
theorem rho_le_rooted_pi (K : Type) [OrderedField K] {G : Graph V} {t : V} {r P : Nat}
    (hr : HasExactRhoK G K t r) (hP : HasRootedUpperPrice G t P) : r ≤ P := by
  by_cases hr0 : r = 0
  · omega
  · rcases hr.2 (by omega) with ⟨X, hXm, hXf⟩
    exact Classical.byContradiction fun hgt =>
      hXf (solves_implies_flowSolves G K (hP X (by omega)))

omit [DecidableEq V] [DecidableEq W] in
/-- Distance in the Cartesian product is the sum of factor distances! -/
theorem cart_hasDist {G : Graph V} {H : Graph W} {v a : V} {w b : W} {dG dH : Nat}
    (hdG : HasDist G v a dG) (hdH : HasDist H w b dH) :
    HasDist (Cart G H) (v, w) (a, b) (dG + dH) := by
  have hwalk_concat : ∀ {k₁ k₂ : Nat} {u₁ u₂ : V} {y₁ y₂ : W},
      WalkLen G u₁ u₂ k₁ → WalkLen H y₁ y₂ k₂ → WalkLen (Cart G H) (u₁, y₁) (u₂, y₂) (k₁ + k₂) := by
    intro k₁; induction k₁ with
    | zero =>
      intro k₂ u₁ u₂ y₁ y₂ h1 h2; subst h1; simp only [Nat.zero_add]
      induction k₂ generalizing y₁ with
      | zero => subst h2; rfl
      | succ m ih =>
        rcases h2 with ⟨z, hadj, hr⟩
        exact ⟨(u₁, z), Or.inl ⟨rfl, hadj⟩, ih hr⟩
    | succ m ih =>
      intro k₂ u₁ u₂ y₁ y₂ ⟨z, hadj, hr⟩ h2
      rw [Nat.succ_add]
      exact ⟨(z, y₁), Or.inr ⟨rfl, hadj⟩, ih hr h2⟩
  have hproj : ∀ {m : Nat} {p q : V × W},
      WalkLen (Cart G H) p q m → ∃ m₁ m₂, m₁ + m₂ = m ∧ WalkLen G p.1 q.1 m₁ ∧ WalkLen H p.2 q.2 m₂ := by
    intro m; induction m with
    | zero => intro p q h; subst h; exact ⟨0, 0, rfl, rfl, rfl⟩
    | succ m ih =>
      intro p q ⟨r, hadj, hrest⟩
      rcases ih hrest with ⟨m₁, m₂, hsum, hw1, hw2⟩
      rcases hadj with ⟨h1, hHadj⟩ | ⟨h2, hGadj⟩
      · refine ⟨m₁, m₂ + 1, by omega, ?_, ⟨r.2, hHadj, hw2⟩⟩
        rwa [h1]
      · refine ⟨m₁ + 1, m₂, by omega, ⟨r.1, hGadj, hw1⟩, ?_⟩
        rwa [h2]
  refine ⟨hwalk_concat hdG.1 hdH.1, fun m hm => ?_⟩
  rcases hproj hm with ⟨m₁, m₂, hsum, hw1, hw2⟩
  have h1 := hdG.2 m₁ hw1
  have h2 := hdH.2 m₂ hw2
  omega

/-- Greedily assign each vertex in the union of a path list to its first containing path,
    preserving `List.Sublist` order along each path! -/
def assignDisjoint {G : Graph V} {v a : V} (seen : List V) :
    List (SimplePath G v a) → List (SimplePath G v a × List V)
  | [] => []
  | P :: rest =>
    let A := P.verts.filter (fun x => decide (x ∉ seen))
    (P, A) :: assignDisjoint (seen ++ A) rest

theorem assignDisjoint_props {G : Graph V} {v a : V} (seen : List V) (ps : List (SimplePath G v a)) :
    (∀ x ∈ assignDisjoint seen ps, List.Sublist x.2 x.1.verts) ∧
    ((assignDisjoint seen ps).flatMap Prod.snd).Nodup ∧
    (∀ u ∈ (assignDisjoint seen ps).flatMap Prod.snd, u ∉ seen) ∧
    (∀ u, u ∈ (assignDisjoint seen ps).flatMap Prod.snd ↔ u ∉ seen ∧ ∃ P ∈ ps, u ∈ P.verts) := by
  induction ps generalizing seen with
  | nil => simp [assignDisjoint]
  | cons P rest ih =>
    let A := P.verts.filter (fun x => decide (x ∉ seen))
    rcases ih (seen ++ A) with ⟨hsub, hnd, hnot, hiff⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact List.filter_sublist
      · exact hsub x hxr
    · simp only [assignDisjoint, List.flatMap_cons, List.nodup_append]
      refine ⟨filter_nodup P.nodup _, hnd, ?_⟩
      intro x hx y hy heq; subst heq
      exact hnot x hy (List.mem_append_right seen hx)
    · intro u hu
      simp only [assignDisjoint, List.flatMap_cons, List.mem_append] at hu
      rcases hu with hA | hR
      · exact of_decide_eq_true (List.mem_filter.mp hA).2
      · intro hs; exact hnot u hR (List.mem_append_left A hs)
    · intro u
      simp only [assignDisjoint, List.flatMap_cons, List.mem_append]
      constructor
      · rintro (hA | hR)
        · rw [List.mem_filter] at hA
          exact ⟨of_decide_eq_true hA.2, P, List.Mem.head _, hA.1⟩
        · have h1 := (hiff u).mp hR
          exact ⟨fun hs => h1.1 (List.mem_append_left A hs),
                 h1.2.choose, List.Mem.tail _ h1.2.choose_spec.1, h1.2.choose_spec.2⟩
      · rintro ⟨hns, Q, hQ, huQ⟩
        by_cases huP : u ∈ P.verts
        · left; exact List.mem_filter.mpr ⟨huP, decide_eq_true hns⟩
        · right; apply (hiff u).mpr
          refine ⟨fun h => ?_, ?_⟩
          · rw [List.mem_append] at h
            rcases h with hs | hA
            · exact hns hs
            · exact huP (List.mem_filter.mp hA).1
          · rcases List.mem_cons.mp hQ with rfl | hQr
            · exact absurd huQ huP
            · exact ⟨Q, hQr, huQ⟩

/-- Existence of disjointly assigned paths achieving equation `(eq:assign)` in `thm:rho-product`. -/
theorem exists_assigned_paths (K : Type) [OrderedField K]
    {G : Graph V} (hconn : Connected G) {a : V} {p : Nat}
    (hp : HasExactRhoK G K a p) (v : V) {dG k : Nat}
    (hdG : HasDist G v a dG) (hk : k ≤ dG) :
    ∃ L : List (SimplePath G v a × List V),
      (∀ x ∈ L, List.Sublist x.2 x.1.verts) ∧
      (L.flatMap Prod.snd).Nodup ∧
      2 ^ k - (p - G.verts.length) ≤ sumNatList L (fun x => x.2.length - (x.1.len - k)) := by
  let α := p - G.verts.length
  by_cases hk0 : k = 0
  · subst hk0
    rcases walkLen_to_simplePath dG hdG.1 with ⟨P, _⟩
    refine ⟨[(P, P.verts)], ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_singleton.mp hx with rfl; exact List.Sublist.refl _
    · simpa using P.nodup
    · have hpos : 1 ≤ P.verts.length := by
        cases h : P.verts with | nil => exact absurd h P.ne_nil | cons _ _ => simp
      simp only [sumNatList, SimplePath.len]; omega
  · have hk1 : 1 ≤ k := by omega
    have hva : v ≠ a := fun h => by
      subst h; have := hdG.2 0 rfl; omega
    rcases exists_hasTau hdG hk with ⟨τ, htau⟩
    have hcut := (prop_rho_cut K G hconn a p).mp hp
    have hbd := hcut.1 v k dG τ hdG hk htau
    have hτ_le : τ ≤ G.verts.length := by
      rcases htau.1 with ⟨T, hT, hTlen⟩
      have := nodup_length_le_verts G hT.1; omega
    have hlow : 2 ^ k - α ≤ τ := by
      have hgp : G.verts.length ≤ p := by
        rcases one_off_target_not_flowSolves K (G := G) a with ⟨hm, hfail⟩
        exact Classical.byContradiction fun hlt => hfail (hp.1 _ (by omega))
      omega
    rcases lem_packing hva hdG hk1 hk htau with ⟨_, ps, hps⟩
    let L := assignDisjoint [] ps
    rcases assignDisjoint_props [] ps with ⟨hsub, hnd, _, hiff⟩
    refine ⟨L, hsub, hnd, ?_⟩
    -- Total assigned vertices = `(pathListUnion G ps).length`!
    have hlen_flat : (L.flatMap Prod.snd).length = (pathListUnion G ps).length := by
      apply nodup_length_eq_of_iff hnd (filter_nodup G.nodup _)
      intro u; rw [hiff u]; simp [G.complete u]
    have hsum_flat : ∀ (xs : List (SimplePath G v a × List V)),
        (xs.flatMap Prod.snd).length = sumNatList xs (fun x => x.2.length) := by
      intro xs; induction xs with
      | nil => rfl
      | cons x r ih => simp [List.flatMap_cons, List.length_append, sumNatList, ih]
    -- Also `sumIntList L (fun x => (x.1.len : Int) - k) = sumIntList ps (fun P => (P.len : Int) - k)`!
    have hsum_exc : ∀ (seen : List V) (qs : List (SimplePath G v a)),
        sumIntList (assignDisjoint seen qs) (fun x => (x.1.len : Int) - (k : Int)) =
        sumIntList qs (fun P => (P.len : Int) - (k : Int)) := by
      intro seen qs; induction qs generalizing seen with
      | nil => rfl
      | cons P r ih => simp [assignDisjoint, sumIntList, ih]
    have hstep_le : ((pathListUnion G ps).length : Int) - sumIntList ps (fun P => (P.len : Int) - (k : Int)) ≤
        (sumNatList L (fun x => x.2.length - (x.1.len - k)) : Int) := by
      rw [← hlen_flat, hsum_flat L, ← hsum_exc [] ps, ← sumIntList_ofNat, ← sumIntList_ofNat, ← sumIntList_sub]
      apply sumIntList_le; intro x hx
      -- Need `k ≤ x.1.len` so `(x.1.len : Int) - k = ((x.1.len - k : Nat) : Int)`!
      have hkd : k ≤ x.1.len := by
        have := hdG.2 x.1.len (simplePath_to_walkLen x.1); omega
      omega
    unfold packingScore at hps; omega

/-- Clean non-dependent version of strictly increasing index embedding for `List.Sublist`. -/
theorem sublist_strict_indices {α : Type} {A L : List α} (hsub : List.Sublist A L) :
    ∃ f : Nat → Nat,
      (∀ i < A.length, f i < L.length) ∧
      (∀ i j, i < j → j < A.length → f i < f j) ∧
      (∀ (i : Nat) (hi : i < A.length) (hf : f i < L.length), L[f i]'hf = A[i]'hi) := by
  induction hsub with
  | slnil =>
    exact ⟨fun _ => 0, fun _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ h _ => by simp at h⟩
  | cons a _ ih =>
    rcases ih with ⟨f, hlt, hinc, hget⟩
    refine ⟨fun i => f i + 1, fun i hi => by simp; exact hlt i hi,
            fun i j hij hj => by dsimp only; have := hinc i j hij hj; omega,
            fun i hi hf => by simp only [List.getElem_cons_succ]; exact hget i hi (by simp at hf; omega)⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨f, hlt, hinc, hget⟩
    refine ⟨fun i => match i with | 0 => 0 | i' + 1 => f i' + 1, ?_, ?_, ?_⟩
    · intro i hi; cases i with
      | zero => simp
      | succ i' => simp; exact hlt i' (by simp at hi; omega)
    · intro i j hij hj; cases i with
      | zero => cases j with | zero => omega | succ j' => dsimp only; omega
      | succ i' => cases j with | zero => omega | succ j' => dsimp only; have := hinc i' j' (by omega) (by simp at hj; omega); omega
    · intro i hi hf; cases i with
      | zero => simp
      | succ i' => simp only [List.getElem_cons_succ]; exact hget i' (by simp at hi; omega) (by simp at hf; omega)

/-- Build a monotone grid path segment from `(x₁, y₁)` to `(x₂, y₂)` (excluding `(x₂, y₂)`),
    moving horizontally then vertically. -/
def monoSeg (x₁ y₁ x₂ y₂ : Nat) : List (Nat × Nat) :=
  (List.range (x₂ - x₁)).map (fun dx => (x₁ + dx, y₁)) ++
  (List.range (y₂ - y₁)).map (fun dy => (x₂, y₁ + dy))

/-- Extending any `GridChain A.length B.length ch` along sublists `A ⊆ P.verts`, `B ⊆ Q.verts`
    produces a simple `(v, w)`--`(a, b)` path `R` in `Cart G H` of length `P.len + Q.len`
    passing through `(A[i], B[j])` for every `(i, j) ∈ ch`! -/
theorem sublist_gridChain_to_cart_path
    {G : Graph V} {H : Graph W} {v a : V} {w b : W}
    (P : SimplePath G v a) (A : List V) (hA : List.Sublist A P.verts)
    (Q : SimplePath H w b) (B : List W) (hB : List.Sublist B Q.verts)
    (hApos : 1 ≤ A.length) (hBpos : 1 ≤ B.length)
    (ch : List (Nat × Nat)) (hch : GridChain A.length B.length ch) :
    ∃ R : SimplePath (Cart G H) (v, w) (a, b),
      R.len = P.len + Q.len ∧
      ∀ (p : Nat × Nat), p ∈ ch → ∀ (h1 : p.1 < A.length) (h2 : p.2 < B.length),
        (A[p.1]'h1, B[p.2]'h2) ∈ R.verts := by
  rcases sublist_strict_indices hA with ⟨f, hflt, hfinc, hfget⟩
  rcases sublist_strict_indices hB with ⟨g, hglt, hginc, hgget⟩
  have hPpos : 1 ≤ P.verts.length := by have := hflt 0 (by omega); omega
  have hQpos : 1 ≤ Q.verts.length := by have := hglt 0 (by omega); omega
  -- Helper: glue two monotone segments/chains!
  have hseg_props : ∀ x₁ y₁ x₂ y₂ : Nat, x₁ ≤ x₂ → y₁ ≤ y₂ →
      (monoSeg x₁ y₁ x₂ y₂).length = (x₂ - x₁) + (y₂ - y₁) ∧
      (∀ p ∈ monoSeg x₁ y₁ x₂ y₂, x₁ ≤ p.1 ∧ p.1 ≤ x₂ ∧ y₁ ≤ p.2 ∧ p.2 ≤ y₂) ∧
      (∀ (k : Nat) (hk : k + 1 < (monoSeg x₁ y₁ x₂ y₂).length),
        let p := (monoSeg x₁ y₁ x₂ y₂)[k]'(by omega)
        let q := (monoSeg x₁ y₁ x₂ y₂)[k + 1]'hk
        (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1)) ∧
      (∀ hne : (monoSeg x₁ y₁ x₂ y₂) ≠ [],
        (monoSeg x₁ y₁ x₂ y₂)[0]'(by cases h : monoSeg x₁ y₁ x₂ y₂ with | nil => exact absurd h hne | cons _ _ => simp) = (x₁, y₁) ∧
        let last := (monoSeg x₁ y₁ x₂ y₂)[(monoSeg x₁ y₁ x₂ y₂).length - 1]'(by cases h : monoSeg x₁ y₁ x₂ y₂ with | nil => exact absurd h hne | cons _ _ => simp)
        (x₂ = last.1 + 1 ∧ y₂ = last.2) ∨ (x₂ = last.1 ∧ y₂ = last.2 + 1)) := by
    intro x₁ y₁ x₂ y₂ hx hy
    have hlen : (monoSeg x₁ y₁ x₂ y₂).length = (x₂ - x₁) + (y₂ - y₁) := by simp [monoSeg]
    refine ⟨hlen, ?_, ?_, ?_⟩
    · intro p hp; simp only [monoSeg, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨dx, hdx, rfl⟩ | ⟨dy, hdy, rfl⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩
    · intro k hk
      let seg1 := (List.range (x₂ - x₁)).map (fun dx => (x₁ + dx, y₁))
      let seg2 := (List.range (y₂ - y₁)).map (fun dy => (x₂, y₁ + dy))
      have hl1 : seg1.length = x₂ - x₁ := by simp [seg1]
      have hl12 : (seg1 ++ seg2).length = (x₂ - x₁) + (y₂ - y₁) := by simp [seg1, seg2]
      have hk' : k + 1 < (seg1 ++ seg2).length := hk
      by_cases hk1 : k + 1 < x₂ - x₁
      · have hg1 : (monoSeg x₁ y₁ x₂ y₂)[k]'(by omega) = (x₁ + k, y₁) := by
          change (seg1 ++ seg2)[k]'(by omega) = _
          rw [List.getElem_append_left (by omega : k < seg1.length)]; simp [seg1]
        have hg2 : (monoSeg x₁ y₁ x₂ y₂)[k + 1]'hk = (x₁ + (k + 1), y₁) := by
          change (seg1 ++ seg2)[k + 1]'hk' = _
          rw [List.getElem_append_left (by omega : k + 1 < seg1.length)]; simp [seg1]
        dsimp only; rw [hg1, hg2]; exact Or.inl ⟨by omega, rfl⟩
      · by_cases hk2 : k + 1 = x₂ - x₁
        · have hg1 : (monoSeg x₁ y₁ x₂ y₂)[k]'(by omega) = (x₁ + k, y₁) := by
            change (seg1 ++ seg2)[k]'(by omega) = _
            rw [List.getElem_append_left (by omega : k < seg1.length)]; simp [seg1]
          have hg2 : (monoSeg x₁ y₁ x₂ y₂)[k + 1]'hk = (x₂, y₁) := by
            change (seg1 ++ seg2)[k + 1]'hk' = _
            rw [List.getElem_append_right (by omega : seg1.length ≤ k + 1)]
            simp [seg2, hl1, show k + 1 - (x₂ - x₁) = 0 by omega]
          dsimp only; rw [hg1, hg2]; exact Or.inl ⟨by omega, rfl⟩
        · have hg1 : (monoSeg x₁ y₁ x₂ y₂)[k]'(by omega) = (x₂, y₁ + (k - (x₂ - x₁))) := by
            change (seg1 ++ seg2)[k]'(by omega) = _
            rw [List.getElem_append_right (by omega : seg1.length ≤ k)]; simp [seg2, hl1]
          have hg2 : (monoSeg x₁ y₁ x₂ y₂)[k + 1]'hk = (x₂, y₁ + (k + 1 - (x₂ - x₁))) := by
            change (seg1 ++ seg2)[k + 1]'hk' = _
            rw [List.getElem_append_right (by omega : seg1.length ≤ k + 1)]; simp [seg2, hl1]
          dsimp only; rw [hg1, hg2]; exact Or.inr ⟨rfl, by omega⟩
    · intro hne
      have hpos : 1 ≤ (x₂ - x₁) + (y₂ - y₁) := by
        cases h : monoSeg x₁ y₁ x₂ y₂ with | nil => exact absurd h hne | cons _ _ => rw [h] at hlen; simp at hlen; omega
      let seg1 := (List.range (x₂ - x₁)).map (fun dx => (x₁ + dx, y₁))
      let seg2 := (List.range (y₂ - y₁)).map (fun dy => (x₂, y₁ + dy))
      have hl1 : seg1.length = x₂ - x₁ := by simp [seg1]
      have hl12 : (seg1 ++ seg2).length = (x₂ - x₁) + (y₂ - y₁) := by simp [seg1, seg2]
      constructor
      · by_cases hx0 : 0 < x₂ - x₁
        · change (seg1 ++ seg2)[0]'(by omega) = _
          rw [List.getElem_append_left (by omega : 0 < seg1.length)]; simp [seg1]
        · change (seg1 ++ seg2)[0]'(by omega) = _
          rw [List.getElem_append_right (by omega : seg1.length ≤ 0)]
          simp [seg2, hl1]; omega
      · by_cases hy0 : 0 < y₂ - y₁
        · have hlast : (monoSeg x₁ y₁ x₂ y₂)[(monoSeg x₁ y₁ x₂ y₂).length - 1]'(by omega) = (x₂, y₁ + (y₂ - y₁ - 1)) := by
            change (seg1 ++ seg2)[(seg1 ++ seg2).length - 1]'(by omega) = _
            rw [List.getElem_append_right (by omega : seg1.length ≤ (seg1 ++ seg2).length - 1)]
            simp [seg2, hl1, hl12]; omega
          dsimp only; rw [hlast]; exact Or.inr ⟨rfl, by omega⟩
        · have hlast : (monoSeg x₁ y₁ x₂ y₂)[(monoSeg x₁ y₁ x₂ y₂).length - 1]'(by omega) = (x₁ + (x₂ - x₁ - 1), y₁) := by
            change (seg1 ++ seg2)[(seg1 ++ seg2).length - 1]'(by omega) = _
            rw [List.getElem_append_left (by omega : (seg1 ++ seg2).length - 1 < seg1.length)]
            simp [seg1, hl12]; omega
          dsimp only; rw [hlast]; exact Or.inl ⟨by omega, by omega⟩
  -- Build full `GridChain P.verts.length Q.verts.length` passing through every `(f p.1, g p.2)` (`p ∈ ch`)!
  -- Induct on any monotone chain of target grid points `pts` with `(0,0) ≤ pts[0] ≤ ... ≤ pts[last] ≤ (P.len, Q.len)`!
  have hbuild : ∀ (pts : List (Nat × Nat)) (x0 y0 : Nat),
      (∀ p ∈ pts, p.1 < P.verts.length ∧ p.2 < Q.verts.length) →
      (∀ hne : pts ≠ [], x0 ≤ (pts.head hne).1 ∧ y0 ≤ (pts.head hne).2) →
      (∀ i : Nat, (h : i + 1 < pts.length) →
        (pts[i]'(by omega)).1 ≤ (pts[i + 1]'h).1 ∧ (pts[i]'(by omega)).2 ≤ (pts[i + 1]'h).2) →
      x0 < P.verts.length → y0 < Q.verts.length →
      ∃ full : List (Nat × Nat),
        ∃ hflen : full.length = (P.len - x0) + (Q.len - y0) + 1,
        (∀ q ∈ full, x0 ≤ q.1 ∧ q.1 < P.verts.length ∧ y0 ≤ q.2 ∧ q.2 < Q.verts.length) ∧
        (∀ i : Nat, (h : i + 1 < full.length) →
          let p := full[i]'(by omega); let q := full[i + 1]'h
          (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1)) ∧
        full[0]'(by omega) = (x0, y0) ∧
        (∀ p ∈ pts, p ∈ full) := by
    intro pts; induction pts with
    | nil =>
      intro x0 y0 _ _ _ hx0 hy0
      let seg := monoSeg x0 y0 P.len Q.len
      let full := seg ++ [(P.len, Q.len)]
      have hsp := hseg_props x0 y0 P.len Q.len (by unfold SimplePath.len; omega) (by unfold SimplePath.len; omega)
      have hflen : full.length = (P.len - x0) + (Q.len - y0) + 1 := by simp [full, seg, hsp.1]
      refine ⟨full, hflen, ?_, ?_, ?_, (fun _ h => by cases h)⟩
      · intro q hq; rw [List.mem_append, List.mem_singleton] at hq
        rcases hq with hm | rfl
        · have := hsp.2.1 q hm; unfold SimplePath.len at *; omega
        · unfold SimplePath.len; omega
      · intro i hi
        have hlen1 : seg.length = (P.len - x0) + (Q.len - y0) := hsp.1
        by_cases h1 : i + 1 < seg.length
        · simp only [full, List.getElem_append_left (by omega : i < seg.length),
                     List.getElem_append_left h1]
          exact hsp.2.2.1 i h1
        · have hieq : i = seg.length - 1 := by simp [full] at hi; omega
          have hne : seg ≠ [] := by
            intro h; have h0 : seg.length = 0 := by rw [h]; rfl
            simp [full, h0] at hi
          have hg1 : full[i]'(by omega) = seg[seg.length - 1]'(by omega) := by
            dsimp only [full]; rw [List.getElem_append_left (by omega : i < seg.length)]; simp only [hieq]
          have hg2 : full[i + 1]'hi = (P.len, Q.len) := by
            simp only [full, List.getElem_append_right (by omega : seg.length ≤ i + 1),
                       show i + 1 - seg.length = 0 by omega, List.getElem_singleton]
          dsimp only; rw [hg1, hg2]
          exact (hsp.2.2.2 hne).2
      · by_cases hne : seg = []
        · have h0 : (P.len - x0) + (Q.len - y0) = 0 := by have := hsp.1; rw [show monoSeg x0 y0 P.len Q.len = [] from hne] at this; exact this.symm
          have hfeq : full = [(P.len, Q.len)] := by simp [full, hne]
          have hg0 : full[0]'(by omega) = (P.len, Q.len) := by simp [full, hne]
          rw [hg0]; unfold SimplePath.len at *; exact Prod.ext (by omega) (by omega)
        · have hpos : 0 < seg.length := by cases h : seg with | nil => exact absurd h hne | cons _ _ => simp
          have hg0 : full[0]'(by omega) = seg[0]'hpos := by
            simp only [full, List.getElem_append_left hpos]
          rw [hg0]; exact (hsp.2.2.2 hne).1
    | cons p rest ih =>
      intro x0 y0 hbd hhd hinc hx0 hy0
      have hp_bd := hbd p (List.Mem.head rest)
      have hp_ge := hhd (by simp)
      simp only [List.head_cons] at hp_ge
      have hrest_hd : ∀ hne : rest ≠ [], p.1 ≤ (rest.head hne).1 ∧ p.2 ≤ (rest.head hne).2 := by
        intro hne
        cases rest with
        | nil => exact absurd rfl hne
        | cons q qs =>
          have := hinc 0 (by simp)
          simpa using this
      have hrest_inc : ∀ i : Nat, (h : i + 1 < rest.length) →
          (rest[i]'(by omega)).1 ≤ (rest[i + 1]'h).1 ∧ (rest[i]'(by omega)).2 ≤ (rest[i + 1]'h).2 :=
        fun i hi => hinc (i + 1) (by simp at hi ⊢; omega)
      rcases ih p.1 p.2 (fun q hq => hbd q (List.Mem.tail p hq)) hrest_hd hrest_inc hp_bd.1 hp_bd.2 with
        ⟨tail, htlen, htbd, htstep, ht0, htmem⟩
      let seg := monoSeg x0 y0 p.1 p.2
      have hsp := hseg_props x0 y0 p.1 p.2 hp_ge.1 hp_ge.2
      let full := seg ++ tail
      have hfull_len : full.length = (P.len - x0) + (Q.len - y0) + 1 := by
        have h1 : seg.length = (p.1 - x0) + (p.2 - y0) := hsp.1
        simp only [full, List.length_append, h1, htlen]; unfold SimplePath.len at *; omega
      refine ⟨full, hfull_len, ?_, ?_, ?_, ?_⟩
      · intro q hq; rw [List.mem_append] at hq
        rcases hq with h1 | h2
        · have := hsp.2.1 q h1; omega
        · have := htbd q h2; omega
      · intro i hi
        by_cases h1 : i + 1 < seg.length
        · simp only [full, List.getElem_append_left (by omega : i < seg.length),
                     List.getElem_append_left h1]
          exact hsp.2.2.1 i h1
        · by_cases h2 : i + 1 = seg.length
          · have hne : seg ≠ [] := by intro h; rw [h] at h2; simp at h2
            have hg1 : full[i]'(by omega) = seg[seg.length - 1]'(by omega) := by
              dsimp only [full]; rw [List.getElem_append_left (by omega : i < seg.length)]; simp only [show i = seg.length - 1 by omega]
            have hg2 : full[i + 1]'hi = (p.1, p.2) := by
              simp only [full, List.getElem_append_right (by omega : seg.length ≤ i + 1),
                         show i + 1 - seg.length = 0 by omega, ht0]
            dsimp only; rw [hg1, hg2]
            exact (hsp.2.2.2 hne).2
          · simp only [full, List.getElem_append_right (by omega : seg.length ≤ i),
                       List.getElem_append_right (by omega : seg.length ≤ i + 1)]
            have := htstep (i - seg.length) (by simp [full] at hi; omega)
            simpa [show i - seg.length + 1 = i + 1 - seg.length by omega] using this
      · by_cases hne : seg = []
        · have h0 : (p.1 - x0) + (p.2 - y0) = 0 := by have := hsp.1; rw [show monoSeg x0 y0 p.1 p.2 = [] from hne] at this; exact this.symm
          have hg0 : full[0]'(by omega) = tail[0]'(by omega) := by simp [full, hne]
          rw [hg0, ht0]; exact Prod.ext (by omega) (by omega)
        · have hpos : 0 < seg.length := by cases h : seg with | nil => exact absurd h hne | cons _ _ => simp
          have hg0 : full[0]'(by omega) = seg[0]'hpos := by simp only [full, List.getElem_append_left hpos]
          rw [hg0]; exact (hsp.2.2.2 hne).1
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
        · apply List.mem_append_right seg
          have hmem0 : tail[0]'(by omega) ∈ tail := List.getElem_mem (by omega)
          rw [ht0] at hmem0; cases q; exact hmem0
        · exact List.mem_append_right seg (htmem q hqr)
  let pts := ch.map (fun p => (f p.1, g p.2))
  have hpts_bd : ∀ q ∈ pts, q.1 < P.verts.length ∧ q.2 < Q.verts.length := by
    intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨p, hp, rfl⟩
    have := hch.2.1 p hp
    exact ⟨hflt p.1 this.1, hglt p.2 this.2⟩
  have hpts_inc : ∀ i : Nat, (h : i + 1 < pts.length) →
      (pts[i]'(by omega)).1 ≤ (pts[i + 1]'h).1 ∧ (pts[i]'(by omega)).2 ≤ (pts[i + 1]'h).2 := by
    intro i hi; simp only [pts, List.getElem_map]
    have hi' : i + 1 < ch.length := by simp [pts] at hi; exact hi
    have hstep := hch.2.2 i hi'
    have hbd1 := hch.2.1 (ch[i]'(by omega)) (List.getElem_mem (by omega))
    have hbd2 := hch.2.1 (ch[i + 1]'hi') (List.getElem_mem hi')
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨Nat.le_of_lt (hfinc _ _ (by omega) hbd2.1), by rw [h2]; exact Nat.le_refl _⟩
    · refine ⟨by rw [h1]; exact Nat.le_refl _, Nat.le_of_lt (hginc _ _ (by omega) hbd2.2)⟩
  rcases hbuild pts 0 0 hpts_bd (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) hpts_inc hPpos hQpos with
    ⟨full, hflen, hfbd, hfstep, _, hfmem⟩
  have hfull_chain : GridChain P.verts.length Q.verts.length full := by
    refine ⟨by unfold SimplePath.len at hflen; omega,
            fun q hq => ⟨(hfbd q hq).2.1, (hfbd q hq).2.2.2⟩, hfstep⟩
  have hfull_end := gridChain_endpoints hPpos hQpos hfull_chain
  have hfull_nd := gridChain_nodup hPpos hQpos hfull_chain
  -- Map `full` into `V × W` via `P.verts` and `Q.verts`!
  let mapVert (q : Nat × Nat) : V × W :=
    if h : q.1 < P.verts.length ∧ q.2 < Q.verts.length then (P.verts[q.1]'h.1, Q.verts[q.2]'h.2) else (v, w)
  let Rverts := full.map mapVert
  have hR_ne : Rverts ≠ [] := by intro h; rw [List.map_eq_nil_iff] at h; rw [h] at hflen; simp at hflen
  have hR_nd : Rverts.Nodup := by
    apply nodup_of_getElem_inj
    intro i j hi hj heq
    have hi' : i < full.length := by simp [Rverts] at hi; exact hi
    have hj' : j < full.length := by simp [Rverts] at hj; exact hj
    simp only [Rverts, List.getElem_map] at heq
    have hbi := hfull_chain.2.1 (full[i]'hi') (List.getElem_mem hi')
    have hbj := hfull_chain.2.1 (full[j]'hj') (List.getElem_mem hj')
    simp only [mapVert, hbi, hbj, and_self, ↓reduceDIte] at heq
    have h1 := nodup_mem_unique P.nodup hbi.1 hbj.1 (Prod.mk.inj heq).1
    have h2 := nodup_mem_unique Q.nodup hbi.2 hbj.2 (Prod.mk.inj heq).2
    have hqeq : full[i]'hi' = full[j]'hj' := Prod.ext h1 h2
    exact nodup_mem_unique hfull_nd hi' hj' hqeq
  have hR_hd : Rverts.head hR_ne = (v, w) := by
    rw [List.head_eq_getElem]
    have hP0 : 0 < P.verts.length := by omega
    have hQ0 : 0 < Q.verts.length := by omega
    simp only [Rverts, List.getElem_map, hfull_end.1, mapVert, hP0, hQ0, and_self, ↓reduceDIte]
    have h1 : P.verts[0]'hP0 = v := by rw [← List.head_eq_getElem P.ne_nil]; exact P.head_eq
    have h2 : Q.verts[0]'hQ0 = w := by rw [← List.head_eq_getElem Q.ne_nil]; exact Q.head_eq
    exact Prod.ext h1 h2
  have hR_last : Rverts.getLast hR_ne = (a, b) := by
    rw [List.getLast_eq_getElem]
    have hidx : Rverts.length - 1 = full.length - 1 := by simp [Rverts]
    simp only [Rverts, List.getElem_map, List.length_map, hfull_end.2, mapVert]
    have h1lt : P.verts.length - 1 < P.verts.length := by omega
    have h2lt : Q.verts.length - 1 < Q.verts.length := by omega
    simp only [h1lt, h2lt, and_self, ↓reduceDIte]
    have h1 : P.verts[P.verts.length - 1]'h1lt = a := by rw [← List.getLast_eq_getElem P.ne_nil]; exact P.last_eq
    have h2 : Q.verts[Q.verts.length - 1]'h2lt = b := by rw [← List.getLast_eq_getElem Q.ne_nil]; exact Q.last_eq
    exact Prod.ext h1 h2
  have hR_adj : ∀ i : Nat, (h : i + 1 < Rverts.length) →
      (Cart G H).adj (Rverts[i]'(by omega)) (Rverts[i + 1]'h) := by
    intro i hi
    have hi' : i + 1 < full.length := by simp [Rverts] at hi; exact hi
    simp only [Rverts, List.getElem_map]
    have hbi := hfull_chain.2.1 (full[i]'(by omega)) (List.getElem_mem (by omega))
    have hbi1 := hfull_chain.2.1 (full[i + 1]'hi') (List.getElem_mem hi')
    simp only [mapVert, hbi, hbi1, and_self, ↓reduceDIte]
    rcases hfstep i hi' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; refine ⟨by dsimp only; congr 1; exact h2.symm, ?_⟩
      have hadj := P.adj_chain (full[i]'(by omega)).1 (by omega)
      simpa only [h1] using hadj
    · left; refine ⟨by dsimp only; congr 1; exact h1.symm, ?_⟩
      have hadj := Q.adj_chain (full[i]'(by omega)).2 (by omega)
      simpa only [h2] using hadj
  let R : SimplePath (Cart G H) (v, w) (a, b) := {
    verts := Rverts, ne_nil := hR_ne, nodup := hR_nd,
    head_eq := hR_hd, last_eq := hR_last, adj_chain := hR_adj
  }
  refine ⟨R, ?_, ?_⟩
  · dsimp only [R, SimplePath.len, Rverts]; rw [List.length_map, hflen]; unfold SimplePath.len; omega
  · intro p hp h1 h2
    have hq_in : (f p.1, g p.2) ∈ full := hfmem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hm : mapVert (f p.1, g p.2) ∈ Rverts := List.mem_map.mpr ⟨_, hq_in, rfl⟩
    have hf1 := hflt p.1 h1
    have hg2 := hglt p.2 h2
    simp only [mapVert, hf1, hg2, and_self, ↓reduceDIte, hfget p.1 h1 hf1, hgget p.2 h2 hg2] at hm
    exact hm

/-- Elementary monotonicity lemma for `f(x, y) = x*y - (x - α)_+ * (y - β)_+` in `Nat`:
    if `x ≤ g + α` and `y ≤ h + β`, then `x * y + g * h ≤ (g + α) * (h + β) + (x - α) * (y - β)`. -/
theorem prod_trunc_mono (g h α β x y : Nat) (hx : x ≤ g + α) (hy : y ≤ h + β) :
    x * y + g * h ≤ (g + α) * (h + β) + (x - α) * (y - β) := by
  by_cases hxa : x ≤ α
  · have h1 : x * y ≤ α * (h + β) := Nat.mul_le_mul hxa hy
    have h2 : (g + α) * (h + β) = g * h + g * β + α * h + α * β := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h3 : α * (h + β) = α * h + α * β := Nat.mul_add α h β
    omega
  · by_cases hyb : y ≤ β
    · have h1 : x * y ≤ (g + α) * β := Nat.mul_le_mul hx hyb
      have h2 : (g + α) * (h + β) = g * h + g * β + α * h + α * β := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3 : (g + α) * β = g * β + α * β := Nat.add_mul g α β
      omega
    · let x' := x - α
      let y' := y - β
      have hx' : x = α + x' := by omega
      have hy' : y = β + y' := by omega
      have hx'le : x' ≤ g := by omega
      have hy'le : y' ≤ h := by omega
      have h1 : x * y = α * β + α * y' + x' * β + x' * y' := by
        rw [hx', hy', Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hxy : x' * y' = (x - α) * (y - β) := rfl
      rw [hxy] at h1
      have h2 : (g + α) * (h + β) = g * h + g * β + α * h + α * β := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3 : α * y' ≤ α * h := Nat.mul_le_mul_left α hy'le
      have h4 : x' * β ≤ g * β := Nat.mul_le_mul_right β hx'le
      omega

/-- **Theorem `thm:rho-product`** (Appendix B of `main.tex`, eq. `eq:rho-prod`):
    Universal product inequality for the real-move relaxation `ρ` over every `OrderedField K`:
      `ρ(G □ H, (a, b)) ≤ ρ(G, a) * ρ(H, b)`,
    and combined with `ρ ≤ π`, `ρ(G □ H, (a, b)) ≤ π(G, a) * π(H, b)`. -/
theorem thm_rho_product (K : Type) [OrderedField K]
    {G : Graph V} {H : Graph W} (hG : Connected G) (hH : Connected H)
    (a : V) (b : W) {p q r : Nat}
    (hp : HasExactRhoK G K a p) (hq : HasExactRhoK H K b q)
    (hr : HasExactRhoK (Cart G H) K (a, b) r) :
    r ≤ p * q := by
  let g := G.verts.length
  let h := H.verts.length
  have hgp : g ≤ p := by
    rcases one_off_target_not_flowSolves K (G := G) a with ⟨hm, hfail⟩
    exact Classical.byContradiction fun hlt => hfail (hp.1 _ (by omega))
  have hhq : h ≤ q := by
    rcases one_off_target_not_flowSolves K (G := H) b with ⟨hm, hfail⟩
    exact Classical.byContradiction fun hlt => hfail (hq.1 _ (by omega))
  let α := p - g
  let β := q - h
  have hcart_len : (Cart G H).verts.length = g * h := by
    have haux : ∀ (l₁ : List V) (l₂ : List W),
        (l₁.flatMap (fun u => l₂.map (fun v => (u, v)))).length = l₁.length * l₂.length := by
      intro l₁ l₂; induction l₁ with
      | nil => simp
      | cons _ r ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    exact haux G.verts H.verts
  -- By `prop_rho_cut` on `Cart G H`, it suffices to show `2^K_int + g*h - τ_prod ≤ p * q` for every
  -- starting pair `(v, w)`, `K_int ≤ dist((v, w), (a, b))`, and valid marked set `C`!
  have hcut_G := (prop_rho_cut K G hG a p).mp hp
  have hcut_H := (prop_rho_cut K H hH b q).mp hq
  have hcut_prod := (prop_rho_cut K (Cart G H) (Cart.connected hG hH) (a, b) r).mp hr
  rcases hcut_prod.2 with ⟨⟨v, w⟩, K_int, dP, τP, hdP, hK_le, hτP, hreq⟩
  rcases exists_hasDist hG v a with ⟨dG, hdG⟩
  rcases exists_hasDist hH w b with ⟨dH, hdH⟩
  have hd_eq : dP = dG + dH := by
    have hcd := cart_hasDist hdG hdH
    exact Nat.le_antisymm (hdP.2 _ hcd.1) (hcd.2 _ hdP.1)
  -- Split `K_int = k + l` with `k ≤ dG`, `l ≤ dH`!
  let k := min K_int dG
  let l := K_int - k
  have hk_le : k ≤ dG := Nat.min_le_right K_int dG
  have hl_le : l ≤ dH := by omega
  have hkl : k + l = K_int := by omega
  -- Apply `exists_assigned_paths` to both factors!
  rcases exists_assigned_paths K hG hp v hdG hk_le with ⟨LG, hLG_sub, hLG_nd, hLG_bd⟩
  rcases exists_assigned_paths K hH hq w hdH hl_le with ⟨LH, hLH_sub, hLH_nd, hLH_bd⟩
  -- Pick a minimum valid marked set `C` achieving `|C| = τP`!
  rcases hτP.1 with ⟨C, hC_valid, hClen⟩
  -- Step 1: For every `(P, A) ∈ LG` and `(Q, B) ∈ LH`, apply `rectangle_lemma` to `A × B`!
  have hrect_one : ∀ (x : SimplePath G v a × List V) (y : SimplePath H w b × List W),
      x ∈ LG → y ∈ LH →
      (x.2.length - (x.1.len - k)) * (y.2.length - (y.1.len - l)) ≤
      ((x.2.flatMap (fun u => y.2.map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).length := by
    intro x y hx hy
    rcases x with ⟨P, A⟩; rcases y with ⟨Q, B⟩
    by_cases h0 : A.length = 0 ∨ B.length = 0
    · rcases h0 with h | h <;> simp [h]
    · have hApos : 1 ≤ A.length := by omega
      have hBpos : 1 ≤ B.length := by omega
      have hAsub : List.Sublist A P.verts := hLG_sub (P, A) hx
      have hBsub : List.Sublist B Q.verts := hLH_sub (Q, B) hy
      have hAnd : A.Nodup := P.nodup.sublist hAsub
      have hBnd : B.Nodup := Q.nodup.sublist hBsub
      let mark : Nat → Nat → Bool := fun i j =>
        if h : i < A.length ∧ j < B.length then decide ((A[i]'h.1, B[j]'h.2) ∈ C) else false
      have hrect := rectangle_lemma A.length B.length (P.len - k) (Q.len - l) mark (by
        intro ch hch
        rcases sublist_gridChain_to_cart_path P A hAsub Q B hBsub hApos hBpos ch hch with ⟨R, hRlen, hRmem⟩
        -- Count unmarked cells of `ch` by injection into `R.verts.filter (· ∉ C)`!
        have hch_nd : ch.Nodup := gridChain_nodup hApos hBpos hch
        let toVert (p : Nat × Nat) : V × W :=
          if h : p.1 < A.length ∧ p.2 < B.length then (A[p.1]'h.1, B[p.2]'h.2) else (v, w)
        have hmap_nd : ((ch.filter (fun p => !mark p.1 p.2)).map toVert).Nodup := by
          have hsub_ch : ∀ p ∈ ch.filter (fun p => !mark p.1 p.2), p.1 < A.length ∧ p.2 < B.length :=
            fun p hp => hch.2.1 p (List.mem_filter.mp hp).1
          have hinj : ∀ (l : List (Nat × Nat)), l.Nodup → (∀ p ∈ l, p.1 < A.length ∧ p.2 < B.length) →
              (l.map toVert).Nodup := by
            intro xs hnd hbd; induction xs with
            | nil => exact List.nodup_nil
            | cons p rs ihr =>
              rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihr hnd.2 (fun q hq => hbd q (List.Mem.tail p hq))⟩
              intro hm; rw [List.mem_map] at hm; rcases hm with ⟨q, hq, heq⟩
              have hbp := hbd p (List.Mem.head rs)
              have hbq := hbd q (List.Mem.tail p hq)
              simp only [toVert, hbp, hbq, and_self, ↓reduceDIte] at heq
              have h1 := nodup_mem_unique hAnd hbq.1 hbp.1 (Prod.mk.inj heq).1
              have h2 := nodup_mem_unique hBnd hbq.2 hbp.2 (Prod.mk.inj heq).2
              have hpq : q = p := Prod.ext h1 h2
              exact hnd.1 (hpq ▸ hq)
          exact hinj _ (filter_nodup hch_nd _) hsub_ch
        have hmap_sub : ∀ z ∈ (ch.filter (fun p => !mark p.1 p.2)).map toVert,
            z ∈ R.verts.filter (fun z => decide (z ∉ C)) := by
          intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨p, hp, rfl⟩
          rw [List.mem_filter] at hp ⊢
          have hbp := hch.2.1 p hp.1
          simp only [toVert, hbp, and_self, ↓reduceDIte]
          refine ⟨hRmem p hp.1 hbp.1 hbp.2, ?_⟩
          have hnm := hp.2; simp only [mark, hbp, and_self, ↓reduceDIte, Bool.not_eq_true'] at hnm
          exact decide_eq_true (of_decide_eq_false hnm)
        have hle_R := nodup_subset_len hmap_nd hmap_sub
        rw [List.length_map] at hle_R
        have hR_in := hC_valid.2.2.2 R
        have hR_split := filter_len_add_not R.verts (fun z => decide (z ∈ C))
        have hnot_eq : (R.verts.filter (fun z => !decide (z ∈ C))).length =
            (R.verts.filter (fun z => decide (z ∉ C))).length := by
          congr 1; apply List.filter_congr; intro z _; by_cases hz : z ∈ C <;> simp [hz]
        have hPk : k ≤ P.len := by have := hdG.2 P.len (simplePath_to_walkLen P); omega
        have hQl : l ≤ Q.len := by have := hdH.2 Q.len (simplePath_to_walkLen Q); omega
        have hRpos : 1 ≤ R.verts.length := by
          cases h : R.verts with | nil => exact absurd h R.ne_nil | cons _ _ => simp
        have hR_tot : R.verts.length = P.len + Q.len + 1 := by
          change R.verts.length - 1 = P.len + Q.len at hRlen; omega
        have h_nIn : K_int + 1 ≤ (R.verts.filter (fun z => decide (z ∈ C))).length := by
          have heq_in : (R.verts.filter (fun z => decide (z ∈ C))).length =
              (R.verts.filter (fun v => @decide (v ∈ C) (@List.instDecidableMemOfLawfulBEq (V × W) instBEqOfDecidableEq _ v C))).length := by
            congr 1; apply List.filter_congr; intro z _; by_cases hz : z ∈ C <;> simp [hz]
          rw [heq_in]; exact hR_in
        have h_nOut : (R.verts.filter (fun z => decide (z ∈ C))).length +
            (R.verts.filter (fun z => decide (z ∉ C))).length = P.len + Q.len + 1 := by
          rw [← hnot_eq, ← hR_tot]; exact hR_split
        have h_nA : (ch.filter (fun p => !mark p.1 p.2)).length ≤
            (R.verts.filter (fun z => decide (z ∉ C))).length := hle_R
        have h_goal : ∀ (a b c pl ql kk ll K : Nat),
            K + 1 ≤ b → b + c = pl + ql + 1 → a ≤ c → kk + ll = K → kk ≤ pl → ll ≤ ql →
            a ≤ (pl - kk) + (ql - ll) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega
        exact h_goal _ _ _ P.len Q.len k l K_int h_nIn h_nOut h_nA hkl hPk hQl)
      -- Show `((gridCells A.length B.length).filter mark).length = ((A × B).filter (· ∈ C)).length`!
      have hcard_eq : ((gridCells A.length B.length).filter (fun p => mark p.1 p.2)).length =
          ((A.flatMap (fun u => B.map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).length := by
        let toVert (p : Nat × Nat) : V × W :=
          if h : p.1 < A.length ∧ p.2 < B.length then (A[p.1]'h.1, B[p.2]'h.2) else (v, w)
        have hnd1 : (((gridCells A.length B.length).filter (fun p => mark p.1 p.2)).map toVert).Nodup := by
          have hinj : ∀ (xs : List (Nat × Nat)), xs.Nodup → (∀ p ∈ xs, p.1 < A.length ∧ p.2 < B.length) →
              (xs.map toVert).Nodup := by
            intro xs hnd hbd; induction xs with
            | nil => exact List.nodup_nil
            | cons p rs ihr =>
              rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihr hnd.2 (fun q hq => hbd q (List.Mem.tail p hq))⟩
              intro hm; rw [List.mem_map] at hm; rcases hm with ⟨q, hq, heq⟩
              have hbp := hbd p (List.Mem.head rs)
              have hbq := hbd q (List.Mem.tail p hq)
              simp only [toVert, hbp, hbq, and_self, ↓reduceDIte] at heq
              have h1 := nodup_mem_unique hAnd hbq.1 hbp.1 (Prod.mk.inj heq).1
              have h2 := nodup_mem_unique hBnd hbq.2 hbp.2 (Prod.mk.inj heq).2
              exact hnd.1 ((Prod.ext h1 h2) ▸ hq)
          exact hinj _ (filter_nodup (gridCells_nodup _ _) _) (fun p hp => (mem_gridCells_iff p).mp (List.mem_filter.mp hp).1)
        have hnd2 : ((A.flatMap (fun u => B.map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).Nodup := by
          apply filter_nodup
          have haux : ∀ (l₁ : List V) (l₂ : List W), l₁.Nodup → l₂.Nodup →
              (l₁.flatMap (fun u => l₂.map (fun z => (u, z)))).Nodup := by
            intro l₁ l₂ h1 h2; induction l₁ with
            | nil => exact List.nodup_nil
            | cons u rs ih =>
              rw [List.nodup_cons] at h1; rw [List.flatMap_cons, List.nodup_append]
              refine ⟨nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) h2, ih h1.2, ?_⟩
              intro p hp q hq heq; subst heq
              rw [List.mem_map] at hp; rcases hp with ⟨z1, _, rfl⟩
              rw [List.mem_flatMap] at hq; rcases hq with ⟨u2, hu2, hm⟩
              rw [List.mem_map] at hm; rcases hm with ⟨z2, _, hp2⟩
              exact h1.1 ((Prod.mk.inj hp2).1 ▸ hu2)
          exact haux A B hAnd hBnd
        rw [← List.length_map (f := toVert)]
        apply nodup_length_eq_of_iff hnd1 hnd2
        intro z; constructor
        · intro hz; rw [List.mem_map] at hz; rcases hz with ⟨p, hp, rfl⟩
          rw [List.mem_filter] at hp ⊢
          have hbp := (mem_gridCells_iff p).mp hp.1
          simp only [toVert, mark, hbp, and_self, ↓reduceDIte] at hp ⊢
          refine ⟨List.mem_flatMap.mpr ⟨A[p.1]'hbp.1, List.getElem_mem hbp.1,
            List.mem_map.mpr ⟨B[p.2]'hbp.2, List.getElem_mem hbp.2, rfl⟩⟩, hp.2⟩
        · intro hz; rw [List.mem_filter] at hz; rcases hz with ⟨hAB, hzC⟩
          rw [List.mem_flatMap] at hAB; rcases hAB with ⟨u, huA, hB'⟩
          rw [List.mem_map] at hB'; rcases hB' with ⟨y, hyB, rfl⟩
          rcases List.mem_iff_getElem.mp huA with ⟨i, hi, rfl⟩
          rcases List.mem_iff_getElem.mp hyB with ⟨j, hj, rfl⟩
          rw [List.mem_map]
          refine ⟨(i, j), List.mem_filter.mpr ⟨(mem_gridCells_iff (i, j)).mpr ⟨hi, hj⟩, ?_⟩, ?_⟩
          · simp [mark, hi, hj, hzC]
          · simp [toVert, hi, hj]
      rw [← hcard_eq]; exact hrect
  -- Step 2: Sum over all disjoint rectangles `A_i × B_j` inside `C`!
  have hsum_C : sumNatList LG (fun x => x.2.length - (x.1.len - k)) *
      sumNatList LH (fun y => y.2.length - (y.1.len - l)) ≤ C.length := by
    let flatA := LG.flatMap Prod.snd
    let flatB := LH.flatMap Prod.snd
    let allRect := flatA.flatMap (fun u => flatB.map (fun z => (u, z)))
    have hallRect_nd : allRect.Nodup := by
      have haux : ∀ (l₁ : List V) (l₂ : List W), l₁.Nodup → l₂.Nodup →
          (l₁.flatMap (fun u => l₂.map (fun z => (u, z)))).Nodup := by
        intro l₁ l₂ h1 h2; induction l₁ with
        | nil => exact List.nodup_nil
        | cons u rs ih =>
          rw [List.nodup_cons] at h1; rw [List.flatMap_cons, List.nodup_append]
          refine ⟨nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) h2, ih h1.2, ?_⟩
          intro p hp q hq heq; subst heq
          rw [List.mem_map] at hp; rcases hp with ⟨z1, _, rfl⟩
          rw [List.mem_flatMap] at hq; rcases hq with ⟨u2, hu2, hm⟩
          rw [List.mem_map] at hm; rcases hm with ⟨z2, _, hp2⟩
          exact h1.1 ((Prod.mk.inj hp2).1 ▸ hu2)
      exact haux flatA flatB hLG_nd hLH_nd
    have hrect_le_C : (allRect.filter (fun p => decide (p ∈ C))).length ≤ C.length := by
      apply nodup_subset_len (filter_nodup hallRect_nd _)
      intro p hp; exact of_decide_eq_true (List.mem_filter.mp hp).2
    -- Relate `(allRect.filter (· ∈ C)).length` to double sum over `LG`, `LH`!
    have hflat_split : ∀ (xs : List (SimplePath G v a × List V)) (ys : List (SimplePath H w b × List W)),
        (((xs.flatMap Prod.snd).flatMap (fun u => (ys.flatMap Prod.snd).map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).length =
        sumNatList xs (fun x => sumNatList ys (fun y =>
          ((x.2.flatMap (fun u => y.2.map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).length)) := by
      intro xs ys
      have hinner : ∀ (A : List V) (ys : List (SimplePath H w b × List W)),
          ((A.flatMap (fun u => (ys.flatMap Prod.snd).map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).length =
          sumNatList ys (fun y => ((A.flatMap (fun u => y.2.map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).length) := by
        intro A ys; induction A with
        | nil =>
          simp only [List.flatMap_nil, List.filter_nil, List.length_nil]
          induction ys with | nil => rfl | cons _ _ ih2 => simp only [sumNatList]; rw [← ih2]
        | cons u us ihu =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ihu]
          have hmap_len : ∀ (ys' : List (SimplePath H w b × List W)),
              (((ys'.flatMap Prod.snd).map (fun z => (u, z))).filter (fun p => decide (p ∈ C))).length =
              sumNatList ys' (fun y => ((y.2.map (fun z => (u, z))).filter (fun p => decide (p ∈ C))).length) := by
            intro ys'; induction ys' with
            | nil => rfl
            | cons y yr ihy => simp [List.flatMap_cons, List.map_append, List.filter_append, sumNatList, ihy]
          rw [hmap_len ys]
          have hadd : ∀ (ys' : List (SimplePath H w b × List W)) (f g : (SimplePath H w b × List W) → Nat),
              sumNatList ys' f + sumNatList ys' g = sumNatList ys' (fun y => f y + g y) := by
            intro ys' f g; induction ys' with | nil => rfl | cons _ _ ih => simp only [sumNatList]; omega
          exact hadd ys _ _
      induction xs with
      | nil => simp [sumNatList]
      | cons x xr ihx =>
        simp only [List.flatMap_cons, List.flatMap_append, List.filter_append, List.length_append, sumNatList]
        rw [hinner x.2 ys, ihx]
    have hprod_sum : sumNatList LG (fun x => x.2.length - (x.1.len - k)) *
        sumNatList LH (fun y => y.2.length - (y.1.len - l)) =
        sumNatList LG (fun x => sumNatList LH (fun y =>
          (x.2.length - (x.1.len - k)) * (y.2.length - (y.1.len - l)))) := by
      rw [← sumNatList_mul_right]
      apply sumNatList_congr; intro x _
      rw [sumNatList_mul_left]
    rw [hprod_sum]
    have hle_sum : sumNatList LG (fun x => sumNatList LH (fun y =>
          (x.2.length - (x.1.len - k)) * (y.2.length - (y.1.len - l)))) ≤
        sumNatList LG (fun x => sumNatList LH (fun y =>
          ((x.2.flatMap (fun u => y.2.map (fun z => (u, z)))).filter (fun p => decide (p ∈ C))).length)) :=
      sumNatList_le fun x hx => sumNatList_le fun y hy => hrect_one x y hx hy
    rw [← hflat_split LG LH] at hle_sum
    exact Nat.le_trans hle_sum hrect_le_C
  -- Step 3: Apply `prod_trunc_mono` with `x = 2^k ≤ p`, `y = 2^l ≤ q`!
  have h2k_le_p : 2 ^ k ≤ p := by
    rcases exists_hasTau hdG hk_le with ⟨τG, hτG⟩
    have h1 := hcut_G.1 v k dG τG hdG hk_le hτG
    rcases hτG.1 with ⟨TG, hTG, hTGlen⟩
    have hTG_le := nodup_length_le_verts G hTG.1
    omega
  have h2l_le_q : 2 ^ l ≤ q := by
    rcases exists_hasTau hdH hl_le with ⟨τH, hτH⟩
    have h1 := hcut_H.1 w l dH τH hdH hl_le hτH
    rcases hτH.1 with ⟨TH, hTH, hTHlen⟩
    have hTH_le := nodup_length_le_verts H hTH.1
    omega
  have hC_ge : (2 ^ k - α) * (2 ^ l - β) ≤ τP := by
    rw [← hClen]
    exact Nat.le_trans (Nat.mul_le_mul hLG_bd hLH_bd) hsum_C
  have hmono := prod_trunc_mono g h α β (2 ^ k) (2 ^ l) (by omega) (by omega)
  have hpow : 2 ^ K_int = 2 ^ k * 2 ^ l := by rw [← hkl, Nat.pow_add]
  have hp_eq : g + α = p := by omega
  have hq_eq : h + β = q := by omega
  rw [hp_eq, hq_eq] at hmono
  rw [hcart_len, hpow] at hreq
  omega

/-- Combined corollary of `thm:rho-product` and `ρ ≤ π`:
    `ρ(G □ H, (a, b)) ≤ ρ(G, a) * ρ(H, b) ≤ π(G, a) * π(H, b)` for all finite connected graphs `G, H`! -/
theorem thm_rho_product_full (K : Type) [OrderedField K]
    {G : Graph V} {H : Graph W} (hG : Connected G) (hH : Connected H)
    (a : V) (b : W) {p q r P Q : Nat}
    (hp : HasExactRhoK G K a p) (hq : HasExactRhoK H K b q)
    (hr : HasExactRhoK (Cart G H) K (a, b) r)
    (hP : HasRootedUpperPrice G a P) (hQ : HasRootedUpperPrice H b Q) :
    r ≤ p * q ∧ p * q ≤ P * Q :=
  ⟨thm_rho_product K hG hH a b hp hq hr,
   Nat.mul_le_mul (rho_le_rooted_pi K hp hP) (rho_le_rooted_pi K hq hQ)⟩

end ProductTheorem

end GraphPebbling.PaperA.AppendixB
