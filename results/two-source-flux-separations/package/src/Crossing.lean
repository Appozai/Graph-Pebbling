import Core

open scoped BigOperators

namespace PaperL2.Crossing

/-! ## Tight remote pairs and the `(4m+2)`-vertex crossing construction

For every `m ≥ 2`, there is a connected simple graph on `4m + 2` vertices with two
targets `target false`, `target true` and a single stock of mass `4m` that delivers
`m` pebbles to either target separately, yet fails every nontrivial split `(p, q)`
with `p > 0`, `q > 0`, `p + q = m`.
-/

section TightPairs
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {C A : Board V}

theorem incoming (h : Solves G C r) (empty : C r = 0) :
    ∃ y, G.Adj y r ∧ Delivers G C y 2 := by
  obtain ⟨E, path, q⟩ := h
  induction path with
  | refl => omega
  | @tail Y Z play step ih =>
    obtain ⟨x, y, e, s, a, b, c⟩ := step
    by_cases m : y = r
    · subst m; exact ⟨x, e, Y, play, s⟩
    apply ih
    by_cases i : r = x
    · subst i; omega
    rw [c r i (Ne.symm m)] at q; exact q

def Remote (G : SimpleGraph V) (r : V) (C : Board V) : Prop :=
  C r = 0 ∧ (∀ x, G.Adj x r → C x = 0) ∧ (∀ x, C x ≤ 2)

theorem sub_remote (h : Remote G r C) (le : leBoard A C) : Remote G r A :=
  ⟨Nat.eq_zero_of_le_zero (h.1 ▸ le r),
   fun x e => Nat.eq_zero_of_le_zero (h.2.1 x e ▸ le x),
   fun x => Nat.le_trans (le x) (h.2.2 x)⟩

theorem sources_tight (h : Remote G r C) (ok : Solves G C r) :
    4 ≤ mass C ∧ (mass C = 4 → ∃ g a b, G.Adj g r ∧ G.Adj a g ∧ G.Adj b g ∧
       a ≠ b ∧ C = addBoard (single a 2) (single b 2)) := by
  obtain ⟨g, e, k⟩ := incoming ok h.1
  obtain ⟨X, Y, le, u, v⟩ := (delivers_split G (a := 1) (b := 1)).mp k
  have zg := h.2.1 g e
  have lmg := le g; unfold addBoard at lmg
  obtain ⟨x, p, ⟨F, a, b⟩⟩ := incoming u (by omega)
  obtain ⟨y, q, ⟨J, c, d⟩⟩ := incoming v (by omega)
  have hf := reach_mass_le G a
  have hj := reach_mass_le G c
  have hbf : 2 ≤ mass F := Nat.le_trans b (le_mass_of_mem F x)
  have hbj : 2 ≤ mass J := Nat.le_trans d (le_mass_of_mem J y)
  have hm := mass_mono le; rw [mass_add] at hm
  refine ⟨by omega, fun tiny => ?_⟩
  have exact2 : ∀ {P Q : Board V} {w : V}, Reach G P Q → 2 ≤ Q w → mass P ≤ 2 → P = single w 2 := by
    intro P Q w play val sm
    have hj' : 2 ≤ mass Q := Nat.le_trans val (le_mass_of_mem Q w)
    have same : P = Q := by
      cases play with
      | refl => rfl
      | tail path step => have := step_mass G step; have := reach_mass_le G path; omega
    subst same
    symm; apply equal_of_mass
    · intro z; by_cases iz : z = w <;> simp [single, iz, val]
    · rw [mass_single]; omega
  have haa := exact2 a b (by omega)
  have hab := exact2 c d (by omega)
  have recast := (equal_of_mass le (by rw [mass_add]; omega)).symm
  rw [haa, hab] at recast
  refine ⟨g, x, y, e, p, q, ?_, recast⟩
  rintro rfl
  have hl := h.2.2 x
  simp [recast, addBoard, single] at hl

def Linked (G : SimpleGraph V) (r : V) (C : Board V) (x y : V) : Prop :=
  ∀ g a b, G.Adj g r → G.Adj a g → G.Adj b g → a ≠ b → 2 ≤ C a → 2 ≤ C b →
    addBoard (single a 2) (single b 2) x = addBoard (single a 2) (single b 2) y

theorem tight_eq (h : Remote G r C) {k : Nat} (ok : Delivers G A r k) (sub : leBoard A C) :
    4 * k ≤ mass A ∧ (mass A = 4 * k → ∀ x y, Linked G r C x y → A x = A y) := by
  induction k generalizing A with
  | zero =>
    refine ⟨Nat.zero_le _, fun z x y _ => ?_⟩
    have := le_mass_of_mem A x; have := le_mass_of_mem A y; omega
  | succ k ih =>
    obtain ⟨B, D, l, u, v⟩ := (delivers_split G (a := k) (b := 1)).mp ok
    have q := leBoard_trans l sub
    have e : leBoard B C := fun x => Nat.le_trans (Nat.le_add_right _ _) (q x)
    have d : leBoard D C := fun x => Nat.le_trans (Nat.le_add_left _ _) (q x)
    obtain ⟨p, t⟩ := ih u e
    obtain ⟨m, a⟩ := sources_tight (sub_remote h d) v
    have bm := mass_mono l; rw [mass_add] at bm
    refine ⟨by omega, fun eq x y coupled => ?_⟩
    have whole := (equal_of_mass l (by rw [mass_add]; omega)).symm
    obtain ⟨g, i, j, g0, gi, gj, ne, di⟩ := a (by omega)
    rw [whole]
    have l1 : 2 ≤ C i := Nat.le_trans (by simp [di, addBoard, single]) (d i)
    have l2 : 2 ≤ C j := Nat.le_trans (by simp [di, addBoard, single, ne.symm]) (d j)
    unfold addBoard
    rw [t (by omega) x y coupled, di]
    exact congrArg (_ + ·) (coupled g i j g0 gi gj ne l1 l2)

end TightPairs

/-! ## The crossing graph `G(m)` on `4m + 2` vertices -/

inductive Point (m : Nat) where
  | target (d : Bool)
  | gate (d : Bool) (i : Fin m)
  | left (i : Fin m)
  | right (i : Fin m)
  deriving DecidableEq

open Point

def jump {m : Nat} (i : Fin m) : Fin m :=
  ⟨if i.val + 1 < m then i.val + 1 else 0, by split <;> omega⟩

def prev {m : Nat} (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m - 1 else i.val - 1, by split <;> omega⟩

def shift {m : Nat} (d : Bool) (i : Fin m) : Fin m := if d then jump i else i
def undo {m : Nat} (d : Bool) (i : Fin m) : Fin m := if d then prev i else i

theorem undo_shift {m : Nat} (d : Bool) (i : Fin m) : undo d (shift d i) = i := by
  cases d
  · rfl
  apply Fin.ext; simp [undo, shift, prev, jump]
  split <;> first | omega | (split <;> omega)

theorem shift_undo {m : Nat} (d : Bool) (i : Fin m) : shift d (undo d i) = i := by
  cases d
  · rfl
  apply Fin.ext; simp [undo, shift, prev, jump]
  split <;> first | omega | (split <;> omega)

theorem shift_inject {m : Nat} (d : Bool) {i j : Fin m} (e : shift d i = shift d j) : i = j := by
  simpa only [undo_shift] using congrArg (undo d) e

def pointEquiv (m : Nat) : Point m ≃ Bool ⊕ (Bool × Fin m) ⊕ Fin m ⊕ Fin m where
  toFun
    | target d => .inl d
    | gate d i => .inr (.inl (d, i))
    | left i => .inr (.inr (.inl i))
    | right i => .inr (.inr (.inr i))
  invFun
    | .inl d => target d
    | .inr (.inl (d, i)) => gate d i
    | .inr (.inr (.inl i)) => left i
    | .inr (.inr (.inr i)) => right i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with d | ⟨d, i⟩ | i | i <;> rfl

instance (m : Nat) : Fintype (Point m) := Fintype.ofEquiv _ (pointEquiv m).symm

theorem card_point (m : Nat) : Fintype.card (Point m) = 4 * m + 2 := by
  rw [Fintype.card_congr (pointEquiv m)]
  simp [Fintype.card_sum, Fintype.card_prod]
  omega

def arc {m : Nat} : Point m → Point m → Prop
  | gate d _, target b => d = b
  | left j, gate _ i => i = j
  | right j, gate d i => shift d i = j
  | _, _ => False

def crossingGraph (m : Nat) : SimpleGraph (Point m) where
  Adj x y := arc x y ∨ arc y x
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun x => by cases x <;> simp [arc]⟩

theorem gate_left {m : Nat} (d : Bool) (i : Fin m) :
    (crossingGraph m).Adj (left i) (gate d i) := .inl rfl

theorem gate_right {m : Nat} (d : Bool) (i : Fin m) :
    (crossingGraph m).Adj (right (shift d i)) (gate d i) := .inl rfl

theorem top_adj {m : Nat} (d : Bool) (i : Fin m) :
    (crossingGraph m).Adj (gate d i) (target d) := .inl rfl

theorem crossing_connected {m : Nat} (pos : 0 < m) : Connected (crossingGraph m) := by
  let j : Fin m := ⟨0, pos⟩
  have toTarget : ∀ x : Point m, ∃ n, WalkLen (crossingGraph m) x (target false) n := by
    have a : ∀ d, ∃ n, WalkLen (crossingGraph m) (target d) (target false) n := fun d =>
      ⟨4, .step (top_adj d j).symm
        (.step (gate_left d j).symm
        (.step (gate_left false j) (.step (top_adj false j) (.refl _))))⟩
    intro x
    cases x with
    | target d => exact a d
    | gate d i => obtain ⟨_, h⟩ := a d; exact ⟨_, .step (top_adj d i) h⟩
    | left i => exact ⟨2, .step (gate_left false i) (.step (top_adj false i) (.refl _))⟩
    | right i => exact ⟨2, .step (gate_right false i) (.step (top_adj false i) (.refl _))⟩
  intro x y
  obtain ⟨_, a⟩ := toTarget x
  obtain ⟨_, b⟩ := toTarget y
  exact ⟨_, walkLen_trans (crossingGraph m) a (walkLen_symm (crossingGraph m) b)⟩

def crossingStock {m : Nat} : Board (Point m)
  | left _ | right _ => 2
  | _ => 0

theorem crossing_stock_mass (m : Nat) : mass (crossingStock (m := m)) = 4 * m := by
  unfold mass
  rw [Fintype.sum_equiv (pointEquiv m) (fun x => crossingStock x)
    (fun y => match y with | .inl _ => 0 | .inr (.inl _) => 0 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 2)
    (fun x => by cases x <;> rfl)]
  simp [Fintype.sum_sum_type]
  omega

theorem crossing_remote (m : Nat) (d : Bool) :
    Remote (crossingGraph m) (target d) crossingStock := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x e; cases x <;> simp [crossingGraph, crossingStock, arc] at e ⊢
  · intro x; cases x <;> simp [crossingStock]

theorem crossing_linked {m : Nat} (d : Bool) (i : Fin m) :
    Linked (crossingGraph m) (target d) crossingStock (left i) (right (shift d i)) := by
  intro g u v e a b ne p q
  obtain ⟨j, rfl⟩ : ∃ j, g = gate d j := by
    cases g <;> simp [crossingGraph, arc] at e ⊢
    subst_vars; simp
  have form : ∀ x : Point m, (crossingGraph m).Adj x (gate d j) → 2 ≤ crossingStock x →
      x = left j ∨ x = right (shift d j) := by
    intro x adj z
    cases x <;> simp [crossingGraph, arc, crossingStock] at adj z ⊢ <;> exact adj.symm
  have eq : shift d i = shift d j ↔ i = j := ⟨shift_inject d, by rintro rfl; rfl⟩
  rcases form u a p with rfl | rfl <;> rcases form v b q with rfl | rfl <;>
    first | contradiction | (simp [single, addBoard, eq])

def packet {m : Nat} (d : Bool) (i : Fin m) : Board (Point m) :=
  addBoard (single (left i) 2) (single (right (shift d i)) 2)

theorem send_packet {m : Nat} (d : Bool) (i : Fin m) :
    Reach (crossingGraph m) (packet d i) (single (target d) 1) := by
  have a := reach_add (crossingGraph m)
    (reach_edge_push (crossingGraph m) (gate_left d i) 1)
    (reach_edge_push (crossingGraph m) (gate_right d i) 1)
  rw [single_add] at a
  exact reach_trans (crossingGraph m) a (reach_edge_push (crossingGraph m) (top_adj d i) 1)

theorem crossing_separately (m : Nat) (d : Bool) :
    Delivers (crossingGraph m) crossingStock (target d) m := by
  have hsum : ∀ (S : Finset (Fin m)),
      Reach (crossingGraph m) (fun x => ∑ i ∈ S, packet d i x) (single (target d) S.card) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp [single_zero]; exact .refl _
    | @insert i S hi ih =>
      have a := reach_add (crossingGraph m) (send_packet d i) ih
      rw [single_add] at a
      have heq1 : addBoard (packet d i) (fun x => ∑ j ∈ S, packet d j x) =
          fun x => ∑ j ∈ insert i S, packet d j x := by
        funext x; simp [addBoard, Finset.sum_insert hi]
      have heq2 : single (target d : Point m) (insert i S).card =
          single (target d : Point m) (1 + S.card) := by
        simp [Finset.card_insert_of_notMem hi, Nat.add_comm]
      rw [heq1, ← heq2] at a
      exact a
  have hstock : (fun x : Point m => ∑ i : Fin m, packet d i x) = crossingStock := by
    funext x
    cases x with
    | target _ => simp [packet, addBoard, single, crossingStock]
    | gate _ _ => simp [packet, addBoard, single, crossingStock]
    | left j => simp [packet, addBoard, single, crossingStock]
    | right j =>
      have heq : ∀ i : Fin m, packet d i (right j) = if i = undo d j then 2 else 0 := fun i => by
        have p : j = shift d i ↔ i = undo d j :=
          ⟨fun q => by rw [q, undo_shift], fun q => by rw [q, shift_undo]⟩
        simp [packet, addBoard, single, p, eq_comm]
      simp [heq, crossingStock]
  have hfin := hsum Finset.univ
  rw [hstock, Finset.card_univ, Fintype.card_fin] at hfin
  exact ⟨_, hfin, by simp [single]⟩

private theorem cycle_constant {m : Nat} (f : Fin m → Nat) (a : ∀ j, f j = f (jump j)) :
    ∀ i j, f i = f j := by
  intro i j
  let z : Fin m := ⟨0, by have := i.isLt; omega⟩
  have h : ∀ (k : Nat) (hk : k < m), f ⟨k, hk⟩ = f z := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      let w : Fin m := ⟨k, by omega⟩
      have e : jump w = ⟨k + 1, hk⟩ := by apply Fin.ext; simp [jump, w, hk]
      rw [← e, ← a w]; exact ih (by omega)
  exact (h i.val i.isLt).trans (h j.val j.isLt).symm

private theorem has_pair {m : Nat} (d : Bool) {A : Board (Point m)}
    (sub : leBoard A crossingStock) {k : Nat} (pos : 0 < k)
    (play : Delivers (crossingGraph m) A (target d) k) :
    ∃ i, 2 ≤ A (left i) ∨ 2 ≤ A (right i) := by
  obtain ⟨E, p, h⟩ := play
  have q : ∃ x, 2 ≤ A x := by
    by_contra hu; push Not at hu
    have same := step_of_not_pair (crossingGraph m) p hu
    have z := sub (target d)
    rw [same] at h
    change A (target d) ≤ 0 at z; omega
  obtain ⟨x, l⟩ := q
  have w := sub x
  cases x with
  | left i => exact ⟨i, .inl l⟩
  | right i => exact ⟨i, .inr l⟩
  | target _ | gate _ _ => simp [crossingStock] at w; omega

/-- **Fixed-stock simultaneous delivery refutation.**
    For every `m ≥ 2`, the connected graph `crossingGraph m` on `4m + 2` vertices has a
    single stock of mass `4m` that delivers `m` pebbles to either target separately, yet
    fails every nontrivial split `(p, q)` with `p > 0`, `q > 0`, `p + q = m`. -/
theorem crossing_no_split {m p q : Nat} (hp : 0 < p) (hq : 0 < q) (hsum : p + q = m) :
    ¬ CoversDist (crossingGraph m) crossingStock
      (addBoard (single (target false) p) (single (target true) q)) := by
  intro win
  obtain ⟨A, B, sub, u, v⟩ := (coversDist_split (crossingGraph m)).mp win
  have da := (delivers_iff_coversDist_single (crossingGraph m)).mpr u
  have db := (delivers_iff_coversDist_single (crossingGraph m)).mpr v
  have sa : leBoard A crossingStock := fun x => Nat.le_trans (Nat.le_add_right _ _) (sub x)
  have sb : leBoard B crossingStock := fun x => Nat.le_trans (Nat.le_add_left _ _) (sub x)
  obtain ⟨lo, qa⟩ := tight_eq (crossing_remote m false) da sa
  obtain ⟨hi, qb⟩ := tight_eq (crossing_remote m true) db sb
  have z := mass_mono sub; rw [mass_add, crossing_stock_mass] at z
  have full := equal_of_mass sub (by rw [mass_add, crossing_stock_mass]; omega)
  have ea : ∀ i : Fin m, A (left i) = A (right i) :=
    fun i => qa (by omega) _ _ (crossing_linked false i)
  have eb : ∀ i : Fin m, B (left i) = B (right (jump i)) :=
    fun i => qb (by omega) _ _ (crossing_linked true i)
  have change : ∀ i : Fin m, A (left i) = A (left (jump i)) := fun i => by
    have a : A (left i) + B (left i) = 2 := congrFun full (left i)
    have b : A (right (jump i)) + B (right (jump i)) = 2 := congrFun full (right (jump i))
    rw [eb i] at a
    have := ea i; have := ea (jump i); omega
  obtain ⟨i, hi'⟩ := has_pair false sa hp da
  obtain ⟨j, hj'⟩ := has_pair true sb hq db
  have a : A (left j) + B (left j) = 2 := congrFun full (left j)
  have b : A (right j) + B (right j) = 2 := congrFun full (right j)
  have c : A (left i) = A (left j) := cycle_constant (fun x => A (left x)) change i j
  have := ea i; have := ea j; omega

/-- The crossing obstruction occurs strictly below the global `m`-pebbling number by at
    least `2m` pebbles. -/
theorem crossing_price_gap (m : Nat) (hm : 2 ≤ m) :
    mass (crossingStock (m := m)) + 2 * m ≤ piK (crossing_connected (show 0 < m by omega)) m := by
  have hn : 2 ≤ Fintype.card (Point m) := by rw [card_point]; omega
  have ha := piRooted_ge_n_add_2t_sub_2 (crossing_connected (show 0 < m by omega)) hn (target false) m (by omega)
  have hb := piRooted_le_piK (crossing_connected (show 0 < m by omega)) (target false) m
  have hcp : Fintype.card (Point m) = 4 * m + 2 := card_point m
  have hst : mass (crossingStock (m := m)) = 4 * m := crossing_stock_mass m
  omega

end PaperL2.Crossing
