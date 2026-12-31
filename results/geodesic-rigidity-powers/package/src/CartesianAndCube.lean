import Core
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Pushforward of legal pebbling traces along graph homomorphisms, Cartesian power
functoriality and coordinate reindexing/flattening, multiplicative potentials,
and Chung's simultaneous 1- and 2-pebble hypercube theorem `π(Q_n) = 2^n`.
-/
namespace PaperR4.Cartesian

open PaperR4

universe u v w z
variable {I : Type u} {J : Type w} {V : Type v} {W : Type z}

/-! ### Pushforward along edge-preserving maps -/

/-- Sum configuration stock over each fibre of `f`. -/
def pushConfig [Fintype V] [DecidableEq W] (f : V → W) (C : Config V) : Config W :=
  fun y => weightedPotential (fun x => if f x = y then 1 else 0) C

theorem pushConfig_coord_le [Fintype V] [DecidableEq W]
    (f : V → W) (C : Config V) (x : V) : C x ≤ pushConfig f C (f x) := by
  classical
  have h := Finset.single_le_sum
    (fun a (_ : a ∈ (Finset.univ : Finset V)) =>
      Nat.zero_le (C a * (if f a = f x then 1 else 0))) (Finset.mem_univ x)
  simpa [pushConfig, weightedPotential] using h

theorem pushConfig_step [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {C D : Config V} (h : PebblingStep G C D) :
    PebblingStep H (pushConfig f C) (pushConfig f D) := by
  cases h with
  | move a b C D hab hs hsource htarget hother =>
    have hab' := hedge a b hab
    have hne : f a ≠ f b := H.ne_of_adj hab'
    have balance (y : W) := weightedPotential_move_exact
      (fun x => if f x = y then 1 else 0) hab hs hsource htarget hother
    refine PebblingStep.move (f a) (f b) _ _ hab'
      (le_trans hs (pushConfig_coord_le f C a)) ?_ ?_ ?_
    · have hb := balance (f a)
      change pushConfig f D (f a) + 2 * (if f a = f a then 1 else 0) =
        pushConfig f C (f a) + (if f b = f a then 1 else 0) at hb
      simp only [ite_true, ite_eq_right hne.symm, mul_one, Nat.add_zero] at hb
      omega
    · have hb := balance (f b)
      change pushConfig f D (f b) + 2 * (if f a = f b then 1 else 0) =
        pushConfig f C (f b) + (if f b = f b then 1 else 0) at hb
      simpa [hne] using hb
    · intro y hya hyb
      have hb := balance y
      change pushConfig f D y + 2 * (if f a = y then 1 else 0) =
        pushConfig f C y + (if f b = y then 1 else 0) at hb
      simpa [Ne.symm hya, Ne.symm hyb] using hb

theorem pushConfig_steps [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {C D : Config V} (h : Steps G C D) :
    Steps H (pushConfig f C) (pushConfig f D) := by
  induction h with
  | refl => exact Steps.refl _
  | step first _ ih => exact Steps.step (pushConfig_step G H f hedge first) ih

theorem pushConfig_canReachK [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (C : Config V) (r : V) (k : ℕ) (h : CanReachK G C r k) :
    CanReachK H (pushConfig f C) (f r) k := by
  obtain ⟨D, hsteps, hk⟩ := h
  exact ⟨pushConfig f D, pushConfig_steps G H f hedge hsteps,
    le_trans hk (pushConfig_coord_le f D r)⟩

theorem pushConfig_mass [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V → W) (C : Config V) : mass (pushConfig f C) = mass C := by
  classical
  unfold mass pushConfig weightedPotential
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _; simp

theorem pushConfig_id [Fintype V] [DecidableEq V] (C : Config V) :
    pushConfig (fun x : V => x) C = C := by
  funext y; simp [pushConfig, weightedPotential]

theorem pushConfig_comp {Z : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [DecidableEq Z] (f : V → W) (g : W → Z) (C : Config V) :
    pushConfig g (pushConfig f C) = pushConfig (g ∘ f) C := by
  classical
  funext y
  unfold pushConfig weightedPotential
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hp : ∀ w, C x * (if f x = w then 1 else 0) * (if g w = y then 1 else 0) =
      if w = f x then C x * (if g (f x) = y then 1 else 0) else 0 := by
    intro w
    by_cases hw : w = f x
    · subst w; simp
    · simp [hw, Ne.symm hw]
  simp_rw [hp]; simp

theorem pushConfig_section [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (f : V → W) (s : W → V) (hs : ∀ y, f (s y) = y)
    (C : Config W) : pushConfig f (pushConfig s C) = C := by
  rw [pushConfig_comp, show f ∘ s = fun y => y from funext hs, pushConfig_id]

theorem universalAtMass_of_section [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (s : W → V) (hs : ∀ y, f (s y) = y) (N k : ℕ)
    (h : UniversalAtMass G N k) : UniversalAtMass H N k := by
  intro C hmass r
  have hlift : (∑ v ∈ Finset.univ, pushConfig s C v) = N := by
    change mass (pushConfig s C) = N
    rw [pushConfig_mass]; exact hmass
  have hreach := pushConfig_canReachK G H f hedge (pushConfig s C) (s r) k
    (h (pushConfig s C) hlift (s r))
  simpa [pushConfig_section f s hs C, hs] using hreach

theorem universalAtMass_of_surjective [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (hsurj : Function.Surjective f) (N k : ℕ)
    (h : UniversalAtMass G N k) : UniversalAtMass H N k := by
  classical
  exact universalAtMass_of_section G H f hedge
    (fun y => Classical.choose (hsurj y))
    (fun y => Classical.choose_spec (hsurj y)) N k h

/-! ### Cartesian powers, coordinate maps, flattening, and reindexing -/

/-- Cartesian power of `G` indexed by `I`; edges change exactly one coordinate. -/
def cartesianPower (G : SimpleGraph V) (I : Type u) : SimpleGraph (I → V) where
  Adj a b := ∃ i, G.Adj (a i) (b i) ∧ ∀ j, j ≠ i → a j = b j
  symm.symm := fun _ _ ⟨i, hi, heq⟩ => ⟨i, G.adj_symm hi, fun j hj => (heq j hj).symm⟩
  loopless.irrefl := fun _ ⟨_, hi, _⟩ => G.irrefl hi

instance [Fintype I] [DecidableEq I] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (cartesianPower G I).Adj :=
  fun a b => inferInstanceAs (Decidable (∃ i, G.Adj (a i) (b i) ∧
    ∀ j, j ≠ i → a j = b j))

def coordinateMap (f : V → W) (x : I → V) : I → W := fun i => f (x i)

theorem coordinateMap_edge (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) {a b : I → V}
    (h : (cartesianPower G I).Adj a b) :
    (cartesianPower H I).Adj (coordinateMap f a) (coordinateMap f b) := by
  obtain ⟨i, hi, heq⟩ := h
  exact ⟨i, hedge _ _ hi, fun j hj => congrArg f (heq j hj)⟩

theorem coordinateMap_surjective (f : V → W) (h : Function.Surjective f) :
    Function.Surjective (coordinateMap (I := I) f) := by
  classical
  intro x
  refine ⟨fun i => Classical.choose (h (x i)), ?_⟩
  funext i; exact Classical.choose_spec (h (x i))

theorem cartesianPower_universalAtMass [Fintype I] [Fintype V] [Fintype W]
    [DecidableEq I] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (hsurj : Function.Surjective f) (N k : ℕ)
    (h : UniversalAtMass (cartesianPower G I) N k) :
    UniversalAtMass (cartesianPower H I) N k :=
  universalAtMass_of_surjective _ _ (coordinateMap f)
    (fun _ _ h => coordinateMap_edge G H f hedge h)
    (coordinateMap_surjective f hsurj) N k h

def productWeight [Fintype I] (w : V → ℕ) (x : I → V) : ℕ := ∏ i, w (x i)

theorem productWeight_adj [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) (w : V → ℕ)
    (hw : ∀ a b, G.Adj a b → w b ≤ 2 * w a)
    {a b : I → V} (h : (cartesianPower G I).Adj a b) :
    productWeight w b ≤ 2 * productWeight w a := by
  obtain ⟨i, hi, heq⟩ := h
  have hrest : (∏ j ∈ Finset.univ.erase i, w (b j)) =
      ∏ j ∈ Finset.univ.erase i, w (a j) := by
    apply Finset.prod_congr rfl
    intro j hj
    exact congrArg w (heq j (Finset.mem_erase.mp hj).1).symm
  unfold productWeight
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w (b j)) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w (a j)) (Finset.mem_univ i)]
  rw [hrest]
  calc
    w (b i) * _ ≤ (2 * w (a i)) * _ := Nat.mul_le_mul_right _ (hw _ _ hi)
    _ = 2 * (w (a i) * _) := Nat.mul_assoc _ _ _

theorem productWeight_canReachK [Fintype I] [Fintype V]
    [DecidableEq I] [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ)
    (hw : ∀ a b, G.Adj a b → w b ≤ 2 * w a)
    (C : Config (I → V)) (r : I → V) (k : ℕ)
    (h : CanReachK (cartesianPower G I) C r k) :
    k * productWeight w r ≤ weightedPotential (productWeight w) C :=
  weightedPotential_canReachK _ _ C r k (fun _ _ h => productWeight_adj G w hw h) h

def flattenCoordinates : (I → J → V) ≃ (I × J → V) where
  toFun x p := x p.1 p.2
  invFun x i j := x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem cartesianFlatten_adj (G : SimpleGraph V) (a b : I → J → V) :
    (cartesianPower (cartesianPower G J) I).Adj a b ↔
      (cartesianPower G (I × J)).Adj (flattenCoordinates a) (flattenCoordinates b) := by
  constructor
  · rintro ⟨i, ⟨j, hij, hinner⟩, houter⟩
    refine ⟨(i, j), hij, ?_⟩
    rintro ⟨i', j'⟩ hp
    by_cases hi : i' = i
    · subst i'
      exact hinner j' (fun h => by subst j'; exact hp rfl)
    · exact congrFun (houter i' hi) j'
  · rintro ⟨⟨i, j⟩, hij, hother⟩
    refine ⟨i, ⟨j, hij, ?_⟩, ?_⟩
    · intro j' hj; exact hother (i, j') (fun heq => hj (congrArg Prod.snd heq))
    · intro i' hi; funext j'; exact hother (i', j') (fun heq => hi (congrArg Prod.fst heq))

def cartesianFlattenIso (G : SimpleGraph V) :
    cartesianPower (cartesianPower G J) I ≃g cartesianPower G (I × J) where
  toEquiv := flattenCoordinates
  map_rel_iff' := (cartesianFlatten_adj G _ _).symm

theorem universalAtMass_flatten [Fintype I] [Fintype J] [Fintype V]
    [DecidableEq I] [DecidableEq J] [DecidableEq V]
    (G : SimpleGraph V) (N k : ℕ)
    (h : UniversalAtMass (cartesianPower G (I × J)) N k) :
    UniversalAtMass (cartesianPower (cartesianPower G J) I) N k := by
  let e := (cartesianFlattenIso (I := I) (J := J) G).symm
  exact universalAtMass_of_surjective _ _ e (fun _ _ h => e.map_rel_iff.mpr h)
    e.toEquiv.surjective N k h

def coordinateReindex (e : I ≃ J) : (I → V) ≃ (J → V) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

theorem coordinateReindex_adj (G : SimpleGraph V) (e : I ≃ J) (x y : I → V) :
    (cartesianPower G I).Adj x y ↔
      (cartesianPower G J).Adj (coordinateReindex e x) (coordinateReindex e y) := by
  constructor
  · rintro ⟨i, hadj, hframe⟩
    refine ⟨e i, by simpa [coordinateReindex] using hadj, ?_⟩
    intro j hji
    change x (e.symm j) = y (e.symm j)
    exact hframe _ (fun h => hji (by rw [← e.apply_symm_apply j, h]))
  · rintro ⟨j, hadj, hframe⟩
    refine ⟨e.symm j, by simpa [coordinateReindex] using hadj, ?_⟩
    have hframe' : ∀ j', j' ≠ j → x (e.symm j') = y (e.symm j') := by
      simpa [coordinateReindex] using hframe
    intro i hii
    have hne : e i ≠ j := fun h => hii (by rw [← e.symm_apply_apply i, h])
    simpa using hframe' (e i) hne

theorem universalAtMass_coordinateReindex [Fintype I] [Fintype J] [Fintype V]
    [DecidableEq I] [DecidableEq J] [DecidableEq V]
    (G : SimpleGraph V) (e : I ≃ J) (N k : ℕ)
    (h : UniversalAtMass (cartesianPower G I) N k) :
    UniversalAtMass (cartesianPower G J) N k :=
  universalAtMass_of_surjective _ _ (coordinateReindex e)
    (fun _ _ hadj => (coordinateReindex_adj G e _ _).mp hadj)
    (coordinateReindex e).surjective N k h

/-! ### Chung's hypercube pebbling theorem `π(Q_n) = 2^n` -/

def bitGraph : SimpleGraph Bool := ⊤

instance : DecidableRel bitGraph.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b))

def cube (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  cartesianPower bitGraph (Fin n)

instance (n : ℕ) : DecidableRel (cube n).Adj := by
  unfold cube; infer_instance

private def splitBits {n : ℕ} (x : Fin (n + 1) → Bool) : Bool × (Fin n → Bool) :=
  (x 0, fun i => x i.succ)

private def joinBits {n : ℕ} (p : Bool × (Fin n → Bool)) : Fin (n + 1) → Bool :=
  Fin.cases p.1 p.2

private def zeroBits (n : ℕ) : Fin n → Bool := fun _ => false

private theorem joinBits_zero (n : ℕ) : joinBits (false, zeroBits n) = zeroBits (n + 1) := by
  funext i; cases i using Fin.cases <;> simp [joinBits, zeroBits]

private theorem cube_card (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_fun]

private theorem split_joinBits {n : ℕ} (p : Bool × (Fin n → Bool)) :
    splitBits (joinBits p) = p := by
  rcases p with ⟨b, x⟩
  exact Prod.ext (by simp [splitBits, joinBits]) (funext fun i => by simp [splitBits, joinBits])

private theorem join_splitBits {n : ℕ} (x : Fin (n + 1) → Bool) :
    joinBits (splitBits x) = x := by
  funext i
  cases i using Fin.cases <;> simp [splitBits, joinBits]

private def splitBitsEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun := splitBits
  invFun := joinBits
  left_inv := join_splitBits
  right_inv := split_joinBits

private theorem splitBits_injective {n : ℕ} {x y : Fin (n + 1) → Bool}
    (h : splitBits x = splitBits y) : x = y := by
  rw [← join_splitBits x, ← join_splitBits y, h]

private theorem joinBits_injective {n : ℕ} {p q : Bool × (Fin n → Bool)}
    (h : joinBits p = joinBits q) : p = q := by
  simpa only [split_joinBits] using congrArg splitBits h

private theorem cube_succ_adj_iff {n : ℕ} (a b : Bool × (Fin n → Bool)) :
    (cube (n + 1)).Adj (joinBits a) (joinBits b) ↔
      (bitGraph.boxProd (cube n)).Adj a b := by
  constructor
  · rintro ⟨i, hadj, hsame⟩
    cases i using Fin.cases with
    | zero =>
        exact Or.inl ⟨hadj, funext fun j => hsame j.succ (by intro h; cases h)⟩
    | succ i =>
        refine Or.inr ⟨⟨i, hadj, ?_⟩, hsame 0 (by intro h; cases h)⟩
        intro j hj; exact hsame j.succ (by intro h; exact hj (Fin.succ_inj.mp h))
  · rintro (⟨hbit, htail⟩ | ⟨⟨i, hi, hsame⟩, hbit⟩)
    · refine ⟨0, hbit, ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact False.elim (hj rfl)
      | succ j => exact congrFun htail j
    · refine ⟨i.succ, hi, ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact hbit
      | succ j => exact hsame j (by intro h; exact hj (Fin.succ_inj.mpr h))

private def faceConfig {n : ℕ} (C : Config (Fin (n + 1) → Bool)) (b : Bool) :
    Config (Fin n → Bool) := fun x => C (joinBits (b, x))

private def embedFaceConfig {n : ℕ} (b : Bool) (C : Config (Fin n → Bool)) :
    Config (Fin (n + 1) → Bool) := fun x =>
      if (splitBits x).1 = b then C (splitBits x).2 else 0

private theorem embedFaceConfig_face {n : ℕ} (b : Bool) (C : Config (Fin n → Bool))
    (x : Fin n → Bool) : embedFaceConfig b C (joinBits (b, x)) = C x := by
  simp [embedFaceConfig, split_joinBits]

private theorem config_face_decomposition {n : ℕ} (C : Config (Fin (n + 1) → Bool)) :
    C = configAdd (embedFaceConfig false (faceConfig C false))
      (embedFaceConfig true (faceConfig C true)) := by
  funext y
  rw [← join_splitBits y]
  obtain ⟨b, x⟩ := splitBits y
  cases b <;> simp [configAdd, embedFaceConfig, faceConfig, split_joinBits]

private theorem embedFaceStep [DecidableEq Bool] {n : ℕ} (b : Bool)
    {A A' : Config (Fin n → Bool)} (h : PebblingStep (cube n) A A') :
    PebblingStep (cube (n + 1)) (embedFaceConfig b A) (embedFaceConfig b A') := by
  cases h with
  | @move u v _ _ hadj stock hsource htarget hother =>
      have hbig : (cube (n + 1)).Adj (joinBits (b, u)) (joinBits (b, v)) :=
        (cube_succ_adj_iff (b, u) (b, v)).2 (Or.inr ⟨hadj, rfl⟩)
      refine PebblingStep.move (joinBits (b, u)) (joinBits (b, v)) _ _ hbig
        (by simpa [embedFaceConfig_face] using stock)
        (by simp only [embedFaceConfig_face]; exact hsource)
        (by simp only [embedFaceConfig_face]; exact htarget) ?_
      intro y hyu hyv
      let p := splitBits y
      by_cases hside : p.1 = b
      · have htailu : p.2 ≠ u := fun heq => hyu <| splitBits_injective <| by
          calc splitBits y = p := rfl
            _ = (b, u) := Prod.ext hside heq
            _ = splitBits (joinBits (b, u)) := (split_joinBits (b, u)).symm
        have htailv : p.2 ≠ v := fun heq => hyv <| splitBits_injective <| by
          calc splitBits y = p := rfl
            _ = (b, v) := Prod.ext hside heq
            _ = splitBits (joinBits (b, v)) := (split_joinBits (b, v)).symm
        simp only [embedFaceConfig, if_pos (show (splitBits y).1 = b from hside)]
        simpa [p] using hother p.2 htailu htailv
      · simp [embedFaceConfig, p, hside]

private theorem embedFaceSteps [DecidableEq Bool] {n : ℕ}
    {A A' : Config (Fin n → Bool)} (b : Bool) (h : Steps (cube n) A A') :
    Steps (cube (n + 1)) (embedFaceConfig b A) (embedFaceConfig b A') := by
  induction h with
  | refl => exact Steps.refl _
  | step first _ ih => exact Steps.step (embedFaceStep b first) ih

private theorem embedFaceSteps_addReserve [DecidableEq Bool] {n : ℕ}
    {A A' R : Config (Fin n → Bool)} (b : Bool) (h : Steps (cube n) A A') :
    Steps (cube (n + 1))
      (configAdd (embedFaceConfig b A) (embedFaceConfig (!b) R))
      (configAdd (embedFaceConfig b A') (embedFaceConfig (!b) R)) :=
  steps_add_reserve _ (embedFaceSteps b h)

private theorem face_lift_canReach [DecidableEq Bool] (n : ℕ) (b : Bool)
    (A R : Config (Fin n → Bool)) (r : Fin n → Bool) (k : ℕ)
    (h : CanReachK (cube n) A r k) :
    CanReachK (cube (n + 1))
      (configAdd (embedFaceConfig b A) (embedFaceConfig (!b) R))
      (joinBits (b, r)) k := by
  rcases h with ⟨E', hs, hk⟩
  refine ⟨configAdd (embedFaceConfig b E') (embedFaceConfig (!b) R),
    embedFaceSteps_addReserve b hs, ?_⟩
  cases b <;> simpa [configAdd, embedFaceConfig, split_joinBits] using hk

private theorem cross_face_step [DecidableEq Bool] {n : ℕ}
    (C : Config (Fin (n + 1) → Bool)) (r : Fin n → Bool)
    (h : 2 ≤ C (joinBits (true, r))) :
    ∃ D, PebblingStep (cube (n + 1)) C D ∧
      D (joinBits (false, r)) = C (joinBits (false, r)) + 1 := by
  let src := joinBits (true, r)
  let dst := joinBits (false, r)
  have hadj : (cube (n + 1)).Adj src dst :=
    (cube_succ_adj_iff (true, r) (false, r)).2 (Or.inl ⟨by simp [bitGraph], rfl⟩)
  refine ⟨stepUpdate C src dst, stepUpdate_legal _ C hadj (by simpa [src] using h), ?_⟩
  simpa [src, dst] using stepUpdate_target C ((cube (n + 1)).ne_of_adj hadj)

def oddCount [Fintype V] (C : Config V) : ℕ := ∑ v, C v % 2
def pairCount [Fintype V] (C : Config V) : ℕ := ∑ v, C v / 2

private theorem mass_splitFaces {n : ℕ} (C : Config (Fin (n + 1) → Bool)) :
    mass C = mass (faceConfig C false) + mass (faceConfig C true) := by
  classical
  unfold mass
  calc
    (∑ x, C x) = ∑ p : Bool × (Fin n → Bool), C (joinBits p) :=
      Fintype.sum_equiv (splitBitsEquiv n) _ _ (fun x => congrArg C (join_splitBits x).symm)
    _ = ∑ b, ∑ x, C (joinBits (b, x)) := Fintype.sum_prod_type _
    _ = mass (faceConfig C false) + mass (faceConfig C true) := by
      simp [mass, faceConfig, Nat.add_comm]

private theorem oddCount_splitFaces {n : ℕ} (C : Config (Fin (n + 1) → Bool)) :
    oddCount C = oddCount (faceConfig C false) + oddCount (faceConfig C true) := by
  classical
  unfold oddCount
  calc
    (∑ x, C x % 2) = ∑ p : Bool × (Fin n → Bool), C (joinBits p) % 2 :=
      Fintype.sum_equiv (splitBitsEquiv n) _ _
        (fun x => congrArg (fun k => k % 2) (congrArg C (join_splitBits x).symm))
    _ = ∑ b, ∑ x, C (joinBits (b, x)) % 2 := Fintype.sum_prod_type _
    _ = oddCount (faceConfig C false) + oddCount (faceConfig C true) := by
      simp [oddCount, faceConfig, Nat.add_comm]

private theorem mass_eq_pairs_add_odd [Fintype V] (C : Config V) :
    mass C = 2 * pairCount C + oddCount C := by
  classical
  unfold mass pairCount oddCount
  calc
    (∑ x, C x) = ∑ x, (2 * (C x / 2) + C x % 2) :=
      Finset.sum_congr rfl fun _ _ => by omega
    _ = (∑ x, 2 * (C x / 2)) + (∑ x, C x % 2) := Finset.sum_add_distrib
    _ = 2 * (∑ x, C x / 2) + (∑ x, C x % 2) := by rw [Finset.mul_sum]

private theorem oddCount_le_mass [Fintype V] (C : Config V) : oddCount C ≤ mass C :=
  Finset.sum_le_sum fun _ _ => by omega

private theorem oddCount_le_card [Fintype V] (C : Config V) : oddCount C ≤ Fintype.card V := by
  calc
    (∑ x, C x % 2) ≤ ∑ _x : V, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by omega
    _ = Fintype.card V := by simp

private def removePairAt [DecidableEq V] (C : Config V) (u : V) : Config V :=
  fun x => if x = u then C x - 2 else C x

private def addOneAt [DecidableEq V] (C : Config V) (u : V) : Config V :=
  fun x => if x = u then C x + 1 else C x

private theorem mass_addOneAt [Fintype V] [DecidableEq V] (C : Config V) (u : V) :
    mass (addOneAt C u) = mass C + 1 := by
  have hadd : addOneAt C u = configAdd C (purePile u 1) := by
    funext x; by_cases hx : x = u <;> simp [addOneAt, configAdd, purePile, hx]
  rw [hadd, mass_configAdd, purePile_mass]

private theorem face_true_step [DecidableEq Bool] {n : ℕ}
    (C : Config (Fin (n + 1) → Bool)) (x : Fin n → Bool) :
    faceConfig (stepUpdate C (joinBits (true, x)) (joinBits (false, x))) true =
      removePairAt (faceConfig C true) x := by
  funext y
  have hst : joinBits (true, x) ≠ joinBits (false, x) := by
    intro h; cases joinBits_injective h
  by_cases hy : y = x
  · subst y; simp [faceConfig, removePairAt, stepUpdate, hst]
  · have hsource : joinBits (true, y) ≠ joinBits (true, x) :=
      fun h => hy (congrArg Prod.snd (joinBits_injective h))
    have htarget : joinBits (true, y) ≠ joinBits (false, x) := by
      intro h; cases congrArg Prod.fst (joinBits_injective h)
    simp [faceConfig, removePairAt, stepUpdate, hsource, htarget, hy]

private theorem face_false_step [DecidableEq Bool] {n : ℕ}
    (C : Config (Fin (n + 1) → Bool)) (x : Fin n → Bool) :
    faceConfig (stepUpdate C (joinBits (true, x)) (joinBits (false, x))) false =
      addOneAt (faceConfig C false) x := by
  funext y
  have hst : joinBits (false, x) ≠ joinBits (true, x) := by
    intro h; cases joinBits_injective h
  by_cases hy : y = x
  · subst y; simp [faceConfig, addOneAt, stepUpdate, hst]
  · have hsource : joinBits (false, y) ≠ joinBits (true, x) := by
      intro h; cases congrArg Prod.fst (joinBits_injective h)
    have htarget : joinBits (false, y) ≠ joinBits (false, x) :=
      fun h => hy (congrArg Prod.snd (joinBits_injective h))
    simp [faceConfig, addOneAt, stepUpdate, hsource, htarget, hy]

private theorem pairCount_pos_donor {n : ℕ} (C : Config (Fin n → Bool))
    (h : 0 < pairCount C) : ∃ x, 2 ≤ C x := by
  by_contra hnone
  have hzero : ∀ x, C x / 2 = 0 := fun x => by
    have hx : C x < 2 := by by_contra hn; exact hnone ⟨x, by omega⟩
    omega
  have : pairCount C = 0 := by unfold pairCount; simp [hzero]
  omega

private theorem mass_removePairAt_add_two [Fintype V] [DecidableEq V]
    (C : Config V) (u : V) (hstock : 2 ≤ C u) :
    mass (removePairAt C u) + 2 = mass C := by
  unfold mass
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  rw [← Finset.sum_erase_add Finset.univ (fun x => removePairAt C u x) hu]
  rw [← Finset.sum_erase_add Finset.univ C hu]
  have hrest : (∑ x ∈ Finset.univ.erase u, removePairAt C u x) =
      ∑ x ∈ Finset.univ.erase u, C x :=
    Finset.sum_congr rfl fun _ hx => by simp [removePairAt, (Finset.mem_erase.mp hx).1]
  rw [hrest]; simp [removePairAt]; omega

private theorem pairCount_removePairAt_add_one [Fintype V] [DecidableEq V]
    (C : Config V) (u : V) (hstock : 2 ≤ C u) :
    pairCount (removePairAt C u) + 1 = pairCount C := by
  unfold pairCount
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  rw [← Finset.sum_erase_add Finset.univ (fun x => removePairAt C u x / 2) hu]
  rw [← Finset.sum_erase_add Finset.univ (fun x => C x / 2) hu]
  have hrest : (∑ x ∈ Finset.univ.erase u, removePairAt C u x / 2) =
      ∑ x ∈ Finset.univ.erase u, C x / 2 :=
    Finset.sum_congr rfl fun _ hx => by simp [removePairAt, (Finset.mem_erase.mp hx).1]
  rw [hrest]; simp [removePairAt]; omega

private theorem oddCount_removePairAt [Fintype V] [DecidableEq V]
    (C : Config V) (u : V) (hstock : 2 ≤ C u) :
    oddCount (removePairAt C u) = oddCount C := by
  unfold oddCount
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  rw [← Finset.sum_erase_add Finset.univ (fun x => removePairAt C u x % 2) hu]
  rw [← Finset.sum_erase_add Finset.univ (fun x => C x % 2) hu]
  have hrest : (∑ x ∈ Finset.univ.erase u, removePairAt C u x % 2) =
      ∑ x ∈ Finset.univ.erase u, C x % 2 :=
    Finset.sum_congr rfl fun _ hx => by simp [removePairAt, (Finset.mem_erase.mp hx).1]
  rw [hrest]; simp [removePairAt]; omega

private theorem matching_extract [DecidableEq Bool] (n : ℕ)
    (C : Config (Fin (n + 1) → Bool)) :
    ∀ t, t ≤ pairCount (faceConfig C true) →
      ∃ D, Steps (cube (n + 1)) C D ∧
        mass (faceConfig D false) = mass (faceConfig C false) + t ∧
        mass (faceConfig D true) + 2 * t = mass (faceConfig C true) ∧
        oddCount (faceConfig D true) = oddCount (faceConfig C true)
  | 0, _ => ⟨C, Steps.refl C, by simp, by simp, rfl⟩
  | t + 1, hcapacity => by
      let upper := faceConfig C true
      have hpositive : 0 < pairCount upper :=
        Nat.lt_of_lt_of_le (Nat.zero_lt_succ t) hcapacity
      obtain ⟨x, hdonor⟩ := pairCount_pos_donor upper hpositive
      let src := joinBits (true, x)
      let dst := joinBits (false, x)
      let C₁ := stepUpdate C src dst
      have hadj : (cube (n + 1)).Adj src dst :=
        (cube_succ_adj_iff (true, x) (false, x)).2 (Or.inl ⟨by simp [bitGraph], rfl⟩)
      have hmove := stepUpdate_legal (cube (n + 1)) C hadj
        (by simpa [upper, src, faceConfig] using hdonor)
      have hFaceTrue : faceConfig C₁ true = removePairAt upper x := face_true_step C x
      have hFaceFalse : faceConfig C₁ false = addOneAt (faceConfig C false) x :=
        face_false_step C x
      have hpairDrop : pairCount (faceConfig C₁ true) + 1 = pairCount upper := by
        rw [hFaceTrue]; exact pairCount_removePairAt_add_one upper x hdonor
      have hcapacity' : t ≤ pairCount (faceConfig C₁ true) := by
        rw [← hpairDrop] at hcapacity
        exact Nat.le_of_succ_le_succ hcapacity
      obtain ⟨D, hsteps, hfalse, htrue, hodd⟩ := matching_extract n C₁ t hcapacity'
      refine ⟨D, Steps.trans (Steps.single hmove) hsteps, ?_, ?_, ?_⟩
      · rw [hfalse, hFaceFalse, mass_addOneAt]; ac_rfl
      · have hmassDrop : mass (faceConfig C₁ true) + 2 = mass upper := by
          rw [hFaceTrue]; exact mass_removePairAt_add_two upper x hdonor
        calc
          mass (faceConfig D true) + 2 * (t + 1) =
              (mass (faceConfig D true) + 2 * t) + 2 := by
                rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          _ = mass (faceConfig C₁ true) + 2 := by rw [htrue]
          _ = mass (faceConfig C true) := hmassDrop
      · rw [hodd, hFaceTrue]; exact oddCount_removePairAt upper x hdonor

/-- Chung's simultaneous 1- and 2-pebble induction on binary hypercubes `Q_n`. -/
theorem cube_harvest_simultaneous (n : ℕ) :
    (∀ C : Config (Fin n → Bool), 2 ^ n ≤ mass C →
      CanReachK (cube n) C (zeroBits n) 1) ∧
    (∀ C : Config (Fin n → Bool), mass C + oddCount C > 2 ^ (n + 1) →
      CanReachK (cube n) C (zeroBits n) 2) := by
  induction n with
  | zero =>
      constructor
      · intro C hmass
        have hmassEq : mass C = C (zeroBits 0) :=
          Finset.sum_eq_single (zeroBits 0)
            (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim)
            (fun hnot => (hnot (Finset.mem_univ _)).elim)
        exact ⟨C, Steps.refl C, by omega⟩
      · intro C htotal
        have hmassEq : mass C = C (zeroBits 0) :=
          Finset.sum_eq_single (zeroBits 0)
            (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim)
            (fun hnot => (hnot (Finset.mem_univ _)).elim)
        have hoddEq : oddCount C = C (zeroBits 0) % 2 :=
          Finset.sum_eq_single (zeroBits 0)
            (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim)
            (fun hnot => (hnot (Finset.mem_univ _)).elim)
        exact ⟨C, Steps.refl C, by omega⟩
  | succ n ih =>
      rcases ih with ⟨hone, htwo⟩
      constructor
      · intro C htotal
        let A := faceConfig C false
        let B := faceConfig C true
        let p₀ := mass A
        let p₁ := mass B
        let q₁ := oddCount B
        have hmassFaces : mass C = p₀ + p₁ := mass_splitFaces C
        have hmassLower : 2 ^ n * 2 ≤ p₀ + p₁ := by
          rw [pow_succ] at htotal; omega
        by_cases hlarge : 2 ^ n ≤ p₀
        · have hlift := face_lift_canReach n false A B (zeroBits n) 1 (hone A hlarge)
          have hstart : configAdd (embedFaceConfig false A) (embedFaceConfig (!false) B) = C :=
            (config_face_decomposition C).symm
          rw [hstart] at hlift
          simpa [joinBits_zero] using hlift
        · have hsmall : p₀ < 2 ^ n := Nat.lt_of_not_ge hlarge
          by_cases hodd : p₀ < q₁
          · have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
            have hlift := face_lift_canReach n true B A (zeroBits n) 2 (htwo B (by omega))
            have hstart : configAdd (embedFaceConfig true B) (embedFaceConfig (!true) A) = C := by
              rw [configAdd_comm]; exact (config_face_decomposition C).symm
            rw [hstart] at hlift
            rcases hlift with ⟨D, hs, hroot⟩
            obtain ⟨E, hmove, htarget⟩ := cross_face_step D (zeroBits n) (by simpa [zeroBits] using hroot)
            refine ⟨E, hs.trans (Steps.single hmove), ?_⟩
            rw [← joinBits_zero, htarget]; omega
          · let t := pairCount B
            have hpairs : p₀ + t ≥ 2 ^ n := by
              have hdecomp := mass_eq_pairs_add_odd B
              omega
            obtain ⟨D, htransfer, hfalse, _, _⟩ := matching_extract n C t (Nat.le_refl t)
            have hrec := hone (faceConfig D false) (by rw [hfalse]; exact hpairs)
            rcases face_lift_canReach n false (faceConfig D false) (faceConfig D true)
                (zeroBits n) 1 hrec with ⟨F, hsteps, hroot⟩
            have hdecomp : configAdd (embedFaceConfig false (faceConfig D false))
                (embedFaceConfig (!false) (faceConfig D true)) = D :=
              (config_face_decomposition D).symm
            rw [hdecomp] at hsteps
            exact ⟨F, htransfer.trans hsteps, by simpa [joinBits_zero] using hroot⟩
      · intro C htotal
        let A := faceConfig C false
        let B := faceConfig C true
        let p₀ := mass A
        let p₁ := mass B
        let q₀ := oddCount A
        let q₁ := oddCount B
        have hmassFaces : mass C = p₀ + p₁ := mass_splitFaces C
        have hoddFaces : oddCount C = q₀ + q₁ := oddCount_splitFaces C
        have htotalFaces : p₀ + p₁ + (q₀ + q₁) > 2 ^ (n + 2) := by
          rw [← hmassFaces, ← hoddFaces]; exact htotal
        have hhalf : 2 ^ n * 2 = 2 ^ (n + 1) := (pow_succ 2 n).symm
        by_cases hfirst : p₀ + q₀ > 2 ^ (n + 1)
        · have hlift := face_lift_canReach n false A B (zeroBits n) 2 (htwo A hfirst)
          have hstart : configAdd (embedFaceConfig false A) (embedFaceConfig (!false) B) = C :=
            (config_face_decomposition C).symm
          rw [hstart] at hlift
          simpa [joinBits_zero] using hlift
        · by_cases hroom : 2 ^ n ≤ p₀
          · have hother : p₁ + q₁ > 2 ^ (n + 1) := by
              have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := pow_succ 2 (n + 1)
              omega
            rcases hone A hroom with ⟨E₀, hs₀, hroot₀⟩
            rcases htwo B hother with ⟨E₁, hs₁, hroot₁⟩
            have hfirstLift := embedFaceSteps_addReserve (R := B) false hs₀
            have hdecompC : configAdd (embedFaceConfig false A) (embedFaceConfig (!false) B) = C :=
              (config_face_decomposition C).symm
            rw [hdecompC] at hfirstLift
            let F := configAdd (embedFaceConfig false E₀) (embedFaceConfig true B)
            have hsecondLift := embedFaceSteps_addReserve (R := E₀) true hs₁
            rw [show configAdd (embedFaceConfig true B) (embedFaceConfig (!true) E₀) = F
              from configAdd_comm _ _] at hsecondLift
            let D := configAdd (embedFaceConfig true E₁) (embedFaceConfig false E₀)
            have hdonor : 2 ≤ D (joinBits (true, zeroBits n)) := by
              change 2 ≤ E₁ (zeroBits n) + 0; omega
            obtain ⟨E, hmove, htarget⟩ := cross_face_step D (zeroBits n) hdonor
            have hreceiver : 1 ≤ D (joinBits (false, zeroBits n)) := by
              have hval : D (joinBits (false, zeroBits n)) = E₀ (zeroBits n) := by
                simp [D, configAdd, embedFaceConfig, split_joinBits]
              rw [hval]; exact hroot₀
            refine ⟨E, hfirstLift.trans (hsecondLift.trans (Steps.single hmove)), ?_⟩
            rw [← joinBits_zero, htarget]; omega
          · have hsmall : p₀ < 2 ^ n := Nat.lt_of_not_ge hroom
            let t := 2 ^ n - p₀
            have hq₀ : q₀ ≤ p₀ := oddCount_le_mass A
            have hq₁ : q₁ ≤ 2 ^ n := by simpa [cube_card] using oddCount_le_card B
            have hpairCapacity : t ≤ pairCount B := by
              have hmassPairs := mass_eq_pairs_add_odd B
              have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
                simp [pow_add, Nat.mul_comm]
              omega
            obtain ⟨D, htransfer, hfalse, htrue, hoddKeep⟩ :=
              matching_extract n C t hpairCapacity
            have hrootMass : 2 ^ n ≤ mass (faceConfig D false) := by
              rw [hfalse]; change 2 ^ n ≤ p₀ + t; omega
            have hotherMass : mass (faceConfig D true) + oddCount (faceConfig D true) >
                2 ^ (n + 1) := by
              rw [hoddKeep]
              have htrue' : mass (faceConfig D true) + 2 * t = p₁ := htrue
              have hq1' : oddCount (faceConfig C true) = q₁ := rfl
              have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by simp [pow_add, Nat.mul_comm]
              have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by simp [pow_succ, Nat.mul_comm]
              omega
            rcases hone (faceConfig D false) hrootMass with ⟨E₀, hs₀, hroot₀⟩
            rcases htwo (faceConfig D true) hotherMass with ⟨E₁, hs₁, hroot₁⟩
            let F := configAdd (embedFaceConfig false E₀) (embedFaceConfig true (faceConfig D true))
            have hfirstLift := embedFaceSteps_addReserve (R := faceConfig D true) false hs₀
            have hdecompD : configAdd (embedFaceConfig false (faceConfig D false))
                (embedFaceConfig (!false) (faceConfig D true)) = D :=
              (config_face_decomposition D).symm
            rw [hdecompD] at hfirstLift
            have hsecondLift := embedFaceSteps_addReserve (R := E₀) true hs₁
            rw [show configAdd (embedFaceConfig true (faceConfig D true))
                (embedFaceConfig (!true) E₀) = F from configAdd_comm _ _] at hsecondLift
            let D' := configAdd (embedFaceConfig true E₁) (embedFaceConfig false E₀)
            have hdonor : 2 ≤ D' (joinBits (true, zeroBits n)) := by
              change 2 ≤ E₁ (zeroBits n) + 0; omega
            obtain ⟨E, hmove, htarget⟩ := cross_face_step D' (zeroBits n) hdonor
            have hreceiver : 1 ≤ D' (joinBits (false, zeroBits n)) := by
              have hval : D' (joinBits (false, zeroBits n)) = E₀ (zeroBits n) := by
                simp [D', configAdd, embedFaceConfig, split_joinBits]
              rw [hval]; exact hroot₀
            refine ⟨E, htransfer.trans (hfirstLift.trans (hsecondLift.trans (Steps.single hmove))), ?_⟩
            rw [← joinBits_zero, htarget]; omega

private def xorTranslate {n : ℕ} (r x : Fin n → Bool) : Fin n → Bool :=
  fun i => Bool.xor (r i) (x i)

private theorem xorTranslate_involutive {n : ℕ} (r x : Fin n → Bool) :
    xorTranslate r (xorTranslate r x) = x := by
  funext i; unfold xorTranslate; cases r i <;> cases x i <;> rfl

private theorem xorTranslate_adj {n : ℕ} (r : Fin n → Bool) {x y : Fin n → Bool}
    (h : (cube n).Adj x y) : (cube n).Adj (xorTranslate r x) (xorTranslate r y) := by
  obtain ⟨i, hi, hother⟩ := h
  refine ⟨i, ?_, fun j hji => congrArg (Bool.xor (r j)) (hother j hji)⟩
  change Bool.xor (r i) (x i) ≠ Bool.xor (r i) (y i)
  intro heq
  have := congrArg (Bool.xor (r i)) heq
  simp at this
  exact hi this

/-- Chung's theorem: every mass-`2^n` configuration on `Q_n` reaches every root. -/
theorem cube_universalAtMass (n : ℕ) : UniversalAtMass (cube n) (2 ^ n) 1 := by
  intro C hmass r
  let f : (Fin n → Bool) → (Fin n → Bool) := xorTranslate r
  have hmass' : 2 ^ n ≤ mass (pushConfig f C) := by
    rw [pushConfig_mass]; exact le_of_eq hmass.symm
  have hzero := (cube_harvest_simultaneous n).1 (pushConfig f C) hmass'
  have hback := pushConfig_canReachK (cube n) (cube n) f
    (fun _ _ hadj => xorTranslate_adj r hadj) (pushConfig f C) (zeroBits n) 1 hzero
  have hdouble : pushConfig f (pushConfig f C) = C := by
    rw [pushConfig_comp, show f ∘ f = fun x => x from funext (xorTranslate_involutive r),
      pushConfig_id]
  rw [hdouble] at hback
  have hroot : f (zeroBits n) = r := by funext i; simp [f, xorTranslate, zeroBits]
  simpa [hroot] using hback

def boolFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = 1
    · simp [h]
    · simp [h]; omega

/-- Universal pebbling at mass `2^n` on the `Fin 2`-coordinate hypercube `K₂^{□n}`. -/
theorem finTwoCube_universalAtMass (n : ℕ) :
    UniversalAtMass (cartesianPower (⊤ : SimpleGraph (Fin 2)) (Fin n)) (2 ^ n) 1 :=
  cartesianPower_universalAtMass bitGraph (⊤ : SimpleGraph (Fin 2)) boolFinTwo
    (fun _ _ h heq => bitGraph.ne_of_adj h (boolFinTwo.injective heq))
    boolFinTwo.surjective (2 ^ n) 1 (cube_universalAtMass n)

end PaperR4.Cartesian
