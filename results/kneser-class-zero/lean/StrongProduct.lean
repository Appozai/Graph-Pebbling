import LocalTools
open GraphPebbling.Core
namespace Prepub
set_option maxHeartbeats 2000000

def Strong {V W : Type} (G : Graph V) (H : Graph W) : Graph (V × W) where
  verts := (Cart G H).verts
  nodup := (Cart G H).nodup
  complete := (Cart G H).complete
  adj p q := (Cart G H).adj p q ∨ (G.adj p.1 q.1 ∧ H.adj p.2 q.2)
  irrefl p := fun h => h.elim ((Cart G H).irrefl p) (fun e => G.irrefl _ e.1)
  symm h := h.elim (fun e => .inl ((Cart G H).symm e))
    (fun e => .inr ⟨G.symm e.1,H.symm e.2⟩)

theorem sc {V W : Type} {G : Graph V} {H : Graph W} (a : Connected G) (b : Connected H) :
    Connected (Strong G H) := by
  intro u v
  obtain ⟨d,h⟩ := Cart_connected a b u v
  refine ⟨d,?_⟩
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.inl e) ih

abbrev T := Fin 6
def parent (x : T) : T := if x = 5 then 1 else ⟨x.val-1,by omega⟩
def link (x y : T) := (x != y) && (parent x == y || parent y == x)
def broom : Graph T where
  verts := [0,1,2,3,4,5]
  nodup := by decide
  complete := by decide
  adj u v := link u v
  irrefl := by decide
  symm := by decide

def edge2 : Graph Bool where
  verts := [false,true]
  nodup := by decide
  complete := by decide
  adj u v := u ≠ v
  irrefl := by decide
  symm := by decide

instance (u v : T) : Decidable (broom.adj u v) :=
  inferInstanceAs (Decidable (link u v = true))

theorem bc : Connected broom := by
  have h : ∀ x, ∃ n, WalkLen broom x 1 n := by
    intro x
    have := broom.complete x
    change x ∈ [0,1,2,3,4,5] at this
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,.step (v:=1) (by decide) (.refl _)⟩
    · exact ⟨0,.refl _⟩
    · exact ⟨1,.step (v:=1) (by decide) (.refl _)⟩
    · exact ⟨2,.step (v:=2) (by decide) (.step (v:=1) (by decide) (.refl _))⟩
    · exact ⟨3,.step (v:=3) (by decide) (.step (v:=2) (by decide) (.step (v:=1) (by decide) (.refl _)))⟩
    · exact ⟨1,.step (v:=1) (by decide) (.refl _)⟩
  intro x y
  obtain ⟨_,a⟩ := h x
  obtain ⟨_,b⟩ := h y
  exact ⟨_,walkLen_trans a (walkLen_symm b)⟩

theorem ec : Connected edge2 := by
  intro x y
  by_cases h : x = y
  · subst y; exact ⟨0,.refl _⟩
  exact ⟨1,.step h (.refl _)⟩

theorem broom_upper : HasGlobalKUpper broom 1 17 := by
  intro r B h
  change 17 ≤ B 0 + (B 1 + (B 2 + (B 3 + (B 4 + (B 5 + 0))))) at h
  have m := broom.complete r
  change r ∈ [0,1,2,3,4,5] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,reach_trans (reach_trans (reach_trans (reach_trans (reach_trans (.refl B) (sweep_reach _ (show broom.adj 4 3 by decide))) (sweep_reach _ (show broom.adj 3 2 by decide))) (sweep_reach _ (show broom.adj 5 1 by decide))) (sweep_reach _ (show broom.adj 2 1 by decide))) (sweep_reach _ (show broom.adj 1 0 by decide)),?_⟩
    simp [sweep] <;> omega
  · refine ⟨_,reach_trans (reach_trans (reach_trans (reach_trans (reach_trans (.refl B) (sweep_reach _ (show broom.adj 4 3 by decide))) (sweep_reach _ (show broom.adj 3 2 by decide))) (sweep_reach _ (show broom.adj 5 1 by decide))) (sweep_reach _ (show broom.adj 2 1 by decide))) (sweep_reach _ (show broom.adj 0 1 by decide)),?_⟩
    simp [sweep] <;> omega
  · refine ⟨_,reach_trans (reach_trans (reach_trans (reach_trans (reach_trans (.refl B) (sweep_reach _ (show broom.adj 4 3 by decide))) (sweep_reach _ (show broom.adj 5 1 by decide))) (sweep_reach _ (show broom.adj 0 1 by decide))) (sweep_reach _ (show broom.adj 3 2 by decide))) (sweep_reach _ (show broom.adj 1 2 by decide)),?_⟩
    simp [sweep] <;> omega
  · refine ⟨_,reach_trans (reach_trans (reach_trans (reach_trans (reach_trans (.refl B) (sweep_reach _ (show broom.adj 5 1 by decide))) (sweep_reach _ (show broom.adj 0 1 by decide))) (sweep_reach _ (show broom.adj 1 2 by decide))) (sweep_reach _ (show broom.adj 4 3 by decide))) (sweep_reach _ (show broom.adj 2 3 by decide)),?_⟩
    simp [sweep] <;> omega
  · refine ⟨_,reach_trans (reach_trans (reach_trans (reach_trans (reach_trans (.refl B) (sweep_reach _ (show broom.adj 5 1 by decide))) (sweep_reach _ (show broom.adj 0 1 by decide))) (sweep_reach _ (show broom.adj 1 2 by decide))) (sweep_reach _ (show broom.adj 2 3 by decide))) (sweep_reach _ (show broom.adj 3 4 by decide)),?_⟩
    simp [sweep] <;> omega
  · refine ⟨_,reach_trans (reach_trans (reach_trans (reach_trans (reach_trans (.refl B) (sweep_reach _ (show broom.adj 4 3 by decide))) (sweep_reach _ (show broom.adj 3 2 by decide))) (sweep_reach _ (show broom.adj 2 1 by decide))) (sweep_reach _ (show broom.adj 0 1 by decide))) (sweep_reach _ (show broom.adj 1 5 by decide)),?_⟩
    simp [sweep] <;> omega

theorem edge_upper : HasGlobalKUpper edge2 1 2 := by
  intro r B h
  change 2 ≤ B false + (B true + 0) at h
  cases r
  · refine ⟨_,sweep_reach B (show edge2.adj true false from by change true ≠ false; decide),?_⟩
    simp [sweep]; omega
  · refine ⟨_,sweep_reach B (show edge2.adj false true from by change false ≠ true; decide),?_⟩
    simp [sweep]; omega

abbrev X := Strong broom edge2
abbrev U := T × Bool
def cost (u : U) : Nat :=
  if u = (0,false) then 32 else if u.1 = 2 then 8 else
  if u.1 = 3 then 4 else if u.1 = 4 then 2 else 16
def paired (u : U) := u.1 == 4 || u.1 == 5 || u == (0,true)
def rate (u : U) := if paired u then cost u else cost u / 2
def stock (u : U) : Nat :=
  if u = (4,false) then 15 else if paired u then 1 else 0
instance (u v : U) : Decidable (X.adj u v) :=
  inferInstanceAs (Decidable (((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ link u.1 v.1 = true)) ∨
    (link u.1 v.1 = true ∧ u.2 ≠ v.2)))

-- A paired site's credit vanishes on an unpaired singleton.
def value (u : U) (j : Nat) := cost u * (j / 2) + (cost u - rate u) * (j % 2)

theorem loss : ¬ Delivers X stock (0,false) 1 := by
  have c : ∀ u v, X.adj u v → rate v ≤ cost u ∧ cost v ≤ 2*rate v := by
    have check : ∀ x : T, ∀ i : Bool, ∀ y : T, ∀ j : Bool, X.adj (x,i) (y,j) → rate (y,j) ≤ cost (x,i) ∧ cost (y,j) ≤ 2*rate (y,j) := by decide
    exact fun u v => check u.1 u.2 v.1 v.2
  have e : ∀ u v, X.adj u v → ∀ j, value v (j+1) ≤ value v j + cost u := by
    intro u v a j
    have := c u v a
    unfold value
    by_cases h : j % 2 = 0
    · rw [show (j+1)/2 = j/2 by omega,show (j+1)%2 = 1 by omega,h,Nat.mul_one,Nat.mul_zero]; omega
    · rw [show (j+1)/2 = j/2+1 by omega,show (j+1)%2 = 0 by omega,
          show j%2 = 1 by omega,Nat.mul_one,Nat.mul_zero,Nat.mul_add,Nat.mul_one]; omega
  have p : ∀ u j, value u j + cost u ≤ value u (j+2) := by
    intro u j
    unfold value
    rw [show (j+2)/2 = j/2+1 by omega,show (j+2)%2 = j%2 by omega,Nat.mul_add,Nat.mul_one]
    omega
  rintro ⟨B,h,b⟩
  have k := tariff X value cost e p h
  have l := le_total_of_mem (f:=fun u => value u (B u)) (X.complete (0,false))
  have m : total X.verts (fun u => value u (stock u)) = 14 := by decide
  have q := Nat.le_trans l k
  rw [m] at q
  change 32*(B (0,false)/2) + 16*(B (0,false)%2) ≤ 14 at q
  omega

/-- Twice the proposed upper bound, avoiding rational division. -/
def AHK44 {V W : Type} [DecidableEq V] [DecidableEq W] (G : Graph V) (H : Graph W)
    (a : Connected G) (b : Connected H) : Prop :=
  2 * piK (Strong G H) (sc a b) 1 ≤
    max (piK G a 1 * piK H b 1) (2 * G.order * H.order) + 4

theorem refutes_AHK44 : ¬ AHK44 broom edge2 bc ec := by
  have h1 := piK_le_of_upper broom bc 1 broom_upper
  have h2 := piK_le_of_upper edge2 ec 1 edge_upper
  have h := Nat.mul_le_mul h1 h2
  have k := piK_gt_of_fail X (sc bc ec) 1 loss
  rw [show mass X stock = 19 by decide] at k
  unfold AHK44
  rw [show broom.order = 6 by rfl,show edge2.order = 2 by rfl]
  unfold X at k
  omega
#print axioms refutes_AHK44
end Prepub
