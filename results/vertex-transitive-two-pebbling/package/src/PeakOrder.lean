import PeakResult
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenPeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross TenBridge
variable {m a k n : Nat} {A C : V → Prop}

variable {b i j l t s : V}


def nbr (G : Graph V) (x y : V) := G.adj y x

theorem deg_eq (tr : TransitiveAt G r) (deg : k+1=width G r) (x : V) :
    sites G (nbr G x) = k := by
  have eq : N G x = fun v => v=x ∨ nbr G x v := by
    funext v; apply propext
    exact ⟨fun t => t.imp_right (fun g => G.symm g),fun t => t.imp_right (fun g => G.symm g)⟩
  have l := regular tr x
  have ex : ∀ v, v=x → ¬ nbr G x v := fun v e g => G.irrefl _ (e ▸ g : G.adj x x)
  rw [eq,← sites_apart ex,sites_eq] at l; omega

-- A set can be counted by any chosen predecessor. The extra debit
-- allows for neighbors already consumed by earlier distance layers.
theorem grow {fee : V → Nat} (parent : ∀ y, C y → ∃ x, A x ∧ G.adj y x)
    (rate : ∀ x, A x → sites G (fun y => C y ∧ G.adj y x) + fee x ≤ k)
    (off : ∀ x, ¬ A x → fee x=0) :
    sites G C + mass G fee ≤ k * sites G A := by
  classical
  let T := fun y x => if C y ∧ A x ∧ G.adj y x then 1 else 0
  have l : sites G C ≤ total G.verts (fun y => total G.verts (T y)) := by
    apply total_le_total; intro y _
    split
    next b =>
      obtain ⟨x,a,e⟩ := parent y b
      have := le_total_of_mem (f:=T y) (G.complete x)
      simpa [T,b,a,e] using this
    next => omega
  rw [Seven.total_swap] at l
  refine Nat.le_trans (Nat.add_le_add l (Nat.le_refl _)) ?_
  unfold mass sites
  rw [← total_add,← total_scale_left]
  apply total_le_total
  intro x _
  by_cases a : A x
  · rw [ite_eq_left a,Nat.mul_one]
    refine Nat.le_trans (Nat.add_le_add ?_ (Nat.le_refl _)) (rate x a)
    apply total_le_total; intro y _
    by_cases b : C y ∧ G.adj y x
    · simp [a,b.1,b.2]
    have n : ¬ (C y ∧ A x ∧ G.adj y x) := fun t => b ⟨t.1,t.2.2⟩
    simp [n]
  have z : total G.verts (fun y => T y x) = 0 := total_zero_of_all_zero fun _ _ => by simp [T,a]
  rw [z,off x a,ite_eq_right a,Nat.mul_zero]; omega

theorem middle (tr : TransitiveAt G r) (deg : k+1=width G r) :
    sites G (Mid G r) + orderedTriangles G r ≤ (k-1)*k := by
  classical
  let fee := fun x => if AllSite x then sites G
    (fun y => AllSite y ∧ G.adj y x ∧ G.adj y r ∧ G.adj x r) else 0
  change sites G (Mid G r) + mass G fee ≤ _
  conv => rhs; arg 2; rw [← deg_eq tr deg r]
  apply grow (A:=nbr G r)
  · intro y m; obtain ⟨x,yx,xr⟩ := m.2.2; exact ⟨x,xr,yx⟩
  · intro x a
    let S := fun y => Mid G r y ∧ G.adj y x
    let T := fun y => AllSite y ∧ G.adj y x ∧ G.adj y r ∧ G.adj x r
    have d : ∀ y, S y → ¬ T y := fun _ s t => s.1.2.1 t.2.2.1
    have u : sites G (fun y => S y ∨ T y) ≤ sites G (fun y => nbr G x y ∧ y≠r) := by
      apply sites_mono
      rintro y (s|t)
      · exact ⟨s.2,s.1.1⟩
      exact ⟨t.2.1,diff t.2.2.1⟩
    rw [←sites_apart d] at u
    have e := sites_drop (G:=G) (p:=nbr G x) (a:=r) (G.symm a)
    rw [deg_eq tr deg] at e
    have f : fee x = sites G T := ite_eq_left trivial
    rw [f]; change sites G S + sites G T ≤ _
    omega
  intro x a
  unfold fee
  rw [ite_eq_left (show AllSite x from trivial)]
  exact total_zero_of_all_zero fun _ _ => ite_eq_right fun t => a t.2.2.2

theorem outer_count (tr : TransitiveAt G r) (deg : k+1=width G r) (d : Within G r) :
    sites G (Outer G r) ≤ (k-1)*sites G (Mid G r) := by
  have zero : mass G (fun _ => 0) = 0 := total_zero_of_all_zero fun _ _ => rfl
  rw [← Nat.add_zero (sites G (Outer G r)),← zero]
  apply grow
  · intro y o; obtain ⟨x,e,m⟩ := outer_nbr d o; exact ⟨x,m,e⟩
  · intro x m
    obtain ⟨v,xv,vr⟩ := m.2.2
    have l : sites G (fun y => Outer G r y ∧ G.adj y x) ≤
        sites G (fun y => nbr G x y ∧ y ≠ v) := by
      apply sites_mono
      exact fun _ b => ⟨b.2,fun e => b.1.2.1 (e ▸ vr)⟩
    have t := sites_drop (G:=G) (p:=nbr G x) (a:=v) (G.symm xv)
    rw [deg_eq tr deg] at t; omega
  exact fun _ _ => rfl

theorem layer_sum (G : Graph V) (r : V) :
    G.order ≤ width G r + sites G (Mid G r) + sites G (Outer G r) := by
  have inc : sites G (fun _ => True) ≤ sites G (fun v => (N G r v ∨ Mid G r v) ∨ Outer G r v) := by
    apply sites_mono; intro v _
    by_cases o : Outer G r v
    · exact .inr o
    by_cases m : Mid G r v
    · exact .inl (.inr m)
    by_cases e : v=r
    · exact .inl (.inl (.inl e))
    exact .inl (.inl (.inr (G.symm (near_of e o m))))
  have le := Nat.le_trans inc (sites_or (G:=G) _ _)
  have base : sites G (fun _ => True) = G.order := by
    unfold sites; simp only [ite_true]; exact Seven.total_one
  rw [base] at le
  change G.order ≤ sites G (N G r) + _ + _
  have := sites_or (G:=G) (N G r) (Mid G r)
  omega

theorem smaller (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (no : ¬ HasGlobal2PP G c) : G.order ≤ 550 := by
  have cap : width G r ≤ 10 := Nat.le_of_not_lt fun l => no (degree_ten c tr d l)
  have lo : 1 ≤ width G r := by
    have := sites_drop (G:=G) (p:=N G r) (a:=r) (.inl rfl)
    change 1 ≤ sites G (N G r); omega
  let k := width G r - 1
  have deg : k+1=width G r := by unfold k; omega
  have out := outer_count tr deg d
  have sum := layer_sum G r
  have a := middle tr deg
  by_cases t : 10 ≤ width G r
  · have lt : 12 ≤ orderedTriangles G r := Nat.le_of_not_lt fun l =>
      no (degree_nine_cases c tr d t (.inl l))
    have e : k=9 := by omega
    rw [e] at a out
    omega
  have j : k ≤ 8 := by omega
  have bd := Nat.mul_le_mul (show k-1 ≤ 7 by omega) j
  have ub := Nat.mul_le_mul_right (sites G (Mid G r)) (show k-1 ≤ 7 by omega)
  omega
end TenPeak
#print axioms TenPeak.middle
#print axioms TenPeak.outer_count
#print axioms TenPeak.smaller
