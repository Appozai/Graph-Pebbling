import PeakOverlap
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

theorem repeated (tr : TransitiveAt G r) (deg : k+1=width G r)
    (mid : ∀ v, A v → Mid G r v)
    (extra : ∀ v, A v → 1+n ≤ sites G (AtGate.common G r v)) :
    sites G (Mid G r) + n*sites G A + orderedTriangles G r ≤ (k-1)*k := by
  classical
  let fee := fun x => if AllSite x then sites G
    (fun y => AllSite y ∧ G.adj y x ∧ G.adj y r ∧ G.adj x r) else 0
  let f := fun v => if Mid G r v then sites G (AtGate.common G r v) else 0
  have l : sites G (Mid G r) + n*sites G A ≤ mass G f := by
    unfold mass sites; rw [←total_scale_left,←total_add]
    apply total_le_total; intro v _
    by_cases av : A v
    · simp only [f,ite_eq_left (mid v av),ite_eq_left av,Nat.mul_one]; exact extra v av
    rw [ite_eq_right av,Nat.mul_zero,Nat.add_zero]
    split
    next m =>
      obtain ⟨x,e,xr⟩ := m.2.2
      have := sites_drop (G:=G) (p:=AtGate.common G r v) (a:=x) ⟨xr,G.symm e⟩
      simp only [f,ite_eq_left m]; omega
    next => omega
  let T := fun v x => if Mid G r v ∧ G.adj x r ∧ G.adj x v then 1 else 0
  have ident : mass G f = total G.verts (fun x => total G.verts (fun v => T v x)) := by
    rw [Seven.total_swap]
    apply total_congr
    intro v _
    by_cases m : Mid G r v
    · unfold f; rw [ite_eq_left m]; apply total_congr; intro x _
      by_cases e : AtGate.common G r v x
      · simp [T,m,e,e.1,e.2]
      have t : ¬ (Mid G r v ∧ G.adj x r ∧ G.adj x v) := fun h => e h.2
      rw [ite_eq_right e]; exact (ite_eq_right t).symm
    unfold f; rw [ite_eq_right m]
    exact (total_zero_of_all_zero fun _ _ => ite_eq_right fun a => m a.1).symm
  refine Nat.le_trans (Nat.add_le_add l (Nat.le_refl _)) ?_
  change mass G f + mass G fee ≤ _
  rw [ident]
  conv => rhs; arg 2; rw [←deg_eq tr deg r]
  unfold mass sites
  rw [←total_add,←total_scale_left]
  apply total_le_total
  intro x _
  by_cases a : nbr G r x
  · have j : total G.verts (fun v => T v x) ≤ sites G (fun y => Mid G r y ∧ G.adj y x) := by
      apply total_le_total; intro v _
      by_cases e : Mid G r v ∧ G.adj x r ∧ G.adj x v
      · rw [ite_eq_left (show Mid G r v ∧ G.adj v x from ⟨e.1,G.symm e.2.2⟩)]
        exact Nat.le_of_eq (ite_eq_left e)
      have z : T v x = 0 := ite_eq_right e
      rw [z]; omega
    rw [ite_eq_left a,Nat.mul_one]
    refine Nat.le_trans (Nat.add_le_add j (Nat.le_refl _)) ?_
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
  have zero : total G.verts (fun v => T v x) = 0 := total_zero_of_all_zero fun _ _ => ite_eq_right fun t => a t.2.1
  rw [zero,Nat.zero_add,ite_eq_right a,Nat.mul_zero]
  apply Nat.le_of_eq
  unfold fee
  rw [ite_eq_left (show AllSite x from trivial)]
  exact total_zero_of_all_zero fun _ _ => ite_eq_right fun t => a t.2.2.2


-- Count the occupied middles forced to have additional exits.
def NextTo (G : Graph V) (r : V) (B : Board V) (b v : V) :=
  Mid G r v ∧ G.adj v b ∧ 1 ≤ B v

theorem branches (tr : TransitiveAt G r) (deg : k+1=width G r)
    (o : Occupied G r B b) :
    k ≤ sites G (Occupied G r B) + sites G (AtGate.Tri G r b B) +
      sites G (Outside G r B) + sites G (NextTo G r B b) := by
  classical
  have j : sites G (N G b) ≤ sites G (fun x => x=r) + sites G (Occupied G r B) +
      sites G (AtGate.Tri G r b B) + sites G (Outside G r B) + sites G (NextTo G r B b) := by
    unfold sites
    simp only [← total_add]
    apply total_le_total; intro x _
    split
    next h =>
      rcases h with e|e
      · subst x; rw [ite_eq_left o]; omega
      by_cases eq : x=r
      · rw [ite_eq_left eq]; omega
      by_cases a : G.adj x r
      · by_cases t : B x=0
        · rw [ite_eq_left (show AtGate.Tri G r b B x from ⟨a,G.symm e,t⟩)]; omega
        rw [ite_eq_left (show Occupied G r B x from ⟨a,by omega⟩)]; omega
      by_cases t : B x=0
      · rw [ite_eq_left (show Outside G r B x from ⟨eq,a,t⟩)]; omega
      rw [ite_eq_left (show NextTo G r B b x from ⟨⟨eq,a,b,G.symm e,o.1⟩,G.symm e,by omega⟩)]
      omega
    next => omega
  rw [regular tr,sites_eq] at j; omega

theorem branch_rate (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ w, Within G w)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B)
    (o : Occupied G r B b) (low : n+sites G (Outside G r B) ≤ 3) :
    ∀ v, NextTo G r B b v → 1+n ≤ sites G (AtGate.common G r v) := by
  intro v a
  have t := alternative h p diam sc o a.2.1 a.2.2
  have l : sites G (AtGate.Tri G r v B) ≤ sites G (fun w => AtGate.common G r v w ∧ w≠b) := by
    apply sites_mono
    intro w m
    exact ⟨⟨m.1,m.2.1⟩,fun e => by subst w; have := o.2; have := m.2.2; omega⟩
  have j := sites_drop (G:=G) (p:=AtGate.common G r v) (a:=b) ⟨o.1,G.symm a.2.1⟩
  omega

end TenPeak
#print axioms TenPeak.repeated
#print axioms TenPeak.branch_rate
