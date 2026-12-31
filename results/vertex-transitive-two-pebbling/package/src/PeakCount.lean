import PeakBoundary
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

def Outside (G : Graph V) (r : V) (B : Board V) (v : V) := v ≠ r ∧ ¬ G.adj v r ∧ B v=0
def Occupied (G : Graph V) (r : V) (B : Board V) (v : V) := G.adj v r ∧ 0 < B v

theorem positions (root : B r=0) :
    width G r + sites G (Outside G r B) = zeroCount G B + sites G (Occupied G r B) := by
  classical
  have z : sites G (fun v => B v=0) = zeroCount G B := by
    unfold zeroCount sites
    rw [filter_len_eq_total_prop]
    apply total_congr; intro v _
    by_cases h : B v = 0 <;> simp [h]
  rw [← z]
  unfold width sites
  rw [← total_add,← total_add]
  apply total_congr
  intro v _
  by_cases e : v=r
  · subst v; simp [Outside,Occupied,root]
  by_cases f : G.adj v r
  · have := G.symm f
    by_cases b : B v=0 <;> simp [Outside,Occupied,this,f,b,e] <;> omega
  have n : ¬ G.adj r v := fun q => f (G.symm q)
  simp [Outside,Occupied,e,f,n]

-- Ordered edges inside the root neighborhood, restricted at the first
-- and second endpoint to the given sets A and C.
open Classical in
noncomputable def countEdges (G : Graph V) (r : V) (A C : V → Prop) :=
  total G.verts fun x => if A x then sites G (fun y => C y ∧ G.adj y x ∧ G.adj y r ∧ G.adj x r) else 0

theorem swap_count (G : Graph V) (r : V) (A C : V → Prop) :
    countEdges G r A C = countEdges G r C A := by
  classical
  have f (A C : V → Prop) : countEdges G r A C =
      total G.verts (fun x => total G.verts (fun y =>
        if A x ∧ C y ∧ G.adj y x ∧ G.adj y r ∧ G.adj x r then 1 else 0)) := by
    apply total_congr
    intro x _
    by_cases a : A x
    · simp [sites,a]
      apply total_congr; intro y _
      by_cases k : C y ∧ G.adj y x ∧ G.adj y r ∧ G.adj x r <;> first | rw [ite_eq_left k,ite_eq_left k] | rw [ite_eq_right k,ite_eq_right k]
    rw [ite_eq_right a]
    exact (total_zero_of_all_zero fun _ _ => ite_eq_right fun p => a p.1).symm
  rw [f,f,Seven.total_swap]
  apply total_congr
  intro x _
  apply total_congr
  intro y _
  have eq : G.adj x y ↔ G.adj y x := ⟨fun h => G.symm h,fun h => G.symm h⟩
  simp only [eq,and_comm,and_left_comm,and_assoc]

def AllSite (_ : V) := True
noncomputable def orderedTriangles (G : Graph V) (r : V) := countEdges G r AllSite AllSite

theorem edge_split (G : Graph V) (r : V) (A : V → Prop) :
    countEdges G r A A + 2*countEdges G r (fun x => ¬ A x) A ≤ orderedTriangles G r := by
  classical
  let D := fun x => ¬ A x
  rw [Nat.two_mul,← Nat.add_assoc,swap_count G r (fun x => ¬ A x) A]
  rw [show countEdges G r A A + countEdges G r A (fun x => ¬ A x) + countEdges G r A (fun x => ¬ A x) = countEdges G r A A + countEdges G r A D + countEdges G r D A by rw [swap_count G r D A]]
  unfold orderedTriangles countEdges
  rw [← total_add,← total_add]
  apply total_le_total
  intro x _
  by_cases a : A x
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_right (show ¬ D x from fun t => t a),Nat.add_zero,
      ite_eq_left (show AllSite x from trivial)]
    rw [sites_apart (fun y i j => j.1 i.1)]
    apply sites_mono
    rintro y (b|b) <;> exact ⟨trivial,b.2⟩
  rw [ite_eq_right a,ite_eq_right a,ite_eq_left (show D x from a),
      ite_eq_left (show AllSite x from trivial),Nat.zero_add]
  exact sites_mono fun _ b => ⟨trivial,b.2⟩

theorem edge_charge (near : ∀ v, A v → G.adj v r)
    (sub : ∀ v, A v → C v)
    (charge : ∀ v, A v → k ≤ sites G (AtGate.Tri G r v B)) :
    k * sites G A ≤ countEdges G r C (fun x => B x=0) := by
  classical
  unfold countEdges sites
  rw [← total_scale_left]
  apply total_le_total
  intro v _
  by_cases a : A v
  · rw [ite_eq_left a,ite_eq_left (sub v a),Nat.mul_one]
    refine Nat.le_trans (charge v a) ?_
    apply sites_mono; intro x t
    exact ⟨t.2.2,t.2.1,t.1,near v a⟩
  rw [ite_eq_right a,Nat.mul_zero]; omega

theorem triangle_floor (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1+n ≤ mass G B + supportSize G B) :
    (2+n)*(3+n) + 2*((3+n)*sites G (Occupied G r B)) ≤ orderedTriangles G r := by
  obtain ⟨many,each⟩ := AtGate.crowded h p diam sc
  let A := fun b => G.adj b r ∧ B b=0 ∧ 2+n ≤ sites G (AtGate.Tri G r b B)
  have base := edge_charge (G:=G) (r:=r) (B:=B) (A:=A) (C:=fun v => B v=0) (k:=2+n)
    (fun _ a => a.1) (fun _ a => a.2.1) (fun _ a => a.2.2)
  have cross := edge_charge (G:=G) (r:=r) (B:=B) (A:=Occupied G r B)
    (C:=fun v => ¬ B v=0) (k:=3+n) (fun _ a => a.1) (fun _ a => Nat.ne_of_gt a.2)
    (fun v a => each v a.1 a.2)
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ many) base)
    (Nat.mul_le_mul_left _ cross)) (edge_split G r (fun v => B v=0))

end TenPeak
#print axioms TenPeak.positions
#print axioms TenPeak.triangle_floor
