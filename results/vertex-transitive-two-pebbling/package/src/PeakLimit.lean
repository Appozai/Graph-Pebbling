import PeakRepeat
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


theorem min_occupied (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (occ : 1 ≤ sites G (Occupied G r B)) :
    ∃ b, Occupied G r B b ∧ 3 ≤ sites G (AtGate.Tri G r b B) ∧
      6 + 2*(sites G (AtGate.Tri G r b B)*sites G (Occupied G r B)) ≤ orderedTriangles G r := by
  obtain ⟨x,t⟩ := sites_some occ
  obtain ⟨b,o,low⟩ := TenAtoms.least (Occupied G r B) (fun v => sites G (AtGate.Tri G r v B)) x t
  obtain ⟨many,each⟩ := AtGate.crowded (n:=0) h p diam sc
  let A := fun b => G.adj b r ∧ B b=0 ∧ 2 ≤ sites G (AtGate.Tri G r b B)
  have base := edge_charge (G:=G) (r:=r) (B:=B) (A:=A) (C:=fun v => B v=0) (k:=2)
    (fun _ a => a.1) (fun _ a => a.2.1) (fun _ a => a.2.2)
  have cross := edge_charge (G:=G) (r:=r) (B:=B) (A:=Occupied G r B)
    (C:=fun v => ¬ B v=0) (fun _ a => a.1) (fun _ a => Nat.ne_of_gt a.2) low
  exact ⟨b,o,each b o.1 o.2,Nat.le_trans (Nat.add_le_add (Nat.le_trans
    (Nat.mul_le_mul_left 2 many) base) (Nat.mul_le_mul_left _ cross)) (edge_split G r (fun v => B v=0))⟩

theorem selected_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (no : ¬ HasGlobal2PP G c) :
    width G r = 10 ∧ piK G c 1 = G.order ∧ ∃ B, Packed G B ∧
      2*G.order + 1 ≤ mass G B + supportSize G B ∧ ¬ Delivers G B r 2 ∧
      Test G c r B 1 ∧ Limits G r B 9 0 ∧ AtGate.Expensive G r B := by
  obtain ⟨e,conn,eq⟩ := nine_residue c tr d deg no
  obtain ⟨B,p,sc,bad,u,l⟩ := obstruction c tr d conn deg (by omega) no
  have := piRooted_le_piK G c r 1
  have := support_zero_sum G B
  have := l.holes
  refine ⟨e,eq,B,p,by omega,bad,u,by simpa [eq] using l,?_⟩
  intro W le sol
  have := cheap_forbidden c bad W le sol
  omega

theorem fifty_two (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (no : ¬ HasGlobal2PP G c) :
    sites G (Mid G r) ≤ 52 := by
  obtain ⟨width,_,B,p,sc,_,_,l,h⟩ := selected_nine c tr d deg no
  have eq : 9+1=TenAtoms.width G r := width.symm
  have diam := all_centers tr d
  obtain ⟨b,o,three,floor⟩ := min_occupied h p diam sc l.occupied
  have loc := l.location
  have holes := l.holes
  have lo := l.occupied
  have j := branches tr eq o
  have m := middle tr eq
  have ub := l.floor
  by_cases one : sites G (Occupied G r B)=1
  · have k := branch_rate (n:=2) h p diam sc o (by omega)
    have := repeated tr eq (fun _ t => t.1) k
    rw [one,Nat.mul_one] at floor
    omega
  by_cases two : sites G (Occupied G r B)=2
  · have k := branch_rate (n:=1) h p diam sc o (by omega)
    have := repeated tr eq (fun _ t => t.1) k
    rw [two] at floor
    omega
  omega

-- All possible vertex-transitive failures of diameter at most three.
theorem order_bound (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (no : ¬ HasGlobal2PP G c) : G.order ≤ 478 := by
  have cap : width G r ≤ 10 := Nat.le_of_not_lt fun l => no (degree_ten c tr d l)
  have lo : 1 ≤ width G r := by
    have := sites_drop (G:=G) (p:=N G r) (a:=r) (.inl rfl)
    change 1 ≤ sites G (N G r); omega
  let k := width G r - 1
  have deg : k+1=width G r := by unfold k; omega
  have out := outer_count tr deg d
  have sum := layer_sum G r
  by_cases t : 10 ≤ width G r
  · have := fifty_two c tr d t no
    have e : k=9 := by omega
    rw [e] at out
    omega
  have a := middle tr deg
  have j : k ≤ 8 := by omega
  have bd := Nat.mul_le_mul (show k-1 ≤ 7 by omega) j
  have ub := Nat.mul_le_mul_right (sites G (Mid G r)) (show k-1 ≤ 7 by omega)
  omega

theorem large (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (order : 479 ≤ G.order) : HasGlobal2PP G c :=
  Classical.byContradiction fun no => Nat.not_le_of_lt order (order_bound c tr d no)

def ThinMiddle (G : Graph V) (r b v : V) :=
  Mid G r v ∧ G.adj v b ∧ sites G (AtGate.common G r v) ≤ 2

-- Below nine incident triangles, the sole occupied gate can have at
-- most one adjacent middle with only one or two exits.
theorem few_thin (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (no : ¬ HasGlobal2PP G c) (few : orderedTriangles G r < 18) :
    ∃ b, G.adj b r ∧ 3 ≤ sites G (AtGate.common G r b) ∧
      sites G (ThinMiddle G r b) ≤ 1 := by
  obtain ⟨width,_,B,p,sc,_,_,l,h⟩ := selected_nine c tr d deg no
  have := l.location
  have := l.holes
  have := l.floor
  have := l.outside
  obtain ⟨b,o,t⟩ := l.peak
  have out : sites G (Outside G r B) ≤ 1 := by omega
  have j := branch_rate (n:=2) h p (all_centers tr d) sc o (by omega)
  refine ⟨b,o.1,t,Nat.le_trans ?_ out⟩
  apply sites_mono
  intro v u
  refine ⟨u.1.1,u.1.2.1,?_⟩
  apply Nat.eq_zero_of_not_pos; intro pos
  have := j v ⟨u.1,u.2.1,pos⟩
  have := u.2.2
  omega

theorem local_case (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (few : orderedTriangles G r < 18)
    (graph : ∀ b, G.adj b r → 3 ≤ sites G (AtGate.common G r b) →
      2 ≤ sites G (ThinMiddle G r b)) : HasGlobal2PP G c := by
  apply Classical.byContradiction; intro no
  obtain ⟨b,e,t,u⟩ := few_thin c tr d deg no few
  have := graph b e t; omega

end TenPeak
#check TenPeak.order_bound
#check TenPeak.local_case
#print axioms TenPeak.min_occupied
#print axioms TenPeak.selected_nine
#print axioms TenPeak.fifty_two
#print axioms TenPeak.order_bound
#print axioms TenPeak.large
#print axioms TenPeak.local_case
