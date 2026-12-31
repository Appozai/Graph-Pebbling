import PeakCount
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


-- The two arguments meet at exactly the unit-deficit threshold.
theorem beyond (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (high : 9 ≤ k + (piK G c 1 - G.order))
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (p : Packed G B) :
    1 ≤ sites G (Outside G r B) := by
  have := (ordinary_holes c conn sc bad).1
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  have ex : ∃ v, v≠r ∧ ¬ G.adj v r ∧ B v=0 := by
    by_cases a : zeroCount G B ≤ k
    · exact missing_beyond c tr d conn a sc bad p (by omega)
    exact outside_empty c tr d sc bad p (by omega)
  obtain ⟨v,e⟩ := ex
  have := sites_drop (G:=G) (p:=Outside G r B) (a:=v) e
  omega

structure Limits (G : Graph V) (r : V) (B : Board V) (k n : Nat) : Prop where
  outside : 1 ≤ sites G (Outside G r B)
  occupied : 1 ≤ sites G (Occupied G r B)
  location : width G r + sites G (Outside G r B) = zeroCount G B + sites G (Occupied G r B)
  holes : k ≤ zeroCount G B ∧ zeroCount G B ≤ k+1
  peak : ∃ b, Occupied G r B b ∧ 3+n ≤ sites G (AtGate.common G r b)
  many : 3+n + sites G (Occupied G r B) ≤
    sites G (fun b => G.adj b r ∧ 2+n ≤ sites G (AtGate.common G r b))
  floor : (2+n)*(3+n) + 2*((3+n)*sites G (Occupied G r B)) ≤ orderedTriangles G r

theorem unit_limits (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (deg : k+1 ≤ width G r) (high : 9 ≤ k + (piK G c 1 - G.order))
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (p : Packed G B) :
    Limits G r B k (2*(piK G c 1 - G.order)) := by
  let n := 2*(piK G c 1 - G.order)
  have out := beyond c tr d conn high sc bad p
  have pos := positions (G:=G) (root_empty c sc bad)
  have lo := (ordinary_holes c conn sc bad).1
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  obtain ⟨_,_,stock⟩ := at_nine c (all_centers tr d) conn high sc bad p
  have occ : 1 ≤ sites G (Occupied G r B) := by omega
  have h : AtGate.Expensive G r B := fun W l w => by have := cheap_forbidden c bad W l w; omega
  have bound : 2*G.order+1+n ≤ mass G B + supportSize G B := by unfold n; omega
  obtain ⟨m,t⟩ := AtGate.crowded h p (all_centers tr d) bound
  have lift (b : V) : sites G (AtGate.Tri G r b B) ≤ sites G (AtGate.common G r b) :=
    sites_mono fun _ g => ⟨g.1,g.2.1⟩
  refine ⟨out,occ,pos,⟨lo,by omega⟩,?_,?_,triangle_floor h p (all_centers tr d) bound⟩
  · obtain ⟨b,e⟩ := sites_some occ
    exact ⟨b,e,Nat.le_trans (t b e.1 e.2) (lift b)⟩
  refine Nat.le_trans (Nat.add_le_add m (Nat.le_refl _)) ?_
  rw [sites_apart (fun _ e f => by have := e.2.1; have := f.2; omega)]
  apply sites_mono
  rintro b (a|a)
  · exact ⟨a.1,Nat.le_trans a.2.2 (lift b)⟩
  have := Nat.le_trans (t b a.1 a.2) (lift b)
  exact ⟨a.1,by omega⟩

theorem obstruction (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (deg : k+1 ≤ width G r) (high : 9 ≤ k + (piK G c 1 - G.order))
    (no : ¬ HasGlobal2PP G c) :
    ∃ B, Packed G B ∧ 2*piK G c 1 + 1 ≤ mass G B + supportSize G B ∧
      ¬ Delivers G B r 2 ∧ Test G c r B 1 ∧ Limits G r B k (2*(piK G c 1 - G.order)) := by
  apply Classical.byContradiction; intro none
  apply no
  apply (one_root_iff c r tr).mpr
  intro B sc
  apply Classical.byContradiction; intro bad
  obtain ⟨C,t,f,p⟩ := minimal_failure c sc bad
  exact none ⟨C,p,t,f,(at_nine c (all_centers tr d) conn high t f p).1,
    unit_limits c tr d conn deg high t f p⟩

-- The lower bound only uses the graph. An upper bound on triangle
-- incidence therefore suffices without checking boards.
theorem low_triangles (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (deg : k+1 ≤ width G r) (high : 9 ≤ k + (piK G c 1 - G.order))
    (nval : n = 2*(piK G c 1 - G.order))
    (low : orderedTriangles G r < (4+n)*(3+n) ∨
      (∀ b, G.adj b r → sites G (AtGate.common G r b) ≤ 2+n) ∨
      sites G (fun b => G.adj b r ∧ 2+n ≤ sites G (AtGate.common G r b)) ≤ 3+n) :
    HasGlobal2PP G c := by
  apply Classical.byContradiction; intro no
  obtain ⟨B,_,_,_,_,l⟩ := obstruction c tr d conn deg high no
  rw [←nval] at l
  have := l.occupied
  rcases low with a|a|a
  · have b := l.floor
    have q := Nat.mul_le_mul_left (3+n) this
    rw [Nat.mul_one] at q
    rw [show 4+n=2+n+2 by omega,Nat.add_mul] at a; omega
  · obtain ⟨b,e,t⟩ := l.peak
    have := a b e.1; omega
  have := l.many; omega

theorem degree_nine_cases (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r)
    (low : orderedTriangles G r < 12 ∨
       (∀ b, G.adj b r → sites G (AtGate.common G r b) ≤ 2) ∨
       sites G (fun b => G.adj b r ∧ 2 ≤ sites G (AtGate.common G r b)) ≤ 3) :
    HasGlobal2PP G c := by
  apply Classical.byContradiction; intro no
  obtain ⟨_,conn,eq⟩ := nine_residue c tr d deg no
  exact no (low_triangles (n:=0) c tr d conn deg (by omega) (by omega) low)

end TenPeak
#print axioms TenPeak.beyond
#print axioms TenPeak.unit_limits
#print axioms TenPeak.obstruction
#print axioms TenPeak.low_triangles
#print axioms TenPeak.degree_nine_cases
