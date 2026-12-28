import MixedLift
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {m t : Nat}
    {C D : Board V}

/-- A threshold independent of the demand vector. -/
def uniform (n Q : Nat) := n * (n * guard n Q + 2*n*Q) + 2

omit [DecidableEq V] in
theorem uniform_size (diam : HasDiam G m)
    (large : uniform G.order (2^m) ≤ t) :
    G.order * guard G.order (2^m) < t ∧ 2*G.order*2^m ≤ t ∧ G.order ≤ t := by
  obtain ⟨x,_,_⟩ := diam.2
  have n : 0 < G.order := List.length_pos_of_mem (G.complete x)
  have a := Nat.le_mul_of_pos_left (G.order * guard G.order (2^m) + 2*G.order*2^m) n
  have b := Nat.le_mul_of_pos_right (2*G.order) (show 0 < 2^m from Nat.one_le_two_pow)
  unfold uniform at large; omega

theorem uniform_pile (h : Connected G) (diam : HasDiam G m)
    (pos : 0 < mass G D) (large : uniform G.order (2^m) ≤ t)
    (size : t*slope h D ≤ mass G C + 1)
    (loss : ¬ CoversDist G C (scale t D)) :
    ∃ x, Prepared h m C D x ∧ bill G (cost h) D x = slope h D := by
  obtain ⟨v,_⟩ := positive_site pos
  have p := Nat.lt_of_lt_of_le pos (Nat.le_trans (mass_le_bill G (cost_pos h) D v) (bill_le h D v))
  let a := G.order * guard G.order (2^m) + 2*G.order*2^m
  have z : G.order * (a * slope h D) < mass G C := by
    have b := Nat.mul_le_mul_right (slope h D) large
    change (G.order*a + 2)*slope h D ≤ t*slope h D at b
    rw [Nat.add_mul,Nat.mul_assoc G.order] at b
    omega
  obtain ⟨x,_,rich⟩ := exists_ge_of_total_gt G.verts C _ z
  have r := Nat.le_mul_of_pos_right a p
  have b := Nat.mul_le_mul_right (slope h D) (show 2*G.order*2^m ≤ a from Nat.le_add_left ..)
  have l := (uniform_size diam large).2.1
  have w : G.order*2^m ≤ 2*G.order*2^m := Nat.mul_le_mul_right _ (by omega)
  have g : 2*G.order*2^m*slope h D ≤ C x := by omega
  refine ⟨x,⟨Nat.le_trans (show G.order * guard G.order (2^m) ≤ a from Nat.le_add_right ..)
    (by omega),fun u q => same_costs h diam size l g q loss⟩,?_⟩
  exact maximal_pile h diam size (Nat.le_trans w l)
    (Nat.le_trans (Nat.mul_le_mul_right _ w) g) loss

theorem uniform_witness (h : Connected G) (diam : HasDiam G m)
    (pos : 0 < mass G D) (large : uniform G.order (2^m) ≤ t) :
    ∃ x C, bill G (cost h) D x = slope h D ∧ mass G C + 1 = piDist G h (scale t D) ∧
      ∀ F : Board V, (∀ v, 0 < F v → 0 < D v) →
        ¬ CoversDist G (addBoard C (single x (bill G (cost h) F x))) (addBoard (scale t D) F) := by
  have big := (uniform_size diam large).1
  obtain ⟨v,_⟩ := positive_site pos
  have p := Nat.lt_of_lt_of_le pos (Nat.le_trans (mass_le_bill G (cost_pos h) D v) (bill_le h D v))
  have sz := (window h D t diam).1
  have q := Nat.mul_pos (show 0 < t by omega) p
  obtain ⟨C,massC,loss⟩ := (piDist_spec G h (scale t D)).2 (by omega)
  obtain ⟨x,g,e⟩ := uniform_pile h diam pos large (C:=C) (by omega) loss
  refine ⟨x,C,e,by omega,fun F f => extend_any h diam g ?_ ?_ loss f⟩
  · intro u w; exact (Nat.pos_of_mul_pos_left w)
  · intro u w; exact Nat.lt_of_lt_of_le big (Nat.le_mul_of_pos_right t w)

theorem uniform_upper (h : Connected G) (D : Board V)
    (large : G.order ≤ t) (k : Nat) :
    piDist G h (scale (t+k) D) ≤ piDist G h (scale t D) + k*slope h D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have l := lower h (scale (t+k) D)
    rw [slope_scale] at l
    have a := add_large h (scale (t+k) D) D ih (Nat.le_trans
      (Nat.mul_le_mul_right _ (show G.order ≤ t+k by omega)) (Nat.le_trans l ih))
    rw [←Nat.add_assoc,add_scales D (t+k),show scale 1 D = D from funext fun i => Nat.one_mul _,
      Nat.succ_mul,←Nat.add_assoc]
    exact a

/-- Every positive demand pattern on G has the same sufficient onset. -/
theorem uniform_ray (h : Connected G) (diam : HasDiam G m)
    (pos : 0 < mass G D) (large : uniform G.order (2^m) ≤ t) (k : Nat) :
    piDist G h (scale (t+k) D) = piDist G h (scale t D) + k*slope h D := by
  obtain ⟨x,C,e,z,f⟩ := uniform_witness h diam pos large
  have a := piDist_gt_of_fail G h _ (f (scale k D) (fun u p => Nat.pos_of_mul_pos_left p))
  rw [mass_add,mass_single,scale_bill,e,←add_scales] at a
  exact Nat.le_antisymm (uniform_upper h D (uniform_size diam large).2.2 k) (by omega)

end Prepub.Demand
