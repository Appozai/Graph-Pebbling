import MixedTail
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {m t : Nat} {D E : Board V}

noncomputable def correction (h : Connected G) (D : Board V) (t : Nat) :=
  piDist G h (scale t D) - t*slope h D

/-- One maximizing site carries the entire correction to every other
    direction of the same support on which it is still maximal. -/
theorem supporting_site (h : Connected G) (diam : HasDiam G m)
    (pos : 0 < mass G D) (large : uniform G.order (2^m) ≤ t) :
    ∃ x, bill G (cost h) D x = slope h D ∧
    ∀ E : Board V, (∀ i, 0 < D i ↔ 0 < E i) →
      bill G (cost h) E x = slope h E → correction h D t ≤ correction h E t := by
  obtain ⟨x,C,e,z,f⟩ := uniform_witness h diam pos large
  refine ⟨x,e,fun E same top => ?_⟩
  let k := mass G (scale t D)
  let B := scale (t+k) E
  let F := minus B (scale t D)
  have sub : leBoard (scale t D) B := by
    intro i
    by_cases d : 0 < D i
    · have l : scale t D i ≤ k := le_total_of_mem (G.complete i)
      exact Nat.le_trans (Nat.le_trans l (Nat.le_add_left k t))
        (Nat.le_mul_of_pos_right _ ((same i).mp d))
    simp [scale,Nat.eq_zero_of_not_pos d]
  have eq : addBoard (scale t D) F = B := by
    funext i; have := sub i; unfold F addBoard minus; omega
  have fs (i : V) (p : 0 < F i) : 0 < D i := by
    apply (same i).mpr
    have g : 0 < B i := Nat.lt_of_lt_of_le p (Nat.sub_le ..)
    exact Nat.pos_of_mul_pos_left g
  have bad := piDist_gt_of_fail G h _ (f F fs)
  rw [eq,mass_add,mass_single] at bad
  have b := congrArg (fun A => bill G (cost h) A x) eq
  change bill G (cost h) (addBoard (scale t D) F) x =
    bill G (cost h) (scale (t+k) E) x at b
  rw [bill_sum,scale_bill,scale_bill,e,top,Nat.add_mul] at b
  have u : piDist G h B ≤ piDist G h (scale t E) + k*slope h E :=
    uniform_upper h E (uniform_size diam large).2.2 k
  unfold correction; omega

/-- Beyond the common threshold, the correction term is determined by
    the support and the set of maximizing source vertices alone. -/
theorem correction_eq (h : Connected G) (diam : HasDiam G m)
    (pos : 0 < mass G D) (large : uniform G.order (2^m) ≤ t)
    (same : ∀ i, 0 < D i ↔ 0 < E i)
    (top : ∀ i, bill G (cost h) D i = slope h D ↔ bill G (cost h) E i = slope h E) :
    correction h D t = correction h E t := by
  obtain ⟨v,q⟩ := positive_site pos
  have p : 0 < mass G E := Nat.lt_of_lt_of_le ((same v).mp q) (le_total_of_mem (G.complete v))
  obtain ⟨x,b,f⟩ := supporting_site h diam pos large
  obtain ⟨y,c,g⟩ := supporting_site h diam p large
  exact Nat.le_antisymm (f E same ((top x).mp b)) (g D (fun i => (same i).symm) ((top y).mpr c))

end Prepub.Demand
