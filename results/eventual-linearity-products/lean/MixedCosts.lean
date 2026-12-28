import MixedExchange
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {x y z : V}
    {k m t : Nat} {C D U : Board V}

omit [DecidableEq V] in
theorem scaled_sum (A B : Board V) (k : Nat) :
    scale k (addBoard A B) = addBoard (scale k A) (scale k B) := by
  funext i; simp [scale,addBoard,Nat.mul_add]

omit [DecidableEq V] in
theorem add_scales (B : Board V) (k t : Nat) :
    scale (k+t) B = addBoard (scale k B) (scale t B) := by
  funext i; simp [scale,addBoard,Nat.add_mul]

theorem scaled_single (y : V) (k : Nat) :
    scale k (single y 1) = single y k := by
  funext i; by_cases e : i=y <;> simp [scale,single,e]

/-- A joint saving of n diameter-price blocks on any initial segment
    pays all rounding costs on the complementary segment. -/
theorem escape (h : Connected G) (diam : HasDiam G m)
    (size : t*slope h D ≤ mass G C + 1)
    (r : k ≤ t) (sub : leBoard U C)
    (cheap : mass G U + G.order*2^m ≤ k*slope h D)
    (win : CoversDist G U (scale k D))
    (loss : ¬ CoversDist G C (scale t D)) : False := by
  have n : 0 < G.order := by obtain ⟨x,_,_⟩ := diam.2; exact List.length_pos_of_mem (G.complete x)
  have w := (window h D (t-k) diam).2
  have s := minus_mass G sub
  have a : (t-k)*slope h D + k*slope h D = t*slope h D := by
    rw [←Nat.add_mul,Nat.sub_add_cancel r]
  rw [Nat.mul_sub,Nat.mul_one] at w
  have p := Nat.le_mul_of_pos_right G.order (show 0 < 2^m from Nat.one_le_two_pow)
  have b := (piDist_spec G h (scale (t-k) D)).1 (minus C U) (by omega)
  have solved := coversDist_add G b win
  rw [subtract sub,←add_scales,Nat.sub_add_cancel r] at solved
  exact loss solved

theorem maximal_pile (h : Connected G) (diam : HasDiam G m)
    (size : t*slope h D ≤ mass G C + 1)
    (long : G.order*2^m ≤ t) (rich : G.order*2^m*slope h D ≤ C x)
    (loss : ¬ CoversDist G C (scale t D)) :
    bill G (cost h) D x = slope h D := by
  apply Nat.le_antisymm (bill_le h D x)
  apply Nat.le_of_not_gt
  intro bad
  let k := G.order*2^m
  let a := k*bill G (cost h) D x
  have save : a + k ≤ k*slope h D := by
    unfold a; rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ bad
  have sub : leBoard (single x a) C := by
    intro v; by_cases e : v=x
    · subst v; simp [single]; change k*slope h D ≤ C x at rich; omega
    simp [single,e]
  apply escape h diam size long sub (by rw [mass_single]; exact save) _ loss
  apply from_pile h _ x
  rw [scale_bill]; simp [single,a,k]

/-- Any strictly cheaper route from a second large site would save
    at least half of the corresponding bill on those units. -/
theorem no_discount (h : Connected G) (diam : HasDiam G m)
    (size : t*slope h D ≤ mass G C + 1)
    (long : 2*G.order*2^m ≤ t) (rich : 2*G.order*2^m*slope h D ≤ C x)
    (other : G.order*2^m ≤ C z) (pos : 0 < D y)
    (loss : ¬ CoversDist G C (scale t D)) :
    cost h x y ≤ cost h z y := by
  apply Nat.le_of_not_gt
  intro bad
  have ne : x ≠ z := fun e => by subst z; omega
  have dlt : d h z y < d h x y := by
    apply Nat.lt_of_not_ge; intro le
    exact Nat.not_le_of_gt bad (Nat.pow_le_pow_right (by decide) le)
  have disc : 2*cost h z y ≤ cost h x y := by
    have w := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide)
      (show d h z y+1 ≤ d h x y from dlt)
    rw [Nat.pow_succ,Nat.mul_comm] at w; exact w
  obtain ⟨b,_,eq⟩ := block_size h diam x y
  let a := 2*G.order*b
  have ab : b ≤ 2^m := by
    have l := Nat.le_mul_of_pos_right b (cost_pos h x y); omega
  have ac : a ≤ 2*G.order*2^m := Nat.mul_le_mul_left _ ab
  have ax : a*cost h x y = 2*(G.order*2^m) := by
    unfold a; rw [Nat.mul_assoc (2*G.order),eq,Nat.mul_assoc]
  have az : a*cost h z y ≤ G.order*2^m := by
    have r := Nat.mul_le_mul_left a disc
    rw [Nat.mul_left_comm,ax] at r; omega
  obtain ⟨R,e,_,_⟩ := take_pile G (B:=D) (x:=y) (a:=1) pos
  let u := a*bill G (cost h) R x
  have rest : u + 2*(G.order*2^m) ≤ a*slope h D := by
    have l := Nat.mul_le_mul_left a (bill_le h D x)
    conv at l => lhs; arg 2; rw [e,bill_add_one]
    rw [Nat.mul_add,ax] at l; exact l
  have l := Nat.mul_le_mul_right (slope h D) ac
  have sub : leBoard (addBoard (single x u) (single z (a*cost h z y))) C := by
    intro v; by_cases f : v=x
    · subst v; simp [addBoard,single,ne]; omega
    by_cases g : v=z
    · subst v; simp [addBoard,single,f]; omega
    simp [addBoard,single,f,g]
  apply escape h diam size (Nat.le_trans ac long) sub
    (by rw [mass_add,mass_single,mass_single]; omega) _ loss
  rw [e,scaled_sum,scaled_single]
  exact coversDist_add G (from_pile h _ x _ (by rw [scale_bill]; simp [single,u]))
    (from_pile h _ z _ (by rw [single_bill]; simp [single]))

theorem same_costs (h : Connected G) (diam : HasDiam G m)
    (size : t*slope h D ≤ mass G C + 1)
    (long : 2*G.order*2^m ≤ t) (rich : 2*G.order*2^m*slope h D ≤ C x)
    (other : G.order*2^m ≤ C z)
    (loss : ¬ CoversDist G C (scale t D)) :
    ∀ y, 0 < D y → cost h z y = cost h x y := by
  have b : G.order*2^m ≤ 2*G.order*2^m := Nat.mul_le_mul_right _ (by omega)
  have maxed := maximal_pile h diam size (Nat.le_trans b long)
    (Nat.le_trans (Nat.mul_le_mul_right _ b) rich) loss
  have f (u : V) (p : 0 < D u) := no_discount h diam size long rich other p loss
  intro y pos
  apply Nat.le_antisymm _ (f y pos)
  apply Nat.le_of_not_gt; intro bad
  obtain ⟨R,e,s,_⟩ := take_pile G (B:=D) (x:=y) (a:=1) pos
  have l : bill G (cost h) R x ≤ bill G (cost h) R z := by
    apply mass_mono; intro u
    by_cases p : 0 < R u
    · exact Nat.mul_le_mul_left _ (f u (Nat.lt_of_lt_of_le p (s u)))
    simp [Nat.eq_zero_of_not_pos p]
  have w : bill G (cost h) D z ≤ bill G (cost h) D x := by
    rw [maxed]; exact bill_le h D z
  rw [e,bill_add_one,bill_add_one] at w
  omega
end Prepub.Demand
