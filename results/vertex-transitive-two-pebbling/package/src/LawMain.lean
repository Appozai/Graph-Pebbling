import Law
/- Consequences of the averaging law, for every connected vertex-transitive graph. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym
namespace Law
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {B : Board V}

/-- A board that cannot put `k` on `r` puts less than `k * 2^distance` on any vertex. -/
theorem capped (c : Connected G) {k : Nat} (bad : ¬ Delivers G B r k) (v : V) (t : Nat) (h : Delivers G B v t) :
    t + 1 ≤ k * 2 ^ dst c r v := by
  obtain ⟨E, a, u⟩ := h
  apply Nat.le_of_not_lt; intro big
  obtain ⟨F, b, f⟩ := delivers_of_walkLen G (k := k) (B := E)
    (GraphPebbling.Core.walkLen_symm (Prepub.Demand.metric c r v).1) (show k * 2 ^ dst c r v ≤ E v by omega)
  exact bad ⟨F, reach_trans a b, f⟩

theorem light (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) {k : Nat}
    (bad : ¬ Delivers G B r k) :
    shade c D r * mass G B + 2 * (G.order * 2 ^ D) ≤ k * (2 ^ D * reach c r) + G.order * shade c D r := by
  have := spread c tr le (fun v => k * 2 ^ dst c r v) (capped c bad)
  rw [total_scale_left] at this
  rwa [show k * (2 ^ D * reach c r) = 2 ^ D * (k * total G.verts fun v => 2 ^ dst c r v) by unfold reach; ac_rfl]

theorem order_pos (G : Graph V) (r : V) : 0 < G.order := List.length_pos_of_mem (G.complete r)

theorem shade_pos (c : Connected G) (D : Nat) (r : V) : 0 < shade c D r :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (le_total_of_mem (f := fun u => 2 ^ (D - dst c r u)) (G.complete r))

/-- The far weight is at most `4^D` times the near weight. -/
theorem reach_le (c : Connected G) (le : ∀ x y, dst c x y ≤ D) (r : V) : reach c r ≤ 2 ^ D * shade c D r := by
  unfold reach shade; rw [← total_scale_left]
  refine total_le_total fun u _ => ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := le r u; omega)

/-- **Price law.** Any `X` past this line is an upper bound for the price. -/
theorem price_law (c : Connected G) (tr : ∀ r, TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (r : V) {X : Nat}
    (h : 2 ^ D * reach c r + G.order * shade c D r < shade c D r * X + 2 * (G.order * 2 ^ D)) : piK G c 1 ≤ X := by
  refine piK_le_of_upper G c 1 fun t B m => ?_
  apply Classical.byContradiction; intro bad
  have a := light c (tr t) le bad
  have b : shade c D t = shade c D r := same c (tr r) (fun k => 2 ^ (D - k)) t
  have e : reach c t = reach c r := same c (tr r) (fun k => 2 ^ k) t
  rw [b, e] at a
  have := Nat.mul_le_mul_left (shade c D r) m
  omega

/-- **The price of every vertex-transitive graph lies between its order and its order plus `4^D`.** -/
theorem price_window (c : Connected G) (tr : ∀ r, TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (r : V) :
    G.order ≤ piK G c 1 ∧ piK G c 1 ≤ G.order + 4 ^ D := by
  refine ⟨Chain.order_le G c r, price_law c tr le r ?_⟩
  have a := Nat.mul_le_mul_left (2 ^ D) (reach_le c le r)
  have e : 2 ^ D * (2 ^ D * shade c D r) = shade c D r * 4 ^ D := by
    rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]; ac_rfl
  have p : 0 < G.order * 2 ^ D := Nat.mul_pos (order_pos G r) (Nat.pow_pos (by decide))
  rw [Nat.mul_add, Nat.mul_comm (shade c D r) G.order]; omega

/-- **Loss law.** What a losing threshold board must satisfy, with its empty sites and the price excess. -/
theorem loss_law (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    shade c D r * (2 * piK G c 1 + 1 + zeroCount G B) + 2 * (G.order * 2 ^ D) ≤
      2 * (2 ^ D * reach c r) + 2 * (G.order * shade c D r) := by
  have a := light c tr le bad
  have s := support_zero_sum G B
  have := Nat.mul_le_mul_left (shade c D r) (show 2 * piK G c 1 + 1 + zeroCount G B ≤ mass G B + G.order by omega)
  rw [Nat.mul_add (shade c D r) (mass G B), Nat.mul_comm (shade c D r) G.order] at this
  omega

/-- **A losing board has fewer than `2 * 4^D` empty sites, whatever the order and the degree.** -/
theorem few_holes (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    zeroCount G B + 2 * (piK G c 1 - G.order) + 1 < 2 * 4 ^ D := by
  have a := loss_law c tr le sc bad
  have b := Nat.mul_le_mul_left (2 ^ D) (reach_le c le r)
  have e : 2 ^ D * (2 ^ D * shade c D r) = shade c D r * 4 ^ D := by
    rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]; ac_rfl
  have p : 0 < G.order * 2 ^ D := Nat.mul_pos (order_pos G r) (Nat.pow_pos (by decide))
  have o := Chain.order_le G c r
  have f : shade c D r * (2 * piK G c 1 + 1 + zeroCount G B) < shade c D r * (2 * 4 ^ D + 2 * G.order) := by
    rw [Nat.mul_add _ (2 * 4 ^ D), Nat.mul_left_comm _ 2 (4 ^ D), Nat.mul_left_comm _ 2 G.order,
      Nat.mul_comm (shade c D r) G.order]
    omega
  have := Nat.lt_of_mul_lt_mul_left f
  omega

/-- `R` bounds the quotient of far weight and near weight. -/
def Ratio (c : Connected G) (D : Nat) (r : V) (R : Nat) : Prop := 2 ^ D * reach c r ≤ R * shade c D r

/-- **Closure by ratio.** Connectivity plus twice the price excess at least `2R - 1` forces two-pebbling. -/
theorem by_ratio (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) {R k : Nat}
    (ra : Ratio c D r R) (conn : IsKConnected G k) (big : 2 * R ≤ k + 2 * (piK G c 1 - G.order) + 1) :
    HasGlobal2PP G c := by
  refine (one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => ?_
  have a := loss_law c tr le sc bad
  have z := (TenNext.ordinary_holes c conn sc bad).1
  have o := Chain.order_le G c r
  have p : 0 < G.order * 2 ^ D := Nat.mul_pos (order_pos G r) (Nat.pow_pos (by decide))
  unfold Ratio at ra
  have := Nat.mul_le_mul_left (shade c D r) (show 2 * R + 2 * G.order ≤ 2 * piK G c 1 + 1 + zeroCount G B by omega)
  rw [Nat.mul_add, Nat.mul_left_comm _ 2 R, Nat.mul_left_comm _ 2 G.order, Nat.mul_comm (shade c D r) R,
    Nat.mul_comm (shade c D r) G.order] at this
  omega

/-- The same with the degree in place of connectivity. `width` is the degree plus one. -/
theorem by_width (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) {R : Nat} (R1 : 2 ≤ R)
    (ra : Ratio c D r R) (deg : 6 * R ≤ 2 * TenAtoms.width G r + 5) : HasGlobal2PP G c := by
  have w := TenNext.width_le_order G r
  exact by_ratio c tr le ra (TenAtoms.connected_of_width c tr (k := 2 * R - 1) (by omega) (by omega)) (by omega)

theorem ratio_four (c : Connected G) (le : ∀ x y, dst c x y ≤ D) (r : V) : Ratio c D r (4 ^ D) := by
  have a := Nat.mul_le_mul_left (2 ^ D) (reach_le c le r)
  unfold Ratio
  rwa [show 4 ^ D * shade c D r = 2 ^ D * (2 ^ D * shade c D r) by
    rw [show 4 = 2 * 2 from rfl, Nat.mul_pow, Nat.mul_assoc]]

/-- **Every diameter: degree at least `3 * 4^D - 3` forces two-pebbling.** Half of the earlier bound. -/
theorem degree (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (deg : 3 * 4 ^ D ≤ TenAtoms.width G r + 2) : HasGlobal2PP G c :=
  by_width c tr le (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 4) D1)) (ratio_four c le r) (by omega)
end Law
#print axioms Law.price_window
#print axioms Law.few_holes
#print axioms Law.by_ratio
#print axioms Law.degree
