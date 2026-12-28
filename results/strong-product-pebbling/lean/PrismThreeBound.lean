import PrismRatio
import PrismPrice
import OrderComplete
import CartesianFactor

open GraphPebbling.Core GraphPebbling.PaperD PrismObstruction
open Prepub.Prism Prepub.Cartesian ThreeOrder
namespace PrismRatio
variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {r : V} {κ : Nat}
set_option maxHeartbeats 1500000

theorem test (g : Connected G) (k : 1 ≤ κ) (high : IsKConnected G κ)
    (h : G.order + piRooted G g r 2 ≤ 2*piRooted G g r 1 + κ + 2) :
    piRooted (Cart G K2Graph) (Cart_connected g edge_connected) (r,0) 1 ≤
      2*piRooted G g r 1 := by
  have := price_bound g k high r
  omega

/-- No restriction on the receiver. Eccentricity concerns only the chosen root. -/
theorem within_three (g : Connected G) (near : Within G r)
    (k : 2 ≤ κ) (high : IsKConnected G κ)
    (ord : 3*G.order ≤ 2*piRooted G g r 1 + κ + 4)
    (slack : G.order + 9 ≤ piRooted G g r 1 + κ) :
    piRooted (Cart G K2Graph) (Cart_connected g edge_connected) (r,0) 1 ≤
      2*piRooted G g r 1 := by
  have two : IsKConnected G 2 := ⟨by have := high.1; omega,
    fun S m => high.2 S (by omega)⟩
  have := Prepub.Prism.two_price g near two
  apply test g (κ:=κ) (by omega) high
  omega

theorem diameter_three (g : Connected G) (diam : Short G)
    (k : 1 ≤ κ) (high : IsKConnected G κ)
    (slack : G.order + 3*G.order/2 + 8 ≤ 2*piRooted G g r 1 + κ) :
    piRooted (Cart G K2Graph) (Cart_connected g edge_connected) (r,0) 1 ≤
      2*piRooted G g r 1 := by
  have := Nat.le_trans (piRooted_le_piK G g r 2) (order_bound g diam (t:=2) (by decide))
  apply test g k high
  omega

/-- Every partner, independent of its diameter or the growth of its stacked prices. -/
theorem unrestricted_partner (g : Connected G) (h : Connected H) (diam : Short G) :
    piK (Cart G H) (Cart_connected g h) 1 ≤ H.order * (3*G.order/2 + 1) +
        8*(piK H h 1 - 1) + 1 := by
  have a (n : Nat) : piK G g (n+1) ≤ 3*G.order/2 + 2 + 8*n := by
    have := order_bound g diam (t:=n+1) (by omega)
    omega
  apply piK_le_of_upper
  intro r
  exact affine _ _ g h a r.1 r.2

theorem order_ratio (g : Connected G) (h : Connected H) (diam : Short G)
    (x : V) (y : W) :
    2*piK (Cart G H) (Cart_connected g h) 1 + 14 ≤
      3*(piK G g 1 * piK H h 1) + 18*piK H h 1 := by
  have p := Nat.le_trans (piRooted_ge_order _ g x) (piRooted_le_piK _ g x 1)
  have q := Nat.le_trans (piRooted_ge_order _ h y) (piRooted_le_piK _ h y 1)
  have m : 0 < H.order := List.length_pos_of_mem (H.complete y)
  have a := unrestricted_partner g h diam
  have b := Nat.mul_le_mul (show 2*(3*G.order/2+1) ≤ 3*piK G g 1 + 2 by omega) q
  rw [Nat.mul_assoc, Nat.add_mul (3*piK G g 1), Nat.mul_assoc 3] at b
  rw [Nat.mul_comm H.order] at a
  omega

theorem uniform_ratio (g : Connected G) (h : Connected H) (diam : Short G)
    (x : V) (y : W) :
    20*piK (Cart G H) (Cart_connected g h) 1 < 39*(piK G g 1 * piK H h 1) := by
  by_cases e : 20 ≤ piK G g 1
  · have a := order_ratio g h diam x y
    have := Nat.mul_le_mul_right (piK H h 1) e
    omega
  have a := universal_envelope _ _ g h x y
  dsimp only at a
  have b := Nat.le_trans (piRooted_ge_order _ g x) (piRooted_le_piK _ g x 1)
  have c := Nat.le_trans (piRooted_ge_order _ h y) (piRooted_le_piK _ h y 1)
  have m : 0 < H.order := List.length_pos_of_mem (H.complete y)
  have n : 0 < G.order := List.length_pos_of_mem (G.complete x)
  have := Nat.mul_le_mul_right (piK H h 1) (show piK G g 1 ≤ 19 by omega)
  omega

end PrismRatio
