import CartesianRatio
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE
namespace Prepub.Cartesian
open scoped Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {r : V} {s : W} {p q a : Nat}

theorem universal_envelope (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H)
    (r : V) (s : W) :
    let p := piK G g 1
    let q := piK H h 1
    piK (Cart G H) (Cart_connected g h) 1 + p + q ≤ 2*(p*q)+1 := by
  dsimp only
  have v := finite_orders G H g h;dsimp only at v
  have y := Nat.le_trans (piRooted_ge_order H h s) (piRooted_le_piK H h s 1)
  have x := Nat.le_trans (piRooted_ge_order G g r) (piRooted_le_piK G g r 1)
  have o : 0 < G.order := List.length_pos_of_mem (G.complete r)
  have u : 0 < H.order := List.length_pos_of_mem (H.complete s)
  have e := Nat.mul_le_mul_right (piK G g 1-1) y
  rw [Nat.mul_sub (piK H h 1),Nat.mul_one,Nat.mul_comm (piK H h 1) (piK G g 1)] at e
  have a := Nat.mul_le_mul_right (piK H h 1) (show 1 ≤ piK G g 1 by omega)
  have b := Nat.mul_le_mul_left (piK G g 1) (show 1 ≤ piK H h 1 by omega)
  rw [Nat.one_mul] at a;rw [Nat.mul_one] at b
  rw [Nat.mul_sub (piK G g 1),Nat.mul_one] at v
  omega

theorem shared_uniform (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H)
    (ord : 2 ≤ G.order) (sh : Shared G) (r : V) (s : W) :
    let p := piK G g 1
    let q := piK H h 1
    4 * piK (Cart G H) (Cart_connected g h) 1 < 7*(p*q) := by
  dsimp only
  have v := universal_envelope G H g h r s;dsimp only at v
  have w := ratio_shared G H g h ord sh s;dsimp only at w
  have ppos := Nat.le_trans (piRooted_ge_order G g r) (piRooted_le_piK G g r 1)
  have qpos := Nat.le_trans (piRooted_ge_order H h s) (piRooted_le_piK H h s 1)
  have one : 0 < H.order := List.length_pos_of_mem (H.complete s)
  by_cases hi : 4 ≤ piK G g 1
  · have := Nat.mul_le_mul_right (piK H h 1) hi;omega
  have := Nat.mul_le_mul_right (piK H h 1) (show piK G g 1 ≤ 3 by omega);omega

theorem shared_large (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H)
    (ord : 2 ≤ G.order) (sh : Shared G) (s : W) (hi : 6 ≤ piK G g 1) :
    2 * piK (Cart G H) (Cart_connected g h) 1 < 3*(piK G g 1*piK H h 1) := by
  have v := ratio_shared G H g h ord sh s;dsimp only at v
  have := Nat.mul_le_mul_right (piK H h 1) hi
  have := Nat.le_trans (piRooted_ge_order H h s) (piRooted_le_piK H h s 1)
  have one : 0 < H.order := List.length_pos_of_mem (H.complete s)
  omega
end Prepub.Cartesian
