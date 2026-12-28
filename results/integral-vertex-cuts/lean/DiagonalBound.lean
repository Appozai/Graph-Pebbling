import DiagonalPrice
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

theorem rooted (g : Connected G) (b : Connected H) (h : Meet G r) (s : W) :
    piRooted (Strong G H) (sc g b) (r,s) 1 + G.order + H.order ≤
      G.order * H.order + piRooted G g r 1 + piRooted H b s 1 := by
  apply Nat.le_of_not_gt
  intro bad
  have := piRooted_ge_order G g r
  have := piRooted_ge_order H b s
  obtain ⟨D,m,u⟩ := (piRooted_spec _ (sc g b) (r,s) 1).2 (by omega)
  obtain ⟨Y,l,z⟩ := compress g h (s:=s) (fun _ sub _ win => u (solves_mono _ sub win)) u
  have := piRooted_gt_of_fail H b s (k:=1) l
  omega

theorem numeric {n m p q a : Nat} (x : 1 ≤ n) (y : 1 ≤ m)
    (u : n ≤ p) (v : m ≤ q) (h : a+n+m ≤ n*m+p+q) : a ≤ p*q := by
  have t := Nat.mul_le_mul_right (q-1) u
  have w := Nat.mul_le_mul_left (n-1) v
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at t
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at w
  have t1 := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
  have t2 := Nat.mul_le_mul_left n (show 1 ≤ q by omega)
  have t3 := Nat.mul_le_mul_right m x
  have t4 := Nat.mul_le_mul_right q x
  rw [Nat.mul_one] at t1 t2
  rw [Nat.one_mul] at t3 t4
  omega

theorem rooted_product (g : Connected G) (b : Connected H) (h : Meet G r) (s : W) :
    piRooted (Strong G H) (sc g b) (r,s) 1 ≤ piRooted G g r 1 * piRooted H b s 1 :=
  numeric (List.length_pos_of_mem (G.complete r)) (List.length_pos_of_mem (H.complete s))
    (piRooted_ge_order G g r) (piRooted_ge_order H b s) (rooted g b h s)

theorem size (G : Graph V) (H : Graph W) : (Strong G H).order = G.order * H.order :=
  Cart_order G H

theorem together (g : Connected G) (b : Connected H) (h : ∀ r, Meet G r)
    (x : V) (y : W) :
    piK (Strong G H) (sc g b) 1 + G.order + H.order ≤
      (Strong G H).order + piK G g 1 + piK H b 1 := by
  rw [size]
  apply Nat.le_of_not_gt;intro a
  have := piRooted_ge_order G g x;have := piRooted_le_piK _ g x 1
  have := piRooted_ge_order H b y;have := piRooted_le_piK _ b y 1
  obtain ⟨⟨r,s⟩,C,m,l⟩ := (piK_spec _ (sc g b) 1).2 (by omega)
  have := piRooted_gt_of_fail _ (sc g b) (r,s) 1 l
  have := rooted g b (h r) s
  have := piRooted_le_piK G g r 1; have := piRooted_le_piK H b s 1
  omega

theorem product (g : Connected G) (b : Connected H) (h : ∀ r, Meet G r) :
    piK (Strong G H) (sc g b) 1 ≤ piK G g 1 * piK H b 1 := by
  apply piK_le_of_upper
  rintro ⟨r,s⟩ C n
  have v := Nat.mul_le_mul (piRooted_le_piK G g r 1) (piRooted_le_piK H b s 1)
  exact (piRooted_spec _ (sc g b) (r,s) 1).1 C
    (Nat.le_trans (rooted_product g b (h r) s) (Nat.le_trans v n))

theorem weak (g : Connected G) (b : Connected H) (h : Shared G) :
    piK (Strong G H) (sc g b) 1 ≤ piK G g 1 * piK H b 1 :=
  product g b (shared h)

theorem class_zero (g : Connected G) (b : Connected H) (h : ∀ r, Meet G r)
    (x : V) (y : W) (e : piK G g 1 = G.order) (f : piK H b 1 = H.order) :
    piK (Strong G H) (sc g b) 1 = (Strong G H).order := by
  have z := together g b h x y
  have := piRooted_ge_order _ (sc g b) (x,y)
  have := piRooted_le_piK _ (sc g b) (x,y) 1
  omega

theorem closed (a : Meet G r) (b : Meet H s) : Meet (Strong G H) (r,s) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  obtain ⟨z,u,v,t⟩ := a x y
  obtain ⟨w,c,d,e⟩ := b i j
  exact ⟨(z,w),lift_near u c,lift_near v d,lift_near t e⟩
end Prepub.Diagonal
