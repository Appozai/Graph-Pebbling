import MoveWeight
open GraphPebbling.Core
namespace Prepub.Table
variable {V : Type} {G : Graph V} {C A w : Board V} {F : Moves V} {y : V} {m t : Nat}

def flag (F : Moves V) : Moves V := fun u v => if 0 < F u v then 1 else 0
def width (G : Graph V) (F : Moves V) := size G (flag F)

theorem all_edges (G : Graph V) (F : Moves V) : width G F ≤ G.order*G.order := by
  unfold width size mass Graph.order
  rw [←total_const]; apply total_le_total
  intro u _
  rw [← Nat.mul_one G.verts.length,←total_const]
  apply total_le_total; intro v _
  unfold flag; split <;> omega

theorem weighted (G : Graph V) (F : Moves V) (w : Board V) (q : Nat)
    (edge : ∀ u v, 2*w u * F u v ≤ w v * F u v + (if 0 < F u v then q else 0)) :
    mass G (fun u => 2*w u * out G F u) ≤
      mass G (fun v => w v * inp G F v) + q*width G F := by
  have b : mass G (fun v => w v * inp G F v) =
      mass G (fun u => total G.verts (fun v => w v * F u v)) := by
    unfold mass
    rw [swap G.verts G.verts (fun u v => w v * F u v)]
    simp only [inp,total_scale_left]
  rw [b]
  unfold width size mass
  rw [←total_scale_left,←total_add]
  apply total_le_total; intro u _
  unfold out
  rw [←total_scale_left,←total_scale_left,←total_add]
  apply total_le_total; intro v _
  by_cases a : 0 < F u v <;> simpa [flag,a] using edge u v

variable [DecidableEq V]

theorem Scene.count (s : Scene G F C A m y t w) :
    mass G C + G.order ≤ w y * t + 2^m * (G.order + width G F) := by
  have x := weighted G F w (2^m) s.edge
  have b := total_le_total (xs:=G.verts) (fun i _ => s.vertex i)
  have g : (fun i => w i * single y t i) = single y (w y * t) := by
    funext i; by_cases a : i=y <;> simp [single,a]
  have z (i : V) : w i * (2*out G F i + single y t i) =
      2*w i * out G F i + w i * single y t i := by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (w i) 2]
  simp only [z,total_add,total_const,Nat.mul_one] at b
  have e : total G.verts (fun i => w i * single y t i) = w y * t := by
    rw [g]; exact mass_single _ _ _
  rw [e] at b
  unfold mass at x ⊢
  unfold Graph.order
  rw [Nat.mul_add,Nat.mul_comm (2^m) G.verts.length]
  omega

theorem Scene.bound (s : Scene G F C A m y t w)
    (big : t*2^m < mass G C + G.order) :
    t < 2*(G.order + width G F) := by
  have a := s.count
  have b := Nat.mul_le_mul_right t (s.half y)
  rw [Nat.mul_assoc,Nat.mul_comm (2^m) t] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
  rw [Nat.mul_left_comm (2^m) 2,Nat.mul_comm (2^m) t]; omega

theorem polynomial (win : Delivers G (addBoard C A) y t)
    (big : t*2^m < mass G C + G.order) (hard : ¬ Strip G (2^m) C A y t) :
    t < 2*(G.order + G.order*G.order) := by
  obtain ⟨F,w,s⟩ := scene win hard
  have := s.bound big
  have := all_edges G F
  omega

end Prepub.Table
