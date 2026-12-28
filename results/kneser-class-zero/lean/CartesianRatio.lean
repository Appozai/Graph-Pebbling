import CartesianOutput
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE
namespace Prepub.Cartesian
open scoped Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {r : V} {s : W} {p q a : Nat}

def cost (p a h q : Nat) := h*(p-1)+a*(q-1)+1

theorem affine (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H)
    (step : ∀ n,piK G g (n+1) ≤ p+a*n) (r : V) (s : W) :
    HasRootedUpper (Cart G H) (r,s) 1 (cost p a H.order (piK H h 1)) := by
  apply profile G H g
  intro Y l
  have v : mass H Y < piK H h 1 :=
    Nat.lt_of_not_ge (fun u => l ((piK_spec H h 1).1 s Y u))
  have pos : 1 ≤ p := by
    have := piRooted_ge_order G g r;have := piRooted_le_piK G g r 1
    have b : piK G g 1 ≤ p := by simpa using step 0
    have ne : 0<G.order := List.length_pos_of_mem (G.complete r)
    omega
  have u : leBoard (fun i => piRooted G g r (Y i+1) - 1)
      (addBoard (fun _ => p-1) (fun i => a*Y i)) := by
    intro i;have := piRooted_le_piK G g r (Y i+1);have := step (Y i)
    simp only [addBoard];omega
  have t := mass_mono H u
  rw [mass_add,show mass H (fun _ => p-1)=H.order*(p-1) from total_const _ _,
    show mass H (fun i => a*Y i)=a*mass H Y from total_scale_left _ _ _] at t
  have := Nat.mul_le_mul_left a (show mass H Y ≤ piK H h 1-1 by omega)
  unfold cost;omega

theorem bound_both (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H)
    {b : Nat} (l : ∀ n,piK G g (n+1) ≤ p+a*n) (u : ∀ n,piK H h (n+1) ≤ q+b*n) :
    piK (Cart G H) (Cart_connected g h) 1 ≤
    min (cost p a H.order (piK H h 1)) (cost q b G.order (piK G g 1)) := by
  rw [Nat.le_min];constructor
  · apply piK_le_of_upper;intro r;exact affine G H g h l r.1 r.2
  apply piK_le_of_upper;intro r
  exact hasRootedUpper_cart_symm H G r.2 r.1 1 _ (affine H G h g u r.2 r.1)

theorem linear (G : Graph V) (g : Connected G) (n : Nat) :
    piK G g (n+1) ≤ piK G g 1 + piK G g 1*n := by
  have t := piK_mul_le G g (n+1)
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one] at t;omega

theorem finite_orders (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H) :
    let p := piK G g 1
    let q := piK H h 1
    piK (Cart G H) (Cart_connected g h) 1 ≤
      min (p*(q-1)+H.order*(p-1)+1) (q*(p-1)+G.order*(q-1)+1) := by
  dsimp only
  simpa only [cost,Nat.add_comm (H.order*_ ),Nat.add_comm (G.order*_ )] using
    bound_both G H g h (linear G g) (linear H h)

theorem four (G : Graph V) (g : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (n : Nat) : piK G g (n+1) ≤ piK G g 1+4*n := by
  apply (Stack.global_iff g ord sh (by omega) _).mpr
  have b := (Stack.global_iff g ord sh (t:=1) (by omega) _).mp
    (Nat.le_refl (piK G g 1))
  refine ⟨by have := b.1;omega,?_⟩
  intro c r s;have := b.2 c r s;omega

theorem shared_partner (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H)
    (ord : 2 ≤ G.order) (sh : Shared G) :
    let p := piK G g 1
    let q := piK H h 1
    piK (Cart G H) (Cart_connected g h) 1 ≤ H.order*(p-1)+4*(q-1)+1 := by
  apply piK_le_of_upper;intro r;exact affine G H g h (four G g ord sh) r.1 r.2

theorem ratio_shared (G : Graph V) (H : Graph W) (g : Connected G) (h : Connected H)
    (ord : 2 ≤ G.order) (sh : Shared G) (s : W) :
    let p := piK G g 1
    let q := piK H h 1
    piK (Cart G H) (Cart_connected g h) 1 ≤ p*q+3*(q-1) := by
  dsimp only
  have a := piRooted_ge_order H h s;have b := piRooted_le_piK H h s 1
  have y : 0 < H.order := List.length_pos_of_mem (H.complete s)
  have := GraphPebbling.PaperF.piK_ge_n_add_2t_sub_2 G g ord 1 (by decide)
  have v := Nat.mul_le_mul_right (piK G g 1-1) (show H.order ≤ piK H h 1 by omega)
  rw [Nat.mul_sub (piK H h 1),Nat.mul_one,Nat.mul_comm (piK H h 1) (piK G g 1)] at v
  have pv := Nat.mul_le_mul_right (piK H h 1) (show 1 ≤ piK G g 1 by omega)
  rw [Nat.one_mul] at pv
  have t := shared_partner G H g h ord sh
  dsimp only at t;omega
end Prepub.Cartesian
