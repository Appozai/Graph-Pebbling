import DemandProduct
import Splitting
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {C A B D : Board V} {t q : Nat} {y : V}

def minus (X Y : Board V) : Board V := fun x => X x - Y x

theorem subtract (sub : leBoard B C) : addBoard (minus C B) B = C := by
  funext x; exact Nat.sub_add_cancel (sub x)

theorem minus_mass (G : Graph V) (sub : leBoard B C) :
    mass G (minus C B) + mass G B = mass G C := by
  rw [← mass_add,subtract sub]

theorem sub_chunks (G : Graph V) (C : Board V) (hq : 0 < q) (k : Nat)
    (big : k*q + G.order*(q-1) ≤ mass G C) :
    ∃ S, mass G S = k ∧ leBoard (scale q S) C := by
  let U := fun x => C x / q
  let R := fun x => C x % q
  have eq : addBoard (scale q U) R = C := funext fun x => Nat.div_add_mod _ _
  have e := mass_add G (scale q U) R
  rw [eq,scale_mass] at e
  have r : mass G R ≤ G.order * (q-1) := by
    unfold Graph.order
    rw [← total_const]
    exact total_le_total fun x _ => Nat.le_sub_one_of_lt (Nat.mod_lt (C x) hq)
  have ku : k ≤ mass G U := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [Nat.mul_comm q k]; omega
  classical
  obtain ⟨S,sub,m⟩ := trim_board G U k ku
  refine ⟨S,m,fun x => Nat.le_trans (Nat.mul_le_mul_left q (sub x)) ?_⟩
  exact Nat.mul_div_le _ _

theorem exact_chunks (G : Graph V) (B : Board V) (hq : 0 < q) (k : Nat)
    (divs : ∀ x, B x % q = 0) (eq : mass G B = k*q) :
    ∃ S, mass G S = k ∧ scale q S = B := by
  let S := fun x => B x / q
  have a : scale q S = B := by
    funext x
    have := Nat.div_add_mod (B x) q
    rw [divs, Nat.add_zero] at this
    exact this
  refine ⟨S,?_,a⟩
  apply Nat.eq_of_mul_eq_mul_left hq
  rw [← scale_mass,a,eq,Nat.mul_comm]

/-- A real portion can pay for any k requests. All provisional marks remain
available for the residual stacked delivery. -/
def Peel (G : Graph V) (q : Nat) (C A : Board V) (y : V) (t : Nat) : Prop :=
  ∃ k S, 0 < k ∧ k ≤ t ∧ mass G S = k ∧ leBoard (scale q S) C ∧
    Delivers G (addBoard (minus C (scale q S)) A) y (t-k)

theorem peel_large (hq : 0 < q) {k : Nat} (pos : 0 < k) (h : k ≤ t) (sub : leBoard B C)
    (big : k*q + G.order*(q-1) ≤ mass G B)
    (win : Delivers G (addBoard (minus C B) A) y (t-k)) :
    Peel G q C A y t := by
  obtain ⟨S,m,s⟩ := sub_chunks G B hq k big
  refine ⟨k,S,pos,h,m,leBoard_trans s sub,delivers_mono G ?_ win⟩
  intro x; have := s x; unfold addBoard minus; omega

theorem chunk_play [DecidableEq V] (h : Connected G) {m : Nat} (diam : HasDiam G m)
    (S D : Board V) (enough : mass G D ≤ mass G S) :
    CoversDist G (scale (2^m) S) D := by
  induction eq : mass G D using Nat.strongRecOn generalizing S D with
  | ind n ih =>
    by_cases z : mass G D = 0
    · refine ⟨_,.refl _,fun y => ?_⟩
      have := (total_eq_zero_iff.mp z) y (G.complete y)
      omega
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=D) (by omega)
    obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=S) (by omega)
    obtain ⟨E,de,_,me⟩ := take_pile G (a:=1) (x:=y) hy
    obtain ⟨U,su,_,mu⟩ := take_pile G (a:=1) (x:=x) hx
    have split : scale (2^m) S = addBoard (scale (2^m) U) (single x (2^m)) := by
      rw [su]
      funext z; by_cases e : z = x <;> simp [addBoard,scale,single,e,Nat.mul_add]
    rw [split,de]
    refine coversDist_add G (ih (mass G E) (by omega) U E (by omega) rfl)
      (delivers_iff_coversDist_single.mp (delivers_of_walkLen G (metric h x y).1 ?_))
    simpa [single] using Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (bounded h diam x y)

end Prepub.Demand
