import SparseWalk
open GraphPebbling.Core
namespace Prepub.Table
open Prepub.Demand
variable {V : Type} {G : Graph V} {C A : Board V} {x y : V} {m t : Nat} [DecidableEq V]

theorem efficient (win : Delivers G (addBoard C A) y t) (hard : ¬ Strip G (2^m) C A y t) :
    ∃ F w, Scene G F C A m y t w ∧ width G F ≤ 2*G.order := by
  obtain ⟨F,l,p,r,b⟩ := optimal (delivers_iff_coversDist_single.mp win)
  have choose := best G F C (2^m)
  exact ⟨F,fun u => Classical.choose (choose u),⟨l,p,r,hard,
    fun u => (Classical.choose_spec (choose u)).1,fun u => (Classical.choose_spec (choose u)).2⟩,
    sparse b⟩

/-- Unrestricted rearrangement of all deliveries. Neither the real nor
    the additional stock is assumed to be supported away from the root. -/
theorem strip_large (win : Delivers G (addBoard C A) y t)
    (big : t * 2^m < mass G C + G.order) (many : 6*G.order ≤ t) :
    Strip G (2^m) C A y t := by
  apply Classical.byContradiction
  intro hard
  obtain ⟨F,w,s,b⟩ := efficient win hard
  have := s.bound big
  omega

theorem strip_distant (win : Delivers G (addBoard C A) y t)
    (far : ∀ x, 2^m ≤ C x → ∀ i, WalkLen G x y i → m ≤ i)
    (big : 3*G.order*2^m < mass G C + G.order) :
    Strip G (2^m) C A y t := by
  apply Classical.byContradiction
  intro hard
  obtain ⟨F,w,s,b⟩ := efficient win hard
  have c := s.count
  rw [s.distant far,Nat.zero_mul,Nat.zero_add,Nat.mul_comm] at c
  have := Nat.mul_le_mul_right (2^m) (show G.order+width G F ≤ 3*G.order by omega)
  omega

/-- A prescribed pile on the outer sphere may be reduced by its full
    price, regardless of the size or position of any other pile. -/
theorem drop_distant (far : HasDist G x y m)
    (big : 3*G.order*2^m < C x + G.order) (win : Delivers G C y t) :
    Delivers G (minus C (single x (2^m))) y (t-1) := by
  let R := single x (C x)
  let B := minus C R
  have sub : leBoard R C := by
    intro v; by_cases e : v=x <;> simp [R,single,e]
  have e : addBoard R B = C := by
    funext i; have := sub i; unfold addBoard B minus; omega
  have k (u : V) (a : 2^m ≤ R u) : u=x := by
    apply Classical.byContradiction; intro n
    have z : R u = 0 := by simp [R,single,n]
    have p : 0 < 2^m := Nat.one_le_two_pow
    omega
  have solved : Delivers G (addBoard R B) y t := by rw [e]; exact win
  obtain ⟨u,a,p⟩ := strip_distant (m:=m) solved (by
    intro v hv; rw [k v hv]; exact far.2) (by rw [show mass G R = C x from mass_single ..]; exact big)
  have h := k u a
  subst u
  apply delivers_mono G _ p
  intro i
  have := congrFun e i
  have d : single x (2^m) i ≤ R i := by
    by_cases eq : i=x <;> simp [single,eq,a]
  simp only [minus,addBoard] at *
  omega
end Prepub.Table
