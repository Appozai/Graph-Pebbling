import Weights
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 2000000

def dot (c p : I → Nat) := five fun i => c i * p i
def bump (p : I → Nat) (j : I) (i : I) := p i + if i=j then 1 else 0
theorem bump_dot (c p : I → Nat) (j : I) :
    dot c (bump p j) = dot c p + c j := by
  rcases five_cases j with rfl|rfl|rfl|rfl|rfl <;>
    simp [dot,bump,five,Nat.mul_add] <;> omega
theorem bump_mul (p : I → Nat) (j i : I) :
    toll * bump p j i = toll * p i + (if i=j then toll else 0) := by
  by_cases e : i=j <;> simp [bump,e,Nat.mul_add]
theorem dot_le {p r : I → Nat} (c : I → Nat) (h : ∀ i, p i ≤ quota i + r i) :
    dot c p ≤ charge c + dot c r := by
  have a (i : I) : c i * p i ≤ c i * quota i + c i * r i := by
    rw [←Nat.mul_add]; exact Nat.mul_le_mul_left _ (h i)
  have b := a 0; have d := a 1; have e := a 2; have f := a 3; have g := a 4
  simp only [dot,charge,five]; omega

def Budget (c : I → Nat) (B : Board V) := ∃ p r : I → Nat,
    (∀ i, load (cost i) B + toll*p i < 8*K + (quota i+1)*toll + toll*r i) ∧
    load (val c) B + dot c r ≤ dot c p

private theorem fixed {a b u v p r : Nat}
    (h : a+p < r) (m : b+2*u=a+v) (f : v ≤ 2*u) : b+p < r := by omega
private theorem fixed' {a b u v p r : Nat}
    (h : a+p ≤ r) (m : b+2*u=a+v) (f : v ≤ 2*u) : b+p ≤ r := by omega
private theorem send {a b u v p r t : Nat}
    (h : a+p < r) (m : b+2*u=a+v) (f : v+t ≤ 2*u) : b+(p+t) < r := by omega
private theorem send' {a b v p r t : Nat}
    (h : a+p ≤ r) (m : b+2*0=a+v) (f : v ≤ t) : b+p ≤ r+t := by omega
private theorem back {a b u v p q r t : Nat}
    (h : a+p < q+r) (m : b+2*u=a+v) (f : v ≤ 2*u+t) : b+p < q+(r+t) := by omega
private theorem back' {a b u p r t : Nat}
    (h : a+p ≤ r) (m : b+2*u=a+0) (f : t ≤ 2*u) : b+(p+t) ≤ r := by omega

private theorem init_limit {a b : Nat} (u : Nat) (h : a < b) :
    a + u*0 < b + u*0 := Nat.add_lt_add_right h _
private theorem init_dot {a : Nat} (b : Nat) (e : a = 0) : a+b ≤ b := by omega
theorem start (c : I → Nat) : Budget c stock := by
  exact ⟨fun _ => 0, fun _ => 0, fun i => init_limit toll (stock_cost i),
    init_dot _ (stock_val c)⟩

def Change (A B : Board V) (x y : V) := ∀ w, load w B + 2*w x = load w A + w y

theorem forward {c : I → Nat} (good : Good c) {A B : Board V} {j : I} {g : J}
    (edge : inc g j) (change : Change A B (line j 59) (gate g)) (ih : Budget c A) :
    Budget c B := by
  obtain ⟨p,r,h,l⟩ := ih
  refine ⟨bump p j,r,fun i => ?_,?_⟩
  · rw [bump_mul]
    exact send (h i) (change (cost i)) (crossing i j g).1
  rw [bump_dot]
  exact send' l (change (val c)) (fee_bound good edge).1

theorem backward {c : I → Nat} (good : Good c) {A B : Board V} {j : I} {g : J}
    (edge : inc g j) (change : Change A B (gate g) (line j 59)) (ih : Budget c A) :
    Budget c B := by
  obtain ⟨p,r,h,l⟩ := ih
  refine ⟨p,bump r j,fun i => ?_,?_⟩
  · rw [bump_mul]
    exact back (h i) (change (cost i)) (crossing i j g).2
  rw [bump_dot]
  exact back' l (change (val c)) (fee_bound good edge).2

theorem accounting {c : I → Nat} (good : Good c) {B : Board V}
    (path : Reach G stock B) : Budget c B := by
  induction path with
  | refl => exact start c
  | @tail A B _ s ih =>
    obtain ⟨u,v,e,_,a,b,d⟩ := s
    have change := move u v e a b d
    have cases' : Safe c u v ∨ Cross u v ∨ Cross v u := by
      rcases e with f|f
      · rcases classify c f with hh|hh
        · exact .inl hh.1
        exact .inr (.inl hh)
      rcases classify c f with hh|hh
      · exact .inl hh.2
      exact .inr (.inr hh)
    rcases cases' with normal|⟨j,g,edge,rfl,rfl⟩|⟨j,g,edge,rfl,rfl⟩
    · obtain ⟨p,r,h,l⟩ := ih
      exact ⟨p,r,fun i => fixed (h i) (change (cost i)) (normal.1 i),
        fixed' l (change (val c)) normal.2⟩
    · exact forward good edge change ih
    · exact backward good edge change ih

theorem cut_bound {c : I → Nat} (good : Good c) {B : Board V}
    (path : Reach G stock B) (full : ∀ i, 8*K ≤ load (cost i) B) :
    load (val c) B ≤ charge c := by
  obtain ⟨p,r,h,l⟩ := accounting good path
  have cap (i : I) : p i ≤ quota i + r i := by
    apply Nat.le_of_not_lt; intro m
    have j : quota i+1+r i ≤ p i := by omega
    have u := Nat.mul_le_mul_left toll j
    rw [Nat.mul_add toll (quota i+1),Nat.mul_comm toll (quota i+1)] at u
    have a := h i; have b := full i
    omega
  have d := dot_le c cap; omega
end Five
