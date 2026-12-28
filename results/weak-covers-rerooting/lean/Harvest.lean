import BlockTree
namespace RootCover
open Forest Stock

def pairs : List Nat → Nat
  | [] => 0
  | a :: b => a/2 + pairs b

theorem pairs_append (p q : List Nat) : pairs (p ++ q) = pairs p + pairs q := by
  induction p with
  | nil => simp [pairs]
  | cons a b h => simp only [List.cons_append,pairs,h,Nat.add_assoc]

theorem parity_bound (b : List Nat) : b.sum ≤ 2 * pairs b + b.length := by
  induction b with
  | nil => simp
  | cons a b h => simp only [List.sum_cons,List.length_cons,pairs]; omega

/-- Either a selected pile is odd or every pebble of the block is paired. -/
theorem select_site (b : List Nat) (h : 0 < b.length) :
    ∃ p q x, b = p ++ x :: q ∧ (x%2=1 ∨ b.sum = 2 * pairs b) := by
  induction b with
  | nil => contradiction
  | cons a b i =>
    by_cases e : a%2=1
    · exact ⟨[],b,a,rfl,.inl e⟩
    by_cases f : 0 < b.length
    · obtain ⟨p,q,x,g,y⟩ := i f
      refine ⟨a::p,q,x,by simp [g],?_⟩
      simp only [List.sum_cons,pairs]
      omega
    have : b=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst b
    exact ⟨[],[],a,rfl,.inr (by simp [pairs]; omega)⟩

/-- Local charging inequality for sending *all* arrivals to one site. -/
theorem site_bound (b p q : List Nat) (x t : Nat)
    (e : b = p ++ x :: q) (odd : x%2=1 ∨ b.sum = 2 * pairs b) :
    b.sum + b.length * t ≤
      b.length + 2 * b.length * pairs (p ++ (x+t) :: q) := by
  have h := parity_bound b
  have w : 1 ≤ b.length := by simp [e]; omega
  have initial : 2*pairs b ≤ b.length * (2*pairs b) := Nat.le_mul_of_pos_left _ w
  have delta : 2*pairs b + t ≤ 2*pairs (p ++ (x+t) :: q) ∨
      (b.sum = 2 * pairs b ∧ 2*pairs b + t ≤ 1 + 2*pairs (p ++ (x+t) :: q)) := by
    rw [e] at odd ⊢
    simp only [pairs_append,pairs] at odd ⊢
    omega
  rw [Nat.mul_comm 2, Nat.mul_assoc]
  rcases delta with k|⟨u,k⟩
  · have z := Nat.mul_le_mul_left b.length k
    rw [Nat.mul_add] at z
    omega
  have z := Nat.mul_le_mul_left b.length k
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at z
  omega

/-- Drain a particular pile into a designated site of its parent block. -/
theorem send_one (p q l u : List Nat) (x y : Nat) (s t : Stock) :
    Run (l ++ y::u) (put (p ++ x::q) s t)
        (l ++ (y+x/2)::u) (put (p ++ (x%2)::q) s t) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x i =>
    by_cases h : x<2
    · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.add_zero]
      exact .refl
    have m := i (x-2) (by omega) (y+1)
    rw [show y+1+(x-2)/2=y+x/2 by omega,show (x-2)%2=x%2 by omega] at m
    refine .trans ?_ m
    have e : x=x-2+2 := by omega
    exact e.symm ▸ (show Run (l ++ y::u) (put (p ++ (x-2+2)::q) s t)
        (l ++ (y+1)::u) (put (p ++ (x-2)::q) s t) from .single .up)

theorem drain (p b l u : List Nat) (y : Nat) (s t : Stock) :
    Run (l ++ y::u) (put (p ++ b) s t)
        (l ++ (y+pairs b)::u) (put (p ++ b.map (fun i => i%2)) s t) := by
  induction b generalizing p y with
  | nil => exact .refl
  | cons a b i =>
    have m := i (p ++ [a%2]) (y+a/2)
    simp only [List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc] at m
    exact .trans (send_one p b l u a y s t) m

/-- A subtree can send its entire promised yield to any designated parent site.
    The outside coefficient is the cost of the longest remaining downward path. -/
theorem harvest {f : Forest} {s : Stock} (h : Fits true f s) :
    ∃ t v, mass s ≤ cost f + factor f * t ∧
      ∀ (l u : List Nat) (y : Nat), Run (l ++ y::u) s (l ++ (y+t)::u) v := by
  induction h with
  | nil => exact ⟨0,empty,by simp [mass,cost],fun _ _ _ => .refl⟩
  | @branch b c r s t len _ _ i j =>
    have width : b.length = factor c := len
    obtain ⟨p,q,x,e,o⟩ := select_site b (by rw [width]; exact positive c)
    obtain ⟨z,s',m,a⟩ := i
    obtain ⟨k,t',n,d⟩ := j
    let b1 := p ++ (x+z)::q
    have charge := site_bound b p q x z e o
    rw [width] at charge
    have U : mass (put b s t) ≤ cost (branch c r) + factor (branch c r) * (pairs b1 + k) := by
      have L := Nat.mul_le_mul_right (pairs b1) (Nat.le_max_left (2*factor c) (factor r))
      have R := Nat.mul_le_mul_right k (Nat.le_max_right (2*factor c) (factor r))
      simp only [mass,cost,factor,Nat.mul_add]
      change b.sum + factor c*z ≤ factor c + 2*factor c*pairs b1 at charge
      omega
    refine ⟨pairs b1+k,put (b1.map (fun i => i%2)) s' t',U,?_⟩
    intro l u y
    subst b
    have step := (a p q x).child (l ++ y :: u) t
    have bm := drain [] b1 l u y s' t
    rw [← Nat.add_assoc]
    exact .trans step (.trans bm ((d l u (y+pairs b1)).rest _ _))

end RootCover
