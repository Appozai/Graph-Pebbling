import BlockTree

namespace RootCover
open Forest

def count : Forest → Nat
  | nil => 0
  | branch c r => count c + 1 + count r

/-- Decomposition of the edge count and its charge into chains of
    bounded length. Zero length contributes zero in both coordinates. -/
inductive Partition (d : Nat) : Nat → Nat → Prop where
  | nil : Partition d 0 0
  | add {a b l : Nat} (len : l ≤ d) (p : Partition d a b) :
      Partition d (l+a) (2^l-1+b)

theorem Partition.raise {d a b e : Nat} (p : Partition d a b) (h : d ≤ e) :
    Partition e a b := by
  induction p with
  | nil => exact .nil
  | add g _ i => exact .add (Nat.le_trans g h) i

theorem Partition.join {d a b c r : Nat} (p : Partition d a b) (q : Partition d c r) :
    Partition d (a+c) (b+r) := by
  induction p with
  | nil => simpa using q
  | add g _ i =>
    rw [Nat.add_assoc,Nat.add_assoc (2^_ - 1)]
    exact .add g i

theorem chains (f : Forest) :
    ∃ a b, Partition (depth f) a b ∧
      count f = depth f + a ∧ cost f + 1 = 2 ^ depth f + b := by
  induction f with
  | nil => exact ⟨0,0,.nil,rfl,rfl⟩
  | branch c r i j =>
    obtain ⟨x,y,p,v,h⟩ := i
    obtain ⟨z,w,q,u,g⟩ := j
    simp only [depth,count,cost,factor_pow]
    have s := p.raise (show depth c ≤ max (depth c + 1) (depth r) by omega)
    have t := q.raise (Nat.le_max_right (depth c + 1) (depth r))
    have a : 0 < 2 ^ depth r := Nat.pow_pos (by decide)
    have b : 0 < 2 ^ (depth c+1) := Nat.pow_pos (by decide)
    rcases Nat.le_total (depth r) (depth c+1) with e|e
    · refine ⟨_,_,.add (Nat.le_max_right _ _) (s.join t),?_,?_⟩
      · omega
      rw [Nat.max_eq_left e,Nat.pow_succ]
      omega
    refine ⟨_,_,.add (Nat.le_max_left _ _) (s.join t),?_,?_⟩
    · omega
    rw [Nat.max_eq_right e,Nat.pow_succ]
    omega

theorem ratio {k d : Nat} (h : k ≤ d) :
    d * (2^k-1) + k ≤ 2^d * k := by
  induction d with
  | zero => simp
  | succ d i =>
    by_cases eq : k=d+1
    · subst k
      have a : 0 < 2^(d+1) := Nat.pow_pos (by decide)
      rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm (2^_)]
      have := Nat.le_mul_of_pos_right (d+1) a
      omega
    have v : k ≤ d := by omega
    have g := i v
    have u : 2^k-1 ≤ 2^d*k := by
      by_cases z : k=0
      · simp [z]
      have m : 2^k ≤ 2^d := Nat.pow_le_pow_right (by decide) v
      have := Nat.le_mul_of_pos_right (2^d) (show 0<k by omega)
      omega
    rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
    omega

theorem Partition.estimate {d a b : Nat} (p : Partition d a b) :
    d*b + a ≤ 2^d*a := by
  induction p with
  | nil => simp
  | add h _ i =>
    rw [Nat.mul_add,Nat.mul_add (2^d)]
    have := ratio h
    omega

theorem depth_estimate (f : Forest) {d : Nat} (h : depth f ≤ d) :
    d * cost f + count f ≤ 2^d * count f := by
  obtain ⟨a,b,p,v,e⟩ := chains f
  have w : 0 < 2^depth f := Nat.pow_pos (by decide)
  have u := (Partition.add h (p.raise h)).estimate
  rw [← v,show 2^depth f-1+b=cost f by omega] at u
  exact u

theorem exp_strict {d : Nat} (h : 2 ≤ d) : d+1 < 2^d := by
  induction d with
  | zero => contradiction
  | succ d i =>
    by_cases e : d=1
    · subst d; decide
    have := i (by omega)
    rw [Nat.pow_succ]
    omega

theorem strict_bound (f : Forest) {d p : Nat} (h : depth f ≤ d)
    (e : 2 ≤ d) (lower : count f + 1 ≤ p) :
    d * (cost f + 1) < (2^d-1) * p := by
  have v := depth_estimate f h
  have a := exp_strict e
  have b := Nat.mul_le_mul_left (2^d-1) lower
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul] at b
  rw [Nat.mul_add,Nat.mul_one]
  omega

end RootCover
