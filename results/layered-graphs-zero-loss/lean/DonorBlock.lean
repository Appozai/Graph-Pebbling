import Receiver
open GraphPebbling.Core GraphPebbling.PaperD
namespace Donor
set_option maxHeartbeats 1500000
variable {X : Type} [DecidableEq X] {H : Graph X} {x a b c d u v z : X}
local infixl:65 " ⊞ " => addBoard

theorem fill (e : H.adj x a) (p n : Nat) (h : p ≤ n) :
    Reach H (single x (2*(n-p)) ⊞ single a p) (single a n) := by
  have path := reach_add_right H (single a p) (reach_edge_push H e (n-p))
  have eq : single a (n-p) ⊞ single a p = single a n := by
    funext w; by_cases y : w=a <;> simp [single,addBoard,y]; omega
  rwa [eq] at path

theorem merge (e : H.adj u z) (ha : H.adj a u) (hb : H.adj b u) :
    Reach H (single a 2 ⊞ single b 2) (single z 1) := by
  have h := reach_add H (reach_edge_push H ha 1) (reach_edge_push H hb 1)
  have m : single u 1 ⊞ single u 1 = single u 2 := by funext w; simp [single,addBoard]; split <;> decide
  rw [m] at h
  exact reach_trans h (reach_edge_push H e 1)

theorem solo (e : H.adj u z) (ha : H.adj a u) (hb : H.adj b u) (hc : H.adj c u)
    (xa : H.adj x a) (xb : H.adj x b) (xc : H.adj x c)
    (p q r : Nat) (hp : p ≤ 2) (hq : q ≤ 2) (hr : r ≤ 2) :
    Reach H (single x (2*(8-(p+q+r))) ⊞ single a p ⊞ single b q ⊞ single c r) (single z 2) := by
  have h := reach_add H (reach_add H (fill xa p 4 (by omega)) (fill xb q 2 hq)) (fill xc r 2 hr)
  have m := reach_add H (merge e ha ha) (merge e hb hc)
  have s : single a 4 ⊞ single b 2 ⊞ single c 2 =
      single a 2 ⊞ single a 2 ⊞ (single b 2 ⊞ single c 2) := by
    funext w; simp only [addBoard,single]; split <;> omega
  have t : single z 1 ⊞ single z 1 = single z 2 := by funext w; simp [single,addBoard]; split <;> decide
  have l : single x (2*(4-p)) ⊞ single a p ⊞ (single x (2*(2-q)) ⊞ single b q) ⊞
      (single x (2*(2-r)) ⊞ single c r) = single x (2*(8-(p+q+r))) ⊞ single a p ⊞ single b q ⊞ single c r := by
    funext w; simp only [addBoard,single]; split <;> omega
  rw [l,s] at h
  rw [t] at m
  exact reach_trans h m

theorem joint (e : H.adj u z) (f : H.adj v z) (ha : H.adj a u) (hb : H.adj b u)
    (cd : H.adj c d) (hd : H.adj d v)
    (xa : H.adj x a) (xb : H.adj x b) (xc : H.adj x c) (xd : H.adj x d)
    (p q r s : Nat) (hp : p ≤ 2) (hq : q ≤ 2) (hr : r ≤ 2) (hs : s ≤ 2) :
    Reach H (single x (2*(9-(p+q+r+s))) ⊞ single a p ⊞ single b q ⊞ single c r ⊞ single d s)
      (single z 2) := by
  have h := reach_add H (reach_add H (fill xa p 2 hp) (fill xb q 2 hq))
    (reach_add H (fill xc r 2 hr) (fill xd s 3 (by omega)))
  have b1 := reach_add_right H (single d 3) (reach_edge_push H cd 1)
  have b2 : single d 1 ⊞ single d 3 = single d 2 ⊞ single d 2 := by
    funext w; simp [single,addBoard]; split <;> decide
  rw [b2] at b1
  have m := reach_add H (merge e ha hb) (reach_trans b1 (merge f hd hd))
  have t : single z 1 ⊞ single z 1 = single z 2 := by funext w; simp [single,addBoard]; split <;> decide
  have l : single x (2*(2-p)) ⊞ single a p ⊞ (single x (2*(2-q)) ⊞ single b q) ⊞
      (single x (2*(2-r)) ⊞ single c r ⊞ (single x (2*(3-s)) ⊞ single d s)) =
        single x (2*(9-(p+q+r+s))) ⊞ single a p ⊞ single b q ⊞ single c r ⊞ single d s := by
    funext w; simp only [addBoard,single]; split <;> omega
  rw [l] at h
  rw [t] at m
  exact reach_trans h m

theorem collect {α : Type} (l : List α) (part : α → Board X)
    (plays : ∀ i, Reach H (part i) (single z 2)) :
    Reach H (fun w => total l (fun i => part i w)) (single z (2*l.length)) := by
  induction l with
  | nil =>
    have h : single z (2* ([] : List α).length) = (fun _ => 0) := by funext w; simp [single]
    rw [h]; exact .refl _
  | cons i l ih =>
    have h := reach_add H (plays i) ih
    have e : single z 2 ⊞ single z (2*l.length) = single z (2*(i::l).length) := by
      funext w; by_cases q : w=z <;> simp [addBoard,single,q]; omega
    rw [e] at h
    exact h
end Donor
