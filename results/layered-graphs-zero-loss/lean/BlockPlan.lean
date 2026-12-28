import PebblingCore
import BlockCost
open GraphPebbling.Core
namespace BlockCost
set_option maxHeartbeats 1000000
structure Row where
  w : Nat
  t : Nat
  o : Nat
  v : Nat
  u : Nat
  b : Nat
  paired : Bool
  hw : w ≤ 1
  hv : v ≤ 1
  ho : o ≤ 3
  hb : b ≤ 1
  ht : o ≤ t
  hu : b ≤ u
  absent : paired = false → v = 0 ∧ b = 0

namespace Row
def odd (x : Row) := x.w + x.o + x.v + x.b
def hasSingle (x : Row) := if x.paired then 1 else 0
def bonus (x : Row) := if x.paired then good x.o else 0
def first (x : Row) := need x.w x.t
def full (x : Row) := if x.paired then x.first + need x.v x.u else twice x.w x.t
def cheap (x : Row) := if x.paired then min x.first (need x.v x.u) else x.first
def improved (x : Row) := if x.paired ∧ bill x.w x.t x.o x.v x.u x.b ≤ 7 then 1 else 0
def charge (x : Row) (k : Nat) := if k=0 then 0 else if k=1 then x.first else x.full

theorem caps (x : Row) :
    x.bonus ≤ x.hasSingle ∧ x.hasSingle ≤ 1 ∧ x.odd ≤ 6 ∧
    x.odd + x.full ≤ 8+x.bonus ∧
    x.odd + x.first + 1 + x.hasSingle ≤ 8+x.bonus ∧
    x.odd + 2 + x.hasSingle ≤ 8+x.bonus := by
  have h := triple x.hw x.ho x.ht
  have p := singleton x.hv x.hb x.hu
  have q := cost_pos (t:=x.t) x.hw
  have := x.ho; have := x.hw
  have g : good x.o ≤ 1 := by unfold good; split <;> decide
  have z := x.absent
  cases e : x.paired <;>
    simp [hasSingle,bonus,odd,full,first,e] at * <;> omega

theorem cheap_bound (x : Row) :
    1 ≤ x.cheap ∧ x.odd + 2*x.cheap + x.improved ≤ 8 := by
  have h := (triple x.hw x.ho x.ht).2.2
  have a := (cost_pos (t:=x.t) x.hw).1
  have b := (cost_pos (t:=x.u) x.hv).1
  have f := gamma x.hw x.hv x.ho x.hb x.ht x.hu
  unfold bill at f
  have z := x.absent
  cases e : x.paired <;>
    simp [odd,first,improved,cheap,bill,e] at * <;> (try split) <;> omega
end Row

def expense : List Row → List Nat → Nat
  | x::xs,k::ks => x.charge k + expense xs ks
  | _,_ => 0

def legal : List Row → List Nat → Prop
  | _::xs,k::ks => k ≤ 2 ∧ legal xs ks
  | [],[] => True
  | _,_ => False

/-- Keep the first activation of every triple before any second
activation, then keep the second on unpaired triples before singletons. -/
theorem allocate (xs : List Row) (u : Nat) (hu : u ≤ 2*xs.length) :
    ∃ ks, legal xs ks ∧ total ks id = u ∧ expense xs ks + total xs Row.odd +
      (2*xs.length-u) + min (total xs Row.hasSingle) (2*xs.length-u) ≤
      8*xs.length + total xs Row.bonus := by
  induction xs generalizing u with
  | nil => exact ⟨[],trivial,by simp at hu; simp [hu],by simp [expense]⟩
  | cons x xs ih =>
    have p := x.caps
    have ns := total_le_total (xs:=xs) (f:=Row.hasSingle) (g:=fun _ => 1) (fun y _ => y.caps.2.1)
    rw [total_const,Nat.mul_one] at ns
    simp only [List.length_cons] at hu
    by_cases zero : u=0
    · obtain ⟨ks,hk,he,h⟩ := ih 0 (by omega)
      refine ⟨0::ks,⟨by decide,hk⟩,by simp [zero,he],?_⟩
      simp only [expense,Row.charge,↓reduceIte,total_cons,List.length_cons]; omega
    by_cases keep : 2*xs.length+2-u ≤ total xs Row.hasSingle ∨
        (x.hasSingle=0 ∧ 2 ≤ u)
    · obtain ⟨ks,hk,he,h⟩ := ih (u-2) (by omega)
      refine ⟨2::ks,⟨by decide,hk⟩,by simp [he]; omega,?_⟩
      simp [expense,Row.charge]; omega
    by_cases far : u ≤ xs.length
    · obtain ⟨ks,hk,he,h⟩ := ih u (by omega)
      refine ⟨0::ks,⟨by decide,hk⟩,by simp [he],?_⟩
      simp [expense,Row.charge]; omega
    obtain ⟨ks,hk,he,h⟩ := ih (u-1) (by omega)
    refine ⟨1::ks,⟨by decide,hk⟩,by simp [he]; omega,?_⟩
    simp [expense,Row.charge]; omega

theorem donor (xs : List Row) (u P a d : Nat)
    (m : 2 ≤ xs.length) (ha : a ≤ 1) (hd : 1 ≤ d) (hu : u ≤ 2*xs.length)
    (score : 6*xs.length+u+d ≤ P+total xs Row.odd+a)
    (lose : ∀ ks, legal xs ks → total ks id = u → P < expense xs ks) :
    d+min (total xs Row.hasSingle) (2*xs.length-u)+(1-a) ≤ total xs Row.bonus ∧
    xs.length+d ≤ u ∧ 2*d+1 ≤ P ∧ (total xs Row.bonus=d → a=1) := by
  obtain ⟨ks,hk,he,h⟩ := allocate xs u hu
  have p := lose ks hk he
  have ns := total_le_total (xs:=xs) (f:=Row.hasSingle) (g:=fun _ => 1) (fun y _ => y.caps.2.1)
  have no := total_le_total (xs:=xs) (f:=Row.odd) (g:=fun _ => 6) (fun y _ => y.caps.2.2.1)
  rw [total_const,Nat.mul_one] at ns
  rw [total_const] at no
  exact reserve (o:=total xs Row.odd) (v:=0) m ns ha
    (total_le_total fun x _ => x.caps.1) hd hu (by omega) (by omega) (by omega)

theorem cheapest (xs : List Row) (r : Nat) (_hr : r ≤ xs.length) :
    total xs Row.odd + 2*total (xs.take r) Row.cheap + 2*(xs.length-r) + total xs Row.improved ≤ 8*xs.length := by
  have h := total_le_total (xs:=xs) (g:=fun _ => 8)
    (f:=fun x => x.odd + 2*x.cheap + x.improved) (fun x _ => x.cheap_bound.2)
  rw [total_add,total_add,total_scale_left,total_const] at h
  have e := total_le_total (xs:=xs.drop r) (g:=Row.cheap) (f:=fun _ => 1) (fun x _ => x.cheap_bound.1)
  rw [total_const,List.length_drop] at e
  have t : total (xs.take r) Row.cheap + total (xs.drop r) Row.cheap = total xs Row.cheap := by
    rw [←total_append,List.take_append_drop]
  omega

theorem receiver_plan (xs : List Row) (d s r upper mid pool apex : Nat)
    (a : apex ≤ 1) (b : r ≤ xs.length) (gain : d ≤ total xs Row.improved)
    (up : upper + 2*mid + 2*r ≤ s+2)
    (stock : upper + 2*mid + total xs Row.odd + 2*pool + apex + d = s+2+6*xs.length) :
    total (xs.take r) Row.cheap ≤ pool := by
  have := cheapest xs r b
  exact receiver a b up (by omega) stock
end BlockCost
