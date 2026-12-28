import VicinalCopy
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

/-- k disjoint substocks each serving x and individually unable to serve y. -/
inductive Private (G : Graph V) (x y : V) : Board V → Nat → Prop where
  | zero (C : Board V) : Private G x y C 0
  | more {C U R : Board V} {k : Nat} : leBoard (addBoard U R) C →
      Solves G U x → ¬ Solves G U y → Private G x y R k → Private G x y C (k+1)

theorem Private.mono (p : Private G x y B k) (s : leBoard B C) : Private G x y C k := by
  cases p with
  | zero => exact .zero C
  | more h a b d => exact .more (leBoard_trans h s) a b d

variable [DecidableEq V] {a b : Nat}

theorem exclusive (p : Private G x y C (k+1)) (e : C x = 0) : ¬ Below G x y := by
  intro h
  cases p with
  | more s w f _ =>
    exact f (redirect h (by have := s x; unfold addBoard at *; omega) w)

theorem private_or_pay (stack : Delivers G C x (a+b)) :
    Private G x y C (a+1) ∨ CoversDist G C (addBoard (single x a) (single y b)) := by
  induction n : a+b using Nat.strongRecOn generalizing a b C with
  | ind n ih =>
    by_cases z:b=0
    · right; subst b
      rw [show addBoard (single x a) (single y 0) = single x a by funext i; simp [addBoard,single]]
      exact delivers_iff_coversDist_single.mp stack
    cases b with
    | zero => contradiction
    | succ b =>
      obtain ⟨U,R,s,l,r⟩ := (delivers_split G C x 1 (a+b)).mp (by
        rw [show 1+(a+b)=a+b.succ by omega]; exact stack)
      by_cases w:Solves G U y
      · rcases ih (a+b) (by omega) r rfl with u|u
        · exact .inl (u.mono (fun i => Nat.le_trans (Nat.le_add_left ..) (s i)))
        right
        have v := coversDist_add G (delivers_iff_coversDist_single.mp w) u
        rw [show addBoard (single y 1) (addBoard (single x a) (single y b)) =
          addBoard (single x a) (single y b.succ) by
          funext i; by_cases e:i=y <;> simp [single,addBoard,e] <;> omega] at v
        exact coversDist_mono G s v
      cases a with
      | zero => exact .inl (.more s l w (.zero _))
      | succ a =>
        rw [show a.succ+b=a+b.succ by omega] at r
        rcases ih (a+b.succ) (by omega) r rfl with u|u
        · exact .inl (.more s l w u)
        right
        have v := coversDist_add G (delivers_iff_coversDist_single.mp l) u
        rw [show addBoard (single x 1) (addBoard (single x a) (single y b.succ)) =
          addBoard (single x a.succ) (single y b.succ) by
          funext i; by_cases e:i=x <;> simp [single,addBoard,e] <;> omega] at v
        exact coversDist_mono G s v

end Prepub.Vicinal
