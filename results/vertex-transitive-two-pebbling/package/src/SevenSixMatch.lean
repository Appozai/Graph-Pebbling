import SevenPileEnd
import SevenRest

/-! # Six donor pairs: at most two even sites can be served

A donor pair at `x` serves an even site `w` when `w` is next to `x`, or when `w = x` (an even pile: dropping one
pebble there also costs one pair and removes one even site). In a loss with five even sites no three pairs serve three
different even sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Remove one pebble at `x`. -/
def shave (B : Board V) (x : V) : Board V := fun v => if v = x then B v - 1 else B v

/-- Fill the even site `w` from the pair site `x`. -/
def serve (B : Board V) (x w : V) : Board V := if x = w then shave B x else hop B x w

def Serves (G : Graph V) (B : Board V) (x w : V) : Prop :=
  2 ≤ B x ∧ B w % 2 = 0 ∧ (x = w ∨ G.adj x w)

theorem shave_count {B : Board V} {x : V} (px : 2 ≤ B x) (ev : B x % 2 = 0) :
    pairSum G (shave B x) + 1 = pairSum G B ∧ oddCount G (shave B x) = oddCount G B + 1 := by
  have half : pairSum G (shave B x) + 1 = pairSum G B := by
    have eq : addBoard (halfFloor (shave B x)) (single x 1) = halfFloor B := by
      funext v
      by_cases vx : v = x
      · subst vx; simp only [addBoard,halfFloor,single,shave,if_true]; omega
      · simp only [addBoard,halfFloor,single,shave,if_neg vx]; omega
    have m := mass_add G (halfFloor (shave B x)) (single x 1)
    rw [eq,mass_single] at m
    exact m.symm
  have one : mass G (shave B x) + 1 = mass G B := by
    have eq : addBoard (shave B x) (single x 1) = B := by
      funext v
      by_cases vx : v = x
      · subst vx; simp only [addBoard,single,shave,if_true]; omega
      · simp only [addBoard,single,shave,if_neg vx]; omega
    have m := mass_add G (shave B x) (single x 1)
    rw [eq,mass_single] at m
    exact m.symm
  have e1 := mass_eq_two_pairSum_add_odd G B
  have e2 := mass_eq_two_pairSum_add_odd G (shave B x)
  exact ⟨half,by omega⟩

/-- Serving keeps the loss, keeps pairs plus odd sites, and removes one even site. -/
theorem serve_keep {B : Board V} {x w : V} (h : Serves G B x w) (fail : ¬ Delivers G B r 2) :
    ¬ Delivers G (serve B x w) r 2 ∧
      oddCount G (serve B x w) + pairSum G (serve B x w) = oddCount G B + pairSum G B ∧
      evenCount G (serve B x w) + 1 = evenCount G B := by
  obtain ⟨px,ev,a⟩ := h
  have e1 := evenCount_add_oddCount G B
  have e2 := evenCount_add_oddCount G (serve B x w)
  by_cases e : x = w
  · subst e
    have eq : serve B x x = shave B x := by unfold serve; rw [if_pos rfl]
    rw [eq] at e2 ⊢
    obtain ⟨p,o⟩ := shave_count (G:=G) px ev
    refine ⟨fun d => fail (delivers_mono G (fun v => ?_) d),by omega,by omega⟩
    unfold shave; split <;> omega
  · have eq : serve B x w = hop B x w := by unfold serve; rw [if_neg e]
    rw [eq] at e2 ⊢
    obtain ⟨re,p,o⟩ := fill_hop (a.resolve_left e) px ev
    exact ⟨fails_after re fail,by omega,by omega⟩

theorem serve_at {B : Board V} {x w v : V} : serve B x w v =
    if x = w then (if v = x then B v - 1 else B v) else
      (if v = x then B v - 2 else if v = w then B v + 1 else B v) := by
  unfold serve
  by_cases e : x = w
  · rw [if_pos e,if_pos e]; rfl
  · rw [if_neg e,if_neg e]; rfl

/-- **No three.** -/
theorem no_three (c : Connected G) (d : Within G r) (hk : IsKConnected G 2) {B : Board V}
    (fail : ¬ Delivers G B r 2) (h : piRooted G c r 1 + 1 ≤ oddCount G B + pairSum G B)
    (five : evenCount G B ≤ 5) {x1 x2 x3 w1 w2 w3 : V} (s1 : Serves G B x1 w1) (s2 : Serves G B x2 w2)
    (s3 : Serves G B x3 w3) (n12 : w1 ≠ w2) (n13 : w1 ≠ w3) (n23 : w2 ≠ w3)
    (m12 : x1 = x2 → 4 ≤ B x1) (m13 : x1 = x3 → 4 ≤ B x1) (m23 : x2 = x3 → 4 ≤ B x2)
    (m : x1 = x2 → x2 = x3 → 6 ≤ B x1) : False := by
  obtain ⟨p1,e1,a1⟩ := s1; obtain ⟨p2,e2,a2⟩ := s2; obtain ⟨p3,e3,a3⟩ := s3
  obtain ⟨f1,k1,c1⟩ := serve_keep ⟨p1,e1,a1⟩ fail
  have t2 : Serves G (serve B x1 w1) x2 w2 := by
    refine ⟨?_,?_,a2⟩
    · rw [serve_at]
      by_cases i : x1 = x2
      · have := m12 i; subst i; simp only [if_true]; split <;> omega
      · rw [if_neg (Ne.symm i),if_neg (Ne.symm i)]; split
        · omega
        · split <;> omega
    · rw [serve_at,if_neg (Ne.symm n12)]
      by_cases j : x1 = w1
      · rw [if_pos j,if_neg (fun q => n12 (j.symm.trans q.symm))]; exact e2
      · rw [if_neg j]; split <;> omega
  obtain ⟨f2,k2,c2⟩ := serve_keep t2 f1
  have t3 : Serves G (serve (serve B x1 w1) x2 w2) x3 w3 := by
    refine ⟨?_,?_,a3⟩
    · rw [serve_at]
      simp only [serve_at (B:=B)]
      by_cases i : x3 = x1
      · by_cases j : x3 = x2
        · have := m (i.symm.trans j) j.symm
          subst i; subst j
          simp only [if_true]
          split <;> split <;> omega
        · have := m13 i.symm
          subst i
          simp only [if_true,if_neg j]
          split <;> split <;> try omega
          all_goals split <;> omega
      · by_cases j : x3 = x2
        · have := m23 j.symm
          subst j
          simp only [if_true,if_neg i]
          split <;> split <;> try omega
          all_goals split <;> omega
        · simp only [if_neg i,if_neg j]
          split <;> split <;> try omega
          all_goals split <;> try omega
          all_goals split <;> omega
    · rw [serve_at]
      simp only [serve_at (B:=B),if_neg (Ne.symm n13),if_neg (Ne.symm n23)]
      by_cases i : w3 = x1
      · by_cases j : w3 = x2
        · subst i; subst j
          simp only [if_true,if_neg n13.symm,if_neg n23.symm]
          omega
        · subst i
          simp only [if_true,if_neg j,if_neg n13.symm]
          split <;> omega
      · by_cases j : w3 = x2
        · subst j
          simp only [if_true,if_neg i,if_neg n23.symm]
          split <;> omega
        · simp only [if_neg i,if_neg j]
          split <;> split <;> omega
  obtain ⟨f3,k3,c3⟩ := serve_keep t3 f2
  have q := even_ge_three c d hk (Reach.refl _) f3 (by omega)
  omega
end Seven
#print axioms Seven.no_three
