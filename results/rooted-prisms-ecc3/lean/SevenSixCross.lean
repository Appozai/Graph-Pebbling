import SevenSixRootAll

/-! # Shape 6B, all three groups in one part with no edge to the root: single-exit sets

    `Sext.cross`  : two disjoint ways from the pairs of `k` to the doors `i` and `j` give two wins, also when a way runs through a hub.
    `All.sep`     : so one site `c` of the part separates both pairs of `k` from the two other doors.

    Correction to the plan in `SevenSixPrice`: with `z` open, a single-exit set need not touch `z`, so three pairs, one in each
    set, do not beat the price there. Two pairs in one set and one pair in another set, whose exit is empty, do. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k : Fin 3}

variable (Q)
/-- All groups in one part, no edge to the root, no two wins. -/
structure All : Prop where
  hub : ∀ i, Q.K 0 (Q.h i)
  nr : ∀ u, Q.K 0 u → ¬ G.adj u r
  no : ¬ Delivers G C r 2
variable {Q}

theorem All.own (A : Q.All) {x : V} (o : Q.Own i x) : Q.K 0 x := (A.hub i).step (G.symm o.hub) o.O

theorem enterh (i : Fin 3) {S : V → Prop} {x : V} (sh : S (Q.h i)) (w : Way G S (Q.h i) x) :
    Can G (onSet S ⊞ (Q.u i ⊞ single x 2)) (single r 1) :=
  wider (Q.feed i (S := fun v => S v ∧ v ≠ Q.h i) (fun h => h.2 rfl) (way_send (way_not_mem w) fun h => h.2 rfl))
    (fun v h => h.elim (fun h => h.1) fun h => h ▸ sh) fun v => Nat.le_refl _

theorem enterd (i : Fin 3) {S : V → Prop} {x : V} (SO : ∀ v, S v → Q.O v) (w : Way G S (Q.d i) x) :
    Can G (onSet (fun v => S v ∨ v = Q.h i) ⊞ (Q.u i ⊞ single x 2)) (single r 1) := by
  rcases way_hit (Q.h i) w with w | ⟨sh, w⟩
  · exact wider (Q.feedd (Q.ownA i) (S := fun v => S v ∧ v ≠ Q.h i) (fun h => h.2 rfl) (way_send w fun h => Q.Od i (SO _ h.1)))
      (fun v h => h.imp (fun h => h.1) id) fun v => by have := (Q.ownA i).le v; simp only [addBoard]; omega
  · exact wider (enterh i sh (way_mono w fun v h => h.1)) (fun v h => .inl h) fun v => Nat.le_refl _

theorem feedd2 {S : V → Prop} {U Y : Board V} (nh : ¬ S (Q.h j)) (arr : Can G (onSet S ⊞ U) (single (Q.d j) 1 ⊞ Y)) :
    Can G (onSet (fun v => S v ∨ v = Q.h j) ⊞ (Q.u j ⊞ U)) (single r 1 ⊞ Y) := by
  have p := par (T := fun v => v = Q.h j) (fun v s (e : v = Q.h j) => nh (e ▸ s)) arr (Q.hub1 (Q.ownA j))
  refine (wider p (fun v h => h) (W := Q.u j ⊞ U) fun v => ?_).trans (((Q.door_r j).left Y).more fun v => ?_)
  · have := (Q.ownA j).le v; simp only [addBoard]; omega
  · simp only [addBoard]; omega

/-- One way runs through the hub `i` on its way to the door `j`. -/
theorem cross_hard (A : Q.All) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {P₁ P₂ N : V → Prop} {x y : V} (K₁ : ∀ v, P₁ v → Q.K 0 v) (K₂ : ∀ v, P₂ v → Q.K 0 v)
    (KN : ∀ v, N v → Q.K 0 v) (dis : ∀ v, P₁ v → P₂ v → False) (n₁ : ∀ v, N v → P₁ v → False) (n₂ : ∀ v, N v → P₂ v → False) (nj : ¬ N (Q.h j))
    (fu : Can G (onSet N ⊞ Q.u k) (single x 2 ⊞ single y 2)) (w₁ : Way G P₁ (Q.d i) x) (w₂ : Way G P₂ (Q.d j) y) (hj : ¬ P₁ (Q.h j))
    (na : ¬ Way G (fun v => P₂ v ∧ v ≠ Q.h i) (Q.d j) y) : False := by
  obtain ⟨hi, wy⟩ := (way_hit (Q.h i) w₂).resolve_left na
  have wy' : Way G (fun v => P₂ v ∧ v ≠ Q.h j) (Q.h i) y := by
    rcases way_hit (Q.h j) wy with w | ⟨sj, w⟩
    · exact way_mono w fun v h => ⟨h.1.1, h.2⟩
    · exact (na ((way_mono w fun v h => h.1).snoc sj (Q.hd j))).elim
  have out : ∃ t, (t = Q.d j ∨ t = Q.h j) ∧ Way G (fun v => P₂ v ∧ v ≠ Q.h j) t (Q.h i) := by
    have w := ((way_hit (Q.h i) w₂.rev).resolve_left fun w => na w.rev).2.rev
    rcases way_hit (Q.h j) w with w | ⟨sj, w⟩
    · exact ⟨_, .inl rfl, way_mono w fun v h => ⟨h.1.1, h.2⟩⟩
    · exact ⟨_, .inr rfl, way_mono w fun v h => ⟨h.1.1, h.2⟩⟩
  obtain ⟨t, ht, w⟩ := out
  have mh : P₂ (Q.h i) ∧ Q.h i ≠ Q.h j := ⟨hi, Q.hh i j ij⟩
  obtain ⟨e, je, et⟩ := way_to_join w mh
  have nt : ¬ (P₂ t ∧ t ≠ Q.h j) := fun h => ht.elim (fun e => Q.Od j (e ▸ (K₂ t h.1).odd)) h.2
  have f := Q.fork_out i (M := fun v => P₂ v ∧ v ≠ Q.h j) mh wy' je et nt
  have g := way_send w₁ fun h => Q.Od i (K₁ _ h).odd
  have p := (par (fun v a (b : P₂ v ∧ v ≠ Q.h j) => dis v a b.1) g f).less (U := single t 1 ⊞ (single (Q.d i) 1 ⊞ single (Q.d i) 1)) fun v => by simp only [addBoard]; omega
  have nh : ¬ (P₁ (Q.h j) ∨ P₂ (Q.h j) ∧ Q.h j ≠ Q.h j) := fun h => h.elim hj fun h => h.2 rfl
  have q : Can G (onSet (fun v => (P₁ v ∨ P₂ v ∧ v ≠ Q.h j) ∨ v = Q.h j) ⊞ (Q.u j ⊞ (single x 2 ⊞ (Q.u i ⊞ single y 2)))) (single r 1 ⊞ (single (Q.d i) 1 ⊞ single (Q.d i) 1)) := by
    rcases ht with e | e
    · subst e; exact feedd2 nh p
    · subst e; exact feed2 nh p
  have two : Can G (onSet (fun v => (P₁ v ∨ P₂ v ∧ v ≠ Q.h j) ∨ v = Q.h j) ⊞ ((Q.u i ⊞ Q.u j) ⊞ (single x 2 ⊞ single y 2))) (single r 1 ⊞ single r 1) :=
    ((q.trans (((Q.door_r i).left (single r 1)).more fun v => by simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega).less fun v => by
      simp only [addBoard]; omega
  refine A.no (Q.finish ij ik jk (fun v h => ?_) (fun v => ?_) (Seven.fuel fu two fun v a b => ?_))
  · rcases h with h | (h | h) | h
    · exact (KN v h).odd
    · exact (K₁ v h).odd
    · exact (K₂ v h.1).odd
    · exact h ▸ Q.Oh j
  · simp only [addBoard]; omega
  · rcases b with (b | b) | b
    · exact n₁ v a b
    · exact n₂ v a b.1
    · exact nj (b ▸ a)

/-- **Two disjoint ways to two other doors: two wins.** -/
theorem cross (A : Q.All) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {P₁ P₂ N : V → Prop} {x y : V} (K₁ : ∀ v, P₁ v → Q.K 0 v) (K₂ : ∀ v, P₂ v → Q.K 0 v)
    (KN : ∀ v, N v → Q.K 0 v) (dis : ∀ v, P₁ v → P₂ v → False) (n₁ : ∀ v, N v → P₁ v → False) (n₂ : ∀ v, N v → P₂ v → False) (ni : ¬ N (Q.h i)) (nj : ¬ N (Q.h j))
    (fu : Can G (onSet N ⊞ Q.u k) (single x 2 ⊞ single y 2)) (w₁ : Way G P₁ (Q.d i) x) (w₂ : Way G P₂ (Q.d j) y) : False := by
  have fu' : Can G (onSet N ⊞ Q.u k) (single y 2 ⊞ single x 2) := fu.less fun v => by simp only [addBoard]; omega
  have pay : ∀ {S : V → Prop} {W : Board V}, (∀ v, S v → P₁ v ∨ P₂ v ∨ v = Q.h i ∨ v = Q.h j) → (∀ v, W v ≤ Q.u i v + Q.u j v) →
      Can G (onSet S ⊞ (W ⊞ (single x 2 ⊞ single y 2))) (single r 1 ⊞ single r 1) → False := fun {S W} SP le c => by
    refine A.no (Q.finish ij ik jk (fun v h => ?_) (fun v => ?_) (Seven.fuel fu c fun v a b => ?_))
    · rcases h with h | h
      · exact (KN v h).odd
      · rcases SP v h with h | h | h | h
        · exact (K₁ v h).odd
        · exact (K₂ v h).odd
        · exact h ▸ Q.Oh i
        · exact h ▸ Q.Oh j
    · have := le v; simp only [addBoard]; omega
    · rcases SP v b with h | h | h | h
      · exact n₁ v a h
      · exact n₂ v a h
      · exact ni (h ▸ a)
      · exact nj (h ▸ a)
  by_cases a₂ : Way G (fun v => P₂ v ∧ v ≠ Q.h i) (Q.d j) y
  · by_cases a₁ : Way G (fun v => P₁ v ∧ v ≠ Q.h j) (Q.d i) x
    · have p := par (fun v a b => ?_) (enterd i (fun v h => (K₁ v h.1).odd) a₁) (enterd j (fun v h => (K₂ v h.1).odd) a₂)
      · exact pay (S := fun v => (P₁ v ∧ v ≠ Q.h j ∨ v = Q.h i) ∨ P₂ v ∧ v ≠ Q.h i ∨ v = Q.h j) (W := Q.u i ⊞ Q.u j) (fun v h => h.elim (fun h => h.elim (fun h => .inl h.1) fun h => .inr (.inr (.inl h))) fun h => h.elim (fun h => .inr (.inl h.1)) fun h => .inr (.inr (.inr h)))
          (fun v => Nat.le_refl _) (p.more fun v => by simp only [addBoard]; omega)
      · rcases a with a | a <;> rcases b with b | b
        · exact dis v a.1 b.1
        · exact a.2 b
        · exact b.2 a
        · exact Q.hh i j ij (a.symm.trans b)
    · exact cross_hard A ij.symm jk ik (P₁ := fun v => P₂ v ∧ v ≠ Q.h i) (P₂ := P₁) (fun v h => K₂ v h.1) K₁ KN (fun v a b => dis v b a.1) (fun v a b => n₂ v a b.1) n₁ ni fu' a₂ w₁ (fun h => h.2 rfl) a₁
  · by_cases a₁ : Way G (fun v => P₁ v ∧ v ≠ Q.h j) (Q.d i) x
    · exact cross_hard A ij ik jk (P₁ := fun v => P₁ v ∧ v ≠ Q.h j) (P₂ := P₂) (fun v h => K₁ v h.1) K₂ KN (fun v a b => dis v a.1 b) (fun v a b => n₁ v a b.1) n₂ nj fu a₁ w₂ (fun h => h.2 rfl) a₂
    · obtain ⟨hj, wj⟩ := (way_hit (Q.h j) w₁).resolve_left a₁
      obtain ⟨hi, wi⟩ := (way_hit (Q.h i) w₂).resolve_left a₂
      have p := par dis (enterh j hj (way_mono wj fun v h => h.1)) (enterh i hi (way_mono wi fun v h => h.1))
      exact pay (S := fun v => P₁ v ∨ P₂ v) (W := Q.u i ⊞ Q.u j) (fun v h => h.elim .inl fun h => .inr (.inl h)) (fun v => Nat.le_refl _) (p.more fun v => by simp only [addBoard]; omega)

variable (Q)
/-- What the pairs of `k` reach in the part without `c`. -/
def X (k : Fin 3) (c v : V) : Prop := Join G (fun v => Q.K 0 v ∧ v ≠ c) (Q.a k) v ∨ Join G (fun v => Q.K 0 v ∧ v ≠ c) (Q.b k) v
/-- `c` separates the pairs of `k` from the doors of the two other groups. -/
structure Sep (k : Fin 3) (c : V) : Prop where
  kc : Q.K 0 c
  na : c ≠ Q.a k
  nb : c ≠ Q.b k
  off : ∀ i, i ≠ k → ∀ u, Q.X k c u → ¬ G.adj u (Q.d i)
variable {Q}

theorem way_back {S : V → Prop} {a b t : V} (j : Join G S a b) (w : Way G S t b) : Way G S t a := (way_ext w.rev j.symm).rev

theorem others (k : Fin 3) : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert k; decide

theorem Sep.of (A : Q.All) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {q : V} (kq : Q.K 0 q) (na : q ≠ Q.a k) (nb : q ≠ Q.b k)
    (nw : ∀ x l, Q.Own k x → (l = i ∨ l = j) → ¬ Way G (fun v => Q.K 0 v ∧ v ≠ q) (Q.d l) x) : Q.Sep k q :=
  ⟨kq, na, nb, fun l lk u hu e => by
    have hl : l = i ∨ l = j := (three_idx ij ik jk l).elim .inl fun h => h.elim .inr fun h => absurd h lk
    exact hu.elim (fun h => nw _ l (Q.ownA k) hl (join_way h e)) fun h => nw _ l (Q.ownB k) hl (join_way h e)⟩

/-- One pair of `k` cannot leave without the site `x` of the other pair. -/
theorem sep_one (A : Q.All) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {x y : V} (o : Q.Own k x) (o' : Q.Own k y) (sum : ∀ v, single x 2 v + single y 2 v = Q.u k v)
    (cov : ∀ v, Q.Own k v → v = x ∨ v = y) (bl : y = x ∨ ∀ l, (l = i ∨ l = j) → ¬ Way G (fun v => Q.K 0 v ∧ v ≠ x) (Q.d l) y) : ∃ c, Q.Sep k c := by
  classical
  have kx := A.own o
  have ky := A.own o'
  obtain ⟨B, hB⟩ : ∃ B : V → Prop, ∀ v, B v ↔ y ≠ x ∧ Join G (fun v => Q.K 0 v ∧ v ≠ x) y v := ⟨_, fun _ => Iff.rfl⟩
  have BK : ∀ v, B v → Q.K 0 v ∧ v ≠ x := fun v h => ((hB v).1 h).2.last
  have Bs : ∀ u v, B u → G.adj u v → Q.K 0 v → v ≠ x → B v := fun u v h e k n => (hB v).2 ⟨((hB u).1 h).1, ((hB u).1 h).2.tail e ⟨k, n⟩⟩
  have Bd : ∀ l, (l = i ∨ l = j) → ∀ c, B c → ¬ Way G (fun v => Q.K 0 v ∧ v ≠ x) (Q.d l) c := fun l hl c hc w =>
    (bl.resolve_left ((hB c).1 hc).1) l hl (way_back ((hB c).1 hc).2 w)
  have Bh : ∀ l, (l = i ∨ l = j) → ¬ B (Q.h l) := fun l hl h => Bd l hl _ h (.edge (Q.hd l))
  have fu : Can G (onSet (fun v => B v ∨ v = x) ⊞ Q.u k) (single x 2 ⊞ single x 2) := by
    by_cases e : y = x
    · refine ((Can.refl (single x 2 ⊞ single y 2)).more fun v => ?_).less fun v => ?_
      · have := sum v; simp only [addBoard] at this ⊢; omega
      · rw [e]; exact Nat.le_refl _
    · have w : Way G B x y := by
        have w := way_not_mem (join_way (K.inside ky (A.hub k)) (G.symm o.hub))
        obtain ⟨t, jt, e'⟩ := way_to_join w ⟨ky, e⟩
        exact join_way ((Join.in_comp jt (.refl ⟨ky, e⟩)).mono fun v h => (hB v).2 ⟨e, h⟩) e'
      have s := (way_send w fun h => (BK _ h).2 rfl).add (Can.refl (G := G) (single x 3))
      refine (s.more fun v => ?_).less fun v => ?_
      · have s₁ := sum v
        have bx : ¬ B x := fun h => (BK _ h).2 rfl
        simp only [addBoard, onSet, single] at s₁ ⊢
        by_cases h : v = x
        · subst h; simp [bx] at s₁ ⊢; omega
        · by_cases b : B v <;> simp [b, h] at s₁ ⊢ <;> omega
      · simp only [addBoard, single]; split <;> omega
  by_cases H : ∀ q, q ≠ x → Avoid G (Q.K 0) (Q.d i) (Q.d j) q x
  · exfalso
    have ex : ∀ l, x ≠ Q.d l := fun l e => Q.Od l (e ▸ kx.odd)
    obtain ⟨P, P', p, p', dis, iP, iP', nP, nP'⟩ := Seven.fork (fun h => Q.Od i h.odd) (fun h => Q.Od j h.odd) (ex i) (ex j) H
    have q := way_off (N := B) p fun c hc w => Bd i (.inl rfl) c hc (way_mono w fun v h => ⟨iP v h, fun e => nP (e ▸ h)⟩)
    have q' := way_off (N := B) p' fun c hc w => Bd j (.inr rfl) c hc (way_mono w fun v h => ⟨iP' v h, fun e => nP' (e ▸ h)⟩)
    have ni : ∀ l, (l = i ∨ l = j) → ¬ (B (Q.h l) ∨ Q.h l = x) := fun l hl h => h.elim (Bh l hl) fun h => o.ne_hub l h.symm
    exact cross A ij ik jk (fun v h => iP v h.1) (fun v h => iP' v h.1) (fun v h => h.elim (fun h => (BK v h).1) fun h => h ▸ kx) (fun v a b => dis v a.1 b.1)
      (fun v a b => a.elim b.2 fun a => nP (a ▸ b.1)) (fun v a b => a.elim b.2 fun a => nP' (a ▸ b.1)) (ni i (.inl rfl)) (ni j (.inr rfl)) fu q q'
  · obtain ⟨q, hq⟩ := Classical.not_forall.1 H
    obtain ⟨qx, hq⟩ := Classical.not_imp.1 hq
    have n : ∀ l, (l = i ∨ l = j) → Q.d l ≠ q → ¬ Way G (fun v => Q.K 0 v ∧ v ≠ q) (Q.d l) x := fun l hl e w => by
      rcases hl with h | h <;> subst h
      · exact hq (.inl ⟨e, w⟩)
      · exact hq (.inr ⟨e, w⟩)
    have kq : Q.K 0 q := Classical.byContradiction fun nk => by
      have w : ∀ l, Way G (fun v => Q.K 0 v ∧ v ≠ q) (Q.d l) x := fun l => way_mono (kx.way (A.hub l) (Q.hd l)) fun v h => ⟨h, fun e => nk (e ▸ h)⟩
      by_cases e : Q.d i = q
      · exact n j (.inr rfl) (fun e' => Q.dd i j ij (e.trans e'.symm)) (w j)
      · exact n i (.inl rfl) e (w i)
    have dq : ∀ l, Q.d l ≠ q := fun l e => Q.Od l (e ▸ kq.odd)
    have Bq : ¬ B q := fun h => by
      have s := (kx.inside (A.hub i)).skip (U := B) (q := x) (fun h => (BK _ h).2 rfl) (Bh i (.inl rfl)) fun a b ka na ab hb =>
        Classical.byContradiction fun ne => na (Bs b a hb (G.symm ab) ka ne)
      exact n i (.inl rfl) (dq i) (way_mono (join_way s (Q.hd i)) fun v k => ⟨k.1, fun e => k.2 (e ▸ h)⟩)
    have qy : q ≠ y := fun e => by
      by_cases yx : y = x
      · exact qx (e.trans yx)
      · exact Bq (e ▸ (hB y).2 ⟨yx, .refl ⟨ky, yx⟩⟩)
    have nw : ∀ v l, Q.Own k v → (l = i ∨ l = j) → ¬ Way G (fun v => Q.K 0 v ∧ v ≠ q) (Q.d l) v := fun v l ov hl w => by
      rcases cov v ov with e | e
      · exact n l hl (dq l) (e ▸ w)
      · subst e
        by_cases yx : v = x
        · exact n l hl (dq l) (yx ▸ w)
        · have w₀ := way_not_mem (join_way (K.inside ky (A.hub k)) (G.symm o.hub))
          obtain ⟨t, jt, e'⟩ := way_to_join w₀ ⟨ky, yx⟩
          have jt' : Join G (fun v => Q.K 0 v ∧ v ≠ q) v t := (Join.in_comp jt (.refl ⟨ky, yx⟩)).mono fun u h => ⟨h.last.1, fun e => Bq (e ▸ (hB u).2 ⟨yx, h⟩)⟩
          exact n l hl (dq l) (way_back (jt'.tail e' ⟨kx, qx.symm⟩).symm w)
    have own : ∀ v, Q.Own k v → q ≠ v := fun v ov e => (cov v ov).elim (fun h => qx (e.trans h)) fun h => qy (e.trans h)
    exact ⟨q, Sep.of A ij ik jk kq (own _ (Q.ownA k)) (own _ (Q.ownB k)) nw⟩

/-- **One site separates the pairs of `k` from the two other doors.** -/
theorem All.sep (A : Q.All) (k : Fin 3) : ∃ c, Q.Sep k c := by
  classical
  obtain ⟨i, j, ij, ik, jk⟩ := others k
  have ka := A.own (Q.ownA k)
  have kb := A.own (Q.ownB k)
  have ev : ∀ l, Q.d l ≠ Q.a k ∧ Q.d l ≠ Q.b k := fun l => ⟨fun e => Q.Od l (e ▸ ka.odd), fun e => Q.Od l (e ▸ kb.odd)⟩
  obtain ⟨S, hS⟩ : ∃ S : V → Prop, ∀ v, S v ↔ (Q.K 0 v ∨ v = Q.d i ∨ v = Q.d j) ∧ v ≠ Q.a k ∧ v ≠ Q.b k := ⟨_, fun _ => Iff.rfl⟩
  have Sd : ∀ l, (l = i ∨ l = j) → S (Q.d l) := fun l hl => (hS _).2 ⟨.inr (by rcases hl with e | e <;> subst e <;> simp), ev l⟩
  have rK : ¬ Q.K 0 r := fun h => h.odd.1 rfl
  by_cases H : ∀ q, q ≠ r → Avoid G S (Q.a k) (Q.b k) q r
  · exfalso
    have ra : r ≠ Q.a k := (Q.ownA k).O.1.symm
    have rb : r ≠ Q.b k := (Q.ownB k).O.1.symm
    obtain ⟨P, P', p, p', dis, iP, iP', nP, nP'⟩ := Seven.fork (fun h => ((hS _).1 h).2.1 rfl) (fun h => ((hS _).1 h).2.2 rfl) ra rb H
    have exit : ∀ {P : V → Prop} {x : V}, (∀ v, P v → S v) → Q.K 0 x → Way G P x r → ∃ l, (l = i ∨ l = j) ∧ P (Q.d l) ∧ Way G (fun v => P v ∧ Q.K 0 v) (Q.d l) x := fun {P x} iP kx p => by
      obtain ⟨y, ny, hy, w⟩ := way_rim p.rev kx rK
      rcases hy with e | py
      · subst e
        obtain ⟨s, hs, u, hu, us⟩ := K.leave w kx rK
        rcases hs with e | e
        · exact (A.nr u hu (e ▸ us)).elim
        · exact (e.2 e.1.2.odd).elim
      · rcases ((hS y).1 (iP y py)).1 with h | h | h
        · exact absurd h ny
        · subst h; exact ⟨i, .inl rfl, py, w⟩
        · subst h; exact ⟨j, .inr rfl, py, w⟩
    obtain ⟨l, hl, pl, w⟩ := exit iP ka p
    obtain ⟨l', hl', pl', w'⟩ := exit iP' kb p'
    have ll : l ≠ l' := fun e => dis _ pl (e ▸ pl')
    have lk : ∀ {l}, (l = i ∨ l = j) → l ≠ k := fun h => h.elim (fun e => e ▸ ik) fun e => e ▸ jk
    exact cross A ll (lk hl) (lk hl') (N := fun _ => False) (fun v h => h.2) (fun v h => h.2) (fun v h => h.elim) (fun v a b => dis v a.1 b.1) (fun v a => a.elim) (fun v a => a.elim) id id
      ((Can.refl (single (Q.a k) 2 ⊞ single (Q.b k) 2)).more fun v => by simp only [addBoard, Sext.u]; omega) w w'
  · obtain ⟨q, hq⟩ := Classical.not_forall.1 H
    obtain ⟨qr, hq⟩ := Classical.not_imp.1 hq
    have na : Q.a k ≠ q → ¬ Way G (fun v => S v ∧ v ≠ q) (Q.a k) r := fun e w => hq (.inl ⟨e, w⟩)
    have nb : Q.b k ≠ q → ¬ Way G (fun v => S v ∧ v ≠ q) (Q.b k) r := fun e w => hq (.inr ⟨e, w⟩)
    have two : ∀ {x l}, (l = i ∨ l = j) → Way G (fun v => Q.K 0 v ∧ v ≠ q) (Q.d l) x → Q.d l ≠ q → Q.a k ≠ q → Q.b k ≠ q → Q.Own k x → False := fun {x l} hl w dq aq bq ox => by
      have w' : Way G (fun v => (Q.K 0 v ∧ v ≠ q) ∨ v = Q.d l) r x := (way_mono w fun v h => .inl h).snoc (.inr rfl) (Q.dr l)
      obtain ⟨y, hy, w''⟩ := first_hit (T := Q.Own k) ox w'.rev
      have w₃ : Way G (fun v => S v ∧ v ≠ q) y r := way_mono w'' fun v h => by
        have ab : v ≠ Q.a k ∧ v ≠ Q.b k := ⟨fun e => h.2 (.inl e), fun e => h.2 (.inr e)⟩
        rcases h.1 with g | g
        · exact ⟨(hS v).2 ⟨.inl g.1, ab⟩, g.2⟩
        · subst g; exact ⟨Sd l hl, dq⟩
      rcases hy with e | e
      · exact na aq (e ▸ w₃)
      · exact nb bq (e ▸ w₃)
    have block : ∀ {x y : V}, Q.Own k x → (∀ v, v ≠ x → v ≠ y → v ≠ Q.a k ∧ v ≠ Q.b k) → q = x → (y ≠ q → ¬ Way G (fun v => S v ∧ v ≠ q) y r) →
        y = x ∨ ∀ l, (l = i ∨ l = j) → ¬ Way G (fun v => Q.K 0 v ∧ v ≠ x) (Q.d l) y := fun {x y} ox cov qx n => by
      by_cases yx : y = x
      · exact .inl yx
      · refine .inr fun l hl w => n (fun e => yx (e.trans qx)) ?_
        have w' : Way G (fun v => S v ∧ v ≠ q) (Q.d l) y := way_mono w.simple fun v h => ⟨(hS v).2 ⟨.inl h.1.1, cov v h.1.2 h.2⟩, fun e => h.1.2 (e.trans qx)⟩
        exact (w'.snoc ⟨Sd l hl, fun e => Q.Od l ((e.trans qx) ▸ ox.O)⟩ (Q.dr l)).rev
    by_cases qa : q = Q.a k
    · exact sep_one A ij ik jk (Q.ownA k) (Q.ownB k) (fun v => rfl) (fun v h => h) (block (Q.ownA k) (fun v a b => ⟨a, b⟩) qa nb)
    by_cases qb : q = Q.b k
    · exact sep_one A ij ik jk (Q.ownB k) (Q.ownA k) (fun v => by simp only [Sext.u, addBoard]; omega) (fun v h => h.symm) (block (Q.ownB k) (fun v a b => ⟨b, a⟩) qb na)
    have kq : Q.K 0 q := Classical.byContradiction fun nk => by
      have w : ∀ l, Way G (fun v => Q.K 0 v ∧ v ≠ q) (Q.d l) (Q.a k) := fun l => way_mono (ka.way (A.hub l) (Q.hd l)) fun v h => ⟨h, fun e => nk (e ▸ h)⟩
      by_cases e : Q.d i = q
      · exact two (.inr rfl) (w j) (fun e' => Q.dd i j ij (e.trans e'.symm)) (fun e => qa e.symm) (fun e => qb e.symm) (Q.ownA k)
      · exact two (.inl rfl) (w i) e (fun e => qa e.symm) (fun e => qb e.symm) (Q.ownA k)
    exact ⟨q, Sep.of A ij ik jk kq qa qb fun x l ox hl w => two hl w (fun e => Q.Od l (e ▸ kq.odd)) (fun e => qa e.symm) (fun e => qb e.symm) ox⟩

end Sext
end Seven
#print axioms Seven.Sext.cross
#print axioms Seven.Sext.All.sep
