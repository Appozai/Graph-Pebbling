import SevenLawMain
import SevenTwoFold

/-! # Weight four and the remaining dense-law case -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

namespace TokenFrame
variable {F : TokenFrame G r} {C : Board V}

/-- Next to a self-winning part of a failing board the rest is small: the total weight is at most
    three, or the part alone has weight four and everything else has weight at most zero. -/
theorem self_small (co : Costly G r C) {O M : V → Prop} (cO : F.Closed C O) (lo : F.Loose C O)
    (no : ¬ Delivers G C r 2) (pM : F.Piece C M) (sub : ∀ v, M v → O v)
    (win : Solves G (cut C M) r) :
    F.weight C O ≤ 3 ∨ (F.weight C M = 4 ∧ F.weight C O ≤ 4) := by
  have w1 : F.weight C M ≤ 4 := by
    apply Classical.byContradiction
    intro h
    exact no (delivers_mono cut_le (pM.twice (by omega)))
  have others : ∀ N : V → Prop, F.Piece C N → (∀ v, N v → O v ∧ ¬ M v) → 1 ≤ F.weight C N →
      F.weight C N ≤ 1 ∧ F.weight C M ≤ 2 ∧ ∃ h, F.Arc C N h ∧ M h := by
    intro N pN sN pos
    have dis : ∀ v, M v → ¬ N v := fun v m n => (sN v n).2 m
    have nw : ¬ Solves G (cut C N) r := fun w => no (two_sets dis win w)
    rcases outcome lo pN.closed (fun v n => (sN v n).1) pos with h | ⟨h,a⟩
    · exact absurd h nw
    · have hm : M h := Classical.byContradiction fun k =>
        no (self_arc pM.closed dis win pN.closed a k)
      refine ⟨?_,?_,h,a,hm⟩
      · apply Classical.byContradiction
        intro k; exact nw (pN.wins (by omega))
      · apply Classical.byContradiction
        intro k; exact no (spare_arc pM (by omega) dis a hm)
  apply Classical.byContradiction
  intro big
  have s1 := weight_diff (F := F) (C := C) sub
  have c1 := cO.diff pM.closed
  obtain ⟨N2,p2,u2,q2⟩ := piece_in co c1 (by omega)
  obtain ⟨a2,b2,h2,t2,m2⟩ := others N2 p2 u2 q2
  have s2 := weight_diff (F := F) (C := C) u2
  have c2 := c1.diff p2.closed
  obtain ⟨N3,p3,u3,q3⟩ := piece_in co c2 (by omega)
  obtain ⟨_,_,h3,t3,m3⟩ := others N3 p3 (fun v n => (u3 v n).1) q3
  have d23 : ∀ v, N2 v → ¬ N3 v := fun v a b => (u3 v b).2 a
  have e23 : h2 = h3 := Classical.byContradiction fun ne =>
    no (two_arcs p2.closed p3.closed d23 t2 t3 ne (fun k => (u3 _ k).1.2 m2) fun k => (u2 _ k).2 m3)
  subst e23
  refine no (two_sets ?_ win (arcs_win d23 t2 t3))
  rintro v m (n | n)
  · exact (u2 v n).2 m
  · exact (u3 v n).1.2 m

/-- Among four disjoint arcs two are independent, or three have one target. -/
theorem four_arcs {M : Nat → V → Prop} {h : Nat → V}
    (good : ∀ i, i < 4 → F.Closed C (M i) ∧ F.Arc C (M i) (h i))
    (dis : ∀ i j, i < 4 → j < 4 → i ≠ j → ∀ v, M i v → ¬ M j v) : Delivers G C r 2 := by
  apply Classical.byContradiction
  intro no
  have self : ∀ i, i < 4 → ind (M i (h i)) = 0 := fun i hi => ind_neg (good i hi).2.out
  have row : ∀ i, ind (M 0 (h i)) + ind (M 1 (h i)) + ind (M 2 (h i)) + ind (M 3 (h i)) ≤ 1 := by
    intro i
    exact one_of_four (dis 0 1 (by omega) (by omega) (by omega) _)
      (dis 0 2 (by omega) (by omega) (by omega) _) (dis 0 3 (by omega) (by omega) (by omega) _)
      (dis 1 2 (by omega) (by omega) (by omega) _) (dis 1 3 (by omega) (by omega) (by omega) _)
      (dis 2 3 (by omega) (by omega) (by omega) _)
  have trip : ∀ i j k, i < 4 → j < 4 → k < 4 → i ≠ j → i ≠ k → j ≠ k → h i = h j → ¬ h i = h k := by
    intro i j k hi hj hk ij ik jk e e'
    have A := good i hi
    have B := good j hj
    have D := good k hk
    exact no (three_arcs A.1 B.1 D.1 (dis i j hi hj ij) (dis i k hi hk ik) (dis j k hj hk jk)
      A.2 (e ▸ B.2) (e' ▸ D.2))
  have pair : ∀ i j, i < 4 → j < 4 → i ≠ j → ¬ h i = h j →
      1 ≤ ind (M j (h i)) + ind (M i (h j)) := by
    intro i j hi hj ij c
    by_cases a : M j (h i)
    · rw [ind_pos a]; omega
    · by_cases b : M i (h j)
      · rw [ind_pos b]; omega
      · exact absurd (two_arcs (good i hi).1 (good j hj).1 (dis i j hi hj ij) (good i hi).2
          (good j hj).2 c a b) no
  have z0 := self 0 (by omega)
  have z1 := self 1 (by omega)
  have z2 := self 2 (by omega)
  have z3 := self 3 (by omega)
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have r3 := row 3
  have p01 := pair 0 1 (by omega) (by omega) (by omega)
  have p02 := pair 0 2 (by omega) (by omega) (by omega)
  have p03 := pair 0 3 (by omega) (by omega) (by omega)
  have p12 := pair 1 2 (by omega) (by omega) (by omega)
  have p13 := pair 1 3 (by omega) (by omega) (by omega)
  have p23 := pair 2 3 (by omega) (by omega) (by omega)
  by_cases e01 : h 0 = h 1
  · have n02 := trip 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e01
    have n03 := trip 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e01
    have q02 := p02 n02
    have q03 := p03 n03
    have q12 := p12 fun e => n02 (e01.trans e)
    have q13 := p13 fun e => n03 (e01.trans e)
    rw [← e01] at z1 r1 q12 q13
    by_cases e23 : h 2 = h 3
    · rw [← e23] at z3 r3 q03 q13; omega
    · have q23 := p23 e23; omega
  · have q01 := p01 e01
    by_cases e02 : h 0 = h 2
    · have n03 := trip 0 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e02
      have q03 := p03 n03
      have q12 := p12 fun e => e01 (e02.trans e.symm)
      have q23 := p23 fun e => n03 (e02.trans e)
      rw [← e02] at z2 r2 q12 q23
      by_cases e13 : h 1 = h 3
      · rw [← e13] at z3 r3 q03 q23; omega
      · have q13 := p13 e13; omega
    · have q02 := p02 e02
      by_cases e03 : h 0 = h 3
      · have q13 := p13 fun e => e01 (e03.trans e.symm)
        have q23 := p23 fun e => e02 (e03.trans e.symm)
        rw [← e03] at z3 r3 q13 q23
        by_cases e12 : h 1 = h 2
        · rw [← e12] at z2 r2 q02 q23; omega
        · have q12 := p12 e12; omega
      · have q03 := p03 e03
        by_cases e12 : h 1 = h 2
        · have n13 := trip 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e12
          have q13 := p13 n13
          have q23 := p23 fun e => n13 (e12.trans e)
          omega
        · have q12 := p12 e12
          by_cases e13 : h 1 = h 3
          · have q23 := p23 fun e => e12 (e13.trans e.symm)
            omega
          · have q13 := p13 e13
            by_cases e23 : h 2 = h 3
            · omega
            · have q23 := p23 e23; omega

/-- **Weight outside a maximal sealed set.** A failing board has weight at most three there,
    except for one indecomposable part of weight four with nothing positive next to it. -/
theorem loose_small (co : Costly G r C) {O : V → Prop} (cO : F.Closed C O) (lo : F.Loose C O)
    (no : ¬ Delivers G C r 2) : F.weight C O ≤ 3 ∨
      ∃ M : V → Prop, F.Piece C M ∧ (∀ v, M v → O v) ∧ F.weight C M = 4 ∧ F.weight C O ≤ 4 := by
  by_cases s : ∃ N : V → Prop, F.Piece C N ∧ (∀ v, N v → O v) ∧ Solves G (cut C N) r
  · obtain ⟨N,p,u,w⟩ := s
    rcases self_small co cO lo no p u w with h | ⟨a,b⟩
    · exact Or.inl h
    · exact Or.inr ⟨N,p,u,a,b⟩
  · apply Classical.byContradiction
    intro k
    have four : ((4 : Nat) : Int) ≤ F.weight C O := by
      apply Classical.byContradiction
      intro q; exact k (Or.inl (by omega))
    obtain ⟨M,h,good,dis⟩ := arcs_of co lo (fun N p u w => s ⟨N,p,u,w⟩) 4 O cO (fun _ h => h) four
    exact no (four_arcs (fun i hi => ⟨(good i hi).1,(good i hi).2.1⟩) dis)
end TokenFrame

/-- A board of weight `p+8` that fails two has no win of at most eight pebbles. -/
theorem costly_of_big {p : Nat} (up : HasRootedUpper G r 1 p) {C : Board V} (big : p + 8 ≤ mass G C)
    (no : ¬ Delivers G C r 2) : Costly G r C := by
  intro W le win
  have := light up le win no
  omega

theorem costly_root {C : Board V} (co : Costly G r C) : C r = 0 := by
  apply Classical.byContradiction
  intro h
  have := co (single r 1) (fun v => by by_cases e : v = r <;> simp [single,e]; omega) (lone r 1)
  rw [mass_single] at this; omega

/-- **Heavy case of the one-copy law.** With `q` the sum of the rounded-up halves, `n` the order
    and `p` the price, `3q ≥ 2n+p+10` and `|C| ≥ p+8` give two. -/
theorem twice_of_heavy (c : Connected G) (d : Within G r) {C : Board V}
    (big : piRooted G c r 1 + 8 ≤ mass G C)
    (heavy : 2 * G.order + piRooted G c r 1 + 10 ≤ 3 * (oddCount G C + pairSum G C)) :
    Delivers G C r 2 := by
  apply Classical.byContradiction
  intro no
  have up := (piRooted_spec G c r 1).1
  have co := costly_of_big up big no
  exact no (heavy_twice d co (costly_root co) up heavy)

/-- **Sharper form.** Past `3q ≥ 2n+p+7` a failing board carries one part of weight four. -/
theorem heavy_shape (d : Within G r) {C : Board V} (co : Costly G r C) {p : Nat}
    (up : HasRootedUpper G r 1 p) (no : ¬ Delivers G C r 2)
    (heavy : 2 * G.order + p + 7 ≤ 3 * (oddCount G C + pairSum G C)) (F : TokenFrame G r) :
    ∃ M : V → Prop, F.Piece C M ∧ F.weight C M = 4 := by
  obtain ⟨Q,cl,se,mx⟩ := TokenFrame.exists_core (F := F) (C := C)
  have a := TokenFrame.weight_all (F := F) co (costly_root co)
  have b := TokenFrame.sealed_price co up cl se
  have c := TokenFrame.weight_diff (F := F) (C := C) (A := Q) (B := fun v => v ≠ r)
    fun v q e => cl.root (e ▸ q)
  rcases TokenFrame.loose_small co (O := fun v => v ≠ r ∧ ¬ Q v) (TokenFrame.closed_all.diff cl)
    (fun N cN sub ne => mx N cN (fun v q n => (sub v n).2 q) ne) no with h | ⟨M,p,_,w,_⟩
  · omega
  · exact ⟨M,p,w⟩

/-- Intermediate branch predicate: The dense law in its remaining range: `3q ≤ 2n+p+9`. With `s = q-p` and `d = p-n` this is
    `2d+3s ≤ 9`, that is `(s=1, d≤3)`, `(s=2, d≤1)` or `(s=3, d=0)`. -/
def LeanDense : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 →
    ∀ C : Board V, piRooted G c r 1 + 8 ≤ mass G C →
      piRooted G c r 1 + 1 ≤ oddCount G C + pairSum G C →
      3 * (oddCount G C + pairSum G C) ≤ 2 * G.order + piRooted G c r 1 + 9 → Delivers G C r 2

/-- **Reduction of the dense law.** -/
theorem dense_of_lean (h : LeanDense) : DenseTwoFold := by
  intro V _ G c r d k C big half
  by_cases heavy : 2 * G.order + piRooted G c r 1 + 10 ≤ 3 * (oddCount G C + pairSum G C)
  · exact twice_of_heavy c d big heavy
  · exact h V G c r d k C big half (by omega)

theorem goal_of_lean_and_core (law : LeanDense) (core : Core) : Goal :=
  goal_of_dense_and_core (dense_of_lean law) core

/-- **Prism form.** A loss at total `2p` with defect at least eight has `2(p-n)+3s ≤ 9`, where
    `s` is the surplus of the donor. -/
theorem prism_loss_lean (c : Connected G) (d : Within G r) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1)) :
    3 * (oddCount G B + pairSum G B) ≤ 2 * G.order + piRooted G c r 1 + 9 := by
  have gap := gap_pos (piRooted_spec G c r 1).1 bad big
  apply Classical.byContradiction
  intro far
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  exact drop_fails bad (twice_of_heavy c d (by omega) (by omega))
end Seven
#print axioms Seven.twice_of_heavy
#print axioms Seven.heavy_shape
#print axioms Seven.goal_of_lean_and_core
#print axioms Seven.prism_loss_lean
