import SevenLawEnd

/-! # Shape of every failing board

No lower bound on the board is used beyond "no win of at most eight pebbles", so this covers all
values of the order, the price, the surplus and the number of pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

namespace TokenFrame
variable {F : TokenFrame G r} {C : Board V}

theorem leaves {O N : V → Prop} (lo : F.Loose C O) (cN : F.Closed C N) (sub : ∀ v, N v → O v)
    (ne : ∃ v, N v) : Solves G (cut C N) r ∨ ∃ h, F.Arc C N h := by
  rcases exit cN (lo N cN sub ne) with h | ⟨y,b,ny,d⟩
  · exact Or.inl h
  · exact Or.inr ⟨y,b,ny,d⟩

/-- Three disjoint loose parts, one of which wins alone, give two wins. -/
theorem three_parts {O M A B : V → Prop} (lo : F.Loose C O)
    (cM : F.Closed C M) (cA : F.Closed C A) (cB : F.Closed C B)
    (sA : ∀ v, A v → O v) (sB : ∀ v, B v → O v)
    (nA : ∃ v, A v) (nB : ∃ v, B v) (ma : ∀ v, M v → ¬ A v) (mb : ∀ v, M v → ¬ B v)
    (ab : ∀ v, A v → ¬ B v) (win : Solves G (cut C M) r) : Delivers G C r 2 := by
  rcases leaves lo cA sA nA with x | ⟨h,a⟩
  · exact two_sets ma win x
  · rcases leaves lo cB sB nB with x | ⟨k,b⟩
    · exact two_sets mb win x
    · by_cases mh : M h
      · by_cases mk : M k
        · by_cases e : h = k
          · subst e
            refine two_sets ?_ win (arcs_win ab a b)
            rintro v m (n | n)
            · exact ma v m n
            · exact mb v m n
          · exact two_arcs cA cB ab a b e (mb h mh) (ma k mk)
        · exact self_arc cM mb win cB b mk
      · exact self_arc cM ma win cA a mh

/-- **At most three loose parts.** Four disjoint nonempty loose parts give two wins. -/
theorem four_parts {O : V → Prop} (lo : F.Loose C O) {N : Nat → V → Prop}
    (good : ∀ i, i < 4 → F.Closed C (N i) ∧ (∀ v, N i v → O v) ∧ ∃ v, N i v)
    (dis : ∀ i j, i < 4 → j < 4 → i ≠ j → ∀ v, N i v → ¬ N j v) : Delivers G C r 2 := by
  classical
  by_cases s : ∃ i, i < 4 ∧ Solves G (cut C (N i)) r
  · obtain ⟨i,hi,w⟩ := s
    have go : ∀ j k, j < 4 → k < 4 → i ≠ j → i ≠ k → j ≠ k → Delivers G C r 2 := by
      intro j k hj hk ij ik jk
      exact three_parts lo (good i hi).1 (good j hj).1 (good k hk).1 (good j hj).2.1 (good k hk).2.1
        (good j hj).2.2 (good k hk).2.2 (dis i j hi hj ij) (dis i k hi hk ik) (dis j k hj hk jk) w
    by_cases i0 : i = 0
    · exact go 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases i1 : i = 1
      · exact go 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact go 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · have arc : ∀ i, ∃ h, i < 4 → F.Arc C (N i) h := by
      intro i
      by_cases hi : i < 4
      · rcases leaves lo (good i hi).1 (good i hi).2.1 (good i hi).2.2 with x | ⟨h,a⟩
        · exact absurd ⟨i,hi,x⟩ s
        · exact ⟨h,fun _ => a⟩
      · exact ⟨r,fun h => absurd h hi⟩
    exact four_arcs (h := fun i => Classical.choose (arc i))
      (fun i hi => ⟨(good i hi).1,Classical.choose_spec (arc i) hi⟩) dis
end TokenFrame

/-- **Shape theorem.** Let `C` fail two and have no win of at most eight pebbles, all sites within
    three of `r`. Then the sites other than `r` split into a sealed set `Q` and a rest `O`, both closed, with
    1. at most `p - n` pebbles more than sites on `Q`, and `3 weight(Q) ≤ p - n`;
    2. never four disjoint nonempty closed sets in `O`;
    3. total weight at least the surplus of rounded-up halves over `n - 1`;
    4. weight of `O` at most three, or one indecomposable part of weight four and nothing positive
       beside it. -/
theorem failing_shape (F : TokenFrame G r) {C : Board V} (co : Costly G r C) {p : Nat}
    (up : HasRootedUpper G r 1 p) (no : ¬ Delivers G C r 2) :
    ∃ Q O : V → Prop, F.Closed C Q ∧ F.Closed C O ∧ (∀ v, v ≠ r ↔ Q v ∨ O v) ∧ (∀ v, Q v → ¬ O v) ∧
      Sealed G C Q ∧ mass G (cut C Q) + G.order ≤ p + card G Q ∧
      (G.order : Int) + 3 * F.weight C Q ≤ p ∧
      (∀ N : Nat → V → Prop, (∀ i, i < 4 → F.Closed C (N i) ∧ (∀ v, N i v → O v) ∧ ∃ v, N i v) →
        ¬ ∀ i j, i < 4 → j < 4 → i ≠ j → ∀ v, N i v → ¬ N j v) ∧
      (oddCount G C + pairSum G C : Int) - G.order + 1 ≤ F.weight C Q + F.weight C O ∧
      (F.weight C O ≤ 3 ∨ ∃ M : V → Prop, F.Piece C M ∧ (∀ v, M v → O v) ∧ F.weight C M = 4 ∧
        F.weight C O ≤ 4) := by
  classical
  obtain ⟨Q,cl,se,mx⟩ := TokenFrame.exists_core (F := F) (C := C)
  have cO : F.Closed C (fun v => v ≠ r ∧ ¬ Q v) := TokenFrame.closed_all.diff cl
  have lo : F.Loose C (fun v => v ≠ r ∧ ¬ Q v) :=
    fun N cN sub ne => mx N cN (fun v q n => (sub v n).2 q) ne
  have a := TokenFrame.weight_all (F := F) co (costly_root co)
  have c := TokenFrame.weight_diff (F := F) (C := C) (A := Q) (B := fun v => v ≠ r)
    fun v q e => cl.root (e ▸ q)
  refine ⟨Q,fun v => v ≠ r ∧ ¬ Q v,cl,cO,?_,fun v q o => o.2 q,se,sealed_excess up cl.root se,
    TokenFrame.sealed_price co up cl se,fun N good dis => no (TokenFrame.four_parts lo good dis),by omega,
    TokenFrame.loose_small co cO lo no⟩
  intro v
  constructor
  · intro h
    by_cases q : Q v
    · exact Or.inl q
    · exact Or.inr ⟨h,q⟩
  · rintro (q | o)
    · exact fun e => cl.root (e ▸ q)
    · exact o.1
end Seven
#print axioms Seven.TokenFrame.four_parts
#print axioms Seven.failing_shape
