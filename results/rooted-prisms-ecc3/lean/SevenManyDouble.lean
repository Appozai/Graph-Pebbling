import SevenLeafFive
import SevenFarOneClosed
import SevenFewClosure

/-! # Closure of `ManyDouble`, reduction of `Goal` to three parts, and `A`-shape in `ManyTight`
    1. `manyDouble_proved : ManyDouble`: closes `ManyDouble` in 3 lines from `leafFive_proved` via `loss_tight`.
    2. `goal_iff_three` & `goal_iff_three_sharp`: reduces `Seven.Goal` to `NearLeft ∧ FarLeft 2 ∧ ManyTight`
       (equivalently `NearSharp ∧ FarLeft 2 ∧ ManySharp`).
    3. `loss_up_tight`: strengthens `loss_tight` directly to the lifted board `C = addBoard B (halfFloor A)`:
       `oddCount G C + pairSum G C ≤ G.order + 1` across the entire `Wide`/`Rich` range.
    4. `manyTight_A_shape`: on every `ManyTight` board (`p = n`, `oddCount B + pairSum B = n + 1`, `7 ≤ f + j`),
       every site satisfies `A x ≤ 3`, every `A`-pair sits on a `B`-odd site (`2 ≤ A x → B x % 2 = 1`),
       `oddCount C + pairSum C = n + 1`, `pairSum C = pairSum B + pairSum A`, and `evenCount C = evenCount B + pairSum A`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- **Closure of `ManyDouble`.** -/
theorem manyDouble_proved : ManyDouble := by
  intro V _ G c r d k _ A B _ m _ tight wide _ _ _ _ sat
  have le := loss_tight leafFive_proved c d k (Nat.le_of_eq m.symm) (by rw [tight]; exact wide) sat.1
  omega

/-- **`Goal` is equivalent to the three reduced cases (`NearLeft`, `FarLeft 2`, `ManyTight`).** -/
theorem goal_iff_three : Goal ↔ NearLeft ∧ FarLeft 2 ∧ ManyTight := by
  rw [goal_iff_four]
  exact ⟨fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c, manyDouble_proved⟩⟩

/-- **Sharp version: `Goal ↔ NearSharp ∧ FarLeft 2 ∧ ManySharp`.** -/
theorem goal_iff_three_sharp : Goal ↔ NearSharp ∧ FarLeft 2 ∧ ManySharp := by
  rw [goal_iff_three, nearLeft_iff, manyTight_iff]

/-- **Tight lifted-board slack bound.**
    Using `leafFive_proved`, every prism loss in the `Wide` range satisfies
    `oddCount G (B + ⌊A/2⌋) + pairSum G (B + ⌊A/2⌋) ≤ G.order + 1`. -/
theorem loss_up_tight (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1))
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) ≤ G.order + 1 := by
  classical
  have up := (piRooted_spec G c r 1).1
  have n := piRooted_ge_order G c r
  have gap := gap_pos up bad big
  have tightB := loss_tight leafFive_proved c d k big wide bad
  have pn : piRooted G c r 1 = G.order := by omega
  have no := drop_fails bad
  have ev := evenCount_add_oddCount G (addBoard B (halfFloor A))
  apply Classical.byContradiction
  intro far
  by_cases f : 7 ≤ pairSum G (addBoard B (halfFloor A))
  · obtain ⟨L, lose, l⟩ := law_two leafFive_proved c d k f (by omega) no
    exact lose (up L (by omega))
  · obtain ⟨E, _, w, g, o, ff⟩ := fill (G := G) (addBoard B (halfFloor A))
    have noE := fails_after w no
    have evE := evens_ge_three (C := E) c d k (by omega) noE
    have sE := evenCount_add_oddCount G E
    have t := fill_free_pairs c d
      (s := oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) - piRooted G c r 1)
      ff (by omega) (by omega) noE
    have six : pairSum G E = 6 := by omega
    have four : evenCount G E = 4 := by omega
    have costE : Costly G r E := by
      intro W leW winW
      have up_n : HasRootedUpper G r 1 G.order := fun L hL => up L (by omega)
      have mE := mass_eq_two_pairSum_add_odd G E
      have lW := light up_n leW winW noE
      omega
    have rootE : E r = 0 := costly_root costE
    have payE : Pay G r := by
      intro x y₁ y₂ y₃ y₄
      have s5 : sites G (fun v => v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄) ≤ 5 := by
        have h1 := sites_or (G := G) (fun v => v = r) (fun v => v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄)
        have h2 := sites_or (G := G) (fun v => v = y₁) (fun v => v = y₂ ∨ v = y₃ ∨ v = y₄)
        have h3 := sites_or (G := G) (fun v => v = y₂) (fun v => v = y₃ ∨ v = y₄)
        have h4 := sites_or (G := G) (fun v => v = y₃) (fun v => v = y₄)
        simp only [sites_eq] at h1 h2 h3 h4; omega
      have m_ge : G.order ≤ mass G (fun v => (if v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄ then 0 else 1) +
          if v = x then 6 else 0) := by
        unfold mass
        rw [total_add, total_ite_eq G.nodup (G.complete x) 6]
        have comp : total G.verts (fun v => if v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄ then 0 else 1) +
            sites G (fun v => v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄) = G.order := by
          unfold sites
          rw [← total_add]
          refine (total_congr fun v _ => ?_).trans LeafFiveProof.FFFH.total_ones_eq_order
          by_cases h : v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄ <;> simp [h]
        omega
      exact up _ (by omega)
    obtain ⟨E', FE', ffE', leE'⟩ := Filled.finish (pairSum G E) E rfl (Filled.start rootE costE)
    obtain ⟨q', H'⟩ := FE'.shape ffE' d
    have d' := (FE'.doors H').1
    have b' := even_empty (G := G) FE'.root ffE'.1
    have n' := FE'.num
    exact noE (FE'.up (FE'.trio k d ffE' (by omega) (by omega) payE))

/-- **Universal `A`-layer shape in `ManyTight`.**
    On every `ManyTight` board (`p = n`, `o_B + f_B = n + 1`, `7 ≤ f_B + j`), every vertex satisfies
    `A x ≤ 3`, every `A`-pair sits on a `B`-odd site (`2 ≤ A x → B x % 2 = 1`), and lifting `⌊A/2⌋`
    onto `B` preserves `oddCount + pairSum = n + 1`, adds `pairSum`, and increases `evenCount` by `pairSum A`. -/
theorem manyTight_A_shape {c : Connected G} (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (pn : piRooted G c r 1 = G.order) (m : mass G A + mass G B = 2 * G.order)
    (s : oddCount G B + pairSum G B = G.order + 1) (f : 7 ≤ pairSum G B + pairSum G A)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    (∀ x, A x ≤ 3) ∧ (∀ x, 2 ≤ A x → B x % 2 = 1) ∧
      oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) = G.order + 1 ∧
      pairSum G (addBoard B (halfFloor A)) = pairSum G B + pairSum G A ∧
      evenCount G (addBoard B (halfFloor A)) = evenCount G B + pairSum G A := by
  have up := loss_up_tight c d k (by omega) (by omega) bad
  have ge := odd_add_pairs_up_ge G A B
  have mC : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have eB := mass_eq_two_pairSum_add_odd G B
  have eC := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have evB := evenCount_add_oddCount G B
  have evC := evenCount_add_oddCount G (addBoard B (halfFloor A))
  refine ⟨fun x => Nat.le_of_not_gt fun h4 => ?_, fun x hx => Classical.byContradiction fun hb => ?_,
    by omega, by omega, by omega⟩
  · have := odd_add_pairs_up_gt_of_A_four G A B (by omega : 4 ≤ A x); omega
  · have := odd_add_pairs_up_gt_of_A_pair_B_even G A B hx (by omega : B x % 2 = 0); omega

end Seven
#print axioms Seven.manyDouble_proved
#print axioms Seven.goal_iff_three
#print axioms Seven.goal_iff_three_sharp
#print axioms Seven.loss_up_tight
#print axioms Seven.manyTight_A_shape
