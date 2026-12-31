import SevenLawWeight

/-! # A sealed closed set is paid for by the price -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem total_one : total G.verts (fun _ => 1) = G.order := by
  unfold Graph.order
  generalize G.verts = l
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total,ih,List.length_cons]; omega

namespace TokenFrame
variable {F : TokenFrame G r} {C : Board V}

open Classical in
/-- **Price of a sealed set.** -/
theorem sealed_price (co : Costly G r C) {p : Nat} (up : HasRootedUpper G r 1 p) {Q : V → Prop}
    (cl : F.Closed C Q) (se : Sealed G C Q) : (G.order : Int) + 3 * F.weight C Q ≤ p := by
  have lose : mass G (padded C r Q) < p := by
    apply Classical.byContradiction
    intro h
    exact padded_loses cl.root se (up _ (by omega))
  have a := sum_got cl
  have b := sum_res co cl
  have pt : ∀ v, 3 * (if Q v ∧ ¬ F.Res C v then F.rate C v else 0) +
        ((1 + 2 * (if Outer G r v ∧ Q v then C v / 2 else 0) + (if Q v ∧ F.Big C v then 1 else 0) : Nat) : Int) ≤
      ((padded C r Q v + (if v = r then 1 else 0) + 2 * (if Q v ∧ Mid G r v then F.got C v else 0) +
        (if Q v ∧ F.Res C v then 1 else 0) : Nat) : Int) := by
    intro v
    clear a b
    by_cases vr : v = r
    · have q : ¬ Q v := fun k => cl.root (vr ▸ k)
      simp only [padded,vr,if_true] at q ⊢
      simp [q]
    · by_cases q : Q v
      · have pa : padded C r Q v = C v := by simp only [padded,vr,q,if_true,if_false]
        rw [pa]
        by_cases o : Outer G r v
        · have m : ¬ Mid G r v := fun m => not_outer_of_mid m o
          have s := outer_not_res (F := F) (C := C) o
          have bg : ¬ F.Big C v := fun b => m b.1
          have e : F.rate C v = if C v % 2 = 1 then 0 else -1 := by unfold rate; rw [if_pos o]
          simp only [q,o,m,s,bg,vr,e,and_true,and_false,not_false_eq_true,if_true,if_false]
          by_cases p : C v % 2 = 1
          · rw [if_pos p]; omega
          · rw [if_neg p]; omega
        · by_cases m : Mid G r v
          · have s := mid_not_res (F := F) (C := C) m
            have le := F.rest_le co m
            have rm := F.rest_mid C m
            have e : F.rate C v = if F.rest C v = 3 ∧ 2 ≤ F.got C v then 1 else
                if 1 ≤ F.rest C v then 0 else -1 := by unfold rate; rw [if_neg o,if_pos m]
            by_cases b2 : 2 ≤ F.rest C v
            · have bg : F.Big C v := ⟨m,b2⟩
              simp only [q,o,m,s,bg,vr,false_and,and_true,and_false,not_false_eq_true,if_true,if_false]
              rw [e]
              by_cases p : F.rest C v = 3 ∧ 2 ≤ F.got C v
              · rw [if_pos p]; omega
              · rw [if_neg p,if_pos (by omega)]; omega
            · have bg : ¬ F.Big C v := fun k => b2 k.2
              simp only [q,o,m,s,bg,vr,false_and,and_true,and_false,not_false_eq_true,if_true,if_false]
              rw [e,if_neg (fun k => b2 (by omega))]
              by_cases p : 1 ≤ F.rest C v
              · rw [if_pos p]; omega
              · rw [if_neg p]; omega
          · have n := near_of vr o m
            have le := near_le co n
            have bg : ¬ F.Big C v := fun b => m b.1
            by_cases s : F.Res C v
            · have z := F.res_empty co s
              simp only [q,o,m,s,bg,vr,z,false_and,and_true,and_false,not_true_eq_false,if_true,if_false]
              omega
            · have e : F.rate C v = if 1 ≤ C v then 0 else -1 := by
                unfold rate; rw [if_neg o,if_neg m]
              simp only [q,o,m,s,bg,vr,e,false_and,and_true,and_false,not_false_eq_true,if_true,if_false]
              by_cases p : 1 ≤ C v
              · rw [if_pos p]; omega
              · rw [if_neg p]; omega
      · have pa : padded C r Q v = 1 := by simp only [padded,vr,q,if_false]
        rw [pa]
        simp only [q,vr,false_and,and_false,if_false]; omega
  have sum := zsum_le (l := G.verts) fun v _ => pt v
  rw [zsum_nat,zsum_add,zsum_nat,zsum_mul] at sum
  have dbl : ∀ (l : List V) (f : V → Nat), total l (fun v => 2 * f v) = 2 * total l f := by
    intro l f
    induction l with
    | nil => rfl
    | cons x l ih => simp only [total,ih]; omega
  simp only [total_add,dbl,total_one] at sum
  have one : total G.verts (fun v => if v = r then 1 else 0) = 1 := mass_single G r 1
  have ma : total G.verts (padded C r Q) < p := lose
  simp only [weight]
  omega

theorem weight_union {A B : V → Prop} (dis : ∀ v, A v → ¬ B v) :
    F.weight C (fun v => A v ∨ B v) = F.weight C A + F.weight C B := by
  classical
  unfold weight
  rw [← zsum_add]
  apply zsum_congr
  intro v _
  by_cases a : A v
  · have b := dis v a; by_cases s : F.Res C v <;> simp [a,b,s]
  · by_cases s : F.Res C v <;> simp [a,s]

theorem weight_diff {A B : V → Prop} (sub : ∀ v, A v → B v) :
    F.weight C B = F.weight C A + F.weight C (fun v => B v ∧ ¬ A v) := by
  classical
  rw [← weight_union fun v a b => b.2 a]
  congr 1
  funext v
  apply propext
  by_cases a : A v
  · simp [a,sub v a]
  · simp [a]
end TokenFrame
end Seven
#print axioms Seven.TokenFrame.sealed_price
