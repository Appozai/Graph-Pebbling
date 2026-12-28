import SevenLawParts

/-! # Weights of closed sets -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Moving weights along a map keeps their sum. -/
theorem push (l : List V) (g : V → V) (S : V → Prop) [DecidablePred S] (w : V → Nat) :
    total G.verts (fun v => total l fun x => if S x ∧ g x = v then w x else 0) =
      total l fun x => if S x then w x else 0 := by
  rw [total_swap]
  apply total_congr
  intro x _
  by_cases s : S x
  · have : total G.verts (fun v => if S x ∧ g x = v then w x else 0) = total G.verts (single (g x) (w x)) := by
      apply total_congr
      intro v _
      by_cases e : v = g x
      · subst e; simp [s,single]
      · simp [s,single,e,Ne.symm e]
    rw [this,if_pos s]; exact mass_single G (g x) (w x)
  · have : total G.verts (fun v => if S x ∧ g x = v then w x else 0) = total G.verts (single (g x) 0) := by
      apply total_congr
      intro v _
      simp [s,single]
    rw [this,if_neg s]; exact mass_single G (g x) 0

theorem near_of {v : V} (vr : v ≠ r) (o : ¬ Outer G r v) (m : ¬ Mid G r v) : G.adj v r := by
  apply Classical.byContradiction
  intro n
  exact o ⟨vr,n,fun k => m ⟨vr,n,k⟩⟩

namespace TokenFrame
variable (F : TokenFrame G r) (C : Board V)

open Classical in
/-- `+1` for a settled triple with two received pairs, `0` for other occupied sites, `-1` for empty. -/
noncomputable def rate (v : V) : Int :=
  if Outer G r v then (if C v % 2 = 1 then 0 else -1)
  else if Mid G r v then (if F.rest C v = 3 ∧ 2 ≤ F.got C v then 1 else if 1 ≤ F.rest C v then 0 else -1)
  else if 1 ≤ C v then 0 else -1

theorem rated : Rated G r (F.rest C) (F.rate C) := by
  refine ⟨?_,?_,?_⟩
  · intro v; unfold rate; repeat' split
    all_goals omega
  · intro v h
    unfold rate at h
    by_cases o : Outer G r v
    · rw [if_pos o] at h; split at h <;> omega
    · rw [if_neg o] at h
      by_cases m : Mid G r v
      · rw [if_pos m] at h
        by_cases c : F.rest C v = 3 ∧ 2 ≤ F.got C v
        · exact ⟨by omega,near_two (F.mid v m).2 (move_one (k := 2) (F.mid v m).1 (lone v 4))⟩
        · rw [if_neg c] at h; split at h <;> omega
      · rw [if_neg m] at h; split at h <;> omega
  · intro v h
    unfold rate at h
    by_cases o : Outer G r v
    · rw [if_pos o] at h; rw [F.rest_outer C o]; split at h <;> omega
    · rw [if_neg o] at h
      by_cases m : Mid G r v
      · rw [if_pos m] at h
        by_cases c : F.rest C v = 3 ∧ 2 ≤ F.got C v
        · omega
        · rw [if_neg c] at h; split at h <;> omega
      · rw [if_neg m] at h
        have : F.rest C v = C v := by simp only [rest,if_neg o,if_neg m]
        rw [this]; split at h <;> omega

open Classical in
/-- Weight of a set. Reserved sites are paid for by their pairs and count zero. -/
noncomputable def weight (Q : V → Prop) : Int :=
  zsum G.verts fun v => if Q v ∧ ¬ F.Res C v then F.rate C v else 0

variable {F C}

open Classical in
theorem sum_got {Q : V → Prop} (h : F.Closed C Q) :
    total G.verts (fun v => if Q v ∧ Mid G r v then F.got C v else 0) =
      total G.verts (fun v => if Outer G r v ∧ Q v then C v / 2 else 0) := by
  rw [← push (G := G) G.verts F.a (fun x => Outer G r x ∧ Q x) (fun x => C x / 2)]
  apply total_congr
  intro v _
  by_cases q : Q v ∧ Mid G r v
  · rw [if_pos q]
    apply total_congr
    intro x _
    by_cases k : Outer G r x ∧ F.a x = v
    · have : Q x := (h.target k.1).2 (k.2.symm ▸ q.1)
      simp [k.1,k.2,this]
    · rw [if_neg k,if_neg fun k' => k ⟨k'.1.1,k'.2⟩]
  · rw [if_neg q]
    have : total G.verts (fun x => if (Outer G r x ∧ Q x) ∧ F.a x = v then C x / 2 else 0) =
        total G.verts (single v 0) := by
      apply total_congr
      intro x _
      rw [if_neg]
      · simp [single]
      · intro k
        exact q (k.2 ▸ ⟨(h.target k.1.1).1 k.1.2,(F.outer x k.1.1).2⟩)
    rw [this]; exact (mass_single G v 0).symm

open Classical in
theorem sum_res (co : Costly G r C) {Q : V → Prop} (h : F.Closed C Q) :
    total G.verts (fun v => if Q v ∧ F.Res C v then 1 else 0) =
      total G.verts (fun v => if Q v ∧ F.Big C v then 1 else 0) := by
  rw [← push (G := G) G.verts F.z (fun y => Q y ∧ F.Big C y) (fun _ => 1)]
  apply total_congr
  intro v _
  by_cases q : Q v ∧ F.Res C v
  · rw [if_pos q]
    obtain ⟨qv,y,b,e⟩ := q
    have qy : Q y := (h.pair y b).2 (e ▸ qv)
    have : total G.verts (fun x => if (Q x ∧ F.Big C x) ∧ F.z x = v then 1 else 0) =
        total G.verts (single y 1) := by
      apply total_congr
      intro x _
      by_cases xy : x = y
      · subst xy; simp [qy,b,e,single]
      · rw [if_neg fun k => xy (F.z_inj co k.1.2 b (k.2.trans e.symm))]; simp [single,xy]
    rw [this]; exact (mass_single G y 1).symm
  · rw [if_neg q]
    have : total G.verts (fun x => if (Q x ∧ F.Big C x) ∧ F.z x = v then 1 else 0) =
        total G.verts (single v 0) := by
      apply total_congr
      intro x _
      rw [if_neg]
      · simp [single]
      · intro k
        exact q ⟨k.2 ▸ (h.pair x k.1.2).1 k.1.1,x,k.1.2,k.2⟩
    rw [this]; exact (mass_single G v 0).symm

open Classical in
/-- The weight of everything is at least the sum of rounded-up halves less the number of sites. -/
theorem weight_all (co : Costly G r C) (root : C r = 0) :
    (oddCount G C + pairSum G C : Int) - G.order + 1 ≤ F.weight C (fun v => v ≠ r) := by
  obtain ⟨Q,hQ⟩ : ∃ Q : V → Prop, Q = fun v => v ≠ r := ⟨_,rfl⟩
  have qr : ∀ v, Q v ↔ v ≠ r := fun v => by rw [hQ]
  have cl : F.Closed C Q := hQ ▸ closed_all
  rw [← hQ]
  have a := sum_got cl
  have b := sum_res co cl
  have pt : ∀ v, (((C v + 1)/2 + (if Q v ∧ Mid G r v then F.got C v else 0) +
        (if Q v ∧ F.Res C v then 1 else 0) + (if v = r then 1 else 0) : Nat) : Int) ≤
      (if Q v ∧ ¬ F.Res C v then F.rate C v else 0) +
        ((1 + (if Outer G r v ∧ Q v then C v / 2 else 0) + (if Q v ∧ F.Big C v then 1 else 0) : Nat) : Int) := by
    intro v
    clear a b
    by_cases vr : v = r
    · have q : ¬ Q v := fun k => (qr v).1 k vr
      simp [vr,root] at q ⊢
      simp [q]
    · have q : Q v := (qr v).2 vr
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
          · have e : F.rate C v = if 1 ≤ C v then 0 else -1 := by unfold rate; rw [if_neg o,if_neg m]
            simp only [q,o,m,s,bg,vr,e,false_and,and_true,and_false,not_false_eq_true,if_true,if_false]
            by_cases p : 1 ≤ C v
            · rw [if_pos p]; omega
            · rw [if_neg p]; omega
  have sum := zsum_le (l := G.verts) fun v _ => pt v
  rw [zsum_nat,zsum_add,zsum_nat] at sum
  simp only [total_add] at sum
  have one : total G.verts (fun v => if v = r then 1 else 0) = 1 := mass_single G r 1
  have len : total G.verts (fun _ => 1) = G.order := by
    unfold Graph.order
    generalize G.verts = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [total,ih,List.length_cons]; omega
  have key : oddCount G C + pairSum G C = total G.verts (fun v => (C v + 1)/2) := by
    have a := mass_eq_two_pairSum_add_odd G C
    have b : mass G C = 2 * pairSum G C + total G.verts (fun v => C v % 2) := by
      unfold mass pairSum
      rw [Nat.two_mul,← total_add,← total_add]
      apply total_congr
      intro v _
      omega
    have e : total G.verts (fun v => (C v + 1)/2) =
        pairSum G C + total G.verts (fun v => C v % 2) := by
      unfold pairSum
      rw [← total_add]
      apply total_congr
      intro v _
      omega
    omega
  simp only [weight]
  omega
end TokenFrame
end Seven
#print axioms Seven.TokenFrame.weight_all
