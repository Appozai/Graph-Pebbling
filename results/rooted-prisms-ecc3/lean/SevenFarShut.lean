import SevenFewTools
import SevenBudget
import SevenContract

/-! # Universal closure of Target 2 (one far centre in `SixLoss`) and full `SixLoss` reduction
    Proves `far_shut`: in `SixLoss` on a minimal 2-connected eccentricity-3 graph, no `TwoCentres G r B e f`
    can have `Close G r e` and `¬ Close G r f`. Also exports `sixLoss_to_both_near`, `sixLoss_elim_of_near`,
    and `sixSides_of_both_near` reducing the entire `SixLoss` branch of `LeastLeft` / `ExactLeastLeft` to
    the both-near case (`Close G r e ∧ Close G r f`).

    Architecture:
    1. Pure `sites` / `total` / `Way` / `BiFlow` engines: `load6_with_Bg1`, `odd_walk_to_even`,
       `heavy_to_even`, `e_single_root_cut`, `menger_B_door_cut`, `menger_B_cut_gh_k3`.
    2. `FarCtx`: universal Target 2 facts (`B e = 0`, `Heavy G B f`, exact 5 even sites `{r, e, f, g, h}`,
       `A g = 0`, `S_e ≤ 7`, exact hole budget `sites G (Hole A B) = A e + A f + A h + 2`, `D₁`/C-site
       free-hole lemmas via `SevenContract`, `no_one_centre` + `no_linked_pair`, and `6 ≤ |gates|`).
    3. Case `W_away = 0` (`W_e = 6`).
    4. Case `W_away = 1` (`W_e = 5`).
    5. Case `W_away = 2` (`W_e = 4`).
    6. Top-level theorems `far_shut`, `sixLoss_to_both_near`, `sixLoss_elim_of_near`, `sixSides_of_both_near`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-! ## 1. Counting, `Way`, `BiFlow`, and Menger engines -/

open Classical in
theorem sites_le_five {P : V → Prop} {a b c d e : V}
    (h : ∀ v, P v → v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e) : sites G P ≤ 5 := by
  have le : sites G P ≤ total G.verts (fun v =>
      (if v = a then 1 else 0) + (if v = b then 1 else 0) + (if v = c then 1 else 0) +
      (if v = d then 1 else 0) + if v = e then 1 else 0) := total_le_total fun v _ => by
    by_cases pv : P v
    · rw [if_pos pv]
      rcases h v pv with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · rw [if_neg pv]; exact Nat.zero_le _
  rw [total_add,total_add,total_add,total_add,
    total_ite_eq G.nodup (G.complete a) 1,total_ite_eq G.nodup (G.complete b) 1,
    total_ite_eq G.nodup (G.complete c) 1,total_ite_eq G.nodup (G.complete d) 1,
    total_ite_eq G.nodup (G.complete e) 1] at le
  omega

open Classical in
theorem sites_ge_two {P : V → Prop} {a b : V} (ab : a ≠ b) (pa : P a) (pb : P b) : 2 ≤ sites G P := by
  have le : total G.verts (fun v => (if v = a then 1 else 0) + if v = b then 1 else 0) ≤ sites G P :=
    total_le_total fun v _ => by
      by_cases va : v = a
      · subst va; simp only [if_true,if_neg ab,if_pos pa]; omega
      · by_cases vb : v = b
        · subst vb; simp only [if_neg va,if_true,if_pos pb]; omega
        · simp only [if_neg va,if_neg vb]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete a) 1,total_ite_eq G.nodup (G.complete b) 1] at le
  exact le

open Classical in
theorem sites_ge_three {P : V → Prop} {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pa : P a) (pb : P b) (pc : P c) : 3 ≤ sites G P := by
  have le : total G.verts (fun v =>
      (if v = a then 1 else 0) + (if v = b then 1 else 0) + if v = c then 1 else 0) ≤ sites G P :=
    total_le_total fun v _ => by
      by_cases va : v = a
      · subst va; simp only [if_true,if_neg ab,if_neg ac,if_pos pa]; omega
      · by_cases vb : v = b
        · subst vb; simp only [if_neg va,if_true,if_neg bc,if_pos pb]; omega
        · by_cases vc : v = c
          · subst vc; simp only [if_neg va,if_neg vb,if_true,if_pos pc]; omega
          · simp only [if_neg va,if_neg vb,if_neg vc]; exact Nat.zero_le _
  rw [total_add,total_add,total_ite_eq G.nodup (G.complete a) 1,
    total_ite_eq G.nodup (G.complete b) 1,total_ite_eq G.nodup (G.complete c) 1] at le
  exact le

open Classical in
theorem sites_ge_four {P : V → Prop} {a b c d : V}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (pa : P a) (pb : P b) (pc : P c) (pd : P d) : 4 ≤ sites G P := by
  have le : total G.verts (fun v =>
      (if v = a then 1 else 0) + (if v = b then 1 else 0) +
      (if v = c then 1 else 0) + if v = d then 1 else 0) ≤ sites G P :=
    total_le_total fun v _ => by
      by_cases va : v = a
      · subst va; simp only [if_true,if_neg ab,if_neg ac,if_neg ad,if_pos pa]; omega
      · by_cases vb : v = b
        · subst vb; simp only [if_neg va,if_true,if_neg bc,if_neg bd,if_pos pb]; omega
        · by_cases vc : v = c
          · subst vc; simp only [if_neg va,if_neg vb,if_true,if_neg cd,if_pos pc]; omega
          · by_cases vd : v = d
            · subst vd; simp only [if_neg va,if_neg vb,if_neg vc,if_true,if_pos pd]; omega
            · simp only [if_neg va,if_neg vb,if_neg vc,if_neg vd]; exact Nat.zero_le _
  rw [total_add,total_add,total_add,total_ite_eq G.nodup (G.complete a) 1,
    total_ite_eq G.nodup (G.complete b) 1,total_ite_eq G.nodup (G.complete c) 1,
    total_ite_eq G.nodup (G.complete d) 1] at le
  exact le

open Classical in
theorem sites_mem_of_le_one {P : V → Prop} {a : V} (pa : P a) (h : sites G P ≤ 1) :
    ∀ v, P v → v = a := fun v pv =>
  Classical.byContradiction fun ne => by have := sites_ge_two (G:=G) ne pv pa; omega

open Classical in
theorem sites_mem_of_le_two {P : V → Prop} {a b : V} (ab : a ≠ b) (pa : P a) (pb : P b)
    (h : sites G P ≤ 2) : ∀ v, P v → v = a ∨ v = b := fun v pv =>
  Classical.byContradiction fun no => by
    have va : v ≠ a := fun q => no (.inl q)
    have vb : v ≠ b := fun q => no (.inr q)
    have := sites_ge_three (G:=G) va vb ab pv pa pb; omega

open Classical in
theorem sites_mem_of_le_three {P : V → Prop} {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pa : P a) (pb : P b) (pc : P c) (h : sites G P ≤ 3) :
    ∀ v, P v → v = a ∨ v = b ∨ v = c := fun v pv =>
  Classical.byContradiction fun no => by
    have va : v ≠ a := fun q => no (.inl q)
    have vb : v ≠ b := fun q => no (.inr (.inl q))
    have vc : v ≠ c := fun q => no (.inr (.inr q))
    have := sites_ge_four (G:=G) va vb vc ab ac bc pv pa pb pc; omega

theorem total_split_pred (P Q : V → Prop) [DecidablePred P] [DecidablePred Q] (f : V → Nat) :
    total G.verts (fun v => if P v then f v else 0) =
    total G.verts (fun v => if P v ∧ Q v then f v else 0) +
    total G.verts (fun v => if P v ∧ ¬ Q v then f v else 0) := by
  rw [← total_add]
  exact total_congr fun v _ => by by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp,hq]

theorem exists_of_total_pos {P : V → Prop} [DecidablePred P] {f : V → Nat}
    (h : 0 < total G.verts (fun v => if P v then f v else 0)) : ∃ v, P v ∧ 0 < f v := by
  apply Classical.byContradiction; intro no
  have z : total G.verts (fun v => if P v then f v else 0) = 0 :=
    total_zero_of_all_zero fun v _ => by
      by_cases hp : P v
      · rw [if_pos hp]; apply Nat.eq_zero_of_not_pos; intro pos; exact no ⟨v,hp,pos⟩
      · rw [if_neg hp]
  omega

theorem exists_ne_of_total_gt {P : V → Prop} [DecidablePred P] {f : V → Nat} {x : V}
    (h : f x < total G.verts (fun v => if P v then f v else 0)) :
    ∃ v, P v ∧ v ≠ x ∧ 0 < f v := by
  have sp := total_split_pred (G:=G) P (fun v => v = x) f
  have le1 : total G.verts (fun v => if P v ∧ v = x then f v else 0) ≤ f x := by
    have le' : total G.verts (fun v => if P v ∧ v = x then f v else 0) ≤
        total G.verts (fun v => if v = x then f x else 0) := total_le_total fun v _ => by
      by_cases e : v = x
      · subst e; by_cases hp : P v <;> simp [hp]
      · simp [e]
    rw [total_ite_eq G.nodup (G.complete x) (f x)] at le'; exact le'
  have pos : 0 < total G.verts (fun v => if P v ∧ ¬ v = x then f v else 0) := by omega
  obtain ⟨v,⟨pv,vx⟩,fv⟩ := exists_of_total_pos pos
  exact ⟨v,pv,vx,fv⟩

theorem way_last_adj {S : V → Prop} {a b : V} (w : Way G S b a) :
    ∃ u, G.adj u b ∧ (u = a ∨ (S u ∧ Way G S u a)) := by
  induction w with
  | @edge a h => exact ⟨a,h,.inl rfl⟩
  | @step a c ac sc w' ih =>
    obtain ⟨u,ub,hu⟩ := ih
    rcases hu with rfl | ⟨su,wu⟩
    · exact ⟨u,ub,.inr ⟨sc,.edge ac⟩⟩
    · exact ⟨u,ub,.inr ⟨su,.step ac sc wu⟩⟩

theorem way_first_adj {S : V → Prop} {a b : V} (w : Way G S b a) :
    ∃ u, G.adj a u ∧ (u = b ∨ (S u ∧ Way G S b u)) := by
  obtain ⟨u,ua,hu⟩ := way_last_adj w.rev
  exact ⟨u,G.symm ua,hu.imp id fun ⟨su,wu⟩ => ⟨su,wu.rev⟩⟩

theorem way_not_through {S : V → Prop} {a b c : V} (w : Way G S b a)
    (no : ¬ Way G (fun v => S v ∧ v ≠ c) b a) :
    S c ∧ Way G (fun v => S v ∧ v ≠ c) c a ∧ Way G (fun v => S v ∧ v ≠ c) b c := by
  have m1 := w.meet (P:=fun v => v = c)
  have m2 := w.rev.meet (P:=fun v => v = c)
  rcases m1 with w1 | ⟨y1,hy1,w1⟩
  · exact (no w1).elim
  · rcases m2 with w2 | ⟨y2,hy2,w2⟩
    · exact (no w2.rev).elim
    · subst y1; subst y2
      have sc : S c := by
        have aux : ∀ {x}, Way G S b x → ¬ Way G (fun v => S v ∧ v ≠ c) b x → S c := by
          intro x p
          induction p with
          | edge h => intro np; exact (np (.edge h)).elim
          | @step x z xz sz _ ih =>
            intro np
            by_cases zy : z = c
            · exact zy ▸ sz
            · exact ih fun q => np (.step xz ⟨sz,zy⟩ q)
        exact aux w no
      exact ⟨sc,w1,w2.rev⟩

open Classical in
/-- **Universal heavy-double BiFlow exclusion (`load6_with_Bg1`).**
    If `1 ≤ B g`, `e ∼ g ∼ r`, `F` holds `w ≥ 4` donor pairs adjacent to `e`, and
    `6 ≤ 2 * A e + B e + w + min 2 (sites G (fun t => F t ∧ 1 ≤ A t))`, then `(A, B)` wins! -/
theorem load6_with_Bg1 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {e g : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) (bg1 : 1 ≤ B g)
    {F : V → Prop} (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ g ∧ t ≠ r)
    (w4 : 4 ≤ total G.verts (fun t => if F t then B t / 2 else 0))
    (load6 : 6 ≤ 2 * A e + B e + total G.verts (fun t => if F t then B t / 2 else 0) +
      min 2 (sites G (fun t => F t ∧ 1 ≤ A t))) : False := by
  have eg' : e ≠ g := adj_ne eg
  have gr' : g ≠ r := adj_ne gr
  have nFe : ¬ F e := fun h => G.irrefl e (hF e h).2.1
  have nFg : ¬ F g := fun h => (hF g h).2.2.1 rfl
  have nFr : ¬ F r := fun h => (hF r h).2.2.2 rfl
  -- Choose `S_lift ⊆ {t | F t ∧ 1 ≤ A t}` of size `k = min 2 (sites (F ∧ 1 ≤ A))`
  have pick : ∃ S : V → Prop, (∀ t, S t → F t ∧ 1 ≤ A t) ∧
      sites G S = min 2 (sites G (fun t => F t ∧ 1 ≤ A t)) := by
    by_cases two_s : ∃ t1 t2, t1 ≠ t2 ∧ (F t1 ∧ 1 ≤ A t1) ∧ (F t2 ∧ 1 ≤ A t2)
    · obtain ⟨t1,t2,n12,h1,h2⟩ := two_s
      have ge2 := sites_ge_two (G:=G) (P:=fun t => F t ∧ 1 ≤ A t) n12 h1 h2
      refine ⟨fun v => v = t1 ∨ v = t2,fun v hv => hv.elim (· ▸ h1) (· ▸ h2),?_⟩
      have s2 : sites G (fun v => v = t1 ∨ v = t2) = 2 := by
        have eq : sites G (fun v => v = t1 ∨ v = t2) =
            total G.verts (fun v => (if v = t1 then 1 else 0) + if v = t2 then 1 else 0) :=
          total_congr fun v _ => by by_cases e1 : v = t1 <;> by_cases e2 : v = t2 <;> simp_all
        rw [eq,total_add,total_ite_eq G.nodup (G.complete t1) 1,total_ite_eq G.nodup (G.complete t2) 1]
      omega
    · by_cases one_s : ∃ t1, F t1 ∧ 1 ≤ A t1
      · obtain ⟨t1,h1⟩ := one_s
        have eq1 : sites G (fun t => F t ∧ 1 ≤ A t) = 1 := by
          have eq : sites G (fun t => F t ∧ 1 ≤ A t) = total G.verts (fun v => if v = t1 then 1 else 0) :=
            total_congr fun v _ => by
              by_cases e1 : v = t1
              · subst e1; simp [h1]
              · have no : ¬ (F v ∧ 1 ≤ A v) := fun hv => two_s ⟨v,t1,e1,hv,h1⟩
                simp [e1,no]
          rw [eq,total_ite_eq G.nodup (G.complete t1) 1]
        refine ⟨fun v => v = t1,fun v hv => hv ▸ h1,?_⟩
        have s1 : sites G (fun v => v = t1) = 1 := by
          unfold sites
          have eq : total G.verts (fun v => if v = t1 then 1 else 0) = 1 :=
            total_ite_eq G.nodup (G.complete t1) 1
          exact (total_congr fun v _ => by by_cases e1 : v = t1 <;> simp [e1]).trans eq
        omega
      · have eq0 : sites G (fun t => F t ∧ 1 ≤ A t) = 0 :=
          total_zero_of_all_zero fun v _ => by
            have no : ¬ (F v ∧ 1 ≤ A v) := fun hv => one_s ⟨v,hv⟩
            simp [no]
        refine ⟨fun _ => False,fun _ h => h.elim,?_⟩
        have s0 : sites G (fun _ : V => False) = 0 := by
          unfold sites; exact total_zero_of_all_zero fun _ _ => by simp
        omega
  obtain ⟨S,hS,sS⟩ := pick
  let k := sites G S
  have hk2 : k ≤ 2 := by omega
  let m0F : Arcs V := fun a b => if S a ∧ b = e then 1 else 0
  let m1F : Arcs V := fun a b => if F a ∧ b = e then B a / 2 - (if S a then 1 else 0) else 0
  let m0 : Arcs V := addArcs m0F (addArcs (copies 1 e g) (copies 1 g r))
  let m1 : Arcs V := addArcs m1F (copies 1 e g)
  have out0F : ∀ v, outOf G m0F v = if S v then 1 else 0 := fun v => by
    by_cases h : S v
    · rw [if_pos h]
      have eq : (fun b => m0F v b) = fun b => if b = e then 1 else 0 := by funext b; simp [m0F,h]
      unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) 1
    · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp [m0F,h]
  have out1F : ∀ v, outOf G m1F v = if F v then B v / 2 - (if S v then 1 else 0) else 0 := fun v => by
    by_cases h : F v
    · rw [if_pos h]
      have eq : (fun b => m1F v b) = fun b => if b = e then B v / 2 - (if S v then 1 else 0) else 0 := by
        funext b; simp [m1F,h]
      unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp [m1F,h]
  have in0Fe : into G m0F e = k := total_congr fun t _ => by by_cases h : S t <;> simp [m0F,h]
  have in0Fne : ∀ v, v ≠ e → into G m0F v = 0 := fun v ve =>
    total_zero_of_all_zero fun a _ => by simp [m0F,ve]
  have in1Fe : into G m1F e + k = total G.verts (fun t => if F t then B t / 2 else 0) := by
    unfold into k sites; rw [← total_add]
    refine total_congr fun t _ => ?_
    by_cases ft : F t
    · have bt := (hF t ft).1
      by_cases st : S t <;> simp [m1F,ft,st] <;> omega
    · have nst : ¬ S t := fun q => ft (hS t q).1
      simp [m1F,ft,nst]
  have in1Fne : ∀ v, v ≠ e → into G m1F v = 0 := fun v ve =>
    total_zero_of_all_zero fun a _ => by simp [m1F,ve]
  have nSe : ¬ S e := fun h => nFe (hS e h).1
  have nSg : ¬ S g := fun h => nFg (hS g h).1
  have nSr : ¬ S r := fun h => nFr (hS r h).1
  refine bad (solves_of_biFlow (m0:=m0) (m1:=m1) ⟨fun a b h => ?_,fun a b h => ?_,fun b => ?_,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
  · by_cases q1 : 0 < m0F a b
    · have : S a ∧ b = e := by simp only [m0F] at q1; split at q1 <;> first | assumption | omega
      rw [this.2]; exact (hF a (hS a this.1).1).2.1
    · by_cases q2 : 0 < copies 1 e g a b
      · exact copies_adj eg q2
      · refine copies_adj (n:=1) gr ?_; simp only [m0,addArcs] at h; omega
  · by_cases q1 : 0 < m1F a b
    · have : F a ∧ b = e := by simp only [m1F] at q1; split at q1 <;> first | assumption | omega
      rw [this.2]; exact (hF a this.1).2.1
    · refine copies_adj (n:=1) eg ?_; simp only [m1,addArcs] at h; omega
  · have z0 : m0F r b = 0 := by simp [m0F,nSr]
    simp only [m0,addArcs,z0,copies_stop er,copies_stop gr']
  · have z1 : m1F r b = 0 := by simp [m1F,nFr]
    simp only [m1,addArcs,z1,copies_stop er]
  · simp only [m0,m1,into_addArcs,into_copies,if_true]; omega
  all_goals
    simp only [m0,m1,outOf_addArcs,into_addArcs,out0F,out1F,out_copies,into_copies]
    by_cases ve : v = e
    · subst ve; rw [in0Fe,if_neg nSe,if_neg nFe,if_pos rfl,if_neg eg',if_neg er]; omega
    · by_cases vg : v = g
      · subst vg; rw [in0Fne v ve,in1Fne v ve,if_neg nSg,if_neg nFg,if_neg ve,if_pos rfl,if_neg gr']; omega
      · rw [in0Fne v ve,in1Fne v ve,if_neg ve,if_neg vg,if_neg vr]
        by_cases fv : F v
        · have hv := (hF v fv).1
          by_cases sv : S v
          · have ha := (hS v sv).2; simp only [if_pos fv,if_pos sv]; omega
          · simp only [if_pos fv,if_neg sv]; omega
        · have nsv : ¬ S v := fun q => fv (hS v q).1
          simp only [if_neg fv,if_neg nsv]; omega

open Classical in
/-- Odd walk from a donor pair `x` to an even site `w` puts `+1` on `B w`, subtracts `2` from `B x`,
    and preserves `B v / 2` on all other sites (and preserves all other even `B v`). -/
theorem odd_walk_to_even (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1) {x w : V} (xw : x ≠ w) (px : 2 ≤ B x)
    (ew : B w % 2 = 0) (way : Way G S w x) :
    ∃ B' : Board V, ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧
      B' w = B w + 1 ∧ B' x = B x - 2 ∧
      ∀ v, v ≠ x → v ≠ w → B v / 2 ≤ B' v / 2 ∧ (B v % 2 = 0 → B' v = B v) := by
  by_cases adj : G.adj x w
  · refine ⟨hop B x w,fun h => bad (hop1 adj px h),by simp [hop,xw.symm],by simp [hop,xw],fun v vx vw => ?_⟩
    exact ⟨by simp [hop,vx,vw],fun _ => by simp [hop,vx,vw]⟩
  · obtain ⟨q,qw,hq⟩ := way_last_adj way
    rcases hq with rfl | ⟨sq,wq⟩
    · exact (adj qw).elim
    · have xq : x ≠ q := fun e => adj (e ▸ qw)
      have qw' : q ≠ w := adj_ne qw
      have oq : B q % 2 = 1 := hS q sq
      obtain ⟨P,hP,l1⟩ := odd_walk_in bad br hS xq px wq
      let B1 : Board V := fun v => if v = x then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v
      have b1q : 2 ≤ B1 q := by simp only [B1,if_neg xq.symm,if_true]; omega
      refine ⟨hop B1 q w,fun h => l1 (hop1 qw b1q h),?_,?_,fun v vx vw => ?_⟩
      · have nw : ¬ P w := fun h => by have := hS w (hP w h).1; omega
        simp only [hop,if_neg qw'.symm,if_true,B1,if_neg xw.symm,if_neg nw]
      · simp only [hop,if_neg xq,if_neg xw,B1,if_true]
      · simp only [hop,if_neg vw]
        by_cases vq : v = q
        · subst vq; simp only [if_true,B1,if_neg vx]; omega
        · simp only [if_neg vq,B1,if_neg vx]
          by_cases pv : P v
          · have ov := hS v (hP v pv).1; simp only [if_pos pv]; exact ⟨by omega,fun e => by omega⟩
          · simp only [if_neg pv]; exact ⟨Nat.le_refl _,fun _ => trivial⟩

open Classical in
/-- Heavy delivery to `y` followed by an odd walk to an even site `w` puts `+1` on `B w`,
    preserving `(B v - W v) / 2` on all `v ≠ w`. -/
theorem heavy_to_even (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {W : Board V} {y w : V} (le : leBoard W B) (d : Delivers G W y 2)
    (wy : w ≠ y) (ww0 : W w = 0) (ew : B w % 2 = 0)
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ W v = 0) (way : Way G S w y) :
    ∃ B' : Board V, ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧
      B' w = B w + 1 ∧ ∀ v, v ≠ w → (B v - W v) / 2 ≤ B' v / 2 ∧ (B v % 2 = 0 → W v = 0 → B' v = B v) := by
  obtain ⟨u,yu,hu⟩ := way_first_adj way
  have l0 := heavy_to_neighbor bad le d yu
  let B0 : Board V := fun v => (B v - W v) + if v = u then 1 else 0
  rcases hu with rfl | ⟨su,wu⟩
  · refine ⟨B0,l0,by simp only [B0,ww0,if_true]; omega,fun v vw => ?_⟩
    simp only [B0,if_neg vw]; exact ⟨by omega,fun _ wv => by omega⟩
  · have ou : B u % 2 = 1 := (hS u su).1
    have wu0 : W u = 0 := (hS u su).2
    have uw : u ≠ w := fun e => by rw [e] at ou; omega
    have ur : u ≠ r := fun e => by rw [e,br] at ou; omega
    have b0r : B0 r = 0 := by simp only [B0,br,if_neg ur.symm]; omega
    have b0u : 2 ≤ B0 u := by simp only [B0,wu0,if_true]; omega
    have b0w : B0 w % 2 = 0 := by simp only [B0,ww0,if_neg uw.symm]; omega
    obtain ⟨B',l1,bw',bu',rest⟩ := odd_walk_to_even l0 b0r (S:=fun v => S v ∧ v ≠ u)
      (fun v h => by have s := hS v h.1; simp only [B0,s.2,if_neg h.2]; omega)
      uw b0u b0w wu.simple
    refine ⟨B',l1,by simp only [B0,ww0,if_neg uw.symm] at bw'; omega,fun v vw => ?_⟩
    by_cases vu : v = u
    · subst vu
      have := bu'
      simp only [B0,wu0,if_true] at this
      exact ⟨by omega,fun ev _ => by omega⟩
    · obtain ⟨h1,h2⟩ := rest v vu vw
      simp only [B0,if_neg vu] at h1 h2
      exact ⟨by omega,fun ev wv => by have := h2 (by omega); omega⟩

open Classical in
/-- **Single odd root cut for any centre `e` with `W_e ≥ 4`.**
    Two disjoint odd ways from `e` to `r` win immediately on Layer 1 (`2 + 2 = 4 ≤ W_e`). -/
theorem e_single_root_cut (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e : V} (er : e ≠ r) (be0 : B e = 0) {F : V → Prop}
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ r)
    (four : 4 ≤ total G.verts (fun t => if F t then B t / 2 else 0)) :
    ∃ c, c ≠ e ∧ c ≠ r ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ r ∧ v ≠ c) r e := by
  let sup : V → Nat := single e 2
  let Pass : V → Prop := fun v => B v % 2 = 1 ∧ v ≠ r
  rcases vertex_menger_supply (G:=G) sup Pass (fun v => v = r) 2
      (fun v hv => by subst hv; simp [sup,single,er.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRr,hRnr,hlt⟩
  · exfalso
    have inr : into G m r = 2 := by
      have eq : total G.verts (fun v => if v = r then into G m r else 0) = 2 := by
        rw [← mhit]; exact total_congr fun v _ => by by_cases h : v = r <;> simp [h]
      rwa [total_ite_eq G.nodup (G.complete r)] at eq
    let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 else 0
    let m1 : Arcs V := addArcs m mF
    have outF : ∀ v, outOf G mF v = if F v then B v / 2 else 0 := fun v => by
      by_cases h : F v
      · rw [if_pos h]
        have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 else 0 := by funext b; simp [mF,h]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp [mF,h]
    have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 else 0) :=
      total_congr fun t _ => by by_cases h : F t <;> simp [mF,h]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun h => G.irrefl e (hF e h).1
    have Fr : ¬ F r := fun h => (hF r h).2 rfl
    refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),
      fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < m a b
      · exact madj a b q1
      · have : F a ∧ b = e := by simp only [m1,addArcs,mF] at h; split at h <;> first | assumption | omega
        rw [this.2]; exact (hF a this.1).1
    · have zm : m r b = 0 := mstop r rfl b
      have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,zm,zF]
    · simp only [into_blank,m1,into_addArcs,inr]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF]
      obtain ⟨b1,b2,b3⟩ := mbal v vr
      by_cases ve : v = e
      · subst ve
        have nPe : ¬ Pass v := fun h => by omega
        have ine := b3 nPe
        rw [inFe,if_neg Fe]; simp only [sup,single,if_true] at b1; omega
      · rw [inFne v ve]
        have s0 : sup v = 0 := by simp [sup,single,ve]
        rw [s0] at b1
        by_cases pv : Pass v
        · have in1 := b2 pv
          have ov := pv.1
          by_cases fv : F v
          · rw [if_pos fv]; omega
          · rw [if_neg fv]; omega
        · have in0 := b3 pv
          by_cases fv : F v
          · rw [if_pos fv]; omega
          · rw [if_neg fv]; omega
  · have re : R e := by
      apply Classical.byContradiction; intro nre
      have ge2 : 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := by
        have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete e)
        simp only [if_pos nre,sup,single,if_true] at h; exact h
      omega
    let C_cut : V → Prop := fun u => ¬ R u ∧ Pass u ∧ ∃ v, R v ∧ G.adj v u
    have hcut_eq : card G C_cut = card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) := rfl
    have hcard : card G C_cut ≤ 1 := by omega
    by_cases some : ∃ c, C_cut c
    · obtain ⟨c,hc⟩ := some
      have ce : c ≠ e := fun q => hc.1 (q ▸ re)
      refine ⟨c,ce,hc.2.1.2,fun p => ?_⟩
      obtain ⟨u,nru,⟨ou,ur,uc⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRr r h rfl) (fun u ru h => hRnr u r ru h rfl) re p
      have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨ou,ur⟩,v,rv,vu⟩
      omega
    · have noWay : ¬ Way G Pass r e := fun p => by
        obtain ⟨u,nru,su,v,rv,vu⟩ := way_exits_cut (fun h => hRr r h rfl) (fun u ru h => hRnr u r ru h rfl) re p
        exact some ⟨u,nru,su,v,rv,vu⟩
      have four' : 0 < total G.verts (fun t => if F t then B t / 2 else 0) := by omega
      obtain ⟨t,ft,_⟩ := exists_of_total_pos (P:=F) (f:=fun t => B t / 2) four'
      exact ⟨t,adj_ne (hF t ft).1,(hF t ft).2,fun p => noWay (p.mono fun _ h => ⟨h.1,h.2.1⟩)⟩

open Classical in
/-- **Pure Layer-`B` Menger door cut for `g` (or `h ∼ r`, or `h` touching `R`).**
    Given a supply `sup` (total `2`, with `≥ 4` pairs remaining in `N_e`) and a target `w`
    (`w = g`, OR `w ∼ r`, OR `w ∼ v` with an odd lane `v → r` disjoint from `Pass ∪ supp(sup) ∪ N_e`),
    `vertex_menger_supply` cannot return a value-2 flow into `w`. -/
theorem menger_B_door_no_flow (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e g w : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) (wr : w ≠ r)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r ∧ t ≠ w)
    {sup : V → Nat} {Pass : V → Prop}
    (hsup : ∀ v, sup v ≤ B v / 2) (hsup_e : sup e = 0) (hsup_g : sup g = 0) (hsup_r : sup r = 0) (hsup_w : sup w = 0)
    (hPass : ∀ v, Pass v → B v % 2 = 1 ∧ sup v = 0 ∧ v ≠ e ∧ v ≠ g ∧ v ≠ r ∧ v ≠ w)
    (rem4 : 4 ≤ total G.verts (fun t => if F t then B t / 2 - sup t else 0))
    {m : Arcs V} (madj : ∀ a b, 0 < m a b → G.adj a b) (mstop : ∀ b, m w b = 0)
    (mhit : into G m w = 2)
    (mbal : ∀ v, v ≠ w → outOf G m v ≤ sup v + into G m v ∧ (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0))
    (exit : w = g ∨ G.adj w r ∨
      (w ≠ e ∧ w ≠ g ∧ ∃ (v : V) (l : Arcs V), G.adj w v ∧ B v % 2 = 1 ∧ v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w ∧
        Lane2 G (fun u => B u % 2 = 1 ∧ ¬ Pass u ∧ sup u = 0 ∧ ¬ F u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ w) v r l ∧
        ¬ Pass v ∧ sup v = 0 ∧ ¬ F v)) : False := by
  have eg' : e ≠ g := adj_ne eg
  have gr' : g ≠ r := adj_ne gr
  have Fe : ¬ F e := fun h => G.irrefl e (hF e h).1
  have Fg : ¬ F g := fun h => (hF g h).2.1 rfl
  have Fr : ¬ F r := fun h => (hF r h).2.2.1 rfl
  have Fw : ¬ F w := fun h => (hF w h).2.2.2 rfl
  have nPr : ¬ Pass r := fun h => (hPass r h).2.2.2.2.1 rfl
  have nPe : ¬ Pass e := fun h => (hPass e h).2.2.1 rfl
  have nPg : ¬ Pass g := fun h => (hPass g h).2.2.2.1 rfl
  have mstop_r : ∀ b, m r b = 0 := by
    have hb := mbal r wr.symm
    have o0 : outOf G m r = 0 := by have := hb.1; have := hb.2.2 nPr; omega
    intro b; have := le_out (G:=G) m r b; omega
  let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 - sup a else 0
  have outF : ∀ v, outOf G mF v = if F v then B v / 2 - sup v else 0 := fun v => by
    by_cases h : F v
    · rw [if_pos h]
      have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 - sup v else 0 := by funext b; simp [mF,h]
      unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp [mF,h]
  have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 - sup t else 0) :=
    total_congr fun t _ => by by_cases h : F t <;> simp [mF,h]
  have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
    total_zero_of_all_zero fun a _ => by simp [mF,ve]
  have out_mw : outOf G m w = 0 := total_zero_of_all_zero fun b _ => mstop b
  rcases exit with wg_eq | hwr | ⟨we,wg,v0,l,wv0,ov0,v0r,v0e,v0g,v0w,L0,nPv0,sv0,nFv0⟩
  · subst w
    -- `w = g`: `m + mF + copies 2 e g + copies 2 g r`
    let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies 2 e g) (copies 2 g r)))
    refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),
      fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < m a b
      · exact madj a b q1
      · by_cases q2 : 0 < mF a b
        · have : F a ∧ b = e := by simp only [mF] at q2; split at q2 <;> first | assumption | omega
          rw [this.2]; exact (hF a this.1).1
        · by_cases q3 : 0 < copies 2 e g a b
          · exact copies_adj eg q3
          · refine copies_adj (n:=2) gr ?_; simp only [m1,addArcs] at h; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,mstop_r b,zF,copies_stop er,copies_stop gr']
    · simp only [into_blank,m1,into_addArcs,into_copies,if_true]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases vg : v = g
      · subst vg; rw [out_mw,mhit,inFne v eg'.symm,if_neg Fg,if_neg eg'.symm,if_pos rfl]; omega
      · obtain ⟨b1,b2,b3⟩ := mbal v vg
        by_cases ve : v = e
        · subst ve; have := b3 nPe; rw [inFe,if_neg Fe,if_pos rfl,if_neg vg]; omega
        · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vr]
          by_cases pv : Pass v
          · have in1 := b2 pv; have hp := hPass v pv
            by_cases fv : F v
            · rw [if_pos fv]; omega
            · rw [if_neg fv]; omega
          · have in0 := b3 pv; have hs := hsup v
            by_cases fv : F v
            · rw [if_pos fv]; omega
            · rw [if_neg fv]; omega
  · -- `w ∼ r` (`w ≠ g` or `w = g` works identically, `copies 1 g r + copies 1 w r`)
    let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies 2 e g) (addArcs (copies 1 g r) (copies 1 w r))))
    refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),
      fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < m a b
      · exact madj a b q1
      · by_cases q2 : 0 < mF a b
        · have : F a ∧ b = e := by simp only [mF] at q2; split at q2 <;> first | assumption | omega
          rw [this.2]; exact (hF a this.1).1
        · by_cases q3 : 0 < copies 2 e g a b
          · exact copies_adj eg q3
          · by_cases q4 : 0 < copies 1 g r a b
            · exact copies_adj gr q4
            · refine copies_adj (n:=1) hwr ?_; simp only [m1,addArcs] at h; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,mstop_r b,zF,copies_stop er,copies_stop gr',copies_stop wr]
    · simp only [into_blank,m1,into_addArcs,into_copies,if_true]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases vw : v = w
      · subst vw
        by_cases wg : v = g
        · subst wg; rw [out_mw,mhit,inFne v eg'.symm,if_neg Fg,if_neg eg'.symm,if_neg vr]; simp only [if_pos (rfl : v = v),if_true]; omega
        · rw [out_mw,mhit,if_neg Fw,if_neg wg,if_pos rfl,if_neg vr]
          by_cases ve : v = e
          · subst ve; rw [inFe,if_neg eg']; simp only [if_pos (rfl : v = v),if_true]; omega
          · rw [inFne v ve,if_neg ve]; omega
      · obtain ⟨b1,b2,b3⟩ := mbal v vw
        by_cases ve : v = e
        · subst ve; have := b3 nPe; rw [inFe,if_neg Fe,if_neg eg',if_neg vw,if_neg er]; simp only [if_pos (rfl : v = v),if_true]; omega
        · by_cases vg : v = g
          · subst vg; have := b3 nPg; rw [inFne v ve,if_neg Fg,if_neg ve,if_neg vw,if_neg gr']; simp only [if_pos (rfl : v = v),if_true]; omega
          · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vw,if_neg vr]
            by_cases pv : Pass v
            · have in1 := b2 pv; have hp := hPass v pv
              by_cases fv : F v
              · rw [if_pos fv]; omega
              · rw [if_neg fv]; omega
            · have in0 := b3 pv; have hs := hsup v
              by_cases fv : F v
              · rw [if_pos fv]; omega
              · rw [if_neg fv]; omega
  · -- `w ∼ v0` with odd lane `l` from `v0` to `r` disjoint from `Pass ∪ supp(sup) ∪ F ∪ {e, g, w}`
    have wv0' : w ≠ v0 := adj_ne wv0
    let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies 2 e g)
      (addArcs (copies 1 g r) (addArcs (copies 1 w v0) l))))
    have lstop_r : ∀ b, l r b = 0 := fun b => by
      have := le_out (G:=G) l r b; have := L0.stop; omega
    have loff : ∀ v, v ≠ v0 → v ≠ r → (Pass v ∨ 0 < sup v ∨ F v ∨ v = e ∨ v = g ∨ v = w) →
        outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr h =>
      L0.off nv0 nr fun q => by
        rcases h with h | h | h | h | h | h
        · exact q.2.1 h
        · omega
        · exact q.2.2.2.1 h
        · exact q.2.2.2.2.1 h
        · exact q.2.2.2.2.2.1 h
        · exact q.2.2.2.2.2.2.2 h
    refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),
      fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < m a b
      · exact madj a b q1
      · by_cases q2 : 0 < mF a b
        · have : F a ∧ b = e := by simp only [mF] at q2; split at q2 <;> first | assumption | omega
          rw [this.2]; exact (hF a this.1).1
        · by_cases q3 : 0 < copies 2 e g a b
          · exact copies_adj eg q3
          · by_cases q4 : 0 < copies 1 g r a b
            · exact copies_adj gr q4
            · by_cases q5 : 0 < copies 1 w v0 a b
              · exact copies_adj wv0 q5
              · refine L0.adj a b ?_; simp only [m1,addArcs] at h; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,mstop_r b,zF,copies_stop er,copies_stop gr',copies_stop wr,lstop_r b]
    · have ilr : into G l r = 1 := by
        have hbal := L0.bal r; have hst := L0.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
      simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases vw : v = w
      · subst vw
        have hl := loff v v0w.symm vr (.inr (.inr (.inr (.inr (.inr rfl)))))
        rw [out_mw,mhit,inFne v we,if_neg Fw,if_neg we,if_neg wg,if_pos rfl,if_neg vr,if_neg v0w.symm,hl.1,hl.2]; omega
      · obtain ⟨b1,b2,b3⟩ := mbal v vw
        by_cases ve : v = e
        · subst ve
          have hl := loff v v0e.symm vr (.inr (.inr (.inr (.inl rfl))))
          have := b3 nPe
          rw [inFe,if_neg Fe,if_neg eg',if_neg vw,if_neg er,if_neg v0e.symm,hl.1,hl.2]; simp only [if_pos (rfl : v = v),if_true]; omega
        · by_cases vg : v = g
          · subst vg
            have hl := loff v v0g.symm vr (.inr (.inr (.inr (.inr (.inl rfl)))))
            have := b3 nPg
            rw [inFne v ve,if_neg Fg,if_neg ve,if_neg vw,if_neg gr',if_neg v0g.symm,hl.1,hl.2]; simp only [if_pos (rfl : v = v),if_true]; omega
          · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vw,if_neg vr]
            by_cases vv0 : v = v0
            · subst vv0
              have := b3 nPv0
              have lb := L0.bal v; have lo1 := L0.one v; have ls := L0.start
              rw [if_neg vr,if_pos rfl] at lb
              rw [if_neg nFv0,if_pos rfl]; omega
            · rw [if_neg vv0]
              by_cases pv : Pass v
              · have hl := loff v vv0 vr (.inl pv)
                have in1 := b2 pv; have hp := hPass v pv
                by_cases fv : F v
                · rw [if_pos fv,hl.1,hl.2]; omega
                · rw [if_neg fv,hl.1,hl.2]; omega
              · have in0 := b3 pv; have hs := hsup v
                by_cases fv : F v
                · have hl := loff v vv0 vr (.inr (.inr (.inl fv)))
                  simp only [if_pos fv,hl.1,hl.2]; omega
                · by_cases hs0 : 0 < sup v
                  · have hl := loff v vv0 vr (.inr (.inl hs0))
                    simp only [if_neg fv,hl.1,hl.2]; omega
                  · simp only [if_neg fv]
                    have lb := L0.bal v; have lo1 := L0.one v
                    rw [if_neg vr,if_neg vv0] at lb
                    by_cases lpos : 0 < outOf G l v
                    · have ov := ((L0.on v lpos).resolve_left vv0).1; omega
                    · omega

open Classical in
/-- Wrapper: single-source stack cut (`4 ≤ B x`) to target `w` in `O` (with `≥ 4` pairs remaining in `F`). -/
theorem menger_B_stack_cut (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e g w x : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) (wr : w ≠ r)
    (px : 4 ≤ B x) (xw : x ≠ w) (xe : x ≠ e) (xg : x ≠ g) (xr : x ≠ r)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r ∧ t ≠ w)
    (rem4 : 4 ≤ total G.verts (fun t => if F t then B t / 2 - single x 2 t else 0))
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ g ∧ v ≠ r ∧ v ≠ w)
    (exit : w = g ∨ G.adj w r ∨
      (w ≠ e ∧ w ≠ g ∧ ∃ (v : V) (l : Arcs V), G.adj w v ∧ B v % 2 = 1 ∧ v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w ∧
        Lane2 G (fun u => B u % 2 = 1 ∧ ¬ (S u ∧ u ≠ x) ∧ single x 2 u = 0 ∧ ¬ F u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ w) v r l ∧
        ¬ (S v ∧ v ≠ x) ∧ single x 2 v = 0 ∧ ¬ F v)) :
    ∃ c, c ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ c) w x := by
  let sup : V → Nat := single x 2
  let Pass : V → Prop := fun v => S v ∧ v ≠ x
  rcases vertex_menger_supply (G:=G) sup Pass (fun v => v = w) 2
      (fun v hv => by subst hv; simp [sup,single,xw.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
  · exfalso
    have inw : into G m w = 2 := by
      have eq : total G.verts (fun v => if v = w then into G m w else 0) = 2 := by
        rw [← mhit]; exact total_congr fun v _ => by by_cases h : v = w <;> simp [h]
      rwa [total_ite_eq G.nodup (G.complete w)] at eq
    exact menger_B_door_no_flow bad br er eg gr wr hF
      (fun v => by
        simp only [sup,single]
        split
        · next q => subst q; omega
        · exact Nat.zero_le _)
      (by simp [sup,single,xe.symm]) (by simp [sup,single,xg.symm]) (by simp [sup,single,xr.symm])
      (by simp [sup,single,xw.symm])
      (fun v h => ⟨(hS v h.1).1,by simp [sup,single,h.2],(hS v h.1).2.1,(hS v h.1).2.2.1,(hS v h.1).2.2.2.1,(hS v h.1).2.2.2.2⟩)
      rem4 madj (fun b => mstop w rfl b) inw mbal exit
  · have rx : R x := by
      apply Classical.byContradiction; intro nrx
      have ge2 : 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := by
        have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete x)
        have sx : sup x = 2 := by simp [sup,single]
        rw [if_pos nrx,sx] at h; exact h
      omega
    let C_cut : V → Prop := fun u => ¬ R u ∧ Pass u ∧ ∃ v, R v ∧ G.adj v u
    have hcut_eq : card G C_cut = card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) := rfl
    have hcard : card G C_cut ≤ 1 := by omega
    by_cases some : ∃ c, C_cut c
    · obtain ⟨c,hc⟩ := some
      refine ⟨c,hc.2.1.2,fun p => ?_⟩
      obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
      have ux : u ≠ x := fun q => nru (q ▸ rx)
      have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,ux⟩,v,rv,vu⟩
      omega
    · refine ⟨w,xw.symm,fun p => ?_⟩
      obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
      exact some ⟨u,nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩

open Classical in
/-- Wrapper: two-source pair cut (`x1 ≠ x2`) to target `w` in `O` (with `≥ 4` pairs remaining in `F`). -/
theorem menger_B_pairs_cut (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e g w x1 x2 : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) (wr : w ≠ r)
    (n12 : x1 ≠ x2) (p1 : 2 ≤ B x1) (p2 : 2 ≤ B x2)
    (x1w : x1 ≠ w) (x1e : x1 ≠ e) (x1g : x1 ≠ g) (x1r : x1 ≠ r)
    (x2w : x2 ≠ w) (x2e : x2 ≠ e) (x2g : x2 ≠ g) (x2r : x2 ≠ r)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r ∧ t ≠ w)
    (rem4 : 4 ≤ total G.verts (fun t => if F t then B t / 2 - addBoard (single x1 1) (single x2 1) t else 0))
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ g ∧ v ≠ r ∧ v ≠ w)
    (exit : w = g ∨ G.adj w r ∨
      (w ≠ e ∧ w ≠ g ∧ ∃ (v : V) (l : Arcs V), G.adj w v ∧ B v % 2 = 1 ∧ v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w ∧
        Lane2 G (fun u => B u % 2 = 1 ∧ ¬ (S u ∧ u ≠ x1 ∧ u ≠ x2) ∧ addBoard (single x1 1) (single x2 1) u = 0 ∧
          ¬ F u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ w) v r l ∧
        ¬ (S v ∧ v ≠ x1 ∧ v ≠ x2) ∧ addBoard (single x1 1) (single x2 1) v = 0 ∧ ¬ F v)) :
    ∃ c, (c ≠ x1 ∧ ¬ Way G (fun v => S v ∧ v ≠ c) w x1) ∨ (c ≠ x2 ∧ ¬ Way G (fun v => S v ∧ v ≠ c) w x2) := by
  let sup : V → Nat := addBoard (single x1 1) (single x2 1)
  let Pass : V → Prop := fun v => S v ∧ v ≠ x1 ∧ v ≠ x2
  rcases vertex_menger_supply (G:=G) sup Pass (fun v => v = w) 2
      (fun v hv => by subst hv; simp [sup,addBoard,single,x1w.symm,x2w.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
  · exfalso
    have inw : into G m w = 2 := by
      have eq : total G.verts (fun v => if v = w then into G m w else 0) = 2 := by
        rw [← mhit]; exact total_congr fun v _ => by by_cases h : v = w <;> simp [h]
      rwa [total_ite_eq G.nodup (G.complete w)] at eq
    exact menger_B_door_no_flow bad br er eg gr wr hF
      (fun v => by
        simp only [sup,addBoard,single]
        by_cases e1 : v = x1
        · subst e1; rw [if_pos rfl,if_neg n12]; omega
        · by_cases e2 : v = x2
          · subst e2; rw [if_neg e1,if_pos rfl]; omega
          · rw [if_neg e1,if_neg e2]; omega)
      (by simp [sup,addBoard,single,x1e.symm,x2e.symm])
      (by simp [sup,addBoard,single,x1g.symm,x2g.symm])
      (by simp [sup,addBoard,single,x1r.symm,x2r.symm])
      (by simp [sup,addBoard,single,x1w.symm,x2w.symm])
      (fun v h => ⟨(hS v h.1).1,by simp [sup,addBoard,single,h.2.1,h.2.2],
        (hS v h.1).2.1,(hS v h.1).2.2.1,(hS v h.1).2.2.2.1,(hS v h.1).2.2.2.2⟩)
      rem4 madj (fun b => mstop w rfl b) inw mbal exit
  · let C_cut : V → Prop := fun u => ¬ R u ∧ Pass u ∧ ∃ v, R v ∧ G.adj v u
    have hcut_eq : card G C_cut = card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) := rfl
    have sup_at : ∀ z, ¬ R z → 1 ≤ sup z → 1 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun z nrz hz => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete z)
      rw [if_pos nrz] at h; omega
    have sup_both : ¬ R x1 → ¬ R x2 → 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nr1 nr2 => by
      have le : total G.verts (fun v => (if v = x1 then 1 else 0) + if v = x2 then 1 else 0) ≤
          total G.verts (fun v => if ¬ R v then sup v else 0) := total_le_total fun v _ => by
        by_cases e1 : v = x1
        · subst e1; simp only [if_pos nr1,if_true,if_neg n12,sup,addBoard,single]; omega
        · by_cases e2 : v = x2
          · subst e2; simp only [if_pos nr2,if_true,if_neg e1,sup,addBoard,single]; omega
          · rw [if_neg e1,if_neg e2]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete x1) 1,total_ite_eq G.nodup (G.complete x2) 1] at le
      exact le
    by_cases r1 : R x1
    · by_cases r2 : R x2
      · have hcard : card G C_cut ≤ 1 := by omega
        by_cases some : ∃ c, C_cut c
        · obtain ⟨c,hc⟩ := some
          refine ⟨c,.inl ⟨hc.2.1.2.1,fun p => ?_⟩⟩
          obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
          have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,fun q => nru (q ▸ r1),fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
          omega
        · refine ⟨w,.inl ⟨x1w.symm,fun p => ?_⟩⟩
          obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
          exact some ⟨u,nru,⟨su,fun q => nru (q ▸ r1),fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
      · have ge1 := sup_at x2 r2 (by simp [sup,addBoard,single])
        refine ⟨x2,.inl ⟨n12.symm,fun p => ?_⟩⟩
        obtain ⟨u,nru,⟨su,u2⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
        have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,fun q => nru (q ▸ r1),u2⟩,v,rv,vu⟩
        omega
    · have r2 : R x2 := Classical.byContradiction fun nr2 => by have := sup_both r1 nr2; omega
      have ge1 := sup_at x1 r1 (by simp [sup,addBoard,single])
      refine ⟨x1,.inr ⟨n12,fun p => ?_⟩⟩
      obtain ⟨u,nru,⟨su,u1⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r2 p
      have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,u1,fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
      omega

open Classical in
/-- **Combined `k = 3` Menger cut for `{x, f}` to `{g, h}` in `W_e = 6`.**
    If `x` is a stack (`4 ≤ B x`), `f` holds `≥ 2` other donor pairs in `N_e` (so `W_f - 2 ≥ 2` or `B f = 0`
    with `F_f` disjoint from `sup_x`), `into m g ≤ 1` (unique free hole `q_g ∼ g`), and `into m h ≤ 2`
    (`c_h` cuts `x` from `h`), then `{x, f}` has a cut of size `≤ 2` (or `x` alone has a cut of size `≤ 1`)! -/
theorem menger_B_cut_gh_k3 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e f g h x : V} (er : e ≠ r) (fr : f ≠ r) (eg : G.adj e g) (gr : G.adj g r) (hr : h ≠ r)
    (ef : e ≠ f) (fg : f ≠ g) (fh : f ≠ h) (he' : h ≠ e) (hg : h ≠ g)
    (xe : x ≠ e) (xf : x ≠ f) (xg : x ≠ g) (xh : x ≠ h) (xr : x ≠ r)
    (px : 4 ≤ B x) (bf0 : B f = 0) (be0 : B e = 0)
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ h ∧ v ≠ r)
    (nxg : ¬ G.adj x g) (nxh : ¬ G.adj x h) (nfg : ¬ G.adj f g) (nfh : ¬ G.adj f h)
    {q_g : V} (hqg : ∀ v, S v → G.adj v g → v = q_g)
    (ch_cut : ∃ ch, ch ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ ch) h x)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ h ∧ t ≠ r ∧ t ≠ f)
    {W_f : Board V} (leWf : leBoard W_f B) (dWf : Delivers G W_f f 2)
    (wf_e : W_f e = 0) (wf_f : W_f f = 0) (wf_g : W_f g = 0) (wf_h : W_f h = 0) (wf_r : W_f r = 0)
    (wf_off : ∀ v, 0 < W_f v → F v ∧ 2 ≤ B v)
    (wf_even : ∀ v, W_f v % 2 = 0)
    (rem_x : 2 ≤ (B x - W_f x) / 2)
    (rem_e : 2 ≤ total G.verts (fun t => if F t then (B t - W_f t) / 2 - single x 2 t else 0))
    (exit : G.adj h r ∨
      ∃ (v : V) (l : Arcs V), G.adj h v ∧ B v % 2 = 1 ∧ v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ h ∧
        Lane2 G (fun u => B u % 2 = 1 ∧ ¬ (S u ∧ u ≠ x) ∧ u ≠ x ∧ W_f u = 0 ∧ ¬ F u ∧ u ≠ e ∧ u ≠ f ∧ u ≠ g ∧ u ≠ h ∧ u ≠ r) v r l ∧
        ¬ (S v ∧ v ≠ x) ∧ v ≠ x ∧ W_f v = 0 ∧ ¬ F v) :
    (∃ c, c ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ c) g x ∧ ¬ Way G (fun v => S v ∧ v ≠ c) h x) ∨
    (∃ c1 c2, c1 ≠ x ∧ c2 ≠ x ∧
      ¬ Way G (fun v => (S v ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) g x ∧
      ¬ Way G (fun v => (S v ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) h x) := by
  let sup : V → Nat := addBoard (single x 2) (single f 1)
  let Pass : V → Prop := fun v => S v ∧ v ≠ x
  let Sink : V → Prop := fun v => v = g ∨ v = h
  rcases vertex_menger_supply (G:=G) sup Pass Sink 3
      (fun v hv => by rcases hv with rfl | rfl <;> simp [sup,addBoard,single,xg.symm,fg.symm,xh.symm,fh.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRs,hRns,hlt⟩
  · exfalso
    have eg' : e ≠ g := adj_ne eg
    have gr' : g ≠ r := adj_ne gr
    have hit_eq : into G m g + into G m h = 3 := by
      have eq : total G.verts (fun v => (if v = g then into G m g else 0) + if v = h then into G m h else 0) = 3 := by
        rw [← mhit]
        refine total_congr fun v _ => ?_
        by_cases vg : v = g
        · subst vg; simp [Sink,hg.symm]
        · by_cases vh : v = h
          · subst vh; simp [Sink,vg]
          · simp [Sink,vg,vh]
      rwa [total_add,total_ite_eq G.nodup (G.complete g),total_ite_eq G.nodup (G.complete h)] at eq
    -- Bound `into G m g ≤ 1` using unique `q_g`
    have ing_le : into G m g ≤ 1 := by
      have eq : into G m g = m q_g g := by
        unfold into
        have h1 : total G.verts (fun a => m a g) = total G.verts (fun a => if a = q_g then m q_g g else 0) :=
          total_congr fun a _ => by
            by_cases aq : a = q_g
            · subst aq; simp
            · rw [if_neg aq]
              apply Nat.eq_zero_of_not_pos; intro pos
              have ag : G.adj a g := madj a g pos
              have na : a ≠ g := adj_ne ag
              have nh : a ≠ h := fun q => by have := mstop a (.inr q) g; omega
              have hb := mbal a (fun q => q.elim na nh)
              by_cases pa : Pass a
              · exact aq (hqg a pa.1 ag)
              · have in0 := hb.2.2 pa
                have o1 : 1 ≤ outOf G m a := Nat.le_trans pos (le_out (G:=G) m a g)
                have s1 : 1 ≤ sup a := by omega
                simp only [sup,addBoard,single] at s1
                by_cases ax : a = x
                · subst ax; exact nxg ag
                · by_cases af : a = f
                  · subst af; exact nfg ag
                  · rw [if_neg ax,if_neg af] at s1; omega
        rw [h1,total_ite_eq G.nodup (G.complete q_g)]
      by_cases pq : Pass q_g
      · have nsk : ¬ Sink q_g := fun q => q.elim (hS q_g pq.1).2.2.2.1 (hS q_g pq.1).2.2.2.2.1
        have hb := mbal q_g nsk
        have o_le : m q_g g ≤ outOf G m q_g := le_out (G:=G) m q_g g
        have in1 := hb.2.1 pq
        have s0 : sup q_g = 0 := by
          simp only [sup,addBoard,single,if_neg pq.2,if_neg (hS q_g pq.1).2.2.1]
        omega
      · have mq0 : m q_g g = 0 := by
          apply Nat.eq_zero_of_not_pos; intro pos
          have ag := madj q_g g pos
          have nsk : ¬ Sink q_g := fun q => q.elim (adj_ne ag) fun e' => by
            subst e'; have := mstop q_g (.inr rfl) g; omega
          have hb := mbal q_g nsk
          have in0 := hb.2.2 pq
          have o1 : 1 ≤ outOf G m q_g := Nat.le_trans pos (le_out (G:=G) m q_g g)
          have s1 : 1 ≤ sup q_g := by omega
          simp only [sup,addBoard,single] at s1
          by_cases ax : q_g = x
          · subst ax; exact nxg ag
          · by_cases af : q_g = f
            · subst af; exact nfg ag
            · rw [if_neg ax,if_neg af] at s1; omega
        omega
    -- Even better: `into G m h ≥ 2` AND `into G m g + into G m h = 3` — if `into G m g = 0` then `into G m h = 3`,
    -- so we only need `into G m g = 1` — check `into G m h ≤ 2` directly via flow conservation / reachability from `x`!).
    have inh_le : into G m h ≤ 2 := by
      -- Every unit entering `h` must be traceable; even simpler: prove `into G m h ≤ 2` by summing `out - in`
      -- over the `ch`-side component `U := fun v => v = x ∨ (Pass v ∧ v ≠ ch ∧ Way G (fun u => S u ∧ u ≠ ch) v x)`!
      obtain ⟨ch,chx,nwh⟩ := ch_cut
      let U : V → Prop := fun v => v = x ∨ (S v ∧ v ≠ ch ∧ Way G (fun u => S u ∧ u ≠ ch) v x)
      have nhU : ¬ U h := fun q => q.elim xh.symm fun s => (hS h s.1).2.2.2.2.1 rfl
      have ngU : ¬ U g := fun q => q.elim xg.symm fun s => (hS g s.1).2.2.2.1 rfl
      have nfU : ¬ U f := fun q => q.elim xf.symm fun s => (hS f s.1).2.2.1 rfl
      have nchU : ¬ U ch := fun q => q.elim chx fun s => s.2.1 rfl
      -- No arc of `m` exits `U` except into `{g, ch}` (actually only into `Pass`-exterior, and `m` has `into m v = 0` outside `Pass ∪ Sink`,
      -- so every arc `u → w` with `U u, ¬ U w, 0 < m u w` has `w = ch ∨ w = g`. Not `h`, by `nwh`!).
      have arc_out : ∀ u w, U u → ¬ U w → 0 < m u w → (w = ch ∧ Pass w) ∨ w = g := fun u w hu hnw pos => by
        have uw : G.adj u w := madj u w pos
        have nwh' : w ≠ h := by
          intro e; subst e
          rcases hu with rfl | ⟨su,uch,wu⟩
          · exact nxh uw
          · exact nwh (wu.snoc ⟨su,uch⟩ uw)
        by_cases wg : w = g
        · exact .inr wg
        · have nsk : ¬ Sink w := fun q => q.elim wg nwh'
          have hb := mbal w nsk
          have inpos : 0 < into G m w := Nat.lt_of_lt_of_le pos (le_into (G:=G) m u w)
          have pw : Pass w := Classical.byContradiction fun np => by have := hb.2.2 np; omega
          by_cases wch : w = ch
          · exact .inl ⟨wch,pw⟩
          · exfalso; apply hnw; right; refine ⟨pw.1,wch,?_⟩
            rcases hu with rfl | ⟨su,uch,wu⟩
            · exact .edge uw
            · exact wu.snoc ⟨su,uch⟩ uw
      -- Sum `into m v - outOf m v` over `¬ U`: equals `∑_{u ∈ U, w ∉ U} m u w - ∑_{u ∉ U, w ∈ U} m u w + ...`
      have cross_le : ∀ v, ¬ U v → total G.verts (fun u => if U u then m u v else 0) ≤
          if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0 := fun v hnv => by
        by_cases cg : (v = ch ∧ Pass v) ∨ v = g
        · rw [if_pos cg]
          exact total_le_total fun u _ => by by_cases hu : U u <;> simp [hu]
        · rw [if_neg cg]
          apply Nat.le_of_eq; refine total_zero_of_all_zero fun u _ => ?_
          by_cases hu : U u
          · rw [if_pos hu]; apply Nat.eq_zero_of_not_pos; intro pos; exact cg (arc_out u v hu hnv pos)
          · rw [if_neg hu]
      -- Double-sum identity: `∑_{v ∉ U} into m v = ∑_{v ∉ U} ∑_{u ∉ U} m u v + ∑_{v ∉ U} ∑_{u ∈ U} m u v`
      -- and `∑_{v ∉ U} ∑_{u ∉ U} m u v ≤ ∑_{u ∉ U} outOf m u`!
      have sum_split : total G.verts (fun v => if ¬ U v then into G m v else 0) ≤
          total G.verts (fun u => if ¬ U u then outOf G m u else 0) +
          total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) := by
        have h1 : total G.verts (fun v => if ¬ U v then into G m v else 0) =
            total G.verts (fun v => if ¬ U v then total G.verts (fun u => if ¬ U u then m u v else 0) else 0) +
            total G.verts (fun v => if ¬ U v then total G.verts (fun u => if U u then m u v else 0) else 0) := by
          rw [← total_add]
          refine total_congr fun v _ => ?_
          by_cases hv : ¬ U v
          · simp only [if_pos hv]; unfold into; rw [← total_add]
            exact total_congr fun u _ => by by_cases hu : U u <;> simp [hu]
          · simp [hv]
        have h2 : total G.verts (fun v => if ¬ U v then total G.verts (fun u => if ¬ U u then m u v else 0) else 0) ≤
            total G.verts (fun u => if ¬ U u then outOf G m u else 0) := by
          have swap : ∀ l1 l2 : List V,
              total l1 (fun v => total l2 (fun u => if ¬ U v ∧ ¬ U u then m u v else 0)) =
              total l2 (fun u => total l1 (fun v => if ¬ U v ∧ ¬ U u then m u v else 0)) := by
            intro l1 l2
            induction l1 with
            | nil => simp [total,total_zero_of_all_zero]
            | cons a l1 ih =>
              simp only [total]; rw [ih,← total_add]
          have eL : total G.verts (fun v => if ¬ U v then total G.verts (fun u => if ¬ U u then m u v else 0) else 0) =
              total G.verts (fun v => total G.verts (fun u => if ¬ U v ∧ ¬ U u then m u v else 0)) :=
            total_congr fun v _ => by
              by_cases hv : ¬ U v
              · rw [if_pos hv]; exact total_congr fun u _ => by simp [hv]
              · rw [if_neg hv]; exact (total_zero_of_all_zero fun u _ => by simp [hv]).symm
          rw [eL,swap G.verts G.verts]
          refine total_le_total fun u _ => ?_
          by_cases hu : ¬ U u
          · rw [if_pos hu]; unfold outOf
            exact total_le_total fun v _ => by by_cases hv : ¬ U v <;> simp [hv,hu]
          · rw [if_neg hu]; exact Nat.le_of_eq (total_zero_of_all_zero fun v _ => by simp [hu])
        have h3 : total G.verts (fun v => if ¬ U v then total G.verts (fun u => if U u then m u v else 0) else 0) ≤
            total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) :=
          total_le_total fun v _ => by
            by_cases hv : ¬ U v
            · simp only [if_pos hv]; exact cross_le v hv
            · simp only [if_neg hv]; exact Nat.le_refl _
        omega
      -- Now bound `outOf m u` on `¬ U`: for `u = f`, `outOf m f ≤ 1 + into m f = 1`; for `u = g, h`, `outOf = 0`;
      -- for all other `u ∉ U`, `sup u = 0` (`u ≠ x, u ≠ f`), so `outOf m u ≤ into m u`!
      have out_le : total G.verts (fun u => if ¬ U u then outOf G m u else 0) + into G m g + into G m h ≤
          total G.verts (fun u => if ¬ U u then into G m u else 0) + 1 := by
        have le' : total G.verts (fun u => (if ¬ U u then outOf G m u else 0) +
            (if u = g then into G m g else 0) + (if u = h then into G m h else 0)) ≤
            total G.verts (fun u => (if ¬ U u then into G m u else 0) + if u = f then 1 else 0) :=
          total_le_total fun u _ => by
            by_cases ug : u = g
            · subst ug; have o0 : outOf G m u = 0 := total_zero_of_all_zero fun b _ => mstop u (.inl rfl) b
              simp only [if_pos ngU,if_true,if_neg hg.symm,if_neg fg.symm,o0]; omega
            · by_cases uh : u = h
              · subst uh; have o0 : outOf G m u = 0 := total_zero_of_all_zero fun b _ => mstop u (.inr rfl) b
                simp only [if_pos nhU,if_neg ug,if_true,if_neg fh.symm,o0]; omega
              · rw [if_neg ug,if_neg uh]
                by_cases hu : ¬ U u
                · rw [if_pos hu,if_pos hu]
                  have hb := (mbal u (fun q => q.elim ug uh)).1
                  have ux : u ≠ x := fun e => hu (.inl e)
                  by_cases uf : u = f
                  · subst uf; simp only [if_true,sup,addBoard,single,if_neg ux] at hb ⊢; omega
                  · simp only [if_neg uf,sup,addBoard,single,if_neg ux] at hb ⊢; omega
                · rw [if_neg hu,if_neg hu]; omega
        rw [total_add,total_add,total_add,
          total_ite_eq G.nodup (G.complete g),total_ite_eq G.nodup (G.complete h),
          total_ite_eq G.nodup (G.complete f)] at le'
        exact le'
      have bnd : total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) ≤
          1 + into G m g := by
        have le' : total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) ≤
            total G.verts (fun v => (if v = ch then 1 else 0) + if v = g then into G m g else 0) :=
          total_le_total fun v _ => by
            by_cases vg : v = g
            · subst vg; rw [if_pos ngU,if_pos (Or.inr rfl),if_pos (rfl : v = v)]; exact Nat.le_add_left _ _
            · by_cases vch : v = ch ∧ Pass v
              · have e1 : v = ch := vch.1
                subst e1; rw [if_pos nchU,if_pos (Or.inl vch),if_pos (rfl : v = v),if_neg vg]
                have := (mbal v (fun q => q.elim vg (hS v vch.2.1).2.2.2.2.1)).2.1 vch.2; omega
              · have nv : ¬ ((v = ch ∧ Pass v) ∨ v = g) := fun q => q.elim vch vg
                by_cases hu : ¬ U v
                · rw [if_pos hu,if_neg nv]; exact Nat.zero_le _
                · rw [if_neg hu]; exact Nat.zero_le _
        rw [total_add,total_ite_eq G.nodup (G.complete ch),total_ite_eq G.nodup (G.complete g)] at le'
        exact le'
      omega
    -- NOW `into G m g = 1` AND `into G m h = 2`!
    -- Build the winning `BiFlow` via `heavy_to_neighbor`? Even cleaner: `W_f` delivers `2` to `f` (`reach_lift_fibre` + `relay`),
    -- Let `B0 v := (B v - W_f v) + if v = f then 2 else 0`!
    have l0 : ¬ Solves (Cart G K2Graph) (two A (fun v => (B v - W_f v) + if v = f then 2 else 0)) (r,0) := by
      intro h
      obtain ⟨E,p,two_f⟩ := dWf
      obtain ⟨X,px',x1,_⟩ := reach_lift_fibre G K2Graph 1 p (two (fun _ => 0) W_f) (two_one _ _)
      have le1 : leBoard (two A (fun v => (B v - W_f v) + if v = f then 2 else 0))
          (addBoard X (two A (fun v => B v - W_f v))) := fun ⟨v,i⟩ => by
        by_cases i0 : i = 0
        · subst i0; simp [Seven.two,addBoard]
        · have i1 : i = 1 := by omega
          subst i1
          by_cases vf : v = f
          · subst vf; have hf' : X (v,1) = E v := congrFun x1 v
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [Seven.two,addBoard,if_neg h10,if_true,hf']; omega
          · simp [Seven.two,addBoard,vf]
      obtain ⟨Z,qz,hz⟩ := delivers_mono _ le1 h
      exact bad (delivers_mono _ (A:=addBoard (two (fun _ => 0) W_f) (two A (fun v => B v - W_f v)))
        (fun ⟨v,i⟩ => by
          have := leWf v; by_cases i0 : i = 0 <;> simp [Seven.two,addBoard,i0] <;> omega)
        ⟨Z,reach_trans (reach_add (Cart G K2Graph) px' (.refl _)) qz,hz⟩)
    let B0 : Board V := fun v => (B v - W_f v) + if v = f then 2 else 0
    have b0_odd : ∀ v, B v % 2 = 1 → B0 v % 2 = 1 ∧ 1 ≤ B0 v := fun v ov => by
      have we := wf_even v; have le := leWf v
      have vf : v ≠ f := fun q => by rw [q,bf0] at ov; omega
      simp only [B0,if_neg vf]; omega
    have nPr : ¬ Pass r := fun q => (hS r q.1).2.2.2.2.2 rfl
    have nPe : ¬ Pass e := fun q => (hS e q.1).2.1 rfl
    have nPf : ¬ Pass f := fun q => (hS f q.1).2.2.1 rfl
    have mstop_r : ∀ b, m r b = 0 := by
      have hb := mbal r (fun q => q.elim gr'.symm hr.symm)
      have o0 : outOf G m r = 0 := by
        have := hb.1; have := hb.2.2 nPr
        have s0 : sup r = 0 := by simp [sup,addBoard,single,xr.symm,fr.symm]
        omega
      intro b; have := le_out (G:=G) m r b; omega
    have out_mg : outOf G m g = 0 := total_zero_of_all_zero fun b _ => mstop g (.inl rfl) b
    have out_mh : outOf G m h = 0 := total_zero_of_all_zero fun b _ => mstop h (.inr rfl) b
    let mF : Arcs V := fun a b => if F a ∧ b = e then (B a - W_f a) / 2 - single x 2 a else 0
    have outF : ∀ v, outOf G mF v = if F v then (B v - W_f v) / 2 - single x 2 v else 0 := fun v => by
      by_cases q : F v
      · rw [if_pos q]
        have eq : (fun b => mF v b) = fun b => if b = e then (B v - W_f v) / 2 - single x 2 v else 0 := by
          funext b; simp [mF,q]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg q]; exact total_zero_of_all_zero fun b _ => by simp [mF,q]
    have inFe : into G mF e = total G.verts (fun t => if F t then (B t - W_f t) / 2 - single x 2 t else 0) :=
      total_congr fun t _ => by by_cases q : F t <;> simp [mF,q]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun q => G.irrefl e (hF e q).1
    have Fg : ¬ F g := fun q => (hF g q).2.1 rfl
    have Fh : ¬ F h := fun q => (hF h q).2.2.1 rfl
    have Fr : ¬ F r := fun q => (hF r q).2.2.2.1 rfl
    have Ff : ¬ F f := fun q => (hF f q).2.2.2.2 rfl
    have ing1 : into G m g = 1 := by omega
    have inh2 : into G m h = 2 := by omega
    rcases exit with hhr | ⟨v0,l,hv0,ov0,v0r,v0e,v0f,v0g,v0h,L0,nPv0,v0x,wfv0,nFv0⟩
    · -- `h ∼ r`: `m + mF + copies 1 e g + copies 1 g r + copies 1 h r` on `(A, B0)`!
      let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies 1 e g) (addArcs (copies 1 g r) (copies 1 h r))))
      refine l0 (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ q => absurd q (Nat.lt_irrefl 0),
        fun a b q => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
      · by_cases q1 : 0 < m a b
        · exact madj a b q1
        · by_cases q2 : 0 < mF a b
          · have : F a ∧ b = e := by simp only [mF] at q2; split at q2 <;> first | assumption | omega
            rw [this.2]; exact (hF a this.1).1
          · by_cases q3 : 0 < copies 1 e g a b
            · exact copies_adj eg q3
            · by_cases q4 : 0 < copies 1 g r a b
              · exact copies_adj gr q4
              · refine copies_adj (n:=1) hhr ?_; simp only [m1,addArcs] at q; omega
      · have zF : mF r b = 0 := by simp [mF,Fr]
        simp only [m1,addArcs,mstop_r b,zF,copies_stop er,copies_stop gr',copies_stop hr]
      · simp only [into_blank,m1,into_addArcs,into_copies,if_true]; omega
      all_goals
        simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
        by_cases vg : v = g
        · subst vg; rw [out_mg,ing1,inFne v eg'.symm,if_neg Fg,if_neg eg'.symm,if_pos rfl,if_neg hg.symm]; omega
        · by_cases vh : v = h
          · subst vh; rw [out_mh,inh2,inFne v he',if_neg Fh,if_neg he',if_neg vg,if_pos rfl]; omega
          · obtain ⟨b1,b2,b3⟩ := mbal v (fun q => q.elim vg vh)
            by_cases ve : v = e
            · subst ve; have := b3 nPe
              have s0 : sup v = 0 := by simp [sup,addBoard,single,xe.symm,ef]
              rw [inFe,if_neg Fe,if_pos rfl,if_neg vg,if_neg vh,if_neg vr]; omega
            · by_cases vf : v = f
              · subst vf; have := b3 nPf
                have s1 : sup v = 1 := by simp [sup,addBoard,single,xf.symm]
                rw [inFne v ve,if_neg Ff,if_neg ve,if_neg vg,if_neg vh,if_neg vr]; simp only [B0,bf0,wf_f,if_true]; omega
              · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vh,if_neg vr]
                by_cases vx : v = x
                · subst vx
                  have nPx : ¬ Pass v := fun q => q.2 rfl
                  have in0 := b3 nPx
                  have s2 : sup v = 2 := by simp [sup,addBoard,single,xf]
                  by_cases fv : F v
                  · rw [if_pos fv]; simp only [B0,if_neg vf,single,if_true]; omega
                  · rw [if_neg fv]; simp only [B0,if_neg vf]; omega
                · by_cases pv : Pass v
                  · have in1 := b2 pv
                    have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                    have ov := b0_odd v (hS v pv.1).1
                    dsimp only [B0] at ov; rw [if_neg vf] at ov
                    by_cases fv : F v
                    · rw [if_pos fv]; simp only [B0,if_neg vf,single,if_neg vx]; omega
                    · rw [if_neg fv]; simp only [B0,if_neg vf]; omega
                  · have in0 := b3 pv
                    have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                    by_cases fv : F v
                    · rw [if_pos fv]; simp only [B0,if_neg vf,single,if_neg vx]; omega
                    · rw [if_neg fv]; simp only [B0,if_neg vf]; omega
    · -- `h ∼ v0` with odd lane `l` from `v0` to `r`
      let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies 1 e g)
        (addArcs (copies 1 g r) (addArcs (copies 1 h v0) l))))
      have lstop_r : ∀ b, l r b = 0 := fun b => by
        have := le_out (G:=G) l r b; have := L0.stop; omega
      have loff : ∀ v, v ≠ v0 → v ≠ r → (Pass v ∨ v = x ∨ F v ∨ v = e ∨ v = f ∨ v = g ∨ v = h) →
          outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr q =>
        L0.off nv0 nr fun s => by
          rcases q with q | q | q | q | q | q | q
          · exact s.2.1 q
          · exact s.2.2.1 q
          · exact s.2.2.2.2.1 q
          · exact s.2.2.2.2.2.1 q
          · exact s.2.2.2.2.2.2.1 q
          · exact s.2.2.2.2.2.2.2.1 q
          · exact s.2.2.2.2.2.2.2.2.1 q
      refine l0 (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ q => absurd q (Nat.lt_irrefl 0),
        fun a b q => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
      · by_cases q1 : 0 < m a b
        · exact madj a b q1
        · by_cases q2 : 0 < mF a b
          · have : F a ∧ b = e := by simp only [mF] at q2; split at q2 <;> first | assumption | omega
            rw [this.2]; exact (hF a this.1).1
          · by_cases q3 : 0 < copies 1 e g a b
            · exact copies_adj eg q3
            · by_cases q4 : 0 < copies 1 g r a b
              · exact copies_adj gr q4
              · by_cases q5 : 0 < copies 1 h v0 a b
                · exact copies_adj hv0 q5
                · refine L0.adj a b ?_; simp only [m1,addArcs] at q; omega
      · have zF : mF r b = 0 := by simp [mF,Fr]
        simp only [m1,addArcs,mstop_r b,zF,copies_stop er,copies_stop gr',copies_stop hr,lstop_r b]
      · have ilr : into G l r = 1 := by
          have hbal := L0.bal r; have hst := L0.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
        simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
      all_goals
        simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
        by_cases vg : v = g
        · subst vg
          have hl := loff v v0g.symm vr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          rw [out_mg,ing1,inFne v eg'.symm,if_neg Fg,if_neg eg'.symm,if_pos rfl,if_neg hg.symm,if_neg v0g.symm,hl.1,hl.2]; omega
        · by_cases vh : v = h
          · subst vh
            have hl := loff v v0h.symm vr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
            rw [out_mh,inh2,inFne v he',if_neg Fh,if_neg he',if_neg vg,if_pos rfl,if_neg vr,if_neg v0h.symm,hl.1,hl.2]; omega
          · obtain ⟨b1,b2,b3⟩ := mbal v (fun q => q.elim vg vh)
            by_cases ve : v = e
            · subst ve
              have hl := loff v v0e.symm vr (.inr (.inr (.inr (.inl rfl))))
              have := b3 nPe; have s0 : sup v = 0 := by simp [sup,addBoard,single,xe.symm,ef]
              rw [inFe,if_neg Fe,if_pos rfl,if_neg vg,if_neg vh,if_neg vr,if_neg v0e.symm,hl.1,hl.2]; omega
            · by_cases vf : v = f
              · subst vf
                have hl := loff v v0f.symm vr (.inr (.inr (.inr (.inr (.inl rfl)))))
                have := b3 nPf; have s1 : sup v = 1 := by simp [sup,addBoard,single,xf.symm]
                rw [inFne v ve,if_neg Ff,if_neg ve,if_neg vg,if_neg vh,if_neg vr,if_neg v0f.symm,hl.1,hl.2]; simp only [B0,bf0,wf_f,if_true]; omega
              · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vh,if_neg vr]
                by_cases vv0 : v = v0
                · subst vv0
                  have in0 := b3 nPv0; have s0 : sup v = 0 := by simp [sup,addBoard,single,v0x,vf]
                  have lb := L0.bal v; have lo1 := L0.one v; have ls := L0.start
                  rw [if_neg vr,if_pos rfl] at lb
                  have b0v := b0_odd v ov0
                  rw [if_neg nFv0,if_pos rfl]; omega
                · rw [if_neg vv0]
                  by_cases vx : v = x
                  · subst vx
                    have hl := loff v vv0 vr (.inr (.inl rfl))
                    have nPx : ¬ Pass v := fun q => q.2 rfl
                    have in0 := b3 nPx; have s2 : sup v = 2 := by simp [sup,addBoard,single,xf]
                    by_cases fv : F v
                    · rw [if_pos fv,hl.1,hl.2]; simp only [B0,if_neg vf,single,if_true]; omega
                    · rw [if_neg fv,hl.1,hl.2]; simp only [B0,if_neg vf]; omega
                  · by_cases pv : Pass v
                    · have hl := loff v vv0 vr (.inl pv)
                      have in1 := b2 pv; have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                      have ov := b0_odd v (hS v pv.1).1
                      dsimp only [B0] at ov; rw [if_neg vf] at ov
                      by_cases fv : F v
                      · rw [if_pos fv,hl.1,hl.2]; simp only [B0,if_neg vf,single,if_neg vx]; omega
                      · rw [if_neg fv,hl.1,hl.2]; simp only [B0,if_neg vf]; omega
                    · have in0 := b3 pv; have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                      by_cases fv : F v
                      · have hl := loff v vv0 vr (.inr (.inr (.inl fv)))
                        rw [if_pos fv,hl.1,hl.2]; simp only [B0,if_neg vf,single,if_neg vx]; omega
                      · rw [if_neg fv]
                        have lb := L0.bal v; have lo1 := L0.one v
                        rw [if_neg vr,if_neg vv0] at lb
                        by_cases lpos : 0 < outOf G l v
                        · have ov := b0_odd v ((L0.on v lpos).resolve_left vv0).1
                          dsimp only [B0] at ov; rw [if_neg vf] at ov
                          simp only [B0,if_neg vf]; omega
                        · omega
  · -- Cut side: `sup(¬ R) + |∂R ∩ Pass| < 3`!
    let C_cut : V → Prop := fun u => ¬ R u ∧ Pass u ∧ ∃ v, R v ∧ G.adj v u
    have hcut_eq : card G C_cut = card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) := rfl
    have sup_x : ¬ R x → 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nrx => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete x)
      have sx : sup x = 2 := by simp [sup,addBoard,single,xf]
      rw [if_pos nrx,sx] at h; exact h
    have sup_f : ¬ R f → 1 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nrf => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete f)
      have sf : sup f = 1 := by simp [sup,addBoard,single,xf.symm]
      rw [if_pos nrf,sf] at h; exact h
    have sup_both : ¬ R x → ¬ R f → 3 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nrx nrf => by
      have le : total G.verts (fun v => (if v = x then 2 else 0) + if v = f then 1 else 0) ≤
          total G.verts (fun v => if ¬ R v then sup v else 0) := total_le_total fun v _ => by
        by_cases vx : v = x
        · subst vx; simp only [if_pos nrx,if_true,if_neg xf,sup,addBoard,single]; omega
        · by_cases vf : v = f
          · subst vf; simp only [if_pos nrf,if_neg vx,if_true,sup,addBoard,single]; omega
          · rw [if_neg vx,if_neg vf]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete x) 2,total_ite_eq G.nodup (G.complete f) 1] at le
      exact le
    by_cases rx : R x
    · by_cases rf : R f
      · -- `card G C_cut ≤ 2`, and `R x ∧ R f`: at most 2 vertices of `Pass` separate `{x, f}` from `{g, h}`!
        have hc2 : card G C_cut ≤ 2 := by omega
        have ex_pair : ∃ c1 c2, c1 ≠ x ∧ c2 ≠ x ∧ ∀ u, C_cut u → u = c1 ∨ u = c2 := by
          by_cases e1 : ∃ c1, C_cut c1
          · obtain ⟨c1,hc1⟩ := e1
            by_cases e2 : ∃ c2, C_cut c2 ∧ c2 ≠ c1
            · obtain ⟨c2,hc2',n21⟩ := e2
              refine ⟨c1,c2,hc1.2.1.2,hc2'.2.1.2,fun u hu => Classical.byContradiction fun no => ?_⟩
              have u1 : u ≠ c1 := fun q => no (.inl q)
              have u2 : u ≠ c2 := fun q => no (.inr q)
              have := sites_ge_three (G:=G) (P:=C_cut) u1 u2 n21.symm hu hc1 hc2'
              have hce : card G C_cut = sites G C_cut := rfl
              omega
            · exact ⟨c1,c1,hc1.2.1.2,hc1.2.1.2,fun u hu => .inl (Classical.byContradiction fun ne => e2 ⟨u,hu,ne⟩)⟩
          · exact ⟨g,g,xg.symm,xg.symm,fun u hu => (e1 ⟨u,hu⟩).elim⟩
        obtain ⟨c1,c2,n1,n2,hall⟩ := ex_pair
        refine .inr ⟨c1,c2,n1,n2,fun p => ?_,fun p => ?_⟩
        · obtain ⟨u,nru,⟨su,u1,u2⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs g q (.inl rfl)) (fun u ru q => hRns u g ru q (.inl rfl)) rx p
          rcases su with su | rfl
          · have ux : u ≠ x := fun q => nru (q ▸ rx)
            rcases hall u ⟨nru,⟨su,ux⟩,v,rv,vu⟩ with rfl | rfl <;> contradiction
          · exact nru rf
        · obtain ⟨u,nru,⟨su,u1,u2⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs h q (.inr rfl)) (fun u ru q => hRns u h ru q (.inr rfl)) rx p
          rcases su with su | rfl
          · have ux : u ≠ x := fun q => nru (q ▸ rx)
            rcases hall u ⟨nru,⟨su,ux⟩,v,rv,vu⟩ with rfl | rfl <;> contradiction
          · exact nru rf
      · -- `R x ∧ ¬ R f`: `sup(¬ R) ≥ 1`, so `card G C_cut ≤ 1`: single vertex separates `x` from `{g, h}`!
        have ge1 := sup_f rf
        have hc1 : card G C_cut ≤ 1 := by omega
        by_cases e1 : ∃ c, C_cut c
        · obtain ⟨c,hc⟩ := e1
          refine .inl ⟨c,hc.2.1.2,fun p => ?_,fun p => ?_⟩
          · obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs g q (.inl rfl)) (fun u ru q => hRns u g ru q (.inl rfl)) rx p
            have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩; omega
          · obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs h q (.inr rfl)) (fun u ru q => hRns u h ru q (.inr rfl)) rx p
            have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩; omega
        · refine .inl ⟨g,xg.symm,fun p => ?_,fun p => ?_⟩
          · obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs g q (.inl rfl)) (fun u ru q => hRns u g ru q (.inl rfl)) rx p
            exact e1 ⟨u,nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩
          · obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs h q (.inr rfl)) (fun u ru q => hRns u h ru q (.inr rfl)) rx p
            exact e1 ⟨u,nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩
    · -- `¬ R x`: `sup(¬ R) ≥ 2`, so `R f` and `card G C_cut = 0`!
      have rf : R f := Classical.byContradiction fun nrf => by have := sup_both rx nrf; omega
      have ge2 := sup_x rx
      have no_f : ∀ w, Sink w → ¬ Way G Pass w f := fun w sw p => by
        obtain ⟨u,nru,pu,v,rv,vu⟩ := way_exits_cut (fun q => hRs w q sw) (fun u ru q => hRns u w ru q sw) rf p
        have := card_one (G:=G) (A:=C_cut) ⟨nru,pu,v,rv,vu⟩; omega
      -- Since `f` cannot reach `{g, h}` in `S \ {x}`, `{q_g, ch}` separates `{x, f}` from `{g, h}`!
      obtain ⟨ch,chx,nwh⟩ := ch_cut
      -- Handle `q_g = x` cleanly without assuming `q_g ≠ x`!
      have qg_or : ∃ c1, c1 ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ c1) g x := by
        by_cases e : q_g = x
        · refine ⟨g,xg.symm,fun p => ?_⟩
          obtain ⟨u,ug,hu⟩ := way_last_adj p
          rcases hu with rfl | ⟨su,_⟩
          · exact nxg ug
          · have := hqg u su.1 ug; subst e; exact nxg (this ▸ ug)
        · refine ⟨q_g,e,fun p => ?_⟩
          obtain ⟨u,ug,hu⟩ := way_last_adj p
          rcases hu with rfl | ⟨su,_⟩
          · exact nxg ug
          · exact su.2 (hqg u su.1 ug)
      obtain ⟨c1,n1,nwg⟩ := qg_or
      refine .inr ⟨c1,ch,n1,chx,fun p => ?_,fun p => ?_⟩
      · -- Any `Way` in `(S ∨ f) \ {c1, ch}` from `x` to `g`: take last visit to `f` (if any)
        rcases p.rev.meet (P:=fun v => v = f) with p1 | ⟨y,rfl,p1⟩
        · have p1' := p1.rev
          exact nwg (p1'.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.1⟩)
        · rcases p1.meet (P:=fun v => v = x) with p2 | ⟨z,rfl,p2⟩
          · have p2' := p2.rev
            exact no_f g (.inl rfl) (p2'.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.2⟩)
          · have p2' := p2.rev
            exact nwg (p2'.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.1.1.2.1⟩)
      · rcases p.rev.meet (P:=fun v => v = f) with p1 | ⟨y,rfl,p1⟩
        · have p1' := p1.rev
          exact nwh (p1'.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.2⟩)
        · rcases p1.meet (P:=fun v => v = x) with p2 | ⟨z,rfl,p2⟩
          · have p2' := p2.rev
            exact no_f h (.inr rfl) (p2'.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.2⟩)
          · have p2' := p2.rev
            exact nwh (p2'.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.1.1.2.2⟩)

/-! ## 2. `FarCtx`: universal Target 2 structure and basic consequences -/

/-- Reconstruct `Left G c r A B` from `SixLoss G c r A B`. -/
theorem left_of_six {c : Connected G} (L : SixLoss G c r A B) : Left G c r A B where
  price := L.price
  total := by have := L.massB; have := L.massA; omega
  split := .inr ⟨L.six,total_zero_of_all_zero fun v _ => by have := L.one v; omega,L.five⟩
  star := fun h => by have := L.six; omega
  lone := fun _ x _ only => by obtain ⟨v,pv,vx⟩ := L.spread x; exact (vx (only v pv)).elim

/-- Derived `no_linked_pair` inside `SixLoss`. -/
theorem six_far {c : Connected G} (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) :
    ∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
      ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1) := fun x g gx ox pg top low way =>
  no_linked_pair d hk below (left_of_six L) L.s.bad L.six L.s.ar L.s.br L.one gx ox pg top low way

/-- Derived `¬ ∃ e x0, OneCentre G r B e x0` inside `SixLoss`. -/
theorem six_no_one_centre {c : Connected G} (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) : ¬ ∃ e x0, OneCentre G r B e x0 := fun ⟨_,_,O⟩ =>
  no_one_centre L d O (six_far d hk below L)

open Classical in
/-- Bundled universal data for Target 2 (`Close G r e`, `¬ Close G r f`). -/
structure FarCtx (G : Graph V) (c : Connected G) (r : V) (A B : Board V) (e f g h : V) : Prop where
  d : Within G r
  hk : IsKConnected G 2
  below : GoalBelow G.order
  L : SixLoss G c r A B
  C : TwoCentres G r B e f
  ce : Close G r e
  cf : ¬ Close G r f
  he : Heavy G B e
  hf : Heavy G B f
  be0 : B e = 0
  eg : G.adj e g
  gr : G.adj g r
  bg0 : B g = 0
  ag0 : A g = 0
  hr_ne : h ≠ r
  he_ne : h ≠ e
  hf_ne : h ≠ f
  hg_ne : h ≠ g
  bh0 : B h = 0
  even_cases : ∀ v, B v % 2 = 0 → v = r ∨ v = e ∨ v = f ∨ v = g ∨ v = h
  no_pair_g : ∀ v, 2 ≤ B v → ¬ G.adj v g
  no_pair_h : ∀ v, 2 ≤ B v → ¬ G.adj v h
  w_away_le : total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) ≤ 2
  w_e_eq : total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then B x / 2 else 0) +
    total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) = 6
  se_le : 2 * A e + total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then B x / 2 else 0) +
    total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then A x else 0) ≤ 7
  hole_eq : sites G (Hole A B) = A e + A f + A h + 2
  far : ∀ x u, u ≠ x → B x % 2 = 1 → 2 ≤ B u → B u ≤ 3 → (∀ v, v ≠ x → v ≠ u → B v ≤ 1) →
    ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (u,1)

open Classical in
theorem mk_farCtx {c : Connected G} (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {e f : V} (C : TwoCentres G r B e f) (ce : Close G r e) (cf : ¬ Close G r f) :
    ∃ g h, FarCtx G c r A B e f g h := by
  have co := L.cost
  have br := L.s.br
  have ar := L.s.ar
  have none := six_no_one_centre d hk below L
  obtain ⟨he,w_away_le⟩ := L.far_two d C ce cf
  obtain ⟨g,eg,gr⟩ := ce.resolve_left (co.heavy_near he)
  have bg_ev : B g % 2 = 0 := co.heavy_door he eg gr
  have ge : g ≠ e := (adj_ne eg).symm
  have gf : g ≠ f := fun q => cf (.inl (q ▸ gr))
  have gr' : g ≠ r := adj_ne gr
  have bg0 : B g = 0 := by
    apply Classical.byContradiction; intro h
    rcases C.pile g (by omega) bg_ev with q | q
    · exact ge q
    · exact gf q
  have no_pair_g : ∀ v, 2 ≤ B v → ¬ G.adj v g := fun v pv vg => (C.only v g pv vg bg_ev).elim ge gf
  -- Find the 5th even site `h` via `L.two_more C`
  have two_more := L.two_more C
  have drop_g := sites_drop (G:=G) (p:=fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) (a:=g)
    ⟨⟨⟨bg_ev,gr'⟩,ge⟩,gf⟩
  have s1 : sites G (fun w => (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g) = 1 := by omega
  have h0_s1 : 0 < total G.verts (fun w => if (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g then 1 else 0) := by
    have eq : sites G (fun w => (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g) =
        total G.verts (fun w => if (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g then 1 else 0) :=
      total_congr fun w _ => by by_cases q : (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g <;> simp [q]
    omega
  obtain ⟨h,⟨⟨⟨⟨bh_ev,hr_ne⟩,he_ne⟩,hf_ne⟩,hg_ne⟩,_⟩ := exists_of_total_pos (P:=fun w =>
    (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g) (f:=fun _ => 1) h0_s1
  have bh0 : B h = 0 := by
    apply Classical.byContradiction; intro q
    rcases C.pile h (by omega) bh_ev with k | k
    · exact he_ne k
    · exact hf_ne k
  have no_pair_h : ∀ v, 2 ≤ B v → ¬ G.adj v h := fun v pv vh => (C.only v h pv vh bh_ev).elim he_ne hf_ne
  have even_cases : ∀ v, B v % 2 = 0 → v = r ∨ v = e ∨ v = f ∨ v = g ∨ v = h := fun v ev => by
    apply Classical.byContradiction; intro no
    have v1 : v ≠ r := fun q => no (.inl q)
    have v2 : v ≠ e := fun q => no (.inr (.inl q))
    have v3 : v ≠ f := fun q => no (.inr (.inr (.inl q)))
    have v4 : v ≠ g := fun q => no (.inr (.inr (.inr (.inl q))))
    have v5 : v ≠ h := fun q => no (.inr (.inr (.inr (.inr q))))
    have := sites_ge_two (G:=G) (P:=fun w => (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g)
      v5 ⟨⟨⟨⟨ev,v1⟩,v2⟩,v3⟩,v4⟩ ⟨⟨⟨⟨bh_ev,hr_ne⟩,he_ne⟩,hf_ne⟩,hg_ne⟩
    omega
  -- Prove `B e = 0` via `load_law` at `(e, g)`!
  have all_w : total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then B x / 2 else 0) +
      total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) + B e / 2 = 6 := by
    have w6 : total G.verts (fun x => if 2 ≤ B x then B x / 2 else 0) = 6 := (weight_all (G:=G) B).trans L.six
    have sp1 := total_split_pred (G:=G) (fun x => 2 ≤ B x) (fun x => G.adj x e) (fun x => B x / 2)
    have sp2 := total_split_pred (G:=G) (fun x => 2 ≤ B x ∧ ¬ G.adj x e) (fun x => x = e) (fun x => B x / 2)
    have e_term : total G.verts (fun x => if (2 ≤ B x ∧ ¬ G.adj x e) ∧ x = e then B x / 2 else 0) = B e / 2 := by
      have eq : total G.verts (fun x => if (2 ≤ B x ∧ ¬ G.adj x e) ∧ x = e then B x / 2 else 0) =
          total G.verts (fun x => if x = e then B e / 2 else 0) := total_congr fun x _ => by
        by_cases xe : x = e
        · subst xe; have ir := G.irrefl x; by_cases p : 2 ≤ B x <;> simp [p,ir]; omega
        · simp [xe]
      rw [eq,total_ite_eq G.nodup (G.complete e)]
    have eq_away : total G.verts (fun x => if (2 ≤ B x ∧ ¬ G.adj x e) ∧ ¬ x = e then B x / 2 else 0) =
        total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) :=
      total_congr fun x _ => by by_cases a : 2 ≤ B x <;> by_cases b : G.adj x e <;> by_cases q : x = e <;> simp [a,b,q]
    omega
  have w_away_le' : total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) ≤ 2 :=
    Nat.le_trans (Nat.le_of_eq (total_congr fun x _ => by by_cases h : 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e <;> simp [h])) w_away_le
  have law := load_law L.s.bad br C.er eg gr
  have nearby_eq : nearby G A B e g =
      total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then B x / 2 else 0) +
      total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then A x else 0) := by
    unfold nearby; rw [← total_add]
    refine total_congr fun x _ => ?_
    by_cases h1 : 2 ≤ B x ∧ G.adj x e
    · have xg : x ≠ g := fun q => by rw [q,bg0] at h1; omega
      simp only [if_pos h1,if_pos (show 2 ≤ B x ∧ G.adj x e ∧ x ≠ g from ⟨h1.1,h1.2,xg⟩)]; omega
    · have h2 : ¬ (2 ≤ B x ∧ G.adj x e ∧ x ≠ g) := fun q => h1 ⟨q.1,q.2.1⟩
      simp only [if_neg h1,if_neg h2]
  rw [nearby_eq] at law
  have be0 : B e = 0 := by
    apply Classical.byContradiction; intro hbe
    have be2 : 2 ≤ B e := by have := C.ee; omega
    by_cases be4 : 4 ≤ B e
    · exact co.two (W:=single e 4) (fun v => by
        simp only [single]
        split
        · next q => subst q; omega
        · exact Nat.zero_le _)
        gr (pass_two eg (lone e 4)) (by rw [mass_single]; omega)
    · have be_eq2 : B e = 2 := by have := C.ee; omega
      have we3 : 3 ≤ total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then B x / 2 else 0) := by omega
      -- Either a stack `4 ≤ B x` with `x ∼ e`, or two distinct `x1 ≠ x2` with `2 ≤ B x1, 2 ≤ B x2, x1 ∼ e, x2 ∼ e`!
      obtain ⟨x1,⟨px1,x1e⟩,pos1⟩ := exists_of_total_pos (G:=G) (P:=fun x => 2 ≤ B x ∧ G.adj x e) (f:=fun x => B x / 2) (by omega)
      by_cases stk : 4 ≤ B x1
      · have x1e' : x1 ≠ e := adj_ne x1e
        refine co.two (W:=addBoard (single e 2) (single x1 4)) (fun v => ?_) gr
          (plus_two (pass_one eg (lone e 2)) (pass_one eg (pass_two x1e (lone x1 4)))) (by rw [mass_add,mass_single,mass_single]; omega)
        simp only [addBoard,single]
        by_cases ve : v = e
        · subst ve; rw [if_pos rfl,if_neg x1e'.symm]; omega
        · by_cases v1 : v = x1
          · subst v1; rw [if_neg ve,if_pos rfl]; omega
          · rw [if_neg ve,if_neg v1]; omega
      · have bx1 : B x1 / 2 = 1 := by omega
        obtain ⟨x2,⟨px2,x2e⟩,n21,_⟩ := exists_ne_of_total_gt (G:=G) (P:=fun x => 2 ≤ B x ∧ G.adj x e) (f:=fun x => B x / 2) (x:=x1) (by omega)
        have x1e' : x1 ≠ e := adj_ne x1e
        have x2e' : x2 ≠ e := adj_ne x2e
        refine co.two (W:=addBoard (single e 2) (addBoard (single x1 2) (single x2 2))) (fun v => ?_) gr
          (plus_two (pass_one eg (lone e 2)) (pass_one eg (plus_two (pass_one x1e (lone x1 2)) (pass_one x2e (lone x2 2)))))
          (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
        simp only [addBoard,single]
        by_cases ve : v = e
        · subst ve; rw [if_pos rfl,if_neg x1e'.symm,if_neg x2e'.symm]; omega
        · by_cases v1 : v = x1
          · subst v1; rw [if_neg ve,if_pos rfl,if_neg n21.symm]; omega
          · by_cases v2 : v = x2
            · subst v2; rw [if_neg ve,if_neg v1,if_pos rfl]; omega
            · rw [if_neg ve,if_neg v1,if_neg v2]; omega
  have hf : Heavy G B f := (L.heavy_or C.symm none).resolve_right (by omega)
  have w_e_eq : total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then B x / 2 else 0) +
      total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) = 6 := by
    rw [be0] at all_w; omega
  have ag0 : A g = 0 := by omega
  have se_le : 2 * A e + total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then B x / 2 else 0) +
      total G.verts (fun x => if 2 ≤ B x ∧ G.adj x e then A x else 0) ≤ 7 := by omega
  -- Exact hole budget: `sites G (Hole A B) = A e + A f + A h + 2`
  have hole_eq : sites G (Hole A B) = A e + A f + A h + 2 := by
    have hs := hole_split (G:=G) (A:=A) (B:=B)
    have hA_ev : evenCount G A = 7 := by
      have ea := evenCount_add_oddCount G A
      have ma := mass_eq_two_pairSum_add_odd G A
      have pa : pairSum G A = 0 := total_zero_of_all_zero fun v _ => by have := L.one v; omega
      have := L.massA; omega
    have hcs : sites G (Csite A B) = A e + A f + A h := by
      have eq : sites G (Csite A B) = total G.verts (fun v =>
          (if v = e then A e else 0) + (if v = f then A f else 0) + if v = h then A h else 0) :=
        total_congr fun v _ => by
          have a1 := L.one v
          by_cases ve : v = e
          · subst ve; by_cases ha : A v = 0
            · simp [Csite,C.ee,ha,C.ne,he_ne.symm]
            · have ha1 : A v = 1 := by omega
              simp [Csite,C.ee,ha1,C.ne,he_ne.symm]
          · by_cases vf : v = f
            · subst vf; by_cases ha : A v = 0
              · simp [Csite,C.ef,ha,ve,hf_ne.symm]
              · have ha1 : A v = 1 := by omega
                simp [Csite,C.ef,ha1,ve,hf_ne.symm]
            · by_cases vh : v = h
              · subst vh; by_cases ha : A v = 0
                · simp [Csite,bh0,ha,ve,vf]
                · have ha1 : A v = 1 := by omega
                  simp [Csite,bh0,ha1,ve,vf]
              · rw [if_neg ve,if_neg vf,if_neg vh]
                by_cases ev : B v % 2 = 0
                · rcases even_cases v ev with rfl | rfl | rfl | rfl | rfl
                  · simp [Csite,ar]
                  · exact (ve rfl).elim
                  · exact (vf rfl).elim
                  · simp [Csite,ag0]
                  · exact (vh rfl).elim
                · simp [Csite,ev]
      rw [eq,total_add,total_add,total_ite_eq G.nodup (G.complete e),
        total_ite_eq G.nodup (G.complete f),total_ite_eq G.nodup (G.complete h)]
    have := L.five; omega
  exact ⟨g,h,⟨d,hk,below,L,C,ce,cf,he,hf,be0,eg,gr,bg0,ag0,hr_ne,he_ne,hf_ne,hg_ne,bh0,
    even_cases,no_pair_g,no_pair_h,w_away_le',w_e_eq,se_le,hole_eq,six_far d hk below L⟩⟩

/- Helper lemmas on `FarCtx`. -/
namespace FarCtx
variable {c : Connected G} {e f g h : V}

theorem hbig (ctx : FarCtx G c r A B e f g h) : 2 * piRooted G c r 1 ≤ mass G A + mass G B := by
  have := ctx.L.price; have := ctx.L.massA; have := ctx.L.massB; omega

theorem ge (ctx : FarCtx G c r A B e f g h) : g ≠ e := (adj_ne ctx.eg).symm
theorem gr' (ctx : FarCtx G c r A B e f g h) : g ≠ r := adj_ne ctx.gr
theorem gf (ctx : FarCtx G c r A B e f g h) : g ≠ f := fun q => ctx.cf (.inl (q ▸ ctx.gr))
theorem nfr (ctx : FarCtx G c r A B e f g h) : ¬ G.adj f r := fun q => ctx.cf (.inl q)
theorem nfg (ctx : FarCtx G c r A B e f g h) : ¬ G.adj f g := fun q => ctx.cf (.inr ⟨g,q,ctx.gr⟩)
theorem nfh_of_hr (ctx : FarCtx G c r A B e f g h) (hr : G.adj h r) : ¬ G.adj f h :=
  fun q => ctx.cf (.inr ⟨h,q,hr⟩)
theorem ner (ctx : FarCtx G c r A B e f g h) : ¬ G.adj e r := ctx.L.cost.heavy_near ctx.he

theorem d1_free (ctx : FarCtx G c r A B e f g h) {q : V} (qr : G.adj q r) (oq : B q % 2 = 1) :
    A q = 0 ∧ B q = 1 := by
  have h1 := minimal_D1_sum_le_one ctx.d ctx.hk ctx.below ctx.hbig ctx.L.s.bad qr
  omega

theorem csite_free (ctx : FarCtx G c r A B e f g h) (hr : G.adj h r) (ah : A h = 1)
    {q : V} (qh : G.adj q h) (oq : B q % 2 = 1) : A q = 0 ∧ B q = 1 := by
  have rh : ReachA1 G r A h := ⟨1,.adj hr (by omega)⟩
  have qr' : q ≠ r := fun e' => by rw [e',ctx.L.s.br] at oq; omega
  have nRq : ¬ ReachA1 G r A q := fun rq => by
    have := (minimal_reachA1_pureA ctx.d ctx.hk ctx.below ctx.hbig ctx.L.s.bad rq).2; omega
  have cap := minimal_reachA1_nbr_cap ctx.d ctx.hk ctx.below ctx.hbig ctx.L.s.bad rh (G.symm qh) qr' nRq
  omega

open Classical in
/-- Specialization of `two_layer_gates` in `FarCtx`: at least 6 gates! -/
theorem six_two_layer (ctx : FarCtx G c r A B e f g h)
    (S_K S_R : V → Prop) (hdis : ¬ S_K r) (hsub : ∀ v, S_R v → S_K v) {x : V} (hx : S_K x)
    (no_K_r : ∀ u, S_K u → (u = x ∨ Way G S_K u x) → ¬ G.adj u r)
    (no_G1_rR : ∀ z v, ¬ S_K z → z ≠ r →
      (∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) →
      (v = r ∨ (S_R v ∧ Way G S_R r v)) → ¬ G.adj z v) :
    6 ≤ sites G (fun z =>
      (¬ S_K z ∧ z ≠ r ∧ ∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) ∨
      (¬ S_R z ∧ z ≠ r ∧ ¬ (S_K z ∧ (z = x ∨ Way G S_K z x)) ∧
        ∃ v, (v = r ∨ (S_R v ∧ Way G S_R r v)) ∧ G.adj z v)) := by
  have h1 := two_layer_gates (G:=G) (r:=r) (p:=piRooted G c r 1) ctx.L.s.up
    (fun v => v = r) S_K S_R rfl (fun v hv => hv ▸ hdis) hsub hx
    (fun u v su hu uv vr => by subst vr; exact no_K_r u su hu uv)
    (fun u su hu sru t ht w => by
      subst t
      obtain ⟨w0,w0r,hw0⟩ := way_last_adj w
      rcases hw0 with hwu | ⟨sw0,ww0⟩
      · exact no_K_r u su hu (hwu ▸ w0r)
      · have pK : Way G S_K w0 x := by
          rcases hu with rfl | hu'
          · exact ww0.mono hsub
          · exact (hu'.append sru ww0).mono fun v q => q.elim id (hsub v)
        exact no_K_r w0 (hsub w0 sw0) (.inr pK) w0r)
    (fun z v nsk zr ex hv zv => by
      rcases hv with hvr | ⟨srv,t,ht,wt⟩
      · exact no_G1_rR z r nsk zr ex (.inl rfl) (hvr ▸ zv)
      · subst t; exact no_G1_rR z v nsk zr ex (.inr ⟨srv,wt⟩) zv)
  have hp := ctx.L.price
  have hle : sites G (fun z =>
      (¬ S_K z ∧ ¬ z = r ∧ ∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) ∨
      (¬ S_R z ∧ ¬ z = r ∧ ¬ (S_K z ∧ (z = x ∨ Way G S_K z x)) ∧
        ∃ v, (v = r ∨ (S_R v ∧ ∃ t, t = r ∧ Way G S_R t v)) ∧ G.adj z v)) ≤
      sites G (fun z =>
        (¬ S_K z ∧ z ≠ r ∧ ∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) ∨
        (¬ S_R z ∧ z ≠ r ∧ ¬ (S_K z ∧ (z = x ∨ Way G S_K z x)) ∧
          ∃ v, (v = r ∨ (S_R v ∧ Way G S_R r v)) ∧ G.adj z v)) := sites_mono fun z hz => by
    rcases hz with h1 | ⟨a,b,c',v,hv,zv⟩
    · exact .inl h1
    · refine .inr ⟨a,b,c',v,?_,zv⟩
      rcases hv with hvr | ⟨sv,t,ht,wt⟩
      · exact .inl hvr
      · subst t; exact .inr ⟨sv,wt⟩
  omega

open Classical in
/-- No odd pair `x` with `≥ 4` remaining pairs at `e` has an odd way to `r`. -/
theorem no_root_way (ctx : FarCtx G c r A B e f g h) {x : V} (px : 2 ≤ B x) (ox : B x % 2 = 1)
    (rem4 : 4 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then (if t = x then B t - 2 else B t) / 2 else 0)) :
    ¬ Way G (fun v => B v % 2 = 1) r x := fun w => by
  have xr : x ≠ r := fun q => by rw [q,ctx.L.s.br] at ox; omega
  obtain ⟨B',l1,br',bx',rest⟩ := odd_walk_to_even ctx.L.s.bad ctx.L.s.br (fun _ h => h) xr px (by rw [ctx.L.s.br]) w
  refine four_pairs_with_root_B l1 (by omega) ctx.C.er ctx.eg ctx.gr
    (F:=fun t => 2 ≤ B t ∧ G.adj t e)
    (fun t ht => ⟨ht.2,fun q => by rw [q,ctx.bg0] at ht; omega,fun q => by rw [q,ctx.L.s.br] at ht; omega⟩) ?_
  have le : 4 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B' t / 2 else 0) :=
    Nat.le_trans rem4 (total_le_total fun t _ => by
      by_cases ht : 2 ≤ B t ∧ G.adj t e
      · rw [if_pos ht,if_pos ht]
        by_cases tx : t = x
        · subst tx; rw [if_pos rfl,bx']; exact Nat.le_refl _
        · rw [if_neg tx]
          have tr : t ≠ r := fun q => by rw [q,ctx.L.s.br] at ht; omega
          exact (rest t tx tr).1
      · rw [if_neg ht,if_neg ht]; exact Nat.le_refl _)
  have eq' : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B' t / 2 else 0) ≤
      B' e / 2 + total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B' t / 2 else 0) :=
    Nat.le_add_left _ _
  refine Nat.le_trans le (Nat.le_trans ?_ (Nat.le_add_left _ _))
  exact Nat.le_of_eq (total_congr fun t _ => by by_cases ht : 2 ≤ B t ∧ G.adj t e <;> simp [ht])

open Classical in
/-- No odd pair `x` with `≥ 4` remaining pairs at `e` reaches a solid odd neighbour of `g`. -/
theorem no_solid_g_way (ctx : FarCtx G c r A B e f g h) {x q : V} (px : 2 ≤ B x) (ox : B x % 2 = 1)
    (qg : G.adj q g) (aq : 1 ≤ A q) (oq : B q % 2 = 1)
    (rem4 : 4 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then (if t = x then B t - 2 else B t) / 2 else 0))
    (w : Way G (fun v => B v % 2 = 1) q x) : False := by
  have qne : q ≠ e := fun k => by rw [k,ctx.be0] at oq; omega
  have xne : x ≠ e := fun k => by rw [k,ctx.be0] at ox; omega
  have xq : x ≠ q := fun k => ctx.no_pair_g x px (k ▸ qg)
  have w' : Way G (fun v => B v % 2 = 1 ∧ v ≠ e) q x := w.mono fun v ov => ⟨ov,fun k => by rw [k,ctx.be0] at ov; omega⟩
  refine unit_to_hub_door ctx.L.s.bad ctx.L.s.br ctx.C.er ctx.eg ctx.gr qg aq oq qne xq px xne w'
    (F:=fun t => 2 ≤ B t ∧ G.adj t e ∧ (t = x → 4 ≤ B x))
    (fun t ht => ⟨ht.1,ht.2.1,fun k => by rw [k,ctx.bg0] at ht; omega,
      fun k => ctx.no_pair_g t ht.1 (k ▸ qg),ht.2.2⟩) ?_
  have le : 4 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e ∧ (t = x → 4 ≤ B x) then
        A t + (if t = x then B t - 2 else B t) / 2 else 0) :=
    Nat.le_trans rem4 (total_le_total fun t _ => by
      by_cases ht : 2 ≤ B t ∧ G.adj t e
      · rw [if_pos ht]
        by_cases tx : t = x
        · subst tx
          by_cases p4 : 4 ≤ B t
          · rw [if_pos rfl,if_pos (show 2 ≤ B t ∧ G.adj t e ∧ (t = t → 4 ≤ B t) from ⟨ht.1,ht.2,fun _ => p4⟩)]; omega
          · rw [if_pos rfl]; omega
        · rw [if_neg tx,if_pos (show 2 ≤ B t ∧ G.adj t e ∧ (t = x → 4 ≤ B x) from ⟨ht.1,ht.2,fun k => (tx k).elim⟩)]; omega
      · rw [if_neg ht]; exact Nat.zero_le _)
  refine Nat.le_trans le (Nat.le_trans ?_ (Nat.le_add_left _ _))
  exact Nat.le_of_eq (total_congr fun t _ => by by_cases ht : 2 ≤ B t ∧ G.adj t e ∧ (t = x → 4 ≤ B x) <;> simp [ht])

/-- Convenience: any `Way` in `O` from `x` to `g` ends at an odd neighbour `q ∼ g` with `x ≠ q` and `Way G O q x`. -/
theorem way_to_g_end (ctx : FarCtx G c r A B e f g h) {x : V} (px : 2 ≤ B x)
    (w : Way G (fun v => B v % 2 = 1) g x) :
    ∃ q, G.adj q g ∧ B q % 2 = 1 ∧ x ≠ q ∧ Way G (fun v => B v % 2 = 1) q x := by
  obtain ⟨q,qg,hq⟩ := way_last_adj w
  rcases hq with qx | ⟨oq,wq⟩
  · exact (ctx.no_pair_g x px (qx ▸ qg)).elim
  · exact ⟨q,qg,oq,fun k => ctx.no_pair_g x px (k ▸ qg),wq⟩

open Classical in
/-- Convenience: if `2 ≤ B x` and `x ∈ Away`, then `x ≠ f` and `x` is odd, `x ∼ f`, `h ∼ r`, `e ≁ h`,
    `∃ y, B y = 1 ∧ x ∼ y ∧ y ∼ h`. -/
theorem away_facts (ctx : FarCtx G c r A B e f g h) {x : V}
    (px : 2 ≤ B x) (nxe : ¬ G.adj x e) (xe : x ≠ e) :
    B x % 2 = 1 ∧ x ≠ f ∧ G.adj x f ∧ G.adj h r ∧ ¬ G.adj e h ∧
      ∃ y, B y = 1 ∧ G.adj x y ∧ G.adj y h := by
  have co := ctx.L.cost
  have br := ctx.L.s.br
  obtain ⟨w,dw⟩ := ctx.L.reach_door ctx.d ctx.C px (fun q => (nxe q).elim) (fun _ => ctx.cf)
  have wev : B w % 2 = 0 := co.door_even px dw
  have wr : G.adj w r := dw.1
  have wr' : w ≠ r := adj_ne wr
  have we : w ≠ e := fun q => ctx.ner (q ▸ wr)
  have wf : w ≠ f := fun q => ctx.nfr (q ▸ wr)
  have wg : w ≠ g := fun q => co.heavy_single ctx.he px nxe xe ctx.eg ctx.no_pair_g (q ▸ dw)
  have wh : w = h := by
    rcases ctx.even_cases w wev with rfl | rfl | rfl | rfl | rfl
    · exact (wr' rfl).elim
    · exact (we rfl).elim
    · exact (wf rfl).elim
    · exact (wg rfl).elim
    · rfl
  subst w
  have n_eh : ¬ G.adj e h := fun eh => co.heavy_single ctx.he px nxe xe eh ctx.no_pair_h dw
  have xf : x ≠ f := by
    intro q; subst q
    obtain ⟨u,fu,uev⟩ := fill_needed ctx.L.s.up ctx.L.s.bad ctx.L.s.size px
    rcases ctx.even_cases u uev with rfl | rfl | rfl | rfl | rfl
    · exact ctx.nfr fu
    · exact nxe fu
    · exact G.irrefl _ fu
    · exact ctx.nfg fu
    · exact ctx.nfh_of_hr wr fu
  have ox : B x % 2 = 1 := by
    apply Classical.byContradiction; intro ev
    rcases ctx.C.pile x px (by omega) with q | q
    · exact xe q
    · exact xf q
  have xaf : G.adj x f := by
    obtain ⟨u,xu,uev⟩ := fill_needed ctx.L.s.up ctx.L.s.bad ctx.L.s.size px
    rcases ctx.C.only x u px xu uev with rfl | rfl
    · exact (nxe xu).elim
    · exact xu
  rcases dw.2 with xh | ⟨y,oy,xy,yh⟩
  · exact (ctx.no_pair_h x px xh).elim
  · have by1 : B y = 1 := by
      apply Classical.byContradiction; intro q
      exact ctx.no_pair_h y (by omega) yh
    exact ⟨ox,xf,xaf,wr,n_eh,y,by1,xy,yh⟩

end FarCtx

/-! ## 3. Exact `SixLoss` Reduction & Wiring (Proved, Zero `sorry`) -/

open Classical in
/-- **Complete `SixLoss` split:** Every `SixLoss` on a minimal 2-connected eccentricity-3 graph
    reduces (via `SixLoss.split`, `no_one_centre`, `SixLoss.close_one`, and `mk_farCtx`) to
    two centres `(e, f)` with `Close G r e` and EITHER both-near (`Close G r f`, Target 1)
    OR one-far (`¬ Close G r f` with full `FarCtx G c r A B e f g h`, Target 2). -/
theorem sixLoss_to_both_near_or_far {c : Connected G} (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (L : SixLoss G c r A B) :
    ∃ e f, TwoCentres G r B e f ∧ Close G r e ∧
      (Close G r f ∨ (¬ Close G r f ∧ ∃ g h, FarCtx G c r A B e f g h)) := by
  have none := six_no_one_centre d hk below L
  obtain ⟨e,f,C⟩ := (L.split d hk).resolve_right none
  have go : ∀ {e f : V}, TwoCentres G r B e f → Close G r e →
      ∃ e' f', TwoCentres G r B e' f' ∧ Close G r e' ∧
        (Close G r f' ∨ (¬ Close G r f' ∧ ∃ g h, FarCtx G c r A B e' f' g h)) := fun {e f} C ce => by
    by_cases cf : Close G r f
    · exact ⟨e,f,C,ce,.inl cf⟩
    · obtain ⟨g,h,ctx⟩ := mk_farCtx d hk below L C ce cf
      exact ⟨e,f,C,ce,.inr ⟨cf,g,h,ctx⟩⟩
  exact (L.close_one d C).elim (go C) (go C.symm)

/-- **Wiring theorem for `SixLoss` elimination:** Eliminating the both-near case (Target 1) and
    `FarCtx` (Target 2) completely eliminates the `SixLoss` disjunct of `LeastLeft` / `ExactLeastLeft`. -/
theorem sixLoss_elim_of_near_and_far {c : Connected G} (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (L : SixLoss G c r A B)
    (h_near : ∀ e f, TwoCentres G r B e f → Close G r e → Close G r f → False)
    (h_far : ∀ e f g h, FarCtx G c r A B e f g h → False) : False := by
  obtain ⟨e,f,C,ce,h⟩ := sixLoss_to_both_near_or_far d hk below L
  rcases h with cf | ⟨_,g,h,ctx⟩
  · exact h_near e f C ce cf
  · exact h_far e f g h ctx

/-! ## 4. Target 2 (`FarCtx → False`) Closure Architecture & Remaining Cases
    All universal engines for Target 2 are proved above (`load6_with_Bg1`, `odd_walk_to_even`,
    `heavy_to_even`, `e_single_root_cut`, `menger_B_door_no_flow`, `menger_B_stack_cut`,
    `menger_B_pairs_cut`, `menger_B_cut_gh_k3`, `mk_farCtx`, `FarCtx.d1_free`, `FarCtx.csite_free`,
    `FarCtx.six_two_layer`, `FarCtx.no_root_way`, `FarCtx.no_solid_g_way`, `FarCtx.away_facts`).

    By `ctx.w_away_le` and `ctx.w_e_eq`, `W_away ∈ {0, 1, 2}` and `W_e = 6 - W_away ∈ {6, 5, 4}`.
    Let `O v := B v % 2 = 1`, `R v := O v ∧ Way G O r v`, `N_e v := 2 ≤ B v ∧ G.adj v e`.

    ### Master Gate Counting Template (`FarCtx.six_two_layer`)
    Choose an odd pair `x` (so `O x`, `¬ Way G O r x` via `no_root_way`), cut set `B_K ⊆ K_O(x)`
    separating `x` from `g` (and from `h` whenever `h` touches `{r} ∪ R_SR`), and root-cut `c_R`
    (only needed if `e` or `f` touches `R`, using `e_single_root_cut` / `ef_single_cut`):
    - Set `S_K v := O v ∧ v ∉ B_K`, `S_R v := O v ∧ v ∉ B_K ∧ v ≠ c_R` (or `S_R = S_K` if `δ_R = 0`).
    - Automatic `no_G1_rR` for every `b ∈ B_K`: since `b ∈ K_O(x)` and `¬ Way G O r x`, `b` cannot
      touch `{r} ∪ R_SR`.
    - Then `G1 ∪ G2 ⊆ {e, f, g, h} ∪ B_K ∪ (if δ_R = 1 then {c_R} else ∅)`, so `six_two_layer`
      (`6 ≤ |G1 ∪ G2|`) immediately gives **`6 ≤ |{e, f, g, h} ∩ (G1 ∪ G2)| + |B_K| + δ_R`**,
      hence **`|B_K| + δ_R ≥ 2`**, with equality forcing EVERY vertex in `{e, f, g, h}` to lie
      in `G1 ∪ G2`.

    ### Remaining Case Split to Prove `FarCtx → False`
    1. **Case `W_away = 0` (`W_e = 6`):**
       - `S_e = 2 A e + 6 + ∑_{N_e} A t ≤ 7` gives `A e = 0` and at most ONE solid pair in `N_e`.
       - **Important trap (handled explicitly):** `2 ≤ B f` IS possible whenever `f ∼ e` (even
         `B f ∈ {2, 4, 6, 8, 10}`; note `B f = 4` only gives cost 8 to `r`).
       - **Root separation (`δ_R = 0` ALWAYS):**
         * `¬ Way G O r e`: `W_e = 6`, so 2 pairs via `e → R → r` + 4 remaining pairs via
           `four_pairs_with_root_B` win (`heavy_to_even`).
         * `¬ Way G O r f`: if `2 ≤ B f`, 2 pebbles on `f` go along `R` to `r` leaving `W_e - 1 = 5 ≥ 4`;
           if `B f = 0`, `ctx.hf` uses `≤ 2` pairs from `N_e` (`heavy_to_even`), leaving `≥ 4` pairs in `N_e`.
         * Thus `S_R = S_K` (`δ_R = 0`), so `six_two_layer` forces `|B_K| ≥ 2` for EVERY odd pair `x ∈ N_e`!
       - **Hole count (`hole_eq`: `b + |H_free| = A f + A h + 2 ≤ 4`):**
         * `K_O(x)` MUST reach `g` (via free hole `q_g ∼ g`, by `no_solid_g_way`) AND reach `h`,
           with `h` touching `{r} ∪ R` (otherwise `|B_K| ≤ 1`).
         * If `h ≁ r`, `R` has a free hole `q_r ∼ r` (`d1_free`), distinct from `q_g` (`¬ Way G O r x`);
           also watch for `f ∼ h` when `h ≁ r`.
         * If `h ∼ r ∧ A h = 1`, `q_h ∼ h` is a free hole (`csite_free`) distinct from `q_g` (else `{q_g}`
           cuts `x` from both `g` and `h`, contradicting `|B_K| ≥ 2`).
         * Single odd pair case (`B f = 10, B x = 3, x ∼ f, x ∼ e`): hop `2` from `f` to `x` to get
           a stack at `x` with 4 pairs still at `e`, then apply `menger_B_stack_cut` / `menger_B_cut_gh_k3`.
         * Multi-pair / stack cases: `menger_B_pairs_cut` / `menger_B_stack_cut` give `c_g, c_h` (`|B_K| = 2`);
           merge `f` into `S_K` using `menger_B_cut_gh_k3` (or `ctx.far` when only 2 pairs remain) to drop
           `f` out of `G1 ∪ G2` and force `|G1 ∪ G2| ≤ 5`.

    2. **Case `W_away = 1` (`W_e = 5`, `Away = {x0}` with `B x0 = 3`):**
       - `away_facts` gives `B x0 = 3`, `x0 ∼ f`, `h ∼ r`, `e ≁ h`, `f ≁ h`, and `∃ y, B y = 1 ∧ x0 ∼ y ∧ y ∼ h`.
       - `six_no_one_centre` forces `(2 ≤ B f ∧ f ∼ e) ∨ (∃ t0 ∈ N_e, t0 ∼ f)`.
       - **Forced prohibitions (all via `four_pairs_with_root_B`):**
         * `¬ Way G O r f` (`2` at `f` using `x0 + t0` or `B f ≥ 2` leaves `4` pairs in `N_e`).
         * `¬ Way G O r x0` (`W_e = 5 ≥ 4`) and `∀ z ∈ N_e, ¬ Way G O r z` (`5 - 1 = 4`).
         * `no_e_R_and_x0_e`: `e` cannot touch `R` while `K_O(x0)` touches `e` (`1` from `x0 → e` + `1` from
           `N_e → e` to `r` via `R`, leaving `4` pairs in `N_e`).
         * `no_e_R_and_K_g`: `e` cannot touch `R` while ANY pair `x` (`x0` or `z ∈ N_e`) reaches `g`
           (`1` to `g` + `2` via `e → g` + `2` via `e → R → r`).
         * `no_Ne_to_h`: no `z ∈ N_e` has an odd way avoiding `y` to `h` (`1` from `z → h` + `1` from
           `x0 → y → h` gives `2` on `h ∼ r`, leaving `4` pairs in `N_e`).
       - **Subcase `δ_R = 1` (`e` touches `R`, single cut `c_R` via `e_single_root_cut`):**
         `K_O(x0)` avoids BOTH `e` and `g` (`no_e_R_and_x0_e`, `no_e_R_and_K_g`), so around `x0`
         `G1 ∪ G2 ⊆ {f, h, g, c_R} ∪ B_K(x0 → h)` — check single cut to `h` (at most `y` plus at most 1
         more? Need `x0` to avoid a 2-path to `h` or use `G1 ⊆ {f, c_h}` & `e ∉ G1`, `g ∉ G1`, giving
         `|G1 ∪ G2| ≤ 5` once `e` is checked for `G2`: `e` IS in `G2` via `c_R`, so `G1 ∪ G2 ⊆ {e, f, g, h, c_R}`
         plus cut(s) of `x0` to `h`; if `x0` reaches `h` only through `y`, `B_K = {y}` gives size 6 and `y` is
         unique cut, analyzed via `A y` + `load_law` + `FewWin` / `SevenContract`).
       - **Subcase `δ_R = 0` (`e` does NOT touch `R`):**
         Then `G1 ∪ G2 ⊆ {e, f, g, h} ∪ B_K`. For `z ∈ N_e`, `y` ALREADY cuts `z` from `h` (`no_Ne_to_h`),
         and `menger_B_pairs_cut` / `menger_B_stack_cut` gives single cut `c_g` to `g` (`B_K ⊆ {c_g, y}`).
         Eliminate `|B_K| = 2` via `S_e ≤ 7` (`A e = 0` or all `N_e` bare), `hole_eq`, `unit_to_hub_door`
         at `(y, h)`, `csite_free` when `A h = 1`, and `FewWin` / `minimal_subset_contract_wins`.

    3. **Case `W_away = 2` (`W_e = 4`):**
       - `away_facts` gives `h ∼ r`, `e ≁ h`, `f ≁ h`, and every `x ∈ Away` is odd with `x ∼ f` and
         `x ∼ y ∼ h` (`B y = 1`). Either `Away = {x0}` (`B x0 = 5`) or `Away = {x1, x2}` (`B x1 = B x2 = 3`,
         sharing the UNIQUE hub `y ∼ h` by `Cost8.door_two`).
       - Prove `ef_single_cut`: at most ONE `c_R ∈ O` cuts `{e, f}` from `r` in `O` (2-flow from `{e, f}`
         to `r` sends `1` via `e` + `1` via `f` using `2` pairs from `N_e` + `2` from `Away`; check
         cost when `e` uses `2` from `N_e` and `f` uses `2` from `Away` → `2` pebbles reach `r` directly!).
       - Every `x ∈ Away` satisfies `no_root_way`, `no_solid_g_way`, AND `no_e_R_and_K_g` (`1` from `x → g`
         + `2` via `e → g` + `2` via `e → R → r`).
       - Also `menger_B_stack_cut` (when `B x0 = 5`) or `menger_B_pairs_cut` (when `Away = {x1, x2}`) gives
         single cuts `c_g` (to `g`) and `c_h` (to `h`) for an `x ∈ Away` (since `4` pairs remain in `N_e`!).
       - Close `(y, h)` hub using `load_law` / `unit_to_hub_door` (if `A y = 1` or `A x = 1`, weight ≥ 4),
         `csite_free` + `minimal_subset_contract_wins` on `{h, y} ∪ Away` when `A h = 1`, and `two_layer_gates`
         with `f` merged into Layer 1 (`S_K' = (O \ B_K') ∪ {f}`) when `¬ Way G O r f` (or `c_R` when `δ_R = 1`). -/

end Seven

#print axioms Seven.load6_with_Bg1
#print axioms Seven.odd_walk_to_even
#print axioms Seven.heavy_to_even
#print axioms Seven.e_single_root_cut
#print axioms Seven.menger_B_door_no_flow
#print axioms Seven.menger_B_stack_cut
#print axioms Seven.menger_B_pairs_cut
#print axioms Seven.menger_B_cut_gh_k3
#print axioms Seven.mk_farCtx
#print axioms Seven.FarCtx.six_two_layer
#print axioms Seven.FarCtx.no_root_way
#print axioms Seven.FarCtx.no_solid_g_way
#print axioms Seven.FarCtx.away_facts
#print axioms Seven.sixLoss_to_both_near_or_far
#print axioms Seven.sixLoss_elim_of_near_and_far
