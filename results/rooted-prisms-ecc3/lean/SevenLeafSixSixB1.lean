import SevenLeafSixSixA6

/-! # Shape `6B` (`FFFs`: 3 full groups + 1 spare empty site `z`), Part 1: Potential Engines, `FFFs`, `subGraph`

    Contains:
    1. Universal linear-potential helpers (`total_hop_6b`, `zone_step_drop`, `zone_single_le`, `sites_six_6b1`).
    2. Four standalone universal potential engines (`UpN G r`, zero `Within` needed):
       - `nuclear_cut_or_z2`
       - `cut_and_z_comp_contradiction`
       - `z_three_comps_contradiction` (finite `Zone` classifier!)
       - `z_cut_qz_contradiction` (finite `Zone` classifier!)
    3. `structure FFFs`, symmetries (`swap12`, `swap23`, `swap13`), induced `FFFs.subGraph` on
       `S := K₁ ∪ K₂ ∪ K₃ ∪ O_z ∪ {r, w₁, w₂, w₃, z}` with `subGraph_upN`, `subGraph_delivers`, `subGraph_mass`,
       and `Z_reaches_send`. -/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

theorem total_zero_6b (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

theorem total_ones_6b : total G.verts (fun _ => 1) = G.order := by
  change total G.verts (fun _ => 1) = G.verts.length
  induction G.verts with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]; omega

theorem half_four_6b {P : Board V} (h4 : mass G P = 4) (hev : ∀ v, P v % 2 = 0) :
    mass G (fun v => P v / 2) = 2 := by
  have h2 : total G.verts (fun v => P v / 2 + P v / 2) = mass G P :=
    total_congr fun v _ => by have := hev v; omega
  rw [total_add] at h2; unfold mass; omega

theorem can_of_step_6b {A B : Board V} (h : Step G A B) : Can G A B :=
  ⟨B, reach_step h, fun _ => Nat.le_refl _⟩

theorem step_eq_hop_6b {B₁ B₂ : Board V} (hst : Step G B₁ B₂) :
    ∃ u v, G.adj u v ∧ 2 ≤ B₁ u ∧ B₂ = hop B₁ u v := by
  obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
  refine ⟨u, v, huv, hu2, funext fun x => ?_⟩
  by_cases xu : x = u
  · subst x; simp [hop]; omega
  · by_cases xv : x = v
    · subst x; simp [hop, xu, hbv]
    · simp [hop, xu, xv, hrest x xu xv]

private theorem total_step_one_6b : ∀ (xs : List V) (f g : V → Nat) {u : V},
    xs.Nodup → u ∈ xs → (∀ x, x ∈ xs → x ≠ u → f x = g x) →
    total xs f + g u = total xs g + f u
  | [], _, _, _, _, hu, _ => by cases hu
  | x :: xs, f, g, u, nd, hu, hfg => by
    rw [List.nodup_cons] at nd; simp only [total]
    by_cases xu : x = u
    · subst xu
      have hrest : total xs f = total xs g :=
        total_congr fun y hy => hfg y (List.mem_cons_of_mem _ hy) (fun e => nd.1 (e ▸ hy))
      omega
    · have hu' : u ∈ xs := (List.mem_cons.1 hu).resolve_left (Ne.symm xu)
      have hx : f x = g x := hfg x (List.mem_cons_self ..) xu
      have ih := total_step_one_6b xs f g nd.2 hu' (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      omega

private theorem total_step_two_6b : ∀ (xs : List V) (f g : V → Nat) {u v : V},
    xs.Nodup → u ∈ xs → v ∈ xs → u ≠ v → (∀ x, x ∈ xs → x ≠ u → x ≠ v → f x = g x) →
    total xs f + g u + g v = total xs g + f u + f v
  | [], _, _, _, _, _, hu, _, _, _ => by cases hu
  | x :: xs, f, g, u, v, nd, hu, hv, uv, hfg => by
    rw [List.nodup_cons] at nd; simp only [total]
    by_cases xu : x = u
    · subst xu
      have hv' : v ∈ xs := (List.mem_cons.1 hv).resolve_left uv.symm
      have ih := total_step_one_6b xs f g nd.2 hv' fun y hy yv =>
        hfg y (List.mem_cons_of_mem _ hy) (fun e => nd.1 (e ▸ hy)) yv
      omega
    · by_cases xv : x = v
      · subst xv
        have hu' : u ∈ xs := (List.mem_cons.1 hu).resolve_left uv
        have ih := total_step_one_6b xs f g nd.2 hu' fun y hy yu =>
          hfg y (List.mem_cons_of_mem _ hy) yu (fun e => nd.1 (e ▸ hy))
        omega
      · have hu' : u ∈ xs := (List.mem_cons.1 hu).resolve_left (Ne.symm xu)
        have hv' : v ∈ xs := (List.mem_cons.1 hv).resolve_left (Ne.symm xv)
        have hx : f x = g x := hfg x (List.mem_cons_self ..) xu xv
        have ih := total_step_two_6b xs f g nd.2 hu' hv' uv (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
        omega

theorem total_hop_6b (B : Board V) {u v : V} (uv : u ≠ v) (f : V → Nat → Nat) :
    total G.verts (fun x => f x (hop B u v x)) + f u (B u) + f v (B v) =
    total G.verts (fun x => f x (B x)) + f u (B u - 2) + f v (B v + 1) := by
  have h := total_step_two_6b G.verts (fun x => f x (hop B u v x)) (fun x => f x (B x))
    G.nodup (G.complete u) (G.complete v) uv (fun x _ xu xv => by simp [hop, xu, xv])
  have hu : hop B u v u = B u - 2 := by simp [hop]
  have hv : hop B u v v = B v + 1 := by simp [hop, uv.symm]
  rw [hu, hv] at h; exact h

theorem zone_step_drop {ι : Type} (zone : V → ι) (w : ι → Nat → Nat) (B : Board V) {u v : V} (uv : u ≠ v) {d : Nat}
    (h : w (zone u) (B u - 2) + w (zone v) (B v + 1) + d ≤ w (zone u) (B u) + w (zone v) (B v)) :
    total G.verts (fun x => w (zone x) (hop B u v x)) + d ≤ total G.verts (fun x => w (zone x) (B x)) := by
  have htot := total_hop_6b (G := G) B uv (fun x n => w (zone x) n)
  omega

theorem zone_single_le {ι : Type} (zone : V → ι) (w : ι → Nat → Nat) (B : Board V) (x : V) :
    w (zone x) (B x) ≤ total G.verts (fun y => w (zone y) (B y)) :=
  le_total_of_mem (f := fun y => w (zone y) (B y)) (G.complete x)

theorem sites_six_6b {x0 x1 x2 x3 x4 x5 : V}
    (d01 : x0 ≠ x1) (d02 : x0 ≠ x2) (d03 : x0 ≠ x3) (d04 : x0 ≠ x4) (d05 : x0 ≠ x5)
    (d12 : x1 ≠ x2) (d13 : x1 ≠ x3) (d14 : x1 ≠ x4) (d15 : x1 ≠ x5)
    (d23 : x2 ≠ x3) (d24 : x2 ≠ x4) (d25 : x2 ≠ x5)
    (d34 : x3 ≠ x4) (d35 : x3 ≠ x5) (d45 : x4 ≠ x5) :
    sites G (fun v => v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ v = x4 ∨ v = x5) = 6 := by
  classical
  unfold sites
  refine (total_congr (g := fun v => (if v = x0 then 1 else 0) + (if v = x1 then 1 else 0) +
      (if v = x2 then 1 else 0) + (if v = x3 then 1 else 0) + (if v = x4 then 1 else 0) +
      (if v = x5 then 1 else 0)) fun v _ => by
    by_cases e0 : v = x0; · subst v; simp [d01, d02, d03, d04, d05]
    by_cases e1 : v = x1; · subst v; simp [d01.symm, d12, d13, d14, d15]
    by_cases e2 : v = x2; · subst v; simp [d02.symm, d12.symm, d23, d24, d25]
    by_cases e3 : v = x3; · subst v; simp [d03.symm, d13.symm, d23.symm, d34, d35]
    by_cases e4 : v = x4; · subst v; simp [d04.symm, d14.symm, d24.symm, d34.symm, d45]
    by_cases e5 : v = x5; · subst v; simp [d05.symm, d15.symm, d25.symm, d35.symm, d45.symm]
    simp [e0, e1, e2, e3, e4, e5]).trans (by
      rw [total_add, total_add, total_add, total_add, total_add,
        total_ite_eq G.nodup (G.complete x0), total_ite_eq G.nodup (G.complete x1),
        total_ite_eq G.nodup (G.complete x2), total_ite_eq G.nodup (G.complete x3),
        total_ite_eq G.nodup (G.complete x4), total_ite_eq G.nodup (G.complete x5)])

/-! ## Section 1: Four Universal Potential Engines for `6B` -/

/-- **Reduction 1 (`nuclear_cut_or_z2`):**
    6-zero `L` (`r, w₁, w₂, w₃, z, q`) directly on `G`: if `M` (`a ∈ M`, exits `{q, w₃}`) and `K` (`P` mass 4 even,
    exits `{w₁, w₂, z}`, disjoint from `M`) fail `w₁, w₂ (2)`, then `onSet K ⊞ P` MUST deliver `2` to `z`! -/
theorem nuclear_cut_or_z2 (up : UpN G r)
    {w₁ w₂ w₃ z q a : V} {M K : V → Prop} {P : Board V}
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (zr : z ≠ r) (qr : q ≠ r)
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dz₁ : z ≠ w₁) (dq₁ : q ≠ w₁)
    (dw₂₃ : w₂ ≠ w₃) (dz₂ : z ≠ w₂) (dq₂ : q ≠ w₂) (dz₃ : z ≠ w₃) (dq₃ : q ≠ w₃) (dqz : q ≠ z)
    (hsubM : ∀ v, M v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ q)
    (hsubK : ∀ v, K v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ q ∧ ¬ M v)
    (ha : M a)
    (exM : ∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = w₃)
    (exK : ∀ u v, K u → G.adj u v → K v ∨ v = w₁ ∨ v = w₂ ∨ v = z)
    (hP_supp : ∀ v, 1 ≤ P v → K v) (hP_four : mass G P = 4) (hP_ev : ∀ v, P v % 2 = 0)
    (hno1 : ¬ Delivers G (onSet K ⊞ P) w₁ 2)
    (hno2 : ¬ Delivers G (onSet K ⊞ P) w₂ 2) :
    Delivers G (onSet K ⊞ P) z 2 := by
  classical
  apply Classical.byContradiction; intro hnoz
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = z ∨ v = q
  let L : Board V := fun v => (if Zero v then 0 else 1) + P v + single a 2 v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 6 := sites_six_6b wr₁.symm wr₂.symm wr₃.symm zr.symm qr.symm
      dw₁₂ dw₁₃ dz₁.symm dq₁.symm dw₂₃ dz₂.symm dq₂.symm dz₃.symm dq₃.symm dqz.symm
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6b
    unfold mass at hP_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P v + single a 2 v) = G.order
    rw [total_add, total_add]
    have ma : total G.verts (single a 2) = 2 := mass_single (G := G) a 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let fM : V → Nat → Nat := fun x n => if M x then n / 2 else 0
  let EM : Board V → Nat := fun B => total G.verts (fun x => fM x (B x))
  let MK : Board V → Board V := fun B x => if K x ∨ x = w₁ ∨ x = w₂ ∨ x = z then B x else 0
  have hnzM : ∀ x, M x → ¬ Zero x := fun x mx hz => by
    have h := hsubM x mx
    rcases hz with e | e | e | e | e | e
    · exact h.1 e
    · exact h.2.1 e
    · exact h.2.2.1 e
    · exact h.2.2.2.1 e
    · exact h.2.2.2.2.1 e
    · exact h.2.2.2.2.2 e
  have hnzK : ∀ x, K x → ¬ Zero x := fun x kx hz => by
    have h := hsubK x kx
    rcases hz with e | e | e | e | e | e
    · exact h.1 e
    · exact h.2.1 e
    · exact h.2.2.1 e
    · exact h.2.2.2.1 e
    · exact h.2.2.2.2.1 e
    · exact h.2.2.2.2.2.1 e
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ ≤ 1 ∧ B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B z ≤ 1 ∧ B q ≤ 1 ∧
      (∀ x, ¬ M x → ¬ K x → ¬ Zero x → B x = 1) ∧
      EM B + B q + B w₃ ≤ 1 ∧ Can G (onSet K ⊞ P) (MK B) := by
    intro B hr
    induction hr with
    | refl =>
      have hLz : ∀ x, Zero x → L x = 0 := fun x hx => by
        have hp : P x = 0 := Classical.byContradiction fun hn => hnzK x (hP_supp x (by omega)) hx
        have xa : x ≠ a := fun e => hnzM a ha (e ▸ hx)
        simp [L, hx, hp, single, xa]
      have hEM0 : EM L = 1 := by
        have h1 : total G.verts (fun x => fM x (L x)) = total G.verts (fun x => if x = a then 1 else 0) :=
          total_congr fun x _ => by
            by_cases xa : x = a
            · subst x
              have hp : P a = 0 := Classical.byContradiction fun hn => (hsubK a (hP_supp a (by omega))).2.2.2.2.2.2 ha
              simp [fM, L, ha, hnzM a ha, hp, single]
            · by_cases mx : M x
              · have hp : P x = 0 := Classical.byContradiction fun hn => (hsubK x (hP_supp x (by omega))).2.2.2.2.2.2 mx
                simp [fM, L, mx, hnzM x mx, hp, single, xa]
              · simp [fM, mx, xa]
        exact h1.trans (total_ite_eq G.nodup (G.complete a) 1)
      have hLr := hLz r (.inl rfl); have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl))); have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLz0 := hLz z (.inr (.inr (.inr (.inr (.inl rfl))))); have hLq := hLz q (.inr (.inr (.inr (.inr (.inr rfl)))))
      refine ⟨hLr, by omega, by omega, by omega, by omega, by omega,
        fun x nmx nkx nzx => ?_, by omega, ?_⟩
      · have hp : P x = 0 := Classical.byContradiction fun hn => nkx (hP_supp x (by omega))
        have xa : x ≠ a := fun e => nmx (e ▸ ha)
        simp [L, nzx, hp, single, xa]
      · refine (Can.refl _).less fun x => ?_
        by_cases kx : K x
        · have xa : x ≠ a := fun e => (hsubK x kx).2.2.2.2.2.2 (e ▸ ha)
          simp [MK, L, addBoard, onSet, kx, hnzK x kx, single, xa]
        · by_cases hw : x = w₁ ∨ x = w₂ ∨ x = z
          · have hz : Zero x := by rcases hw with rfl | rfl | rfl <;> simp [Zero]
            simp [MK, kx, hw, hLz x hz]
          · simp [MK, kx, hw]
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨hr0, hw1, hw2, hw3, hz1, hq1, hout, hEM, hcan⟩ := ih
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6b hst
      have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
      have hEM_s := total_hop_6b (G := G) B₁ uv fM
      have hu_MK : M u ∨ K u := by
        apply Classical.byContradiction; intro hno
        have nmu : ¬ M u := fun h => hno (.inl h)
        have nku : ¬ K u := fun h => hno (.inr h)
        by_cases zu : Zero u
        · rcases zu with e | e | e | e | e | e <;> (rw [e] at hu2; omega)
        · have := hout u nmu nku zu; omega
      rcases hu_MK with mu | ku
      · have hmu := hsubM u mu
        have nku : ¬ K u := fun h => (hsubK u h).2.2.2.2.2.2 mu
        have hv_opt := exM u v mu huv
        have hMK_eq : MK (hop B₁ u v) = MK B₁ := funext fun x => by
          by_cases hx : K x ∨ x = w₁ ∨ x = w₂ ∨ x = z
          · have xu : x ≠ u := fun e => by
              rw [e] at hx; rcases hx with k | e' | e' | e'
              · exact nku k
              · exact hmu.2.1 e'
              · exact hmu.2.2.1 e'
              · exact hmu.2.2.2.2.1 e'
            have xv : x ≠ v := fun e => by
              rw [e] at hx
              rcases hv_opt with mv | e' | e'
              · rcases hx with k | e' | e' | e'
                · exact (hsubK v k).2.2.2.2.2.2 mv
                · exact (hsubM v mv).2.1 e'
                · exact (hsubM v mv).2.2.1 e'
                · exact (hsubM v mv).2.2.2.2.1 e'
              · rw [e'] at hx; rcases hx with k | e'' | e'' | e''
                · exact (hsubK q k).2.2.2.2.2.1 rfl
                · exact dq₁ e''
                · exact dq₂ e''
                · exact dqz e''
              · rw [e'] at hx; rcases hx with k | e'' | e'' | e''
                · exact (hsubK w₃ k).2.2.2.1 rfl
                · exact dw₁₃.symm e''
                · exact dw₂₃.symm e''
                · exact dz₃.symm e''
            simp [MK, hx, hop, xu, xv]
          · simp [MK, hx]
        have hr' : hop B₁ u v r = 0 := by
          have vr : v ≠ r := fun e => by
            rcases hv_opt with mv | e' | e'
            · exact (hsubM v mv).1 e
            · exact qr (e'.symm.trans e)
            · exact wr₃ (e'.symm.trans e)
          simp [hop, hmu.1.symm, vr.symm, hr0]
        have hw1' : hop B₁ u v w₁ = B₁ w₁ := by
          have vw : v ≠ w₁ := fun e => by
            rcases hv_opt with mv | e' | e'
            · exact (hsubM v mv).2.1 e
            · exact dq₁ (e'.symm.trans e)
            · exact dw₁₃.symm (e'.symm.trans e)
          simp [hop, hmu.2.1.symm, vw.symm]
        have hw2' : hop B₁ u v w₂ = B₁ w₂ := by
          have vw : v ≠ w₂ := fun e => by
            rcases hv_opt with mv | e' | e'
            · exact (hsubM v mv).2.2.1 e
            · exact dq₂ (e'.symm.trans e)
            · exact dw₂₃.symm (e'.symm.trans e)
          simp [hop, hmu.2.2.1.symm, vw.symm]
        have hz' : hop B₁ u v z = B₁ z := by
          have vz : v ≠ z := fun e => by
            rcases hv_opt with mv | e' | e'
            · exact (hsubM v mv).2.2.2.2.1 e
            · exact dqz (e'.symm.trans e)
            · exact dz₃.symm (e'.symm.trans e)
          simp [hop, hmu.2.2.2.2.1.symm, vz.symm]
        have hEM' : EM (hop B₁ u v) + hop B₁ u v q + hop B₁ u v w₃ ≤ 1 := by
          dsimp only [EM, fM] at hEM hEM_s ⊢
          rcases hv_opt with mv | e' | e'
          · have hmv := hsubM v mv
            have hq' : hop B₁ u v q = B₁ q := by simp [hop, hmu.2.2.2.2.2.symm, hmv.2.2.2.2.2.symm]
            have hw3' : hop B₁ u v w₃ = B₁ w₃ := by simp [hop, hmu.2.2.2.1.symm, hmv.2.2.2.1.symm]
            simp only [if_pos mu, if_pos mv] at hEM_s; omega
          · subst v
            have nmq : ¬ M q := fun h => (hsubM q h).2.2.2.2.2 rfl
            have hq' : hop B₁ u q q = B₁ q + 1 := by simp [hop, hmu.2.2.2.2.2.symm]
            have hw3' : hop B₁ u q w₃ = B₁ w₃ := by simp [hop, hmu.2.2.2.1.symm, dq₃.symm]
            simp only [if_pos mu, if_neg nmq] at hEM_s; omega
          · subst v
            have nmw : ¬ M w₃ := fun h => (hsubM w₃ h).2.2.2.1 rfl
            have hq' : hop B₁ u w₃ q = B₁ q := by simp [hop, hmu.2.2.2.2.2.symm, dq₃]
            have hw3' : hop B₁ u w₃ w₃ = B₁ w₃ + 1 := by simp [hop, hmu.2.2.2.1.symm]
            simp only [if_pos mu, if_neg nmw] at hEM_s; omega
        refine ⟨hr', by omega, by omega, by omega, by omega, by omega, fun x nmx nkx nzx => ?_, hEM', hMK_eq ▸ hcan⟩
        have xu : x ≠ u := fun e => nmx (e ▸ mu)
        have xv : x ≠ v := fun e => by
          rw [e] at nmx nzx
          rcases hv_opt with mv | e' | e'
          · exact nmx mv
          · exact nzx (e' ▸ .inr (.inr (.inr (.inr (.inr rfl)))))
          · exact nzx (e' ▸ .inr (.inr (.inr (.inl rfl))))
        simp [hop, xu, xv, hout x nmx nkx nzx]
      · have hku := hsubK u ku
        have nmu : ¬ M u := hku.2.2.2.2.2.2
        have hv_opt := exK u v ku huv
        have hMK_step : Can G (onSet K ⊞ P) (MK (hop B₁ u v)) := by
          have heq : MK (hop B₁ u v) = hop (MK B₁) u v := funext fun x => by
            by_cases xu : x = u
            · subst x; simp [MK, ku, hop]
            · by_cases xv : x = v
              · subst x; simp [MK, hv_opt, hop, xu]
              · by_cases hx : K x ∨ x = w₁ ∨ x = w₂ ∨ x = z
                · simp [MK, hx, hop, xu, xv]
                · simp [MK, hx, hop, xu, xv]
          exact hcan.trans (can_of_step_6b (heq ▸ hop_step huv (by simp [MK, ku]; exact hu2)))
        have hdel : ∀ t, (t = w₁ ∨ t = w₂ ∨ t = z) → hop B₁ u v t ≤ 1 := fun t ht => by
          apply Classical.byContradiction; intro h2
          have hd : Delivers G (onSet K ⊞ P) t 2 :=
            Can.deliver.1 (hMK_step.less fun x => by
              by_cases e : x = t
              · subst x; simp [MK, single, ht]; omega
              · simp [single, e])
          rcases ht with rfl | rfl | rfl
          · exact hno1 hd
          · exact hno2 hd
          · exact hnoz hd
        have hr' : hop B₁ u v r = 0 := by
          have vr : v ≠ r := fun e => by
            rcases hv_opt with kv | e' | e' | e'
            · exact (hsubK v kv).1 e
            · exact wr₁ (e'.symm.trans e)
            · exact wr₂ (e'.symm.trans e)
            · exact zr (e'.symm.trans e)
          simp [hop, hku.1.symm, vr.symm, hr0]
        have hq' : hop B₁ u v q = B₁ q := by
          have vq : v ≠ q := fun e => by
            rcases hv_opt with kv | e' | e' | e'
            · exact (hsubK v kv).2.2.2.2.2.1 e
            · exact dq₁ (e.symm.trans e')
            · exact dq₂ (e.symm.trans e')
            · exact dqz (e.symm.trans e')
          simp [hop, hku.2.2.2.2.2.1.symm, vq.symm]
        have hw3' : hop B₁ u v w₃ = B₁ w₃ := by
          have vw : v ≠ w₃ := fun e => by
            rcases hv_opt with kv | e' | e' | e'
            · exact (hsubK v kv).2.2.2.1 e
            · exact dw₁₃ (e'.symm.trans e)
            · exact dw₂₃ (e'.symm.trans e)
            · exact dz₃ (e'.symm.trans e)
          simp [hop, hku.2.2.2.1.symm, vw.symm]
        have hEM_eq : EM (hop B₁ u v) = EM B₁ := by
          have nmv : ¬ M v := fun mv => by
            rcases hv_opt with kv | e' | e' | e'
            · exact (hsubK v kv).2.2.2.2.2.2 mv
            · exact (hsubM v mv).2.1 e'
            · exact (hsubM v mv).2.2.1 e'
            · exact (hsubM v mv).2.2.2.2.1 e'
          dsimp only [EM, fM] at hEM_s ⊢
          simp only [if_neg nmu, if_neg nmv] at hEM_s; omega
        refine ⟨hr', hdel w₁ (.inl rfl), hdel w₂ (.inr (.inl rfl)), by omega, hdel z (.inr (.inr rfl)),
          by omega, fun x nmx nkx nzx => ?_, by omega, hMK_step⟩
        have xu : x ≠ u := fun e => nkx (e ▸ ku)
        have xv : x ≠ v := fun e => by
          rw [e] at nkx nzx
          rcases hv_opt with kv | e' | e' | e'
          · exact nkx kv
          · exact nzx (e' ▸ .inr (.inl rfl))
          · exact nzx (e' ▸ .inr (.inr (.inl rfl)))
          · exact nzx (e' ▸ .inr (.inr (.inr (.inr (.inl rfl)))))
        simp [hop, xu, xv, hout x nmx nkx nzx]
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1; omega

/-- Clean 15-line proof of `not_delivers_pair_extra` via `f x n := if x = w₃ then n else n / 2`! -/
private theorem not_delivers_pair_extra {M : V → Prop} {a q w₃ : V}
    (ha : M a) (nq : ¬ M q) (nw : ¬ M w₃) (dq3 : q ≠ w₃) :
    ¬ Delivers G (onSet M ⊞ single a 2 ⊞ single q 1) w₃ 2 := by
  classical
  rintro ⟨B, hr, hbw⟩
  let f : V → Nat → Nat := fun x n => if x = w₃ then n else n / 2
  have hinv : ∀ E, Reach G (onSet M ⊞ single a 2 ⊞ single q 1) E →
      total G.verts (fun x => f x (E x)) ≤ 1 := by
    intro E hre
    induction hre with
    | refl =>
      have aq : a ≠ q := fun e => nq (e ▸ ha)
      have aw : a ≠ w₃ := fun e => nw (e ▸ ha)
      have h0 : total G.verts (fun x => f x ((onSet M ⊞ single a 2 ⊞ single q 1) x)) =
          total G.verts (fun x => if x = a then 1 else 0) :=
        total_congr fun x _ => by
          by_cases xa : x = a
          · subst x; simp [f, ha, aq, aw, addBoard, onSet, single]
          · by_cases xw : x = w₃
            · subst x; simp [f, nw, xa, dq3.symm, addBoard, onSet, single]
            · by_cases xq : x = q
              · subst x; simp [f, nq, xa, dq3, addBoard, onSet, single]
              · by_cases mx : M x <;> simp [f, xa, xw, mx, xq, addBoard, onSet, single]
      rw [h0, total_ite_eq G.nodup (G.complete a)]; exact Nat.le_refl 1
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6b hst
      have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
      have huw : u ≠ w₃ := fun e => by
        subst e
        have hle := le_total_of_mem (f := fun x => f x (B₁ x)) (G.complete u)
        simp only [f, if_pos rfl] at hle; dsimp only [f] at ih; omega
      have hs := total_hop_6b (G := G) B₁ uv f
      have hd : f u (B₁ u - 2) + f v (B₁ v + 1) ≤ f u (B₁ u) + f v (B₁ v) := by
        dsimp only [f]; simp only [if_neg huw]; split <;> omega
      omega
  have hle := le_total_of_mem (f := fun x => f x (B x)) (G.complete w₃)
  have h1 := hinv B hr
  simp only [f, if_pos rfl] at hle; dsimp only [f] at h1; omega

/-- **Reduction 2 (`cut_and_z_comp_contradiction`):**
    6-zero `L` (`r, w₁, w₂, w₃, z, q`): `M` (`a ∈ M`, exits `{q, w₃}`), `K` (`P` mass 4 even, exits `{w₁, w₂, z}`,
    fails `w₁, w₂ (2)`), and `Out ∪ {q, z} ≁ r, w₃` (allowing `K`, `Out`, `q`, `z` to ALL touch BOTH `w₁` and `w₂`!)
    contradicts `UpN G r`! -/
theorem cut_and_z_comp_contradiction (up : UpN G r)
    {w₁ w₂ w₃ z q a : V} {M K : V → Prop} {P : Board V}
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (zr : z ≠ r) (qr : q ≠ r)
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dz₁ : z ≠ w₁) (dq₁ : q ≠ w₁)
    (dw₂₃ : w₂ ≠ w₃) (dz₂ : z ≠ w₂) (dq₂ : q ≠ w₂) (dz₃ : z ≠ w₃) (dq₃ : q ≠ w₃) (dqz : q ≠ z)
    (hsubM : ∀ v, M v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ q)
    (hsubK : ∀ v, K v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ q ∧ ¬ M v)
    (ha : M a)
    (exM : ∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = w₃)
    (exK : ∀ u v, K u → G.adj u v → K v ∨ v = w₁ ∨ v = w₂ ∨ v = z)
    (hOut_nr : ∀ u, ¬ M u → ¬ K u → u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → ¬ G.adj u r)
    (hOut_nw3 : ∀ u, ¬ M u → ¬ K u → u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → ¬ G.adj u w₃)
    (hP_supp : ∀ v, 1 ≤ P v → K v) (hP_four : mass G P = 4) (hP_ev : ∀ v, P v % 2 = 0)
    (hno1 : ¬ Delivers G (onSet K ⊞ P) w₁ 2)
    (hno2 : ¬ Delivers G (onSet K ⊞ P) w₂ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = z ∨ v = q
  let Out : V → Prop := fun v => ¬ M v ∧ ¬ K v ∧ ¬ Zero v
  let L : Board V := fun v => (if Zero v then 0 else 1) + P v + single a 2 v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 6 := sites_six_6b wr₁.symm wr₂.symm wr₃.symm zr.symm qr.symm
      dw₁₂ dw₁₃ dz₁.symm dq₁.symm dw₂₃ dz₂.symm dq₂.symm dz₃.symm dq₃.symm dqz.symm
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6b
    unfold mass at hP_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P v + single a 2 v) = G.order
    rw [total_add, total_add]
    have ma : total G.verts (single a 2) = 2 := mass_single (G := G) a 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let fM : V → Nat → Nat := fun x n => if M x then n / 2 else 0
  let fK : V → Nat → Nat := fun x n => if K x then n / 2 else 0
  let fO : V → Nat → Nat := fun x n => if Out x then 2 * (n - 1) else 0
  let EM : Board V → Nat := fun B => total G.verts (fun x => fM x (B x))
  let EK : Board V → Nat := fun B => total G.verts (fun x => fK x (B x))
  let EO : Board V → Nat := fun B => total G.verts (fun x => fO x (B x))
  let W : Board V → Nat := fun B => 2 * ((EM B + B q) / 2) + B z + EO B
  let Psi : Board V → Nat := fun B => EK B + W B + B w₁ + B w₂
  let MK : Board V → Board V := fun B x =>
    if K x then B x else if x = z then W B else if x = w₁ ∨ x = w₂ then B x else 0
  let MM : Board V → Board V := fun B x =>
    if M x then B x else if x = q then B q + (EK B + B z + EO B) / 2 else if x = w₃ then B x else 0
  have hnzM : ∀ x, M x → ¬ Zero x := fun x mx hz => by
    have h := hsubM x mx; rcases hz with e | e | e | e | e | e <;> simp_all
  have hnzK : ∀ x, K x → ¬ Zero x := fun x kx hz => by
    have h := hsubK x kx; rcases hz with e | e | e | e | e | e <;> simp_all
  have hnoM3 : ¬ Delivers G (onSet M ⊞ single a 2 ⊞ single q 1) w₃ 2 :=
    not_delivers_pair_extra ha (fun h => (hsubM q h).2.2.2.2.2 rfl) (fun h => (hsubM w₃ h).2.2.2.1 rfl) dq₃
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ ≤ 1 ∧ B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ Psi B ≤ 2 ∧
      (Psi B ≤ 1 ∨ Can G (onSet K ⊞ P) (MK B)) ∧
      Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM B) := by
    intro B hr
    induction hr with
    | refl =>
      have hLz : ∀ x, Zero x → L x = 0 := fun x hx => by
        have hp : P x = 0 := Classical.byContradiction fun hn => hnzK x (hP_supp x (by omega)) hx
        have xa : x ≠ a := fun e => hnzM a ha (e ▸ hx)
        simp [L, hx, hp, single, xa]
      have hEM0 : EM L = 1 := by
        have h1 : total G.verts (fun x => fM x (L x)) = total G.verts (fun x => if x = a then 1 else 0) :=
          total_congr fun x _ => by
            by_cases xa : x = a
            · subst x
              have hp : P a = 0 := Classical.byContradiction fun hn => (hsubK a (hP_supp a (by omega))).2.2.2.2.2.2 ha
              simp [fM, L, ha, hnzM a ha, hp, single]
            · by_cases mx : M x
              · have hp : P x = 0 := Classical.byContradiction fun hn => (hsubK x (hP_supp x (by omega))).2.2.2.2.2.2 mx
                simp [fM, L, mx, hnzM x mx, hp, single, xa]
              · simp [fM, mx, xa]
        exact h1.trans (total_ite_eq G.nodup (G.complete a) 1)
      have hEK0 : EK L = 2 := by
        have h1 : total G.verts (fun x => fK x (L x)) = total G.verts (fun x => P x / 2) :=
          total_congr fun x _ => by
            by_cases kx : K x
            · have xa : x ≠ a := fun e => (hsubK x kx).2.2.2.2.2.2 (e ▸ ha)
              have ev := hP_ev x
              simp only [fK, if_pos kx, L, if_neg (hnzK x kx), single, if_neg xa, Nat.add_zero]; omega
            · have hp : P x = 0 := Classical.byContradiction fun hn => kx (hP_supp x (by omega))
              simp [fK, kx, hp]
        exact h1.trans (half_four_6b hP_four hP_ev)
      have hEO0 : EO L = 0 := by
        have h1 : total G.verts (fun x => fO x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases ox : Out x
            · have hp : P x = 0 := Classical.byContradiction fun hn => ox.2.1 (hP_supp x (by omega))
              have xa : x ≠ a := fun e => ox.1 (e ▸ ha)
              simp [fO, ox, L, ox.2.2, hp, single, xa]
            · simp [fO, ox]
        exact h1.trans (total_zero_6b G.verts)
      have hLr := hLz r (.inl rfl); have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl))); have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLz0 := hLz z (.inr (.inr (.inr (.inr (.inl rfl))))); have hLq := hLz q (.inr (.inr (.inr (.inr (.inr rfl)))))
      have hW0 : W L = 0 := by dsimp only [W]; omega
      have hPsi0 : Psi L = 2 := by dsimp only [Psi]; omega
      refine ⟨hLr, by omega, by omega, by omega, by omega, .inr ?_, ?_⟩
      · refine (Can.refl _).less fun x => ?_
        by_cases kx : K x
        · have xa : x ≠ a := fun e => (hsubK x kx).2.2.2.2.2.2 (e ▸ ha)
          simp [MK, kx, L, hnzK x kx, single, xa, addBoard, onSet]
        · by_cases xz : x = z; · subst x; simp [MK, kx, hW0]
          by_cases hw : x = w₁ ∨ x = w₂
          · have hz : Zero x := by rcases hw with rfl | rfl <;> simp [Zero]
            simp [MK, kx, xz, hw, hLz x hz]
          · simp [MK, kx, xz, hw]
      · refine (Can.refl _).less fun x => ?_
        by_cases mx : M x
        · have hp : P x = 0 := Classical.byContradiction fun hn => (hsubK x (hP_supp x (by omega))).2.2.2.2.2.2 mx
          have xq : x ≠ q := (hsubM x mx).2.2.2.2.2
          simp [MM, mx, L, hnzM x mx, hp, addBoard, onSet, single, xq]
        · by_cases xq : x = q; · subst x; simp [MM, mx, hLq, hEK0, hLz0, hEO0, addBoard, onSet, single]
          by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hLw3]
          simp [MM, mx, xq, xw]
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨hr0, hw1, hw2, hw3, hPsi, hK_disj, hM_can⟩ := ih
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6b hst
      have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
      have hEM_s := total_hop_6b (G := G) B₁ uv fM
      have hEK_s := total_hop_6b (G := G) B₁ uv fK
      have hEO_s := total_hop_6b (G := G) B₁ uv fO
      have hur : u ≠ r := fun e => by rw [e] at hu2; omega
      have huw1 : u ≠ w₁ := fun e => by rw [e] at hu2; omega
      have huw2 : u ≠ w₂ := fun e => by rw [e] at hu2; omega
      have huw3 : u ≠ w₃ := fun e => by rw [e] at hu2; omega
      have hvr : v ≠ r := fun e => by
        by_cases mu : M u
        · rcases exM u v mu huv with mv | e' | e'
          · exact (hsubM v mv).1 e
          · exact qr (e'.symm.trans e)
          · exact wr₃ (e'.symm.trans e)
        · by_cases ku : K u
          · rcases exK u v ku huv with kv | e' | e' | e'
            · exact (hsubK v kv).1 e
            · exact wr₁ (e'.symm.trans e)
            · exact wr₂ (e'.symm.trans e)
            · exact zr (e'.symm.trans e)
          · exact hOut_nr u mu ku hur huw1 huw2 huw3 (e ▸ huv)
      have hr' : hop B₁ u v r = 0 := by simp [hop, hur.symm, hvr.symm, hr0]
      have hpart : ∀ x, M x ∨ K x ∨ Out x ∨ x = q ∨ x = z ∨ x = w₁ ∨ x = w₂ ∨ x = w₃ ∨ x = r := fun x => by
        by_cases mx : M x; · exact .inl mx
        by_cases kx : K x; · exact .inr (.inl kx)
        by_cases xq : x = q; · exact .inr (.inr (.inr (.inl xq)))
        by_cases xz : x = z; · exact .inr (.inr (.inr (.inr (.inl xz))))
        by_cases x1 : x = w₁; · exact .inr (.inr (.inr (.inr (.inr (.inl x1)))))
        by_cases x2 : x = w₂; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl x2))))))
        by_cases x3 : x = w₃; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x3)))))))
        by_cases xr : x = r; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr xr)))))))
        exact .inr (.inr (.inl ⟨mx, kx, fun hz => by rcases hz with e | e | e | e | e | e <;> contradiction⟩))
      have bw3_of_can : ∀ {E}, Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM E) → E w₃ ≤ 1 := fun {E} hc => by
        apply Classical.byContradiction; intro h2
        have nmw3 : ¬ M w₃ := fun h => (hsubM w₃ h).2.2.2.1 rfl
        exact hnoM3 (Can.deliver.1 (hc.less fun x => by
          by_cases e : x = w₃
          · subst x; simp [MM, single, nmw3, dq₃.symm]; omega
          · simp [single, e]))
      have bw12_of_disj : ∀ {E}, Psi E ≤ 2 → (Psi E ≤ 1 ∨ Can G (onSet K ⊞ P) (MK E)) → E w₁ ≤ 1 ∧ E w₂ ≤ 1 := by
        intro E hp hd
        rcases hd with h1 | hc
        · dsimp only [Psi] at h1; omega
        · refine ⟨?_, ?_⟩
          · apply Classical.byContradiction; intro h2
            have nkw1 : ¬ K w₁ := fun h => (hsubK w₁ h).2.1 rfl
            exact hno1 (Can.deliver.1 (hc.less fun x => by
              by_cases e : x = w₁
              · subst x; simp [MK, single, nkw1, dz₁.symm]; omega
              · simp [single, e]))
          · apply Classical.byContradiction; intro h2
            have nkw2 : ¬ K w₂ := fun h => (hsubK w₂ h).2.2.1 rfl
            exact hno2 (Can.deliver.1 (hc.less fun x => by
              by_cases e : x = w₂
              · subst x; simp [MK, single, nkw2, dz₂.symm]; omega
              · simp [single, e]))
      -- Case 1: `u ∈ M`!
      by_cases mu : M u
      · have hmu := hsubM u mu
        have nku : ¬ K u := fun h => (hsubK u h).2.2.2.2.2.2 mu
        have nOu : ¬ Out u := fun o => o.1 mu
        have hv_opt := exM u v mu huv
        have hnv_KO : ¬ K v ∧ ¬ Out v ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ z := by
          rcases hv_opt with mv | e | e
          · have h := hsubM v mv; exact ⟨fun k => (hsubK v k).2.2.2.2.2.2 mv, fun o => o.1 mv, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
          · rw [e]; exact ⟨fun k => (hsubK q k).2.2.2.2.2.1 rfl, fun o => o.2.2 (.inr (.inr (.inr (.inr (.inr rfl))))), dq₁, dq₂, dqz⟩
          · rw [e]; exact ⟨fun k => (hsubK w₃ k).2.2.2.1 rfl, fun o => o.2.2 (.inr (.inr (.inr (.inl rfl)))), dw₁₃.symm, dw₂₃.symm, dz₃.symm⟩
        have hEK_eq : EK (hop B₁ u v) = EK B₁ := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg nku, if_neg hnv_KO.1] at hEK_s; omega
        have hEO_eq : EO (hop B₁ u v) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOu, if_neg hnv_KO.2.1] at hEO_s; omega
        have hz_eq : hop B₁ u v z = B₁ z := by simp [hop, hmu.2.2.2.2.1.symm, hnv_KO.2.2.2.2.symm]
        have hw1_eq : hop B₁ u v w₁ = B₁ w₁ := by simp [hop, hmu.2.1.symm, hnv_KO.2.2.1.symm]
        have hw2_eq : hop B₁ u v w₂ = B₁ w₂ := by simp [hop, hmu.2.2.1.symm, hnv_KO.2.2.2.1.symm]
        have hEM_q : EM (hop B₁ u v) + hop B₁ u v q ≤ EM B₁ + B₁ q := by
          dsimp only [EM, fM] at hEM_s ⊢
          rcases hv_opt with mv | e | e
          · have hq' : hop B₁ u v q = B₁ q := by simp [hop, hmu.2.2.2.2.2.symm, (hsubM v mv).2.2.2.2.2.symm]
            simp only [if_pos mu, if_pos mv] at hEM_s; omega
          · rw [e] at hEM_s ⊢
            have nmq : ¬ M q := fun h => (hsubM q h).2.2.2.2.2 rfl
            have hq' : hop B₁ u q q = B₁ q + 1 := by simp [hop, hmu.2.2.2.2.2.symm]
            simp only [if_pos mu, if_neg nmq] at hEM_s; omega
          · rw [e] at hEM_s ⊢
            have nmw : ¬ M w₃ := fun h => (hsubM w₃ h).2.2.2.1 rfl
            have hq' : hop B₁ u w₃ q = B₁ q := by simp [hop, hmu.2.2.2.2.2.symm, dq₃]
            simp only [if_pos mu, if_neg nmw] at hEM_s; omega
        have hW_le : W (hop B₁ u v) ≤ W B₁ := by dsimp only [W]; rw [hz_eq, hEO_eq]; omega
        have hPsi_le : Psi (hop B₁ u v) ≤ Psi B₁ := by dsimp only [Psi]; omega
        have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ u v)) := by
          have heq : MM (hop B₁ u v) = hop (MM B₁) u v := funext fun x => by
            by_cases xu : x = u; · subst x; simp [MM, mu, hop]
            by_cases xv : x = v
            · subst x
              rcases hv_opt with mv | e | e
              · simp [MM, mv, hop, xu]
              · rw [e] at hEK_eq hz_eq hEO_eq xu ⊢; have nmq : ¬ M q := fun h => (hsubM q h).2.2.2.2.2 rfl
                dsimp only [MM]; rw [if_neg nmq, if_pos rfl, hEK_eq, hz_eq, hEO_eq]
                simp only [hop, if_neg xu, if_pos rfl, if_neg nmq, ite_true]; omega
              · rw [e] at xu ⊢; have nmw : ¬ M w₃ := fun h => (hsubM w₃ h).2.2.2.1 rfl
                simp [MM, nmw, dq₃.symm, hop, xu]
            · by_cases mx : M x; · simp [MM, mx, hop, xu, xv]
              by_cases xq : x = q
              · subst x; dsimp only [MM]; rw [if_neg mx, if_pos rfl, hEK_eq, hz_eq, hEO_eq]
                simp only [hop, if_neg xu, if_neg xv, if_neg mx, if_pos rfl, ite_true]
              by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hop, xu, xv]
              simp [MM, mx, xq, xw, hop, xu, xv]
          exact hM_can.trans (can_of_step_6b (heq ▸ hop_step huv (by simp [MM, mu]; exact hu2)))
        have hd' : Psi (hop B₁ u v) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ u v)) :=
          hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr (hc.less fun x => by
            by_cases kx : K x
            · simp [MK, kx, hop, show x ≠ u from fun e => nku (e ▸ kx), show x ≠ v from fun e => hnv_KO.1 (e ▸ kx)]
            · by_cases xz : x = z; · subst x; simp [MK, kx]; exact hW_le
              by_cases hw : x = w₁ ∨ x = w₂; · rcases hw with rfl | rfl <;> simp [MK, kx, xz, hw1_eq, hw2_eq]
              simp [MK, kx, xz, hw])
        have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
        exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
      -- Case 2: `u ∈ K`!
      by_cases ku : K u
      · have hku := hsubK u ku
        have nOu : ¬ Out u := fun o => o.2.1 ku
        have hv_opt := exK u v ku huv
        have hnv_MO : ¬ M v ∧ ¬ Out v ∧ v ≠ q ∧ v ≠ w₃ := by
          rcases hv_opt with kv | e | e | e
          · have h := hsubK v kv; exact ⟨h.2.2.2.2.2.2, fun o => o.2.1 kv, h.2.2.2.2.2.1, h.2.2.2.1⟩
          · rw [e]; exact ⟨fun m => (hsubM w₁ m).2.1 rfl, fun o => o.2.2 (.inr (.inl rfl)), dq₁.symm, dw₁₃⟩
          · rw [e]; exact ⟨fun m => (hsubM w₂ m).2.2.1 rfl, fun o => o.2.2 (.inr (.inr (.inl rfl))), dq₂.symm, dw₂₃⟩
          · rw [e]; exact ⟨fun m => (hsubM z m).2.2.2.2.1 rfl, fun o => o.2.2 (.inr (.inr (.inr (.inr (.inl rfl))))), dqz.symm, dz₃⟩
        have hEM_eq : EM (hop B₁ u v) = EM B₁ := by dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_neg hnv_MO.1] at hEM_s; omega
        have hEO_eq : EO (hop B₁ u v) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOu, if_neg hnv_MO.2.1] at hEO_s; omega
        have hq_eq : hop B₁ u v q = B₁ q := by simp [hop, hku.2.2.2.2.2.1.symm, hnv_MO.2.2.1.symm]
        have hw3_eq : hop B₁ u v w₃ = B₁ w₃ := by simp [hop, hku.2.2.2.1.symm, hnv_MO.2.2.2.symm]
        have hEK_z_12 : EK (hop B₁ u v) + hop B₁ u v z + hop B₁ u v w₁ + hop B₁ u v w₂ ≤ EK B₁ + B₁ z + B₁ w₁ + B₁ w₂ ∧
            EK (hop B₁ u v) + hop B₁ u v z ≤ EK B₁ + B₁ z := by
          dsimp only [EK, fK] at hEK_s ⊢
          rcases hv_opt with kv | e | e | e
          · have hkv := hsubK v kv
            have hz' : hop B₁ u v z = B₁ z := by simp [hop, hku.2.2.2.2.1.symm, hkv.2.2.2.2.1.symm]
            have h1' : hop B₁ u v w₁ = B₁ w₁ := by simp [hop, hku.2.1.symm, hkv.2.1.symm]
            have h2' : hop B₁ u v w₂ = B₁ w₂ := by simp [hop, hku.2.2.1.symm, hkv.2.2.1.symm]
            simp only [if_pos ku, if_pos kv] at hEK_s; omega
          · rw [e] at hEK_s ⊢
            have nkw : ¬ K w₁ := fun k => (hsubK w₁ k).2.1 rfl
            have hz' : hop B₁ u w₁ z = B₁ z := by simp [hop, hku.2.2.2.2.1.symm, dz₁]
            have h1' : hop B₁ u w₁ w₁ = B₁ w₁ + 1 := by simp [hop, hku.2.1.symm]
            have h2' : hop B₁ u w₁ w₂ = B₁ w₂ := by simp [hop, hku.2.2.1.symm, dw₁₂.symm]
            simp only [if_pos ku, if_neg nkw] at hEK_s; omega
          · rw [e] at hEK_s ⊢
            have nkw : ¬ K w₂ := fun k => (hsubK w₂ k).2.2.1 rfl
            have hz' : hop B₁ u w₂ z = B₁ z := by simp [hop, hku.2.2.2.2.1.symm, dz₂]
            have h1' : hop B₁ u w₂ w₁ = B₁ w₁ := by simp [hop, hku.2.1.symm, dw₁₂]
            have h2' : hop B₁ u w₂ w₂ = B₁ w₂ + 1 := by simp [hop, hku.2.2.1.symm]
            simp only [if_pos ku, if_neg nkw] at hEK_s; omega
          · rw [e] at hEK_s ⊢
            have nkz : ¬ K z := fun k => (hsubK z k).2.2.2.2.1 rfl
            have hz' : hop B₁ u z z = B₁ z + 1 := by simp [hop, hku.2.2.2.2.1.symm]
            have h1' : hop B₁ u z w₁ = B₁ w₁ := by simp [hop, hku.2.1.symm, dz₁.symm]
            have h2' : hop B₁ u z w₂ = B₁ w₂ := by simp [hop, hku.2.2.1.symm, dz₂.symm]
            simp only [if_pos ku, if_neg nkz] at hEK_s; omega
        have hPsi_le : Psi (hop B₁ u v) ≤ Psi B₁ := by dsimp only [Psi, W]; rw [hEM_eq, hq_eq, hEO_eq]; omega
        have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ u v)) := hM_can.less fun x => by
          by_cases mx : M x
          · simp [MM, mx, hop, show x ≠ u from fun e => mu (e ▸ mx), show x ≠ v from fun e => hnv_MO.1 (e ▸ mx)]
          · by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq_eq, hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
        have hd' : Psi (hop B₁ u v) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ u v)) :=
          hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr <| by
            have heq : MK (hop B₁ u v) = hop (MK B₁) u v := funext fun x => by
              by_cases xu : x = u; · subst x; simp [MK, ku, hop]
              by_cases xv : x = v
              · subst x
                rcases hv_opt with kv | e | e | e
                · simp [MK, kv, hop, xu]
                · rw [e] at xu ⊢; simp [MK, show ¬ K w₁ from fun k => (hsubK w₁ k).2.1 rfl, dz₁.symm, hop, xu]
                · rw [e] at xu ⊢; simp [MK, show ¬ K w₂ from fun k => (hsubK w₂ k).2.2.1 rfl, dz₂.symm, hop, xu]
                · rw [e] at hEM_eq hq_eq hEO_eq xu ⊢
                  have nkz : ¬ K z := fun k => (hsubK z k).2.2.2.2.1 rfl
                  dsimp only [MK, W]; rw [if_neg nkz, if_pos rfl, hEM_eq, hq_eq, hEO_eq]
                  simp only [hop, if_neg xu, if_pos rfl, if_neg nkz, ite_true]; omega
              · by_cases kx : K x; · simp [MK, kx, hop, xu, xv]
                by_cases xz : x = z
                · subst x; dsimp only [MK, W]; rw [if_neg kx, if_pos rfl, hEM_eq, hq_eq, hEO_eq]
                  simp only [hop, if_neg xu, if_neg xv, if_neg kx, if_pos rfl, ite_true]
                by_cases hw : x = w₁ ∨ x = w₂; · simp [MK, kx, xz, hw, hop, xu, xv]
                simp [MK, kx, xz, hw, hop, xu, xv]
            exact hc.trans (can_of_step_6b (heq ▸ hop_step huv (by simp [MK, ku]; exact hu2)))
        have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
        exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
      -- Case 3: `u = q`, `u = z`, or `Out u` (`v ≠ w₃` and `v ≠ r`!)
      have hvw3 : v ≠ w₃ := fun e => hOut_nw3 u mu ku hur huw1 huw2 huw3 (e ▸ huv)
      have hw3_eq : hop B₁ u v w₃ = B₁ w₃ := by simp [hop, huw3.symm, hvw3.symm]
      by_cases uq : u = q
      · subst u
        have nKq : ¬ K q := fun k => (hsubK q k).2.2.2.2.2.1 rfl
        have nOq : ¬ Out q := fun o => o.2.2 (.inr (.inr (.inr (.inr (.inr rfl)))))
        have nvK : ¬ K v := fun kv => by
          rcases exK v q kv (G.symm huv) with kq | e | e | e
          · exact nKq kq
          · exact dq₁ e
          · exact dq₂ e
          · exact dqz e
        have hEK_eq : EK (hop B₁ q v) = EK B₁ := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg nKq, if_neg nvK] at hEK_s; omega
        have hq' : hop B₁ q v q = B₁ q - 2 := by simp [hop]
        rcases hpart v with mv | kv | ov | e | e | e | e | e | e
        · have hmv := hsubM v mv
          have nOv : ¬ Out v := fun o => o.1 mv
          have hEO_eq : EO (hop B₁ q v) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOq, if_neg nOv] at hEO_s; omega
          have hz_eq : hop B₁ q v z = B₁ z := by simp [hop, dqz.symm, hmv.2.2.2.2.1.symm]
          have hw1' : hop B₁ q v w₁ = B₁ w₁ := by simp [hop, dq₁.symm, hmv.2.1.symm]
          have hw2' : hop B₁ q v w₂ = B₁ w₂ := by simp [hop, dq₂.symm, hmv.2.2.1.symm]
          have hEM_q : EM (hop B₁ q v) + hop B₁ q v q ≤ EM B₁ + B₁ q := by
            dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_pos mv] at hEM_s; omega
          have hW_le : W (hop B₁ q v) ≤ W B₁ := by dsimp only [W]; rw [hz_eq, hEO_eq]; omega
          have hPsi' : Psi (hop B₁ q v) ≤ Psi B₁ := by dsimp only [Psi]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ q v)) := by
            have heq : MM (hop B₁ q v) = hop (MM B₁) q v := funext fun x => by
              by_cases xq : x = q
              · subst x; dsimp only [MM]; rw [if_neg mu, if_pos rfl, hEK_eq, hz_eq, hEO_eq]
                simp only [hop, if_pos rfl, if_neg mu, ite_true]; omega
              by_cases xv : x = v; · subst x; simp [MM, mv, hop, xq]
              by_cases mx : M x; · simp [MM, mx, hop, xq, xv]
              by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hop, xv]
              simp [MM, mx, xq, xw, hop, xv]
            exact hM_can.trans (can_of_step_6b (heq ▸ hop_step huv (by simp [MM, mu]; omega)))
          have hd' : Psi (hop B₁ q v) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ q v)) :=
            hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr (hc.less fun x => by
              by_cases kx : K x
              · simp [MK, kx, hop, show x ≠ q from fun e => nKq (e ▸ kx), show x ≠ v from fun e => nvK (e ▸ kx)]
              · by_cases xz : x = z; · subst x; simp [MK, kx]; exact hW_le
                by_cases hw : x = w₁ ∨ x = w₂; · rcases hw with rfl | rfl <;> simp [MK, kx, xz, hw1', hw2']
                simp [MK, kx, xz, hw])
          have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
        · exact absurd kv nvK
        · have hEM_eq : EM (hop B₁ q v) = EM B₁ := by dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_neg ov.1] at hEM_s; omega
          have hEO_le : EO (hop B₁ q v) ≤ EO B₁ + 2 := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOq, if_pos ov] at hEO_s; omega
          have hz_eq : hop B₁ q v z = B₁ z := by simp [hop, dqz.symm, show z ≠ v from fun e => ov.2.2 (e ▸ .inr (.inr (.inr (.inr (.inl rfl)))))]
          have hw1' : hop B₁ q v w₁ = B₁ w₁ := by simp [hop, dq₁.symm, show w₁ ≠ v from fun e => ov.2.2 (e ▸ .inr (.inl rfl))]
          have hw2' : hop B₁ q v w₂ = B₁ w₂ := by simp [hop, dq₂.symm, show w₂ ≠ v from fun e => ov.2.2 (e ▸ .inr (.inr (.inl rfl)))]
          have hW_le : W (hop B₁ q v) ≤ W B₁ := by dsimp only [W]; rw [hEM_eq, hq', hz_eq]; omega
          have hPsi' : Psi (hop B₁ q v) ≤ Psi B₁ := by dsimp only [Psi]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ q v)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.2, show x ≠ v from fun e => ov.1 (e ▸ mx)]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mu, if_pos rfl, ite_true, hq', hEK_eq, hz_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have hd' : Psi (hop B₁ q v) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ q v)) :=
            hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr (hc.less fun x => by
              by_cases kx : K x; · simp [MK, kx, hop, show x ≠ q from fun e => nKq (e ▸ kx), show x ≠ v from fun e => nvK (e ▸ kx)]
              by_cases xz : x = z; · subst x; simp [MK, kx]; exact hW_le
              by_cases hw : x = w₁ ∨ x = w₂; · rcases hw with rfl | rfl <;> simp [MK, kx, xz, hw1', hw2']
              simp [MK, kx, xz, hw])
          have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
        · exact absurd e.symm uv
        · -- `q → z`: `Psi` drops to `≤ 1`!
          rw [e] at hEM_s hEO_s hEK_eq hq' hw3_eq hr' ⊢
          have nMz : ¬ M z := fun m => (hsubM z m).2.2.2.2.1 rfl
          have nOz : ¬ Out z := fun o => o.2.2 (.inr (.inr (.inr (.inr (.inl rfl)))))
          have hEM_eq : EM (hop B₁ q z) = EM B₁ := by dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_neg nMz] at hEM_s; omega
          have hEO_eq : EO (hop B₁ q z) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOq, if_neg nOz] at hEO_s; omega
          have hz' : hop B₁ q z z = B₁ z + 1 := by simp [hop, dqz.symm]
          have hw1' : hop B₁ q z w₁ = B₁ w₁ := by simp [hop, dq₁.symm, dz₁.symm]
          have hw2' : hop B₁ q z w₂ = B₁ w₂ := by simp [hop, dq₂.symm, dz₂.symm]
          have hPsi_drop : Psi (hop B₁ q z) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ q z)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.2, (hsubM x mx).2.2.2.2.1]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz', hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ q z) (by omega) (.inl (by omega))
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
        · -- `q → w₁`: `Psi` drops to `≤ 1`!
          rw [e] at hEM_s hEO_s hEK_eq hq' hw3_eq hr' ⊢
          have nMw : ¬ M w₁ := fun m => (hsubM w₁ m).2.1 rfl
          have nOw : ¬ Out w₁ := fun o => o.2.2 (.inr (.inl rfl))
          have hEM_eq : EM (hop B₁ q w₁) = EM B₁ := by dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_neg nMw] at hEM_s; omega
          have hEO_eq : EO (hop B₁ q w₁) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOq, if_neg nOw] at hEO_s; omega
          have hz' : hop B₁ q w₁ z = B₁ z := by simp [hop, dqz.symm, dz₁]
          have hw1' : hop B₁ q w₁ w₁ = B₁ w₁ + 1 := by simp [hop, dq₁.symm]
          have hw2' : hop B₁ q w₁ w₂ = B₁ w₂ := by simp [hop, dq₂.symm, dw₁₂.symm]
          have hPsi_drop : Psi (hop B₁ q w₁) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ q w₁)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.2, (hsubM x mx).2.1]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz', hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ q w₁) (by omega) (.inl (by omega))
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
        · -- `q → w₂`: `Psi` drops to `≤ 1`!
          rw [e] at hEM_s hEO_s hEK_eq hq' hw3_eq hr' ⊢
          have nMw : ¬ M w₂ := fun m => (hsubM w₂ m).2.2.1 rfl
          have nOw : ¬ Out w₂ := fun o => o.2.2 (.inr (.inr (.inl rfl)))
          have hEM_eq : EM (hop B₁ q w₂) = EM B₁ := by dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_neg nMw] at hEM_s; omega
          have hEO_eq : EO (hop B₁ q w₂) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOq, if_neg nOw] at hEO_s; omega
          have hz' : hop B₁ q w₂ z = B₁ z := by simp [hop, dqz.symm, dz₂]
          have hw1' : hop B₁ q w₂ w₁ = B₁ w₁ := by simp [hop, dq₁.symm, dw₁₂]
          have hw2' : hop B₁ q w₂ w₂ = B₁ w₂ + 1 := by simp [hop, dq₂.symm]
          have hPsi_drop : Psi (hop B₁ q w₂) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ q w₂)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.2, (hsubM x mx).2.2.1]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz', hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ q w₂) (by omega) (.inl (by omega))
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
        · exact absurd e hvw3
        · exact absurd e hvr
      by_cases uz : u = z
      · subst u
        have nOz : ¬ Out z := fun o => o.2.2 (.inr (.inr (.inr (.inr (.inl rfl)))))
        have nvM : ¬ M v := fun mv => by
          rcases exM v z mv (G.symm huv) with mz | e | e
          · exact mu mz
          · exact dqz e.symm
          · exact dz₃ e
        have hEM_eq : EM (hop B₁ z v) = EM B₁ := by dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_neg nvM] at hEM_s; omega
        have hz' : hop B₁ z v z = B₁ z - 2 := by simp [hop]
        rcases hpart v with mv | kv | ov | e | e | e | e | e | e
        · exact absurd mv nvM
        · have hkv := hsubK v kv
          have nOv : ¬ Out v := fun o => o.2.1 kv
          have hEK_le : EK (hop B₁ z v) ≤ EK B₁ + 1 := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg ku, if_pos kv] at hEK_s; omega
          have hEO_eq : EO (hop B₁ z v) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOz, if_neg nOv] at hEO_s; omega
          have hq' : hop B₁ z v q = B₁ q := by simp [hop, dqz, hkv.2.2.2.2.2.1.symm]
          have hw1' : hop B₁ z v w₁ = B₁ w₁ := by simp [hop, dz₁.symm, hkv.2.1.symm]
          have hw2' : hop B₁ z v w₂ = B₁ w₂ := by simp [hop, dz₂.symm, hkv.2.2.1.symm]
          have hPsi_drop : Psi (hop B₁ z v) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ z v)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.1, show x ≠ v from fun e => nvM (e ▸ mx)]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hz', hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ z v) (by omega) (.inl (by omega))
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
        · have hEK_eq : EK (hop B₁ z v) = EK B₁ := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg ku, if_neg ov.2.1] at hEK_s; omega
          have hEO_le : EO (hop B₁ z v) ≤ EO B₁ + 2 := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOz, if_pos ov] at hEO_s; omega
          have hq' : hop B₁ z v q = B₁ q := by simp [hop, dqz, show q ≠ v from fun e => ov.2.2 (e ▸ .inr (.inr (.inr (.inr (.inr rfl)))))]
          have hw1' : hop B₁ z v w₁ = B₁ w₁ := by simp [hop, dz₁.symm, show w₁ ≠ v from fun e => ov.2.2 (e ▸ .inr (.inl rfl))]
          have hw2' : hop B₁ z v w₂ = B₁ w₂ := by simp [hop, dz₂.symm, show w₂ ≠ v from fun e => ov.2.2 (e ▸ .inr (.inr (.inl rfl)))]
          have hW_le : W (hop B₁ z v) ≤ W B₁ := by dsimp only [W]; rw [hEM_eq, hq', hz']; omega
          have hPsi' : Psi (hop B₁ z v) ≤ Psi B₁ := by dsimp only [Psi]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ z v)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.1, show x ≠ v from fun e => ov.1 (e ▸ mx)]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz']; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have hd' : Psi (hop B₁ z v) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ z v)) :=
            hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr (hc.less fun x => by
              by_cases kx : K x; · simp [MK, kx, hop, (hsubK x kx).2.2.2.2.1, show x ≠ v from fun e => ov.2.1 (e ▸ kx)]
              by_cases xz : x = z; · subst x; simp [MK, kx]; exact hW_le
              by_cases hw : x = w₁ ∨ x = w₂; · rcases hw with rfl | rfl <;> simp [MK, kx, xz, hw1', hw2']
              simp [MK, kx, xz, hw])
          have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
        · rw [e] at hEK_s hEO_s hEM_eq hz' hw3_eq hr' ⊢
          have nKq : ¬ K q := fun k => (hsubK q k).2.2.2.2.2.1 rfl
          have nOq : ¬ Out q := fun o => o.2.2 (.inr (.inr (.inr (.inr (.inr rfl)))))
          have hEK_eq : EK (hop B₁ z q) = EK B₁ := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg ku, if_neg nKq] at hEK_s; omega
          have hEO_eq : EO (hop B₁ z q) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOz, if_neg nOq] at hEO_s; omega
          have hq' : hop B₁ z q q = B₁ q + 1 := by simp [hop, dqz]
          have hw1' : hop B₁ z q w₁ = B₁ w₁ := by simp [hop, dz₁.symm, dq₁.symm]
          have hw2' : hop B₁ z q w₂ = B₁ w₂ := by simp [hop, dz₂.symm, dq₂.symm]
          have hW_le : W (hop B₁ z q) ≤ W B₁ := by dsimp only [W]; rw [hEM_eq, hq', hz', hEO_eq]; omega
          have hPsi' : Psi (hop B₁ z q) ≤ Psi B₁ := by dsimp only [Psi]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ z q)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.1, (hsubM x mx).2.2.2.2.2]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz', hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have hd' : Psi (hop B₁ z q) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ z q)) :=
            hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr (hc.less fun x => by
              by_cases kx : K x; · simp [MK, kx, hop, (hsubK x kx).2.2.2.2.1, (hsubK x kx).2.2.2.2.2.1]
              by_cases xz : x = z; · subst x; simp [MK, kx]; exact hW_le
              by_cases hw : x = w₁ ∨ x = w₂; · rcases hw with rfl | rfl <;> simp [MK, kx, xz, hw1', hw2']
              simp [MK, kx, xz, hw])
          have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
        · exact absurd e.symm uv
        · rw [e] at hEK_s hEO_s hEM_eq hz' hw3_eq hr' ⊢
          have nKw : ¬ K w₁ := fun k => (hsubK w₁ k).2.1 rfl
          have nOw : ¬ Out w₁ := fun o => o.2.2 (.inr (.inl rfl))
          have hEK_eq : EK (hop B₁ z w₁) = EK B₁ := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg ku, if_neg nKw] at hEK_s; omega
          have hEO_eq : EO (hop B₁ z w₁) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOz, if_neg nOw] at hEO_s; omega
          have hq' : hop B₁ z w₁ q = B₁ q := by simp [hop, dqz, dq₁]
          have hw1' : hop B₁ z w₁ w₁ = B₁ w₁ + 1 := by simp [hop, dz₁.symm]
          have hw2' : hop B₁ z w₁ w₂ = B₁ w₂ := by simp [hop, dz₂.symm, dw₁₂.symm]
          have hPsi_drop : Psi (hop B₁ z w₁) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ z w₁)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.1, (hsubM x mx).2.1]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz', hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ z w₁) (by omega) (.inl (by omega))
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
        · rw [e] at hEK_s hEO_s hEM_eq hz' hw3_eq hr' ⊢
          have nKw : ¬ K w₂ := fun k => (hsubK w₂ k).2.2.1 rfl
          have nOw : ¬ Out w₂ := fun o => o.2.2 (.inr (.inr (.inl rfl)))
          have hEK_eq : EK (hop B₁ z w₂) = EK B₁ := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg ku, if_neg nKw] at hEK_s; omega
          have hEO_eq : EO (hop B₁ z w₂) = EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_neg nOz, if_neg nOw] at hEO_s; omega
          have hq' : hop B₁ z w₂ q = B₁ q := by simp [hop, dqz, dq₂]
          have hw1' : hop B₁ z w₂ w₁ = B₁ w₁ := by simp [hop, dz₁.symm, dw₁₂]
          have hw2' : hop B₁ z w₂ w₂ = B₁ w₂ + 1 := by simp [hop, dz₂.symm]
          have hPsi_drop : Psi (hop B₁ z w₂) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
          have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ z w₂)) := hM_can.less fun x => by
            by_cases mx : M x; · simp [MM, mx, hop, (hsubM x mx).2.2.2.2.1, (hsubM x mx).2.2.1]
            by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz', hEO_eq]; omega
            by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
            simp [MM, mx, xq, xw]
          have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ z w₂) (by omega) (.inl (by omega))
          exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
        · exact absurd e hvw3
        · exact absurd e hvr
      -- Finally `Out u`!
      have ou : Out u := ⟨mu, ku, fun h => by rcases h with e | e | e | e | e | e <;> contradiction⟩
      have nvM : ¬ M v := fun mv => by
        rcases exM v u mv (G.symm huv) with m' | e | e
        · exact mu m'
        · exact uq e
        · exact huw3 e
      have nvK : ¬ K v := fun kv => by
        rcases exK v u kv (G.symm huv) with k' | e | e | e
        · exact ku k'
        · exact huw1 e
        · exact huw2 e
        · exact uz e
      have hEM_eq : EM (hop B₁ u v) = EM B₁ := by dsimp only [EM, fM] at hEM_s ⊢; simp only [if_neg mu, if_neg nvM] at hEM_s; omega
      have hEK_eq : EK (hop B₁ u v) = EK B₁ := by dsimp only [EK, fK] at hEK_s ⊢; simp only [if_neg ku, if_neg nvK] at hEK_s; omega
      rcases hpart v with mv | kv | ov | e | e | e | e | e | e
      · exact absurd mv nvM
      · exact absurd kv nvK
      · have hEO_le : EO (hop B₁ u v) ≤ EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_pos ou, if_pos ov] at hEO_s; omega
        have hq' : hop B₁ u v q = B₁ q := by simp [hop, Ne.symm uq, show q ≠ v from fun e => ov.2.2 (e ▸ .inr (.inr (.inr (.inr (.inr rfl)))))]
        have hz' : hop B₁ u v z = B₁ z := by simp [hop, Ne.symm uz, show z ≠ v from fun e => ov.2.2 (e ▸ .inr (.inr (.inr (.inr (.inl rfl)))))]
        have hw1' : hop B₁ u v w₁ = B₁ w₁ := by simp [hop, huw1.symm, show w₁ ≠ v from fun e => ov.2.2 (e ▸ .inr (.inl rfl))]
        have hw2' : hop B₁ u v w₂ = B₁ w₂ := by simp [hop, huw2.symm, show w₂ ≠ v from fun e => ov.2.2 (e ▸ .inr (.inr (.inl rfl)))]
        have hW_le : W (hop B₁ u v) ≤ W B₁ := by dsimp only [W]; rw [hEM_eq, hq', hz']; omega
        have hPsi' : Psi (hop B₁ u v) ≤ Psi B₁ := by dsimp only [Psi]; omega
        have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ u v)) := hM_can.less fun x => by
          by_cases mx : M x; · simp [MM, mx, hop, show x ≠ u from fun e => mu (e ▸ mx), show x ≠ v from fun e => ov.1 (e ▸ mx)]
          by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz']; omega
          by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
          simp [MM, mx, xq, xw]
        have hd' : Psi (hop B₁ u v) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ u v)) :=
          hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr (hc.less fun x => by
            by_cases kx : K x; · simp [MK, kx, hop, show x ≠ u from fun e => ku (e ▸ kx), show x ≠ v from fun e => ov.2.1 (e ▸ kx)]
            by_cases xz : x = z; · subst x; simp [MK, kx]; exact hW_le
            by_cases hw : x = w₁ ∨ x = w₂; · rcases hw with rfl | rfl <;> simp [MK, kx, xz, hw1', hw2']
            simp [MK, kx, xz, hw])
        have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
        exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
      · rw [e] at hEO_s hEM_eq hEK_eq hw3_eq hr' ⊢
        have nOq : ¬ Out q := fun o => o.2.2 (.inr (.inr (.inr (.inr (.inr rfl)))))
        have hEO_d : EO (hop B₁ u q) + 2 ≤ EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_pos ou, if_neg nOq] at hEO_s; omega
        have hq' : hop B₁ u q q = B₁ q + 1 := by simp [hop, Ne.symm uq]
        have hz' : hop B₁ u q z = B₁ z := by simp [hop, Ne.symm uz, dqz.symm]
        have hw1' : hop B₁ u q w₁ = B₁ w₁ := by simp [hop, huw1.symm, dq₁.symm]
        have hw2' : hop B₁ u q w₂ = B₁ w₂ := by simp [hop, huw2.symm, dq₂.symm]
        have hW_le : W (hop B₁ u q) ≤ W B₁ := by dsimp only [W]; rw [hEM_eq, hq', hz']; omega
        have hPsi' : Psi (hop B₁ u q) ≤ Psi B₁ := by dsimp only [Psi]; omega
        have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ u q)) := hM_can.less fun x => by
          by_cases mx : M x; · simp [MM, mx, hop, show x ≠ u from fun e => mu (e ▸ mx), (hsubM x mx).2.2.2.2.2]
          by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz']; omega
          by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
          simp [MM, mx, xq, xw]
        have hd' : Psi (hop B₁ u q) ≤ 1 ∨ Can G (onSet K ⊞ P) (MK (hop B₁ u q)) :=
          hK_disj.elim (fun h => .inl (by omega)) fun hc => .inr (hc.less fun x => by
            by_cases kx : K x; · simp [MK, kx, hop, show x ≠ u from fun e => ku (e ▸ kx), (hsubK x kx).2.2.2.2.2.1]
            by_cases xz : x = z; · subst x; simp [MK, kx]; exact hW_le
            by_cases hw : x = w₁ ∨ x = w₂; · rcases hw with rfl | rfl <;> simp [MK, kx, xz, hw1', hw2']
            simp [MK, kx, xz, hw])
        have ⟨hb1, hb2⟩ := bw12_of_disj (by omega) hd'
        exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, hd', hM_can'⟩
      · rw [e] at hEO_s hEM_eq hEK_eq hw3_eq hr' ⊢
        have nOz : ¬ Out z := fun o => o.2.2 (.inr (.inr (.inr (.inr (.inl rfl)))))
        have hEO_d : EO (hop B₁ u z) + 2 ≤ EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_pos ou, if_neg nOz] at hEO_s; omega
        have hq' : hop B₁ u z q = B₁ q := by simp [hop, Ne.symm uq, dqz]
        have hz' : hop B₁ u z z = B₁ z + 1 := by simp [hop, Ne.symm uz]
        have hw1' : hop B₁ u z w₁ = B₁ w₁ := by simp [hop, huw1.symm, dz₁.symm]
        have hw2' : hop B₁ u z w₂ = B₁ w₂ := by simp [hop, huw2.symm, dz₂.symm]
        have hPsi_drop : Psi (hop B₁ u z) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
        have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ u z)) := hM_can.less fun x => by
          by_cases mx : M x; · simp [MM, mx, hop, show x ≠ u from fun e => mu (e ▸ mx), (hsubM x mx).2.2.2.2.1]
          by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz']; omega
          by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
          simp [MM, mx, xq, xw]
        have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ u z) (by omega) (.inl (by omega))
        exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
      · rw [e] at hEO_s hEM_eq hEK_eq hw3_eq hr' ⊢
        have nOw : ¬ Out w₁ := fun o => o.2.2 (.inr (.inl rfl))
        have hEO_d : EO (hop B₁ u w₁) + 2 ≤ EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_pos ou, if_neg nOw] at hEO_s; omega
        have hq' : hop B₁ u w₁ q = B₁ q := by simp [hop, Ne.symm uq, dq₁]
        have hz' : hop B₁ u w₁ z = B₁ z := by simp [hop, Ne.symm uz, dz₁]
        have hw1' : hop B₁ u w₁ w₁ = B₁ w₁ + 1 := by simp [hop, huw1.symm]
        have hw2' : hop B₁ u w₁ w₂ = B₁ w₂ := by simp [hop, huw2.symm, dw₁₂.symm]
        have hPsi_drop : Psi (hop B₁ u w₁) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
        have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ u w₁)) := hM_can.less fun x => by
          by_cases mx : M x; · simp [MM, mx, hop, show x ≠ u from fun e => mu (e ▸ mx), (hsubM x mx).2.1]
          by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz']; omega
          by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
          simp [MM, mx, xq, xw]
        have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ u w₁) (by omega) (.inl (by omega))
        exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
      · rw [e] at hEO_s hEM_eq hEK_eq hw3_eq hr' ⊢
        have nOw : ¬ Out w₂ := fun o => o.2.2 (.inr (.inr (.inl rfl)))
        have hEO_d : EO (hop B₁ u w₂) + 2 ≤ EO B₁ := by dsimp only [EO, fO] at hEO_s ⊢; simp only [if_pos ou, if_neg nOw] at hEO_s; omega
        have hq' : hop B₁ u w₂ q = B₁ q := by simp [hop, Ne.symm uq, dq₂]
        have hz' : hop B₁ u w₂ z = B₁ z := by simp [hop, Ne.symm uz, dz₂]
        have hw1' : hop B₁ u w₂ w₁ = B₁ w₁ := by simp [hop, huw1.symm, dw₁₂]
        have hw2' : hop B₁ u w₂ w₂ = B₁ w₂ + 1 := by simp [hop, huw2.symm]
        have hPsi_drop : Psi (hop B₁ u w₂) + 1 ≤ Psi B₁ := by dsimp only [Psi, W]; omega
        have hM_can' : Can G (onSet M ⊞ single a 2 ⊞ single q 1) (MM (hop B₁ u w₂)) := hM_can.less fun x => by
          by_cases mx : M x; · simp [MM, mx, hop, show x ≠ u from fun e => mu (e ▸ mx), (hsubM x mx).2.2.1]
          by_cases xq : x = q; · subst x; simp only [MM, if_neg mx, if_pos rfl, ite_true, hq', hEK_eq, hz']; omega
          by_cases xw : x = w₃; · subst x; simp [MM, mx, xq, hw3_eq]
          simp [MM, mx, xq, xw]
        have ⟨hb1, hb2⟩ := bw12_of_disj (E := hop B₁ u w₂) (by omega) (.inl (by omega))
        exact ⟨hr', hb1, hb2, bw3_of_can hM_can', by omega, .inl (by omega), hM_can'⟩
      · exact absurd e hvw3
      · exact absurd e hvr
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1; omega

/-! ### Reduction 3 (`z_three_comps_contradiction`) — Finite-`Zone` Linear Proof -/

private inductive Z3 where
  | r | w1 | w2 | w3 | z | h1 | h3 | R1 | B1n | B1f | R3 | OutO
  deriving DecidableEq

private def Z3.adj : Z3 → Z3 → Bool
  | .R1, .R1 | .R1, .h1 | .R1, .z => true
  | .B1n, .B1n | .B1n, .h1 | .B1n, .w1 => true
  | .B1f, .B1f | .B1f, .h1 | .B1f, .z => true
  | .h1, .R1 | .h1, .B1n | .h1, .B1f | .h1, .w1 | .h1, .z => true
  | .R3, .R3 | .R3, .h3 | .R3, .z => true
  | .h3, .R3 | .h3, .OutO | .h3, .w3 | .h3, .z => true
  | .OutO, .OutO | .OutO, .h3 | .OutO, .z | .OutO, .w2 | .OutO, .w3 => true
  | .z, .R1 | .z, .B1f | .z, .h1 | .z, .R3 | .z, .h3 | .z, .OutO | .z, .w2 | .z, .w3 => true
  | _, _ => false

private def Z3.wt2 : Z3 → Nat → Nat
  | .R1, n | .B1n, n | .B1f, n | .h1, n | .R3, n => n / 2
  | .z, n | .h3, n => n
  | .OutO, n => 2 * (n - 1)
  | .w2, n => 2 * n
  | _, _ => 0

private def Z3.wt3 : Z3 → Nat → Nat
  | .R1, n | .B1n, n | .B1f, n | .h1, n | .R3, n => n / 2
  | .z, n | .h3, n => n
  | .OutO, n => 2 * (n - 1)
  | .w3, n => 2 * n
  | _, _ => 0

private def Z3.wtL : Z3 → Nat → Nat
  | .R1, n => n / 2
  | .h1, n => n
  | .B1n, n => 2 * (n - 1)
  | .w1, n => 2 * n
  | _, _ => 0

private def Z3.wtR : Z3 → Nat → Nat
  | .R3, n => n / 2
  | .z, n | .h3, n => n
  | .OutO, n | .B1f, n => 2 * (n - 1)
  | _, _ => 0

private theorem Z3.step_ok (a b : Z3) (hab : Z3.adj a b = true) (n m : Nat) (hn : 2 ≤ n) :
    b ≠ .r ∧
    Z3.wt2 a (n - 2) + Z3.wt2 b (m + 1) ≤ Z3.wt2 a n + Z3.wt2 b m ∧
    Z3.wt3 a (n - 2) + Z3.wt3 b (m + 1) ≤ Z3.wt3 a n + Z3.wt3 b m ∧
    (Z3.wtL a (n - 2) + Z3.wtR a (n - 2)) + (Z3.wtL b (m + 1) + Z3.wtR b (m + 1)) ≤
      (Z3.wtL a n + Z3.wtR a n) + (Z3.wtL b m + Z3.wtR b m) ∧
    (Z3.wtL a (n - 2) + Z3.wtL b (m + 1) ≤ Z3.wtL a n + Z3.wtL b m ∨
     (Z3.wtL a (n - 2) + Z3.wtR a (n - 2)) + (Z3.wtL b (m + 1) + Z3.wtR b (m + 1)) + 1 ≤
       (Z3.wtL a n + Z3.wtR a n) + (Z3.wtL b m + Z3.wtR b m)) := by
  cases a <;> cases b <;> simp [Z3.adj] at hab
  all_goals dsimp [Z3.wt2, Z3.wt3, Z3.wtL, Z3.wtR]
  all_goals refine ⟨by decide, by omega, by omega, by omega, ?_⟩
  all_goals (first | exact .inl (by omega) | exact .inr (by omega))

/-- **Reduction 3 (`z_three_comps_contradiction`):**
    Pure linear 6-zero (`r, w₁, w₂, w₃, z, h₃`) contradiction! Needs ONLY `Out_other ∪ {z} ∪ B₁_free ≁ w₁, r`
    (`Out_other ∪ {z}` is allowed to touch BOTH `w₂` and `w₃`!). Zero `Can` simulations! -/
theorem z_three_comps_contradiction (up : UpN G r)
    {w₁ w₂ w₃ z h₁ h₃ a₃ : V} {R₁ B₁n B₁f R₃ OutO : V → Prop} {P₁ : Board V}
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (zr : z ≠ r) (h3r : h₃ ≠ r) (h1r : h₁ ≠ r)
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dz₁ : z ≠ w₁) (dh31 : h₃ ≠ w₁) (dh11 : h₁ ≠ w₁)
    (dw₂₃ : w₂ ≠ w₃) (dz₂ : z ≠ w₂) (dh32 : h₃ ≠ w₂) (dh12 : h₁ ≠ w₂)
    (dz₃ : z ≠ w₃) (dh33 : h₃ ≠ w₃) (dh13 : h₁ ≠ w₃)
    (dh3z : h₃ ≠ z) (dh1z : h₁ ≠ z) (dh13' : h₁ ≠ h₃)
    (hpart : ∀ v, v ≠ r → v ≠ w₁ → v ≠ w₂ → v ≠ w₃ → v ≠ z → v ≠ h₁ → v ≠ h₃ →
      R₁ v ∨ B₁n v ∨ B₁f v ∨ R₃ v ∨ OutO v)
    (hdisj : ∀ v, (R₁ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ h₁ ∧ v ≠ h₃ ∧ ¬ B₁n v ∧ ¬ B₁f v ∧ ¬ R₃ v ∧ ¬ OutO v) ∧
      (B₁n v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ h₁ ∧ v ≠ h₃ ∧ ¬ B₁f v ∧ ¬ R₃ v ∧ ¬ OutO v) ∧
      (B₁f v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ h₁ ∧ v ≠ h₃ ∧ ¬ R₃ v ∧ ¬ OutO v) ∧
      (R₃ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ h₁ ∧ v ≠ h₃ ∧ ¬ OutO v) ∧
      (OutO v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ h₁ ∧ v ≠ h₃))
    (ha3 : R₃ a₃)
    (hP1_supp : ∀ v, 1 ≤ P₁ v → R₁ v) (hP1_four : mass G P₁ = 4) (hP1_ev : ∀ v, P₁ v % 2 = 0)
    (exR1 : ∀ u v, R₁ u → G.adj u v → R₁ v ∨ v = h₁ ∨ v = z)
    (exB1n : ∀ u v, B₁n u → G.adj u v → B₁n v ∨ v = h₁ ∨ v = w₁)
    (exB1f : ∀ u v, B₁f u → G.adj u v → B₁f v ∨ v = h₁ ∨ v = z)
    (exh1 : ∀ v, G.adj h₁ v → R₁ v ∨ B₁n v ∨ B₁f v ∨ v = w₁ ∨ v = z)
    (exR3 : ∀ u v, R₃ u → G.adj u v → R₃ v ∨ v = h₃ ∨ v = z)
    (exh3 : ∀ v, G.adj h₃ v → R₃ v ∨ OutO v ∨ v = w₃ ∨ v = z)
    (exOut : ∀ u v, OutO u → G.adj u v → OutO v ∨ v = h₃ ∨ v = z ∨ v = w₂ ∨ v = w₃)
    (hz_nr : ¬ G.adj z r) (hz_nw1 : ¬ G.adj z w₁) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = z ∨ v = h₃
  let L : Board V := fun v => (if Zero v then 0 else 1) + P₁ v + single a₃ 2 v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 6 := sites_six_6b wr₁.symm wr₂.symm wr₃.symm zr.symm h3r.symm
      dw₁₂ dw₁₃ dz₁.symm dh31.symm dw₂₃ dz₂.symm dh32.symm dz₃.symm dh33.symm dh3z.symm
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6b
    unfold mass at hP1_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₁ v + single a₃ 2 v) = G.order
    rw [total_add, total_add]
    have ma : total G.verts (single a₃ 2) = 2 := mass_single (G := G) a₃ 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let zone : V → Z3 := fun v =>
    if v = r then .r else if v = w₁ then .w1 else if v = w₂ then .w2 else if v = w₃ then .w3
    else if v = z then .z else if v = h₁ then .h1 else if v = h₃ then .h3
    else if R₁ v then .R1 else if B₁n v then .B1n else if B₁f v then .B1f
    else if R₃ v then .R3 else .OutO
  have hz_r : zone r = .r := by simp [zone]
  have hz_w1 : zone w₁ = .w1 := by simp [zone, wr₁]
  have hz_w2 : zone w₂ = .w2 := by simp [zone, wr₂, dw₁₂.symm]
  have hz_w3 : zone w₃ = .w3 := by simp [zone, wr₃, dw₁₃.symm, dw₂₃.symm]
  have hz_z : zone z = .z := by simp [zone, zr, dz₁, dz₂, dz₃]
  have hz_h1 : zone h₁ = .h1 := by simp [zone, h1r, dh11, dh12, dh13, dh1z]
  have hz_h3 : zone h₃ = .h3 := by simp [zone, h3r, dh31, dh32, dh33, dh3z, dh13'.symm]
  have hz_R1 : ∀ v, R₁ v → zone v = .R1 := fun v h => by have d := (hdisj v).1 h; simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, h]
  have hz_B1n : ∀ v, B₁n v → zone v = .B1n := fun v h => by
    have d := (hdisj v).2.1 h
    have nr1 : ¬ R₁ v := fun r1 => ((hdisj v).1 r1).2.2.2.2.2.2.2.1 h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, nr1, h]
  have hz_B1f : ∀ v, B₁f v → zone v = .B1f := fun v h => by
    have d := (hdisj v).2.2.1 h
    have nr1 : ¬ R₁ v := fun r1 => ((hdisj v).1 r1).2.2.2.2.2.2.2.2.1 h
    have nb1 : ¬ B₁n v := fun b1 => ((hdisj v).2.1 b1).2.2.2.2.2.2.2.1 h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, nr1, nb1, h]
  have hz_R3 : ∀ v, R₃ v → zone v = .R3 := fun v h => by
    have d := (hdisj v).2.2.2.1 h
    have nr1 : ¬ R₁ v := fun r1 => ((hdisj v).1 r1).2.2.2.2.2.2.2.2.2.1 h
    have nb1 : ¬ B₁n v := fun b1 => ((hdisj v).2.1 b1).2.2.2.2.2.2.2.2.1 h
    have nb2 : ¬ B₁f v := fun b2 => ((hdisj v).2.2.1 b2).2.2.2.2.2.2.2.1 h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, nr1, nb1, nb2, h]
  have hz_OutO : ∀ v, OutO v → zone v = .OutO := fun v h => by
    have d := (hdisj v).2.2.2.2 h
    have nr1 : ¬ R₁ v := fun r1 => ((hdisj v).1 r1).2.2.2.2.2.2.2.2.2.2 h
    have nb1 : ¬ B₁n v := fun b1 => ((hdisj v).2.1 b1).2.2.2.2.2.2.2.2.2 h
    have nb2 : ¬ B₁f v := fun b2 => ((hdisj v).2.2.1 b2).2.2.2.2.2.2.2.2 h
    have nr3 : ¬ R₃ v := fun r3 => ((hdisj v).2.2.2.1 r3).2.2.2.2.2.2.2 h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2, nr1, nb1, nb2, nr3]
  have hzone_adj : ∀ u v, G.adj u v → zone u ≠ .r → zone u ≠ .w1 → zone u ≠ .w2 → zone u ≠ .w3 →
      Z3.adj (zone u) (zone v) = true := by
    intro u v uv nr nw1 nw2 nw3
    have hur : u ≠ r := fun e => nr (e ▸ hz_r)
    have hu1 : u ≠ w₁ := fun e => nw1 (e ▸ hz_w1)
    have hu2 : u ≠ w₂ := fun e => nw2 (e ▸ hz_w2)
    have hu3 : u ≠ w₃ := fun e => nw3 (e ▸ hz_w3)
    by_cases uz : u = z
    · subst u; rw [hz_z]
      have hvr : v ≠ r := fun e => hz_nr (e ▸ uv)
      have hv1 : v ≠ w₁ := fun e => hz_nw1 (e ▸ uv)
      have hvz : v ≠ z := fun e => G.irrefl _ (e ▸ uv)
      by_cases e2 : v = w₂; · subst v; rw [hz_w2]; rfl
      by_cases e3 : v = w₃; · subst v; rw [hz_w3]; rfl
      by_cases eh1 : v = h₁; · subst v; rw [hz_h1]; rfl
      by_cases eh3 : v = h₃; · subst v; rw [hz_h3]; rfl
      rcases hpart v hvr hv1 e2 e3 hvz eh1 eh3 with h | h | h | h | h
      · rw [hz_R1 v h]; rfl
      · exfalso
        rcases exB1n v z h (G.symm uv) with b1 | e | e
        · exact ((hdisj z).2.1 b1).2.2.2.2.1 rfl
        · exact dh1z e.symm
        · exact dz₁ e
      · rw [hz_B1f v h]; rfl
      · rw [hz_R3 v h]; rfl
      · rw [hz_OutO v h]; rfl
    by_cases uh1 : u = h₁
    · subst u; rw [hz_h1]
      rcases exh1 v uv with h | h | h | rfl | rfl
      · rw [hz_R1 v h]; rfl
      · rw [hz_B1n v h]; rfl
      · rw [hz_B1f v h]; rfl
      · rw [hz_w1]; rfl
      · rw [hz_z]; rfl
    by_cases uh3 : u = h₃
    · subst u; rw [hz_h3]
      rcases exh3 v uv with h | h | rfl | rfl
      · rw [hz_R3 v h]; rfl
      · rw [hz_OutO v h]; rfl
      · rw [hz_w3]; rfl
      · rw [hz_z]; rfl
    rcases hpart u hur hu1 hu2 hu3 uz uh1 uh3 with h | h | h | h | h
    · rw [hz_R1 u h]; rcases exR1 u v h uv with hv | rfl | rfl
      · rw [hz_R1 v hv]; rfl
      · rw [hz_h1]; rfl
      · rw [hz_z]; rfl
    · rw [hz_B1n u h]; rcases exB1n u v h uv with hv | rfl | rfl
      · rw [hz_B1n v hv]; rfl
      · rw [hz_h1]; rfl
      · rw [hz_w1]; rfl
    · rw [hz_B1f u h]; rcases exB1f u v h uv with hv | rfl | rfl
      · rw [hz_B1f v hv]; rfl
      · rw [hz_h1]; rfl
      · rw [hz_z]; rfl
    · rw [hz_R3 u h]; rcases exR3 u v h uv with hv | rfl | rfl
      · rw [hz_R3 v hv]; rfl
      · rw [hz_h3]; rfl
      · rw [hz_z]; rfl
    · rw [hz_OutO u h]; rcases exOut u v h uv with hv | rfl | rfl | rfl | rfl
      · rw [hz_OutO v hv]; rfl
      · rw [hz_h3]; rfl
      · rw [hz_z]; rfl
      · rw [hz_w2]; rfl
      · rw [hz_w3]; rfl
  let P2 : Board V → Nat := fun B => total G.verts (fun x => Z3.wt2 (zone x) (B x))
  let P3 : Board V → Nat := fun B => total G.verts (fun x => Z3.wt3 (zone x) (B x))
  let PL : Board V → Nat := fun B => total G.verts (fun x => Z3.wtL (zone x) (B x))
  let PR : Board V → Nat := fun B => total G.verts (fun x => Z3.wtR (zone x) (B x))
  have hinv : ∀ B, Reach G L B → B r = 0 ∧ P2 B ≤ 3 ∧ P3 B ≤ 3 ∧ PL B ≤ 3 ∧ PL B + PR B ≤ 4 := by
    intro B hr
    induction hr with
    | refl =>
      have hnz : ∀ x, R₁ x → ¬ Zero x := fun x h hz => by have d := (hdisj x).1 h; rcases hz with e | e | e | e | e | e <;> simp_all
      have hnz3 : ¬ Zero a₃ := fun hz => by have d := (hdisj a₃).2.2.2.1 ha3; rcases hz with e | e | e | e | e | e <;> simp_all
      have hnz1 : ¬ Zero h₁ := fun hz => by rcases hz with e | e | e | e | e | e <;> simp_all
      have ha3_nR1 : ¬ R₁ a₃ := fun r1 => ((hdisj a₃).1 r1).2.2.2.2.2.2.2.2.2.1 ha3
      have hLz : ∀ x, Zero x → L x = 0 := fun x hx => by
        have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz x (hP1_supp x (by omega)) hx
        have xa : x ≠ a₃ := fun e => hnz3 (e ▸ hx)
        simp [L, hx, hp, single, xa]
      have hP1_half : total G.verts (fun x => P₁ x / 2) = 2 := half_four_6b hP1_four hP1_ev
      have hnz_zone : ∀ x, ¬ Zero x → zone x ≠ .r ∧ zone x ≠ .w1 ∧ zone x ≠ .w2 ∧ zone x ≠ .w3 ∧ zone x ≠ .z ∧ zone x ≠ .h3 := fun x nx => by
        have nr : x ≠ r := fun e => nx (.inl e); have n1 : x ≠ w₁ := fun e => nx (.inr (.inl e))
        have n2 : x ≠ w₂ := fun e => nx (.inr (.inr (.inl e))); have n3 : x ≠ w₃ := fun e => nx (.inr (.inr (.inr (.inl e))))
        have nz : x ≠ z := fun e => nx (.inr (.inr (.inr (.inr (.inl e))))); have nh3 : x ≠ h₃ := fun e => nx (.inr (.inr (.inr (.inr (.inr e)))))
        by_cases e1 : x = h₁; · subst x; rw [hz_h1]; decide
        rcases hpart x nr n1 n2 n3 nz e1 nh3 with h | h | h | h | h
        · rw [hz_R1 x h]; decide
        · rw [hz_B1n x h]; decide
        · rw [hz_B1f x h]; decide
        · rw [hz_R3 x h]; decide
        · rw [hz_OutO x h]; decide
      have hP20 : P2 L = 3 := by
        have h : P2 L = total G.verts (fun x => P₁ x / 2 + if x = a₃ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz x (hP1_supp x (by omega)) zx
              have xa : x ≠ a₃ := fun e => hnz3 (e ▸ zx)
              have lx := hLz x zx
              rw [lx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_h3, Z3.wt2, hp, xa]
            · by_cases r1 : R₁ x
              · have xa : x ≠ a₃ := fun e => ha3_nR1 (e ▸ r1)
                have ev := hP1_ev x
                rw [hz_R1 x r1]; simp [Z3.wt2, L, zx, single, xa]; omega
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xa : x = a₃
                · subst x; rw [hz_R3 a₃ ha3]; simp [Z3.wt2, L, zx, hp, single]
                · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                  have hz := hnz_zone x zx; rw [lx]
                  cases he : zone x <;> simp [Z3.wt2, hp, xa]
                  · exact absurd he hz.2.2.1
                  · exact absurd he hz.2.2.2.2.1
                  · exact absurd he hz.2.2.2.2.2
        rw [h, total_add, hP1_half, total_ite_eq G.nodup (G.complete a₃)]
      have hP30 : P3 L = 3 := by
        have h : P3 L = total G.verts (fun x => P₁ x / 2 + if x = a₃ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz x (hP1_supp x (by omega)) zx
              have xa : x ≠ a₃ := fun e => hnz3 (e ▸ zx)
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_h3, Z3.wt3, hp, xa]
            · by_cases r1 : R₁ x
              · have xa : x ≠ a₃ := fun e => ha3_nR1 (e ▸ r1)
                have ev := hP1_ev x
                rw [hz_R1 x r1]; simp [Z3.wt3, L, zx, single, xa]; omega
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xa : x = a₃
                · subst x; rw [hz_R3 a₃ ha3]; simp [Z3.wt3, L, zx, hp, single]
                · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                  have hz := hnz_zone x zx; rw [lx]
                  cases he : zone x <;> simp [Z3.wt3, hp, xa]
                  · exact absurd he hz.2.2.2.1
                  · exact absurd he hz.2.2.2.2.1
                  · exact absurd he hz.2.2.2.2.2
        rw [h, total_add, hP1_half, total_ite_eq G.nodup (G.complete a₃)]
      have hPL0 : PL L = 3 := by
        have h : PL L = total G.verts (fun x => P₁ x / 2 + if x = h₁ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz x (hP1_supp x (by omega)) zx
              have xh : x ≠ h₁ := fun e => hnz1 (e ▸ zx)
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_h3, Z3.wtL, hp, xh]
            · by_cases r1 : R₁ x
              · have xh : x ≠ h₁ := ((hdisj x).1 r1).2.2.2.2.2.1
                have xa : x ≠ a₃ := fun e => ha3_nR1 (e ▸ r1)
                have ev := hP1_ev x
                rw [hz_R1 x r1]; simp [Z3.wtL, L, zx, single, xa, xh]; omega
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xh : x = h₁
                · subst x; have xa : h₁ ≠ a₃ := fun e => ((hdisj a₃).2.2.2.1 ha3).2.2.2.2.2.1 e.symm
                  rw [hz_h1]; simp [Z3.wtL, L, zx, hp, single, xa]
                · by_cases xa : x = a₃
                  · subst x; rw [hz_R3 a₃ ha3]; simp [Z3.wtL, hp, xh]
                  · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                    have hz := hnz_zone x zx
                    have hznh1 : zone x ≠ .h1 := fun e => by
                      have xnr : x ≠ r := fun h => zx (.inl h)
                      have xn1 : x ≠ w₁ := fun h => zx (.inr (.inl h))
                      have xn2 : x ≠ w₂ := fun h => zx (.inr (.inr (.inl h)))
                      have xn3 : x ≠ w₃ := fun h => zx (.inr (.inr (.inr (.inl h))))
                      have xnz : x ≠ z := fun h => zx (.inr (.inr (.inr (.inr (.inl h)))))
                      have xnh3 : x ≠ h₃ := fun h => zx (.inr (.inr (.inr (.inr (.inr h)))))
                      rcases hpart x xnr xn1 xn2 xn3 xnz xh xnh3 with h | h | h | h | h
                      · exact r1 h
                      · rw [hz_B1n x h] at e; cases e
                      · rw [hz_B1f x h] at e; cases e
                      · rw [hz_R3 x h] at e; cases e
                      · rw [hz_OutO x h] at e; cases e
                    rw [lx]; cases he : zone x <;> simp [Z3.wtL, hp, xh]
                    · exact absurd he hz.2.1
                    · exact absurd he hznh1
        rw [h, total_add, hP1_half, total_ite_eq G.nodup (G.complete h₁)]
      have hPR0 : PR L = 1 := by
        have h : PR L = total G.verts (fun x => if x = a₃ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have xa : x ≠ a₃ := fun e => hnz3 (e ▸ zx)
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_h3, Z3.wtR, xa]
            · by_cases r1 : R₁ x
              · have xa : x ≠ a₃ := fun e => ha3_nR1 (e ▸ r1)
                rw [hz_R1 x r1]; simp [Z3.wtR, xa]
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xa : x = a₃
                · subst x; rw [hz_R3 a₃ ha3]; simp [Z3.wtR, L, zx, hp, single]
                · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                  rw [lx]
                  have xnz : x ≠ z := fun h => zx (.inr (.inr (.inr (.inr (.inl h)))))
                  have xnh3 : x ≠ h₃ := fun h => zx (.inr (.inr (.inr (.inr (.inr h)))))
                  have hzne : zone x ≠ .z ∧ zone x ≠ .h3 := by
                    by_cases xh : x = h₁
                    · subst x; rw [hz_h1]; decide
                    · have xnr : x ≠ r := fun h => zx (.inl h)
                      have xn1 : x ≠ w₁ := fun h => zx (.inr (.inl h))
                      have xn2 : x ≠ w₂ := fun h => zx (.inr (.inr (.inl h)))
                      have xn3 : x ≠ w₃ := fun h => zx (.inr (.inr (.inr (.inl h))))
                      rcases hpart x xnr xn1 xn2 xn3 xnz xh xnh3 with h | h | h | h | h
                      · exact absurd h r1
                      · rw [hz_B1n x h]; decide
                      · rw [hz_B1f x h]; decide
                      · rw [hz_R3 x h]; decide
                      · rw [hz_OutO x h]; decide
                  cases he : zone x <;> simp [Z3.wtR, xa]
                  · exact absurd he hzne.1
                  · exact absurd he hzne.2
        rw [h, total_ite_eq G.nodup (G.complete a₃)]
      exact ⟨hLz r (.inl rfl), by omega, by omega, by omega, by omega⟩
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨hr0, hP2, hP3, hPL, hPLR⟩ := ih
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6b hst
      have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
      have hunr : zone u ≠ .r := fun e => by
        have h1 : u = r := Classical.byContradiction fun ne => by
          by_cases e1 : u = w₁; · rw [e1, hz_w1] at e; cases e
          by_cases e2 : u = w₂; · rw [e2, hz_w2] at e; cases e
          by_cases e3 : u = w₃; · rw [e3, hz_w3] at e; cases e
          by_cases ez : u = z; · rw [ez, hz_z] at e; cases e
          by_cases eh1 : u = h₁; · rw [eh1, hz_h1] at e; cases e
          by_cases eh3 : u = h₃; · rw [eh3, hz_h3] at e; cases e
          rcases hpart u ne e1 e2 e3 ez eh1 eh3 with h | h | h | h | h
          · rw [hz_R1 u h] at e; cases e
          · rw [hz_B1n u h] at e; cases e
          · rw [hz_B1f u h] at e; cases e
          · rw [hz_R3 u h] at e; cases e
          · rw [hz_OutO u h] at e; cases e
        rw [h1] at hu2; omega
      have hun1 : zone u ≠ .w1 := fun e => by
        have hle := zone_single_le (G := G) zone Z3.wtL B₁ u; rw [e] at hle; change 2 * B₁ u ≤ PL B₁ at hle; omega
      have hun2 : zone u ≠ .w2 := fun e => by
        have hle := zone_single_le (G := G) zone Z3.wt2 B₁ u; rw [e] at hle; change 2 * B₁ u ≤ P2 B₁ at hle; omega
      have hun3 : zone u ≠ .w3 := fun e => by
        have hle := zone_single_le (G := G) zone Z3.wt3 B₁ u; rw [e] at hle; change 2 * B₁ u ≤ P3 B₁ at hle; omega
      have hadj := hzone_adj u v huv hunr hun1 hun2 hun3
      obtain ⟨hvnr, hs2, hs3, hsLR, hsL⟩ := Z3.step_ok (zone u) (zone v) hadj (B₁ u) (B₁ v) hu2
      have hur : u ≠ r := fun e => hunr (e ▸ hz_r)
      have hvr : v ≠ r := fun e => hvnr (e ▸ hz_r)
      have hP2' : P2 (hop B₁ u v) ≤ P2 B₁ := zone_step_drop zone Z3.wt2 B₁ uv (d := 0) (by omega)
      have hP3' : P3 (hop B₁ u v) ≤ P3 B₁ := zone_step_drop zone Z3.wt3 B₁ uv (d := 0) (by omega)
      have hPLR' : PL (hop B₁ u v) + PR (hop B₁ u v) ≤ PL B₁ + PR B₁ := by
        have h1 := total_hop_6b (G := G) B₁ uv (fun x n => Z3.wtL (zone x) n)
        have h2 := total_hop_6b (G := G) B₁ uv (fun x n => Z3.wtR (zone x) n)
        dsimp only [PL, PR]; omega
      have hPL' : PL (hop B₁ u v) ≤ 3 := by
        rcases hsL with hL | hD
        · have hle : PL (hop B₁ u v) ≤ PL B₁ := zone_step_drop (G := G) zone Z3.wtL B₁ uv (d := 0) (by omega); omega
        · have h1 := total_hop_6b (G := G) B₁ uv (fun x n => Z3.wtL (zone x) n)
          have h2 := total_hop_6b (G := G) B₁ uv (fun x n => Z3.wtR (zone x) n)
          dsimp only [PL, PR] at hPLR ⊢; omega
      exact ⟨by simp [hop, hur.symm, hvr.symm, hr0], by omega, by omega, hPL', by omega⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1; omega

/-! ### Reduction 4 (`z_cut_qz_contradiction`) — Finite-`Zone` Linear Proof -/

private inductive ZQ where
  | r | w1 | w2 | w3 | z | qz | h1 | h2 | R1 | B1n | B1f | R2 | B2n | B2f | K3 | Np | Oout
  deriving DecidableEq

private def ZQ.adj : ZQ → ZQ → Bool
  | .R1, .R1 | .R1, .h1 | .R1, .z => true
  | .B1n, .B1n | .B1n, .h1 | .B1n, .w1 => true
  | .B1f, .B1f | .B1f, .h1 | .B1f, .z => true
  | .h1, .R1 | .h1, .B1n | .h1, .B1f | .h1, .w1 | .h1, .z => true
  | .R2, .R2 | .R2, .h2 | .R2, .z => true
  | .B2n, .B2n | .B2n, .h2 | .B2n, .w2 => true
  | .B2f, .B2f | .B2f, .h2 | .B2f, .z => true
  | .h2, .R2 | .h2, .B2n | .h2, .B2f | .h2, .w2 | .h2, .z => true
  | .K3, .K3 | .K3, .w3 | .K3, .z => true
  | .Np, .Np | .Np, .z | .Np, .qz => true
  | .z, .R1 | .z, .B1f | .z, .h1 | .z, .R2 | .z, .B2f | .z, .h2 | .z, .K3 | .z, .Np | .z, .qz => true
  | _, _ => false

private def ZQ.wQ : ZQ → Nat → Nat
  | .R1, n | .B1n, n | .B1f, n | .h1, n | .R2, n | .B2n, n | .B2f, n | .h2, n => n / 2
  | .K3, n | .Np, n => 2 * (n - 1)
  | .z, n => n
  | .qz, n | .w3, n => 2 * n
  | _, _ => 0

private def ZQ.wL1 : ZQ → Nat → Nat
  | .R1, n => n / 2
  | .h1, n => n
  | .B1n, n => 2 * (n - 1)
  | .w1, n => 2 * n
  | _, _ => 0

private def ZQ.wR1 : ZQ → Nat → Nat
  | .R2, n | .B2n, n | .B2f, n | .h2, n => n / 2
  | .K3, n | .Np, n | .B1f, n => 2 * (n - 1)
  | .z, n => n
  | .qz, n => 2 * n
  | _, _ => 0

private def ZQ.wL2 : ZQ → Nat → Nat
  | .R2, n => n / 2
  | .h2, n => n
  | .B2n, n => 2 * (n - 1)
  | .w2, n => 2 * n
  | _, _ => 0

private def ZQ.wR2 : ZQ → Nat → Nat
  | .R1, n | .B1n, n | .B1f, n | .h1, n => n / 2
  | .K3, n | .Np, n | .B2f, n => 2 * (n - 1)
  | .z, n => n
  | .qz, n => 2 * n
  | _, _ => 0

private theorem ZQ.step_ok (a b : ZQ) (hab : ZQ.adj a b = true) (n m : Nat) (hn : 2 ≤ n) :
    b ≠ .r ∧ b ≠ .Oout ∧
    ZQ.wQ a (n - 2) + ZQ.wQ b (m + 1) ≤ ZQ.wQ a n + ZQ.wQ b m ∧
    (ZQ.wL1 a (n - 2) + ZQ.wR1 a (n - 2)) + (ZQ.wL1 b (m + 1) + ZQ.wR1 b (m + 1)) ≤
      (ZQ.wL1 a n + ZQ.wR1 a n) + (ZQ.wL1 b m + ZQ.wR1 b m) ∧
    (ZQ.wL1 a (n - 2) + ZQ.wL1 b (m + 1) ≤ ZQ.wL1 a n + ZQ.wL1 b m ∨
     (ZQ.wL1 a (n - 2) + ZQ.wR1 a (n - 2)) + (ZQ.wL1 b (m + 1) + ZQ.wR1 b (m + 1)) + 1 ≤
       (ZQ.wL1 a n + ZQ.wR1 a n) + (ZQ.wL1 b m + ZQ.wR1 b m)) ∧
    (ZQ.wL2 a (n - 2) + ZQ.wR2 a (n - 2)) + (ZQ.wL2 b (m + 1) + ZQ.wR2 b (m + 1)) ≤
      (ZQ.wL2 a n + ZQ.wR2 a n) + (ZQ.wL2 b m + ZQ.wR2 b m) ∧
    (ZQ.wL2 a (n - 2) + ZQ.wL2 b (m + 1) ≤ ZQ.wL2 a n + ZQ.wL2 b m ∨
     (ZQ.wL2 a (n - 2) + ZQ.wR2 a (n - 2)) + (ZQ.wL2 b (m + 1) + ZQ.wR2 b (m + 1)) + 1 ≤
       (ZQ.wL2 a n + ZQ.wR2 a n) + (ZQ.wL2 b m + ZQ.wR2 b m)) := by
  cases a <;> cases b <;> simp [ZQ.adj] at hab
  all_goals dsimp [ZQ.wQ, ZQ.wL1, ZQ.wR1, ZQ.wL2, ZQ.wR2]
  all_goals refine ⟨by decide, by decide, by omega, by omega, ?_, by omega, ?_⟩
  all_goals (first | exact .inl (by omega) | exact .inr (by omega))

/-- **Reduction 4 (`z_cut_qz_contradiction`):**
    Pure linear 6-zero (`r, w₁, w₂, w₃, z, qz`) contradiction for `0-fork` when `O_z` has a 1-cut `qz`! -/
theorem z_cut_qz_contradiction (up : UpN G r)
    {w₁ w₂ w₃ z qz h₁ h₂ a₂ : V} {R₁ B₁n B₁f R₂ B₂n B₂f K₃ N' Oout : V → Prop} {P₁ : Board V}
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (zr : z ≠ r) (qr : qz ≠ r)
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dz₁ : z ≠ w₁) (dq₁ : qz ≠ w₁)
    (dw₂₃ : w₂ ≠ w₃) (dz₂ : z ≠ w₂) (dq₂ : qz ≠ w₂) (dz₃ : z ≠ w₃) (dq₃ : qz ≠ w₃) (dqz : qz ≠ z)
    (hh1 : h₁ ≠ r ∧ h₁ ≠ w₁ ∧ h₁ ≠ w₂ ∧ h₁ ≠ w₃ ∧ h₁ ≠ z ∧ h₁ ≠ qz)
    (hh2 : h₂ ≠ r ∧ h₂ ≠ w₁ ∧ h₂ ≠ w₂ ∧ h₂ ≠ w₃ ∧ h₂ ≠ z ∧ h₂ ≠ qz ∧ h₁ ≠ h₂)
    (hpart : ∀ v, v ≠ r → v ≠ w₁ → v ≠ w₂ → v ≠ w₃ → v ≠ z → v ≠ qz → v ≠ h₁ → v ≠ h₂ →
      R₁ v ∨ B₁n v ∨ B₁f v ∨ R₂ v ∨ B₂n v ∨ B₂f v ∨ K₃ v ∨ N' v ∨ Oout v)
    (hdisj_K1 : ∀ v, (R₁ v ∨ B₁n v ∨ B₁f v) → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ qz ∧ v ≠ h₁ ∧ v ≠ h₂ ∧
      ¬ (R₂ v ∨ B₂n v ∨ B₂f v ∨ K₃ v ∨ N' v ∨ Oout v))
    (hdisj_K1i : ∀ v, (R₁ v → ¬ B₁n v ∧ ¬ B₁f v) ∧ (B₁n v → ¬ B₁f v))
    (hdisj_K2 : ∀ v, (R₂ v ∨ B₂n v ∨ B₂f v) → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ qz ∧ v ≠ h₁ ∧ v ≠ h₂ ∧
      ¬ (K₃ v ∨ N' v ∨ Oout v))
    (hdisj_K2i : ∀ v, (R₂ v → ¬ B₂n v ∧ ¬ B₂f v) ∧ (B₂n v → ¬ B₂f v))
    (hdisj_rest : ∀ v, (K₃ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ qz ∧ v ≠ h₁ ∧ v ≠ h₂ ∧ ¬ N' v ∧ ¬ Oout v) ∧
      (N' v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ qz ∧ v ≠ h₁ ∧ v ≠ h₂ ∧ ¬ Oout v) ∧
      (Oout v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ z ∧ v ≠ qz ∧ v ≠ h₁ ∧ v ≠ h₂))
    (ha2 : R₂ a₂)
    (hP1_supp : ∀ v, 1 ≤ P₁ v → R₁ v) (hP1_four : mass G P₁ = 4) (hP1_ev : ∀ v, P₁ v % 2 = 0)
    (exR1 : ∀ u v, R₁ u → G.adj u v → R₁ v ∨ v = h₁ ∨ v = z)
    (exB1n : ∀ u v, B₁n u → G.adj u v → B₁n v ∨ v = h₁ ∨ v = w₁)
    (exB1f : ∀ u v, B₁f u → G.adj u v → B₁f v ∨ v = h₁ ∨ v = z)
    (exh1 : ∀ v, G.adj h₁ v → R₁ v ∨ B₁n v ∨ B₁f v ∨ v = w₁ ∨ v = z)
    (exR2 : ∀ u v, R₂ u → G.adj u v → R₂ v ∨ v = h₂ ∨ v = z)
    (exB2n : ∀ u v, B₂n u → G.adj u v → B₂n v ∨ v = h₂ ∨ v = w₂)
    (exB2f : ∀ u v, B₂f u → G.adj u v → B₂f v ∨ v = h₂ ∨ v = z)
    (exh2 : ∀ v, G.adj h₂ v → R₂ v ∨ B₂n v ∨ B₂f v ∨ v = w₂ ∨ v = z)
    (exK3 : ∀ u v, K₃ u → G.adj u v → K₃ v ∨ v = w₃ ∨ v = z)
    (exN' : ∀ u v, N' u → G.adj u v → N' v ∨ v = z ∨ v = qz)
    (exz : ∀ v, G.adj z v → R₁ v ∨ B₁f v ∨ v = h₁ ∨ R₂ v ∨ B₂f v ∨ v = h₂ ∨ K₃ v ∨ N' v ∨ v = qz) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = z ∨ v = qz
  let L : Board V := fun v => (if Zero v then 0 else 1) + P₁ v + single a₂ 2 v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 6 := sites_six_6b wr₁.symm wr₂.symm wr₃.symm zr.symm qr.symm
      dw₁₂ dw₁₃ dz₁.symm dq₁.symm dw₂₃ dz₂.symm dq₂.symm dz₃.symm dq₃.symm dqz.symm
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6b
    unfold mass at hP1_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₁ v + single a₂ 2 v) = G.order
    rw [total_add, total_add]
    have ma : total G.verts (single a₂ 2) = 2 := mass_single (G := G) a₂ 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let zone : V → ZQ := fun v =>
    if v = r then .r else if v = w₁ then .w1 else if v = w₂ then .w2 else if v = w₃ then .w3
    else if v = z then .z else if v = qz then .qz else if v = h₁ then .h1 else if v = h₂ then .h2
    else if R₁ v then .R1 else if B₁n v then .B1n else if B₁f v then .B1f
    else if R₂ v then .R2 else if B₂n v then .B2n else if B₂f v then .B2f
    else if K₃ v then .K3 else if N' v then .Np else .Oout
  have hz_r : zone r = .r := by simp [zone]
  have hz_w1 : zone w₁ = .w1 := by simp [zone, wr₁]
  have hz_w2 : zone w₂ = .w2 := by simp [zone, wr₂, dw₁₂.symm]
  have hz_w3 : zone w₃ = .w3 := by simp [zone, wr₃, dw₁₃.symm, dw₂₃.symm]
  have hz_z : zone z = .z := by simp [zone, zr, dz₁, dz₂, dz₃]
  have hz_qz : zone qz = .qz := by simp [zone, qr, dq₁, dq₂, dq₃, dqz]
  have hz_h1 : zone h₁ = .h1 := by simp [zone, hh1.1, hh1.2.1, hh1.2.2.1, hh1.2.2.2.1, hh1.2.2.2.2.1, hh1.2.2.2.2.2]
  have hz_h2 : zone h₂ = .h2 := by simp [zone, hh2.1, hh2.2.1, hh2.2.2.1, hh2.2.2.2.1, hh2.2.2.2.2.1, hh2.2.2.2.2.2.1, hh2.2.2.2.2.2.2.symm]
  have hz_R1 : ∀ v, R₁ v → zone v = .R1 := fun v h => by have d := hdisj_K1 v (.inl h); simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, h]
  have hz_B1n : ∀ v, B₁n v → zone v = .B1n := fun v h => by
    have d := hdisj_K1 v (.inr (.inl h)); have n1 : ¬ R₁ v := fun x => ((hdisj_K1i v).1 x).1 h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, n1, h]
  have hz_B1f : ∀ v, B₁f v → zone v = .B1f := fun v h => by
    have d := hdisj_K1 v (.inr (.inr h)); have n1 : ¬ R₁ v := fun x => ((hdisj_K1i v).1 x).2 h; have n2 : ¬ B₁n v := fun x => (hdisj_K1i v).2 x h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, n1, n2, h]
  have hz_R2 : ∀ v, R₂ v → zone v = .R2 := fun v h => by
    have d := hdisj_K2 v (.inl h)
    have nK1 : ¬ R₁ v ∧ ¬ B₁n v ∧ ¬ B₁f v := ⟨fun x => (hdisj_K1 v (.inl x)).2.2.2.2.2.2.2.2 (.inl h), fun x => (hdisj_K1 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inl h), fun x => (hdisj_K1 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inl h)⟩
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, nK1.1, nK1.2.1, nK1.2.2, h]
  have hz_B2n : ∀ v, B₂n v → zone v = .B2n := fun v h => by
    have d := hdisj_K2 v (.inr (.inl h))
    have nK1 : ¬ R₁ v ∧ ¬ B₁n v ∧ ¬ B₁f v := ⟨fun x => (hdisj_K1 v (.inl x)).2.2.2.2.2.2.2.2 (.inr (.inl h)), fun x => (hdisj_K1 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inr (.inl h)), fun x => (hdisj_K1 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inr (.inl h))⟩
    have n1 : ¬ R₂ v := fun x => ((hdisj_K2i v).1 x).1 h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, nK1.1, nK1.2.1, nK1.2.2, n1, h]
  have hz_B2f : ∀ v, B₂f v → zone v = .B2f := fun v h => by
    have d := hdisj_K2 v (.inr (.inr h))
    have nK1 : ¬ R₁ v ∧ ¬ B₁n v ∧ ¬ B₁f v := ⟨fun x => (hdisj_K1 v (.inl x)).2.2.2.2.2.2.2.2 (.inr (.inr (.inl h))), fun x => (hdisj_K1 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inl h))), fun x => (hdisj_K1 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inl h)))⟩
    have n1 : ¬ R₂ v := fun x => ((hdisj_K2i v).1 x).2 h; have n2 : ¬ B₂n v := fun x => (hdisj_K2i v).2 x h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, nK1.1, nK1.2.1, nK1.2.2, n1, n2, h]
  have hz_K3 : ∀ v, K₃ v → zone v = .K3 := fun v h => by
    have d := (hdisj_rest v).1 h
    have n1 : ¬ R₁ v ∧ ¬ B₁n v ∧ ¬ B₁f v := ⟨fun x => (hdisj_K1 v (.inl x)).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inl h)))), fun x => (hdisj_K1 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inl h)))), fun x => (hdisj_K1 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inl h))))⟩
    have n2 : ¬ R₂ v ∧ ¬ B₂n v ∧ ¬ B₂f v := ⟨fun x => (hdisj_K2 v (.inl x)).2.2.2.2.2.2.2.2 (.inl h), fun x => (hdisj_K2 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inl h), fun x => (hdisj_K2 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inl h)⟩
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, n1.1, n1.2.1, n1.2.2, n2.1, n2.2.1, n2.2.2, h]
  have hz_Np : ∀ v, N' v → zone v = .Np := fun v h => by
    have d := (hdisj_rest v).2.1 h
    have n1 : ¬ R₁ v ∧ ¬ B₁n v ∧ ¬ B₁f v := ⟨fun x => (hdisj_K1 v (.inl x)).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inl h))))), fun x => (hdisj_K1 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inl h))))), fun x => (hdisj_K1 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inl h)))))⟩
    have n2 : ¬ R₂ v ∧ ¬ B₂n v ∧ ¬ B₂f v := ⟨fun x => (hdisj_K2 v (.inl x)).2.2.2.2.2.2.2.2 (.inr (.inl h)), fun x => (hdisj_K2 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inr (.inl h)), fun x => (hdisj_K2 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inr (.inl h))⟩
    have n3 : ¬ K₃ v := fun x => ((hdisj_rest v).1 x).2.2.2.2.2.2.2.2.1 h
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, n1.1, n1.2.1, n1.2.2, n2.1, n2.2.1, n2.2.2, n3, h]
  have hz_Oout : ∀ v, Oout v → zone v = .Oout := fun v h => by
    have d := (hdisj_rest v).2.2 h
    have n1 : ¬ R₁ v ∧ ¬ B₁n v ∧ ¬ B₁f v := ⟨fun x => (hdisj_K1 v (.inl x)).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inr h))))), fun x => (hdisj_K1 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inr h))))), fun x => (hdisj_K1 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inr h)))))⟩
    have n2 : ¬ R₂ v ∧ ¬ B₂n v ∧ ¬ B₂f v := ⟨fun x => (hdisj_K2 v (.inl x)).2.2.2.2.2.2.2.2 (.inr (.inr h)), fun x => (hdisj_K2 v (.inr (.inl x))).2.2.2.2.2.2.2.2 (.inr (.inr h)), fun x => (hdisj_K2 v (.inr (.inr x))).2.2.2.2.2.2.2.2 (.inr (.inr h))⟩
    have n3 : ¬ K₃ v ∧ ¬ N' v := ⟨fun x => ((hdisj_rest v).1 x).2.2.2.2.2.2.2.2.2 h, fun x => ((hdisj_rest v).2.1 x).2.2.2.2.2.2.2.2 h⟩
    simp [zone, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2, n1.1, n1.2.1, n1.2.2, n2.1, n2.2.1, n2.2.2, n3.1, n3.2]
  have hzone_adj : ∀ u v, G.adj u v →
      zone u ≠ .r → zone u ≠ .w1 → zone u ≠ .w2 → zone u ≠ .w3 → zone u ≠ .qz → zone u ≠ .Oout →
      ZQ.adj (zone u) (zone v) = true := by
    intro u v uv nr nw1 nw2 nw3 nq no
    have hur : u ≠ r := fun e => nr (e ▸ hz_r)
    have hu1 : u ≠ w₁ := fun e => nw1 (e ▸ hz_w1)
    have hu2 : u ≠ w₂ := fun e => nw2 (e ▸ hz_w2)
    have hu3 : u ≠ w₃ := fun e => nw3 (e ▸ hz_w3)
    have huq : u ≠ qz := fun e => nq (e ▸ hz_qz)
    by_cases uz : u = z
    · subst u; rw [hz_z]
      rcases exz v uv with h | h | rfl | h | h | rfl | h | h | rfl
      · rw [hz_R1 v h]; rfl
      · rw [hz_B1f v h]; rfl
      · rw [hz_h1]; rfl
      · rw [hz_R2 v h]; rfl
      · rw [hz_B2f v h]; rfl
      · rw [hz_h2]; rfl
      · rw [hz_K3 v h]; rfl
      · rw [hz_Np v h]; rfl
      · rw [hz_qz]; rfl
    by_cases uh1 : u = h₁
    · subst u; rw [hz_h1]
      rcases exh1 v uv with h | h | h | rfl | rfl
      · rw [hz_R1 v h]; rfl
      · rw [hz_B1n v h]; rfl
      · rw [hz_B1f v h]; rfl
      · rw [hz_w1]; rfl
      · rw [hz_z]; rfl
    by_cases uh2 : u = h₂
    · subst u; rw [hz_h2]
      rcases exh2 v uv with h | h | h | rfl | rfl
      · rw [hz_R2 v h]; rfl
      · rw [hz_B2n v h]; rfl
      · rw [hz_B2f v h]; rfl
      · rw [hz_w2]; rfl
      · rw [hz_z]; rfl
    rcases hpart u hur hu1 hu2 hu3 uz huq uh1 uh2 with h | h | h | h | h | h | h | h | h
    · rw [hz_R1 u h]; rcases exR1 u v h uv with hv | rfl | rfl
      · rw [hz_R1 v hv]; rfl
      · rw [hz_h1]; rfl
      · rw [hz_z]; rfl
    · rw [hz_B1n u h]; rcases exB1n u v h uv with hv | rfl | rfl
      · rw [hz_B1n v hv]; rfl
      · rw [hz_h1]; rfl
      · rw [hz_w1]; rfl
    · rw [hz_B1f u h]; rcases exB1f u v h uv with hv | rfl | rfl
      · rw [hz_B1f v hv]; rfl
      · rw [hz_h1]; rfl
      · rw [hz_z]; rfl
    · rw [hz_R2 u h]; rcases exR2 u v h uv with hv | rfl | rfl
      · rw [hz_R2 v hv]; rfl
      · rw [hz_h2]; rfl
      · rw [hz_z]; rfl
    · rw [hz_B2n u h]; rcases exB2n u v h uv with hv | rfl | rfl
      · rw [hz_B2n v hv]; rfl
      · rw [hz_h2]; rfl
      · rw [hz_w2]; rfl
    · rw [hz_B2f u h]; rcases exB2f u v h uv with hv | rfl | rfl
      · rw [hz_B2f v hv]; rfl
      · rw [hz_h2]; rfl
      · rw [hz_z]; rfl
    · rw [hz_K3 u h]; rcases exK3 u v h uv with hv | rfl | rfl
      · rw [hz_K3 v hv]; rfl
      · rw [hz_w3]; rfl
      · rw [hz_z]; rfl
    · rw [hz_Np u h]; rcases exN' u v h uv with hv | rfl | rfl
      · rw [hz_Np v hv]; rfl
      · rw [hz_z]; rfl
      · rw [hz_qz]; rfl
    · exact absurd (hz_Oout u h) no
  let PQ : Board V → Nat := fun B => total G.verts (fun x => ZQ.wQ (zone x) (B x))
  let PL1 : Board V → Nat := fun B => total G.verts (fun x => ZQ.wL1 (zone x) (B x))
  let PR1 : Board V → Nat := fun B => total G.verts (fun x => ZQ.wR1 (zone x) (B x))
  let PL2 : Board V → Nat := fun B => total G.verts (fun x => ZQ.wL2 (zone x) (B x))
  let PR2 : Board V → Nat := fun B => total G.verts (fun x => ZQ.wR2 (zone x) (B x))
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ PQ B ≤ 3 ∧ PL1 B ≤ 3 ∧ PL1 B + PR1 B ≤ 4 ∧
      PL2 B ≤ 3 ∧ PL2 B + PR2 B ≤ 4 ∧ (∀ x, zone x = .Oout → B x = 1) := by
    intro B hr
    induction hr with
    | refl =>
      have hnz_R1 : ∀ x, R₁ x → ¬ Zero x := fun x h hz => by have d := hdisj_K1 x (.inl h); rcases hz with e | e | e | e | e | e <;> simp_all
      have hnz_a2 : ¬ Zero a₂ := fun hz => by have d := hdisj_K2 a₂ (.inl ha2); rcases hz with e | e | e | e | e | e <;> simp_all
      have hnz_h1 : ¬ Zero h₁ := fun hz => by rcases hz with e | e | e | e | e | e <;> simp_all
      have hnz_h2 : ¬ Zero h₂ := fun hz => by rcases hz with e | e | e | e | e | e <;> simp_all
      have ha2_nR1 : ¬ R₁ a₂ := fun r1 => (hdisj_K1 a₂ (.inl r1)).2.2.2.2.2.2.2.2 (.inl ha2)
      have hLz : ∀ x, Zero x → L x = 0 := fun x hx => by
        have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz_R1 x (hP1_supp x (by omega)) hx
        have xa : x ≠ a₂ := fun e => hnz_a2 (e ▸ hx)
        simp [L, hx, hp, single, xa]
      have hP1_half : total G.verts (fun x => P₁ x / 2) = 2 := half_four_6b hP1_four hP1_ev
      have hnz_zone : ∀ x, ¬ Zero x → zone x ≠ .r ∧ zone x ≠ .w1 ∧ zone x ≠ .w2 ∧ zone x ≠ .w3 ∧ zone x ≠ .z ∧ zone x ≠ .qz := fun x nx => by
        have nr : x ≠ r := fun e => nx (.inl e); have n1 : x ≠ w₁ := fun e => nx (.inr (.inl e))
        have n2 : x ≠ w₂ := fun e => nx (.inr (.inr (.inl e))); have n3 : x ≠ w₃ := fun e => nx (.inr (.inr (.inr (.inl e))))
        have nz : x ≠ z := fun e => nx (.inr (.inr (.inr (.inr (.inl e))))); have nq : x ≠ qz := fun e => nx (.inr (.inr (.inr (.inr (.inr e)))))
        by_cases e1 : x = h₁; · subst x; rw [hz_h1]; decide
        by_cases e2 : x = h₂; · subst x; rw [hz_h2]; decide
        rcases hpart x nr n1 n2 n3 nz nq e1 e2 with h | h | h | h | h | h | h | h | h
        · rw [hz_R1 x h]; decide
        · rw [hz_B1n x h]; decide
        · rw [hz_B1f x h]; decide
        · rw [hz_R2 x h]; decide
        · rw [hz_B2n x h]; decide
        · rw [hz_B2f x h]; decide
        · rw [hz_K3 x h]; decide
        · rw [hz_Np x h]; decide
        · rw [hz_Oout x h]; decide
      have hPQ0 : PQ L = 3 := by
        have h : PQ L = total G.verts (fun x => P₁ x / 2 + if x = a₂ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz_R1 x (hP1_supp x (by omega)) zx
              have xa : x ≠ a₂ := fun e => hnz_a2 (e ▸ zx)
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_qz, ZQ.wQ, hp, xa]
            · by_cases r1 : R₁ x
              · have xa : x ≠ a₂ := fun e => ha2_nR1 (e ▸ r1); have ev := hP1_ev x
                rw [hz_R1 x r1]; simp [ZQ.wQ, L, zx, single, xa]; omega
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xa : x = a₂
                · subst x; rw [hz_R2 a₂ ha2]; simp [ZQ.wQ, L, zx, hp, single]
                · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                  have hz := hnz_zone x zx; rw [lx]
                  cases he : zone x <;> simp [ZQ.wQ, hp, xa]
                  · exact absurd he hz.2.2.2.1
                  · exact absurd he hz.2.2.2.2.1
                  · exact absurd he hz.2.2.2.2.2
        rw [h, total_add, hP1_half, total_ite_eq G.nodup (G.complete a₂)]
      have hPL10 : PL1 L = 3 := by
        have h : PL1 L = total G.verts (fun x => P₁ x / 2 + if x = h₁ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz_R1 x (hP1_supp x (by omega)) zx
              have xh : x ≠ h₁ := fun e => hnz_h1 (e ▸ zx)
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_qz, ZQ.wL1, hp, xh]
            · by_cases r1 : R₁ x
              · have xh : x ≠ h₁ := (hdisj_K1 x (.inl r1)).2.2.2.2.2.2.1
                have xa : x ≠ a₂ := fun e => ha2_nR1 (e ▸ r1); have ev := hP1_ev x
                rw [hz_R1 x r1]; simp [ZQ.wL1, L, zx, single, xa, xh]; omega
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xh : x = h₁
                · subst x; have xa : h₁ ≠ a₂ := fun e => (hdisj_K2 a₂ (.inl ha2)).2.2.2.2.2.2.1 e.symm
                  rw [hz_h1]; simp [ZQ.wL1, L, zx, hp, single, xa]
                · by_cases xa : x = a₂
                  · subst x; rw [hz_R2 a₂ ha2]; simp [ZQ.wL1, hp, xh]
                  · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                    have hz := hnz_zone x zx
                    have nh1z : zone x ≠ .h1 := fun e => by
                      by_cases e2 : x = h₂; · rw [e2, hz_h2] at e; cases e
                      rcases hpart x (fun h => zx (.inl h)) (fun h => zx (.inr (.inl h))) (fun h => zx (.inr (.inr (.inl h))))
                        (fun h => zx (.inr (.inr (.inr (.inl h))))) (fun h => zx (.inr (.inr (.inr (.inr (.inl h))))))
                        (fun h => zx (.inr (.inr (.inr (.inr (.inr h)))))) xh e2 with h | h | h | h | h | h | h | h | h
                      · rw [hz_R1 x h] at e; cases e
                      · rw [hz_B1n x h] at e; cases e
                      · rw [hz_B1f x h] at e; cases e
                      · rw [hz_R2 x h] at e; cases e
                      · rw [hz_B2n x h] at e; cases e
                      · rw [hz_B2f x h] at e; cases e
                      · rw [hz_K3 x h] at e; cases e
                      · rw [hz_Np x h] at e; cases e
                      · rw [hz_Oout x h] at e; cases e
                    rw [lx]; cases he : zone x <;> simp [ZQ.wL1, hp, xh]
                    · exact absurd he hz.2.1
                    · exact absurd he nh1z
        rw [h, total_add, hP1_half, total_ite_eq G.nodup (G.complete h₁)]
      have hPR10 : PR1 L = 1 := by
        have h : PR1 L = total G.verts (fun x => if x = a₂ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have xa : x ≠ a₂ := fun e => hnz_a2 (e ▸ zx)
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_qz, ZQ.wR1, xa]
            · by_cases r1 : R₁ x
              · have xa : x ≠ a₂ := fun e => ha2_nR1 (e ▸ r1); rw [hz_R1 x r1]; simp [ZQ.wR1, xa]
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xa : x = a₂
                · subst x; rw [hz_R2 a₂ ha2]; simp [ZQ.wR1, L, zx, hp, single]
                · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                  have hz := hnz_zone x zx; rw [lx]
                  cases he : zone x <;> simp [ZQ.wR1, xa]
                  · exact absurd he hz.2.2.2.2.1
                  · exact absurd he hz.2.2.2.2.2
        rw [h, total_ite_eq G.nodup (G.complete a₂)]
      have hPL20 : PL2 L = 2 := by
        have h : PL2 L = total G.verts (fun x => (if x = a₂ then 1 else 0) + if x = h₂ then 1 else 0) :=
          total_congr fun x _ => by
            have ha2h2 : a₂ ≠ h₂ := (hdisj_K2 a₂ (.inl ha2)).2.2.2.2.2.2.2.1
            by_cases zx : Zero x
            · have xa : x ≠ a₂ := fun e => hnz_a2 (e ▸ zx); have xh : x ≠ h₂ := fun e => hnz_h2 (e ▸ zx)
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_qz, ZQ.wL2, xa, xh]
            · by_cases r1 : R₁ x
              · have xa : x ≠ a₂ := fun e => ha2_nR1 (e ▸ r1); have xh : x ≠ h₂ := (hdisj_K1 x (.inl r1)).2.2.2.2.2.2.2.1
                rw [hz_R1 x r1]; simp [ZQ.wL2, xa, xh]
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xa : x = a₂
                · subst x; rw [hz_R2 a₂ ha2]; simp [ZQ.wL2, L, zx, hp, single, ha2h2]
                · by_cases xh : x = h₂
                  · subst x; rw [hz_h2]; simp [ZQ.wL2, L, zx, hp, single, xa]
                  · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                    have hz := hnz_zone x zx
                    have nh2z : zone x ≠ .h2 := fun e => by
                      by_cases e1 : x = h₁; · rw [e1, hz_h1] at e; cases e
                      rcases hpart x (fun h => zx (.inl h)) (fun h => zx (.inr (.inl h))) (fun h => zx (.inr (.inr (.inl h))))
                        (fun h => zx (.inr (.inr (.inr (.inl h))))) (fun h => zx (.inr (.inr (.inr (.inr (.inl h))))))
                        (fun h => zx (.inr (.inr (.inr (.inr (.inr h)))))) e1 xh with h | h | h | h | h | h | h | h | h
                      · rw [hz_R1 x h] at e; cases e
                      · rw [hz_B1n x h] at e; cases e
                      · rw [hz_B1f x h] at e; cases e
                      · rw [hz_R2 x h] at e; cases e
                      · rw [hz_B2n x h] at e; cases e
                      · rw [hz_B2f x h] at e; cases e
                      · rw [hz_K3 x h] at e; cases e
                      · rw [hz_Np x h] at e; cases e
                      · rw [hz_Oout x h] at e; cases e
                    rw [lx]; cases he : zone x <;> simp [ZQ.wL2, xa, xh]
                    · exact absurd he hz.2.2.1
                    · exact absurd he nh2z
        rw [h, total_add, total_ite_eq G.nodup (G.complete a₂), total_ite_eq G.nodup (G.complete h₂)]
      have hPR20 : PR2 L = 2 := by
        have h : PR2 L = total G.verts (fun x => P₁ x / 2) :=
          total_congr fun x _ => by
            by_cases zx : Zero x
            · have hp : P₁ x = 0 := Classical.byContradiction fun hn => hnz_R1 x (hP1_supp x (by omega)) zx
              rw [hLz x zx]; rcases zx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz_r, hz_w1, hz_w2, hz_w3, hz_z, hz_qz, ZQ.wR2, hp]
            · by_cases r1 : R₁ x
              · have xa : x ≠ a₂ := fun e => ha2_nR1 (e ▸ r1); have ev := hP1_ev x
                rw [hz_R1 x r1]; simp [ZQ.wR2, L, zx, single, xa]; omega
              · have hp : P₁ x = 0 := Classical.byContradiction fun hn => r1 (hP1_supp x (by omega))
                by_cases xa : x = a₂
                · subst x; rw [hz_R2 a₂ ha2]; simp [ZQ.wR2, hp]
                · have lx : L x = 1 := by simp [L, zx, hp, single, xa]
                  have hz := hnz_zone x zx; rw [lx]
                  cases he : zone x <;> simp [ZQ.wR2, hp]
                  · exact absurd he hz.2.2.2.2.1
                  · exact absurd he hz.2.2.2.2.2
        rw [h, hP1_half]
      refine ⟨hLz r (.inl rfl), by omega, by omega, by omega, by omega, by omega, fun x hx => ?_⟩
      have nzx : ¬ Zero x := fun hz => by
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hz_r] at hx; cases hx
        · rw [hz_w1] at hx; cases hx
        · rw [hz_w2] at hx; cases hx
        · rw [hz_w3] at hx; cases hx
        · rw [hz_z] at hx; cases hx
        · rw [hz_qz] at hx; cases hx
      have hp : P₁ x = 0 := Classical.byContradiction fun hn => by
        rw [hz_R1 x (hP1_supp x (by omega))] at hx; cases hx
      have xa : x ≠ a₂ := fun e => by rw [e, hz_R2 a₂ ha2] at hx; cases hx
      simp [L, nzx, hp, single, xa]
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨hr0, hPQ, hPL1, hPLR1, hPL2, hPLR2, hout⟩ := ih
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6b hst
      have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
      have hunr : zone u ≠ .r := fun e => by
        have ur : u = r := Classical.byContradiction fun ne => by
          by_cases e1 : u = w₁; · rw [e1, hz_w1] at e; cases e
          by_cases e2 : u = w₂; · rw [e2, hz_w2] at e; cases e
          by_cases e3 : u = w₃; · rw [e3, hz_w3] at e; cases e
          by_cases ez : u = z; · rw [ez, hz_z] at e; cases e
          by_cases eq : u = qz; · rw [eq, hz_qz] at e; cases e
          by_cases eh1 : u = h₁; · rw [eh1, hz_h1] at e; cases e
          by_cases eh2 : u = h₂; · rw [eh2, hz_h2] at e; cases e
          rcases hpart u ne e1 e2 e3 ez eq eh1 eh2 with h | h | h | h | h | h | h | h | h
          · rw [hz_R1 u h] at e; cases e
          · rw [hz_B1n u h] at e; cases e
          · rw [hz_B1f u h] at e; cases e
          · rw [hz_R2 u h] at e; cases e
          · rw [hz_B2n u h] at e; cases e
          · rw [hz_B2f u h] at e; cases e
          · rw [hz_K3 u h] at e; cases e
          · rw [hz_Np u h] at e; cases e
          · rw [hz_Oout u h] at e; cases e
        rw [ur] at hu2; omega
      have hun1 : zone u ≠ .w1 := fun e => by have h := zone_single_le (G := G) zone ZQ.wL1 B₁ u; rw [e] at h; change 2 * B₁ u ≤ PL1 B₁ at h; omega
      have hun2 : zone u ≠ .w2 := fun e => by have h := zone_single_le (G := G) zone ZQ.wL2 B₁ u; rw [e] at h; change 2 * B₁ u ≤ PL2 B₁ at h; omega
      have hun3 : zone u ≠ .w3 := fun e => by have h := zone_single_le (G := G) zone ZQ.wQ B₁ u; rw [e] at h; change 2 * B₁ u ≤ PQ B₁ at h; omega
      have hunq : zone u ≠ .qz := fun e => by have h := zone_single_le (G := G) zone ZQ.wQ B₁ u; rw [e] at h; change 2 * B₁ u ≤ PQ B₁ at h; omega
      have huno : zone u ≠ .Oout := fun e => by have := hout u e; omega
      have hadj := hzone_adj u v huv hunr hun1 hun2 hun3 hunq huno
      obtain ⟨hvnr, hvno, hsQ, hsLR1, hsL1, hsLR2, hsL2⟩ := ZQ.step_ok (zone u) (zone v) hadj (B₁ u) (B₁ v) hu2
      have hur : u ≠ r := fun e => hunr (e ▸ hz_r)
      have hvr : v ≠ r := fun e => hvnr (e ▸ hz_r)
      have hPQ' : PQ (hop B₁ u v) ≤ PQ B₁ := zone_step_drop zone ZQ.wQ B₁ uv (d := 0) (by omega)
      have hPLR1' : PL1 (hop B₁ u v) + PR1 (hop B₁ u v) ≤ PL1 B₁ + PR1 B₁ := by
        have h1 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wL1 (zone x) n)
        have h2 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wR1 (zone x) n)
        dsimp only [PL1, PR1]; omega
      have hPL1' : PL1 (hop B₁ u v) ≤ 3 := by
        rcases hsL1 with hL | hD
        · have hle : PL1 (hop B₁ u v) ≤ PL1 B₁ := zone_step_drop (G := G) zone ZQ.wL1 B₁ uv (d := 0) (by omega); omega
        · have h1 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wL1 (zone x) n)
          have h2 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wR1 (zone x) n)
          dsimp only [PL1, PR1] at hPLR1 ⊢; omega
      have hPLR2' : PL2 (hop B₁ u v) + PR2 (hop B₁ u v) ≤ PL2 B₁ + PR2 B₁ := by
        have h1 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wL2 (zone x) n)
        have h2 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wR2 (zone x) n)
        dsimp only [PL2, PR2]; omega
      have hPL2' : PL2 (hop B₁ u v) ≤ 3 := by
        rcases hsL2 with hL | hD
        · have hle : PL2 (hop B₁ u v) ≤ PL2 B₁ := zone_step_drop (G := G) zone ZQ.wL2 B₁ uv (d := 0) (by omega); omega
        · have h1 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wL2 (zone x) n)
          have h2 := total_hop_6b (G := G) B₁ uv (fun x n => ZQ.wR2 (zone x) n)
          dsimp only [PL2, PR2] at hPLR2 ⊢; omega
      refine ⟨by simp [hop, hur.symm, hvr.symm, hr0], by omega, hPL1', by omega, hPL2', by omega, fun x hx => ?_⟩
      have xu : x ≠ u := fun e => huno (e ▸ hx)
      have xv : x ≠ v := fun e => hvno (e ▸ hx)
      simp [hop, xu, xv, hout x hx]
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1; omega

/-! ## Section 2: `structure FFFs`, Symmetries, `subGraph`, and `Z_reaches_send` -/

/-- **Shape `6B` (`FFFs`):** six pairs, five even sites (`r, w₁, w₂, w₃, z`), fill-free,
    three full groups `(P₁, h₁, w₁)`, `(P₂, h₂, w₂)`, `(P₃, h₃, w₃)` plus one spare empty site `z`. -/
structure FFFs (G : Graph V) (r : V) (C : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  root : C r = 0
  ff : FillFree G C
  w₁ : V
  w₂ : V
  w₃ : V
  z : V
  h₁ : V
  h₂ : V
  h₃ : V
  P₁ : Board V
  P₂ : Board V
  P₃ : Board V
  f₁ : FullAt G r C P₁ h₁ w₁
  f₂ : FullAt G r C P₂ h₂ w₂
  f₃ : FullAt G r C P₃ h₃ w₃
  cz : C z = 0
  zr : z ≠ r
  dw₁₂ : w₁ ≠ w₂
  dw₁₃ : w₁ ≠ w₃
  dw₂₃ : w₂ ≠ w₃
  dz₁ : z ≠ w₁
  dz₂ : z ≠ w₂
  dz₃ : z ≠ w₃
  dh₁₂ : h₁ ≠ h₂
  dh₁₃ : h₁ ≠ h₃
  dh₂₃ : h₂ ≠ h₃
  h₁_nr : ¬ G.adj h₁ r
  h₂_nr : ¬ G.adj h₂ r
  h₃_nr : ¬ G.adj h₃ r
  h₁_nw₂ : ¬ G.adj h₁ w₂
  h₁_nw₃ : ¬ G.adj h₁ w₃
  h₂_nw₁ : ¬ G.adj h₂ w₁
  h₂_nw₃ : ¬ G.adj h₂ w₃
  h₃_nw₁ : ¬ G.adj h₃ w₁
  h₃_nw₂ : ¬ G.adj h₃ w₂
  only_zero : ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = z
  cover : ∀ v, onSet (fun x => C x % 2 = 1) v + P₁ v + P₂ v + P₃ v ≤ C v

namespace FFFs
variable {C : Board V} (D : FFFs G r C)

abbrev O (_ : FFFs G r C) (v : V) : Prop := C v % 2 = 1
abbrev K₁ (D : FFFs G r C) (v : V) : Prop := Join G D.O D.h₁ v
abbrev K₂ (D : FFFs G r C) (v : V) : Prop := Join G D.O D.h₂ v
abbrev K₃ (D : FFFs G r C) (v : V) : Prop := Join G D.O D.h₃ v
abbrev K_all (D : FFFs G r C) (v : V) : Prop := D.K₁ v ∨ D.K₂ v ∨ D.K₃ v
abbrev O_rest (D : FFFs G r C) (v : V) : Prop := D.O v ∧ ¬ D.K_all v
abbrev O_z (D : FFFs G r C) (v : V) : Prop := D.O_rest v ∧ Join G (fun x => x = D.z ∨ D.O_rest x) D.z v
abbrev AllD (D : FFFs G r C) (v : V) : Prop := v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃
abbrev S (D : FFFs G r C) (v : V) : Prop := D.K_all v ∨ D.O_z v ∨ v = r ∨ D.AllD v ∨ v = D.z

def swap12 (D : FFFs G r C) : FFFs G r C where
  up := D.up; conn := D.conn; root := D.root; ff := D.ff
  w₁ := D.w₂; w₂ := D.w₁; w₃ := D.w₃; z := D.z
  h₁ := D.h₂; h₂ := D.h₁; h₃ := D.h₃; P₁ := D.P₂; P₂ := D.P₁; P₃ := D.P₃
  f₁ := D.f₂; f₂ := D.f₁; f₃ := D.f₃; cz := D.cz; zr := D.zr
  dw₁₂ := D.dw₁₂.symm; dw₁₃ := D.dw₂₃; dw₂₃ := D.dw₁₃
  dz₁ := D.dz₂; dz₂ := D.dz₁; dz₃ := D.dz₃
  dh₁₂ := D.dh₁₂.symm; dh₁₃ := D.dh₂₃; dh₂₃ := D.dh₁₃
  h₁_nr := D.h₂_nr; h₂_nr := D.h₁_nr; h₃_nr := D.h₃_nr
  h₁_nw₂ := D.h₂_nw₁; h₁_nw₃ := D.h₂_nw₃; h₂_nw₁ := D.h₁_nw₂; h₂_nw₃ := D.h₁_nw₃
  h₃_nw₁ := D.h₃_nw₂; h₃_nw₂ := D.h₃_nw₁
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega

def swap23 (D : FFFs G r C) : FFFs G r C where
  up := D.up; conn := D.conn; root := D.root; ff := D.ff
  w₁ := D.w₁; w₂ := D.w₃; w₃ := D.w₂; z := D.z
  h₁ := D.h₁; h₂ := D.h₃; h₃ := D.h₂; P₁ := D.P₁; P₂ := D.P₃; P₃ := D.P₂
  f₁ := D.f₁; f₂ := D.f₃; f₃ := D.f₂; cz := D.cz; zr := D.zr
  dw₁₂ := D.dw₁₃; dw₁₃ := D.dw₁₂; dw₂₃ := D.dw₂₃.symm
  dz₁ := D.dz₁; dz₂ := D.dz₃; dz₃ := D.dz₂
  dh₁₂ := D.dh₁₃; dh₁₃ := D.dh₁₂; dh₂₃ := D.dh₂₃.symm
  h₁_nr := D.h₁_nr; h₂_nr := D.h₃_nr; h₃_nr := D.h₂_nr
  h₁_nw₂ := D.h₁_nw₃; h₁_nw₃ := D.h₁_nw₂; h₂_nw₁ := D.h₃_nw₁; h₂_nw₃ := D.h₃_nw₂
  h₃_nw₁ := D.h₂_nw₁; h₃_nw₂ := D.h₂_nw₃
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega

def swap13 (D : FFFs G r C) : FFFs G r C := D.swap23.swap12.swap23

theorem not_O_iff_zero (v : V) : ¬ D.O v ↔ C v = 0 := by have := D.ff.1 v; simp only [O]; omega
theorem O_h₁ : D.O D.h₁ := by simp [O, D.f₁.hub]
theorem O_h₂ : D.O D.h₂ := by simp [O, D.f₂.hub]
theorem O_h₃ : D.O D.h₃ := by simp [O, D.f₃.hub]
theorem K₁_h₁ : D.K₁ D.h₁ := .refl D.O_h₁
theorem K₂_h₂ : D.K₂ D.h₂ := .refl D.O_h₂
theorem K₃_h₃ : D.K₃ D.h₃ := .refl D.O_h₃
theorem K₁_conn : ∀ a b, D.K₁ a → D.K₁ b → Join G D.K₁ a b := fun _ _ ha hb => Join.in_comp (ha.symm.trans hb) ha
theorem K₂_conn : ∀ a b, D.K₂ a → D.K₂ b → Join G D.K₂ a b := fun _ _ ha hb => Join.in_comp (ha.symm.trans hb) ha
theorem K₃_conn : ∀ a b, D.K₃ a → D.K₃ b → Join G D.K₃ a b := fun _ _ ha hb => Join.in_comp (ha.symm.trans hb) ha

theorem w_ne_r : D.w₁ ≠ r ∧ D.w₂ ≠ r ∧ D.w₃ ≠ r :=
  ⟨fun e => G.irrefl _ (e ▸ D.f₁.door.1), fun e => G.irrefl _ (e ▸ D.f₂.door.1), fun e => G.irrefl _ (e ▸ D.f₃.door.1)⟩

theorem allD_adj_r {d : V} (hd : D.AllD d) : G.adj d r := by
  rcases hd with rfl | rfl | rfl; exact D.f₁.door.1; exact D.f₂.door.1; exact D.f₃.door.1

theorem O_ne_zeros {v : V} (hv : D.O v) : v ≠ r ∧ v ≠ D.w₁ ∧ v ≠ D.w₂ ∧ v ≠ D.w₃ ∧ v ≠ D.z := by
  have cv : C v ≠ 0 := fun h => ((D.not_O_iff_zero v).2 h) hv
  exact ⟨fun e => cv (e ▸ D.root), fun e => cv (e ▸ D.f₁.door.2), fun e => cv (e ▸ D.f₂.door.2),
    fun e => cv (e ▸ D.f₃.door.2), fun e => cv (e ▸ D.cz)⟩

theorem sP₁_K₁ : ∀ v, 1 ≤ D.P₁ v → D.K₁ v := fun v hv =>
  D.K₁_h₁.tail (G.symm (D.f₁.near v hv)) (by have := D.f₁.le v; have := D.ff.1 v; simp [O]; omega)
theorem sP₂_K₂ : ∀ v, 1 ≤ D.P₂ v → D.K₂ v := fun v hv =>
  D.K₂_h₂.tail (G.symm (D.f₂.near v hv)) (by have := D.f₂.le v; have := D.ff.1 v; simp [O]; omega)
theorem sP₃_K₃ : ∀ v, 1 ≤ D.P₃ v → D.K₃ v := fun v hv =>
  D.K₃_h₃.tail (G.symm (D.f₃.near v hv)) (by have := D.f₃.le v; have := D.ff.1 v; simp [O]; omega)

theorem ex_K₁ {u v : V} (hu : D.K₁ u) (uv : G.adj u v) : D.K₁ v ∨ v = r ∨ v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.z := by
  by_cases ov : D.O v
  · exact .inl (hu.tail uv ov)
  · exact .inr (D.only_zero v ((D.not_O_iff_zero v).1 ov))

theorem ex_Oz {u v : V} (hu : D.O_z u) (uv : G.adj u v) : D.O_z v ∨ v = r ∨ v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.z := by
  by_cases ov : D.O v
  · have nka : ¬ D.K_all v := fun h => by
      have : D.K_all u := by
        rcases h with j | j | j
        · exact .inl (j.tail (G.symm uv) hu.1.1)
        · exact .inr (.inl (j.tail (G.symm uv) hu.1.1))
        · exact .inr (.inr (j.tail (G.symm uv) hu.1.1))
      exact hu.1.2 this
    exact .inl ⟨⟨ov, nka⟩, hu.2.tail uv (.inr ⟨ov, nka⟩)⟩
  · exact .inr (D.only_zero v ((D.not_O_iff_zero v).1 ov))

theorem deliver_of_can (_ : FFFs G r C) {A B : Board V} (hA : Can G A (single r 1)) (hB : Can G B (single r 1))
    (hle : ∀ v, A v + B v ≤ C v) : Delivers G C r 2 :=
  delivers_mono (G := G) hle (LeafFiveProof.can_two_wins hA hB)

theorem can_hub4_r (_ : FFFs G r C) {h w : V} (hw : G.adj h w) (wr : G.adj w r) : Can G (single h 4) (single r 1) :=
  Can.deliver.2 (hub_four_delivers hw wr)

theorem full_two_pairs (_ : FFFs G r C) {P : Board V} {h w : V} (f : FullAt G r C P h w) :
    ∃ a b : V, (∀ v, single a 2 v + single b 2 v ≤ P v) ∧ G.adj a h ∧ G.adj b h := by
  obtain ⟨a, b, hab⟩ := two_units (half_four_6b f.four f.even)
  have ha : 1 ≤ P a := by have := hab a; simp [single] at this; omega
  have hb : 1 ≤ P b := by have := hab b; simp [single] at this; omega
  refine ⟨a, b, fun v => ?_, f.near a ha, f.near b hb⟩
  have hv := hab v; have ev := f.even v
  by_cases ea : v = a
  · subst v; by_cases ab : a = b <;> simp [single, ab] at hv ⊢ <;> omega
  · by_cases eb : v = b
    · subst v; simp [single, ea] at hv ⊢; omega
    · simp [single, ea, eb]

theorem send_one_from_comp (_ : FFFs G r C) {U : V → Prop} {a u t : V} (j : Join G U a u) (ut : G.adj u t) (nt : ¬ U t) :
    Can G (onSet U ⊞ single a 2) (single t 1) :=
  LeafFiveProof.FFFH.comp_send_rim (single a 2) (by simp [single]) j ut nt

theorem send_one_from_extra (_ : FFFs G r C) {U : V → Prop} {x u t : V} (j : Join G U x u) (ut : G.adj u t) (nt : ¬ U t) :
    Can G (onSet U ⊞ single x 1) (single t 1) := by
  classical
  exact (go j ut nt).more fun v => by
    by_cases e : v = x
    · subst v; simp [addBoard, onSet, single, j.first]
    · by_cases sv : U v <;> simp [addBoard, onSet, single, e, sv]

theorem full_one_door (_ : FFFs G r C) {P : Board V} {h w : V} (f : FullAt G r C P h w) : Can G P (single w 1) :=
  (Can.deliver.2 f.two).trans (Can.move f.hw)

theorem win_two_doors (_ : FFFs G r C) {A : Board V} {wₐ w_b : V} (wa_r : G.adj wₐ r) (wb_r : G.adj w_b r) (hab : wₐ ≠ w_b)
    (h : Can G A (single wₐ 2 ⊞ single w_b 2)) (hle : ∀ v, A v ≤ C v) : Delivers G C r 2 := by
  have w1 : Can G (single wₐ 2) (single r 1) := Can.move wa_r
  have w2 : Can G (single w_b 2) (single r 1) := Can.move wb_r
  exact delivers_mono (G := G) hle (Can.deliver.1 ((h.trans (w1.add w2)).less fun v => by
    by_cases e : v = r <;> simp [addBoard, single, e]))

/-! ### Induced Subgraph `D.subGraph` on `K₁ ∪ K₂ ∪ K₃ ∪ O_z ∪ {r, w₁, w₂, w₃, z}` -/

theorem S_r : D.S r := .inr (.inr (.inl rfl))
theorem S_w1 : D.S D.w₁ := .inr (.inr (.inr (.inl (.inl rfl))))
theorem S_w2 : D.S D.w₂ := .inr (.inr (.inr (.inl (.inr (.inl rfl)))))
theorem S_w3 : D.S D.w₃ := .inr (.inr (.inr (.inl (.inr (.inr rfl)))))
theorem S_z : D.S D.z := .inr (.inr (.inr (.inr rfl)))

theorem sub_eq_K_or_Oz {x : {v // D.S v}}
    (hr : x ≠ ⟨r, D.S_r⟩) (hw1 : x ≠ ⟨D.w₁, D.S_w1⟩) (hw2 : x ≠ ⟨D.w₂, D.S_w2⟩)
    (hw3 : x ≠ ⟨D.w₃, D.S_w3⟩) (hz : x ≠ ⟨D.z, D.S_z⟩) : D.K_all x.1 ∨ D.O_z x.1 := by
  rcases x.2 with k | oz | e | d | e
  · exact .inl k
  · exact .inr oz
  · exact absurd (Subtype.ext e) hr
  · rcases d with e | e | e
    · exact absurd (Subtype.ext e) hw1
    · exact absurd (Subtype.ext e) hw2
    · exact absurd (Subtype.ext e) hw3
  · exact absurd (Subtype.ext e) hz

private noncomputable def filterSub6B (P : V → Prop) : List V → List {v // P v}
  | [] => []
  | v :: xs => by classical exact if h : P v then ⟨v, h⟩ :: filterSub6B P xs else filterSub6B P xs

private theorem mem_filterSub6B {P : V → Prop} : ∀ (xs : List V) (x : {v // P v}),
    x ∈ filterSub6B P xs ↔ x.1 ∈ xs
  | [], x => by simp [filterSub6B]
  | v :: xs, x => by
    classical
    simp only [filterSub6B]
    by_cases h : P v
    · rw [dif_pos h, List.mem_cons, List.mem_cons, mem_filterSub6B xs x]
      exact ⟨fun hm => hm.elim (fun e => .inl (congrArg Subtype.val e)) .inr,
        fun hm => hm.elim (fun e => .inl (Subtype.ext e)) .inr⟩
    · rw [dif_neg h, List.mem_cons, mem_filterSub6B xs x]
      exact ⟨.inr, fun hm => hm.elim (fun e => absurd (e ▸ x.2) h) id⟩

private theorem nodup_filterSub6B {P : V → Prop} : ∀ (xs : List V), xs.Nodup → (filterSub6B P xs).Nodup
  | [], _ => List.nodup_nil
  | v :: xs, nd => by
    classical
    rw [List.nodup_cons] at nd; simp only [filterSub6B]
    by_cases h : P v
    · rw [dif_pos h, List.nodup_cons]
      exact ⟨fun hm => nd.1 ((mem_filterSub6B xs ⟨v, h⟩).1 hm), nodup_filterSub6B xs nd.2⟩
    · rw [dif_neg h]; exact nodup_filterSub6B xs nd.2

private theorem total_filterSub6B_split {P : V → Prop} (f : V → Nat) :
    ∀ (xs : List V),
      total xs f = total (filterSub6B P xs) (fun x => f x.1) + total xs (fun v => @ite _ (P v) (Classical.propDecidable _) 0 (f v))
  | [] => by simp [filterSub6B, total]
  | v :: xs => by
    classical
    simp only [filterSub6B, total]
    have ih := total_filterSub6B_split (P := P) f xs
    by_cases h : P v
    · rw [dif_pos h, if_pos h]; simp only [total]; omega
    · rw [dif_neg h, if_neg h]; omega

private theorem length_filterSub6B_split {P : V → Prop} :
    ∀ (xs : List V),
      xs.length = (filterSub6B P xs).length + total xs (fun v => @ite _ (P v) (Classical.propDecidable _) 0 1)
  | [] => by simp [filterSub6B, total]
  | v :: xs => by
    classical
    simp only [filterSub6B, total, List.length_cons]
    have ih := length_filterSub6B_split (P := P) xs
    by_cases h : P v
    · rw [dif_pos h, if_pos h, List.length_cons]; omega
    · rw [dif_neg h, if_neg h]; omega

noncomputable def subGraph : Graph {v // D.S v} where
  verts := filterSub6B D.S G.verts
  nodup := nodup_filterSub6B G.verts G.nodup
  complete := fun x => (mem_filterSub6B G.verts x).2 (G.complete x.1)
  adj := fun u v => G.adj u.1 v.1
  irrefl := fun v => G.irrefl v.1
  symm := fun h => G.symm h

theorem subGraph_mass {f : V → Nat} (hf : ∀ v, ¬ D.S v → f v = 0) :
    mass D.subGraph (fun x => f x.1) = mass G f := by
  classical
  have h := total_filterSub6B_split (P := D.S) f G.verts
  have h0 : total G.verts (fun v => @ite _ (D.S v) (Classical.propDecidable _) 0 (f v)) = 0 :=
    (total_congr fun v _ => by by_cases hv : D.S v <;> simp [hv, hf]).trans (total_zero_6b G.verts)
  change total (filterSub6B D.S G.verts) (fun x => f x.1) = total G.verts f; omega

/-- Every boundary vertex of `V \ S` (`O_rest \ O_z`) is `r` or a door `wᵢ ~ r` (NEVER `z`, `O_z`, or `K_all`!),
    so `UpN G r → UpN D.subGraph ⟨r, _⟩` holds unconditionally! -/
theorem subGraph_upN : UpN D.subGraph ⟨r, D.S_r⟩ := by
  classical
  intro BH hBH
  let BG : Board V := fun v => if h : D.S v then BH ⟨v, h⟩ else 1
  have hmass : G.order ≤ mass G BG := by
    have h1 := total_filterSub6B_split (P := D.S) BG G.verts
    have h2 := length_filterSub6B_split (P := D.S) G.verts
    have heq1 : total (filterSub6B D.S G.verts) (fun x => BG x.1) = mass D.subGraph BH :=
      total_congr fun x _ => by simp [BG, x.2]
    have heq2 : total G.verts (fun v => @ite _ (D.S v) (Classical.propDecidable _) 0 (BG v)) =
        total G.verts (fun v => @ite _ (D.S v) (Classical.propDecidable _) 0 1) :=
      total_congr fun v _ => by by_cases h : D.S v <;> simp [BG, h]
    change G.verts.length ≤ total G.verts BG
    have hBH' : (filterSub6B D.S G.verts).length ≤ mass D.subGraph BH := hBH
    omega
  obtain ⟨B', hreach, hbr⟩ := D.up BG hmass
  have hind : ∀ B, Reach G BG B →
      Solves D.subGraph BH ⟨r, D.S_r⟩ ∨
      (Reach D.subGraph BH (fun x => B x.1) ∧ ∀ v, ¬ D.S v → B v = 1) := by
    intro B hr
    induction hr with
    | refl =>
      right; refine ⟨?_, fun v nv => by simp [BG, nv]⟩
      have heq : (fun x : {v // D.S v} => BG x.1) = BH := funext fun x => by simp [BG, x.2]
      rw [heq]; exact Reach.refl BH
    | @tail B₁ B₂ _ hst ih =>
      rcases ih with hsol | ⟨hrH, hout⟩
      · exact .inl hsol
      · obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
        have hSu : D.S u := Classical.byContradiction fun nu => by have := hout u nu; omega
        by_cases hSv : D.S v
        · right
          refine ⟨hrH.tail ⟨⟨u, hSu⟩, ⟨v, hSv⟩, huv, hu2, hbu, hbv, fun x xu xv =>
            hrest x.1 (fun e => xu (Subtype.ext e)) (fun e => xv (Subtype.ext e))⟩, fun x nx => ?_⟩
          have xu : x ≠ u := fun e => nx (e ▸ hSu)
          have xv : x ≠ v := fun e => nx (e ▸ hSv)
          rw [hrest x xu xv, hout x nx]
        · have ov : D.O v := Classical.byContradiction fun no => by
            rcases D.only_zero v ((D.not_O_iff_zero v).1 no) with rfl | rfl | rfl | rfl | rfl
            · exact hSv D.S_r
            · exact hSv D.S_w1
            · exact hSv D.S_w2
            · exact hSv D.S_w3
            · exact hSv D.S_z
          have nka_v : ¬ D.K_all v := fun h => hSv (.inl h)
          have hSu' := hSu
          rcases hSu' with ku | oz | ur | ud | uz
          · exfalso; apply hSv; left
            rcases ku with j | j | j
            · exact .inl (j.tail huv ov)
            · exact .inr (.inl (j.tail huv ov))
            · exact .inr (.inr (j.tail huv ov))
          · exfalso; exact hSv (.inr (.inl ⟨⟨ov, nka_v⟩, oz.2.tail huv (.inr ⟨ov, nka_v⟩)⟩))
          · subst u; left; exact ⟨fun x => B₁ x.1, hrH, by dsimp; omega⟩
          · left
            have hur : D.subGraph.adj ⟨u, hSu⟩ ⟨r, D.S_r⟩ := D.allD_adj_r ud
            exact ⟨hop (fun x => B₁ x.1) ⟨u, hSu⟩ ⟨r, D.S_r⟩, hrH.tail (hop_step hur hu2), by
              have ne : (⟨r, D.S_r⟩ : {v // D.S v}) ≠ ⟨u, hSu⟩ := fun e =>
                G.irrefl _ (by have e' : r = u := congrArg Subtype.val e; exact e' ▸ D.allD_adj_r ud)
              simp [hop, ne]⟩
          · subst u; exfalso
            exact hSv (.inr (.inl ⟨⟨ov, nka_v⟩, (Join.refl (.inl rfl)).tail huv (.inr ⟨ov, nka_v⟩)⟩))
  rcases hind B' hreach with hsol | ⟨hrH, _⟩
  · exact hsol
  · exact ⟨fun x => B' x.1, hrH, hbr⟩

theorem subGraph_delivers {BH : Board {v // D.S v}} {BG : Board V} {t : {v // D.S v}} {k : Nat}
    (hle : ∀ x : {v // D.S v}, BH x ≤ BG x.1) (hd : Delivers D.subGraph BH t k) :
    Delivers G BG t.1 k := by
  classical
  obtain ⟨B', hr, hbt⟩ := hd
  have hlift : ∀ B, Reach D.subGraph BH B → ∃ BG', Reach G BG BG' ∧ ∀ x : {v // D.S v}, B x ≤ BG' x.1 := by
    intro B hr'
    induction hr' with
    | refl => exact ⟨BG, Reach.refl BG, hle⟩
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨BG₁, hrG, hle₁⟩ := ih
      obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
      have huvG : G.adj u.1 v.1 := huv
      have huG : 2 ≤ BG₁ u.1 := Nat.le_trans hu2 (hle₁ u)
      refine ⟨hop BG₁ u.1 v.1, hrG.tail (hop_step huvG huG), fun x => ?_⟩
      by_cases xu : x = u
      · subst x; have := hle₁ u; simp [hop]; omega
      · by_cases xv : x = v
        · subst x; have ne : v.1 ≠ u.1 := fun e => G.irrefl _ (e ▸ huvG)
          have := hle₁ v; simp [hop, ne]; omega
        · have ne1 : x.1 ≠ u.1 := fun e => xu (Subtype.ext e)
          have ne2 : x.1 ≠ v.1 := fun e => xv (Subtype.ext e)
          rw [hrest x xu xv]; simp [hop, ne1, ne2]; exact hle₁ x
  obtain ⟨BG', hrG, hle'⟩ := hlift B' hr
  exact ⟨BG', hrG, Nat.le_trans hbt (hle' t)⟩

abbrev Z_reaches (D : FFFs G r C) (t : V) : Prop := G.adj D.z t ∨ ∃ u, D.O_z u ∧ G.adj u t

theorem Z_reaches_send {t : V} (hz : D.Z_reaches t) (tz : t ≠ D.z) (nt : ¬ D.O_z t) :
    Can G (onSet D.O_z ⊞ single D.z 2) (single t 1) := by
  rcases hz with zt | ⟨u, hu, ut⟩
  · exact (Can.move zt).more fun v => by simp only [addBoard]; omega
  · have uz : u ≠ D.z := (D.O_ne_zeros hu.1.1).2.2.2.2
    obtain ⟨y, zy, jy⟩ := hu.2.leave_last uz.symm
    have hstep : ∀ {b}, Join G (fun x => (x = D.z ∨ D.O_rest x) ∧ x ≠ D.z) y b → Join G D.O_z y b ∧ D.O_z b := by
      intro b j
      induction j with
      | refl h =>
        have hy : D.O_z y := ⟨h.1.resolve_left h.2, (Join.refl (.inl rfl)).tail zy (.inr (h.1.resolve_left h.2))⟩
        exact ⟨.refl hy, hy⟩
      | @tail c d _ hcd hd ih =>
        have hd' : D.O_z d := ⟨hd.1.resolve_left hd.2, ih.2.2.tail hcd (.inr (hd.1.resolve_left hd.2))⟩
        exact ⟨ih.1.tail hcd hd', hd'⟩
    exact (((Can.move zy).left (onSet D.O_z)).more fun v => by simp only [addBoard]; omega).trans
      ((D.send_one_from_extra (hstep jy).1 ut nt).more fun v => by simp only [addBoard]; omega)

end FFFs
end Seven
#print axioms Seven.nuclear_cut_or_z2
#print axioms Seven.cut_and_z_comp_contradiction
#print axioms Seven.z_three_comps_contradiction
#print axioms Seven.z_cut_qz_contradiction
#print axioms Seven.FFFs.subGraph_upN
