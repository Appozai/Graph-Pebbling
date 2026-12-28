import SevenLeafSixSixA1

/-! # Shape `6A` (`FFHH`) — Part 2: `case_c_eq_h1`, `case_c_eq_h2`, `case_c_generic`, and `FFHH.delivers_two`

    Completes the universal proof of Shape `6A` (`FFHH.delivers_two : Delivers G C r 2`):
    1. Section 1: `case_h1_q_ne_h1_contradiction` (6-zero `L` with parity-augmented `Psi ≤ 4`) and
       `FFHH.R_flow_c_w3` / `FFHH.R_flow_c_w4` (`Can (onSet R ⊞ P₃₄) (single c 1 ⊞ single w₃/w₄ 1)`).
    2. Section 2: `FFHH.case_c_eq_h1` and `FFHH.case_c_eq_h2` (`swap12`).
    3. Section 3: `FFHH.case_c_generic` (`c ∉ {h₁, h₂, h₃, h₄}`).
    4. Section 4: `FFHH.delivers_two`. -/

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

/-! ## Section 1: Standalone Potential Lemma (`case_h1_q_ne_h1_contradiction`) & `R_flow_c_w3/4` -/

private theorem total_zero_6a2 (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

private theorem total_ones_6a2 : total G.verts (fun _ => 1) = G.order := by
  change total G.verts (fun _ => 1) = G.verts.length
  induction G.verts with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]; omega

private theorem can_of_step_6a2 {A B : Board V} (h : Step G A B) : Can G A B :=
  ⟨B, Reach.tail (Reach.refl A) h, fun _ => Nat.le_refl _⟩

private theorem step_eq_hop_6a2 {B₁ B₂ : Board V} (hst : Step G B₁ B₂) :
    ∃ u v, G.adj u v ∧ 2 ≤ B₁ u ∧ B₂ = hop B₁ u v := by
  rcases hst with ⟨u, v, huv, hu, h1, h2, h3⟩
  refine ⟨u, v, huv, hu, funext fun x => ?_⟩
  by_cases xu : x = u
  · subst xu; simp [hop]; omega
  · by_cases xv : x = v
    · subst xv; simp [hop, xu, h2]
    · simp [hop, xu, xv, h3 x xu xv]

private theorem total_hop_step_6a2 (B : Board V) {u v : V} (uv : u ≠ v) (f : V → Nat → Nat) :
    total G.verts (fun x => f x (hop B u v x)) + f u (B u) + f v (B v) =
    total G.verts (fun x => f x (B x)) + f u (B u - 2) + f v (B v + 1) := by
  have h1 : ∀ (xs : List V) (p q : V → Nat) (a b : V),
      xs.Nodup → a ∈ xs → b ∈ xs → a ≠ b → (∀ x, x ∈ xs → x ≠ a → x ≠ b → p x = q x) →
      total xs p + q a + q b = total xs q + p a + p b := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ ha; simp at ha
    | cons c xs ih =>
      intro p q a b nd ha hb ab heq
      rw [List.nodup_cons] at nd
      simp only [total]
      by_cases ca : c = a
      · subst ca
        have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left ab.symm
        have h1 : total xs p + q b = total xs q + p b := by
          have aux : ∀ (ys : List V), ys.Nodup → b ∈ ys → (∀ x, x ∈ ys → x ≠ b → p x = q x) →
              total ys p + q b = total ys q + p b := by
            intro ys
            induction ys with
            | nil => intro _ h; simp at h
            | cons d ys ihy =>
              intro ndy hby hpy
              rw [List.nodup_cons] at ndy; simp only [total]
              by_cases db : d = b
              · subst db
                have hr : total ys p = total ys q := total_congr fun x hx =>
                  hpy x (List.mem_cons_of_mem _ hx) fun e => ndy.1 (e ▸ hx)
                omega
              · have hby' : b ∈ ys := (List.mem_cons.1 hby).resolve_left (Ne.symm db)
                have hd : p d = q d := hpy d (List.mem_cons_self ..) db
                have := ihy ndy.2 hby' fun x hx xb => hpy x (List.mem_cons_of_mem _ hx) xb
                omega
          exact aux xs nd.2 hb' fun x hx xb => heq x (List.mem_cons_of_mem _ hx) (fun e => nd.1 (e ▸ hx)) xb
        omega
      · by_cases cb : c = b
        · subst cb
          have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left ab
          have h1 : total xs p + q a = total xs q + p a := by
            have aux : ∀ (ys : List V), ys.Nodup → a ∈ ys → (∀ x, x ∈ ys → x ≠ a → p x = q x) →
                total ys p + q a = total ys q + p a := by
              intro ys
              induction ys with
              | nil => intro _ h; simp at h
              | cons d ys ihy =>
                intro ndy hay hpy
                rw [List.nodup_cons] at ndy; simp only [total]
                by_cases da : d = a
                · subst da
                  have hr : total ys p = total ys q := total_congr fun x hx =>
                    hpy x (List.mem_cons_of_mem _ hx) fun e => ndy.1 (e ▸ hx)
                  omega
                · have hay' : a ∈ ys := (List.mem_cons.1 hay).resolve_left (Ne.symm da)
                  have hd : p d = q d := hpy d (List.mem_cons_self ..) da
                  have := ihy ndy.2 hay' fun x hx xa => hpy x (List.mem_cons_of_mem _ hx) xa
                  omega
            exact aux xs nd.2 ha' fun x hx xa => heq x (List.mem_cons_of_mem _ hx) xa (fun e => nd.1 (e ▸ hx))
          omega
        · have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm ca)
          have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left (Ne.symm cb)
          have hc : p c = q c := heq c (List.mem_cons_self ..) ca cb
          have := ih p q a b nd.2 ha' hb' ab fun x hx xa xb => heq x (List.mem_cons_of_mem _ hx) xa xb
          omega
  have h := h1 G.verts (fun x => f x (hop B u v x)) (fun x => f x (B x)) u v G.nodup
    (G.complete u) (G.complete v) uv fun x _ xu xv => by simp [hop, xu, xv]
  have hu : hop B u v u = B u - 2 := by simp [hop]
  have hv : hop B u v v = B v + 1 := by simp [hop, uv.symm]
  rw [hu, hv] at h; exact h

/-- **6-zero `L` contradiction for `c = h₁`, `q ≠ h₁`:**
    `Zero = {r, w₁, w₂, w₃, w₄, q}`, `L = onSet (V \ Zero) + P₃₄ + single a₂ 2`.
    Subtraction-free invariant: `B r = 0 ∧ B w₁ ≤ 1 ∧ B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧
      Psi B ≤ 4 ∧ ((EM B + B q) % 2 = 0 → Psi B ≤ 3) ∧
      Can (onSet R ⊞ P₃₄ ⊞ single h₁ 1) (MR B) ∧
      Can (onSet M₂ ⊞ single a₂ 2 ⊞ single q 1) (MM B)`! -/
theorem case_h1_q_ne_h1_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ h₁ q a₂ : V} {R M₂ : V → Prop} {P₃₄ : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r) (dhq : h₁ ≠ q)
    (hsubR : ∀ v, R v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubM : ∀ v, M₂ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hh1 : h₁ ≠ r ∧ h₁ ≠ w₁ ∧ h₁ ≠ w₂ ∧ h₁ ≠ w₃ ∧ h₁ ≠ w₄ ∧ ¬ R h₁ ∧ ¬ M₂ h₁)
    (hq : q ≠ r ∧ q ≠ w₁ ∧ q ≠ w₂ ∧ q ≠ w₃ ∧ q ≠ w₄ ∧ ¬ R q ∧ ¬ M₂ q)
    (disjRM : ∀ v, R v → ¬ M₂ v)
    (hP3_supp : ∀ v, 1 ≤ P₃₄ v → R v) (hP3_four : mass G P₃₄ = 4) (hP3_ev : ∀ v, P₃₄ v % 2 = 0)
    (ha2 : M₂ a₂)
    (exR : ∀ u v, R u → G.adj u v → R v ∨ v = h₁ ∨ v = w₃ ∨ v = w₄)
    (exM : ∀ u v, M₂ u → G.adj u v → M₂ v ∨ v = q ∨ v = w₂)
    (exh1 : ∀ v, G.adj h₁ v → v ≠ r ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (exq : ∀ v, G.adj q v → v ≠ r ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (exMid : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ → ¬ R u → ¬ M₂ u → u ≠ h₁ → u ≠ q →
      G.adj u v → v ≠ r ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hno3 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single h₁ 1) w₃ 2)
    (hno4 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single h₁ 1) w₄ 2)
    (hno2 : ¬ Delivers G (onSet M₂ ⊞ single a₂ 2 ⊞ single q 1) w₂ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = q
  let Kmid : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ R v ∧ ¬ M₂ v ∧ v ≠ h₁ ∧ v ≠ q
  let L : Board V := fun v => (if Zero v then 0 else 1) + P₃₄ v + single a₂ 2 v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 6 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = q then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hq.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hq.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hq.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hq.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hq.2.2.2.2.1.symm]
          by_cases e5 : v = q; · subst v; simp [Zero, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1]
          simp [Zero, e0, e1, e2, e3, e4, e5]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6a2
    unfold mass at hP3_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₃₄ v + single a₂ 2 v) = G.order
    rw [total_add, total_add]
    have ma : total G.verts (single a₂ 2) = 2 := mass_single (G := G) a₂ 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let fR : V → Nat → Nat := fun x n => if R x then n / 2 else 0
  let fM : V → Nat → Nat := fun x n => if M₂ x then n / 2 else 0
  let fK : V → Nat → Nat := fun x n => if Kmid x then n - 1 else 0
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let EM : Board V → Nat := fun B => total G.verts (fun x => fM x (B x))
  let EK : Board V → Nat := fun B => total G.verts (fun x => fK x (B x))
  let Psi : Board V → Nat := fun B => 2 * B w₁ + EM B + B q + 2 * EK B + B h₁ + ER B
  let MR : Board V → Board V := fun B x =>
    if R x then B x else if x = h₁ then B h₁ + (EM B + B q) / 2 + EK B else if x = w₃ ∨ x = w₄ then B x else 0
  let MM : Board V → Board V := fun B x =>
    if M₂ x then B x else if x = q then B q + EK B + (B h₁ + ER B) / 2 else if x = w₂ then B x else 0
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ ≤ 1 ∧ B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧
      Psi B ≤ 4 ∧ ((EM B + B q) % 2 = 0 → Psi B ≤ 3) ∧
      Can G (onSet R ⊞ P₃₄ ⊞ single h₁ 1) (MR B) ∧
      Can G (onSet M₂ ⊞ single a₂ 2 ⊞ single q 1) (MM B) := by
    intro B hr
    induction hr with
    | refl =>
      have hER0 : ER L = 2 := by
        have h1 : total G.verts (fun x => fR x (L x)) = total G.verts (fun x => P₃₄ x / 2) :=
          total_congr fun x _ => by
            by_cases rx : R x
            · have hr0 := hsubR x rx; have xq : x ≠ q := fun e => hq.2.2.2.2.2.1 (e ▸ rx)
              have xa : x ≠ a₂ := fun e => disjRM x rx (e ▸ ha2)
              have nz : ¬ Zero x := fun hz => by
                rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hr0.1 rfl
                · exact hr0.2.1 rfl
                · exact hr0.2.2.1 rfl
                · exact hr0.2.2.2.1 rfl
                · exact hr0.2.2.2.2 rfl
                · exact xq rfl
              have ev := hP3_ev x; simp [fR, L, rx, nz, single, xa]; omega
            · have pz : P₃₄ x = 0 := Classical.byContradiction fun h => rx (hP3_supp x (by omega))
              simp [fR, rx, pz]
        have h2 : total G.verts (fun x => P₃₄ x / 2) + total G.verts (fun x => P₃₄ x / 2) = total G.verts P₃₄ := by
          rw [← total_add]; exact total_congr fun x _ => by have := hP3_ev x; omega
        unfold mass at hP3_four; dsimp only [ER]; omega
      have hEM0 : EM L = 1 := by
        have h1 : total G.verts (fun x => fM x (L x)) = total G.verts (fun x => if x = a₂ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases xa : x = a₂
            · subst x; have hm0 := hsubM a₂ ha2; have aq : a₂ ≠ q := fun e => hq.2.2.2.2.2.2 (e ▸ ha2)
              have nz : ¬ Zero a₂ := fun hz => by
                rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hm0.1 rfl
                · exact hm0.2.1 rfl
                · exact hm0.2.2.1 rfl
                · exact hm0.2.2.2.1 rfl
                · exact hm0.2.2.2.2 rfl
                · exact aq rfl
              have pz : P₃₄ a₂ = 0 := Classical.byContradiction fun h => disjRM a₂ (hP3_supp a₂ (by omega)) ha2
              simp [fM, L, ha2, nz, pz, single]
            · by_cases mx : M₂ x
              · have hm0 := hsubM x mx; have xq : x ≠ q := fun e => hq.2.2.2.2.2.2 (e ▸ mx)
                have nz : ¬ Zero x := fun hz => by
                  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hm0.1 rfl
                  · exact hm0.2.1 rfl
                  · exact hm0.2.2.1 rfl
                  · exact hm0.2.2.2.1 rfl
                  · exact hm0.2.2.2.2 rfl
                  · exact xq rfl
                have pz : P₃₄ x = 0 := Classical.byContradiction fun h => disjRM x (hP3_supp x (by omega)) mx
                simp [fM, L, mx, nz, pz, single, xa]
              · simp [fM, mx, xa]
        dsimp only [EM]; rw [h1, total_ite_eq G.nodup (G.complete a₂)]
      have hEK0 : EK L = 0 := by
        have h1 : total G.verts (fun x => fK x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases kx : Kmid x
            · have pz : P₃₄ x = 0 := Classical.byContradiction fun h => kx.2.2.2.2.2.1 (hP3_supp x (by omega))
              have xa : x ≠ a₂ := fun e => kx.2.2.2.2.2.2.1 (e ▸ ha2)
              have nz : ¬ Zero x := fun hz => by
                rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
                · exact kx.1 rfl
                · exact kx.2.1 rfl
                · exact kx.2.2.1 rfl
                · exact kx.2.2.2.1 rfl
                · exact kx.2.2.2.2.1 rfl
                · exact kx.2.2.2.2.2.2.2.2 rfl
              simp [fK, L, kx, nz, pz, single, xa]
            · simp [fK, kx]
        dsimp only [EK]; rw [h1, total_zero_6a2]
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have nr : ¬ R z := fun rz => by
          have h := hsubR z rz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact h.1 rfl
          · exact h.2.1 rfl
          · exact h.2.2.1 rfl
          · exact h.2.2.2.1 rfl
          · exact h.2.2.2.2 rfl
          · exact hq.2.2.2.2.2.1 rz
        have nm : ¬ M₂ z := fun mz => by
          have h := hsubM z mz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact h.1 rfl
          · exact h.2.1 rfl
          · exact h.2.2.1 rfl
          · exact h.2.2.2.1 rfl
          · exact h.2.2.2.2 rfl
          · exact hq.2.2.2.2.2.2 mz
        have pz : P₃₄ z = 0 := Classical.byContradiction fun h => nr (hP3_supp z (by omega))
        have za : z ≠ a₂ := fun e => nm (e ▸ ha2)
        simp [L, hz, pz, single, za]
      have hLh1 : L h₁ = 1 := by
        have nz : ¬ Zero h₁ := fun hz => by
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hh1.1 rfl
          · exact hh1.2.1 rfl
          · exact hh1.2.2.1 rfl
          · exact hh1.2.2.2.1 rfl
          · exact hh1.2.2.2.2.1 rfl
          · exact dhq rfl
        have pz : P₃₄ h₁ = 0 := Classical.byContradiction fun h => hh1.2.2.2.2.2.1 (hP3_supp h₁ (by omega))
        have ha : h₁ ≠ a₂ := fun e => hh1.2.2.2.2.2.2 (e ▸ ha2)
        simp [L, nz, pz, single, ha]
      have hLr := hLz r (.inl rfl); have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl))); have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLw4 := hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl))))); have hLq := hLz q (.inr (.inr (.inr (.inr (.inr rfl)))))
      refine ⟨hLr, by omega, by omega, by omega, by omega, by dsimp only [Psi]; omega,
        by dsimp only [Psi]; omega, ?_, ?_⟩
      · exact (Can.refl _).less fun x => by
          by_cases rx : R x
          · have hr0 := hsubR x rx; have xq : x ≠ q := fun e => hq.2.2.2.2.2.1 (e ▸ rx)
            have xa : x ≠ a₂ := fun e => disjRM x rx (e ▸ ha2)
            have nz : ¬ Zero x := fun hz => by
              rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hr0.1 rfl
              · exact hr0.2.1 rfl
              · exact hr0.2.2.1 rfl
              · exact hr0.2.2.2.1 rfl
              · exact hr0.2.2.2.2 rfl
              · exact xq rfl
            simp [MR, L, rx, nz, addBoard, onSet, single, xa]
          · by_cases xh : x = h₁
            · subst x; simp [MR, rx, hLh1, hEM0, hLq, hEK0, addBoard, onSet, single]
            · by_cases xw : x = w₃ ∨ x = w₄
              · rcases xw with rfl | rfl <;> simp [MR, rx, xh, hLw3, hLw4]
              · simp [MR, rx, xh, xw]
      · exact (Can.refl _).less fun x => by
          by_cases mx : M₂ x
          · have hm0 := hsubM x mx; have xq : x ≠ q := fun e => hq.2.2.2.2.2.2 (e ▸ mx)
            have nz : ¬ Zero x := fun hz => by
              rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hm0.1 rfl
              · exact hm0.2.1 rfl
              · exact hm0.2.2.1 rfl
              · exact hm0.2.2.2.1 rfl
              · exact hm0.2.2.2.2 rfl
              · exact xq rfl
            have pz : P₃₄ x = 0 := Classical.byContradiction fun h => disjRM x (hP3_supp x (by omega)) mx
            simp [MM, L, mx, nz, pz, addBoard, onSet, single]
          · by_cases xq : x = q
            · subst x; simp [MM, mx, hLq, hEK0, hLh1, hER0, addBoard, onSet, single]
            · by_cases xw : x = w₂
              · subst x; simp [MM, mx, xq, hLw2]
              · simp [MM, mx, xq, xw]
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6a2 hst
      obtain ⟨hBr, hw1, hw2, hw3, hw4, hPsi, hPar, hcanR, hcanM⟩ := ih
      have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
      have hu_nr : u ≠ r := fun e => by subst e; omega
      have hu_nw1 : u ≠ w₁ := fun e => by subst e; omega
      have hu_nw2 : u ≠ w₂ := fun e => by subst e; omega
      have hu_nw3 : u ≠ w₃ := fun e => by subst e; omega
      have hu_nw4 : u ≠ w₄ := fun e => by subst e; omega
      have hER_s : ER (hop B₁ u v) + fR u (B₁ u) + fR v (B₁ v) = ER B₁ + fR u (B₁ u - 2) + fR v (B₁ v + 1) :=
        total_hop_step_6a2 (G := G) B₁ uv fR
      have hEM_s : EM (hop B₁ u v) + fM u (B₁ u) + fM v (B₁ v) = EM B₁ + fM u (B₁ u - 2) + fM v (B₁ v + 1) :=
        total_hop_step_6a2 (G := G) B₁ uv fM
      have hEK_s : EK (hop B₁ u v) + fK u (B₁ u) + fK v (B₁ v) = EK B₁ + fK u (B₁ u - 2) + fK v (B₁ v + 1) :=
        total_hop_step_6a2 (G := G) B₁ uv fK
      have hv_nr : v ≠ r := by
        by_cases uR : R u
        · rcases exR u v uR huv with vR | rfl | rfl | rfl
          · exact (hsubR v vR).1
          · exact hh1.1
          · exact wr₃
          · exact wr₄
        by_cases uM : M₂ u
        · rcases exM u v uM huv with vM | rfl | rfl
          · exact (hsubM v vM).1
          · exact hq.1
          · exact wr₂
        by_cases uh : u = h₁; · exact (exh1 v (uh ▸ huv)).1
        by_cases uq : u = q; · exact (exq v (uq ▸ huv)).1
        exact (exMid u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 uR uM uh uq huv).1
      have hBr' : hop B₁ u v r = 0 := by simp [hop, hu_nr.symm, hv_nr.symm, hBr]
      have hcore : Psi (hop B₁ u v) ≤ 4 ∧
          ((EM (hop B₁ u v) + hop B₁ u v q) % 2 = 0 → Psi (hop B₁ u v) ≤ 3) ∧
          Can G (onSet R ⊞ P₃₄ ⊞ single h₁ 1) (MR (hop B₁ u v)) ∧
          Can G (onSet M₂ ⊞ single a₂ 2 ⊞ single q 1) (MM (hop B₁ u v)) := by
        by_cases uR : R u
        · have nuM : ¬ M₂ u := disjRM u uR
          have nuK : ¬ Kmid u := fun k => k.2.2.2.2.2.1 uR
          have uh : u ≠ h₁ := fun e => hh1.2.2.2.2.2.1 (e ▸ uR)
          have uq : u ≠ q := fun e => hq.2.2.2.2.2.1 (e ▸ uR)
          have hnv : ¬ M₂ v ∧ ¬ Kmid v ∧ v ≠ q ∧ v ≠ w₁ ∧ v ≠ w₂ := by
            rcases exR u v uR huv with vR | hv | hv | hv
            · exact ⟨disjRM v vR, fun k => k.2.2.2.2.2.1 vR, fun e => hq.2.2.2.2.2.1 (e ▸ vR), (hsubR v vR).2.1, (hsubR v vR).2.2.1⟩
            · subst v; exact ⟨hh1.2.2.2.2.2.2, fun k => k.2.2.2.2.2.2.2.1 rfl, dhq, hh1.2.1, hh1.2.2.1⟩
            · subst v; exact ⟨fun h => (hsubM w₃ h).2.2.2.1 rfl, fun k => k.2.2.2.1 rfl, hq.2.2.2.1.symm, dw₁₃.symm, dw₂₃.symm⟩
            · subst v; exact ⟨fun h => (hsubM w₄ h).2.2.2.2 rfl, fun k => k.2.2.2.2.1 rfl, hq.2.2.2.2.1.symm, dw₁₄.symm, dw₂₄.symm⟩
          have hEM_eq : EM (hop B₁ u v) = EM B₁ := by simp only [fM, if_neg nuM, if_neg hnv.1] at hEM_s; omega
          have hEK_eq : EK (hop B₁ u v) = EK B₁ := by simp only [fK, if_neg nuK, if_neg hnv.2.1] at hEK_s; omega
          have hq_eq : hop B₁ u v q = B₁ q := by simp [hop, uq.symm, hnv.2.2.1.symm]
          have hw1_eq : hop B₁ u v w₁ = B₁ w₁ := by simp [hop, hu_nw1.symm, hnv.2.2.2.1.symm]
          have hw2_eq : hop B₁ u v w₂ = B₁ w₂ := by simp [hop, hu_nw2.symm, hnv.2.2.2.2.symm]
          have hER_h1 : ER (hop B₁ u v) + hop B₁ u v h₁ ≤ ER B₁ + B₁ h₁ := by
            rcases exR u v uR huv with vR | hv | hv | hv
            · have vh : v ≠ h₁ := fun e => hh1.2.2.2.2.2.1 (e ▸ vR)
              have hh : hop B₁ u v h₁ = B₁ h₁ := by simp [hop, uh.symm, vh.symm]
              simp only [fR, if_pos uR, if_pos vR] at hER_s; omega
            · subst v; have hh : hop B₁ u h₁ h₁ = B₁ h₁ + 1 := by simp [hop, uh.symm]
              simp only [fR, if_pos uR, if_neg hh1.2.2.2.2.2.1] at hER_s; omega
            · subst v; have hh : hop B₁ u w₃ h₁ = B₁ h₁ := by simp [hop, uh.symm, hh1.2.2.2.1]
              simp only [fR, if_pos uR, if_neg (fun h => (hsubR w₃ h).2.2.2.1 rfl)] at hER_s; omega
            · subst v; have hh : hop B₁ u w₄ h₁ = B₁ h₁ := by simp [hop, uh.symm, hh1.2.2.2.2.1]
              simp only [fR, if_pos uR, if_neg (fun h => (hsubR w₄ h).2.2.2.2 rfl)] at hER_s; omega
          refine ⟨by dsimp only [Psi] at hPsi ⊢; omega, fun hp => by dsimp only [Psi] at hPar ⊢; omega, ?_, ?_⟩
          · refine (hcanR.trans (can_of_step_6a2 (hop_step huv (by simp [MR, uR]; omega)))).less fun x => ?_
            by_cases xu : x = u; · subst x; simp [MR, hop, uR]
            by_cases xv : x = v
            · subst x
              rcases exR u v uR huv with vR | hv | hv | hv
              · simp [MR, hop, xu, vR]
              · subst v; have hh : hop B₁ u h₁ h₁ = B₁ h₁ + 1 := by simp [hop, uh.symm]
                simp only [MR, if_neg hh1.2.2.2.2.2.1, ite_true, hEM_eq, hq_eq, hEK_eq, hh]
                simp only [hop, if_neg uh.symm, ite_true, MR, if_neg hh1.2.2.2.2.2.1]; omega
              · subst v; simp [MR, hop, xu, fun h => (hsubR w₃ h).2.2.2.1 rfl, hh1.2.2.2.1.symm]
              · subst v; simp [MR, hop, xu, fun h => (hsubR w₄ h).2.2.2.2 rfl, hh1.2.2.2.2.1.symm]
            · by_cases xR : R x; · simp [MR, hop, xu, xv, xR]
              by_cases xh : x = h₁
              · subst x; have hh : hop B₁ u v h₁ = B₁ h₁ := by simp [hop, xu, xv]
                simp only [MR, if_neg xR, ite_true, hEM_eq, hq_eq, hEK_eq, hh]
                simp only [hop, if_neg xu, if_neg xv, MR, if_neg xR, ite_true]; omega
              by_cases xw : x = w₃ ∨ x = w₄
              · simp [MR, hop, xu, xv, xR, xh, xw]
              · simp [MR, xR, xh, xw]
          · refine hcanM.less fun x => ?_
            by_cases xM : M₂ x
            · have xu : x ≠ u := fun e => nuM (e ▸ xM)
              have xv : x ≠ v := fun e => hnv.1 (e ▸ xM)
              simp [MM, hop, xM, xu, xv]
            · by_cases xq : x = q; · subst x; simp [MM, xM, hq_eq, hEK_eq]; omega
              by_cases xw : x = w₂; · subst x; simp [MM, xM, xq, hw2_eq]
              simp [MM, xM, xq, xw]
        by_cases uM : M₂ u
        · have nuK : ¬ Kmid u := fun k => k.2.2.2.2.2.2.1 uM
          have uh : u ≠ h₁ := fun e => hh1.2.2.2.2.2.2 (e ▸ uM)
          have uq : u ≠ q := fun e => hq.2.2.2.2.2.2 (e ▸ uM)
          have hnv : ¬ R v ∧ ¬ Kmid v ∧ v ≠ h₁ ∧ v ≠ w₁ ∧ v ≠ w₃ ∧ v ≠ w₄ := by
            rcases exM u v uM huv with vM | hv | hv
            · exact ⟨fun r' => disjRM v r' vM, fun k => k.2.2.2.2.2.2.1 vM, fun e => hh1.2.2.2.2.2.2 (e ▸ vM), (hsubM v vM).2.1, (hsubM v vM).2.2.2.1, (hsubM v vM).2.2.2.2⟩
            · subst v; exact ⟨hq.2.2.2.2.2.1, fun k => k.2.2.2.2.2.2.2.2 rfl, dhq.symm, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩
            · subst v; exact ⟨fun h => (hsubR w₂ h).2.2.1 rfl, fun k => k.2.2.1 rfl, hh1.2.2.1.symm, dw₁₂.symm, dw₂₃, dw₂₄⟩
          have hER_eq : ER (hop B₁ u v) = ER B₁ := by simp only [fR, if_neg uR, if_neg hnv.1] at hER_s; omega
          have hEK_eq : EK (hop B₁ u v) = EK B₁ := by simp only [fK, if_neg nuK, if_neg hnv.2.1] at hEK_s; omega
          have hh1_eq : hop B₁ u v h₁ = B₁ h₁ := by simp [hop, uh.symm, hnv.2.2.1.symm]
          have hw1_eq : hop B₁ u v w₁ = B₁ w₁ := by simp [hop, hu_nw1.symm, hnv.2.2.2.1.symm]
          have hw3_eq : hop B₁ u v w₃ = B₁ w₃ := by simp [hop, hu_nw3.symm, hnv.2.2.2.2.1.symm]
          have hw4_eq : hop B₁ u v w₄ = B₁ w₄ := by simp [hop, hu_nw4.symm, hnv.2.2.2.2.2.symm]
          have hEM_q : EM (hop B₁ u v) + hop B₁ u v q = EM B₁ + B₁ q ∨
              EM (hop B₁ u v) + hop B₁ u v q + 1 = EM B₁ + B₁ q := by
            rcases exM u v uM huv with vM | hv | hv
            · have vq : v ≠ q := fun e => hq.2.2.2.2.2.2 (e ▸ vM)
              have hq_eq : hop B₁ u v q = B₁ q := by simp [hop, uq.symm, vq.symm]
              simp only [fM, if_pos uM, if_pos vM] at hEM_s; omega
            · subst v; have hq_s : hop B₁ u q q = B₁ q + 1 := by simp [hop, uq.symm]
              simp only [fM, if_pos uM, if_neg hq.2.2.2.2.2.2] at hEM_s; omega
            · subst v; have hq_eq : hop B₁ u w₂ q = B₁ q := by simp [hop, uq.symm, hq.2.2.1]
              simp only [fM, if_pos uM, if_neg (fun h => (hsubM w₂ h).2.2.1 rfl)] at hEM_s; omega
          refine ⟨by dsimp only [Psi] at hPsi ⊢; omega, fun hp => by dsimp only [Psi] at hPsi hPar ⊢; rcases hEM_q with heq | hdrop <;> omega, ?_, ?_⟩
          · refine hcanR.less fun x => ?_
            by_cases xR : R x
            · have xu : x ≠ u := fun e => uR (e ▸ xR)
              have xv : x ≠ v := fun e => hnv.1 (e ▸ xR)
              simp [MR, hop, xR, xu, xv]
            · by_cases xh : x = h₁; · subst x; simp [MR, xR, hh1_eq, hEK_eq]; omega
              by_cases xw : x = w₃ ∨ x = w₄
              · rcases xw with rfl | rfl <;> simp [MR, xR, xh, hw3_eq, hw4_eq]
              · simp [MR, xR, xh, xw]
          · refine (hcanM.trans (can_of_step_6a2 (hop_step huv (by simp [MM, uM]; omega)))).less fun x => ?_
            by_cases xu : x = u; · subst x; simp [MM, hop, uM]
            by_cases xv : x = v
            · subst x
              rcases exM u v uM huv with vM | hv | hv
              · simp [MM, hop, xu, vM]
              · subst v; have hq_s : hop B₁ u q q = B₁ q + 1 := by simp [hop, uq.symm]
                simp only [MM, if_neg hq.2.2.2.2.2.2, ite_true, hq_s, hEK_eq, hh1_eq, hER_eq]
                simp only [hop, if_neg uq.symm, ite_true, MM, if_neg hq.2.2.2.2.2.2]; omega
              · subst v; simp [MM, hop, xu, fun h => (hsubM w₂ h).2.2.1 rfl, hq.2.2.1.symm]
            · by_cases xM : M₂ x; · simp [MM, hop, xu, xv, xM]
              by_cases xq : x = q
              · subst x; have hq_eq : hop B₁ u v q = B₁ q := by simp [hop, xu, xv]
                simp only [MM, if_neg xM, ite_true, hq_eq, hEK_eq, hh1_eq, hER_eq]
                simp only [hop, if_neg xu, if_neg xv, MM, if_neg xM, ite_true]; omega
              by_cases xw : x = w₂
              · subst x; simp [MM, hop, xu, xv, xM, xq]
              · simp [MM, xM, xq, xw]
        by_cases uh : u = h₁
        · subst u
          have hex := exh1 v huv
          have nuK : ¬ Kmid h₁ := fun k => k.2.2.2.2.2.2.2.1 rfl
          have nvM : ¬ M₂ v := fun vM => by
            rcases exM v h₁ vM (G.symm huv) with h | h | h
            · exact hh1.2.2.2.2.2.2 h
            · exact dhq h
            · exact hh1.2.2.1 h
          have hEM_eq : EM (hop B₁ h₁ v) = EM B₁ := by simp only [fM, if_neg uM, if_neg nvM] at hEM_s; omega
          have hh1_d : hop B₁ h₁ v h₁ = B₁ h₁ - 2 := by simp [hop]
          have hw2_eq : hop B₁ h₁ v w₂ = B₁ w₂ := by simp [hop, hh1.2.2.1.symm, hex.2.1.symm]
          have hw3_eq : hop B₁ h₁ v w₃ = B₁ w₃ := by simp [hop, hh1.2.2.2.1.symm, hex.2.2.1.symm]
          have hw4_eq : hop B₁ h₁ v w₄ = B₁ w₄ := by simp [hop, hh1.2.2.2.2.1.symm, hex.2.2.2.symm]
          by_cases vR : R v
          · have nvK : ¬ Kmid v := fun k => k.2.2.2.2.2.1 vR
            have vq : v ≠ q := fun e => hq.2.2.2.2.2.1 (e ▸ vR)
            have vw1 : v ≠ w₁ := (hsubR v vR).2.1
            have hEK_eq : EK (hop B₁ h₁ v) = EK B₁ := by simp only [fK, if_neg nuK, if_neg nvK] at hEK_s; omega
            have hq_eq : hop B₁ h₁ v q = B₁ q := by simp [hop, dhq.symm, vq.symm]
            have hw1_eq : hop B₁ h₁ v w₁ = B₁ w₁ := by simp [hop, hh1.2.1.symm, vw1.symm]
            have hER_le : ER (hop B₁ h₁ v) ≤ ER B₁ + 1 := by simp only [fR, if_neg uR, if_pos vR] at hER_s; omega
            refine ⟨by dsimp only [Psi] at hPsi ⊢; omega, fun hp => by dsimp only [Psi] at hPar ⊢; omega, ?_, ?_⟩
            · refine (hcanR.trans (can_of_step_6a2 (hop_step huv (by simp [MR, uR]; omega)))).less fun x => ?_
              by_cases xh : x = h₁
              · subst x
                simp only [MR, if_neg uR, ite_true, hh1_d, hEM_eq, hq_eq, hEK_eq]
                simp only [hop, ite_true, MR, if_neg uR]; omega
              by_cases xv : x = v; · subst x; simp [MR, hop, xh, vR]
              by_cases xR : R x; · simp [MR, hop, xh, xv, xR]
              by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xh, xv, xR, xh, xw]
              simp [MR, xR, xh, xw]
            · refine hcanM.less fun x => ?_
              by_cases xM : M₂ x
              · have xh : x ≠ h₁ := fun e => uM (e ▸ xM)
                have xv : x ≠ v := fun e => nvM (e ▸ xM)
                simp [MM, hop, xM, xh, xv]
              · by_cases xq : x = q; · subst x; simp [MM, xM, hq_eq, hEK_eq, hh1_d]; omega
                by_cases xw : x = w₂; · subst x; simp [MM, xM, xq, hw2_eq]
                simp [MM, xM, xq, xw]
          · -- `h₁ → v ∉ R` (`v ∈ {w₁, q} ∪ Kmid`)!
            have hER_eq : ER (hop B₁ h₁ v) = ER B₁ := by simp only [fR, if_neg uR, if_neg vR] at hER_s; omega
            have hq_le : hop B₁ h₁ v q = B₁ q + (if v = q then 1 else 0) := by
              by_cases e : v = q; · subst v; simp [hop, dhq.symm]
              · simp [hop, dhq.symm, e, Ne.symm e]
            have hw1_le : hop B₁ h₁ v w₁ = B₁ w₁ + (if v = w₁ then 1 else 0) := by
              by_cases e : v = w₁; · subst v; simp [hop, hh1.2.1.symm]
              · simp [hop, hh1.2.1.symm, e, Ne.symm e]
            have hEK_le : EK (hop B₁ h₁ v) ≤ EK B₁ + (if Kmid v then 1 else 0) := by
              by_cases kv : Kmid v
              · simp only [fK, if_neg nuK, if_pos kv] at hEK_s; simp [kv]; omega
              · simp only [fK, if_neg nuK, if_neg kv] at hEK_s; simp [kv]; omega
            have hdisj : (if v = w₁ then 1 else 0) + (if v = q then 1 else 0) + (if Kmid v then 1 else 0) ≤ 1 := by
              by_cases e1 : v = w₁; · subst v; simp [hq.2.1.symm, show ¬ Kmid w₁ from fun k => k.2.1 rfl]
              by_cases e2 : v = q; · subst v; simp [e1, show ¬ Kmid q from fun k => k.2.2.2.2.2.2.2.2 rfl]
              by_cases kv : Kmid v <;> simp [e1, e2, kv]
            refine ⟨by dsimp only [Psi] at hPsi ⊢; omega, fun hp => by
              dsimp only [Psi] at hPsi hPar ⊢
              by_cases vq : v = q
              · subst v; rw [if_pos rfl] at hq_le; rw [if_neg hq.2.1] at hw1_le
                rw [if_neg (show ¬ Kmid q from fun k => k.2.2.2.2.2.2.2.2 rfl)] at hEK_le; omega
              · rw [if_neg vq] at hq_le; omega, ?_, ?_⟩
            · refine hcanR.less fun x => ?_
              by_cases xR : R x
              · have xh : x ≠ h₁ := fun e => uR (e ▸ xR)
                have xv : x ≠ v := fun e => vR (e ▸ xR)
                simp [MR, hop, xR, xh, xv]
              · by_cases xh : x = h₁; · subst x; simp [MR, xR, hh1_d, hEM_eq]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with rfl | rfl <;> simp [MR, xR, xh, hw3_eq, hw4_eq]
                · simp [MR, xR, xh, xw]
            · refine hcanM.less fun x => ?_
              by_cases xM : M₂ x
              · have xh : x ≠ h₁ := fun e => uM (e ▸ xM)
                have xv : x ≠ v := fun e => nvM (e ▸ xM)
                simp [MM, hop, xM, xh, xv]
              · by_cases xq : x = q; · subst x; simp [MM, xM, hh1_d, hER_eq]; omega
                by_cases xw : x = w₂; · subst x; simp [MM, xM, xq, hw2_eq]
                simp [MM, xM, xq, xw]
        by_cases uq : u = q
        · subst u
          have hex := exq v huv
          have nuK : ¬ Kmid q := fun k => k.2.2.2.2.2.2.2.2 rfl
          have nvR : ¬ R v := fun vR => by
            rcases exR v q vR (G.symm huv) with h | h | h | h
            · exact hq.2.2.2.2.2.1 h
            · exact dhq.symm h
            · exact hq.2.2.2.1 h
            · exact hq.2.2.2.2.1 h
          have hER_eq : ER (hop B₁ q v) = ER B₁ := by simp only [fR, if_neg uR, if_neg nvR] at hER_s; omega
          have hq_d : hop B₁ q v q = B₁ q - 2 := by simp [hop]
          have hw2_eq : hop B₁ q v w₂ = B₁ w₂ := by simp [hop, hq.2.2.1.symm, hex.2.1.symm]
          have hw3_eq : hop B₁ q v w₃ = B₁ w₃ := by simp [hop, hq.2.2.2.1.symm, hex.2.2.1.symm]
          have hw4_eq : hop B₁ q v w₄ = B₁ w₄ := by simp [hop, hq.2.2.2.2.1.symm, hex.2.2.2.symm]
          by_cases vM : M₂ v
          · have nvK : ¬ Kmid v := fun k => k.2.2.2.2.2.2.1 vM
            have vh : v ≠ h₁ := fun e => hh1.2.2.2.2.2.2 (e ▸ vM)
            have vw1 : v ≠ w₁ := (hsubM v vM).2.1
            have hEK_eq : EK (hop B₁ q v) = EK B₁ := by simp only [fK, if_neg nuK, if_neg nvK] at hEK_s; omega
            have hh1_eq : hop B₁ q v h₁ = B₁ h₁ := by simp [hop, dhq, vh.symm]
            have hw1_eq : hop B₁ q v w₁ = B₁ w₁ := by simp [hop, hq.2.1.symm, vw1.symm]
            have hEM_le : EM (hop B₁ q v) = EM B₁ ∨ EM (hop B₁ q v) = EM B₁ + 1 := by
              simp only [fM, if_neg uM, if_pos vM] at hEM_s; omega
            refine ⟨by dsimp only [Psi] at hPsi ⊢; omega, fun hp => by dsimp only [Psi] at hPsi hPar ⊢; rcases hEM_le with he | h1 <;> omega, ?_, ?_⟩
            · refine hcanR.less fun x => ?_
              by_cases xR : R x
              · have xq : x ≠ q := fun e => uR (e ▸ xR)
                have xv : x ≠ v := fun e => nvR (e ▸ xR)
                simp [MR, hop, xR, xq, xv]
              · by_cases xh : x = h₁; · subst x; simp [MR, xR, hh1_eq, hq_d, hEK_eq]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with rfl | rfl <;> simp [MR, xR, xh, hw3_eq, hw4_eq]
                · simp [MR, xR, xh, xw]
            · refine (hcanM.trans (can_of_step_6a2 (hop_step huv (by simp [MM, uM]; omega)))).less fun x => ?_
              by_cases xq : x = q
              · subst x
                simp only [MM, if_neg uM, ite_true, hq_d, hEK_eq, hh1_eq, hER_eq]
                simp only [hop, ite_true, MM, if_neg uM]; omega
              by_cases xv : x = v; · subst x; simp [MM, hop, xq, vM]
              by_cases xM : M₂ x; · simp [MM, hop, xq, xv, xM]
              by_cases xw : x = w₂; · subst x; simp [MM, hop, xq, xv, xM, xq]
              simp [MM, xM, xq, xw]
          · -- `q → v ∉ M₂` (`v ∈ {w₁, h₁} ∪ Kmid`)!
            have hEM_eq : EM (hop B₁ q v) = EM B₁ := by simp only [fM, if_neg uM, if_neg vM] at hEM_s; omega
            have hh1_le : hop B₁ q v h₁ = B₁ h₁ + (if v = h₁ then 1 else 0) := by
              by_cases e : v = h₁; · subst v; simp [hop, dhq]
              · simp [hop, dhq, e, Ne.symm e]
            have hw1_le : hop B₁ q v w₁ = B₁ w₁ + (if v = w₁ then 1 else 0) := by
              by_cases e : v = w₁; · subst v; simp [hop, hq.2.1.symm]
              · simp [hop, hq.2.1.symm, e, Ne.symm e]
            have hEK_le : EK (hop B₁ q v) ≤ EK B₁ + (if Kmid v then 1 else 0) := by
              by_cases kv : Kmid v
              · simp only [fK, if_neg nuK, if_pos kv] at hEK_s; simp [kv]; omega
              · simp only [fK, if_neg nuK, if_neg kv] at hEK_s; simp [kv]; omega
            have hdisj : (if v = w₁ then 1 else 0) + (if v = h₁ then 1 else 0) + (if Kmid v then 1 else 0) ≤ 1 := by
              by_cases e1 : v = w₁; · subst v; simp [hh1.2.1.symm, show ¬ Kmid w₁ from fun k => k.2.1 rfl]
              by_cases e2 : v = h₁; · subst v; simp [e1, show ¬ Kmid h₁ from fun k => k.2.2.2.2.2.2.2.1 rfl]
              by_cases kv : Kmid v <;> simp [e1, e2, kv]
            refine ⟨by dsimp only [Psi] at hPsi ⊢; omega, fun hp => by dsimp only [Psi] at hPar ⊢; omega, ?_, ?_⟩
            · refine hcanR.less fun x => ?_
              by_cases xR : R x
              · have xq : x ≠ q := fun e => uR (e ▸ xR)
                have xv : x ≠ v := fun e => nvR (e ▸ xR)
                simp [MR, hop, xR, xq, xv]
              · by_cases xh : x = h₁; · subst x; simp [MR, xR, hEM_eq, hq_d]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with rfl | rfl <;> simp [MR, xR, xh, hw3_eq, hw4_eq]
                · simp [MR, xR, xh, xw]
            · refine hcanM.less fun x => ?_
              by_cases xM : M₂ x
              · have xq : x ≠ q := fun e => uM (e ▸ xM)
                have xv : x ≠ v := fun e => vM (e ▸ xM)
                simp [MM, hop, xM, xq, xv]
              · by_cases xq : x = q; · subst x; simp [MM, xM, hq_d, hER_eq]; omega
                by_cases xw : x = w₂; · subst x; simp [MM, xM, xq, hw2_eq]
                simp [MM, xM, xq, xw]
        · -- `u ∈ Kmid`!
          have uK : Kmid u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, uR, uM, uh, uq⟩
          have hex := exMid u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 uR uM uh uq huv
          have nvR : ¬ R v := fun vR => by
            rcases exR v u vR (G.symm huv) with h | h | h | h
            · exact uR h
            · exact uh h
            · exact hu_nw3 h
            · exact hu_nw4 h
          have nvM : ¬ M₂ v := fun vM => by
            rcases exM v u vM (G.symm huv) with h | h | h
            · exact uM h
            · exact uq h
            · exact hu_nw2 h
          have hER_eq : ER (hop B₁ u v) = ER B₁ := by simp only [fR, if_neg uR, if_neg nvR] at hER_s; omega
          have hEM_eq : EM (hop B₁ u v) = EM B₁ := by simp only [fM, if_neg uM, if_neg nvM] at hEM_s; omega
          have hw2_eq : hop B₁ u v w₂ = B₁ w₂ := by simp [hop, hu_nw2.symm, hex.2.1.symm]
          have hw3_eq : hop B₁ u v w₃ = B₁ w₃ := by simp [hop, hu_nw3.symm, hex.2.2.1.symm]
          have hw4_eq : hop B₁ u v w₄ = B₁ w₄ := by simp [hop, hu_nw4.symm, hex.2.2.2.symm]
          have hEK_d : EK (hop B₁ u v) + 1 ≤ EK B₁ + (if Kmid v then 1 else 0) := by
            by_cases kv : Kmid v
            · simp only [fK, if_pos uK, if_pos kv] at hEK_s; simp [kv]; omega
            · simp only [fK, if_pos uK, if_neg kv] at hEK_s; simp [kv]; omega
          have hq_le : hop B₁ u v q = B₁ q + (if v = q then 1 else 0) := by
            by_cases e : v = q; · subst v; simp [hop, Ne.symm uq]
            · simp [hop, Ne.symm uq, e, Ne.symm e]
          have hh1_le : hop B₁ u v h₁ = B₁ h₁ + (if v = h₁ then 1 else 0) := by
            by_cases e : v = h₁; · subst v; simp [hop, Ne.symm uh]
            · simp [hop, Ne.symm uh, e, Ne.symm e]
          have hw1_le : hop B₁ u v w₁ = B₁ w₁ + (if v = w₁ then 1 else 0) := by
            by_cases e : v = w₁; · subst v; simp [hop, hu_nw1.symm]
            · simp [hop, hu_nw1.symm, e, Ne.symm e]
          have hdisj : (if v = w₁ then 1 else 0) + (if v = q then 1 else 0) + (if v = h₁ then 1 else 0) + (if Kmid v then 1 else 0) ≤ 1 := by
            by_cases e1 : v = w₁; · subst v; simp [hq.2.1.symm, hh1.2.1.symm, show ¬ Kmid w₁ from fun k => k.2.1 rfl]
            by_cases e2 : v = q; · subst v; simp [e1, dhq.symm, show ¬ Kmid q from fun k => k.2.2.2.2.2.2.2.2 rfl]
            by_cases e3 : v = h₁; · subst v; simp [e1, e2, show ¬ Kmid h₁ from fun k => k.2.2.2.2.2.2.2.1 rfl]
            by_cases kv : Kmid v <;> simp [e1, e2, e3, kv]
          refine ⟨by dsimp only [Psi] at hPsi ⊢; omega, fun hp => by
            dsimp only [Psi] at hPsi hPar ⊢
            by_cases vq : v = q
            · subst v; rw [if_pos rfl] at hq_le; rw [if_neg hq.2.1] at hw1_le; rw [if_neg dhq.symm] at hh1_le
              rw [if_neg (show ¬ Kmid q from fun k => k.2.2.2.2.2.2.2.2 rfl)] at hEK_d; omega
            · rw [if_neg vq] at hq_le; omega, ?_, ?_⟩
          · refine hcanR.less fun x => ?_
            by_cases xR : R x
            · have xu : x ≠ u := fun e => uR (e ▸ xR)
              have xv : x ≠ v := fun e => nvR (e ▸ xR)
              simp [MR, hop, xR, xu, xv]
            · by_cases xh : x = h₁; · subst x; simp [MR, xR, hEM_eq]; omega
              by_cases xw : x = w₃ ∨ x = w₄
              · rcases xw with rfl | rfl <;> simp [MR, xR, xh, hw3_eq, hw4_eq]
              · simp [MR, xR, xh, xw]
          · refine hcanM.less fun x => ?_
            by_cases xM : M₂ x
            · have xu : x ≠ u := fun e => uM (e ▸ xM)
              have xv : x ≠ v := fun e => nvM (e ▸ xM)
              simp [MM, hop, xM, xu, xv]
            · by_cases xq : x = q; · subst x; simp [MM, xM, hER_eq]; omega
              by_cases xw : x = w₂; · subst x; simp [MM, xM, xq, hw2_eq]
              simp [MM, xM, xq, xw]
      have hw1' : hop B₁ u v w₁ ≤ 1 := by
        apply Classical.byContradiction; intro h
        have hge : 2 ≤ hop B₁ u v w₁ := by omega
        have hzero : EM (hop B₁ u v) = 0 ∧ hop B₁ u v q = 0 := by dsimp only [Psi] at hcore; omega
        have h3 := hcore.2.1 (by omega)
        dsimp only [Psi] at h3; omega
      have hw2' : hop B₁ u v w₂ ≤ 1 := Classical.byContradiction fun h =>
        hno2 (Can.deliver.1 (hcore.2.2.2.less fun x => by
          by_cases e : x = w₂; · subst x; simp [MM, single, fun hm => (hsubM w₂ hm).2.2.1 rfl, hq.2.2.1.symm]; omega
          simp [single, e]))
      have hw3' : hop B₁ u v w₃ ≤ 1 := Classical.byContradiction fun h =>
        hno3 (Can.deliver.1 (hcore.2.2.1.less fun x => by
          by_cases e : x = w₃; · subst x; simp [MR, single, fun hr => (hsubR w₃ hr).2.2.2.1 rfl, hh1.2.2.2.1.symm]; omega
          simp [single, e]))
      have hw4' : hop B₁ u v w₄ ≤ 1 := Classical.byContradiction fun h =>
        hno4 (Can.deliver.1 (hcore.2.2.1.less fun x => by
          by_cases e : x = w₄; · subst x; simp [MR, single, fun hr => (hsubR w₄ hr).2.2.2.2 rfl, hh1.2.2.2.2.1.symm]; omega
          simp [single, e]))
      exact ⟨hBr', hw1', hw2', hw3', hw4', hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1; omega

namespace FFHH
variable {C : Board V} (D : FFHH G r C)

/-- **Reusable 2-flow inside `R` (`R_flow_c_w3`):**
    For any `GoodCut6A R c` with `c ≠ h₃` (`h₃ ∈ R`) and `R ⊞ P₃₄ → c (2)`, we ALWAYS have
    `Can G (onSet R ⊞ single x₃ 2 ⊞ single x₄ 2) (single c 1 ⊞ single w₃ 1)`!
    Proof: a cut in `menger_cap (k = 2)` forces `M_R ⊆ R \ {h₃}` with `x₃, x₄ ∈ M_R` exiting `R` ONLY at `h₃`,
    whose 10-line potential `E ≤ 3` makes `c (2)` unreachable — contradicting `hR_to_c`! -/
theorem R_flow_c_w3 {R : V → Prop} {c : V} (jh₃ : D.K D.h₃) (Gcut : D.GoodCut6A R c) (dch3 : c ≠ D.h₃)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2)) :
    Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₃ 1) := by
  classical
  have hh3R : R D.h₃ := Classical.byContradiction fun nh3 =>
    dch3 (Gcut.exitK D.x₃ D.h₃ Gcut.x3 D.x₃h₃ jh₃ nh3).symm
  have dcw3 : c ≠ D.w₃ := (D.O_ne_r_w Gcut.cK.last).2.2.2.1
  let sup : V → Nat := single D.x₃ 1 ⊞ single D.x₄ 1
  let Sink : V → Prop := fun v => v = c ∨ v = D.w₃
  have nSink_R : ∀ v, R v → ¬ Sink v := fun v rv hs =>
    hs.elim (fun e => Gcut.nc (e ▸ rv)) (fun e => (D.O_ne_r_w (Gcut.sub v rv).last).2.2.2.1 e)
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have n3 : v ≠ D.x₃ := fun e => nSink_R D.x₃ Gcut.x3 (e ▸ hs)
    have n4 : v ≠ D.x₄ := fun e => nSink_R D.x₄ Gcut.x4 (e ▸ hs)
    simp [sup, addBoard, single, n3, n4]
  have hB : ∀ v, ¬ Sink v → (@ite _ (R v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤
      (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) v := fun v _ => by
    by_cases rv : R v <;> simp [addBoard, onSet, sup, Nat.mul_add, two_mul_single_6a, rv] <;> omega
  rcases menger_cap (G := G) sup (fun _ => 1) R Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
  · have hcan := can_of_menger_cap (B := onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) adj stop bal hB
    have hsum : into G m c + into G m D.w₃ = 2 := by
      have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => (if v = c then into G m c else 0) + (if v = D.w₃ then into G m D.w₃ else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = c; · subst v; simp [Sink, dcw3]
          by_cases e2 : v = D.w₃; · subst v; simp [Sink, e1]
          simp [Sink, e1, e2]
      have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
        (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
      rw [eq2, total_add, total_ite_eq G.nodup (G.complete c), total_ite_eq G.nodup (G.complete D.w₃)] at hit'
      exact hit'
    have c1 : into G m c ≤ 1 := cap c (.inl rfl)
    have c2 : into G m D.w₃ ≤ 1 := cap D.w₃ (.inr rfl)
    exact hcan.less fun v => by
      by_cases e1 : v = c; · subst v; simp [Sink, addBoard, single, dcw3]; omega
      by_cases e2 : v = D.w₃; · subst v; simp [Sink, addBoard, single, e1]; omega
      simp [addBoard, single, e1, e2]
  · exfalso
    let M : V → Prop := fun v => S₀ v ∧ R v
    have hcut : total G.verts (fun v => if ¬ M v then sup v else 0) +
        sites G (fun w => ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) +
        (if ∃ a, M a ∧ G.adj a c then 1 else 0) +
        (if ∃ a, M a ∧ G.adj a D.w₃ then 1 else 0) ≤ 1 := by
      have hsup : total G.verts (fun v => if ¬ M v then sup v else 0) =
          total G.verts (fun v => if ¬ S₀ v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases rv : R v; · by_cases sv : S₀ v <;> simp [M, sv, rv]
          · have n3 : v ≠ D.x₃ := fun e => rv (e ▸ Gcut.x3)
            have n4 : v ≠ D.x₄ := fun e => rv (e ▸ Gcut.x4)
            simp [sup, addBoard, single, n3, n4]
      have eq_rhs : sites G (fun w => ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a c then 1 else 0) + (if ∃ a, M a ∧ G.adj a D.w₃ then 1 else 0) =
          total G.verts (fun w => (if ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = c then (if ∃ a, M a ∧ G.adj a c then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ a, M a ∧ G.adj a D.w₃ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_ite_eq G.nodup (G.complete c), total_ite_eq G.nodup (G.complete D.w₃)]
        unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w <;> simp [h]
      have le_cut : total G.verts (fun w => (if ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = c then (if ∃ a, M a ∧ G.adj a c then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ a, M a ∧ G.adj a D.w₃ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) 1 (@ite _ (R w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        by_cases wc : w = c
        · subst w; have nrs : ¬ S₀ c := fun h => subS c h (.inl rfl)
          simp only [Gcut.nc, dcw3, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ a, M a ∧ G.adj a c
          · obtain ⟨a, ha, ah⟩ := ex; have ex' : ∃ a, M a ∧ G.adj a c := ⟨a, ha, ah⟩
            have h2 : ¬ S₀ c ∧ ∃ u, S₀ u ∧ G.adj u c := ⟨nrs, a, ha.1, ah⟩
            have hs : Sink c := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
          · simp only [if_neg ex]; omega
        · by_cases ww : w = D.w₃
          · subst w; have nrs : ¬ S₀ D.w₃ := fun h => subS D.w₃ h (.inr rfl)
            have nrw : ¬ R D.w₃ := fun h => (D.O_ne_r_w (Gcut.sub _ h).last).2.2.2.1 rfl
            simp only [nrw, wc, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ a, M a ∧ G.adj a D.w₃
            · obtain ⟨a, ha, ah⟩ := ex; have ex' : ∃ a, M a ∧ G.adj a D.w₃ := ⟨a, ha, ah⟩
              have h2 : ¬ S₀ D.w₃ ∧ ∃ u, S₀ u ∧ G.adj u D.w₃ := ⟨nrs, a, ha.1, ah⟩
              have hs : Sink D.w₃ := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
            · simp only [if_neg ex]; omega
          · simp only [wc, ww, if_false]
            by_cases hw : ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w
            · obtain ⟨nmw, rw, a, ha, aw⟩ := hw
              have hw' : ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w := ⟨nmw, rw, a, ha, aw⟩
              have nrs : ¬ S₀ w := fun h => nmw ⟨h, rw⟩
              have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, a, ha.1, aw⟩
              have ns : ¬ Sink w := fun hs => hs.elim wc ww
              simp only [if_pos hw', if_pos h2, if_neg ns, if_pos rw]; omega
            · simp only [if_neg hw]; omega
      omega
    have hM_ne : ∃ a₀, M a₀ := by
      apply Classical.byContradiction; intro no
      have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
        total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
      have ms : total G.verts sup = 2 := by show mass G (single D.x₃ 1 ⊞ single D.x₄ 1) = 2; simp only [mass_add, mass_single]
      omega
    obtain ⟨a₀, ha₀⟩ := hM_ne
    have hbd1 : 1 ≤ sites G (fun w => ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) +
        (if ∃ a, M a ∧ G.adj a c then 1 else 0) := by
      obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn D.K_conn (Gcut.sub a₀ ha₀.2) ha₀ Gcut.cK (fun h => Gcut.nc h.2)
      by_cases rb : R b
      · have := sites_drop (G := G) (p := fun w => ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, rb, a, ma, ab⟩
        omega
      · have bc : b = c := Gcut.exitK a b ma.2 ab kb rb
        have ex : ∃ a, M a ∧ G.adj a c := ⟨a, ma, bc ▸ ab⟩
        rw [if_pos ex]; omega
    have hsup0 : total G.verts (fun v => if ¬ M v then sup v else 0) = 0 := by omega
    have hnw3 : ∀ a, M a → ¬ G.adj a D.w₃ := fun a ma aw => by
      have ex : ∃ a, M a ∧ G.adj a D.w₃ := ⟨a, ma, aw⟩; rw [if_pos ex] at hcut; omega
    have hx3M : M D.x₃ := Classical.byContradiction fun nx => by
      have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete D.x₃)
      have hp : 1 ≤ (if ¬ M D.x₃ then sup D.x₃ else 0) := by simp [nx, sup, addBoard, single]
      omega
    have hx4M : M D.x₄ := Classical.byContradiction fun nx => by
      have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete D.x₄)
      have hp : 1 ≤ (if ¬ M D.x₄ then sup D.x₄ else 0) := by simp [nx, sup, addBoard, single]
      omega
    have nh3M : ¬ M D.h₃ := fun h => hnw3 D.h₃ h D.h₃w₃
    have hsh_h3 : ¬ M D.h₃ ∧ R D.h₃ ∧ ∃ a, M a ∧ G.adj a D.h₃ := ⟨nh3M, hh3R, D.x₃, hx3M, D.x₃h₃⟩
    have hsh1 : 1 ≤ sites G (fun w => ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) := by
      have := sites_drop (G := G) (p := fun w => ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) hsh_h3; omega
    have hnc : ∀ a, M a → ¬ G.adj a c := fun a ma ac => by
      have ex : ∃ a, M a ∧ G.adj a c := ⟨a, ma, ac⟩; rw [if_pos ex] at hcut; omega
    have hexM : ∀ a b, M a → G.adj a b → M b ∨ b = D.h₃ ∨ b = D.w₄ := fun a b ma ab => by
      rcases Gcut.ex_all D a b ma.2 ab with rb | bc | bw3 | bw4
      · by_cases mb : M b; · exact .inl mb
        right; left; apply Classical.byContradiction; intro bh3
        have d1 := sites_drop (G := G) (p := fun w => ¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) hsh_h3
        have d2 := sites_drop (G := G) (p := fun w => (¬ M w ∧ R w ∧ ∃ a, M a ∧ G.adj a w) ∧ w ≠ D.h₃)
          (a := b) ⟨⟨mb, rb, a, ma, ab⟩, bh3⟩
        omega
      · exact absurd (bc ▸ ab) (hnc a ma)
      · exact absurd (bw3 ▸ ab) (hnw3 a ma)
      · exact .inr (.inr bw4)
    -- 10-line potential `E(B) ≤ 3` on `B₀ := onSet R ⊞ single x₃ 2 ⊞ single x₄ 2` contradicts `hR_to_c`!
    let B₀ : Board V := onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2
    let fM : V → Nat → Nat := fun x n => if M x then n / 2 else 0
    let fRo : V → Nat → Nat := fun x n => if R x ∧ ¬ M x ∧ x ≠ D.h₃ then 2 * (n - 1) else 0
    let fOut : V → Nat → Nat := fun x n => if ¬ R x ∧ x ≠ D.w₄ then 2 * n else 0
    let E : Board V → Nat := fun B =>
      total G.verts (fun x => fM x (B x)) + B D.h₃ + B D.w₄ +
      total G.verts (fun x => fRo x (B x)) + total G.verts (fun x => fOut x (B x))
    have hE_inv : ∀ B, Reach G B₀ B → E B ≤ 3 := by
      intro B hr
      induction hr with
      | refl =>
        have hM0 : total G.verts (fun x => fM x (B₀ x)) = 2 := by
          have h1 : total G.verts (fun x => fM x (B₀ x)) =
              total G.verts (fun x => (if x = D.x₃ then 1 else 0) + (if x = D.x₄ then 1 else 0)) :=
            total_congr fun x _ => by
              by_cases e3 : x = D.x₃; · subst x; simp [fM, B₀, addBoard, onSet, single, hx3M, Gcut.x3, D.dx₃₄]
              by_cases e4 : x = D.x₄; · subst x; simp [fM, B₀, addBoard, onSet, single, hx4M, Gcut.x4, e3]
              by_cases mx : M x <;> simp [fM, B₀, addBoard, onSet, single, mx, e3, e4]
              simp [mx.2]
          rw [h1, total_add, total_ite_eq G.nodup (G.complete D.x₃), total_ite_eq G.nodup (G.complete D.x₄)]
        have hRo0 : total G.verts (fun x => fRo x (B₀ x)) = 0 := by
          have h1 : total G.verts (fun x => fRo x (B₀ x)) = total G.verts (fun _ => 0) :=
            total_congr fun x _ => by
              by_cases h : R x ∧ ¬ M x ∧ x ≠ D.h₃
              · have n3 : x ≠ D.x₃ := fun e => h.2.1 (e ▸ hx3M)
                have n4 : x ≠ D.x₄ := fun e => h.2.1 (e ▸ hx4M)
                simp [fRo, B₀, addBoard, onSet, single, h, n3, n4]
              · simp [fRo, h]
          rw [h1, total_zero_6a2]
        have hOut0 : total G.verts (fun x => fOut x (B₀ x)) = 0 := by
          have h1 : total G.verts (fun x => fOut x (B₀ x)) = total G.verts (fun _ => 0) :=
            total_congr fun x _ => by
              by_cases h : ¬ R x ∧ x ≠ D.w₄
              · have n3 : x ≠ D.x₃ := fun e => h.1 (e ▸ Gcut.x3)
                have n4 : x ≠ D.x₄ := fun e => h.1 (e ▸ Gcut.x4)
                simp [fOut, B₀, addBoard, onSet, single, h, n3, n4]
              · simp [fOut, h]
          rw [h1, total_zero_6a2]
        have hh3_0 : B₀ D.h₃ = 1 := by
          have n3 : D.h₃ ≠ D.x₃ := fun e => G.irrefl _ (e ▸ D.x₃h₃)
          have n4 : D.h₃ ≠ D.x₄ := fun e => nh3M (e ▸ hx4M)
          simp [B₀, addBoard, onSet, single, hh3R, n3, n4]
        have hw4_0 : B₀ D.w₄ = 0 := by
          have nr : ¬ R D.w₄ := fun h => (D.O_ne_r_w (Gcut.sub _ h).last).2.2.2.2 rfl
          have n3 : D.w₄ ≠ D.x₃ := fun e => nr (e ▸ Gcut.x3)
          have n4 : D.w₄ ≠ D.x₄ := fun e => nr (e ▸ Gcut.x4)
          simp [B₀, addBoard, onSet, single, nr, n3, n4]
        dsimp only [E]; omega
      | @tail B₁ B₂ _ hst ih =>
        obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6a2 hst
        have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
        have hM_s := total_hop_step_6a2 (G := G) B₁ uv fM
        have hRo_s := total_hop_step_6a2 (G := G) B₁ uv fRo
        have hOut_s := total_hop_step_6a2 (G := G) B₁ uv fOut
        have dh3w4 : D.h₃ ≠ D.w₄ := (D.O_ne_r_w D.O_h₃).2.2.2.2
        -- Compute weight drop at `u` and rise at `v` directly!
        let wV : V → Nat → Nat := fun x n =>
          fM x n + (if x = D.h₃ then n else 0) + (if x = D.w₄ then n else 0) + fRo x n + fOut x n
        have hstep : E (hop B₁ u v) + wV u (B₁ u) + wV v (B₁ v) = E B₁ + wV u (B₁ u - 2) + wV v (B₁ v + 1) := by
          have hh3 : hop B₁ u v D.h₃ + (if u = D.h₃ then B₁ u else 0) + (if v = D.h₃ then B₁ v else 0) =
              B₁ D.h₃ + (if u = D.h₃ then B₁ u - 2 else 0) + (if v = D.h₃ then B₁ v + 1 else 0) := by
            by_cases e1 : u = D.h₃; · subst u; simp [hop, uv.symm]; omega
            by_cases e2 : v = D.h₃; · subst v; simp [hop, e1, Ne.symm e1]; omega
            simp [hop, e1, e2, Ne.symm e1, Ne.symm e2]
          have hw4 : hop B₁ u v D.w₄ + (if u = D.w₄ then B₁ u else 0) + (if v = D.w₄ then B₁ v else 0) =
              B₁ D.w₄ + (if u = D.w₄ then B₁ u - 2 else 0) + (if v = D.w₄ then B₁ v + 1 else 0) := by
            by_cases e1 : u = D.w₄; · subst u; simp [hop, uv.symm]; omega
            by_cases e2 : v = D.w₄; · subst v; simp [hop, e1, Ne.symm e1]; omega
            simp [hop, e1, e2, Ne.symm e1, Ne.symm e2]
          dsimp only [E, wV]; omega
        have hgain_le2 : ∀ x n, wV x (n + 1) ≤ wV x n + 2 := fun x n => by
          dsimp only [wV, fM, fRo, fOut]
          by_cases mx : M x
          · have xh : x ≠ D.h₃ := fun e => nh3M (e ▸ mx)
            have xw : x ≠ D.w₄ := (D.O_ne_r_w (Gcut.sub x mx.2).last).2.2.2.2
            simp [mx, mx.2, xh, xw]; omega
          by_cases xh : x = D.h₃; · subst x; simp [nh3M, hh3R, dh3w4]
          by_cases xw : x = D.w₄; · subst x; simp [mx, dh3w4.symm, show ¬ R D.w₄ from fun h => (D.O_ne_r_w (Gcut.sub _ h).last).2.2.2.2 rfl]
          by_cases rx : R x <;> simp [mx, xh, xw, rx] <;> omega
        by_cases mu : M u
        · have hdrop1 : wV u (B₁ u - 2) + 1 ≤ wV u (B₁ u) := by
            have uh : u ≠ D.h₃ := fun e => nh3M (e ▸ mu)
            have uw : u ≠ D.w₄ := (D.O_ne_r_w (Gcut.sub u mu.2).last).2.2.2.2
            dsimp only [wV, fM, fRo, fOut]; simp [mu, mu.2, uh, uw]; omega
          have hgain1 : wV v (B₁ v + 1) ≤ wV v (B₁ v) + 1 := by
            rcases hexM u v mu huv with mv | rfl | rfl
            · have vh : v ≠ D.h₃ := fun e => nh3M (e ▸ mv)
              have vw : v ≠ D.w₄ := (D.O_ne_r_w (Gcut.sub v mv.2).last).2.2.2.2
              dsimp only [wV, fM, fRo, fOut]; simp [mv, mv.2, vh, vw]; omega
            · dsimp only [wV, fM, fRo, fOut]; simp [nh3M, hh3R, dh3w4]
            · dsimp only [wV, fM, fRo, fOut]; simp [show ¬ M D.w₄ from fun h => (D.O_ne_r_w (Gcut.sub _ h.2).last).2.2.2.2 rfl,
                dh3w4.symm, show ¬ R D.w₄ from fun h => (D.O_ne_r_w (Gcut.sub _ h).last).2.2.2.2 rfl]
          omega
        · have hdrop2 : wV u (B₁ u - 2) + 2 ≤ wV u (B₁ u) := by
            dsimp only [wV, fM, fRo, fOut]
            by_cases uh : u = D.h₃; · subst u; simp [nh3M, hh3R, dh3w4]; omega
            by_cases uw : u = D.w₄; · subst u; simp [mu, dh3w4.symm, show ¬ R D.w₄ from fun h => (D.O_ne_r_w (Gcut.sub _ h).last).2.2.2.2 rfl]; omega
            by_cases ru : R u <;> simp [mu, uh, uw, ru] <;> omega
          have := hgain_le2 v (B₁ v); omega
    obtain ⟨B, hr, hle⟩ := hR_to_c
    have h3 := hE_inv B hr
    have hc_out : ¬ R c ∧ c ≠ D.w₄ := ⟨Gcut.nc, (D.O_ne_r_w Gcut.cK.last).2.2.2.2⟩
    have hbc : 2 ≤ B c := by have := hle c; simp [single] at this; exact this
    have hle_tot := le_total_of_mem (f := fun x => fOut x (B x)) (G.complete c)
    have hfc : 4 ≤ fOut c (B c) := by simp [fOut, hc_out]; omega
    dsimp only [E] at h3; omega

/-- Symmetric 2-flow inside `R` (`R_flow_c_w4`), via `D.swap34`! -/
theorem R_flow_c_w4 {R : V → Prop} {c : V} (jh₄ : D.K D.h₄) (Gcut : D.GoodCut6A R c) (dch4 : c ≠ D.h₄)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2)) :
    Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₄ 1) := by
  have Gcut' : D.swap34.GoodCut6A R c :=
    ⟨Gcut.sub, Gcut.x4, Gcut.x3, Gcut.cK, Gcut.nc, Gcut.exitK, Gcut.noR, Gcut.no1, Gcut.no2⟩
  exact (D.swap34.R_flow_c_w3 jh₄ Gcut' dch4 (hR_to_c.more fun v => by simp only [FFHH.swap34, addBoard]; omega)).more fun v => by
    simp only [FFHH.swap34, addBoard]; omega

/-! ## Section 2: `FFHH.case_c_eq_h1` and `FFHH.case_c_eq_h2` -/

/-- Closure of the `c = h₁` branch of `6A` (`FFHH`), given a maximal `GoodCut6A R h₁`! -/
theorem case_c_eq_h1 (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} (Gcut0 : D.GoodCut6A R D.h₁)
    (hmax : ∀ R_new c', D.GoodCut6A R_new c' → sites G R_new ≤ sites G R) :
    Delivers G C r 2 := by
  classical
  have hh3R : R D.h₃ := Classical.byContradiction fun nh3 =>
    D.dh₁₃ (Gcut0.exitK D.x₃ D.h₃ Gcut0.x3 D.x₃h₃ jh₃ nh3).symm
  have hh4R : R D.h₄ := Classical.byContradiction fun nh4 =>
    D.dh₁₄ (Gcut0.exitK D.x₄ D.h₄ Gcut0.x4 D.x₄h₄ jh₄ nh4).symm
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_out' : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut0.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut0.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hP2_out : ∀ v, 1 ≤ D.P₂ v → K_out' v := fun v hv => by
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R v := fun rv => by
      have vh2 : G.adj v D.h₂ := by
        by_cases e1 : v = a₂; · exact e1 ▸ ha₂
        by_cases e2 : v = b₂; · exact e2 ▸ hb₂
        rw [hP₂ v] at hv; simp [single, e1, e2] at hv
      exact D.dh₁₂.symm (Gcut0.exitK v D.h₂ rv vh2 j12 Gcut0.nh2)
    have nh1 : v ≠ D.h₁ := fun e => by have hc := D.cover D.h₁; rw [e] at hv; simp [onSet, D.f₁.hub] at hc; omega
    exact ⟨kv, nrv, nh1⟩
  have ha2K' : K_out' a₂ := hP2_out a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2K' : K_out' b₂ := hP2_out b₂ (by rw [hP₂ b₂]; simp [single])
  have wr := D.w_ne_r
  -- Dichotomy for `R ⊞ P₃₄` via `upN_region_two_pairs` (`N(R) ⊆ {h₁, w₃, w₄}`)!
  have hR_dich : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single r 1) ∨
      Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.h₁ 2) := by
    let D3 : V → Prop := fun v => v = D.h₁ ∨ v = D.w₃ ∨ v = D.w₄
    have nrR : ¬ R r := fun h => (D.O_ne_r_w (Gcut0.sub r h).last).1 rfl
    have dr3 : ¬ D3 r := fun h => h.elim (D.O_ne_r_w D.O_h₁).1.symm (fun h => h.elim wr.2.2.1.symm wr.2.2.2.symm)
    have disj3 : ∀ v, R v → ¬ D3 v := fun v rv hd => by
      have ov := (Gcut0.sub v rv).last
      rcases hd with rfl | rfl | rfl
      · exact Gcut0.nc rv
      · exact (D.O_ne_r_w ov).2.2.2.1 rfl
      · exact (D.O_ne_r_w ov).2.2.2.2 rfl
    have few3 : sites G D3 ≤ 3 := by
      have h1 := sites_or (G := G) (fun v => v = D.h₁) (fun v => v = D.w₃ ∨ v = D.w₄)
      have h2 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄)
      have := sites_eq_one_6a (G := G) D.h₁; have := sites_eq_one_6a (G := G) D.w₃; have := sites_eq_one_6a (G := G) D.w₄
      dsimp only [D3]; omega
    let U34 : Board V := single D.x₃ 1 ⊞ single D.x₄ 1
    have mU34 : mass G U34 = 2 := by show mass G (single D.x₃ 1 ⊞ single D.x₄ 1) = 2; simp only [mass_add, mass_single]
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (U := U34) nrR dr3 disj3
      (fun u v hu uv => by rcases Gcut0.ex_all D u v hu uv with h | h | h | h; exact .inl h; exact .inr (.inl h); exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h)))
      (fun v hv => by
        by_cases e3 : v = D.x₃; · exact e3 ▸ Gcut0.x3
        by_cases e4 : v = D.x₄; · exact e4 ▸ Gcut0.x4
        simp [U34, addBoard, single, e3, e4] at hv) (by omega) few3
    have hcan : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single d 2) :=
      (Can.deliver.2 hdel).more fun v => by simp only [U34, addBoard, Nat.mul_add, two_mul_single_6a]; omega
    rcases hd with rfl | rfl | rfl
    · exact .inr hcan
    · exact .inl (hcan.trans (Can.move D.door₃.1))
    · exact .inl (hcan.trans (Can.move D.door₄.1))
  -- **CASE 1A: At least one pair of `P₁` lies outside `R` (`¬ R a₁ ∨ ¬ R b₁`)!**
  have case_out : ∀ a' b' : V, G.adj a' D.h₁ → G.adj b' D.h₁ →
      (∀ v, D.P₁ v = single a' 2 v + single b' 2 v) → ¬ R a' → Delivers G C r 2 := by
    intro a' b' ha' hb' hP' na'R
    have ha'K : K_out' a' := ⟨D.sP₁_K a' (by rw [hP' a']; simp [single]; omega), na'R, fun e => G.irrefl _ (e ▸ ha')⟩
    rcases hR_dich with hRwin | hR_to_h1
    · have w2 : Can G (onSet K_out ⊞ single a' 2 ⊞ D.P₂) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D.f₂ (hKout_conn a' D.h₂ ⟨ha'K.1, ha'K.2.1⟩ ⟨j12, Gcut0.nh2⟩)).more fun v => by
          by_cases e : v = a' <;> simp [addBoard, single, e] <;> omega
      exact D.deliver_of_can hRwin w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP' v
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    have w_h1_4 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single b' 2 ⊞ single D.h₁ 1) (single r 1) :=
      ((((hR_to_h1.add (Can.move hb')).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
        by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)).more fun v => by
          simp only [addBoard]; omega
    by_cases ja2 : Join G K_out' a' D.h₂
    · have w2 : Can G (onSet K_out' ⊞ single a' 2 ⊞ D.P₂) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D.f₂ ja2).more fun v => by
          by_cases e : v = a' <;> simp [addBoard, single, e] <;> omega
      exact D.deliver_of_can w_h1_4 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP' v
        have hon : single D.h₁ 1 v + onSet K_out' v ≤ onSet K_out v := by
          by_cases e : v = D.h₁; · subst v; simp [onSet, single, K_out, K_out', D.K_h₁, Gcut0.nc]
          by_cases kv : K_out v <;> simp [onSet, single, K_out, K_out', e, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    -- `¬ Join K_out' a' h₂`: `A := Join K_out' a'` must hit `r, w₁, w₂` by `hmax`!
    let A : V → Prop := Join G K_out' a'
    have hA_hit : (∃ u, A u ∧ G.adj u r) ∨ (∃ u, A u ∧ G.adj u D.w₁) ∨ (∃ u, A u ∧ G.adj u D.w₂) := by
      apply Classical.byContradiction; intro no
      let R_new : V → Prop := fun v => R v ∨ A v
      have Gnew : D.GoodCut6A R_new D.h₁ :=
        ⟨fun v hv => hv.elim (Gcut0.sub v) (fun j => j.last.1), .inl Gcut0.x3, .inl Gcut0.x4, D.K_h₁,
         fun h => h.elim Gcut0.nc (fun j => j.last.2.2 rfl),
         fun u v hu uv kv nrv => by
           rcases hu with ru | au
           · exact Gcut0.exitK u v ru uv kv (fun rv => nrv (.inl rv))
           · exact Classical.byContradiction fun vh1 => nrv (.inr (au.tail uv ⟨kv, fun rv => nrv (.inl rv), vh1⟩)),
         fun u hu => hu.elim (Gcut0.noR u) (fun au ur => no (.inl ⟨u, au, ur⟩)),
         fun u hu => hu.elim (Gcut0.no1 u) (fun au uw => no (.inr (.inl ⟨u, au, uw⟩))),
         fun u hu => hu.elim (Gcut0.no2 u) (fun au uw => no (.inr (.inr ⟨u, au, uw⟩)))⟩
      have hle := hmax R_new D.h₁ Gnew
      have hdrop := sites_drop (G := G) (p := R_new) (a := a') (.inr (.refl ha'K))
      have hleR : sites G R ≤ sites G (fun v => R_new v ∧ v ≠ a') :=
        sites_mono fun v rv => ⟨.inl rv, fun e => na'R (e ▸ rv)⟩
      omega
    have honA : ∀ v, onSet A v + single D.h₁ 1 v ≤ onSet K_out v := fun v => by
      by_cases e : v = D.h₁
      · subst v; have na : ¬ A D.h₁ := fun j => j.last.2.2 rfl
        simp [onSet, single, K_out, na, D.K_h₁, Gcut0.nc]
      · by_cases av : A v; · simp [onSet, single, K_out, e, av, av.last.1, av.last.2.1]
        simp [onSet, single, e, av]
    rcases hA_hit with ⟨u, hu, ur⟩ | ⟨u, hu, uw1⟩ | ⟨u, hu, uw2⟩
    · have nrA : ¬ A r := fun j => (D.O_ne_r_w j.last.1.last).1 rfl
      have w2 : Can G (onSet A ⊞ single a' 2) (single r 1) :=
        D.send_one_from_comp (Join.in_comp hu (.refl ha'K)) ur nrA
      exact D.deliver_of_can w_h1_4 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP' v; have ha := honA v
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · have nw1A : ¬ A D.w₁ := fun j => (D.O_ne_r_w j.last.1.last).2.1 rfl
      have w1 : Can G (onSet A ⊞ single a' 2 ⊞ (single b' 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 (D.send_one_from_comp (Join.in_comp hu (.refl ha'K)) uw1 nw1A)
          (LeafFiveProof.can_half_door hb' D.f₁.hw)
      have hexA : ∀ x y, A x → G.adj x y → K_out y → ¬ A y → y = D.h₁ := fun x y hx xy ky nay =>
        Classical.byContradiction fun yh1 => nay (hx.tail xy ⟨ky.1, ky.2, yh1⟩)
      have j12_noA : Join G (fun v => K_out v ∧ ¬ A v) D.h₁ D.h₂ :=
        comp_compl_of_shell_one hKout_conn hexA ⟨D.K_h₁, Gcut0.nc⟩ (fun j => j.last.2.2 rfl) ⟨j12, Gcut0.nh2⟩ ja2
      obtain ⟨z₂, h1z2, jz2⟩ := j12_noA.leave_last D.dh₁₂
      have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ A v ∧ v ≠ D.h₁) ⊞ D.P₂)) (single r 1) :=
        (((hR_to_h1.trans (Can.move h1z2)).left (onSet (fun v => K_out v ∧ ¬ A v ∧ v ≠ D.h₁) ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (jz2.mono (Q := fun v => K_out v ∧ ¬ A v ∧ v ≠ D.h₁) fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
            simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP' v
        have hon : onSet A v + single D.h₁ 1 v + onSet (fun v => K_out v ∧ ¬ A v ∧ v ≠ D.h₁) v ≤ onSet K_out v := by
          by_cases e : v = D.h₁
          · subst v; have na : ¬ A D.h₁ := fun j => j.last.2.2 rfl
            simp [onSet, single, K_out, na, D.K_h₁, Gcut0.nc]
          · by_cases av : A v; · simp [onSet, single, K_out, e, av, av.last.1, av.last.2.1]
            by_cases kv : K_out v <;> simp [onSet, single, e, av, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · have nw2A : ¬ A D.w₂ := fun j => (D.O_ne_r_w j.last.1.last).2.2.1 rfl
      have w2 : Can G (onSet A ⊞ single a' 2 ⊞ (D.P₂ ⊞ single D.h₂ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₂.door.1 (D.send_one_from_comp (Join.in_comp hu (.refl ha'K)) uw2 nw2A)
          ((LeafFiveProof.full_neutral D.f₂).less fun x => by
            by_cases e : x = D.w₂; · subst x; simp [addBoard, single, (D.O_ne_r_w D.O_h₂).2.2.1.symm]
            simp [single, e])
      exact D.deliver_of_can w_h1_4 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP' v
        have hon : onSet A v + single D.h₁ 1 v + single D.h₂ 1 v ≤ onSet K_out v := by
          by_cases e1 : v = D.h₁
          · subst v; have na : ¬ A D.h₁ := fun j => j.last.2.2 rfl
            simp [onSet, single, K_out, na, D.dh₁₂, D.K_h₁, Gcut0.nc]
          · by_cases e2 : v = D.h₂
            · subst v; simp [onSet, single, K_out, A, e1, ja2, j12, Gcut0.nh2]
            · by_cases av : A v; · simp [onSet, single, K_out, e1, e2, av, av.last.1, av.last.2.1]
              simp [onSet, single, e1, e2, av]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
  by_cases ha1R : R a₁
  · by_cases hb1R : R b₁
    · -- **CASE 1B: `R a₁ ∧ R b₁` (so `supp P₁ ⊆ R`)!**
      have hP1_to_h1 : Can G D.P₁ (single D.h₁ 2) :=
        (((Can.move ha₁).add (Can.move hb₁)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).more fun v => by
          have := hP₁ v; simp only [addBoard]; omega
      -- Step 1: `R ⊞ P₃₄ → h₁ (2)` (else `R ⊞ P₃₄ → r (1)` + `P₁ → h₁ (2) + K_out ⊞ P₂ → r (1)` wins!)
      rcases hR_dich with hRwin | hR_to_h1
      · have w2 : Can G (D.P₁ ⊞ onSet K_out ⊞ D.P₂) (single r 1) :=
          ((hP1_to_h1.left (onSet K_out ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (hKout_conn D.h₁ D.h₂ ⟨D.K_h₁, Gcut0.nc⟩ ⟨j12, Gcut0.nh2⟩)).more fun v => by
              by_cases e : v = D.h₁ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
        exact D.deliver_of_can hRwin w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; unfold FFHH.O at hkr; simp only [addBoard]; omega
      have w_R_win : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ D.P₁) (single r 1) :=
        (((hR_to_h1.add hP1_to_h1).less (U := single D.h₁ 4) fun v => by
          by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)).more fun v => by
            simp only [addBoard]; omega
      -- Step 2: Clear `K_out ~ r`!
      by_cases kor : ∃ u, K_out u ∧ G.adj u r
      · obtain ⟨u, hu, ur⟩ := kor
        have nrK : ¬ K_out r := fun h => (D.O_ne_r_w h.1.last).1 rfl
        have w2 : Can G (onSet K_out ⊞ D.P₂) (single r 1) :=
          (D.send_one_from_comp (hKout_conn a₂ u ⟨ha2K'.1, ha2K'.2.1⟩ hu) ur nrK).more fun v => by
            have := hP₂ v; simp only [addBoard]; omega
        exact D.deliver_of_can w_R_win w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; unfold FFHH.O at hkr; simp only [addBoard]; omega
      have hKout_nr : ∀ u, K_out u → ¬ G.adj u r := fun u hu ur => kor ⟨u, hu, ur⟩
      -- Step 3: Clear `Delivers (onSet R ⊞ P₃₄ ⊞ single h₁ 1) w₃/w₄ 2`!
      have hon_h1_K' : ∀ v, single D.h₁ 1 v + onSet K_out' v ≤ onSet K_out v := fun v => by
        by_cases e : v = D.h₁; · subst v; simp [onSet, single, K_out, K_out', D.K_h₁, Gcut0.nc]
        by_cases kv : K_out v <;> simp [onSet, single, K_out, K_out', e, kv]
      have w_out_no_h1 : Can G (D.P₁ ⊞ onSet K_out' ⊞ D.P₂) (single r 1) := by
        obtain ⟨z₂, h1z2, jz2⟩ := (hKout_conn D.h₁ D.h₂ ⟨D.K_h₁, Gcut0.nc⟩ ⟨j12, Gcut0.nh2⟩).leave_last D.dh₁₂
        exact (((hP1_to_h1.trans (Can.move h1z2)).left (onSet K_out' ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (jz2.mono (Q := K_out') fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
            simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      by_cases del3 : Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₁ 1) D.w₃ 2
      · exact D.deliver_of_can ((Can.deliver.2 del3).trans (Can.move D.door₃.1)) w_out_no_h1 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have hh := hon_h1_K' v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      by_cases del4 : Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₁ 1) D.w₄ 2
      · exact D.deliver_of_can ((Can.deliver.2 del4).trans (Can.move D.door₄.1)) w_out_no_h1 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have hh := hon_h1_K' v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      -- Step 4: `R ⊞ P₃₄ → h₁ (1) ⊞ w₃ (1)` and `h₁ (1) ⊞ w₄ (1)`!
      have hR_flow3 := D.R_flow_c_w3 jh₃ Gcut0 D.dh₁₃ hR_to_h1
      have hR_flow4 := D.R_flow_c_w4 jh₄ Gcut0 D.dh₁₄ hR_to_h1
      -- Step 5: `K₂ := Join K_out' h₂` misses `w₃, w₄`, delivers `h₁ (2)`, and `Rest := K_out' \ K₂` misses `w₃, w₄`!
      let K₂ : V → Prop := Join G K_out' D.h₂
      have hh2K' : K_out' D.h₂ := ⟨j12, Gcut0.nh2, D.dh₁₂.symm⟩
      have hP2_K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv => by
        have vh2 : G.adj v D.h₂ := by
          by_cases e1 : v = a₂; · exact e1 ▸ ha₂
          by_cases e2 : v = b₂; · exact e2 ▸ hb₂
          rw [hP₂ v] at hv; simp [single, e1, e2] at hv
        exact (Join.refl hh2K').tail (G.symm vh2) (hP2_out v hv)
      have ha2K2 : K₂ a₂ := hP2_K2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
      have send_K2 : ∀ {u d : V}, K₂ u → G.adj u d → ¬ K₂ d → Can G (onSet K₂ ⊞ D.P₂) (single d 1) := fun {u d} hu ud nd =>
        (D.send_one_from_comp (Join.in_comp (ha2K2.symm.trans hu) ha2K2) ud nd).more fun v => by
          have := hP₂ v; simp only [addBoard, K₂]; omega
      have hP1_h1_win : Can G (single D.h₁ 1 ⊞ (D.P₁ ⊞ single D.h₁ 1)) (single r 1) :=
        ((hP1_to_h1.left (single D.h₁ 1 ⊞ single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
          by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
          |>.more fun v => by simp only [addBoard]; omega
      by_cases k2w3 : ∃ u, K₂ u ∧ G.adj u D.w₃
      · obtain ⟨u, hu, uw⟩ := k2w3
        have nw3 : ¬ K₂ D.w₃ := fun j => (D.O_ne_r_w j.last.1.last).2.2.2.1 rfl
        have w1_step : Can G (single D.w₃ 1 ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) :=
          LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) (send_K2 hu uw nw3)
        refine Can.deliver.1 ((hR_flow3.left ((onSet K₂ ⊞ D.P₂) ⊞ (D.P₁ ⊞ single D.h₁ 1))).trans
          (((w1_step.add hP1_h1_win).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; have hh := hon_h1_K' v
        have h2 : onSet K₂ v ≤ onSet K_out' v := by
          by_cases kv : K₂ v
          · simp [onSet, kv, kv.last]
          · simp [onSet, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      by_cases k2w4 : ∃ u, K₂ u ∧ G.adj u D.w₄
      · obtain ⟨u, hu, uw⟩ := k2w4
        have nw4 : ¬ K₂ D.w₄ := fun j => (D.O_ne_r_w j.last.1.last).2.2.2.2 rfl
        have w1_step : Can G (single D.w₄ 1 ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) :=
          LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) (send_K2 hu uw nw4)
        refine Can.deliver.1 ((hR_flow4.left ((onSet K₂ ⊞ D.P₂) ⊞ (D.P₁ ⊞ single D.h₁ 1))).trans
          (((w1_step.add hP1_h1_win).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; have hh := hon_h1_K' v
        have h2 : onSet K₂ v ≤ onSet K_out' v := by
          by_cases kv : K₂ v
          · simp [onSet, kv, kv.last]
          · simp [onSet, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      have hK2_nw3 : ∀ u, K₂ u → ¬ G.adj u D.w₃ := fun u hu uw => k2w3 ⟨u, hu, uw⟩
      have hK2_nw4 : ∀ u, K₂ u → ¬ G.adj u D.w₄ := fun u hu uw => k2w4 ⟨u, hu, uw⟩
      -- `N(K₂) ⊆ {h₁, w₁, w₂}` (`≤ 3`) ⇒ `K₂ ⊞ P₂ → w₁/w₂ (2)` (instant win with `w_R_win`) OR `h₁ (2)`!
      have hK2_dich : Can G (onSet K₂ ⊞ D.P₂) (single r 1) ∨ Can G (onSet K₂ ⊞ D.P₂) (single D.h₁ 2) := by
        let D3 : V → Prop := fun v => v = D.h₁ ∨ v = D.w₁ ∨ v = D.w₂
        have nrK2 : ¬ K₂ r := fun j => (D.O_ne_r_w j.last.1.last).1 rfl
        have dr3 : ¬ D3 r := fun h => h.elim (D.O_ne_r_w D.O_h₁).1.symm (fun h => h.elim wr.1.symm wr.2.1.symm)
        have disj3 : ∀ v, K₂ v → ¬ D3 v := fun v kv hd => by
          rcases hd with rfl | rfl | rfl
          · exact kv.last.2.2 rfl
          · exact (D.O_ne_r_w kv.last.1.last).2.1 rfl
          · exact (D.O_ne_r_w kv.last.1.last).2.2.1 rfl
        have few3 : sites G D3 ≤ 3 := by
          have h1 := sites_or (G := G) (fun v => v = D.h₁) (fun v => v = D.w₁ ∨ v = D.w₂)
          have h2 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂)
          have := sites_eq_one_6a (G := G) D.h₁; have := sites_eq_one_6a (G := G) D.w₁; have := sites_eq_one_6a (G := G) D.w₂
          dsimp only [D3]; omega
        have exK2 : ∀ u v, K₂ u → G.adj u v → K₂ v ∨ D3 v := fun u v hu uv => by
          by_cases ov : D.O v
          · have kv : D.K v := hu.last.1.tail uv ov
            by_cases rv : R v
            · exact absurd (Gcut0.exitK v u rv (G.symm uv) hu.last.1 hu.last.2.1) hu.last.2.2
            by_cases vh1 : v = D.h₁; · exact .inr (.inl vh1)
            exact .inl (hu.tail uv ⟨kv, rv, vh1⟩)
          · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
            rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
            · exact absurd uv (hKout_nr u ⟨hu.last.1, hu.last.2.1⟩)
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr rfl))
            · exact absurd uv (hK2_nw3 u hu)
            · exact absurd uv (hK2_nw4 u hu)
        have mU : mass G (fun v => D.P₂ v / 2) = 2 := D.full_half_four D.f₂
        obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (U := fun v => D.P₂ v / 2) nrK2 dr3 disj3 exK2
          (fun v hv => hP2_K2 v (by omega)) (by omega) few3
        have hcan : Can G (onSet K₂ ⊞ D.P₂) (single d 2) := (Can.deliver.2 hdel).more fun v => by
          have ev := D.f₂.even v; simp only [addBoard]; omega
        rcases hd with rfl | rfl | rfl
        · exact .inr hcan
        · exact .inl (hcan.trans (Can.move D.f₁.door.1))
        · exact .inl (hcan.trans (Can.move D.f₂.door.1))
      rcases hK2_dich with hK2win | hK2_to_h1
      · exact D.deliver_of_can w_R_win hK2win fun v => by
          have hc := D.cover v; have hkr := hcov_KR v
          have h2 : onSet K₂ v ≤ onSet K_out v := by
            by_cases kv : K₂ v
            · simp [onSet, K_out, kv, kv.last.1, kv.last.2.1]
            · simp [onSet, kv]
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      -- Clear `Rest := K_out' \ K₂` touching `w₃` or `w₄`!
      let Rest : V → Prop := fun v => K_out' v ∧ ¬ K₂ v
      have hK2_exK : ∀ a b, K₂ a → G.adj a b → K_out b → ¬ K₂ b → b = D.h₁ := fun a b ha ab kb nb =>
        Classical.byContradiction fun bh1 => nb (ha.tail ab ⟨kb.1, kb.2, bh1⟩)
      have hKno2_conn : ∀ a b, (K_out a ∧ ¬ K₂ a) → (K_out b ∧ ¬ K₂ b) → Join G (fun v => K_out v ∧ ¬ K₂ v) a b :=
        fun a b ha hb => comp_compl_of_shell_one hKout_conn hK2_exK ha.1 ha.2 hb.1 hb.2
      have hcov_K2Rest : ∀ v, onSet K₂ v + onSet Rest v + single D.h₁ 1 v ≤ onSet K_out v := fun v => by
        by_cases e : v = D.h₁
        · subst v; have n2 : ¬ K₂ D.h₁ := fun j => j.last.2.2 rfl
          have nr : ¬ Rest D.h₁ := fun h => h.1.2.2 rfl
          simp [onSet, single, K_out, n2, nr, D.K_h₁, Gcut0.nc]
        · by_cases k2 : K₂ v; · simp [onSet, single, K_out, Rest, e, k2, k2.last.1, k2.last.2.1]
          by_cases rs : Rest v; · simp [onSet, single, K_out, e, k2, rs, rs.1.1, rs.1.2.1]
          simp [onSet, single, e, k2, rs]
      have send_h1_Rest : ∀ {u d : V}, Rest u → G.adj u d → ¬ Rest d → Can G (single D.h₁ 2 ⊞ onSet Rest) (single d 1) := by
        intro u d hu ud nd
        have j1u := hKno2_conn D.h₁ u ⟨⟨D.K_h₁, Gcut0.nc⟩, fun j => j.last.2.2 rfl⟩ ⟨⟨hu.1.1, hu.1.2.1⟩, hu.2⟩
        obtain ⟨z, h1z, jzu⟩ := j1u.leave_last (Ne.symm hu.1.2.2)
        have jzu' : Join G Rest z u := jzu.mono fun _ h => ⟨⟨h.1.1.1, h.1.1.2, h.2⟩, h.1.2⟩
        exact (((Can.move h1z).left (onSet Rest)).trans
          ((D.send_one_from_extra jzu' ud nd).more fun v => by simp only [addBoard]; omega)).more fun v => by
            simp only [addBoard]; omega
      by_cases rw3 : ∃ u, Rest u ∧ G.adj u D.w₃
      · obtain ⟨u, hu, uw⟩ := rw3
        have nw3 : ¬ Rest D.w₃ := fun h => (D.O_ne_r_w h.1.1.last).2.2.2.1 rfl
        have s3 : Can G (onSet K₂ ⊞ D.P₂ ⊞ onSet Rest) (single D.w₃ 1) :=
          ((hK2_to_h1.left (onSet Rest)).trans (send_h1_Rest hu uw nw3)).more fun v => by simp only [addBoard]; omega
        have w1_step : Can G (single D.w₃ 1 ⊞ (onSet K₂ ⊞ D.P₂ ⊞ onSet Rest)) (single r 1) :=
          LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) s3
        refine Can.deliver.1 ((hR_flow3.left ((onSet K₂ ⊞ D.P₂ ⊞ onSet Rest) ⊞ (D.P₁ ⊞ single D.h₁ 1))).trans
          (((w1_step.add hP1_h1_win).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; have h2r := hcov_K2Rest v
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      by_cases rw4 : ∃ u, Rest u ∧ G.adj u D.w₄
      · obtain ⟨u, hu, uw⟩ := rw4
        have nw4 : ¬ Rest D.w₄ := fun h => (D.O_ne_r_w h.1.1.last).2.2.2.2 rfl
        have s4 : Can G (onSet K₂ ⊞ D.P₂ ⊞ onSet Rest) (single D.w₄ 1) :=
          ((hK2_to_h1.left (onSet Rest)).trans (send_h1_Rest hu uw nw4)).more fun v => by simp only [addBoard]; omega
        have w1_step : Can G (single D.w₄ 1 ⊞ (onSet K₂ ⊞ D.P₂ ⊞ onSet Rest)) (single r 1) :=
          LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) s4
        refine Can.deliver.1 ((hR_flow4.left ((onSet K₂ ⊞ D.P₂ ⊞ onSet Rest) ⊞ (D.P₁ ⊞ single D.h₁ 1))).trans
          (((w1_step.add hP1_h1_win).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; have h2r := hcov_K2Rest v
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      have hKout'_nw3 : ∀ u, K_out' u → ¬ G.adj u D.w₃ := fun u hu uw => by
        by_cases k2 : K₂ u; · exact hK2_nw3 u k2 uw
        exact rw3 ⟨u, ⟨hu, k2⟩, uw⟩
      have hKout'_nw4 : ∀ u, K_out' u → ¬ G.adj u D.w₄ := fun u hu uw => by
        by_cases k2 : K₂ u; · exact hK2_nw4 u k2 uw
        exact rw4 ⟨u, ⟨hu, k2⟩, uw⟩
      -- Step 6: Run `menger_cap (k = 2)` on `K₂` (`P₂ / 2`) to `Sink = {h₁ (1), w₁ (1)}`!
      let sup2 : V → Nat := fun v => D.P₂ v / 2
      let Sink2 : V → Prop := fun v => v = D.h₁ ∨ v = D.w₁
      have h1w1_ne : D.h₁ ≠ D.w₁ := (D.O_ne_r_w D.O_h₁).2.1
      have sup2_0 : ∀ v, Sink2 v → sup2 v = 0 := fun v hs => by
        have p0 : D.P₂ v = 0 := Classical.byContradiction fun h => by
          have hk := hP2_out v (by omega)
          rcases hs with rfl | rfl
          · exact hk.2.2 rfl
          · exact (D.O_ne_r_w hk.1.last).2.1 rfl
        simp [sup2, p0]
      have hB2 : ∀ v, ¬ Sink2 v → (@ite _ (K₂ v) (Classical.propDecidable _) 1 0) + 2 * sup2 v ≤ (onSet K₂ ⊞ D.P₂) v := fun v _ => by
        have ev := D.f₂.even v
        by_cases kv : K₂ v <;> simp [addBoard, onSet, sup2, kv] <;> omega
      rcases menger_cap (G := G) sup2 (fun _ => 1) K₂ Sink2 2 sup2_0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
      · have hcan := can_of_menger_cap (B := onSet K₂ ⊞ D.P₂) adj stop bal hB2
        have hsum : into G m D.h₁ + into G m D.w₁ = 2 := by
          have eq2 : total G.verts (fun v => if Sink2 v then into G m v else 0) =
              total G.verts (fun v => (if v = D.h₁ then into G m D.h₁ else 0) + (if v = D.w₁ then into G m D.w₁ else 0)) :=
            total_congr fun v _ => by
              by_cases e1 : v = D.h₁; · subst v; simp [Sink2, h1w1_ne]
              by_cases e2 : v = D.w₁; · subst v; simp [Sink2, e1]
              simp [Sink2, e1, e2]
          have hit' : total G.verts (fun v => if Sink2 v then into G m v else 0) = 2 :=
            (total_congr fun v _ => by by_cases hs : Sink2 v <;> simp [hs]).trans hit
          rw [eq2, total_add, total_ite_eq G.nodup (G.complete D.h₁), total_ite_eq G.nodup (G.complete D.w₁)] at hit'
          exact hit'
        have c1 : into G m D.h₁ ≤ 1 := cap D.h₁ (.inl rfl)
        have c2 : into G m D.w₁ ≤ 1 := cap D.w₁ (.inr rfl)
        have hflow : Can G (onSet K₂ ⊞ D.P₂) (single D.h₁ 1 ⊞ single D.w₁ 1) := hcan.less fun v => by
          by_cases e1 : v = D.h₁; · subst v; simp [Sink2, addBoard, single, h1w1_ne]; omega
          by_cases e2 : v = D.w₁; · subst v; simp [Sink2, addBoard, single, e1]; omega
          simp [addBoard, single, e1, e2]
        have w1_step : Can G (single D.w₁ 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (hR_to_h1.trans (Can.move D.f₁.hw))
        refine Can.deliver.1 ((hflow.left ((onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (D.P₁ ⊞ single D.h₁ 1))).trans
          (((w1_step.add hP1_h1_win).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; have h2r := hcov_K2Rest v
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- Cut `M₂₀ := S₀ ∩ K₂`: `supp P₂ ⊆ M₂₀`, `M₂₀ ≁ w₁`, unique `K₂ ∪ {h₁}`-exit `q`!
        let M₂₀ : V → Prop := fun v => S₀ v ∧ K₂ v
        have hcut : total G.verts (fun v => if ¬ M₂₀ v then sup2 v else 0) +
            sites G (fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) +
            (if ∃ a, M₂₀ a ∧ G.adj a D.h₁ then 1 else 0) +
            (if ∃ a, M₂₀ a ∧ G.adj a D.w₁ then 1 else 0) ≤ 1 := by
          have hsup : total G.verts (fun v => if ¬ M₂₀ v then sup2 v else 0) =
              total G.verts (fun v => if ¬ S₀ v then sup2 v else 0) :=
            total_congr fun v _ => by
              by_cases kv : K₂ v; · by_cases sv : S₀ v <;> simp [M₂₀, sv, kv]
              · have pz : D.P₂ v = 0 := Classical.byContradiction fun h => kv (hP2_K2 v (by omega))
                simp [sup2, pz]
          have eq_rhs : sites G (fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) +
              (if ∃ a, M₂₀ a ∧ G.adj a D.h₁ then 1 else 0) + (if ∃ a, M₂₀ a ∧ G.adj a D.w₁ then 1 else 0) =
              total G.verts (fun w => (if ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w then 1 else 0) +
                (if w = D.h₁ then (if ∃ a, M₂₀ a ∧ G.adj a D.h₁ then 1 else 0) else 0) +
                (if w = D.w₁ then (if ∃ a, M₂₀ a ∧ G.adj a D.w₁ then 1 else 0) else 0)) := by
            rw [total_add, total_add, total_ite_eq G.nodup (G.complete D.h₁), total_ite_eq G.nodup (G.complete D.w₁)]
            unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w <;> simp [h]
          have le_cut : total G.verts (fun w => (if ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w then 1 else 0) +
                (if w = D.h₁ then (if ∃ a, M₂₀ a ∧ G.adj a D.h₁ then 1 else 0) else 0) +
                (if w = D.w₁ then (if ∃ a, M₂₀ a ∧ G.adj a D.w₁ then 1 else 0) else 0)) ≤
              total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
                (@ite _ (Sink2 w) (Classical.propDecidable _) 1 (@ite _ (K₂ w) (Classical.propDecidable _) 1 0)) else 0) := by
            refine total_le_total fun w _ => ?_
            by_cases wh1 : w = D.h₁
            · subst w; have nrs : ¬ S₀ D.h₁ := fun h => subS D.h₁ h (.inl rfl)
              have nk1 : ¬ K₂ D.h₁ := fun j => j.last.2.2 rfl
              simp only [nk1, h1w1_ne, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ a, M₂₀ a ∧ G.adj a D.h₁
              · obtain ⟨a, ha, ah⟩ := ex; have ex' : ∃ a, M₂₀ a ∧ G.adj a D.h₁ := ⟨a, ha, ah⟩
                have h2 : ¬ S₀ D.h₁ ∧ ∃ u, S₀ u ∧ G.adj u D.h₁ := ⟨nrs, a, ha.1, ah⟩
                have hs : Sink2 D.h₁ := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
              · simp only [if_neg ex]; omega
            · by_cases ww1 : w = D.w₁
              · subst w; have nrs : ¬ S₀ D.w₁ := fun h => subS D.w₁ h (.inr rfl)
                have nkw : ¬ K₂ D.w₁ := fun j => (D.O_ne_r_w j.last.1.last).2.1 rfl
                simp only [nkw, wh1, false_and, and_false, if_false, ite_true]
                by_cases ex : ∃ a, M₂₀ a ∧ G.adj a D.w₁
                · obtain ⟨a, ha, ah⟩ := ex; have ex' : ∃ a, M₂₀ a ∧ G.adj a D.w₁ := ⟨a, ha, ah⟩
                  have h2 : ¬ S₀ D.w₁ ∧ ∃ u, S₀ u ∧ G.adj u D.w₁ := ⟨nrs, a, ha.1, ah⟩
                  have hs : Sink2 D.w₁ := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
                · simp only [if_neg ex]; omega
              · simp only [wh1, ww1, if_false]
                by_cases hw : ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w
                · obtain ⟨nmw, kw, a, ha, aw⟩ := hw
                  have hw' : ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w := ⟨nmw, kw, a, ha, aw⟩
                  have nrs : ¬ S₀ w := fun h => nmw ⟨h, kw⟩
                  have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, a, ha.1, aw⟩
                  have ns : ¬ Sink2 w := fun hs => hs.elim wh1 ww1
                  simp only [if_pos hw', if_pos h2, if_neg ns, if_pos kw]; omega
                · simp only [if_neg hw]; omega
          omega
        have hM_ne : ∃ a₀, M₂₀ a₀ := by
          apply Classical.byContradiction; intro no
          have hle : total G.verts sup2 ≤ total G.verts (fun v => if ¬ M₂₀ v then sup2 v else 0) :=
            total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
          have ms : total G.verts sup2 = 2 := D.full_half_four D.f₂
          omega
        obtain ⟨a₀, ha₀⟩ := hM_ne
        have hbd1 : 1 ≤ sites G (fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) +
            (if ∃ a, M₂₀ a ∧ G.adj a D.h₁ then 1 else 0) := by
          obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn hKout_conn ⟨ha₀.2.last.1, ha₀.2.last.2.1⟩ ha₀
            ⟨D.K_h₁, Gcut0.nc⟩ (fun h => h.2.last.2.2 rfl)
          by_cases k2b : K₂ b
          · have := sites_drop (G := G) (p := fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) (a := b) ⟨nmb, k2b, a, ma, ab⟩
            omega
          · have bh1 : b = D.h₁ := hK2_exK a b ma.2 ab kb k2b
            have ex : ∃ a, M₂₀ a ∧ G.adj a D.h₁ := ⟨a, ma, bh1 ▸ ab⟩
            rw [if_pos ex]; omega
        have hsup0 : total G.verts (fun v => if ¬ M₂₀ v then sup2 v else 0) = 0 := by omega
        have hM20_nw1 : ∀ a, M₂₀ a → ¬ G.adj a D.w₁ := fun a ma aw => by
          have ex : ∃ a, M₂₀ a ∧ G.adj a D.w₁ := ⟨a, ma, aw⟩; rw [if_pos ex] at hcut; omega
        have hP2_M20 : ∀ v, 1 ≤ D.P₂ v → M₂₀ v := fun v hv => Classical.byContradiction fun nm => by
          have hle := le_total_of_mem (f := fun v => if ¬ M₂₀ v then sup2 v else 0) (G.complete v)
          have ev := D.f₂.even v
          have hp : 1 ≤ (if ¬ M₂₀ v then sup2 v else 0) := by simp [nm, sup2]; omega
          omega
        have ha2M0 : M₂₀ a₂ := hP2_M20 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
        have hex_uniq : ∃ q, (K₂ q ∨ q = D.h₁) ∧ ¬ M₂₀ q ∧ ∀ a b, M₂₀ a → G.adj a b → K_out b → ¬ M₂₀ b → b = q := by
          by_cases hh : ∃ a, M₂₀ a ∧ G.adj a D.h₁
          · have hsh0 : sites G (fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) = 0 := by rw [if_pos hh] at hcut; omega
            refine ⟨D.h₁, .inr rfl, fun h => h.2.last.2.2 rfl, fun a b ma ab kb nmb => ?_⟩
            by_cases k2b : K₂ b
            · exfalso
              have := sites_drop (G := G) (p := fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) (a := b) ⟨nmb, k2b, a, ma, ab⟩
              omega
            · exact hK2_exK a b ma.2 ab kb k2b
          · have hsh1 : sites G (fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) = 1 := by rw [if_neg hh] at hcut hbd1; omega
            obtain ⟨q, nmq, k2q, a', ma', aq⟩ := site_of (G := G) (p := fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) (by omega)
            refine ⟨q, .inl k2q, nmq, fun a b ma ab kb nmb => ?_⟩
            have k2b : K₂ b := Classical.byContradiction fun nk => hh ⟨a, ma, (hK2_exK a b ma.2 ab kb nk) ▸ ab⟩
            apply Classical.byContradiction; intro bq
            have d1 := sites_drop (G := G) (p := fun w => ¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) (a := q) ⟨nmq, k2q, a', ma', aq⟩
            have d2 := sites_drop (G := G) (p := fun w => (¬ M₂₀ w ∧ K₂ w ∧ ∃ a, M₂₀ a ∧ G.adj a w) ∧ w ≠ q)
              (a := b) ⟨⟨nmb, k2b, a, ma, ab⟩, bq⟩
            omega
        obtain ⟨q, hqK2, nqM0, hexM0⟩ := hex_uniq
        -- Check `M₂₀ D.h₂`: if `¬ M₂₀ D.h₂`, `q = h₂` ⇒ `cutless_of_two` on `Join M₂₀ a₂` hits `w₂` ⇒ wins with `w_R_win`!
        by_cases hh2M : M₂₀ D.h₂
        · let M₂ : V → Prop := Join G M₂₀ D.h₂
          have hM2_sub : ∀ v, M₂ v → K₂ v := fun v j => j.last.2
          have hP2_M2 : ∀ v, 1 ≤ D.P₂ v → M₂ v := fun v hv => by
            have vh2 : G.adj v D.h₂ := by
              by_cases e1 : v = a₂; · exact e1 ▸ ha₂
              by_cases e2 : v = b₂; · exact e2 ▸ hb₂
              rw [hP₂ v] at hv; simp [single, e1, e2] at hv
            exact (Join.refl hh2M).tail (G.symm vh2) (hP2_M20 v hv)
          have ha2M2 : M₂ a₂ := hP2_M2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
          have hb2M2 : M₂ b₂ := hP2_M2 b₂ (by rw [hP₂ b₂]; simp [single])
          have hM2_exAll : ∀ u v, M₂ u → G.adj u v → M₂ v ∨ v = q ∨ v = D.w₂ := fun u v hu uv => by
            by_cases ov : D.O v
            · have kv : D.K v := hu.last.2.last.1.tail uv ov
              by_cases rv : R v
              · exact absurd (Gcut0.exitK v u rv (G.symm uv) hu.last.2.last.1 hu.last.2.last.2.1) hu.last.2.last.2.2
              by_cases mv : M₂₀ v; · exact .inl (hu.tail uv mv)
              exact .inr (.inl (hexM0 u v hu.last uv ⟨kv, rv⟩ mv))
            · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
              rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd uv (hKout_nr u ⟨hu.last.2.last.1, hu.last.2.last.2.1⟩)
              · exact absurd uv (hM20_nw1 u hu.last)
              · exact .inr (.inr rfl)
              · exact absurd uv (hK2_nw3 u hu.last.2)
              · exact absurd uv (hK2_nw4 u hu.last.2)
          have hM2_exK : ∀ u v, M₂ u → G.adj u v → K_out v → ¬ M₂ v → v = q := fun u v hu uv kv nm => by
            rcases hM2_exAll u v hu uv with h | h | h
            · exact absurd h nm
            · exact h
            · exact absurd rfl (h ▸ (D.O_ne_r_w kv.1.last).2.2.1)
          have nqM2 : ¬ M₂ q := fun j => nqM0 j.last
          have hq_Kout : K_out q := hqK2.elim (fun j => ⟨j.last.1, j.last.2.1⟩) (fun e => e ▸ ⟨D.K_h₁, Gcut0.nc⟩)
          -- `S₁ := Join (M₂ \ {h₂}) a₂` avoiding `h₂`: if `S₁ ~ w₂`, wins with `w_R_win`; else `S₁ ~ q`!
          let S₁ : V → Prop := Join G (fun v => M₂ v ∧ v ≠ D.h₂) a₂
          have ha2_nh2 : a₂ ≠ D.h₂ := fun e => G.irrefl _ (e ▸ ha₂)
          have nrS1 : ¬ S₁ r := fun j => (D.O_ne_r_w j.last.1.last.2.last.1.last).1 rfl
          obtain ⟨u_s, z_s, hu_s, nz_s, uz_s, zh2_s, _⟩ :=
            cutless_of_two D.conn S₁ D.h₂ (D.O_ne_r_w D.O_h₂).1 ⟨a₂, .refl ⟨ha2M2, ha2_nh2⟩⟩ nrS1 (fun _ _ => id)
          have hzs_qw : z_s = q ∨ z_s = D.w₂ := by
            rcases hM2_exAll u_s z_s hu_s.last.1 uz_s with mz | hq' | hw'
            · exact absurd (hu_s.tail uz_s ⟨mz, zh2_s⟩) nz_s
            · exact .inl hq'
            · exact .inr hw'
          rcases hzs_qw with zsq | zsw2
          · have nqS1 : ¬ S₁ q := fun j => nqM2 j.last.1
            have hS1_q : Can G (onSet S₁ ⊞ single a₂ 2) (single q 1) :=
              D.send_one_from_comp (Join.in_comp hu_s (.refl ⟨ha2M2, ha2_nh2⟩)) (zsq ▸ uz_s) nqS1
            have honS1_h2 : ∀ v, onSet S₁ v + single D.h₂ 1 v ≤ onSet M₂ v := fun v => by
              by_cases e : v = D.h₂
              · subst v; have ns : ¬ S₁ D.h₂ := fun j => j.last.2 rfl
                simp [onSet, single, ns, M₂, Join.refl hh2M]
              · by_cases sv : S₁ v; · simp [onSet, single, e, sv, sv.last.1]
                simp [onSet, single, e, sv]
            -- Clear `Rest ~ w₂`!
            by_cases rw2 : ∃ u, Rest u ∧ G.adj u D.w₂
            · obtain ⟨u, hu, uw⟩ := rw2
              have nw2 : ¬ Rest D.w₂ := fun h => (D.O_ne_r_w h.1.1.last).2.2.1 rfl
              have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Rest ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                LeafFiveProof.can_join_door D.f₂.door.1 ((hR_to_h1.left (onSet Rest)).trans (send_h1_Rest hu uw nw2))
                  (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
              -- Send `S₁ ⊞ a₂ → q (1)` → `h₁ (1)` inside `K₂ \ M₂` + `P₁` + `single h₁ 1` = `h₁ (4) → r (1)`!
              have sq_h1 : Can G (onSet S₁ ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v)) (single D.h₁ 1) := by
                rcases hqK2 with k2q | rfl
                · have hK2_noM : ∀ a b, (K_out a ∧ ¬ M₂ a) → (K_out b ∧ ¬ M₂ b) → Join G (fun v => K_out v ∧ ¬ M₂ v) a b :=
                    fun a b ha hb => comp_compl_of_shell_one hKout_conn hM2_exK ha.1 ha.2 hb.1 hb.2
                  obtain ⟨p, jp, ph1⟩ := (hK2_noM q D.h₁ ⟨hq_Kout, nqM2⟩ ⟨⟨D.K_h₁, Gcut0.nc⟩, fun j => j.last.2.last.2.2 rfl⟩).hit_first k2q.last.2.2
                  have hjp : ∀ y, Join G (fun x => (K_out x ∧ ¬ M₂ x) ∧ x ≠ D.h₁) q y → Join G (fun v => K₂ v ∧ ¬ M₂ v) q y := by
                    intro y j; induction j with
                    | refl => exact .refl ⟨k2q, nqM2⟩
                    | @tail x y _ xy hy ih => exact ih.tail xy ⟨ih.last.1.tail xy ⟨hy.1.1.1, hy.1.1.2, hy.2⟩, hy.1.2⟩
                  have jp' := hjp p jp
                  exact ((hS1_q.left (onSet (fun v => K₂ v ∧ ¬ M₂ v))).trans
                    ((D.send_one_from_extra jp' ph1 (fun h => h.1.last.2.2 rfl)).more fun v => by simp only [addBoard]; omega)).more fun v => by
                      simp only [addBoard]; omega
                · exact hS1_q.more fun v => by simp only [addBoard]; omega
              have w2 : Can G (onSet S₁ ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v) ⊞ (D.P₁ ⊞ single D.h₁ 1)) (single r 1) :=
                ((sq_h1.left (D.P₁ ⊞ single D.h₁ 1)).trans (hP1_h1_win.more fun v => by simp only [addBoard]; omega)).more fun v => by
                  simp only [addBoard]; omega
              exact D.deliver_of_can w1 w2 fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have h2r := hcov_K2Rest v
                have hp2 := hP₂ v; have hs1 := honS1_h2 v
                have hon : onSet M₂ v + onSet (fun v => K₂ v ∧ ¬ M₂ v) v ≤ onSet K₂ v := by
                  by_cases mv : M₂ v; · simp [onSet, mv, hM2_sub v mv]
                  by_cases kv : K₂ v <;> simp [onSet, mv, kv]
                unfold FFHH.O at hkr; simp only [addBoard]; omega
            -- Clear `(K₂ \ M₂) ~ w₂`!
            by_cases k2mw2 : ∃ u, K₂ u ∧ ¬ M₂ u ∧ G.adj u D.w₂
            · obtain ⟨u, k2u, nmu, uw⟩ := k2mw2
              have hq_ne_h1 : q ≠ D.h₁ := fun e => by
                -- If `q = h₁`, `M₂` exits `K₂` nowhere ⇒ `M₂ = K₂`, contradicting `k2u ∧ ¬ M₂ u`!
                have j2u : Join G K₂ D.h₂ u := Join.in_comp k2u (.refl hh2K')
                obtain ⟨a, b, ma, k2b, nmb, ab⟩ := exists_shell_of_conn (fun x y hx hy => Join.in_comp (hx.symm.trans hy) hx)
                  (.refl hh2K') (.refl hh2M) k2u nmu
                exact k2b.last.2.2 (e ▸ hM2_exK a b ma ab ⟨k2b.last.1, k2b.last.2.1⟩ nmb)
              have k2q : K₂ q := hqK2.resolve_right hq_ne_h1
              have jqu : Join G (fun v => K₂ v ∧ ¬ M₂ v) q u :=
                comp_compl_of_shell_one (fun x y hx hy => Join.in_comp (hx.symm.trans hy) hx)
                  (fun a b ha ab kb nb => hM2_exK a b ha ab ⟨kb.last.1, kb.last.2.1⟩ nb) k2q nqM2 k2u nmu
              have nw2 : ¬ (K₂ D.w₂ ∧ ¬ M₂ D.w₂) := fun h => (D.O_ne_r_w h.1.last.1.last).2.2.1 rfl
              have sw2 : Can G (onSet S₁ ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v)) (single D.w₂ 1) :=
                ((hS1_q.left (onSet (fun v => K₂ v ∧ ¬ M₂ v))).trans
                  ((D.send_one_from_extra jqu uw nw2).more fun v => by simp only [addBoard]; omega)).more fun v => by
                    simp only [addBoard]; omega
              have w1 : Can G (onSet S₁ ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v) ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                LeafFiveProof.can_join_door D.f₂.door.1 sw2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
              exact D.deliver_of_can w1 w_R_win fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have h2r := hcov_K2Rest v
                have hp2 := hP₂ v; have hs1 := honS1_h2 v
                have hon : onSet M₂ v + onSet (fun v => K₂ v ∧ ¬ M₂ v) v ≤ onSet K₂ v := by
                  by_cases mv : M₂ v; · simp [onSet, mv, hM2_sub v mv]
                  by_cases kv : K₂ v <;> simp [onSet, mv, kv]
                unfold FFHH.O at hkr; simp only [addBoard]; omega
            -- Now ALL of `K_out' \ M₂` misses `r, w₂, w₃, w₄`!
            have hKout'_noM2_nw2 : ∀ u, K_out' u → ¬ M₂ u → ¬ G.adj u D.w₂ := fun u hu nmu uw => by
              by_cases k2 : K₂ u; · exact k2mw2 ⟨u, k2, nmu, uw⟩
              exact rw2 ⟨u, ⟨hu, k2⟩, uw⟩
            -- Split on `q = D.h₁` vs `q ≠ D.h₁`!
            let rS : {v // D.S v} := ⟨r, D.S_r⟩
            let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
            let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
            let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
            let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
            let h1S : {v // D.S v} := ⟨D.h₁, .inl D.K_h₁⟩
            let a2S : {v // D.S v} := ⟨a₂, .inl ha2K'.1⟩
            let x3S : {v // D.S v} := ⟨D.x₃, .inl (Gcut0.sub D.x₃ Gcut0.x3)⟩
            let x4S : {v // D.S v} := ⟨D.x₄, .inl (Gcut0.sub D.x₄ Gcut0.x4)⟩
            let P34H : Board {v // D.S v} := single x3S 2 ⊞ single x4S 2
            have hP34_four : mass D.subGraph P34H = 4 := by
              show mass D.subGraph (single x3S 2 ⊞ single x4S 2) = 4; simp only [mass_add, mass_single]
            have dne : ∀ {a b : V} {ha : D.S a} {hb : D.S b}, a ≠ b → (⟨a, ha⟩ : {v // D.S v}) ≠ ⟨b, hb⟩ :=
              fun h e => h (congrArg Subtype.val e)
            by_cases qh1 : q = D.h₁
            · subst qh1
              -- `q = h₁`: check `Delivers (onSet M₂ ⊞ single a₂ 2 ⊞ single h₁ 2) w₂ 2` via `weak_pair_add_two`!
              by_cases add2 : Delivers G (onSet M₂ ⊞ single a₂ 2 ⊞ single D.h₁ 2) D.w₂ 2
              · by_cases alone2 : Delivers G (onSet M₂ ⊞ D.P₂) D.w₂ 2
                · exact D.deliver_of_can ((Can.deliver.2 alone2).trans (Can.move D.f₂.door.1)) w_R_win fun v => by
                    have hc := D.cover v; have hkr := hcov_KR v
                    have h2 : onSet M₂ v ≤ onSet K_out v := by
                      by_cases mv : M₂ v
                      · simp [onSet, K_out, mv, (hM2_sub v mv).last.1, (hM2_sub v mv).last.2.1]
                      · simp [onSet, mv]
                    unfold FFHH.O at hkr; simp only [addBoard]; omega
                obtain ⟨T₁, T₂, sT1, sT2, dT12, hT1, hT2⟩ := weak_pair_add_two D.conn D.f₂
                  (fun v => by have := hP₂ v; omega) ha₂ hb₂ (.refl hh2M) ha2M2 hb2M2 nqM2
                  (D.O_ne_r_w D.O_h₁).2.2.1
                  (fun v mv => have h := D.O_ne_r_w (hM2_sub v mv).last.1.last; ⟨h.1, h.2.2.1⟩)
                  hM2_exAll alone2 add2
                have w1 : Can G (onSet T₂ ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                  LeafFiveProof.can_join_door D.f₂.door.1
                    (((hR_to_h1.left (onSet T₂)).trans (hT2.more fun v => by simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega)
                    (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
                have w2 : Can G (onSet T₁ ⊞ single a₂ 2 ⊞ (D.P₁ ⊞ single D.h₁ 1)) (single r 1) :=
                  ((hT1.left (D.P₁ ⊞ single D.h₁ 1)).trans (hP1_h1_win.more fun v => by simp only [addBoard]; omega)).more fun v => by
                    simp only [addBoard]; omega
                exact D.deliver_of_can w1 w2 fun v => by
                  have hc := D.cover v; have hkr := hcov_KR v; have h2r := hcov_K2Rest v; have hp2 := hP₂ v
                  have hon : onSet T₁ v + onSet T₂ v + single D.h₂ 1 v ≤ onSet M₂ v := by
                    by_cases e : v = D.h₂
                    · subst v; have n1 : ¬ T₁ D.h₂ := fun h => (sT1 _ h).2 rfl
                      have n2 : ¬ T₂ D.h₂ := fun h => (sT2 _ h).2 rfl
                      simp [onSet, single, n1, n2, M₂, Join.refl hh2M]
                    · by_cases t1 : T₁ v; · simp [onSet, single, e, t1, dT12 v t1, (sT1 v t1).1]
                      by_cases t2 : T₂ v; · simp [onSet, single, e, t1, t2, (sT2 v t2).1]
                      simp [onSet, single, e, t1, t2]
                  have hm : onSet M₂ v ≤ onSet K₂ v := by
                    by_cases mv : M₂ v
                    · simp [onSet, mv, hM2_sub v mv]
                    · simp [onSet, mv]
                  unfold FFHH.O at hkr; simp only [addBoard]; omega
              -- Call `single_cut_c_contradiction` on `D.subGraph` (`c = h₁, A = R, B = M₂, Rest = K_out' \ M₂`)!
              exfalso
              refine single_cut_c_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
                (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := h1S) (b := a2S)
                (A := fun x => R x.1) (B_set := fun x => M₂ x.1) (Rest := fun x => K_out' x.1 ∧ ¬ M₂ x.1)
                (DA := fun w => w = w3S ∨ w = w4S) (DB := fun w => w = w2S) (DR := fun w => w = w1S) (P_A := P34H)
                (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
                (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
                (fun w => ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                  fun h => by rcases h with (rfl | rfl) | rfl | rfl <;> simp⟩)
                (fun w h1 h2 => h1.elim (fun e => dne D.dw₂₃ (h2.symm.trans e)) (fun e => dne D.dw₂₄ (h2.symm.trans e)))
                (fun w h1 h2 => h1.elim (fun e => dne D.dw₁₃ (h2.symm.trans e)) (fun e => dne D.dw₁₄ (h2.symm.trans e)))
                (fun w h1 h2 => dne D.dw₁₂ (h2.symm.trans h1))
                (fun x hx => have h := D.O_ne_r_w (Gcut0.sub x.1 hx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
                (fun x hx => have h := D.O_ne_r_w (hM2_sub x.1 hx).last.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
                (fun x hx => have h := D.O_ne_r_w hx.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
                (have h := D.O_ne_r_w D.O_h₁; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut0.nc, nqM2, fun hx => hx.1.2.2 rfl, D.h₁_nr⟩)
                (fun x xr xw1 xw2 xw3 xw4 xh1 => by
                  have kx := D.sub_eq_K xr xw1 xw2 xw3 xw4
                  by_cases rx : R x.1; · exact .inl rx
                  by_cases mx : M₂ x.1; · exact .inr (.inl mx)
                  exact .inr (.inr ⟨⟨kx, rx, fun e => xh1 (Subtype.ext e)⟩, mx⟩))
                (fun x rx mx => (hM2_sub x.1 mx).last.2.1 rx)
                (fun x rx hx => hx.1.2.1 rx)
                (fun x mx hx => hx.2 mx)
                (fun x hx => by
                  by_cases e3 : x = x3S; · exact e3 ▸ Gcut0.x3
                  by_cases e4 : x = x4S; · exact e4 ▸ Gcut0.x4
                  simp [P34H, addBoard, single, e3, e4] at hx)
                hP34_four (fun x => by simp only [P34H, addBoard, single]; split <;> split <;> omega) ha2M2
                (fun u v hu uv => by
                  rcases Gcut0.ex_all D u.1 v.1 hu uv with h | h | h | h
                  · exact .inl h
                  · exact .inr (.inl (Subtype.ext h))
                  · exact .inr (.inr (.inl (Subtype.ext h)))
                  · exact .inr (.inr (.inr (Subtype.ext h))))
                (fun u v hu uv => by
                  rcases hM2_exAll u.1 v.1 hu uv with h | h | h
                  · exact .inl h
                  · exact .inr (.inl (Subtype.ext h))
                  · exact .inr (.inr (Subtype.ext h)))
                (fun u v hu uv => by
                  have huv : G.adj u.1 v.1 := uv
                  by_cases ov : D.O v.1
                  · have kv : D.K v.1 := hu.1.1.tail huv ov
                    by_cases rv : R v.1; · exact absurd (Gcut0.exitK v.1 u.1 rv (G.symm huv) hu.1.1 hu.1.2.1) hu.1.2.2
                    by_cases vh1 : v.1 = D.h₁; · exact .inr (.inl (Subtype.ext vh1))
                    by_cases mv : M₂ v.1
                    · rcases hM2_exAll v.1 u.1 mv (G.symm huv) with mu | uh1 | uw2
                      · exact absurd mu hu.2
                      · exact absurd uh1 hu.1.2.2
                      · exact absurd uw2 (D.O_ne_r_w hu.1.1.last).2.2.1
                    exact .inl ⟨⟨kv, rv, vh1⟩, mv⟩
                  · have cz : C v.1 = 0 := (D.not_O_iff_zero v.1).1 ov
                    rcases D.only_zero v.1 cz with e | e | e | e | e
                    · rw [e] at huv; exact absurd huv (hKout_nr u.1 ⟨hu.1.1, hu.1.2.1⟩)
                    · exact .inr (.inr (Subtype.ext e))
                    · rw [e] at huv; exact absurd huv (hKout'_noM2_nw2 u.1 hu.1 hu.2)
                    · rw [e] at huv; exact absurd huv (hKout'_nw3 u.1 hu.1)
                    · rw [e] at huv; exact absurd huv (hKout'_nw4 u.1 hu.1))
                (fun w hw hd => by
                  rcases hw with rfl | rfl
                  · exact del3 (D.subGraph_delivers (fun x => by simp only [P34H, addBoard, onSet, D.single_sub_eq, x3S, x4S, h1S]; omega) hd)
                  · exact del4 (D.subGraph_delivers (fun x => by simp only [P34H, addBoard, onSet, D.single_sub_eq, x3S, x4S, h1S]; omega) hd))
                (fun w hw hd => by
                  rw [hw] at hd
                  exact add2 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a2S, h1S]; omega) hd))
            · -- `q ≠ h₁`: clear `Delivers (onSet M₂ ⊞ single a₂ 2 ⊞ single q 1) w₂ 2`, then call `case_h1_q_ne_h1_contradiction`!
              by_cases del2 : Delivers G (onSet M₂ ⊞ single a₂ 2 ⊞ single q 1) D.w₂ 2
              · exact D.deliver_of_can ((Can.deliver.2 del2).trans (Can.move D.f₂.door.1)) w_R_win fun v => by
                  have hc := D.cover v; have hkr := hcov_KR v; have hp2 := hP₂ v
                  have hon : onSet M₂ v + single q 1 v ≤ onSet K_out v := by
                    by_cases e : v = q; · subst v; simp [onSet, single, nqM2, hq_Kout]
                    by_cases mv : M₂ v; · simp [onSet, single, K_out, e, mv, (hM2_sub v mv).last.1, (hM2_sub v mv).last.2.1]
                    simp [onSet, single, e, mv]
                  unfold FFHH.O at hkr; simp only [addBoard]; omega
              exfalso
              let qS : {v // D.S v} := ⟨q, .inl hq_Kout.1⟩
              have k2q : K₂ q := hqK2.resolve_right qh1
              refine case_h1_q_ne_h1_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
                (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (h₁ := h1S) (q := qS) (a₂ := a2S)
                (R := fun x => R x.1) (M₂ := fun x => M₂ x.1) (P₃₄ := P34H)
                (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
                (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne (Ne.symm qh1))
                (fun x hx => have h := D.O_ne_r_w (Gcut0.sub x.1 hx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
                (fun x hx => have h := D.O_ne_r_w (hM2_sub x.1 hx).last.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
                (have h := D.O_ne_r_w D.O_h₁; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut0.nc, fun m => (hM2_sub _ m).last.2.2 rfl⟩)
                (have h := D.O_ne_r_w hq_Kout.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hq_Kout.2, nqM2⟩)
                (fun x rx mx => (hM2_sub x.1 mx).last.2.1 rx)
                (fun x hx => by
                  by_cases e3 : x = x3S; · exact e3 ▸ Gcut0.x3
                  by_cases e4 : x = x4S; · exact e4 ▸ Gcut0.x4
                  simp [P34H, addBoard, single, e3, e4] at hx)
                hP34_four (fun x => by simp only [P34H, addBoard, single]; split <;> split <;> omega) ha2M2
                (fun u v hu uv => by
                  rcases Gcut0.ex_all D u.1 v.1 hu uv with h | h | h | h
                  · exact .inl h
                  · exact .inr (.inl (Subtype.ext h))
                  · exact .inr (.inr (.inl (Subtype.ext h)))
                  · exact .inr (.inr (.inr (Subtype.ext h))))
                (fun u v hu uv => by
                  rcases hM2_exAll u.1 v.1 hu uv with h | h | h
                  · exact .inl h
                  · exact .inr (.inl (Subtype.ext h))
                  · exact .inr (.inr (Subtype.ext h)))
                (fun v hv => by
                  have huv : G.adj D.h₁ v.1 := hv
                  refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at huv; exact D.h₁_nr huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w2S] at h; rw [h] at huv; exact D.h₁_nw D.w₂ (.inl rfl) huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w3S] at h; rw [h] at huv; exact D.h₁_nw D.w₃ (.inr (.inl rfl)) huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w4S] at h; rw [h] at huv; exact D.h₁_nw D.w₄ (.inr (.inr rfl)) huv⟩)
                (fun v hv => by
                  have huv : G.adj q v.1 := hv
                  refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at huv; exact hKout_nr q hq_Kout huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w2S] at h; rw [h] at huv; exact hKout'_noM2_nw2 q k2q.last nqM2 huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w3S] at h; rw [h] at huv; exact hKout'_nw3 q k2q.last huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w4S] at h; rw [h] at huv; exact hKout'_nw4 q k2q.last huv⟩)
                (fun u v unr unw1 unw2 unw3 unw4 nru nmu unh1 unq uv => by
                  have huv : G.adj u.1 v.1 := uv
                  have ku : K_out' u.1 := ⟨D.sub_eq_K unr unw1 unw2 unw3 unw4, nru, fun e => unh1 (Subtype.ext e)⟩
                  refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at huv; exact hKout_nr u.1 ⟨ku.1, ku.2.1⟩ huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w2S] at h; rw [h] at huv; exact hKout'_noM2_nw2 u.1 ku nmu huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w3S] at h; rw [h] at huv; exact hKout'_nw3 u.1 ku huv,
                    fun e => by have h := congrArg Subtype.val e; dsimp only [w4S] at h; rw [h] at huv; exact hKout'_nw4 u.1 ku huv⟩)
                (fun hd => del3 (D.subGraph_delivers (fun x => by simp only [P34H, addBoard, onSet, D.single_sub_eq, x3S, x4S, h1S]; omega) hd))
                (fun hd => del4 (D.subGraph_delivers (fun x => by simp only [P34H, addBoard, onSet, D.single_sub_eq, x3S, x4S, h1S]; omega) hd))
                (fun hd => del2 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a2S, qS]; omega) hd))
          · -- `S₁ ~ w₂`: `(S₁ ⊞ a₂ → w₂ (1)) + (b₂, h₂ → w₂ (1))` (first delivery) + `w_R_win` (second delivery)!
            have nw2S : ¬ S₁ D.w₂ := fun j => (D.O_ne_r_w j.last.1.last.2.last.1.last).2.2.1 rfl
            have w1 : Can G (onSet S₁ ⊞ single a₂ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D.f₂.door.1
                (D.send_one_from_comp (Join.in_comp hu_s (.refl ⟨ha2M2, ha2_nh2⟩)) (zsw2 ▸ uz_s) nw2S)
                (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
            exact D.deliver_of_can w1 w_R_win fun v => by
              have hc := D.cover v; have hkr := hcov_KR v; have hp2 := hP₂ v
              have hon : onSet S₁ v + single D.h₂ 1 v ≤ onSet K_out v := by
                by_cases e : v = D.h₂
                · subst v; have ns : ¬ S₁ D.h₂ := fun j => j.last.2 rfl
                  simp [onSet, single, K_out, ns, j12, Gcut0.nh2]
                · by_cases sv : S₁ v; · simp [onSet, single, K_out, e, sv, sv.last.1.last.2.last.1, sv.last.1.last.2.last.2.1]
                  simp [onSet, single, e, sv]
              unfold FFHH.O at hkr; simp only [addBoard]; omega
        · -- `¬ M₂₀ D.h₂` ⇒ `q = h₂` ⇒ `cutless_of_two` on `Join M₂₀ a₂` hits `w₂` ⇒ wins with `w_R_win`!
          have hq_eq : q = D.h₂ := (hexM0 a₂ D.h₂ ha2M0 ha₂ ⟨j12, Gcut0.nh2⟩ hh2M).symm
          let A₂ : V → Prop := Join G M₂₀ a₂
          have nrA : ¬ A₂ r := fun j => (D.O_ne_r_w j.last.2.last.1.last).1 rfl
          obtain ⟨u, z, hu, nz, uz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1 ⟨a₂, .refl ha2M0⟩ nrA (fun _ _ => id)
          have hzw2 : z = D.w₂ := by
            by_cases oz : D.O z
            · have kz : D.K z := hu.last.2.last.1.tail uz oz
              by_cases rz : R z
              · exact absurd (Gcut0.exitK z u rz (G.symm uz) hu.last.2.last.1 hu.last.2.last.2.1) hu.last.2.last.2.2
              have nzm : ¬ M₂₀ z := fun mz => nz (hu.tail uz mz)
              exact absurd (hq_eq ▸ hexM0 u z hu.last uz ⟨kz, rz⟩ nzm) zh2
            · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
              rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd uz (hKout_nr u ⟨hu.last.2.last.1, hu.last.2.last.2.1⟩)
              · exact absurd uz (hM20_nw1 u hu.last)
              · rfl
              · exact absurd uz (hK2_nw3 u hu.last.2)
              · exact absurd uz (hK2_nw4 u hu.last.2)
          have nw2A : ¬ A₂ D.w₂ := fun j => (D.O_ne_r_w j.last.2.last.1.last).2.2.1 rfl
          have w1 : Can G (onSet A₂ ⊞ single a₂ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1
              (D.send_one_from_comp (Join.in_comp hu (.refl ha2M0)) (hzw2 ▸ uz) nw2A)
              (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          exact D.deliver_of_can w1 w_R_win fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hp2 := hP₂ v
            have hon : onSet A₂ v + single D.h₂ 1 v ≤ onSet K_out v := by
              by_cases e : v = D.h₂
              · subst v; have na : ¬ A₂ D.h₂ := fun j => hh2M j.last
                simp [onSet, single, K_out, na, j12, Gcut0.nh2]
              · by_cases av : A₂ v; · simp [onSet, single, K_out, e, av, av.last.2.last.1, av.last.2.last.2.1]
                simp [onSet, single, e, av]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
    · exact case_out b₁ a₁ hb₁ ha₁ (fun v => by have := hP₁ v; omega) hb1R
  · exact case_out a₁ b₁ ha₁ hb₁ hP₁ ha1R

/-- Closure of the `c = h₂` branch of `6A` (`FFHH`), by `swap12` symmetry! -/
theorem case_c_eq_h2 (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} (Gcut0 : D.GoodCut6A R D.h₂)
    (hmax : ∀ R_new c', D.GoodCut6A R_new c' → sites G R_new ≤ sites G R) :
    Delivers G C r 2 := by
  have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
  have Gcut0' : D.swap12.GoodCut6A R D.h₂ :=
    ⟨fun v rv => (hKeq v).2 (Gcut0.sub v rv), Gcut0.x3, Gcut0.x4, (hKeq D.h₂).2 j12, Gcut0.nc,
     fun u v hu uv kv nrv => Gcut0.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut0.noR, Gcut0.no2, Gcut0.no1⟩
  have hmax' : ∀ R_new c', D.swap12.GoodCut6A R_new c' → sites G R_new ≤ sites G R := fun R_new c' Gnew =>
    hmax R_new c' ⟨fun v rv => (hKeq v).1 (Gnew.sub v rv), Gnew.x3, Gnew.x4, (hKeq c').1 Gnew.cK, Gnew.nc,
      fun u v hu uv kv nrv => Gnew.exitK u v hu uv ((hKeq v).2 kv) nrv, Gnew.noR, Gnew.no2, Gnew.no1⟩
  exact D.swap12.case_c_eq_h1 ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄) Gcut0' hmax'

end FFHH
end Seven
#print axioms Seven.case_h1_q_ne_h1_contradiction
#print axioms Seven.FFHH.R_flow_c_w3
#print axioms Seven.FFHH.R_flow_c_w4
#print axioms Seven.FFHH.case_c_eq_h1
#print axioms Seven.FFHH.case_c_eq_h2