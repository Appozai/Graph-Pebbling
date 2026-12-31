import SevenLeafSixTrio

/-! # Four Universal Potential Engines for `6A` (`FFHH`) and `6B` (`FFFs`)

    1. `L8_two_cut_contradiction`: 8-zero `L` (`c, s₁, s₂`) closing ANY 2-cut `{s₁, s₂}` separating
       `M ⊇ {c} ∪ supp P₁` from `{w₁, w₂}` while `R ⊞ P₃₄ ⊞ single c 2` fails `w₃, w₄ (2)`.
    2. `c_eq_h3_three_cuts_contradiction`: combined `Psi + Theta₁ + Theta₂` 8-zero `L` (`q₁, q₂, h₄`)
       closing `c = h₃` with 3 distinct cuts `q₁, q₂, h₃` EVEN when `K_mid, q₁, q₂, h₃` touch `w₃`
       and `x₃, x₄` are both adjacent to `h₄`.
    3. `single_cut_c_contradiction`: 6-zero `L` (`c`) closing ANY single cut `c` with `A` (`P_A`, 4),
       `B` (`b`, 2), and `Rest` (all 1s), allowing `c` to touch ANY of `{w₁, w₂, w₃, w₄}`.
    4. `shared_cut_y_contradiction`: 7-zero `L` (`y, c`, `y ≠ c`) closing `U₁` (all 1s) and `U₂` (`P₂`)
       sharing `y`, separated by `Mid` from `R` (`x₃ (2) + x₄ (1)`) at `c`. -/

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

private theorem total_zero_eng (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

private theorem total_ones_eng : total G.verts (fun _ => 1) = G.order := by
  unfold Graph.order
  induction G.verts with
  | nil => rfl
  | cons x xs ih => simp [total, ih]; omega

private theorem half_four_eng {P : Board V} (h4 : mass G P = 4) (hev : ∀ v, P v % 2 = 0) :
    mass G (fun v => P v / 2) = 2 := by
  have h2 : total G.verts (fun v => P v / 2 + P v / 2) = mass G P :=
    total_congr fun v _ => by have := hev v; omega
  rw [total_add] at h2; unfold mass; omega

private theorem can_of_step_eng {A B : Board V} (h : Step G A B) : Can G A B :=
  ⟨B, reach_step h, fun _ => Nat.le_refl _⟩

private theorem step_eq_hop_eng {B₁ B₂ : Board V} (hst : Step G B₁ B₂) :
    ∃ u v, G.adj u v ∧ 2 ≤ B₁ u ∧ B₂ = hop B₁ u v := by
  obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
  refine ⟨u, v, huv, hu2, funext fun x => ?_⟩
  by_cases xu : x = u
  · subst x; simp [hop]; omega
  · by_cases xv : x = v
    · subst x; simp [hop, xu, hbv]
    · simp [hop, xu, xv, hrest x xu xv]

private theorem total_step_one_eng : ∀ (xs : List V) (f g : V → Nat) {u : V},
    xs.Nodup → u ∈ xs → (∀ x, x ∈ xs → x ≠ u → f x = g x) →
    total xs f + g u = total xs g + f u
  | [], _, _, _, _, hu, _ => by cases hu
  | x :: xs, f, g, u, nd, hu, hfg => by
    rw [List.nodup_cons] at nd
    simp only [total]
    by_cases xu : x = u
    · subst xu
      have hrest : total xs f = total xs g :=
        total_congr fun y hy => hfg y (List.mem_cons_of_mem _ hy) (fun e => nd.1 (e ▸ hy))
      omega
    · have hu' : u ∈ xs := by rcases List.mem_cons.mp hu with rfl | h; exact absurd rfl xu; exact h
      have hx : f x = g x := hfg x (List.mem_cons_self ..) xu
      have ih := total_step_one_eng xs f g nd.2 hu' (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      omega

private theorem total_step_two_eng : ∀ (xs : List V) (f g : V → Nat) {u v : V},
    xs.Nodup → u ∈ xs → v ∈ xs → u ≠ v → (∀ x, x ∈ xs → x ≠ u → x ≠ v → f x = g x) →
    total xs f + g u + g v = total xs g + f u + f v
  | [], _, _, _, _, _, hu, _, _, _ => by cases hu
  | x :: xs, f, g, u, v, nd, hu, hv, uv, hfg => by
    rw [List.nodup_cons] at nd
    simp only [total]
    by_cases xu : x = u
    · subst xu
      have hv' : v ∈ xs := by rcases List.mem_cons.mp hv with e | h; exact absurd e.symm uv; exact h
      have ih := total_step_one_eng xs f g nd.2 hv' fun y hy yv =>
        hfg y (List.mem_cons_of_mem _ hy) (fun e => nd.1 (e ▸ hy)) yv
      omega
    · by_cases xv : x = v
      · subst xv
        have hu' : u ∈ xs := by rcases List.mem_cons.mp hu with e | h; exact absurd e uv; exact h
        have ih := total_step_one_eng xs f g nd.2 hu' fun y hy yu =>
          hfg y (List.mem_cons_of_mem _ hy) yu (fun e => nd.1 (e ▸ hy))
        omega
      · have hu' : u ∈ xs := by rcases List.mem_cons.mp hu with rfl | h; exact absurd rfl xu; exact h
        have hv' : v ∈ xs := by rcases List.mem_cons.mp hv with rfl | h; exact absurd rfl xv; exact h
        have hx : f x = g x := hfg x (List.mem_cons_self ..) xu xv
        have ih := total_step_two_eng xs f g nd.2 hu' hv' uv (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
        omega

private theorem total_hop_eng (B : Board V) {u v : V} (uv : u ≠ v) (f : V → Nat → Nat) :
    total G.verts (fun x => f x (hop B u v x)) + f u (B u) + f v (B v) =
    total G.verts (fun x => f x (B x)) + f u (B u - 2) + f v (B v + 1) := by
  have h := total_step_two_eng G.verts (fun x => f x (hop B u v x)) (fun x => f x (B x))
    G.nodup (G.complete u) (G.complete v) uv (fun x _ xu xv => by simp [hop, xu, xv])
  have hu : hop B u v u = B u - 2 := by simp [hop]
  have hv : hop B u v v = B v + 1 := by simp [hop, uv.symm]
  rw [hu, hv] at h; exact h

/-! ## Lemma 1: `L8_two_cut_contradiction` -/

theorem L8_two_cut_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ c s₁ s₂ : V} {R M : V → Prop} {P₁ P₃₄ : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r)
    (dcs1 : c ≠ s₁) (dcs2 : c ≠ s₂) (ds12 : s₁ ≠ s₂)
    (hsubR : ∀ v, R v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubM : ∀ v, M v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ R v ∧ v ≠ s₁ ∧ v ≠ s₂)
    (hc : M c)
    (hs1 : s₁ ≠ r ∧ s₁ ≠ w₁ ∧ s₁ ≠ w₂ ∧ s₁ ≠ w₃ ∧ s₁ ≠ w₄ ∧ ¬ R s₁)
    (hs2 : s₂ ≠ r ∧ s₂ ≠ w₁ ∧ s₂ ≠ w₂ ∧ s₂ ≠ w₃ ∧ s₂ ≠ w₄ ∧ ¬ R s₂)
    (exR : ∀ u v, R u → G.adj u v → R v ∨ v = c ∨ v = w₃ ∨ v = w₄)
    (exM : ∀ u v, M u → G.adj u v → M v ∨ R v ∨ v = s₁ ∨ v = s₂)
    (exM_R : ∀ u v, M u → u ≠ c → G.adj u v → ¬ R v)
    (exT : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ → ¬ R u → ¬ M u → G.adj u v →
      v ≠ r ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hP1_supp : ∀ v, 1 ≤ P₁ v → M v ∧ v ≠ c) (hP1_four : mass G P₁ = 4) (hP1_ev : ∀ v, P₁ v % 2 = 0)
    (hP3_supp : ∀ v, 1 ≤ P₃₄ v → R v) (hP3_four : mass G P₃₄ = 4) (hP3_ev : ∀ v, P₃₄ v % 2 = 0)
    (hno3 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 2) w₃ 2)
    (hno4 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 2) w₄ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = c ∨ v = s₁ ∨ v = s₂
  let M' : V → Prop := fun v => M v ∧ v ≠ c
  let T : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ R v ∧ ¬ M v ∧ v ≠ s₁ ∧ v ≠ s₂
  let L : Board V := fun v => (if Zero v then 0 else 1) + P₁ v + P₃₄ v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 8 := by
      have hc0 := hsubM c hc
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = c then 1 else 0) + (if v = s₁ then 1 else 0) + (if v = s₂ then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hc0.1.symm, hs1.1.symm, hs2.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hc0.2.1.symm, hs1.2.1.symm, hs2.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hc0.2.2.1.symm, hs1.2.2.1.symm, hs2.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hc0.2.2.2.1.symm, hs1.2.2.2.1.symm, hs2.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hc0.2.2.2.2.1.symm, hs1.2.2.2.2.1.symm, hs2.2.2.2.2.1.symm]
          by_cases e5 : v = c; · subst v; simp [Zero, hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2.1, hc0.2.2.2.2.1, dcs1, dcs2]
          by_cases e6 : v = s₁; · subst v; simp [Zero, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, dcs1.symm, ds12]
          by_cases e7 : v = s₂; · subst v; simp [Zero, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2.1, dcs2.symm, ds12.symm]
          simp [Zero, e0, e1, e2, e3, e4, e5, e6, e7]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_eng
    unfold mass at hP1_four hP3_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₁ v + P₃₄ v) = G.order
    rw [total_add, total_add]; omega
  have hsol : Solves G L r := up L (by omega)
  let fM : V → Nat → Nat := fun x n => if M' x then 2 * (n / 2) else 0
  let fR : V → Nat → Nat := fun x n => if R x then n / 2 else 0
  let fT : V → Nat → Nat := fun x n => if T x then 4 * (n - 1) else 0
  let EM : Board V → Nat := fun B => total G.verts (fun x => fM x (B x))
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let ET : Board V → Nat := fun B => total G.verts (fun x => fT x (B x))
  let Phi_out : Board V → Nat := fun B => EM B + 2 * (B s₁ + B s₂) + ET B
  let E12 : Board V → Nat := fun B => Phi_out B + ER B + B c + 4 * (B w₁ + B w₂)
  let MR : Board V → Board V := fun B x =>
    if R x then B x else if x = c then B c + Phi_out B / 2 else if x = w₃ ∨ x = w₄ then B x else 0
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ + B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧ E12 B ≤ 6 ∧
      Can G (onSet R ⊞ P₃₄ ⊞ single c 2) (MR B) := by
    intro B hr
    induction hr with
    | refl =>
      have hEM0 : EM L = 4 := by
        have h1 : total G.verts (fun x => fM x (L x)) = total G.verts (fun x => 2 * (P₁ x / 2)) :=
          total_congr fun x _ => by
            by_cases mx : M' x
            · have hm := hsubM x mx.1
              have nz : ¬ Zero x := fun h => by
                rcases h with e | e | e | e | e | e | e | e
                · exact hm.1 e
                · exact hm.2.1 e
                · exact hm.2.2.1 e
                · exact hm.2.2.2.1 e
                · exact hm.2.2.2.2.1 e
                · exact mx.2 e
                · exact hm.2.2.2.2.2.2.1 e
                · exact hm.2.2.2.2.2.2.2 e
              have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => hm.2.2.2.2.2.1 (hP3_supp x (by omega))
              have ev := hP1_ev x
              simp only [fM, if_pos mx, L, if_neg nz, hp3, Nat.add_zero]; omega
            · have hp1 : P₁ x = 0 := Classical.byContradiction fun hn => mx (hP1_supp x (by omega))
              simp [fM, mx, hp1]
        have h2 : total G.verts (fun x => 2 * (P₁ x / 2)) = mass G P₁ :=
          total_congr fun x _ => by have := hP1_ev x; omega
        exact h1.trans (h2.trans hP1_four)
      have hER0 : ER L = 2 := by
        have h1 : total G.verts (fun x => fR x (L x)) = total G.verts (fun x => P₃₄ x / 2) :=
          total_congr fun x _ => by
            by_cases rx : R x
            · have hr0 := hsubR x rx
              have nz : ¬ Zero x := fun h => by
                rcases h with e | e | e | e | e | e | e | e
                · exact hr0.1 e
                · exact hr0.2.1 e
                · exact hr0.2.2.1 e
                · exact hr0.2.2.2.1 e
                · exact hr0.2.2.2.2 e
                · exact (hsubM c hc).2.2.2.2.2.1 (e ▸ rx)
                · exact hs1.2.2.2.2.2 (e ▸ rx)
                · exact hs2.2.2.2.2.2 (e ▸ rx)
              have hp1 : P₁ x = 0 := Classical.byContradiction fun hn => (hsubM x (hP1_supp x (by omega)).1).2.2.2.2.2.1 rx
              have ev := hP3_ev x
              simp only [fR, if_pos rx, L, if_neg nz, hp1, Nat.add_zero]; omega
            · have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => rx (hP3_supp x (by omega))
              simp [fR, rx, hp3]
        exact h1.trans (half_four_eng hP3_four hP3_ev)
      have hET0 : ET L = 0 := by
        have h1 : total G.verts (fun x => fT x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases tx : T x
            · have nz : ¬ Zero x := fun h => by
                rcases h with e | e | e | e | e | e | e | e
                · exact tx.1 e
                · exact tx.2.1 e
                · exact tx.2.2.1 e
                · exact tx.2.2.2.1 e
                · exact tx.2.2.2.2.1 e
                · exact tx.2.2.2.2.2.2.1 (e.symm ▸ hc)
                · exact tx.2.2.2.2.2.2.2.1 e
                · exact tx.2.2.2.2.2.2.2.2 e
              have hp1 : P₁ x = 0 := Classical.byContradiction fun hn => tx.2.2.2.2.2.2.1 (hP1_supp x (by omega)).1
              have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => tx.2.2.2.2.2.1 (hP3_supp x (by omega))
              simp [fT, tx, L, nz, hp1, hp3]
            · simp [fT, tx]
        exact h1.trans (total_zero_eng G.verts)
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have hp1 : P₁ z = 0 := Classical.byContradiction fun hn => by
          have h := hP1_supp z (by omega); have hm := hsubM z h.1
          rcases hz with e | e | e | e | e | e | e | e
          · exact hm.1 e
          · exact hm.2.1 e
          · exact hm.2.2.1 e
          · exact hm.2.2.2.1 e
          · exact hm.2.2.2.2.1 e
          · exact h.2 e
          · exact hm.2.2.2.2.2.2.1 e
          · exact hm.2.2.2.2.2.2.2 e
        have hp3 : P₃₄ z = 0 := Classical.byContradiction fun hn => by
          have hzR := hP3_supp z (by omega)
          have hr0 := hsubR z hzR
          rcases hz with e | e | e | e | e | e | e | e
          · exact hr0.1 e
          · exact hr0.2.1 e
          · exact hr0.2.2.1 e
          · exact hr0.2.2.2.1 e
          · exact hr0.2.2.2.2 e
          · exact (hsubM c hc).2.2.2.2.2.1 (e ▸ hzR)
          · exact hs1.2.2.2.2.2 (e ▸ hzR)
          · exact hs2.2.2.2.2.2 (e ▸ hzR)
        simp [L, hz, hp1, hp3]
      have hLr : L r = 0 := hLz r (.inl rfl)
      have hLw1 : L w₁ = 0 := hLz w₁ (.inr (.inl rfl))
      have hLw2 : L w₂ = 0 := hLz w₂ (.inr (.inr (.inl rfl)))
      have hLw3 : L w₃ = 0 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLw4 : L w₄ = 0 := hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))
      have hLc : L c = 0 := hLz c (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      have hLs1 : L s₁ = 0 := hLz s₁ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
      have hLs2 : L s₂ = 0 := hLz s₂ (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
      have hPhi0 : Phi_out L = 4 := by dsimp only [Phi_out]; omega
      refine ⟨hLr, by omega, by omega, by omega, by dsimp only [E12]; omega, ?_⟩
      refine (Can.refl _).less fun x => ?_
      by_cases rx : R x
      · have hr0 := hsubR x rx
        have nz : ¬ Zero x := fun h => by
          rcases h with e | e | e | e | e | e | e | e
          · exact hr0.1 e
          · exact hr0.2.1 e
          · exact hr0.2.2.1 e
          · exact hr0.2.2.2.1 e
          · exact hr0.2.2.2.2 e
          · exact (hsubM c hc).2.2.2.2.2.1 (e ▸ rx)
          · exact hs1.2.2.2.2.2 (e ▸ rx)
          · exact hs2.2.2.2.2.2 (e ▸ rx)
        have hp1 : P₁ x = 0 := Classical.byContradiction fun hn => (hsubM x (hP1_supp x (by omega)).1).2.2.2.2.2.1 rx
        have xc : x ≠ c := fun e => (hsubM c hc).2.2.2.2.2.1 (e ▸ rx)
        simp [MR, L, nz, hp1, rx, onSet, addBoard, single, xc]
      · by_cases xc : x = c
        · subst x; simp [MR, rx, hLc, hPhi0, addBoard, onSet, single]
        · by_cases xw : x = w₃ ∨ x = w₄
          · rcases xw with e | e <;> (subst x; simp [MR, rx, xc, hLw3, hLw4])
          · simp [MR, rx, xc, xw]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hbr, hbw12, hbw3, hbw4, hE12, hcanR⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_eng hst
      have uv : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hu_nr : u ≠ r := fun e => by subst u; omega
      have hu_nw1 : u ≠ w₁ := fun e => by subst u; omega
      have hu_nw2 : u ≠ w₂ := fun e => by subst u; omega
      have hu_nw3 : u ≠ w₃ := fun e => by subst u; omega
      have hu_nw4 : u ≠ w₄ := fun e => by subst u; omega
      have hEM_step := total_hop_eng (G := G) B₁ uv fM
      have hER_step := total_hop_eng (G := G) B₁ uv fR
      have hET_step := total_hop_eng (G := G) B₁ uv fT
      have hbr' : hop B₁ u v r = 0 := by
        have vr : v ≠ r := by
          intro e; subst v
          by_cases ru : R u
          · rcases exR u r ru huv with rr | rc | rw3 | rw4
            · exact (hsubR r rr).1 rfl
            · exact (hsubM c hc).1 rc.symm
            · exact wr₃ rw3.symm
            · exact wr₄ rw4.symm
          · by_cases mu : M u
            · rcases exM u r mu huv with mr | rr | rs1 | rs2
              · exact (hsubM r mr).1 rfl
              · exact (hsubR r rr).1 rfl
              · exact hs1.1 rs1.symm
              · exact hs2.1 rs2.symm
            · exact (exT u r hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 ru mu huv).1 rfl
        simp [hop, hu_nr.symm, vr.symm, hbr]
      -- Show `E12 (hop B₁ u v) ≤ E12 B₁`, AND `Phi_out` behavior!
      have hPhi_E : E12 (hop B₁ u v) ≤ E12 B₁ ∧
          ((¬ R u ∧ u ≠ c) → (v = c → B₁ c + 1 + Phi_out (hop B₁ u v) / 2 ≤ B₁ c + Phi_out B₁ / 2) ∧
            (v ≠ c → ¬ R v → Phi_out (hop B₁ u v) ≤ Phi_out B₁)) ∧
          (u = c → ¬ R v → (B₁ c - 2) + Phi_out (hop B₁ u v) / 2 ≤ B₁ c + Phi_out B₁ / 2) ∧
          (R u → Phi_out (hop B₁ u v) = Phi_out B₁) := by
        -- Weight helper on single vertex `x`:
        let wP : V → Nat → Nat := fun x n =>
          if M' x then 2 * (n / 2) else if x = s₁ ∨ x = s₂ then 2 * n else if T x then 4 * (n - 1) else 0
        have hP_step : Phi_out (hop B₁ u v) + wP u (B₁ u) + wP v (B₁ v) =
            Phi_out B₁ + wP u (B₁ u - 2) + wP v (B₁ v + 1) := by
          have hs1_eq : (if hop B₁ u v s₁ = hop B₁ u v s₁ then hop B₁ u v s₁ else 0) = hop B₁ u v s₁ := by simp
          have h1 : ∀ x, wP x (B₁ x) = fM x (B₁ x) + (if x = s₁ then 2 * B₁ s₁ else 0) +
              (if x = s₂ then 2 * B₁ s₂ else 0) + fT x (B₁ x) := fun x => by
            by_cases mx : M' x
            · have hm := hsubM x mx.1
              have ntx : ¬ T x := fun t => t.2.2.2.2.2.2.1 mx.1
              simp [wP, fM, fT, mx, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, ntx]
            · by_cases xs1 : x = s₁
              · subst x; have ntx : ¬ T s₁ := fun t => t.2.2.2.2.2.2.2.1 rfl
                simp [wP, fM, fT, mx, ds12, ntx]
              · by_cases xs2 : x = s₂
                · subst x; have ntx : ¬ T s₂ := fun t => t.2.2.2.2.2.2.2.2 rfl
                  simp [wP, fM, fT, mx, xs1, ntx]
                · simp [wP, fM, fT, mx, xs1, xs2]
          have h2 : ∀ x, wP x (hop B₁ u v x) = fM x (hop B₁ u v x) + (if x = s₁ then 2 * hop B₁ u v s₁ else 0) +
              (if x = s₂ then 2 * hop B₁ u v s₂ else 0) + fT x (hop B₁ u v x) := fun x => by
            by_cases mx : M' x
            · have hm := hsubM x mx.1
              have ntx : ¬ T x := fun t => t.2.2.2.2.2.2.1 mx.1
              simp [wP, fM, fT, mx, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, ntx]
            · by_cases xs1 : x = s₁
              · subst x; have ntx : ¬ T s₁ := fun t => t.2.2.2.2.2.2.2.1 rfl
                simp [wP, fM, fT, mx, ds12, ntx]
              · by_cases xs2 : x = s₂
                · subst x; have ntx : ¬ T s₂ := fun t => t.2.2.2.2.2.2.2.2 rfl
                  simp [wP, fM, fT, mx, xs1, ntx]
                · simp [wP, fM, fT, mx, xs1, xs2]
          have htot := total_hop_eng (G := G) B₁ uv wP
          have ht1 : total G.verts (fun x => wP x (B₁ x)) = Phi_out B₁ := by
            refine (total_congr fun x _ => h1 x).trans ?_
            simp only [total_add, total_ite_eq G.nodup (G.complete _), Phi_out, EM, ET]; omega
          have ht2 : total G.verts (fun x => wP x (hop B₁ u v x)) = Phi_out (hop B₁ u v) := by
            refine (total_congr fun x _ => h2 x).trans ?_
            simp only [total_add, total_ite_eq G.nodup (G.complete _), Phi_out, EM, ET]; omega
          rw [ht1, ht2] at htot; exact htot
        -- Also track `ER + B c + 4*(B w₁ + B w₂)` in one helper `wQ`!
        let wQ : V → Nat → Nat := fun x n =>
          if R x then n / 2 else if x = c then n else if x = w₁ ∨ x = w₂ then 4 * n else 0
        have hQ_step : (ER (hop B₁ u v) + hop B₁ u v c + 4 * (hop B₁ u v w₁ + hop B₁ u v w₂)) + wQ u (B₁ u) + wQ v (B₁ v) =
            (ER B₁ + B₁ c + 4 * (B₁ w₁ + B₁ w₂)) + wQ u (B₁ u - 2) + wQ v (B₁ v + 1) := by
          have hc0 := hsubM c hc
          have h1 : ∀ B : Board V, total G.verts (fun x => wQ x (B x)) = ER B + B c + 4 * (B w₁ + B w₂) := fun B => by
            have hcon : total G.verts (fun x => wQ x (B x)) =
                total G.verts (fun x => fR x (B x) + (if x = c then B c else 0) +
                  (if x = w₁ then 4 * B w₁ else 0) + (if x = w₂ then 4 * B w₂ else 0)) :=
              total_congr fun x _ => by
                by_cases rx : R x
                · have hr0 := hsubR x rx
                  have xc : x ≠ c := fun e => hc0.2.2.2.2.2.1 (e ▸ rx)
                  simp [wQ, fR, rx, xc, hr0.2.1, hr0.2.2.1]
                · by_cases xc : x = c
                  · subst x; simp [wQ, fR, rx, hc0.2.1, hc0.2.2.1]
                  · by_cases xw1 : x = w₁
                    · subst x; simp [wQ, fR, rx, xc, dw₁₂]
                    · by_cases xw2 : x = w₂
                      · subst x; simp [wQ, fR, rx, xc, xw1]
                      · simp [wQ, fR, rx, xc, xw1, xw2]
            refine hcon.trans ?_
            simp only [total_add, total_ite_eq G.nodup (G.complete _), ER]; omega
          have htot := total_hop_eng (G := G) B₁ uv wQ
          rw [h1 (hop B₁ u v), h1 B₁] at htot; exact htot
        -- Evaluate drops at `u` and rises at `v` by case split on `u`!
        by_cases ru : R u
        · have nmu : ¬ M' u := fun m => (hsubM u m.1).2.2.2.2.2.1 ru
          have nu_s : ¬ (u = s₁ ∨ u = s₂) := fun h => h.elim (fun e => hs1.2.2.2.2.2 (e ▸ ru)) (fun e => hs2.2.2.2.2.2 (e ▸ ru))
          have ntu : ¬ T u := fun t => t.2.2.2.2.2.1 ru
          have hPu : wP u (B₁ u) = 0 ∧ wP u (B₁ u - 2) = 0 := by simp [wP, nmu, nu_s, ntu]
          have hQu : wQ u (B₁ u - 2) + 1 = wQ u (B₁ u) := by simp [wQ, ru]; omega
          have hPv : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by
            rcases exR u v ru huv with rv | hv | hv | hv
            · have n1 : ¬ M' v := fun m => (hsubM v m.1).2.2.2.2.2.1 rv
              have n2 : ¬ (v = s₁ ∨ v = s₂) := fun h => h.elim (fun e => hs1.2.2.2.2.2 (e ▸ rv)) (fun e => hs2.2.2.2.2.2 (e ▸ rv))
              have n3 : ¬ T v := fun t => t.2.2.2.2.2.1 rv
              simp [wP, n1, n2, n3]
            · subst v
              have n1 : ¬ M' c := fun m => m.2 rfl
              have n2 : ¬ (c = s₁ ∨ c = s₂) := fun h => h.elim dcs1 dcs2
              have n3 : ¬ T c := fun t => t.2.2.2.2.2.2.1 hc
              simp [wP, n1, n2, n3]
            · subst v
              have n1 : ¬ M' w₃ := fun m => (hsubM w₃ m.1).2.2.2.1 rfl
              have n2 : ¬ (w₃ = s₁ ∨ w₃ = s₂) := fun h => h.elim hs1.2.2.2.1.symm hs2.2.2.2.1.symm
              have n3 : ¬ T w₃ := fun t => t.2.2.2.1 rfl
              simp [wP, n1, n2, n3]
            · subst v
              have n1 : ¬ M' w₄ := fun m => (hsubM w₄ m.1).2.2.2.2.1 rfl
              have n2 : ¬ (w₄ = s₁ ∨ w₄ = s₂) := fun h => h.elim hs1.2.2.2.2.1.symm hs2.2.2.2.2.1.symm
              have n3 : ¬ T w₄ := fun t => t.2.2.2.2.1 rfl
              simp [wP, n1, n2, n3]
          have hQv : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 1 := by
            rcases exR u v ru huv with rv | hv | hv | hv
            · simp [wQ, rv]; omega
            · subst v
              have nr : ¬ R c := (hsubM c hc).2.2.2.2.2.1
              simp [wQ, nr]
            · subst v
              have nr : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
              have nc : w₃ ≠ c := (hsubM c hc).2.2.2.1.symm
              simp [wQ, nr, nc, dw₁₃.symm, dw₂₃.symm]
            · subst v
              have nr : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
              have nc : w₄ ≠ c := (hsubM c hc).2.2.2.2.1.symm
              simp [wQ, nr, nc, dw₁₄.symm, dw₂₄.symm]
          refine ⟨by dsimp only [E12]; omega, fun h => absurd ru h.1, fun e => absurd (e ▸ ru) (hsubM c hc).2.2.2.2.2.1,
            fun _ => by omega⟩
        · by_cases uc : u = c
          · subst u
            have hPu : wP c (B₁ c) = 0 ∧ wP c (B₁ c - 2) = 0 := by
              have n1 : ¬ M' c := fun m => m.2 rfl
              have n2 : ¬ (c = s₁ ∨ c = s₂) := fun h => h.elim dcs1 dcs2
              have n3 : ¬ T c := fun t => t.2.2.2.2.2.2.1 hc
              simp [wP, n1, n2, n3]
            have hQu : wQ c (B₁ c - 2) + 2 = wQ c (B₁ c) := by simp [wQ, ru]; omega
            rcases exM c v hc huv with mv | rv | hv | hv
            · have vc : v ≠ c := uv.symm
              have m'v : M' v := ⟨mv, vc⟩
              have hPv : wP v (B₁ v + 1) ≤ wP v (B₁ v) + 2 := by simp [wP, m'v]; omega
              have hQv : wQ v (B₁ v + 1) = wQ v (B₁ v) := by
                have hm := hsubM v mv
                simp [wQ, hm.2.2.2.2.2.1, vc, hm.2.1, hm.2.2.1]
              refine ⟨by dsimp only [E12]; omega, fun h => absurd rfl h.2, fun _ _ => by omega, fun h => absurd h ru⟩
            · have hPv : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by
                have n1 : ¬ M' v := fun m => (hsubM v m.1).2.2.2.2.2.1 rv
                have n2 : ¬ (v = s₁ ∨ v = s₂) := fun h => h.elim (fun e => hs1.2.2.2.2.2 (e ▸ rv)) (fun e => hs2.2.2.2.2.2 (e ▸ rv))
                have n3 : ¬ T v := fun t => t.2.2.2.2.2.1 rv
                simp [wP, n1, n2, n3]
              have hQv : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 1 := by simp [wQ, rv]; omega
              refine ⟨by dsimp only [E12]; omega, fun h => absurd rfl h.2, fun _ h => absurd rv h, fun h => absurd h ru⟩
            · subst v
              have hPv : wP s₁ (B₁ s₁ + 1) = wP s₁ (B₁ s₁) + 2 := by
                have n1 : ¬ M' s₁ := fun m => (hsubM s₁ m.1).2.2.2.2.2.2.1 rfl
                simp [wP, n1]; omega
              have hQv : wQ s₁ (B₁ s₁ + 1) = wQ s₁ (B₁ s₁) := by
                simp [wQ, hs1.2.2.2.2.2, dcs1.symm, hs1.2.1, hs1.2.2.1]
              refine ⟨by dsimp only [E12]; omega, fun h => absurd rfl h.2, fun _ _ => by omega, fun h => absurd h ru⟩
            · subst v
              have hPv : wP s₂ (B₁ s₂ + 1) = wP s₂ (B₁ s₂) + 2 := by
                have n1 : ¬ M' s₂ := fun m => (hsubM s₂ m.1).2.2.2.2.2.2.2 rfl
                simp [wP, n1]; omega
              have hQv : wQ s₂ (B₁ s₂ + 1) = wQ s₂ (B₁ s₂) := by
                simp [wQ, hs2.2.2.2.2.2, dcs2.symm, hs2.2.1, hs2.2.2.1]
              refine ⟨by dsimp only [E12]; omega, fun h => absurd rfl h.2, fun _ _ => by omega, fun h => absurd h ru⟩
          · by_cases mu : M u
            · have m'u : M' u := ⟨mu, uc⟩
              have hPu : wP u (B₁ u - 2) + 2 = wP u (B₁ u) := by simp [wP, m'u]; omega
              have hQu : wQ u (B₁ u) = 0 ∧ wQ u (B₁ u - 2) = 0 := by
                have hm := hsubM u mu
                simp [wQ, hm.2.2.2.2.2.1, uc, hm.2.1, hm.2.2.1]
              rcases exM u v mu huv with mv | rv | hv | hv
              · by_cases vc : v = c
                · subst v
                  have hPv : wP c (B₁ c) = 0 ∧ wP c (B₁ c + 1) = 0 := by
                    have n1 : ¬ M' c := fun m => m.2 rfl
                    have n2 : ¬ (c = s₁ ∨ c = s₂) := fun h => h.elim dcs1 dcs2
                    have n3 : ¬ T c := fun t => t.2.2.2.2.2.2.1 hc
                    simp [wP, n1, n2, n3]
                  have hQv : wQ c (B₁ c + 1) = wQ c (B₁ c) + 1 := by simp [wQ, (hsubM c hc).2.2.2.2.2.1]
                  refine ⟨by dsimp only [E12]; omega, fun _ => ⟨fun _ => by omega, fun h => absurd rfl h⟩,
                    fun h => absurd h uc, fun h => absurd h ru⟩
                · have m'v : M' v := ⟨mv, vc⟩
                  have hPv : wP v (B₁ v + 1) ≤ wP v (B₁ v) + 2 := by simp [wP, m'v]; omega
                  have hQv : wQ v (B₁ v + 1) = wQ v (B₁ v) := by
                    have hm := hsubM v mv
                    simp [wQ, hm.2.2.2.2.2.1, vc, hm.2.1, hm.2.2.1]
                  refine ⟨by dsimp only [E12]; omega, fun _ => ⟨fun h => absurd h vc, fun _ _ => by omega⟩,
                    fun h => absurd h uc, fun h => absurd h ru⟩
              · exact absurd rv (exM_R u v mu uc huv)
              · subst v
                have hPv : wP s₁ (B₁ s₁ + 1) = wP s₁ (B₁ s₁) + 2 := by
                  have n1 : ¬ M' s₁ := fun m => (hsubM s₁ m.1).2.2.2.2.2.2.1 rfl
                  simp [wP, n1]; omega
                have hQv : wQ s₁ (B₁ s₁ + 1) = wQ s₁ (B₁ s₁) := by
                  simp [wQ, hs1.2.2.2.2.2, dcs1.symm, hs1.2.1, hs1.2.2.1]
                refine ⟨by dsimp only [E12]; omega, fun _ => ⟨fun h => absurd h dcs1.symm, fun _ _ => by omega⟩,
                  fun h => absurd h uc, fun h => absurd h ru⟩
              · subst v
                have hPv : wP s₂ (B₁ s₂ + 1) = wP s₂ (B₁ s₂) + 2 := by
                  have n1 : ¬ M' s₂ := fun m => (hsubM s₂ m.1).2.2.2.2.2.2.2 rfl
                  simp [wP, n1]; omega
                have hQv : wQ s₂ (B₁ s₂ + 1) = wQ s₂ (B₁ s₂) := by
                  simp [wQ, hs2.2.2.2.2.2, dcs2.symm, hs2.2.1, hs2.2.2.1]
                refine ⟨by dsimp only [E12]; omega, fun _ => ⟨fun h => absurd h dcs2.symm, fun _ _ => by omega⟩,
                  fun h => absurd h uc, fun h => absurd h ru⟩
            · -- `u ∈ {s₁, s₂} ∪ T`! `wP u` drops by `4` (at least `4`)!
              have hPu : wP u (B₁ u - 2) + 4 ≤ wP u (B₁ u) := by
                have nmu : ¬ M' u := fun m => mu m.1
                by_cases us : u = s₁ ∨ u = s₂
                · simp [wP, nmu, us]; omega
                · have tu : T u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, ru, mu,
                    fun e => us (.inl e), fun e => us (.inr e)⟩
                  simp [wP, nmu, us, tu]; omega
              have hQu : wQ u (B₁ u) = 0 ∧ wQ u (B₁ u - 2) = 0 := by
                simp [wQ, ru, uc, hu_nw1, hu_nw2]
              have nrv : ¬ R v := fun rv => by
                rcases exR v u rv (G.symm huv) with ru' | hu | hu | hu
                · exact ru ru'
                · exact uc hu
                · exact hu_nw3 hu
                · exact hu_nw4 hu
              have hPv : wP v (B₁ v + 1) ≤ wP v (B₁ v) + 4 := by
                by_cases m'v : M' v; · simp [wP, m'v]; omega
                by_cases vs : v = s₁ ∨ v = s₂; · simp [wP, m'v, vs]; omega
                by_cases tv : T v; · simp [wP, m'v, vs, tv]; omega
                simp [wP, m'v, vs, tv]
              have hQv : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 4 := by
                by_cases vc : v = c; · subst v; simp [wQ, nrv]
                by_cases vw : v = w₁ ∨ v = w₂; · simp [wQ, nrv, vc, vw]; omega
                simp [wQ, nrv, vc, vw]
              have hPv_c : v = c → wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := fun e => by
                subst v
                have n1 : ¬ M' c := fun m => m.2 rfl
                have n2 : ¬ (c = s₁ ∨ c = s₂) := fun h => h.elim dcs1 dcs2
                have n3 : ¬ T c := fun t => t.2.2.2.2.2.2.1 hc
                simp [wP, n1, n2, n3]
              refine ⟨?_, fun _ => ⟨fun vc => by have := hPv_c vc; omega, fun _ _ => by omega⟩,
                fun h => absurd h uc, fun h => absurd h ru⟩
              by_cases vc : v = c
              · have := hPv_c vc; dsimp only [E12]; omega
              · by_cases vw : v = w₁ ∨ v = w₂
                · have hPv0 : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by
                    rcases vw with hv | hv
                    · subst v
                      have n1 : ¬ M' w₁ := fun m => (hsubM w₁ m.1).2.1 rfl
                      have n2 : ¬ (w₁ = s₁ ∨ w₁ = s₂) := fun h => h.elim hs1.2.1.symm hs2.2.1.symm
                      have n3 : ¬ T w₁ := fun t => t.2.1 rfl
                      simp [wP, n1, n2, n3]
                    · subst v
                      have n1 : ¬ M' w₂ := fun m => (hsubM w₂ m.1).2.2.1 rfl
                      have n2 : ¬ (w₂ = s₁ ∨ w₂ = s₂) := fun h => h.elim hs1.2.2.1.symm hs2.2.2.1.symm
                      have n3 : ¬ T w₂ := fun t => t.2.2.1 rfl
                      simp [wP, n1, n2, n3]
                  dsimp only [E12]; omega
                · have hQv0 : wQ v (B₁ v + 1) = wQ v (B₁ v) := by simp [wQ, nrv, vc, vw]
                  dsimp only [E12]; omega
      have hE12' : E12 (hop B₁ u v) ≤ 6 := Nat.le_trans hPhi_E.1 hE12
      have hbw12' : hop B₁ u v w₁ + hop B₁ u v w₂ ≤ 1 := by dsimp only [E12] at hE12'; omega
      -- Update `MR` simulation!
      have hcanR' : Can G (onSet R ⊞ P₃₄ ⊞ single c 2) (MR (hop B₁ u v)) := by
        have nrc : ¬ R c := (hsubM c hc).2.2.2.2.2.1
        have nrw3 : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
        have nrw4 : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
        have cw3 : c ≠ w₃ := (hsubM c hc).2.2.2.1
        have cw4 : c ≠ w₄ := (hsubM c hc).2.2.2.2.1
        by_cases ru : R u
        · have hPhi_eq : Phi_out (hop B₁ u v) = Phi_out B₁ := hPhi_E.2.2.2 ru
          have hstep_sim : Can G (MR B₁) (hop (MR B₁) u v) :=
            can_of_step_eng (hop_step huv (by simp [MR, ru]; omega))
          refine (hcanR.trans hstep_sim).less fun x => ?_
          by_cases xu : x = u; · subst x; simp [MR, hop, ru]
          by_cases xv : x = v
          · subst x
            rcases exR u v ru huv with rv | hv | hv | hv
            · simp [MR, hop, xu, rv]
            · subst v; simp [MR, hop, xu, nrc, hPhi_eq]; omega
            · subst v; simp [MR, hop, xu, nrw3, cw3.symm]
            · subst v; simp [MR, hop, xu, nrw4, cw4.symm]
          · by_cases rx : R x; · simp [MR, hop, xu, xv, rx]
            by_cases xc : x = c; · subst x; simp [MR, hop, xu, xv, nrc, hPhi_eq]
            by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xu, xv, rx, xc, xw]
            simp [MR, rx, xc, xw]
        · by_cases uc : u = c
          · subst u
            by_cases rv : R v
            · have hPhi_eq : Phi_out (hop B₁ c v) = Phi_out B₁ := by
                -- `c → v ∈ R` doesn't touch `M', s₁, s₂, T`!
                have hc0 := hsubM c hc
                have hEM_eq : EM (hop B₁ c v) = EM B₁ := total_congr fun x _ => by
                  by_cases mx : M' x
                  · have xc : x ≠ c := mx.2
                    have xv : x ≠ v := fun e => (hsubM x mx.1).2.2.2.2.2.1 (e ▸ rv)
                    simp [fM, mx, hop, xc, xv]
                  · simp [fM, mx]
                have hET_eq : ET (hop B₁ c v) = ET B₁ := total_congr fun x _ => by
                  by_cases tx : T x
                  · have xc : x ≠ c := fun e => tx.2.2.2.2.2.2.1 (e ▸ hc)
                    have xv : x ≠ v := fun e => tx.2.2.2.2.2.1 (e ▸ rv)
                    simp [fT, tx, hop, xc, xv]
                  · simp [fT, tx]
                have hs1_eq : hop B₁ c v s₁ = B₁ s₁ := by
                  have sv : s₁ ≠ v := fun e => hs1.2.2.2.2.2 (e ▸ rv)
                  simp [hop, dcs1.symm, sv]
                have hs2_eq : hop B₁ c v s₂ = B₁ s₂ := by
                  have sv : s₂ ≠ v := fun e => hs2.2.2.2.2.2 (e ▸ rv)
                  simp [hop, dcs2.symm, sv]
                dsimp only [Phi_out]; omega
              have hstep_sim : Can G (MR B₁) (hop (MR B₁) c v) :=
                can_of_step_eng (hop_step huv (by simp [MR, nrc]; omega))
              refine (hcanR.trans hstep_sim).less fun x => ?_
              by_cases xc : x = c; · subst x; simp [MR, hop, nrc, hPhi_eq]; omega
              by_cases xv : x = v; · subst x; simp [MR, hop, xc, rv]
              by_cases rx : R x; · simp [MR, hop, xc, xv, rx]
              by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xc, xv, rx, xc, xw]
              simp [MR, rx, xc, xw]
            · have hdrop := hPhi_E.2.2.1 rfl rv
              have hnv_w : v ≠ w₃ ∧ v ≠ w₄ := by
                rcases exM c v hc huv with mv | rv' | hv | hv
                · exact ⟨(hsubM v mv).2.2.2.1, (hsubM v mv).2.2.2.2.1⟩
                · exact absurd rv' rv
                · subst v; exact ⟨hs1.2.2.2.1, hs1.2.2.2.2.1⟩
                · subst v; exact ⟨hs2.2.2.2.1, hs2.2.2.2.2.1⟩
              refine hcanR.less fun x => ?_
              by_cases rx : R x
              · have xc : x ≠ c := fun e => nrc (e ▸ rx)
                have xv : x ≠ v := fun e => rv (e ▸ rx)
                simp [MR, hop, rx, xc, xv]
              · by_cases xc : x = c; · subst x; simp [MR, hop, nrc]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · have xv : x ≠ v := fun e => xw.elim (fun h => hnv_w.1 (e ▸ h)) (fun h => hnv_w.2 (e ▸ h))
                  simp [MR, hop, rx, xc, xw, xv]
                · simp [MR, rx, xc, xw]
          · have hnv_R : ¬ R v := fun rv => by
              by_cases mu : M u
              · exact exM_R u v mu uc huv rv
              · rcases exR v u rv (G.symm huv) with ru' | hu | hu | hu
                · exact ru ru'
                · exact uc hu
                · exact hu_nw3 hu
                · exact hu_nw4 hu
            have hnv_w : v ≠ w₃ ∧ v ≠ w₄ := by
              by_cases mu : M u
              · rcases exM u v mu huv with mv | rv | hv | hv
                · exact ⟨(hsubM v mv).2.2.2.1, (hsubM v mv).2.2.2.2.1⟩
                · exact absurd rv hnv_R
                · subst v; exact ⟨hs1.2.2.2.1, hs1.2.2.2.2.1⟩
                · subst v; exact ⟨hs2.2.2.2.1, hs2.2.2.2.2.1⟩
              · have h := exT u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 ru mu huv
                exact ⟨h.2.1, h.2.2⟩
            have hdec := hPhi_E.2.1 ⟨ru, uc⟩
            refine hcanR.less fun x => ?_
            by_cases rx : R x
            · have xu : x ≠ u := fun e => ru (e ▸ rx)
              have xv : x ≠ v := fun e => hnv_R (e ▸ rx)
              simp [MR, hop, rx, xu, xv]
            · by_cases xc : x = c
              · subst x
                by_cases vc : v = c
                · subst v; have := hdec.1 rfl; simp [MR, hop, nrc, Ne.symm uc]; omega
                · have := hdec.2 vc hnv_R; simp [MR, hop, nrc, Ne.symm uc, Ne.symm vc]; omega
              · by_cases xw : x = w₃ ∨ x = w₄
                · have xu : x ≠ u := fun e => xw.elim (fun h => hu_nw3 (e ▸ h)) (fun h => hu_nw4 (e ▸ h))
                  have xv : x ≠ v := fun e => xw.elim (fun h => hnv_w.1 (e ▸ h)) (fun h => hnv_w.2 (e ▸ h))
                  simp [MR, hop, rx, xc, xw, xu, xv]
                · simp [MR, rx, xc, xw]
      have hbw3' : hop B₁ u v w₃ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno3 (Can.deliver.1 (hcanR'.less fun x => ?_))
        by_cases xw : x = w₃
        · subst x
          have nrw : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
          have cw : w₃ ≠ c := (hsubM c hc).2.2.2.1.symm
          simp [MR, single, nrw, cw]; omega
        · simp [single, xw]
      have hbw4' : hop B₁ u v w₄ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno4 (Can.deliver.1 (hcanR'.less fun x => ?_))
        by_cases xw : x = w₄
        · subst x
          have nrw : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
          have cw : w₄ ≠ c := (hsubM c hc).2.2.2.2.1.symm
          simp [MR, single, nrw, cw]; omega
        · simp [single, xw]
      exact ⟨hbr', hbw12', hbw3', hbw4', hE12', hcanR'⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1
  omega

/-! ## Lemma 2: `c_eq_h3_three_cuts_contradiction` (combined `Psi + Theta₁ + Theta₂`) -/

theorem c_eq_h3_three_cuts_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ q₁ q₂ h₃ h₄ a₁ a₂ x₃ x₄ : V} {U₁ U₂ R : V → Prop}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r)
    (dq12 : q₁ ≠ q₂) (dq13 : q₁ ≠ h₃) (dq23 : q₂ ≠ h₃)
    (hsub1 : ∀ v, U₁ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub2 : ∀ v, U₂ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubR : ∀ v, R v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hq1 : q₁ ≠ r ∧ q₁ ≠ w₁ ∧ q₁ ≠ w₂ ∧ q₁ ≠ w₃ ∧ q₁ ≠ w₄ ∧ ¬ U₁ q₁ ∧ ¬ U₂ q₁ ∧ ¬ R q₁)
    (hq2 : q₂ ≠ r ∧ q₂ ≠ w₁ ∧ q₂ ≠ w₂ ∧ q₂ ≠ w₃ ∧ q₂ ≠ w₄ ∧ ¬ U₁ q₂ ∧ ¬ U₂ q₂ ∧ ¬ R q₂)
    (hh3 : h₃ ≠ r ∧ h₃ ≠ w₁ ∧ h₃ ≠ w₂ ∧ h₃ ≠ w₃ ∧ h₃ ≠ w₄ ∧ ¬ U₁ h₃ ∧ ¬ U₂ h₃ ∧ ¬ R h₃)
    (disj12 : ∀ v, U₁ v → ¬ U₂ v) (disj1R : ∀ v, U₁ v → ¬ R v) (disj2R : ∀ v, U₂ v → ¬ R v)
    (ha1 : U₁ a₁) (ha2 : U₂ a₂)
    (hh4 : R h₄) (hx3 : R x₃ ∧ x₃ ≠ h₄) (hx4 : R x₄ ∧ x₄ ≠ h₄) (dx34 : x₃ ≠ x₄)
    (ex1 : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ v = q₁ ∨ v = w₁)
    (ex2 : ∀ u v, U₂ u → G.adj u v → U₂ v ∨ v = q₂ ∨ v = w₂)
    (exR' : ∀ u v, R u → u ≠ h₄ → G.adj u v → R v ∨ v = h₃)
    (exh4 : ∀ v, G.adj h₄ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ q₁ ∧ v ≠ q₂)
    (exq1 : ∀ v, G.adj q₁ v → v ≠ r ∧ v ≠ w₂)
    (exq2 : ∀ v, G.adj q₂ v → v ≠ r ∧ v ≠ w₁)
    (exMid : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ →
      ¬ U₁ u → ¬ U₂ u → ¬ R u → u ≠ q₁ → u ≠ q₂ → G.adj u v →
      v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = q₁ ∨ v = q₂ ∨ v = h₄
  let Mid : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ R v ∧ v ≠ q₁ ∧ v ≠ q₂ ∧ v ≠ h₃
  let R' : V → Prop := fun v => R v ∧ v ≠ h₄
  let L : Board V := fun v =>
    (if Zero v then 0 else 1) + single a₁ 2 v + single a₂ 2 v + single x₃ 2 v + single x₄ 2 v
  have dh4_q1 : h₄ ≠ q₁ := fun e => hq1.2.2.2.2.2.2.2 (e ▸ hh4)
  have dh4_q2 : h₄ ≠ q₂ := fun e => hq2.2.2.2.2.2.2.2 (e ▸ hh4)
  have dh4_h3 : h₄ ≠ h₃ := fun e => hh3.2.2.2.2.2.2.2 (e ▸ hh4)
  have hmassL : mass G L = G.order := by
    have hr4 := hsubR h₄ hh4
    have hZ : sites G Zero = 8 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = q₁ then 1 else 0) + (if v = q₂ then 1 else 0) + (if v = h₄ then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hq1.1.symm, hq2.1.symm, hr4.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hq1.2.1.symm, hq2.2.1.symm, hr4.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hq1.2.2.1.symm, hq2.2.2.1.symm, hr4.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hq1.2.2.2.1.symm, hq2.2.2.2.1.symm, hr4.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hq1.2.2.2.2.1.symm, hq2.2.2.2.2.1.symm, hr4.2.2.2.2.symm]
          by_cases e5 : v = q₁; · subst v; simp [Zero, hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1, dq12, dh4_q1.symm]
          by_cases e6 : v = q₂; · subst v; simp [Zero, hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2.1, hq2.2.2.2.2.1, dq12.symm, dh4_q2.symm]
          by_cases e7 : v = h₄; · subst v; simp [Zero, hr4.1, hr4.2.1, hr4.2.2.1, hr4.2.2.2.1, hr4.2.2.2.2, dh4_q1, dh4_q2]
          simp [Zero, e0, e1, e2, e3, e4, e5, e6, e7]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_eng
    unfold mass
    change total G.verts (fun v => (if Zero v then 0 else 1) + single a₁ 2 v + single a₂ 2 v + single x₃ 2 v + single x₄ 2 v) = G.order
    rw [total_add, total_add, total_add, total_add]
    have m1 : total G.verts (single a₁ 2) = 2 := mass_single (G := G) a₁ 2
    have m2 : total G.verts (single a₂ 2) = 2 := mass_single (G := G) a₂ 2
    have m3 : total G.verts (single x₃ 2) = 2 := mass_single (G := G) x₃ 2
    have m4 : total G.verts (single x₄ 2) = 2 := mass_single (G := G) x₄ 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let f1 : V → Nat → Nat := fun x n => if U₁ x then n / 2 else 0
  let f2 : V → Nat → Nat := fun x n => if U₂ x then n / 2 else 0
  let fR : V → Nat → Nat := fun x n => if R' x then n / 2 else 0
  let fM : V → Nat → Nat := fun x n => if Mid x then 2 * (n - 1) else 0
  let E1 : Board V → Nat := fun B => total G.verts (fun x => f1 x (B x))
  let E2 : Board V → Nat := fun B => total G.verts (fun x => f2 x (B x))
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let EM : Board V → Nat := fun B => total G.verts (fun x => fM x (B x))
  let Core : Board V → Nat := fun B => ER B + B h₄ + B h₃ + EM B + 2 * B w₃ + 2 * B w₄
  let T1 : Board V → Nat := fun B => E1 B + B q₁ + B w₁
  let T2 : Board V → Nat := fun B => E2 B + B q₂ + B w₂
  let Psi : Board V → Nat := fun B => 2 * (T1 B - 1) + 2 * (T2 B - 1) + Core B
  let Th1 : Board V → Nat := fun B => 2 * E1 B + 2 * B w₁ + B q₁ + (2 * (T2 B - 1) + Core B) / 2
  let Th2 : Board V → Nat := fun B => 2 * E2 B + 2 * B w₂ + B q₂ + (2 * (T1 B - 1) + Core B) / 2
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ ≤ 1 ∧ B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧ Psi B ≤ 3 ∧ Th1 B ≤ 3 ∧ Th2 B ≤ 3 := by
    intro B hr
    induction hr with
    | refl =>
      have da12 : a₁ ≠ a₂ := fun e => disj12 a₁ ha1 (e ▸ ha2)
      have da1x3 : a₁ ≠ x₃ := fun e => disj1R a₁ ha1 (e ▸ hx3.1)
      have da1x4 : a₁ ≠ x₄ := fun e => disj1R a₁ ha1 (e ▸ hx4.1)
      have da2x3 : a₂ ≠ x₃ := fun e => disj2R a₂ ha2 (e ▸ hx3.1)
      have da2x4 : a₂ ≠ x₄ := fun e => disj2R a₂ ha2 (e ▸ hx4.1)
      have hnz_1 : ∀ x, U₁ x → ¬ Zero x := fun x hx hz => by
        have h := hsub1 x hx
        rcases hz with e | e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hq1.2.2.2.2.2.1 (e ▸ hx)
        · exact hq2.2.2.2.2.2.1 (e ▸ hx)
        · exact disj1R h₄ (e ▸ hx) hh4
      have hnz_2 : ∀ x, U₂ x → ¬ Zero x := fun x hx hz => by
        have h := hsub2 x hx
        rcases hz with e | e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hq1.2.2.2.2.2.2.1 (e ▸ hx)
        · exact hq2.2.2.2.2.2.2.1 (e ▸ hx)
        · exact disj2R h₄ (e ▸ hx) hh4
      have hnz_R' : ∀ x, R' x → ¬ Zero x := fun x hx hz => by
        have h := hsubR x hx.1
        rcases hz with e | e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hq1.2.2.2.2.2.2.2 (e ▸ hx.1)
        · exact hq2.2.2.2.2.2.2.2 (e ▸ hx.1)
        · exact hx.2 e
      have hE1 : E1 L = 1 := by
        have h : total G.verts (fun x => f1 x (L x)) = total G.verts (fun x => if x = a₁ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases e : x = a₁
            · subst x; simp [f1, ha1, L, hnz_1 a₁ ha1, single, da12, da1x3, da1x4]
            · by_cases hx : U₁ x
              · have n2 : x ≠ a₂ := fun eq => disj12 x hx (eq ▸ ha2)
                have n3 : x ≠ x₃ := fun eq => disj1R x hx (eq ▸ hx3.1)
                have n4 : x ≠ x₄ := fun eq => disj1R x hx (eq ▸ hx4.1)
                simp [f1, hx, L, hnz_1 x hx, single, e, n2, n3, n4]
              · simp [f1, hx, e]
        exact h.trans (total_ite_eq G.nodup (G.complete a₁) 1)
      have hE2 : E2 L = 1 := by
        have h : total G.verts (fun x => f2 x (L x)) = total G.verts (fun x => if x = a₂ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases e : x = a₂
            · subst x; simp [f2, ha2, L, hnz_2 a₂ ha2, single, da12.symm, da2x3, da2x4]
            · by_cases hx : U₂ x
              · have n1 : x ≠ a₁ := fun eq => disj12 a₁ ha1 (eq ▸ hx)
                have n3 : x ≠ x₃ := fun eq => disj2R x hx (eq ▸ hx3.1)
                have n4 : x ≠ x₄ := fun eq => disj2R x hx (eq ▸ hx4.1)
                simp [f2, hx, L, hnz_2 x hx, single, e, n1, n3, n4]
              · simp [f2, hx, e]
        exact h.trans (total_ite_eq G.nodup (G.complete a₂) 1)
      have hER : ER L = 2 := by
        have h : total G.verts (fun x => fR x (L x)) =
            total G.verts (fun x => (if x = x₃ then 1 else 0) + (if x = x₄ then 1 else 0)) :=
          total_congr fun x _ => by
            by_cases e3 : x = x₃
            · subst x; simp [fR, R', hx3.1, hx3.2, L, hnz_R' x₃ hx3, single, da1x3.symm, da2x3.symm, dx34]
            · by_cases e4 : x = x₄
              · subst x; simp [fR, R', hx4.1, hx4.2, L, hnz_R' x₄ hx4, single, da1x4.symm, da2x4.symm, dx34.symm]
              · by_cases hx : R' x
                · have n1 : x ≠ a₁ := fun eq => disj1R a₁ ha1 (eq ▸ hx.1)
                  have n2 : x ≠ a₂ := fun eq => disj2R a₂ ha2 (eq ▸ hx.1)
                  simp [fR, hx, L, hnz_R' x hx, single, e3, e4, n1, n2]
                · simp [fR, hx, e3, e4]
        exact h.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)])
      have hEM : EM L = 0 := by
        have h : total G.verts (fun x => fM x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases mx : Mid x
            · have nz : ¬ Zero x := fun hz => by
                rcases hz with e | e | e | e | e | e | e | e
                · exact mx.1 e
                · exact mx.2.1 e
                · exact mx.2.2.1 e
                · exact mx.2.2.2.1 e
                · exact mx.2.2.2.2.1 e
                · exact mx.2.2.2.2.2.2.2.2.1 e
                · exact mx.2.2.2.2.2.2.2.2.2.1 e
                · exact mx.2.2.2.2.2.2.2.1 (e.symm ▸ hh4)
              have n1 : x ≠ a₁ := fun e => mx.2.2.2.2.2.1 (e ▸ ha1)
              have n2 : x ≠ a₂ := fun e => mx.2.2.2.2.2.2.1 (e ▸ ha2)
              have n3 : x ≠ x₃ := fun e => mx.2.2.2.2.2.2.2.1 (e ▸ hx3.1)
              have n4 : x ≠ x₄ := fun e => mx.2.2.2.2.2.2.2.1 (e ▸ hx4.1)
              simp [fM, mx, L, nz, single, n1, n2, n3, n4]
            · simp [fM, mx]
        exact h.trans (total_zero_eng G.verts)
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have n1 : z ≠ a₁ := fun e => hnz_1 a₁ ha1 (e ▸ hz)
        have n2 : z ≠ a₂ := fun e => hnz_2 a₂ ha2 (e ▸ hz)
        have n3 : z ≠ x₃ := fun e => hnz_R' x₃ hx3 (e ▸ hz)
        have n4 : z ≠ x₄ := fun e => hnz_R' x₄ hx4 (e ▸ hz)
        simp [L, hz, single, n1, n2, n3, n4]
      have hLh3 : L h₃ = 1 := by
        have nz : ¬ Zero h₃ := fun hz => by
          rcases hz with e | e | e | e | e | e | e | e
          · exact hh3.1 e
          · exact hh3.2.1 e
          · exact hh3.2.2.1 e
          · exact hh3.2.2.2.1 e
          · exact hh3.2.2.2.2.1 e
          · exact dq13 e.symm
          · exact dq23 e.symm
          · exact dh4_h3 e.symm
        have n1 : h₃ ≠ a₁ := fun e => hh3.2.2.2.2.2.1 (e ▸ ha1)
        have n2 : h₃ ≠ a₂ := fun e => hh3.2.2.2.2.2.2.1 (e ▸ ha2)
        have n3 : h₃ ≠ x₃ := fun e => hh3.2.2.2.2.2.2.2 (e ▸ hx3.1)
        have n4 : h₃ ≠ x₄ := fun e => hh3.2.2.2.2.2.2.2 (e ▸ hx4.1)
        simp [L, nz, single, n1, n2, n3, n4]
      have hLr := hLz r (.inl rfl)
      have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl)))
      have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLw4 := hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))
      have hLq1 := hLz q₁ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      have hLq2 := hLz q₂ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
      have hLh4 := hLz h₄ (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
      refine ⟨hLr, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · dsimp only [Psi, T1, T2, Core]; omega
      · dsimp only [Th1, T2, Core]; omega
      · dsimp only [Th2, T1, Core]; omega
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hbr, hbw1, hbw2, hbw3, hbw4, hPsi, hTh1, hTh2⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_eng hst
      have uv : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hu_nr : u ≠ r := fun e => by subst u; omega
      have hu_nw1 : u ≠ w₁ := fun e => by subst u; omega
      have hu_nw2 : u ≠ w₂ := fun e => by subst u; omega
      have hu_nw3 : u ≠ w₃ := fun e => by subst u; omega
      have hu_nw4 : u ≠ w₄ := fun e => by subst u; omega
      have hbr' : hop B₁ u v r = 0 := by
        have vr : v ≠ r := by
          intro e; subst v
          by_cases u1 : U₁ u
          · rcases ex1 u r u1 huv with v1 | hrq | hrw
            · exact (hsub1 r v1).1 rfl
            · exact hq1.1 hrq.symm
            · exact wr₁ hrw.symm
          · by_cases u2 : U₂ u
            · rcases ex2 u r u2 huv with v2 | hrq | hrw
              · exact (hsub2 r v2).1 rfl
              · exact hq2.1 hrq.symm
              · exact wr₂ hrw.symm
            · by_cases uR : R u
              · by_cases uh4 : u = h₄
                · exact (exh4 r (uh4 ▸ huv)).1 rfl
                · rcases exR' u r uR uh4 huv with vR | hr3
                  · exact (hsubR r vR).1 rfl
                  · exact hh3.1 hr3.symm
              · by_cases uq1 : u = q₁
                · exact (exq1 r (uq1 ▸ huv)).1 rfl
                · by_cases uq2 : u = q₂
                  · exact (exq2 r (uq2 ▸ huv)).1 rfl
                  · exact (exMid u r hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 u1 u2 uR uq1 uq2 huv).1 rfl
        simp [hop, hu_nr.symm, vr.symm, hbr]
      -- Track `E1, E2, Core` via single `total_hop_eng` calls!
      have hE1_s : E1 (hop B₁ u v) + f1 u (B₁ u) + f1 v (B₁ v) = E1 B₁ + f1 u (B₁ u - 2) + f1 v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv f1
      have hE2_s : E2 (hop B₁ u v) + f2 u (B₁ u) + f2 v (B₁ v) = E2 B₁ + f2 u (B₁ u - 2) + f2 v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv f2
      -- Track `Core` as a single sum `wC`!
      let wC : V → Nat → Nat := fun x n =>
        if R' x then n / 2 else if x = h₄ ∨ x = h₃ then n else if Mid x then 2 * (n - 1) else
        if x = w₃ ∨ x = w₄ then 2 * n else 0
      have hC_s : Core (hop B₁ u v) + wC u (B₁ u) + wC v (B₁ v) =
          Core B₁ + wC u (B₁ u - 2) + wC v (B₁ v + 1) := by
        have htot := total_hop_eng (G := G) B₁ uv wC
        have hC_eq : ∀ B : Board V, total G.verts (fun x => wC x (B x)) = Core B := fun B => by
          have hr4 := hsubR h₄ hh4
          have hcon : total G.verts (fun x => wC x (B x)) =
              total G.verts (fun x => fR x (B x) + (if x = h₄ then B h₄ else 0) +
                (if x = h₃ then B h₃ else 0) + fM x (B x) +
                (if x = w₃ then 2 * B w₃ else 0) + (if x = w₄ then 2 * B w₄ else 0)) :=
            total_congr fun x _ => by
              by_cases rx : R' x
              · have hr0 := hsubR x rx.1
                have xh3 : x ≠ h₃ := fun e => hh3.2.2.2.2.2.2.2 (e ▸ rx.1)
                have nm : ¬ Mid x := fun m => m.2.2.2.2.2.2.2.1 rx.1
                simp [wC, fR, fM, rx, rx.2, xh3, nm, hr0.2.2.2.1, hr0.2.2.2.2]
              · by_cases xh4 : x = h₄
                · subst x; have nm : ¬ Mid h₄ := fun m => m.2.2.2.2.2.2.2.1 hh4
                  simp [wC, fR, fM, rx, dh4_h3, nm, hr4.2.2.2.1, hr4.2.2.2.2]
                · by_cases xh3 : x = h₃
                  · subst x; have nm : ¬ Mid h₃ := fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
                    simp [wC, fR, fM, rx, xh4, nm, hh3.2.2.2.1, hh3.2.2.2.2.1]
                  · by_cases mx : Mid x
                    · simp [wC, fR, fM, rx, xh4, xh3, mx, mx.2.2.2.1, mx.2.2.2.2.1]
                    · by_cases xw3 : x = w₃
                      · subst x; simp [wC, fR, fM, rx, xh4, xh3, mx, dw₃₄]
                      · by_cases xw4 : x = w₄
                        · subst x; simp [wC, fR, fM, rx, xh4, xh3, mx, xw3]
                        · simp [wC, fR, fM, rx, xh4, xh3, mx, xw3, xw4]
          refine hcon.trans ?_
          simp only [total_add, total_ite_eq G.nodup (G.complete _), Core, ER, EM]
        rw [hC_eq (hop B₁ u v), hC_eq B₁] at htot; exact htot
      -- Prove `Psi`, `Th1`, `Th2` are all non-increasing in one case split on `u`!
      have hmon : Psi (hop B₁ u v) ≤ Psi B₁ ∧ Th1 (hop B₁ u v) ≤ Th1 B₁ ∧ Th2 (hop B₁ u v) ≤ Th2 B₁ := by
        have hwC_bound : ∀ x, wC x (B₁ x + 1) ≤ wC x (B₁ x) + 2 := fun x => by
          by_cases rx : R' x; · simp [wC, rx]; omega
          by_cases xh : x = h₄ ∨ x = h₃; · simp [wC, rx, xh]
          by_cases mx : Mid x; · simp [wC, rx, xh, mx]; omega
          by_cases xw : x = w₃ ∨ x = w₄; · simp [wC, rx, xh, mx, xw]; omega
          simp [wC, rx, xh, mx, xw]
        have hwC_zero : ∀ x, (U₁ x ∨ U₂ x ∨ x = q₁ ∨ x = q₂ ∨ x = w₁ ∨ x = w₂) →
            wC x (B₁ x) = 0 ∧ wC x (B₁ x - 2) = 0 ∧ wC x (B₁ x + 1) = 0 := fun x hx => by
          have n1 : ¬ R' x := fun rx => by
            rcases hx with h | h | e | e | e | e
            · exact disj1R x h rx.1
            · exact disj2R x h rx.1
            · exact hq1.2.2.2.2.2.2.2 (e ▸ rx.1)
            · exact hq2.2.2.2.2.2.2.2 (e ▸ rx.1)
            · exact (hsubR w₁ (e ▸ rx.1)).2.1 rfl
            · exact (hsubR w₂ (e ▸ rx.1)).2.2.1 rfl
          have n2 : ¬ (x = h₄ ∨ x = h₃) := fun h => by
            rcases h with ex | ex
            · subst x
              rcases hx with h | h | h | h | h | h
              · exact disj1R h₄ h hh4
              · exact disj2R h₄ h hh4
              · exact dh4_q1 h
              · exact dh4_q2 h
              · exact (hsubR h₄ hh4).2.1 h
              · exact (hsubR h₄ hh4).2.2.1 h
            · subst x
              rcases hx with h | h | h | h | h | h
              · exact hh3.2.2.2.2.2.1 h
              · exact hh3.2.2.2.2.2.2.1 h
              · exact dq13 h.symm
              · exact dq23 h.symm
              · exact hh3.2.1 h
              · exact hh3.2.2.1 h
          have n3 : ¬ Mid x := fun mx => by
            rcases hx with h | h | e | e | e | e
            · exact mx.2.2.2.2.2.1 h
            · exact mx.2.2.2.2.2.2.1 h
            · exact mx.2.2.2.2.2.2.2.2.1 e
            · exact mx.2.2.2.2.2.2.2.2.2.1 e
            · exact mx.2.1 e
            · exact mx.2.2.1 e
          have n4 : ¬ (x = w₃ ∨ x = w₄) := fun h => by
            rcases h with ex | ex
            · subst x
              rcases hx with h | h | h | h | h | h
              · exact (hsub1 w₃ h).2.2.2.1 rfl
              · exact (hsub2 w₃ h).2.2.2.1 rfl
              · exact hq1.2.2.2.1 h.symm
              · exact hq2.2.2.2.1 h.symm
              · exact dw₁₃ h.symm
              · exact dw₂₃ h.symm
            · subst x
              rcases hx with h | h | h | h | h | h
              · exact (hsub1 w₄ h).2.2.2.2 rfl
              · exact (hsub2 w₄ h).2.2.2.2 rfl
              · exact hq1.2.2.2.2.1 h.symm
              · exact hq2.2.2.2.2.1 h.symm
              · exact dw₁₄ h.symm
              · exact dw₂₄ h.symm
          simp [wC, n1, n2, n3, n4]
        by_cases u1 : U₁ u
        · have huC := hwC_zero u (.inl u1)
          have hu2_n : ¬ U₂ u := disj12 u u1
          have hq1_u : q₁ ≠ u := fun e => hq1.2.2.2.2.2.1 (e ▸ u1)
          have hq2_u : q₂ ≠ u := fun e => hq2.2.2.2.2.2.1 (e ▸ u1)
          have hw1_u : w₁ ≠ u := (hsub1 u u1).2.1.symm
          have hw2_u : w₂ ≠ u := (hsub1 u u1).2.2.1.symm
          rcases ex1 u v u1 huv with v1 | hv | hv
          · have hvC := hwC_zero v (.inl v1)
            have hv2_n : ¬ U₂ v := disj12 v v1
            have hq1_v : q₁ ≠ v := fun e => hq1.2.2.2.2.2.1 (e ▸ v1)
            have hq2_v : q₂ ≠ v := fun e => hq2.2.2.2.2.2.1 (e ▸ v1)
            have hw1_v : w₁ ≠ v := (hsub1 v v1).2.1.symm
            have hw2_v : w₂ ≠ v := (hsub1 v v1).2.2.1.symm
            have hE1_le : E1 (hop B₁ u v) ≤ E1 B₁ := by simp only [f1, if_pos u1, if_pos v1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg hu2_n, if_neg hv2_n] at hE2_s; omega
            have hC_eq : Core (hop B₁ u v) = Core B₁ := by omega
            have hhop : hop B₁ u v q₁ = B₁ q₁ ∧ hop B₁ u v q₂ = B₁ q₂ ∧ hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v w₂ = B₁ w₂ := by
              simp [hop, hq1_u, hq1_v, hq2_u, hq2_v, hw1_u, hw1_v, hw2_u, hw2_v]
            dsimp only [Psi, Th1, Th2, T1, T2]; omega
          · subst v
            have hvC := hwC_zero q₁ (.inr (.inr (.inl rfl)))
            have hE1_d : E1 (hop B₁ u q₁) + 1 = E1 B₁ := by simp only [f1, if_pos u1, if_neg hq1.2.2.2.2.2.1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u q₁) = E2 B₁ := by simp only [f2, if_neg hu2_n, if_neg hq1.2.2.2.2.2.2.1] at hE2_s; omega
            have hC_eq : Core (hop B₁ u q₁) = Core B₁ := by omega
            have hhop : hop B₁ u q₁ q₁ = B₁ q₁ + 1 ∧ hop B₁ u q₁ q₂ = B₁ q₂ ∧ hop B₁ u q₁ w₁ = B₁ w₁ ∧ hop B₁ u q₁ w₂ = B₁ w₂ := by
              simp [hop, hq1_u, hq2_u, dq12.symm, hw1_u, hq1.2.1.symm, hw2_u, hq1.2.2.1.symm]
            dsimp only [Psi, Th1, Th2, T1, T2]; omega
          · subst v
            have hvC := hwC_zero w₁ (.inr (.inr (.inr (.inr (.inl rfl)))))
            have nw1_1 : ¬ U₁ w₁ := fun h => (hsub1 w₁ h).2.1 rfl
            have nw1_2 : ¬ U₂ w₁ := fun h => (hsub2 w₁ h).2.1 rfl
            have hE1_d : E1 (hop B₁ u w₁) + 1 = E1 B₁ := by simp only [f1, if_pos u1, if_neg nw1_1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u w₁) = E2 B₁ := by simp only [f2, if_neg hu2_n, if_neg nw1_2] at hE2_s; omega
            have hC_eq : Core (hop B₁ u w₁) = Core B₁ := by omega
            have hhop : hop B₁ u w₁ q₁ = B₁ q₁ ∧ hop B₁ u w₁ q₂ = B₁ q₂ ∧ hop B₁ u w₁ w₁ = B₁ w₁ + 1 ∧ hop B₁ u w₁ w₂ = B₁ w₂ := by
              simp [hop, hq1_u, hq1.2.1, hq2_u, hq2.2.1, hw1_u, hw2_u, dw₁₂.symm]
            dsimp only [Psi, Th1, Th2, T1, T2]; omega
        · by_cases u2 : U₂ u
          · have huC := hwC_zero u (.inr (.inl u2))
            have hq1_u : q₁ ≠ u := fun e => hq1.2.2.2.2.2.2.1 (e ▸ u2)
            have hq2_u : q₂ ≠ u := fun e => hq2.2.2.2.2.2.2.1 (e ▸ u2)
            have hw1_u : w₁ ≠ u := (hsub2 u u2).2.1.symm
            have hw2_u : w₂ ≠ u := (hsub2 u u2).2.2.1.symm
            rcases ex2 u v u2 huv with v2 | hv | hv
            · have hvC := hwC_zero v (.inr (.inl v2))
              have hv1_n : ¬ U₁ v := fun h => disj12 v h v2
              have hq1_v : q₁ ≠ v := fun e => hq1.2.2.2.2.2.2.1 (e ▸ v2)
              have hq2_v : q₂ ≠ v := fun e => hq2.2.2.2.2.2.2.1 (e ▸ v2)
              have hw1_v : w₁ ≠ v := (hsub2 v v2).2.1.symm
              have hw2_v : w₂ ≠ v := (hsub2 v v2).2.2.1.symm
              have hE1_eq : E1 (hop B₁ u v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hv1_n] at hE1_s; omega
              have hE2_le : E2 (hop B₁ u v) ≤ E2 B₁ := by simp only [f2, if_pos u2, if_pos v2] at hE2_s; omega
              have hC_eq : Core (hop B₁ u v) = Core B₁ := by omega
              have hhop : hop B₁ u v q₁ = B₁ q₁ ∧ hop B₁ u v q₂ = B₁ q₂ ∧ hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v w₂ = B₁ w₂ := by
                simp [hop, hq1_u, hq1_v, hq2_u, hq2_v, hw1_u, hw1_v, hw2_u, hw2_v]
              dsimp only [Psi, Th1, Th2, T1, T2]; omega
            · subst v
              have hvC := hwC_zero q₂ (.inr (.inr (.inr (.inl rfl))))
              have hE1_eq : E1 (hop B₁ u q₂) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hq2.2.2.2.2.2.1] at hE1_s; omega
              have hE2_d : E2 (hop B₁ u q₂) + 1 = E2 B₁ := by simp only [f2, if_pos u2, if_neg hq2.2.2.2.2.2.2.1] at hE2_s; omega
              have hC_eq : Core (hop B₁ u q₂) = Core B₁ := by omega
              have hhop : hop B₁ u q₂ q₁ = B₁ q₁ ∧ hop B₁ u q₂ q₂ = B₁ q₂ + 1 ∧ hop B₁ u q₂ w₁ = B₁ w₁ ∧ hop B₁ u q₂ w₂ = B₁ w₂ := by
                simp [hop, hq1_u, dq12, hq2_u, hw1_u, hq2.2.1.symm, hw2_u, hq2.2.2.1.symm]
              dsimp only [Psi, Th1, Th2, T1, T2]; omega
            · subst v
              have hvC := hwC_zero w₂ (.inr (.inr (.inr (.inr (.inr rfl)))))
              have nw2_1 : ¬ U₁ w₂ := fun h => (hsub1 w₂ h).2.2.1 rfl
              have nw2_2 : ¬ U₂ w₂ := fun h => (hsub2 w₂ h).2.2.1 rfl
              have hE1_eq : E1 (hop B₁ u w₂) = E1 B₁ := by simp only [f1, if_neg u1, if_neg nw2_1] at hE1_s; omega
              have hE2_d : E2 (hop B₁ u w₂) + 1 = E2 B₁ := by simp only [f2, if_pos u2, if_neg nw2_2] at hE2_s; omega
              have hC_eq : Core (hop B₁ u w₂) = Core B₁ := by omega
              have hhop : hop B₁ u w₂ q₁ = B₁ q₁ ∧ hop B₁ u w₂ q₂ = B₁ q₂ ∧ hop B₁ u w₂ w₁ = B₁ w₁ ∧ hop B₁ u w₂ w₂ = B₁ w₂ + 1 := by
                simp [hop, hq1_u, hq1.2.2.1, hq2_u, hq2.2.2.1, hw1_u, dw₁₂, hw2_u]
              dsimp only [Psi, Th1, Th2, T1, T2]; omega
          · by_cases uq1 : u = q₁
            · subst u
              have huC := hwC_zero q₁ (.inr (.inr (.inl rfl)))
              have hex := exq1 v huv
              have hv2_n : ¬ U₂ v := fun v2 => by
                rcases ex2 v q₁ v2 (G.symm huv) with q1_2 | e | e
                · exact hq1.2.2.2.2.2.2.1 q1_2
                · exact dq12 e
                · exact hq1.2.2.1 e
              have hq1_hop : hop B₁ q₁ v q₁ = B₁ q₁ - 2 := by simp [hop]
              have hE2_eq : E2 (hop B₁ q₁ v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg hv2_n] at hE2_s; omega
              have hw2_eq : hop B₁ q₁ v w₂ = B₁ w₂ := by simp [hop, hq1.2.2.1.symm, hex.2.symm]
              by_cases v1 : U₁ v
              · have hvC := hwC_zero v (.inl v1)
                have hE1_le : E1 (hop B₁ q₁ v) ≤ E1 B₁ + 1 := by simp only [f1, if_neg u1, if_pos v1] at hE1_s; omega
                have hC_eq : Core (hop B₁ q₁ v) = Core B₁ := by omega
                have hq2_eq : hop B₁ q₁ v q₂ = B₁ q₂ := by
                  have vq2 : v ≠ q₂ := fun e => hq2.2.2.2.2.2.1 (e ▸ v1)
                  simp [hop, dq12.symm, vq2.symm]
                have hw1_eq : hop B₁ q₁ v w₁ = B₁ w₁ := by simp [hop, hq1.2.1.symm, (hsub1 v v1).2.1.symm]
                dsimp only [Psi, Th1, Th2, T1, T2]; omega
              · have hE1_eq : E1 (hop B₁ q₁ v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg v1] at hE1_s; omega
                by_cases vw1 : v = w₁
                · subst v
                  have hvC := hwC_zero w₁ (.inr (.inr (.inr (.inr (.inl rfl)))))
                  have hC_eq : Core (hop B₁ q₁ w₁) = Core B₁ := by omega
                  have hq2_eq : hop B₁ q₁ w₁ q₂ = B₁ q₂ := by simp [hop, dq12.symm, hq2.2.1]
                  have hw1_eq : hop B₁ q₁ w₁ w₁ = B₁ w₁ + 1 := by simp [hop, hq1.2.1.symm]
                  dsimp only [Psi, Th1, Th2, T1, T2]; omega
                · have hw1_eq : hop B₁ q₁ v w₁ = B₁ w₁ := by simp [hop, hq1.2.1.symm, Ne.symm vw1]
                  by_cases vq2 : v = q₂
                  · subst v
                    have hvC := hwC_zero q₂ (.inr (.inr (.inr (.inl rfl))))
                    have hC_eq : Core (hop B₁ q₁ q₂) = Core B₁ := by omega
                    have hq2_eq : hop B₁ q₁ q₂ q₂ = B₁ q₂ + 1 := by simp [hop, dq12.symm]
                    dsimp only [Psi, Th1, Th2, T1, T2]; omega
                  · have hq2_eq : hop B₁ q₁ v q₂ = B₁ q₂ := by simp [hop, dq12.symm, Ne.symm vq2]
                    have hC_le : Core (hop B₁ q₁ v) ≤ Core B₁ + 2 := by have := hwC_bound v; omega
                    dsimp only [Psi, Th1, Th2, T1, T2]; omega
            · by_cases uq2 : u = q₂
              · subst u
                have huC := hwC_zero q₂ (.inr (.inr (.inr (.inl rfl))))
                have hex := exq2 v huv
                have hv1_n : ¬ U₁ v := fun v1 => by
                  rcases ex1 v q₂ v1 (G.symm huv) with q2_1 | e | e
                  · exact hq2.2.2.2.2.2.1 q2_1
                  · exact dq12 e.symm
                  · exact hq2.2.1 e
                have hq2_hop : hop B₁ q₂ v q₂ = B₁ q₂ - 2 := by simp [hop]
                have hE1_eq : E1 (hop B₁ q₂ v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hv1_n] at hE1_s; omega
                have hw1_eq : hop B₁ q₂ v w₁ = B₁ w₁ := by simp [hop, hq2.2.1.symm, hex.2.symm]
                by_cases v2 : U₂ v
                · have hvC := hwC_zero v (.inr (.inl v2))
                  have hE2_le : E2 (hop B₁ q₂ v) ≤ E2 B₁ + 1 := by simp only [f2, if_neg u2, if_pos v2] at hE2_s; omega
                  have hC_eq : Core (hop B₁ q₂ v) = Core B₁ := by omega
                  have hq1_eq : hop B₁ q₂ v q₁ = B₁ q₁ := by
                    have vq1 : v ≠ q₁ := fun e => hq1.2.2.2.2.2.2.1 (e ▸ v2)
                    simp [hop, dq12, vq1.symm]
                  have hw2_eq : hop B₁ q₂ v w₂ = B₁ w₂ := by simp [hop, hq2.2.2.1.symm, (hsub2 v v2).2.2.1.symm]
                  dsimp only [Psi, Th1, Th2, T1, T2]; omega
                · have hE2_eq : E2 (hop B₁ q₂ v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg v2] at hE2_s; omega
                  by_cases vw2 : v = w₂
                  · subst v
                    have hvC := hwC_zero w₂ (.inr (.inr (.inr (.inr (.inr rfl)))))
                    have hC_eq : Core (hop B₁ q₂ w₂) = Core B₁ := by omega
                    have hq1_eq : hop B₁ q₂ w₂ q₁ = B₁ q₁ := by simp [hop, dq12, hq1.2.2.1]
                    have hw2_eq : hop B₁ q₂ w₂ w₂ = B₁ w₂ + 1 := by simp [hop, hq2.2.2.1.symm]
                    dsimp only [Psi, Th1, Th2, T1, T2]; omega
                  · have hw2_eq : hop B₁ q₂ v w₂ = B₁ w₂ := by simp [hop, hq2.2.2.1.symm, Ne.symm vw2]
                    by_cases vq1 : v = q₁
                    · subst v
                      have hvC := hwC_zero q₁ (.inr (.inr (.inl rfl)))
                      have hC_eq : Core (hop B₁ q₂ q₁) = Core B₁ := by omega
                      have hq1_eq : hop B₁ q₂ q₁ q₁ = B₁ q₁ + 1 := by simp [hop, dq12]
                      dsimp only [Psi, Th1, Th2, T1, T2]; omega
                    · have hq1_eq : hop B₁ q₂ v q₁ = B₁ q₁ := by simp [hop, dq12, Ne.symm vq1]
                      have hC_le : Core (hop B₁ q₂ v) ≤ Core B₁ + 2 := by have := hwC_bound v; omega
                      dsimp only [Psi, Th1, Th2, T1, T2]; omega
              · -- `u ∈ R ∪ {h₃} ∪ Mid`! `v ∉ U₁ ∪ U₂ ∪ {w₁, w₂}`!
                have hv1_n : ¬ U₁ v := fun v1 => by
                  rcases ex1 v u v1 (G.symm huv) with u1' | hu | hu
                  · exact u1 u1'
                  · exact uq1 hu
                  · exact hu_nw1 hu
                have hv2_n : ¬ U₂ v := fun v2 => by
                  rcases ex2 v u v2 (G.symm huv) with u2' | hu | hu
                  · exact u2 u2'
                  · exact uq2 hu
                  · exact hu_nw2 hu
                have hE1_eq : E1 (hop B₁ u v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hv1_n] at hE1_s; omega
                have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg hv2_n] at hE2_s; omega
                by_cases uR : R u
                · have hvw : v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ q₁ ∧ v ≠ q₂ := by
                    by_cases uh4 : u = h₄
                    · exact (exh4 v (uh4 ▸ huv)).2
                    · rcases exR' u v uR uh4 huv with rv | hv
                      · have hr0 := hsubR v rv
                        exact ⟨hr0.2.1, hr0.2.2.1, fun e => hq1.2.2.2.2.2.2.2 (e ▸ rv), fun e => hq2.2.2.2.2.2.2.2 (e ▸ rv)⟩
                      · subst v; exact ⟨hh3.2.1, hh3.2.2.1, dq13.symm, dq23.symm⟩
                  have hhop : hop B₁ u v q₁ = B₁ q₁ ∧ hop B₁ u v q₂ = B₁ q₂ ∧ hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v w₂ = B₁ w₂ := by
                    simp [hop, Ne.symm uq1, hvw.2.2.1.symm, Ne.symm uq2, hvw.2.2.2.symm, hu_nw1.symm, hvw.1.symm, hu_nw2.symm, hvw.2.1.symm]
                  have hC_le : Core (hop B₁ u v) ≤ Core B₁ := by
                    by_cases uh4 : u = h₄
                    · subst u
                      have huC : wC h₄ (B₁ h₄ - 2) + 2 = wC h₄ (B₁ h₄) := by
                        have n1 : ¬ R' h₄ := fun h => h.2 rfl
                        simp [wC, n1]; omega
                      have := hwC_bound v; omega
                    · have ur' : R' u := ⟨uR, uh4⟩
                      have huC : wC u (B₁ u - 2) + 1 = wC u (B₁ u) := by simp [wC, ur']; omega
                      have hvC : wC v (B₁ v + 1) ≤ wC v (B₁ v) + 1 := by
                        rcases exR' u v uR uh4 huv with rv | hv
                        · by_cases vh4 : v = h₄
                          · subst v; have n1 : ¬ R' h₄ := fun h => h.2 rfl; simp [wC, n1]
                          · simp [wC, R', rv, vh4]; omega
                        · subst v
                          have n1 : ¬ R' h₃ := fun h => hh3.2.2.2.2.2.2.2 h.1
                          simp [wC, n1]
                      omega
                  dsimp only [Psi, Th1, Th2, T1, T2]; omega
                · -- `u ∈ {h₃} ∪ Mid`: `wC u` drops by `2`!
                  have hex := exMid u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 u1 u2 uR uq1 uq2 huv
                  have huC : wC u (B₁ u - 2) + 2 ≤ wC u (B₁ u) := by
                    have n1 : ¬ R' u := fun h => uR h.1
                    by_cases uh3 : u = h₃
                    · subst u; simp [wC, n1]; omega
                    · have mu : Mid u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, u1, u2, uR, uq1, uq2, uh3⟩
                      have uh4 : u ≠ h₄ := fun e => uR (e ▸ hh4)
                      simp [wC, n1, uh4, uh3, mu]; omega
                  have hw1_eq : hop B₁ u v w₁ = B₁ w₁ := by simp [hop, hu_nw1.symm, hex.2.1.symm]
                  have hw2_eq : hop B₁ u v w₂ = B₁ w₂ := by simp [hop, hu_nw2.symm, hex.2.2.symm]
                  by_cases vq1 : v = q₁
                  · subst v
                    have hvC := hwC_zero q₁ (.inr (.inr (.inl rfl)))
                    have hC_d : Core (hop B₁ u q₁) + 2 ≤ Core B₁ := by omega
                    have hq1_eq : hop B₁ u q₁ q₁ = B₁ q₁ + 1 := by simp [hop, Ne.symm uq1]
                    have hq2_eq : hop B₁ u q₁ q₂ = B₁ q₂ := by simp [hop, Ne.symm uq2, dq12.symm]
                    dsimp only [Psi, Th1, Th2, T1, T2]; omega
                  · by_cases vq2 : v = q₂
                    · subst v
                      have hvC := hwC_zero q₂ (.inr (.inr (.inr (.inl rfl))))
                      have hC_d : Core (hop B₁ u q₂) + 2 ≤ Core B₁ := by omega
                      have hq1_eq : hop B₁ u q₂ q₁ = B₁ q₁ := by simp [hop, Ne.symm uq1, dq12]
                      have hq2_eq : hop B₁ u q₂ q₂ = B₁ q₂ + 1 := by simp [hop, Ne.symm uq2]
                      dsimp only [Psi, Th1, Th2, T1, T2]; omega
                    · have hC_le : Core (hop B₁ u v) ≤ Core B₁ := by have := hwC_bound v; omega
                      have hq1_eq : hop B₁ u v q₁ = B₁ q₁ := by simp [hop, Ne.symm uq1, Ne.symm vq1]
                      have hq2_eq : hop B₁ u v q₂ = B₁ q₂ := by simp [hop, Ne.symm uq2, Ne.symm vq2]
                      dsimp only [Psi, Th1, Th2, T1, T2]; omega
      have hPsi' : Psi (hop B₁ u v) ≤ 3 := Nat.le_trans hmon.1 hPsi
      have hTh1' : Th1 (hop B₁ u v) ≤ 3 := Nat.le_trans hmon.2.1 hTh1
      have hTh2' : Th2 (hop B₁ u v) ≤ 3 := Nat.le_trans hmon.2.2 hTh2
      refine ⟨hbr', ?_, ?_, ?_, ?_, hPsi', hTh1', hTh2'⟩
      · dsimp only [Th1] at hTh1'; omega
      · dsimp only [Th2] at hTh2'; omega
      · dsimp only [Psi, Core] at hPsi'; omega
      · dsimp only [Psi, Core] at hPsi'; omega
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1
  omega

/-! ## Lemma 3: `single_cut_c_contradiction` (6-zero `L` at cut vertex `c`) -/

theorem single_cut_c_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ c b : V} {A B_set Rest DA DB DR : V → Prop} {P_A : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r)
    (hD_part : ∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₃ ∨ w = w₄) ↔ (DA w ∨ DB w ∨ DR w))
    (hD_disjAB : ∀ w, DA w → ¬ DB w) (hD_disjAR : ∀ w, DA w → ¬ DR w) (hD_disjBR : ∀ w, DB w → ¬ DR w)
    (hsubA : ∀ v, A v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubB : ∀ v, B_set v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubR : ∀ v, Rest v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hc : c ≠ r ∧ c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ w₃ ∧ c ≠ w₄ ∧ ¬ A c ∧ ¬ B_set c ∧ ¬ Rest c ∧ ¬ G.adj c r)
    (hpart : ∀ v, v ≠ r → v ≠ w₁ → v ≠ w₂ → v ≠ w₃ → v ≠ w₄ → v ≠ c → A v ∨ B_set v ∨ Rest v)
    (disjAB : ∀ v, A v → ¬ B_set v) (disjAR : ∀ v, A v → ¬ Rest v) (disjBR : ∀ v, B_set v → ¬ Rest v)
    (hPA_supp : ∀ v, 1 ≤ P_A v → A v) (hPA_four : mass G P_A = 4) (hPA_ev : ∀ v, P_A v % 2 = 0)
    (hb : B_set b)
    (exA : ∀ u v, A u → G.adj u v → A v ∨ v = c ∨ DA v)
    (exB : ∀ u v, B_set u → G.adj u v → B_set v ∨ v = c ∨ DB v)
    (exR : ∀ u v, Rest u → G.adj u v → Rest v ∨ v = c ∨ DR v)
    (hnoA : ∀ w, DA w → ¬ Delivers G (onSet A ⊞ P_A ⊞ single c 1) w 2)
    (hnoB : ∀ w, DB w → ¬ Delivers G (onSet B_set ⊞ single b 2 ⊞ single c 2) w 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = c
  let L : Board V := fun v => (if Zero v then 0 else 1) + P_A v + single b 2 v
  have hD_nr : ∀ w, (DA w ∨ DB w ∨ DR w) → w ≠ r := fun w hw => by
    rcases (hD_part w).2 hw with e | e | e | e <;> (subst w; assumption)
  have hD_nc : ∀ w, (DA w ∨ DB w ∨ DR w) → w ≠ c := fun w hw => by
    rcases (hD_part w).2 hw with e | e | e | e
    · subst w; exact hc.2.1.symm
    · subst w; exact hc.2.2.1.symm
    · subst w; exact hc.2.2.2.1.symm
    · subst w; exact hc.2.2.2.2.1.symm
  have hD_nA : ∀ w, (DA w ∨ DB w ∨ DR w) → ¬ A w := fun w hw ha => by
    rcases (hD_part w).2 hw with e | e | e | e
    · subst w; exact (hsubA w₁ ha).2.1 rfl
    · subst w; exact (hsubA w₂ ha).2.2.1 rfl
    · subst w; exact (hsubA w₃ ha).2.2.2.1 rfl
    · subst w; exact (hsubA w₄ ha).2.2.2.2 rfl
  have hD_nB : ∀ w, (DA w ∨ DB w ∨ DR w) → ¬ B_set w := fun w hw hb' => by
    rcases (hD_part w).2 hw with e | e | e | e
    · subst w; exact (hsubB w₁ hb').2.1 rfl
    · subst w; exact (hsubB w₂ hb').2.2.1 rfl
    · subst w; exact (hsubB w₃ hb').2.2.2.1 rfl
    · subst w; exact (hsubB w₄ hb').2.2.2.2 rfl
  have hD_nR : ∀ w, (DA w ∨ DB w ∨ DR w) → ¬ Rest w := fun w hw hr' => by
    rcases (hD_part w).2 hw with e | e | e | e
    · subst w; exact (hsubR w₁ hr').2.1 rfl
    · subst w; exact (hsubR w₂ hr').2.2.1 rfl
    · subst w; exact (hsubR w₃ hr').2.2.2.1 rfl
    · subst w; exact (hsubR w₄ hr').2.2.2.2 rfl
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 6 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = c then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hc.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hc.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hc.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hc.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hc.2.2.2.2.1.symm]
          by_cases e5 : v = c; · subst v; simp [Zero, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
          simp [Zero, e0, e1, e2, e3, e4, e5]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_eng
    unfold mass at hPA_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P_A v + single b 2 v) = G.order
    rw [total_add, total_add]
    have mb : total G.verts (single b 2) = 2 := mass_single (G := G) b 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let fA : V → Nat → Nat := fun x n => if A x then n / 2 else 0
  let fB : V → Nat → Nat := fun x n => if B_set x then n / 2 else 0
  let fR : V → Nat → Nat := fun x n => if Rest x then 2 * (n - 1) else if DR x then 2 * n else 0
  let EA : Board V → Nat := fun B => total G.verts (fun x => fA x (B x))
  let EB : Board V → Nat := fun B => total G.verts (fun x => fB x (B x))
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let PhiR : Board V → Nat := fun B => EA B + EB B + B c + ER B
  let MA : Board V → Board V := fun B x =>
    if A x then B x else if x = c then B c + EB B + ER B / 2 else if DA x then B x else 0
  let MB : Board V → Board V := fun B x =>
    if B_set x then B x else if x = c then B c + EA B + ER B / 2 else if DB x then B x else 0
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ (∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₃ ∨ w = w₄) → B w ≤ 1) ∧ PhiR B ≤ 3 ∧
      Can G (onSet A ⊞ P_A ⊞ single c 1) (MA B) ∧
      Can G (onSet B_set ⊞ single b 2 ⊞ single c 2) (MB B) := by
    intro B hr
    induction hr with
    | refl =>
      have hnzA : ∀ x, A x → ¬ Zero x := fun x hx hz => by
        have h := hsubA x hx
        rcases hz with e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hc.2.2.2.2.2.1 (e ▸ hx)
      have hnzB : ∀ x, B_set x → ¬ Zero x := fun x hx hz => by
        have h := hsubB x hx
        rcases hz with e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hc.2.2.2.2.2.2.1 (e ▸ hx)
      have hnzR : ∀ x, Rest x → ¬ Zero x := fun x hx hz => by
        have h := hsubR x hx
        rcases hz with e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hc.2.2.2.2.2.2.2.1 (e ▸ hx)
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have hp : P_A z = 0 := Classical.byContradiction fun hn => hnzA z (hPA_supp z (by omega)) hz
        have nb : z ≠ b := fun e => hnzB b hb (e ▸ hz)
        simp [L, hz, hp, single, nb]
      have hEA : EA L = 2 := by
        have h1 : total G.verts (fun x => fA x (L x)) = total G.verts (fun x => P_A x / 2) :=
          total_congr fun x _ => by
            by_cases ax : A x
            · have nb : x ≠ b := fun e => disjAB x ax (e ▸ hb)
              have ev := hPA_ev x
              simp only [fA, if_pos ax, L, if_neg (hnzA x ax), single, if_neg nb, Nat.add_zero]; omega
            · have hp : P_A x = 0 := Classical.byContradiction fun hn => ax (hPA_supp x (by omega))
              simp [fA, ax, hp]
        exact h1.trans (half_four_eng hPA_four hPA_ev)
      have hEB : EB L = 1 := by
        have h1 : total G.verts (fun x => fB x (L x)) = total G.verts (fun x => if x = b then 1 else 0) :=
          total_congr fun x _ => by
            by_cases bx : B_set x
            · have hp : P_A x = 0 := Classical.byContradiction fun hn => disjAB x (hPA_supp x (by omega)) bx
              by_cases e : x = b
              · subst x; simp [fB, bx, L, hnzB b bx, hp, single]
              · simp [fB, bx, L, hnzB x bx, hp, single, e]
            · have nb : x ≠ b := fun e => bx (e ▸ hb)
              simp [fB, bx, nb]
        exact h1.trans (total_ite_eq G.nodup (G.complete b) 1)
      have hER : ER L = 0 := by
        have h1 : total G.verts (fun x => fR x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases rx : Rest x
            · have hp : P_A x = 0 := Classical.byContradiction fun hn => disjAR x (hPA_supp x (by omega)) rx
              have nb : x ≠ b := fun e => disjBR b hb (e ▸ rx)
              simp [fR, rx, L, hnzR x rx, hp, single, nb]
            · by_cases dr : DR x
              · have hz : Zero x := by
                  rcases (hD_part x).2 (.inr (.inr dr)) with e | e | e | e
                  · exact .inr (.inl e)
                  · exact .inr (.inr (.inl e))
                  · exact .inr (.inr (.inr (.inl e)))
                  · exact .inr (.inr (.inr (.inr (.inl e))))
                simp [fR, rx, dr, hLz x hz]
              · simp [fR, rx, dr]
        exact h1.trans (total_zero_eng G.verts)
      have hLc : L c = 0 := hLz c (.inr (.inr (.inr (.inr (.inr rfl)))))
      refine ⟨hLz r (.inl rfl), fun w hw => by
          have hz : Zero w := by
            rcases hw with e | e | e | e
            · exact .inr (.inl e)
            · exact .inr (.inr (.inl e))
            · exact .inr (.inr (.inr (.inl e)))
            · exact .inr (.inr (.inr (.inr (.inl e))))
          rw [hLz w hz]; exact Nat.zero_le 1,
        by dsimp only [PhiR]; omega, ?_, ?_⟩
      · refine (Can.refl _).less fun x => ?_
        by_cases ax : A x
        · have nb : x ≠ b := fun e => disjAB x ax (e ▸ hb)
          have xc : x ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ ax)
          simp [MA, ax, L, hnzA x ax, single, nb, xc, addBoard, onSet]
        · by_cases xc : x = c; · subst x; simp [MA, ax, hLc, hEB, hER, addBoard, onSet, single]
          · by_cases da : DA x
            · have hz : Zero x := by
                rcases (hD_part x).2 (.inl da) with e | e | e | e
                · exact .inr (.inl e)
                · exact .inr (.inr (.inl e))
                · exact .inr (.inr (.inr (.inl e)))
                · exact .inr (.inr (.inr (.inr (.inl e))))
              simp [MA, ax, xc, da, hLz x hz]
            · simp [MA, ax, xc, da]
      · refine (Can.refl _).less fun x => ?_
        by_cases bx : B_set x
        · have hp : P_A x = 0 := Classical.byContradiction fun hn => disjAB x (hPA_supp x (by omega)) bx
          have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ bx)
          simp [MB, bx, L, hnzB x bx, hp, single, xc, addBoard, onSet]
        · by_cases xc : x = c; · subst x; simp [MB, bx, hLc, hEA, hER, addBoard, onSet, single]
          · by_cases db : DB x
            · have hz : Zero x := by
                rcases (hD_part x).2 (.inr (.inl db)) with e | e | e | e
                · exact .inr (.inl e)
                · exact .inr (.inr (.inl e))
                · exact .inr (.inr (.inr (.inl e)))
                · exact .inr (.inr (.inr (.inr (.inl e))))
              simp [MB, bx, xc, db, hLz x hz]
            · simp [MB, bx, xc, db]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hbr, hbw, hPhiR, hcanA, hcanB⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_eng hst
      have uv : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hu_nr : u ≠ r := fun e => by subst u; omega
      have hu_nd : u ≠ w₁ ∧ u ≠ w₂ ∧ u ≠ w₃ ∧ u ≠ w₄ :=
        ⟨fun e => by have := hbw w₁ (.inl rfl); subst u; omega,
         fun e => by have := hbw w₂ (.inr (.inl rfl)); subst u; omega,
         fun e => by have := hbw w₃ (.inr (.inr (.inl rfl))); subst u; omega,
         fun e => by have := hbw w₄ (.inr (.inr (.inr rfl))); subst u; omega⟩
      have hEA_s : EA (hop B₁ u v) + fA u (B₁ u) + fA v (B₁ v) = EA B₁ + fA u (B₁ u - 2) + fA v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv fA
      have hEB_s : EB (hop B₁ u v) + fB u (B₁ u) + fB v (B₁ v) = EB B₁ + fB u (B₁ u - 2) + fB v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv fB
      have hER_s : ER (hop B₁ u v) + fR u (B₁ u) + fR v (B₁ v) = ER B₁ + fR u (B₁ u - 2) + fR v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv fR
      have hbr' : hop B₁ u v r = 0 := by
        have vr : v ≠ r := by
          intro e; subst v
          by_cases uc : u = c; · exact hc.2.2.2.2.2.2.2.2 (uc ▸ huv)
          rcases hpart u hu_nr hu_nd.1 hu_nd.2.1 hu_nd.2.2.1 hu_nd.2.2.2 uc with au | bu | ru
          · rcases exA u r au huv with ar | cr | dr
            · exact (hsubA r ar).1 rfl
            · exact hc.1 cr.symm
            · exact hD_nr r (.inl dr) rfl
          · rcases exB u r bu huv with br | cr | dr
            · exact (hsubB r br).1 rfl
            · exact hc.1 cr.symm
            · exact hD_nr r (.inr (.inl dr)) rfl
          · rcases exR u r ru huv with rr | cr | dr
            · exact (hsubR r rr).1 rfl
            · exact hc.1 cr.symm
            · exact hD_nr r (.inr (.inr dr)) rfl
        simp [hop, hu_nr.symm, vr.symm, hbr]
      -- Step all three invariants cleanly by cases on `u`: `A`, `B_set`, `Rest`, `c`!
      have hstep : PhiR (hop B₁ u v) ≤ PhiR B₁ ∧
          Can G (onSet A ⊞ P_A ⊞ single c 1) (MA (hop B₁ u v)) ∧
          Can G (onSet B_set ⊞ single b 2 ⊞ single c 2) (MB (hop B₁ u v)) := by
        by_cases uc : u = c
        · subst u
          have hc_A : ¬ A c := hc.2.2.2.2.2.1
          have hc_B : ¬ B_set c := hc.2.2.2.2.2.2.1
          have hc_R : ¬ Rest c := hc.2.2.2.2.2.2.2.1
          have hc_DR : ¬ DR c := fun h => hD_nc c (.inr (.inr h)) rfl
          have hbc : hop B₁ c v c = B₁ c - 2 := by simp [hop]
          by_cases av : A v
          · have hEA_le : EA (hop B₁ c v) ≤ EA B₁ + 1 := by simp only [fA, if_neg hc_A, if_pos av] at hEA_s; omega
            have hEB_eq : EB (hop B₁ c v) = EB B₁ := by simp only [fB, if_neg hc_B, if_neg (disjAB v av)] at hEB_s; omega
            have hER_eq : ER (hop B₁ c v) = ER B₁ := by
              have nd : ¬ DR v := fun h => hD_nA v (.inr (.inr h)) av
              simp only [fR, if_neg hc_R, if_neg hc_DR, if_neg (disjAR v av), if_neg nd] at hER_s; omega
            refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
            · refine (hcanA.trans (can_of_step_eng (hop_step huv (by simp [MA, hc_A]; omega)))).less fun x => ?_
              by_cases ax : A x
              · by_cases xv : x = v; · subst x; simp [MA, hop, ax, uv.symm]
                have xc : x ≠ c := fun e => hc_A (e ▸ ax)
                simp [MA, hop, ax, xc, xv]
              · by_cases xc : x = c; · subst x; simp [MA, hop, hc_A, hEB_eq, hER_eq]; omega
                by_cases da : DA x
                · have xv : x ≠ v := fun e => hD_nA v (.inl (e ▸ da)) av
                  simp [MA, hop, ax, xc, da, xv]
                · simp [MA, ax, xc, da]
            · refine hcanB.less fun x => ?_
              by_cases bx : B_set x
              · have xc : x ≠ c := fun e => hc_B (e ▸ bx)
                have xv : x ≠ v := fun e => disjAB v av (e ▸ bx)
                simp [MB, hop, bx, xc, xv]
              · by_cases xc : x = c; · subst x; simp [MB, hop, hc_B, hER_eq]; omega
                by_cases db : DB x
                · have xv : x ≠ v := fun e => hD_nA v (.inr (.inl (e ▸ db))) av
                  simp [MB, hop, bx, xc, db, xv]
                · simp [MB, bx, xc, db]
          · by_cases bv : B_set v
            · have hEA_eq : EA (hop B₁ c v) = EA B₁ := by simp only [fA, if_neg hc_A, if_neg av] at hEA_s; omega
              have hEB_le : EB (hop B₁ c v) ≤ EB B₁ + 1 := by simp only [fB, if_neg hc_B, if_pos bv] at hEB_s; omega
              have hER_eq : ER (hop B₁ c v) = ER B₁ := by
                have nd : ¬ DR v := fun h => hD_nB v (.inr (.inr h)) bv
                simp only [fR, if_neg hc_R, if_neg hc_DR, if_neg (disjBR v bv), if_neg nd] at hER_s; omega
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · refine hcanA.less fun x => ?_
                by_cases ax : A x
                · have xc : x ≠ c := fun e => hc_A (e ▸ ax)
                  have xv : x ≠ v := fun e => av (e ▸ ax)
                  simp [MA, hop, ax, xc, xv]
                · by_cases xc : x = c; · subst x; simp [MA, hop, hc_A, hER_eq]; omega
                  by_cases da : DA x
                  · have xv : x ≠ v := fun e => hD_nB v (.inl (e ▸ da)) bv
                    simp [MA, hop, ax, xc, da, xv]
                  · simp [MA, ax, xc, da]
              · refine (hcanB.trans (can_of_step_eng (hop_step huv (by simp [MB, hc_B]; omega)))).less fun x => ?_
                by_cases bx : B_set x
                · by_cases xv : x = v; · subst x; simp [MB, hop, bx, uv.symm]
                  have xc : x ≠ c := fun e => hc_B (e ▸ bx)
                  simp [MB, hop, bx, xc, xv]
                · by_cases xc : x = c; · subst x; simp [MB, hop, hc_B, hEA_eq, hER_eq]; omega
                  by_cases db : DB x
                  · have xv : x ≠ v := fun e => hD_nB v (.inr (.inl (e ▸ db))) bv
                    simp [MB, hop, bx, xc, db, xv]
                  · simp [MB, bx, xc, db]
            · have hEA_eq : EA (hop B₁ c v) = EA B₁ := by simp only [fA, if_neg hc_A, if_neg av] at hEA_s; omega
              have hEB_eq : EB (hop B₁ c v) = EB B₁ := by simp only [fB, if_neg hc_B, if_neg bv] at hEB_s; omega
              have hER_le : ER (hop B₁ c v) ≤ ER B₁ + 2 := by
                have hfu : fR c (B₁ c) = 0 ∧ fR c (B₁ c - 2) = 0 := by simp [fR, hc_R, hc_DR]
                have hfv : fR v (B₁ v + 1) ≤ fR v (B₁ v) + 2 := by
                  by_cases rv : Rest v; · simp [fR, rv]; omega
                  by_cases dr : DR v; · simp [fR, rv, dr]; omega
                  simp [fR, rv, dr]
                omega
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · by_cases dav : DA v
                · have hER_eq : ER (hop B₁ c v) = ER B₁ := by
                    simp only [fR, if_neg hc_R, if_neg hc_DR, if_neg (hD_nR v (.inl dav)), if_neg (hD_disjAR v dav)] at hER_s; omega
                  refine (hcanA.trans (can_of_step_eng (hop_step huv (by simp [MA, hc_A]; omega)))).less fun x => ?_
                  by_cases ax : A x
                  · have xc : x ≠ c := fun e => hc_A (e ▸ ax)
                    have xv : x ≠ v := fun e => av (e ▸ ax)
                    simp [MA, hop, ax, xc, xv]
                  · by_cases xc : x = c; · subst x; simp [MA, hop, hc_A, hEB_eq, hER_eq]; omega
                    by_cases da : DA x
                    · by_cases xv : x = v; · subst x; simp [MA, hop, ax, xc, da, uv.symm]
                      simp [MA, hop, ax, xc, da, xv]
                    · simp [MA, ax, xc, da]
                · refine hcanA.less fun x => ?_
                  by_cases ax : A x
                  · have xc : x ≠ c := fun e => hc_A (e ▸ ax)
                    have xv : x ≠ v := fun e => av (e ▸ ax)
                    simp [MA, hop, ax, xc, xv]
                  · by_cases xc : x = c; · subst x; simp [MA, hop, hc_A, hEB_eq]; omega
                    by_cases da : DA x
                    · have xv : x ≠ v := fun e => dav (e ▸ da)
                      simp [MA, hop, ax, xc, da, xv]
                    · simp [MA, ax, xc, da]
              · by_cases dbv : DB v
                · have hER_eq : ER (hop B₁ c v) = ER B₁ := by
                    simp only [fR, if_neg hc_R, if_neg hc_DR, if_neg (hD_nR v (.inr (.inl dbv))), if_neg (hD_disjBR v dbv)] at hER_s; omega
                  refine (hcanB.trans (can_of_step_eng (hop_step huv (by simp [MB, hc_B]; omega)))).less fun x => ?_
                  by_cases bx : B_set x
                  · have xc : x ≠ c := fun e => hc_B (e ▸ bx)
                    have xv : x ≠ v := fun e => bv (e ▸ bx)
                    simp [MB, hop, bx, xc, xv]
                  · by_cases xc : x = c; · subst x; simp [MB, hop, hc_B, hEA_eq, hER_eq]; omega
                    by_cases db : DB x
                    · by_cases xv : x = v; · subst x; simp [MB, hop, bx, xc, db, uv.symm]
                      simp [MB, hop, bx, xc, db, xv]
                    · simp [MB, bx, xc, db]
                · refine hcanB.less fun x => ?_
                  by_cases bx : B_set x
                  · have xc : x ≠ c := fun e => hc_B (e ▸ bx)
                    have xv : x ≠ v := fun e => bv (e ▸ bx)
                    simp [MB, hop, bx, xc, xv]
                  · by_cases xc : x = c; · subst x; simp [MB, hop, hc_B, hEA_eq]; omega
                    by_cases db : DB x
                    · have xv : x ≠ v := fun e => dbv (e ▸ db)
                      simp [MB, hop, bx, xc, db, xv]
                    · simp [MB, bx, xc, db]
        · rcases hpart u hu_nr hu_nd.1 hu_nd.2.1 hu_nd.2.2.1 hu_nd.2.2.2 uc with au | bu | ru
          · -- `u ∈ A`: `exA` gives `A v ∨ v = c ∨ DA v`!
            have nBu : ¬ B_set u := disjAB u au
            have nRu : ¬ Rest u := disjAR u au
            have nDRu : ¬ DR u := fun h => hD_nA u (.inr (.inr h)) au
            have nDBu : ¬ DB u := fun h => hD_nA u (.inr (.inl h)) au
            rcases exA u v au huv with av | hv | dav
            · have hEA_le : EA (hop B₁ u v) ≤ EA B₁ := by simp only [fA, if_pos au, if_pos av] at hEA_s; omega
              have hEB_eq : EB (hop B₁ u v) = EB B₁ := by simp only [fB, if_neg nBu, if_neg (disjAB v av)] at hEB_s; omega
              have hER_eq : ER (hop B₁ u v) = ER B₁ := by
                have nd : ¬ DR v := fun h => hD_nA v (.inr (.inr h)) av
                simp only [fR, if_neg nRu, if_neg nDRu, if_neg (disjAR v av), if_neg nd] at hER_s; omega
              have vc : v ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ av)
              have hbc : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · refine (hcanA.trans (can_of_step_eng (hop_step huv (by simp [MA, au]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [MA, hop, au]
                by_cases xv : x = v; · subst x; simp [MA, hop, av, xu]
                by_cases ax : A x; · simp [MA, hop, ax, xu, xv]
                by_cases xc : x = c; · subst x; simp [MA, hop, hc.2.2.2.2.2.1, xu, xv, hEB_eq, hER_eq]
                by_cases da : DA x; · simp [MA, hop, ax, xc, da, xu, xv]
                simp [MA, ax, xc, da]
              · refine hcanB.less fun x => ?_
                by_cases bx : B_set x
                · have xu : x ≠ u := fun e => nBu (e ▸ bx)
                  have xv : x ≠ v := fun e => disjAB v av (e ▸ bx)
                  simp [MB, hop, bx, xu, xv]
                · by_cases xc : x = c; · subst x; simp [MB, hc.2.2.2.2.2.2.1, hbc, hER_eq]; omega
                  by_cases db : DB x
                  · have xu : x ≠ u := fun e => nDBu (e ▸ db)
                    have xv : x ≠ v := fun e => hD_nA v (.inr (.inl (e ▸ db))) av
                    simp [MB, hop, bx, xc, db, xu, xv]
                  · simp [MB, bx, xc, db]
            · subst v
              have hEA_d : EA (hop B₁ u c) + 1 = EA B₁ := by simp only [fA, if_pos au, if_neg hc.2.2.2.2.2.1] at hEA_s; omega
              have hEB_eq : EB (hop B₁ u c) = EB B₁ := by simp only [fB, if_neg nBu, if_neg hc.2.2.2.2.2.2.1] at hEB_s; omega
              have hER_eq : ER (hop B₁ u c) = ER B₁ := by
                have nd : ¬ DR c := fun h => hD_nc c (.inr (.inr h)) rfl
                simp only [fR, if_neg nRu, if_neg nDRu, if_neg hc.2.2.2.2.2.2.2.1, if_neg nd] at hER_s; omega
              have hbc : hop B₁ u c c = B₁ c + 1 := by simp [hop, Ne.symm uc]
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · refine (hcanA.trans (can_of_step_eng (hop_step huv (by simp [MA, au]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [MA, hop, au]
                by_cases xc : x = c; · subst x; simp [MA, hop, hc.2.2.2.2.2.1, xu, hEB_eq, hER_eq]; omega
                by_cases ax : A x; · simp [MA, hop, ax, xu, xc]
                by_cases da : DA x; · simp [MA, hop, ax, xc, da, xu]
                simp [MA, ax, xc, da]
              · refine hcanB.less fun x => ?_
                by_cases bx : B_set x
                · have xu : x ≠ u := fun e => nBu (e ▸ bx)
                  have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ bx)
                  simp [MB, hop, bx, xu, xc]
                · by_cases xc : x = c; · subst x; simp [MB, hc.2.2.2.2.2.2.1, hbc, hER_eq]; omega
                  by_cases db : DB x
                  · have xu : x ≠ u := fun e => nDBu (e ▸ db)
                    simp [MB, hop, bx, xc, db, xu]
                  · simp [MB, bx, xc, db]
            · have hEA_d : EA (hop B₁ u v) + 1 = EA B₁ := by
                simp only [fA, if_pos au, if_neg (hD_nA v (.inl dav))] at hEA_s; omega
              have hEB_eq : EB (hop B₁ u v) = EB B₁ := by
                simp only [fB, if_neg nBu, if_neg (hD_nB v (.inl dav))] at hEB_s; omega
              have hER_eq : ER (hop B₁ u v) = ER B₁ := by
                simp only [fR, if_neg nRu, if_neg nDRu, if_neg (hD_nR v (.inl dav)), if_neg (hD_disjAR v dav)] at hER_s; omega
              have vc : v ≠ c := hD_nc v (.inl dav)
              have hbc : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · refine (hcanA.trans (can_of_step_eng (hop_step huv (by simp [MA, au]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [MA, hop, au]
                by_cases xv : x = v; · subst x; simp [MA, hop, hD_nA v (.inl dav), vc, dav, xu]
                by_cases ax : A x; · simp [MA, hop, ax, xu, xv]
                by_cases xc : x = c; · subst x; simp [MA, hop, hc.2.2.2.2.2.1, xu, xv, hEB_eq, hER_eq]
                by_cases da : DA x; · simp [MA, hop, ax, xc, da, xu, xv]
                simp [MA, ax, xc, da]
              · refine hcanB.less fun x => ?_
                by_cases bx : B_set x
                · have xu : x ≠ u := fun e => nBu (e ▸ bx)
                  have xv : x ≠ v := fun e => hD_nB v (.inl dav) (e ▸ bx)
                  simp [MB, hop, bx, xu, xv]
                · by_cases xc : x = c; · subst x; simp [MB, hc.2.2.2.2.2.2.1, hbc, hER_eq]; omega
                  by_cases db : DB x
                  · have xu : x ≠ u := fun e => nDBu (e ▸ db)
                    have xv : x ≠ v := fun e => hD_disjAB v dav (e ▸ db)
                    simp [MB, hop, bx, xc, db, xu, xv]
                  · simp [MB, bx, xc, db]
          · -- `u ∈ B_set`: `exB` gives `B_set v ∨ v = c ∨ DB v`!
            have nAu : ¬ A u := fun h => disjAB u h bu
            have nRu : ¬ Rest u := disjBR u bu
            have nDRu : ¬ DR u := fun h => hD_nB u (.inr (.inr h)) bu
            have nDAu : ¬ DA u := fun h => hD_nB u (.inl h) bu
            rcases exB u v bu huv with bv | hv | dbv
            · have hEA_eq : EA (hop B₁ u v) = EA B₁ := by simp only [fA, if_neg nAu, if_neg (fun h => disjAB v h bv)] at hEA_s; omega
              have hEB_le : EB (hop B₁ u v) ≤ EB B₁ := by simp only [fB, if_pos bu, if_pos bv] at hEB_s; omega
              have hER_eq : ER (hop B₁ u v) = ER B₁ := by
                have nd : ¬ DR v := fun h => hD_nB v (.inr (.inr h)) bv
                simp only [fR, if_neg nRu, if_neg nDRu, if_neg (disjBR v bv), if_neg nd] at hER_s; omega
              have vc : v ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ bv)
              have hbc : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · refine hcanA.less fun x => ?_
                by_cases ax : A x
                · have xu : x ≠ u := fun e => nAu (e ▸ ax)
                  have xv : x ≠ v := fun e => disjAB v (e ▸ ax) bv
                  simp [MA, hop, ax, xu, xv]
                · by_cases xc : x = c; · subst x; simp [MA, hc.2.2.2.2.2.1, hbc, hER_eq]; omega
                  by_cases da : DA x
                  · have xu : x ≠ u := fun e => nDAu (e ▸ da)
                    have xv : x ≠ v := fun e => hD_nB v (.inl (e ▸ da)) bv
                    simp [MA, hop, ax, xc, da, xu, xv]
                  · simp [MA, ax, xc, da]
              · refine (hcanB.trans (can_of_step_eng (hop_step huv (by simp [MB, bu]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [MB, hop, bu]
                by_cases xv : x = v; · subst x; simp [MB, hop, bv, xu]
                by_cases bx : B_set x; · simp [MB, hop, bx, xu, xv]
                by_cases xc : x = c; · subst x; simp [MB, hop, hc.2.2.2.2.2.2.1, xu, xv, hEA_eq, hER_eq]
                by_cases db : DB x; · simp [MB, hop, bx, xc, db, xu, xv]
                simp [MB, bx, xc, db]
            · subst v
              have hEA_eq : EA (hop B₁ u c) = EA B₁ := by simp only [fA, if_neg nAu, if_neg hc.2.2.2.2.2.1] at hEA_s; omega
              have hEB_d : EB (hop B₁ u c) + 1 = EB B₁ := by simp only [fB, if_pos bu, if_neg hc.2.2.2.2.2.2.1] at hEB_s; omega
              have hER_eq : ER (hop B₁ u c) = ER B₁ := by
                have nd : ¬ DR c := fun h => hD_nc c (.inr (.inr h)) rfl
                simp only [fR, if_neg nRu, if_neg nDRu, if_neg hc.2.2.2.2.2.2.2.1, if_neg nd] at hER_s; omega
              have hbc : hop B₁ u c c = B₁ c + 1 := by simp [hop, Ne.symm uc]
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · refine hcanA.less fun x => ?_
                by_cases ax : A x
                · have xu : x ≠ u := fun e => nAu (e ▸ ax)
                  have xc : x ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ ax)
                  simp [MA, hop, ax, xu, xc]
                · by_cases xc : x = c; · subst x; simp [MA, hc.2.2.2.2.2.1, hbc, hER_eq]; omega
                  by_cases da : DA x
                  · have xu : x ≠ u := fun e => nDAu (e ▸ da)
                    simp [MA, hop, ax, xc, da, xu]
                  · simp [MA, ax, xc, da]
              · refine (hcanB.trans (can_of_step_eng (hop_step huv (by simp [MB, bu]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [MB, hop, bu]
                by_cases xc : x = c; · subst x; simp [MB, hop, hc.2.2.2.2.2.2.1, xu, hEA_eq, hER_eq]; omega
                by_cases bx : B_set x; · simp [MB, hop, bx, xu, xc]
                by_cases db : DB x; · simp [MB, hop, bx, xc, db, xu]
                simp [MB, bx, xc, db]
            · have hEA_eq : EA (hop B₁ u v) = EA B₁ := by
                simp only [fA, if_neg nAu, if_neg (hD_nA v (.inr (.inl dbv)))] at hEA_s; omega
              have hEB_d : EB (hop B₁ u v) + 1 = EB B₁ := by
                simp only [fB, if_pos bu, if_neg (hD_nB v (.inr (.inl dbv)))] at hEB_s; omega
              have hER_eq : ER (hop B₁ u v) = ER B₁ := by
                simp only [fR, if_neg nRu, if_neg nDRu, if_neg (hD_nR v (.inr (.inl dbv))), if_neg (hD_disjBR v dbv)] at hER_s; omega
              have vc : v ≠ c := hD_nc v (.inr (.inl dbv))
              have hbc : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
              refine ⟨by dsimp only [PhiR]; omega, ?_, ?_⟩
              · refine hcanA.less fun x => ?_
                by_cases ax : A x
                · have xu : x ≠ u := fun e => nAu (e ▸ ax)
                  have xv : x ≠ v := fun e => hD_nA v (.inr (.inl dbv)) (e ▸ ax)
                  simp [MA, hop, ax, xu, xv]
                · by_cases xc : x = c; · subst x; simp [MA, hc.2.2.2.2.2.1, hbc, hER_eq]; omega
                  by_cases da : DA x
                  · have xu : x ≠ u := fun e => nDAu (e ▸ da)
                    have xv : x ≠ v := fun e => hD_disjAB v (e ▸ da) dbv
                    simp [MA, hop, ax, xc, da, xu, xv]
                  · simp [MA, ax, xc, da]
              · refine (hcanB.trans (can_of_step_eng (hop_step huv (by simp [MB, bu]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [MB, hop, bu]
                by_cases xv : x = v; · subst x; simp [MB, hop, hD_nB v (.inr (.inl dbv)), vc, dbv, xu]
                by_cases bx : B_set x; · simp [MB, hop, bx, xu, xv]
                by_cases xc : x = c; · subst x; simp [MB, hop, hc.2.2.2.2.2.2.1, xu, xv, hEA_eq, hER_eq]
                by_cases db : DB x; · simp [MB, hop, bx, xc, db, xu, xv]
                simp [MB, bx, xc, db]
          · -- `u ∈ Rest`: `exR` gives `Rest v ∨ v = c ∨ DR v`!
            have nAu : ¬ A u := fun h => disjAR u h ru
            have nBu : ¬ B_set u := fun h => disjBR u h ru
            have nDAu : ¬ DA u := fun h => hD_nR u (.inl h) ru
            have nDBu : ¬ DB u := fun h => hD_nR u (.inr (.inl h)) ru
            have hvA : ¬ A v := fun av => by
              rcases exR u v ru huv with rv | hv | drv
              · exact disjAR v av rv
              · exact hc.2.2.2.2.2.1 (hv ▸ av)
              · exact hD_nA v (.inr (.inr drv)) av
            have hvB : ¬ B_set v := fun bv => by
              rcases exR u v ru huv with rv | hv | drv
              · exact disjBR v bv rv
              · exact hc.2.2.2.2.2.2.1 (hv ▸ bv)
              · exact hD_nB v (.inr (.inr drv)) bv
            have hvDA : ¬ DA v := fun dav => by
              rcases exR u v ru huv with rv | hv | drv
              · exact hD_nR v (.inl dav) rv
              · exact hD_nc v (.inl dav) hv
              · exact hD_disjAR v dav drv
            have hvDB : ¬ DB v := fun dbv => by
              rcases exR u v ru huv with rv | hv | drv
              · exact hD_nR v (.inr (.inl dbv)) rv
              · exact hD_nc v (.inr (.inl dbv)) hv
              · exact hD_disjBR v dbv drv
            have hEA_eq : EA (hop B₁ u v) = EA B₁ := by simp only [fA, if_neg nAu, if_neg hvA] at hEA_s; omega
            have hEB_eq : EB (hop B₁ u v) = EB B₁ := by simp only [fB, if_neg nBu, if_neg hvB] at hEB_s; omega
            have hER_drop : (v = c → ER (hop B₁ u v) + 2 ≤ ER B₁) ∧ (v ≠ c → ER (hop B₁ u v) ≤ ER B₁) := by
              have hfu : fR u (B₁ u - 2) + 2 ≤ fR u (B₁ u) := by simp [fR, ru]; omega
              refine ⟨fun vc => ?_, fun vc => ?_⟩
              · subst v; have nd : ¬ DR c := fun h => hD_nc c (.inr (.inr h)) rfl
                have hfv : fR c (B₁ c) = 0 ∧ fR c (B₁ c + 1) = 0 := by simp [fR, hc.2.2.2.2.2.2.2.1, nd]
                omega
              · have hfv : fR v (B₁ v + 1) ≤ fR v (B₁ v) + 2 := by
                  by_cases rv : Rest v; · simp [fR, rv]; omega
                  by_cases drv : DR v; · simp [fR, rv, drv]; omega
                  simp [fR, rv, drv]
                omega
            have hPhi_le : PhiR (hop B₁ u v) ≤ PhiR B₁ := by
              by_cases vc : v = c
              · subst v; have hbc : hop B₁ u c c = B₁ c + 1 := by simp [hop, Ne.symm uc]
                have := hER_drop.1 rfl; dsimp only [PhiR]; omega
              · have hbc : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
                have := hER_drop.2 vc; dsimp only [PhiR]; omega
            refine ⟨hPhi_le, ?_, ?_⟩
            · refine hcanA.less fun x => ?_
              by_cases ax : A x
              · have xu : x ≠ u := fun e => nAu (e ▸ ax)
                have xv : x ≠ v := fun e => hvA (e ▸ ax)
                simp [MA, hop, ax, xu, xv]
              · by_cases xc : x = c
                · subst x
                  by_cases vc : v = c
                  · subst v; have := hER_drop.1 rfl; simp [MA, hop, hc.2.2.2.2.2.1, Ne.symm uc, hEB_eq]; omega
                  · have := hER_drop.2 vc; simp [MA, hop, hc.2.2.2.2.2.1, Ne.symm uc, Ne.symm vc, hEB_eq]; omega
                · by_cases da : DA x
                  · have xu : x ≠ u := fun e => nDAu (e ▸ da)
                    have xv : x ≠ v := fun e => hvDA (e ▸ da)
                    simp [MA, hop, ax, xc, da, xu, xv]
                  · simp [MA, ax, xc, da]
            · refine hcanB.less fun x => ?_
              by_cases bx : B_set x
              · have xu : x ≠ u := fun e => nBu (e ▸ bx)
                have xv : x ≠ v := fun e => hvB (e ▸ bx)
                simp [MB, hop, bx, xu, xv]
              · by_cases xc : x = c
                · subst x
                  by_cases vc : v = c
                  · subst v; have := hER_drop.1 rfl; simp [MB, hop, hc.2.2.2.2.2.2.1, Ne.symm uc, hEA_eq]; omega
                  · have := hER_drop.2 vc; simp [MB, hop, hc.2.2.2.2.2.2.1, Ne.symm uc, Ne.symm vc, hEA_eq]; omega
                · by_cases db : DB x
                  · have xu : x ≠ u := fun e => nDBu (e ▸ db)
                    have xv : x ≠ v := fun e => hvDB (e ▸ db)
                    simp [MB, hop, bx, xc, db, xu, xv]
                  · simp [MB, bx, xc, db]
      have hPhiR' : PhiR (hop B₁ u v) ≤ 3 := Nat.le_trans hstep.1 hPhiR
      refine ⟨hbr', fun w hw => ?_, hPhiR', hstep.2.1, hstep.2.2⟩
      rcases (hD_part w).1 hw with daw | dbw | drw
      · apply Classical.byContradiction; intro h2
        refine hnoA w daw (Can.deliver.1 (hstep.2.1.less fun x => ?_))
        by_cases xw : x = w
        · subst x; simp [MA, single, hD_nA w (.inl daw), hD_nc w (.inl daw), daw]; omega
        · simp [single, xw]
      · apply Classical.byContradiction; intro h2
        refine hnoB w dbw (Can.deliver.1 (hstep.2.2.less fun x => ?_))
        by_cases xw : x = w
        · subst x; simp [MB, single, hD_nB w (.inr (.inl dbw)), hD_nc w (.inr (.inl dbw)), dbw]; omega
        · simp [single, xw]
      · have hle := le_total_of_mem (f := fun x => fR x (hop B₁ u v x)) (G.complete w)
        have hfw : fR w (hop B₁ u v w) = 2 * hop B₁ u v w := by simp [fR, hD_nR w (.inr (.inr drw)), drw]
        rw [hfw] at hle; dsimp only [PhiR, ER] at hPhiR' ⊢; omega
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1
  omega

/-! ## Lemma 4: `shared_cut_y_contradiction` (7-zero `L` at `y ≠ c`) -/

theorem shared_cut_y_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ y c x₃ x₄ : V} {U₁ U₂ R : V → Prop} {P₂ P₃₄ : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r) (dyc : y ≠ c)
    (hsub1 : ∀ v, U₁ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub2 : ∀ v, U₂ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubR : ∀ v, R v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hy : y ≠ r ∧ y ≠ w₁ ∧ y ≠ w₂ ∧ y ≠ w₃ ∧ y ≠ w₄ ∧ ¬ U₁ y ∧ ¬ U₂ y ∧ ¬ R y)
    (hc : c ≠ r ∧ c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ w₃ ∧ c ≠ w₄ ∧ ¬ U₁ c ∧ ¬ U₂ c ∧ ¬ R c)
    (disj12 : ∀ v, U₁ v → ¬ U₂ v) (disj1R : ∀ v, U₁ v → ¬ R v) (disj2R : ∀ v, U₂ v → ¬ R v)
    (hP2_supp : ∀ v, 1 ≤ P₂ v → U₂ v) (hP2_four : mass G P₂ = 4) (hP2_ev : ∀ v, P₂ v % 2 = 0)
    (hx3 : R x₃) (hx4 : R x₄) (dx34 : x₃ ≠ x₄)
    (hP34_ge : ∀ v, single x₃ 2 v + single x₄ 1 v ≤ P₃₄ v)
    (ex1 : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ v = y ∨ v = w₁)
    (ex2 : ∀ u v, U₂ u → G.adj u v → U₂ v ∨ v = y ∨ v = w₂)
    (exR : ∀ u v, R u → G.adj u v → R v ∨ v = c ∨ v = w₃ ∨ v = w₄)
    (exy : ∀ v, G.adj y v → v ≠ r ∧ v ≠ w₃ ∧ v ≠ w₄)
    (exMid : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ → ¬ U₁ u → ¬ U₂ u → ¬ R u → u ≠ y →
      G.adj u v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hno2 : ¬ Delivers G (onSet U₂ ⊞ P₂ ⊞ single y 1) w₂ 2)
    (hno3 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 1) w₃ 2)
    (hno4 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 1) w₄ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = y ∨ v = c
  let Mid : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ R v ∧ v ≠ y ∧ v ≠ c
  let L : Board V := fun v => (if Zero v then 0 else 1) + P₂ v + single x₃ 2 v + single x₄ 1 v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 7 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = y then 1 else 0) + (if v = c then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hy.1.symm, hc.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hy.2.1.symm, hc.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hy.2.2.1.symm, hc.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hy.2.2.2.1.symm, hc.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hy.2.2.2.2.1.symm, hc.2.2.2.2.1.symm]
          by_cases e5 : v = y; · subst v; simp [Zero, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, dyc]
          by_cases e6 : v = c; · subst v; simp [Zero, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, dyc.symm]
          simp [Zero, e0, e1, e2, e3, e4, e5, e6]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_eng
    unfold mass at hP2_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₂ v + single x₃ 2 v + single x₄ 1 v) = G.order
    rw [total_add, total_add, total_add]
    have m3 : total G.verts (single x₃ 2) = 2 := mass_single (G := G) x₃ 2
    have m4 : total G.verts (single x₄ 1) = 1 := mass_single (G := G) x₄ 1
    omega
  have hsol : Solves G L r := up L (by omega)
  let f1 : V → Nat → Nat := fun x n => if U₁ x then n - 1 else 0
  let f2 : V → Nat → Nat := fun x n => if U₂ x then n / 2 else 0
  let fM : V → Nat → Nat := fun x n => if Mid x then n - 1 else 0
  let fR : V → Nat → Nat := fun x n => if R x then n / 2 else 0
  let E1 : Board V → Nat := fun B => total G.verts (fun x => f1 x (B x))
  let E2 : Board V → Nat := fun B => total G.verts (fun x => f2 x (B x))
  let EM : Board V → Nat := fun B => total G.verts (fun x => fM x (B x))
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let RC : Board V → Nat := fun B => B c + ER B
  let Phi1 : Board V → Nat := fun B => 2 * E1 B + 2 * B w₁ + B y + E2 B + EM B + RC B / 2
  let M2 : Board V → Board V := fun B x =>
    if U₂ x then B x else if x = y then B y + E1 B + EM B + RC B / 2 else if x = w₂ then B w₂ else 0
  let MR : Board V → Board V := fun B x =>
    if R x then B x else if x = c then B c + (2 * E1 B + B y + E2 B + 2 * EM B) / 2 else
    if x = w₃ ∨ x = w₄ then B x else 0
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ ≤ 1 ∧ B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧ Phi1 B ≤ 3 ∧
      Can G (onSet U₂ ⊞ P₂ ⊞ single y 1) (M2 B) ∧
      Can G (onSet R ⊞ P₃₄ ⊞ single c 1) (MR B) := by
    intro B hr
    induction hr with
    | refl =>
      have hnz1 : ∀ x, U₁ x → ¬ Zero x := fun x hx hz => by
        have h := hsub1 x hx
        rcases hz with e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hy.2.2.2.2.2.1 (e ▸ hx)
        · exact hc.2.2.2.2.2.1 (e ▸ hx)
      have hnz2 : ∀ x, U₂ x → ¬ Zero x := fun x hx hz => by
        have h := hsub2 x hx
        rcases hz with e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hy.2.2.2.2.2.2.1 (e ▸ hx)
        · exact hc.2.2.2.2.2.2.1 (e ▸ hx)
      have hnzR : ∀ x, R x → ¬ Zero x := fun x hx hz => by
        have h := hsubR x hx
        rcases hz with e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hy.2.2.2.2.2.2.2 (e ▸ hx)
        · exact hc.2.2.2.2.2.2.2 (e ▸ hx)
      have hnzM : ∀ x, Mid x → ¬ Zero x := fun x hx hz => by
        rcases hz with e | e | e | e | e | e | e
        · exact hx.1 e
        · exact hx.2.1 e
        · exact hx.2.2.1 e
        · exact hx.2.2.2.1 e
        · exact hx.2.2.2.2.1 e
        · exact hx.2.2.2.2.2.2.2.2.1 e
        · exact hx.2.2.2.2.2.2.2.2.2 e
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have hp : P₂ z = 0 := Classical.byContradiction fun hn => hnz2 z (hP2_supp z (by omega)) hz
        have n3 : z ≠ x₃ := fun e => hnzR x₃ hx3 (e ▸ hz)
        have n4 : z ≠ x₄ := fun e => hnzR x₄ hx4 (e ▸ hz)
        simp [L, hz, hp, single, n3, n4]
      have hE1 : E1 L = 0 := by
        have h : total G.verts (fun x => f1 x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases hx : U₁ x
            · have hp : P₂ x = 0 := Classical.byContradiction fun hn => disj12 x hx (hP2_supp x (by omega))
              have n3 : x ≠ x₃ := fun e => disj1R x hx (e ▸ hx3)
              have n4 : x ≠ x₄ := fun e => disj1R x hx (e ▸ hx4)
              simp [f1, hx, L, hnz1 x hx, hp, single, n3, n4]
            · simp [f1, hx]
        exact h.trans (total_zero_eng G.verts)
      have hE2 : E2 L = 2 := by
        have h : total G.verts (fun x => f2 x (L x)) = total G.verts (fun x => P₂ x / 2) :=
          total_congr fun x _ => by
            by_cases hx : U₂ x
            · have n3 : x ≠ x₃ := fun e => disj2R x hx (e ▸ hx3)
              have n4 : x ≠ x₄ := fun e => disj2R x hx (e ▸ hx4)
              have ev := hP2_ev x
              simp only [f2, if_pos hx, L, if_neg (hnz2 x hx), single, if_neg n3, if_neg n4, Nat.add_zero]; omega
            · have hp : P₂ x = 0 := Classical.byContradiction fun hn => hx (hP2_supp x (by omega))
              simp [f2, hx, hp]
        exact h.trans (half_four_eng hP2_four hP2_ev)
      have hEM : EM L = 0 := by
        have h : total G.verts (fun x => fM x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases hx : Mid x
            · have hp : P₂ x = 0 := Classical.byContradiction fun hn => hx.2.2.2.2.2.2.1 (hP2_supp x (by omega))
              have n3 : x ≠ x₃ := fun e => hx.2.2.2.2.2.2.2.1 (e ▸ hx3)
              have n4 : x ≠ x₄ := fun e => hx.2.2.2.2.2.2.2.1 (e ▸ hx4)
              simp [fM, hx, L, hnzM x hx, hp, single, n3, n4]
            · simp [fM, hx]
        exact h.trans (total_zero_eng G.verts)
      have hER : ER L = 2 := by
        have h : total G.verts (fun x => fR x (L x)) =
            total G.verts (fun x => (if x = x₃ then 1 else 0) + (if x = x₄ then 1 else 0)) :=
          total_congr fun x _ => by
            by_cases e3 : x = x₃
            · subst x
              have hp : P₂ x₃ = 0 := Classical.byContradiction fun hn => disj2R x₃ (hP2_supp x₃ (by omega)) hx3
              simp [fR, hx3, L, hnzR x₃ hx3, hp, single, dx34]
            · by_cases e4 : x = x₄
              · subst x
                have hp : P₂ x₄ = 0 := Classical.byContradiction fun hn => disj2R x₄ (hP2_supp x₄ (by omega)) hx4
                simp [fR, hx4, L, hnzR x₄ hx4, hp, single, dx34.symm]
              · by_cases rx : R x
                · have hp : P₂ x = 0 := Classical.byContradiction fun hn => disj2R x (hP2_supp x (by omega)) rx
                  simp [fR, rx, L, hnzR x rx, hp, single, e3, e4]
                · simp [fR, rx, e3, e4]
        exact h.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)])
      have hLr := hLz r (.inl rfl)
      have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl)))
      have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLw4 := hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))
      have hLy := hLz y (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      have hLc := hLz c (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      refine ⟨hLr, by omega, by omega, by omega, by omega, by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
      · refine (Can.refl _).less fun x => ?_
        by_cases hx : U₂ x
        · have n3 : x ≠ x₃ := fun e => disj2R x hx (e ▸ hx3)
          have n4 : x ≠ x₄ := fun e => disj2R x hx (e ▸ hx4)
          have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ hx)
          simp [M2, hx, L, hnz2 x hx, single, n3, n4, xy, addBoard, onSet]
        · by_cases xy : x = y; · subst x; simp [M2, hx, hLy, hE1, hEM, RC, hLc, hER, addBoard, onSet, single]
          by_cases xw : x = w₂; · subst x; simp [M2, hx, xy, hLw2]
          simp [M2, hx, xy, xw]
      · refine (Can.refl _).less fun x => ?_
        by_cases hx : R x
        · have hp : P₂ x = 0 := Classical.byContradiction fun hn => disj2R x (hP2_supp x (by omega)) hx
          have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.2 (e ▸ hx)
          have hge := hP34_ge x
          have hsc : single c 1 x = 0 := by simp [single, xc]
          simp only [MR, if_pos hx, L, if_neg (hnzR x hx), hp, addBoard, onSet, hsc]; omega
        · by_cases xc : x = c; · subst x; simp [MR, hx, hLc, hE1, hLy, hE2, hEM, addBoard, onSet, single]
          by_cases xw : x = w₃ ∨ x = w₄
          · rcases xw with e | e <;> (subst x; simp [MR, hx, xc, hLw3, hLw4])
          · simp [MR, hx, xc, xw]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hbr, hbw1, hbw2, hbw3, hbw4, hPhi1, hcan2, hcanR⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_eng hst
      have uv : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hu_nr : u ≠ r := fun e => by subst u; omega
      have hu_nw1 : u ≠ w₁ := fun e => by subst u; omega
      have hu_nw2 : u ≠ w₂ := fun e => by subst u; omega
      have hu_nw3 : u ≠ w₃ := fun e => by subst u; omega
      have hu_nw4 : u ≠ w₄ := fun e => by subst u; omega
      have hE1_s : E1 (hop B₁ u v) + f1 u (B₁ u) + f1 v (B₁ v) = E1 B₁ + f1 u (B₁ u - 2) + f1 v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv f1
      have hE2_s : E2 (hop B₁ u v) + f2 u (B₁ u) + f2 v (B₁ v) = E2 B₁ + f2 u (B₁ u - 2) + f2 v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv f2
      have hEM_s : EM (hop B₁ u v) + fM u (B₁ u) + fM v (B₁ v) = EM B₁ + fM u (B₁ u - 2) + fM v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv fM
      have hER_s : ER (hop B₁ u v) + fR u (B₁ u) + fR v (B₁ v) = ER B₁ + fR u (B₁ u - 2) + fR v (B₁ v + 1) :=
        total_hop_eng (G := G) B₁ uv fR
      have hbr' : hop B₁ u v r = 0 := by
        have vr : v ≠ r := by
          intro e; subst v
          by_cases u1 : U₁ u
          · rcases ex1 u r u1 huv with v1 | hrq | hrw
            · exact (hsub1 r v1).1 rfl
            · exact hy.1 hrq.symm
            · exact wr₁ hrw.symm
          · by_cases u2 : U₂ u
            · rcases ex2 u r u2 huv with v2 | hrq | hrw
              · exact (hsub2 r v2).1 rfl
              · exact hy.1 hrq.symm
              · exact wr₂ hrw.symm
            · by_cases uR : R u
              · rcases exR u r uR huv with vR | hrc | hr3 | hr4
                · exact (hsubR r vR).1 rfl
                · exact hc.1 hrc.symm
                · exact wr₃ hr3.symm
                · exact wr₄ hr4.symm
              · by_cases uy : u = y
                · exact (exy r (uy ▸ huv)).1 rfl
                · exact (exMid u r hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 u1 u2 uR uy huv).1 rfl
        simp [hop, hu_nr.symm, vr.symm, hbr]
      have hstep : Phi1 (hop B₁ u v) ≤ Phi1 B₁ ∧
          Can G (onSet U₂ ⊞ P₂ ⊞ single y 1) (M2 (hop B₁ u v)) ∧
          Can G (onSet R ⊞ P₃₄ ⊞ single c 1) (MR (hop B₁ u v)) := by
        by_cases u1 : U₁ u
        · have nu2 : ¬ U₂ u := disj12 u u1
          have nuR : ¬ R u := disj1R u u1
          have nuM : ¬ Mid u := fun m => m.2.2.2.2.2.1 u1
          have uy : u ≠ y := fun e => hy.2.2.2.2.2.1 (e ▸ u1)
          have uc : u ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ u1)
          rcases ex1 u v u1 huv with v1 | hv | hv
          · have hE1_d : E1 (hop B₁ u v) ≤ E1 B₁ := by simp only [f1, if_pos u1, if_pos v1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg nu2, if_neg (disj12 v v1)] at hE2_s; omega
            have hEM_eq : EM (hop B₁ u v) = EM B₁ := by
              simp only [fM, if_neg nuM, if_neg (fun m : Mid v => m.2.2.2.2.2.1 v1)] at hEM_s; omega
            have hER_eq : ER (hop B₁ u v) = ER B₁ := by simp only [fR, if_neg nuR, if_neg (disj1R v v1)] at hER_s; omega
            have vy : v ≠ y := fun e => hy.2.2.2.2.2.1 (e ▸ v1)
            have vc : v ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ v1)
            have vw1 : v ≠ w₁ := (hsub1 v v1).2.1
            have vw2 : v ≠ w₂ := (hsub1 v v1).2.2.1
            have vw3 : v ≠ w₃ := (hsub1 v v1).2.2.2.1
            have vw4 : v ≠ w₄ := (hsub1 v v1).2.2.2.2
            have hh : hop B₁ u v y = B₁ y ∧ hop B₁ u v c = B₁ c ∧ hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v w₂ = B₁ w₂ ∧
                hop B₁ u v w₃ = B₁ w₃ ∧ hop B₁ u v w₄ = B₁ w₄ := by
              simp [hop, uy.symm, vy.symm, uc.symm, vc.symm, hu_nw1.symm, vw1.symm, hu_nw2.symm, vw2.symm, hu_nw3.symm, vw3.symm, hu_nw4.symm, vw4.symm]
            refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
            · refine hcan2.less fun x => ?_
              by_cases x2 : U₂ x
              · have xu : x ≠ u := fun e => nu2 (e ▸ x2)
                have xv : x ≠ v := fun e => disj12 v v1 (e ▸ x2)
                simp [M2, hop, x2, xu, xv]
              · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hh.1, hEM_eq, RC, hh.2.1, hER_eq]; omega
                by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hh.2.2.2.1]
                simp [M2, x2, xy, xw]
            · refine hcanR.less fun x => ?_
              by_cases xR : R x
              · have xu : x ≠ u := fun e => nuR (e ▸ xR)
                have xv : x ≠ v := fun e => disj1R v v1 (e ▸ xR)
                simp [MR, hop, xR, xu, xv]
              · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hh.2.1, hh.1, hE2_eq, hEM_eq]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hh.2.2.2.2.1, hh.2.2.2.2.2])
                · simp [MR, xR, xc, xw]
          · subst v
            have hE1_d : E1 (hop B₁ u y) + 1 ≤ E1 B₁ := by simp only [f1, if_pos u1, if_neg hy.2.2.2.2.2.1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u y) = E2 B₁ := by simp only [f2, if_neg nu2, if_neg hy.2.2.2.2.2.2.1] at hE2_s; omega
            have hEM_eq : EM (hop B₁ u y) = EM B₁ := by
              simp only [fM, if_neg nuM, if_neg (fun m : Mid y => m.2.2.2.2.2.2.2.2.1 rfl)] at hEM_s; omega
            have hER_eq : ER (hop B₁ u y) = ER B₁ := by simp only [fR, if_neg nuR, if_neg hy.2.2.2.2.2.2.2] at hER_s; omega
            have hh : hop B₁ u y y = B₁ y + 1 ∧ hop B₁ u y c = B₁ c ∧ hop B₁ u y w₁ = B₁ w₁ ∧ hop B₁ u y w₂ = B₁ w₂ ∧
                hop B₁ u y w₃ = B₁ w₃ ∧ hop B₁ u y w₄ = B₁ w₄ := by
              simp [hop, uy.symm, uc.symm, dyc.symm, hu_nw1.symm, hy.2.1.symm, hu_nw2.symm, hy.2.2.1.symm, hu_nw3.symm, hy.2.2.2.1.symm, hu_nw4.symm, hy.2.2.2.2.1.symm]
            refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
            · refine hcan2.less fun x => ?_
              by_cases x2 : U₂ x
              · have xu : x ≠ u := fun e => nu2 (e ▸ x2)
                have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ x2)
                simp [M2, hop, x2, xu, xy]
              · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hh.1, hEM_eq, RC, hh.2.1, hER_eq]; omega
                by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hh.2.2.2.1]
                simp [M2, x2, xy, xw]
            · refine hcanR.less fun x => ?_
              by_cases xR : R x
              · have xu : x ≠ u := fun e => nuR (e ▸ xR)
                have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                simp [MR, hop, xR, xu, xy]
              · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hh.2.1, hh.1, hE2_eq, hEM_eq]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hh.2.2.2.2.1, hh.2.2.2.2.2])
                · simp [MR, xR, xc, xw]
          · subst v
            have nw1_1 : ¬ U₁ w₁ := fun h => (hsub1 w₁ h).2.1 rfl
            have nw1_2 : ¬ U₂ w₁ := fun h => (hsub2 w₁ h).2.1 rfl
            have nw1_M : ¬ Mid w₁ := fun m => m.2.1 rfl
            have nw1_R : ¬ R w₁ := fun h => (hsubR w₁ h).2.1 rfl
            have hE1_d : E1 (hop B₁ u w₁) + 1 ≤ E1 B₁ := by simp only [f1, if_pos u1, if_neg nw1_1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u w₁) = E2 B₁ := by simp only [f2, if_neg nu2, if_neg nw1_2] at hE2_s; omega
            have hEM_eq : EM (hop B₁ u w₁) = EM B₁ := by simp only [fM, if_neg nuM, if_neg nw1_M] at hEM_s; omega
            have hER_eq : ER (hop B₁ u w₁) = ER B₁ := by simp only [fR, if_neg nuR, if_neg nw1_R] at hER_s; omega
            have hh : hop B₁ u w₁ y = B₁ y ∧ hop B₁ u w₁ c = B₁ c ∧ hop B₁ u w₁ w₁ = B₁ w₁ + 1 ∧ hop B₁ u w₁ w₂ = B₁ w₂ ∧
                hop B₁ u w₁ w₃ = B₁ w₃ ∧ hop B₁ u w₁ w₄ = B₁ w₄ := by
              simp [hop, uy.symm, hy.2.1, uc.symm, hc.2.1, hu_nw1.symm, hu_nw2.symm, dw₁₂.symm, hu_nw3.symm, dw₁₃.symm, hu_nw4.symm, dw₁₄.symm]
            refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
            · refine hcan2.less fun x => ?_
              by_cases x2 : U₂ x
              · have xu : x ≠ u := fun e => nu2 (e ▸ x2)
                have xw : x ≠ w₁ := (hsub2 x x2).2.1
                simp [M2, hop, x2, xu, xw]
              · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hh.1, hEM_eq, RC, hh.2.1, hER_eq]; omega
                by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hh.2.2.2.1]
                simp [M2, x2, xy, xw]
            · refine hcanR.less fun x => ?_
              by_cases xR : R x
              · have xu : x ≠ u := fun e => nuR (e ▸ xR)
                have xw : x ≠ w₁ := (hsubR x xR).2.1
                simp [MR, hop, xR, xu, xw]
              · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hh.2.1, hh.1, hE2_eq, hEM_eq]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hh.2.2.2.2.1, hh.2.2.2.2.2])
                · simp [MR, xR, xc, xw]
        · by_cases u2 : U₂ u
          · have nuR : ¬ R u := disj2R u u2
            have nuM : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 u2
            have uy : u ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ u2)
            have uc : u ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ u2)
            rcases ex2 u v u2 huv with v2 | hv | hv
            · have hE1_eq : E1 (hop B₁ u v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg (fun h => disj12 v h v2)] at hE1_s; omega
              have hE2_le : E2 (hop B₁ u v) ≤ E2 B₁ := by simp only [f2, if_pos u2, if_pos v2] at hE2_s; omega
              have hEM_eq : EM (hop B₁ u v) = EM B₁ := by
                simp only [fM, if_neg nuM, if_neg (fun m : Mid v => m.2.2.2.2.2.2.1 v2)] at hEM_s; omega
              have hER_eq : ER (hop B₁ u v) = ER B₁ := by simp only [fR, if_neg nuR, if_neg (disj2R v v2)] at hER_s; omega
              have vy : v ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ v2)
              have vc : v ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ v2)
              have vw1 : v ≠ w₁ := (hsub2 v v2).2.1
              have vw2 : v ≠ w₂ := (hsub2 v v2).2.2.1
              have vw3 : v ≠ w₃ := (hsub2 v v2).2.2.2.1
              have vw4 : v ≠ w₄ := (hsub2 v v2).2.2.2.2
              have hh : hop B₁ u v y = B₁ y ∧ hop B₁ u v c = B₁ c ∧ hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v w₂ = B₁ w₂ ∧
                  hop B₁ u v w₃ = B₁ w₃ ∧ hop B₁ u v w₄ = B₁ w₄ := by
                simp [hop, uy.symm, vy.symm, uc.symm, vc.symm, hu_nw1.symm, vw1.symm, hu_nw2.symm, vw2.symm, hu_nw3.symm, vw3.symm, hu_nw4.symm, vw4.symm]
              refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
              · refine (hcan2.trans (can_of_step_eng (hop_step huv (by simp [M2, u2]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [M2, hop, u2]
                by_cases xv : x = v; · subst x; simp [M2, hop, v2, xu]
                by_cases x2 : U₂ x; · simp [M2, hop, x2, xu, xv]
                by_cases xy : x = y; · subst x; simp [M2, hop, hy.2.2.2.2.2.2.1, xu, xv, hE1_eq, hEM_eq, RC, uc.symm, vc.symm, hER_eq]
                by_cases xw : x = w₂; · subst x; simp [M2, hop, x2, xy, xu, xv]
                simp [M2, x2, xy, xw]
              · refine hcanR.less fun x => ?_
                by_cases xR : R x
                · have xu : x ≠ u := fun e => nuR (e ▸ xR)
                  have xv : x ≠ v := fun e => disj2R v v2 (e ▸ xR)
                  simp [MR, hop, xR, xu, xv]
                · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hh.2.1, hE1_eq, hh.1, hEM_eq]; omega
                  by_cases xw : x = w₃ ∨ x = w₄
                  · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hh.2.2.2.2.1, hh.2.2.2.2.2])
                  · simp [MR, xR, xc, xw]
            · subst v
              have hE1_eq : E1 (hop B₁ u y) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hy.2.2.2.2.2.1] at hE1_s; omega
              have hE2_d : E2 (hop B₁ u y) + 1 = E2 B₁ := by simp only [f2, if_pos u2, if_neg hy.2.2.2.2.2.2.1] at hE2_s; omega
              have hEM_eq : EM (hop B₁ u y) = EM B₁ := by
                simp only [fM, if_neg nuM, if_neg (fun m : Mid y => m.2.2.2.2.2.2.2.2.1 rfl)] at hEM_s; omega
              have hER_eq : ER (hop B₁ u y) = ER B₁ := by simp only [fR, if_neg nuR, if_neg hy.2.2.2.2.2.2.2] at hER_s; omega
              have hh : hop B₁ u y y = B₁ y + 1 ∧ hop B₁ u y c = B₁ c ∧ hop B₁ u y w₁ = B₁ w₁ ∧ hop B₁ u y w₂ = B₁ w₂ ∧
                  hop B₁ u y w₃ = B₁ w₃ ∧ hop B₁ u y w₄ = B₁ w₄ := by
                simp [hop, uy.symm, uc.symm, dyc.symm, hu_nw1.symm, hy.2.1.symm, hu_nw2.symm, hy.2.2.1.symm, hu_nw3.symm, hy.2.2.2.1.symm, hu_nw4.symm, hy.2.2.2.2.1.symm]
              refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
              · refine (hcan2.trans (can_of_step_eng (hop_step huv (by simp [M2, u2]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [M2, hop, u2]
                by_cases xy : x = y; · subst x; simp [M2, hop, hy.2.2.2.2.2.2.1, xu, hE1_eq, hEM_eq, RC, uc.symm, dyc.symm, hER_eq]; omega
                by_cases x2 : U₂ x; · simp [M2, hop, x2, xu, xy]
                by_cases xw : x = w₂; · subst x; simp [M2, hop, x2, xy, xu]
                simp [M2, x2, xy, xw]
              · refine hcanR.less fun x => ?_
                by_cases xR : R x
                · have xu : x ≠ u := fun e => nuR (e ▸ xR)
                  have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                  simp [MR, hop, xR, xu, xy]
                · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hh.2.1, hE1_eq, hh.1, hEM_eq]; omega
                  by_cases xw : x = w₃ ∨ x = w₄
                  · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hh.2.2.2.2.1, hh.2.2.2.2.2])
                  · simp [MR, xR, xc, xw]
            · subst v
              have nw2_1 : ¬ U₁ w₂ := fun h => (hsub1 w₂ h).2.2.1 rfl
              have nw2_2 : ¬ U₂ w₂ := fun h => (hsub2 w₂ h).2.2.1 rfl
              have nw2_M : ¬ Mid w₂ := fun m => m.2.2.1 rfl
              have nw2_R : ¬ R w₂ := fun h => (hsubR w₂ h).2.2.1 rfl
              have hE1_eq : E1 (hop B₁ u w₂) = E1 B₁ := by simp only [f1, if_neg u1, if_neg nw2_1] at hE1_s; omega
              have hE2_d : E2 (hop B₁ u w₂) + 1 = E2 B₁ := by simp only [f2, if_pos u2, if_neg nw2_2] at hE2_s; omega
              have hEM_eq : EM (hop B₁ u w₂) = EM B₁ := by simp only [fM, if_neg nuM, if_neg nw2_M] at hEM_s; omega
              have hER_eq : ER (hop B₁ u w₂) = ER B₁ := by simp only [fR, if_neg nuR, if_neg nw2_R] at hER_s; omega
              have hh : hop B₁ u w₂ y = B₁ y ∧ hop B₁ u w₂ c = B₁ c ∧ hop B₁ u w₂ w₁ = B₁ w₁ ∧ hop B₁ u w₂ w₂ = B₁ w₂ + 1 ∧
                  hop B₁ u w₂ w₃ = B₁ w₃ ∧ hop B₁ u w₂ w₄ = B₁ w₄ := by
                simp [hop, uy.symm, hy.2.2.1, uc.symm, hc.2.2.1, hu_nw1.symm, dw₁₂, hu_nw2.symm, hu_nw3.symm, dw₂₃.symm, hu_nw4.symm, dw₂₄.symm]
              refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
              · refine (hcan2.trans (can_of_step_eng (hop_step huv (by simp [M2, u2]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [M2, hop, u2]
                by_cases xw : x = w₂; · subst x; simp [M2, hop, nw2_2, hy.2.2.1.symm, xu]
                by_cases x2 : U₂ x; · simp [M2, hop, x2, xu, xw]
                by_cases xy : x = y; · subst x; simp [M2, hop, hy.2.2.2.2.2.2.1, xu, xw, hE1_eq, hEM_eq, RC, uc.symm, hc.2.2.1, hER_eq]
                simp [M2, x2, xy, xw]
              · refine hcanR.less fun x => ?_
                by_cases xR : R x
                · have xu : x ≠ u := fun e => nuR (e ▸ xR)
                  have xw : x ≠ w₂ := (hsubR x xR).2.2.1
                  simp [MR, hop, xR, xu, xw]
                · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hh.2.1, hE1_eq, hh.1, hEM_eq]; omega
                  by_cases xw : x = w₃ ∨ x = w₄
                  · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hh.2.2.2.2.1, hh.2.2.2.2.2])
                  · simp [MR, xR, xc, xw]
          · by_cases uR : R u
            · have nuM : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 uR
              have uy : u ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ uR)
              have uc : u ≠ c := fun e => hc.2.2.2.2.2.2.2 (e ▸ uR)
              have hnv : ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ Mid v ∧ v ≠ y ∧ v ≠ w₁ ∧ v ≠ w₂ := by
                rcases exR u v uR huv with vR | hv | hv | hv
                · have hr0 := hsubR v vR
                  exact ⟨fun h => disj1R v h vR, fun h => disj2R v h vR, fun m => m.2.2.2.2.2.2.2.1 vR,
                    fun e => hy.2.2.2.2.2.2.2 (e ▸ vR), hr0.2.1, hr0.2.2.1⟩
                · subst v; exact ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, fun m => m.2.2.2.2.2.2.2.2.2 rfl, dyc.symm, hc.2.1, hc.2.2.1⟩
                · subst v; exact ⟨fun h => (hsub1 w₃ h).2.2.2.1 rfl, fun h => (hsub2 w₃ h).2.2.2.1 rfl, fun m => m.2.2.2.1 rfl,
                    hy.2.2.2.1.symm, dw₁₃.symm, dw₂₃.symm⟩
                · subst v; exact ⟨fun h => (hsub1 w₄ h).2.2.2.2 rfl, fun h => (hsub2 w₄ h).2.2.2.2 rfl, fun m => m.2.2.2.2.1 rfl,
                    hy.2.2.2.2.1.symm, dw₁₄.symm, dw₂₄.symm⟩
              have hE1_eq : E1 (hop B₁ u v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hnv.1] at hE1_s; omega
              have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg hnv.2.1] at hE2_s; omega
              have hEM_eq : EM (hop B₁ u v) = EM B₁ := by simp only [fM, if_neg nuM, if_neg hnv.2.2.1] at hEM_s; omega
              have hRC_le : RC (hop B₁ u v) ≤ RC B₁ := by
                rcases exR u v uR huv with vR | hv | hv | hv
                · have vc : v ≠ c := fun e => hc.2.2.2.2.2.2.2 (e ▸ vR)
                  have hbc : hop B₁ u v c = B₁ c := by simp [hop, uc.symm, vc.symm]
                  simp only [fR, if_pos uR, if_pos vR] at hER_s; dsimp only [RC]; omega
                · subst v
                  have hbc : hop B₁ u c c = B₁ c + 1 := by simp [hop, uc.symm]
                  simp only [fR, if_pos uR, if_neg hc.2.2.2.2.2.2.2] at hER_s; dsimp only [RC]; omega
                · subst v
                  have hbc : hop B₁ u w₃ c = B₁ c := by simp [hop, uc.symm, hc.2.2.2.1]
                  have nr : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
                  simp only [fR, if_pos uR, if_neg nr] at hER_s; dsimp only [RC]; omega
                · subst v
                  have hbc : hop B₁ u w₄ c = B₁ c := by simp [hop, uc.symm, hc.2.2.2.2.1]
                  have nr : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
                  simp only [fR, if_pos uR, if_neg nr] at hER_s; dsimp only [RC]; omega
              have hh : hop B₁ u v y = B₁ y ∧ hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v w₂ = B₁ w₂ := by
                simp [hop, uy.symm, hnv.2.2.2.1.symm, hu_nw1.symm, hnv.2.2.2.2.1.symm, hu_nw2.symm, hnv.2.2.2.2.2.symm]
              refine ⟨by dsimp only [Phi1]; omega, ?_, ?_⟩
              · refine hcan2.less fun x => ?_
                by_cases x2 : U₂ x
                · have xu : x ≠ u := fun e => u2 (e ▸ x2)
                  have xv : x ≠ v := fun e => hnv.2.1 (e ▸ x2)
                  simp [M2, hop, x2, xu, xv]
                · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hh.1, hE1_eq, hEM_eq]; omega
                  by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hh.2.2]
                  simp [M2, x2, xy, xw]
              · refine (hcanR.trans (can_of_step_eng (hop_step huv (by simp [MR, uR]; omega)))).less fun x => ?_
                by_cases xu : x = u; · subst x; simp [MR, hop, uR]
                by_cases xv : x = v
                · subst x
                  rcases exR u v uR huv with vR | hv | hv | hv
                  · simp [MR, hop, xu, vR]
                  · subst v; simp [MR, hop, xu, hc.2.2.2.2.2.2.2, hE1_eq, uy.symm, dyc, hE2_eq, hEM_eq]; omega
                  · subst v; have nr : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
                    simp [MR, hop, xu, nr, hc.2.2.2.1.symm]
                  · subst v; have nr : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
                    simp [MR, hop, xu, nr, hc.2.2.2.2.1.symm]
                · by_cases xR : R x; · simp [MR, hop, xu, xv, xR]
                  by_cases xc : x = c; · subst x; simp [MR, hop, xu, xv, hc.2.2.2.2.2.2.2, hE1_eq, uy.symm, hnv.2.2.2.1.symm, hE2_eq, hEM_eq]
                  by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xu, xv, xR, xc, xw]
                  simp [MR, xR, xc, xw]
            · by_cases uy : u = y
              · subst u
                have hex := exy v huv
                have nMy : ¬ Mid y := fun m => m.2.2.2.2.2.2.2.2.1 rfl
                have hvR : ¬ R v := fun vR => by
                  rcases exR v y vR (G.symm huv) with yR | e | e | e
                  · exact hy.2.2.2.2.2.2.2 yR
                  · exact dyc e
                  · exact hy.2.2.2.1 e
                  · exact hy.2.2.2.2.1 e
                have hER_eq : ER (hop B₁ y v) = ER B₁ := by simp only [fR, if_neg uR, if_neg hvR] at hER_s; omega
                have hby : hop B₁ y v y = B₁ y - 2 := by simp [hop]
                have hbw34 : hop B₁ y v w₃ = B₁ w₃ ∧ hop B₁ y v w₄ = B₁ w₄ := by
                  simp [hop, hy.2.2.2.1.symm, hex.2.1.symm, hy.2.2.2.2.1.symm, hex.2.2.symm]
                by_cases v1 : U₁ v
                · have hE1_le : E1 (hop B₁ y v) ≤ E1 B₁ + 1 := by simp only [f1, if_neg u1, if_pos v1] at hE1_s; omega
                  have hE2_eq : E2 (hop B₁ y v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg (disj12 v v1)] at hE2_s; omega
                  have hEM_eq : EM (hop B₁ y v) = EM B₁ := by
                    simp only [fM, if_neg nMy, if_neg (fun m : Mid v => m.2.2.2.2.2.1 v1)] at hEM_s; omega
                  have vc : v ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ v1)
                  have hbc : hop B₁ y v c = B₁ c := by simp [hop, dyc.symm, vc.symm]
                  have hbw12 : hop B₁ y v w₁ = B₁ w₁ ∧ hop B₁ y v w₂ = B₁ w₂ := by
                    simp [hop, hy.2.1.symm, (hsub1 v v1).2.1.symm, hy.2.2.1.symm, (hsub1 v v1).2.2.1.symm]
                  refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                  · refine hcan2.less fun x => ?_
                    by_cases x2 : U₂ x
                    · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ x2)
                      have xv : x ≠ v := fun e => disj12 v v1 (e ▸ x2)
                      simp [M2, hop, x2, xy, xv]
                    · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hEM_eq, RC, hbc, hER_eq]; omega
                      by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw12.2]
                      simp [M2, x2, xy, xw]
                  · refine hcanR.less fun x => ?_
                    by_cases xR : R x
                    · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                      have xv : x ≠ v := fun e => hvR (e ▸ xR)
                      simp [MR, hop, xR, xy, xv]
                    · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hby, hE2_eq, hEM_eq]; omega
                      by_cases xw : x = w₃ ∨ x = w₄
                      · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw34.1, hbw34.2])
                      · simp [MR, xR, xc, xw]
                · have hE1_eq : E1 (hop B₁ y v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg v1] at hE1_s; omega
                  by_cases v2 : U₂ v
                  · have hE2_le : E2 (hop B₁ y v) ≤ E2 B₁ + 1 := by simp only [f2, if_neg u2, if_pos v2] at hE2_s; omega
                    have hEM_eq : EM (hop B₁ y v) = EM B₁ := by
                      simp only [fM, if_neg nMy, if_neg (fun m : Mid v => m.2.2.2.2.2.2.1 v2)] at hEM_s; omega
                    have vc : v ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ v2)
                    have hbc : hop B₁ y v c = B₁ c := by simp [hop, dyc.symm, vc.symm]
                    have hbw12 : hop B₁ y v w₁ = B₁ w₁ ∧ hop B₁ y v w₂ = B₁ w₂ := by
                      simp [hop, hy.2.1.symm, (hsub2 v v2).2.1.symm, hy.2.2.1.symm, (hsub2 v v2).2.2.1.symm]
                    refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                    · refine (hcan2.trans (can_of_step_eng (hop_step huv (by simp [M2, hy.2.2.2.2.2.2.1]; omega)))).less fun x => ?_
                      by_cases xy : x = y; · subst x; simp [M2, hop, hy.2.2.2.2.2.2.1, hE1_eq, hEM_eq, RC, dyc.symm, vc.symm, hER_eq]; omega
                      by_cases xv : x = v; · subst x; simp [M2, hop, v2, xy]
                      by_cases x2 : U₂ x; · simp [M2, hop, x2, xy, xv]
                      by_cases xw : x = w₂; · subst x; simp [M2, hop, x2, xy, xv]
                      simp [M2, x2, xy, xw]
                    · refine hcanR.less fun x => ?_
                      by_cases xR : R x
                      · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                        have xv : x ≠ v := fun e => hvR (e ▸ xR)
                        simp [MR, hop, xR, xy, xv]
                      · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hEM_eq]; omega
                        by_cases xw : x = w₃ ∨ x = w₄
                        · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw34.1, hbw34.2])
                        · simp [MR, xR, xc, xw]
                  · have hE2_eq : E2 (hop B₁ y v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg v2] at hE2_s; omega
                    by_cases vw2 : v = w₂
                    · subst v
                      have hEM_eq : EM (hop B₁ y w₂) = EM B₁ := by
                        simp only [fM, if_neg nMy, if_neg (fun m : Mid w₂ => m.2.2.1 rfl)] at hEM_s; omega
                      have hbc : hop B₁ y w₂ c = B₁ c := by simp [hop, dyc.symm, hc.2.2.1]
                      have hbw1 : hop B₁ y w₂ w₁ = B₁ w₁ := by simp [hop, hy.2.1.symm, dw₁₂]
                      refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                      · refine (hcan2.trans (can_of_step_eng (hop_step huv (by simp [M2, hy.2.2.2.2.2.2.1]; omega)))).less fun x => ?_
                        by_cases xy : x = y; · subst x; simp [M2, hop, hy.2.2.2.2.2.2.1, hE1_eq, hEM_eq, RC, dyc.symm, hc.2.2.1, hER_eq]; omega
                        by_cases xw : x = w₂; · subst x; simp [M2, hop, v2, xy]
                        by_cases x2 : U₂ x; · simp [M2, hop, x2, xy, xw]
                        simp [M2, x2, xy, xw]
                      · refine hcanR.less fun x => ?_
                        by_cases xR : R x
                        · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                          have xw : x ≠ w₂ := (hsubR x xR).2.2.1
                          simp [MR, hop, xR, xy, xw]
                        · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hE2_eq, hEM_eq]; omega
                          by_cases xw : x = w₃ ∨ x = w₄
                          · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw34.1, hbw34.2])
                          · simp [MR, xR, xc, xw]
                    · have hbw2 : hop B₁ y v w₂ = B₁ w₂ := by simp [hop, hy.2.2.1.symm, Ne.symm vw2]
                      by_cases vw1 : v = w₁
                      · subst v
                        have hEM_eq : EM (hop B₁ y w₁) = EM B₁ := by
                          simp only [fM, if_neg nMy, if_neg (fun m : Mid w₁ => m.2.1 rfl)] at hEM_s; omega
                        have hbc : hop B₁ y w₁ c = B₁ c := by simp [hop, dyc.symm, hc.2.1]
                        have hbw1 : hop B₁ y w₁ w₁ = B₁ w₁ + 1 := by simp [hop, hy.2.1.symm]
                        refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                        · refine hcan2.less fun x => ?_
                          by_cases x2 : U₂ x
                          · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ x2)
                            have xw : x ≠ w₁ := (hsub2 x x2).2.1
                            simp [M2, hop, x2, xy, xw]
                          · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, hEM_eq, RC, hbc, hER_eq]
                            by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw2]
                            simp [M2, x2, xy, xw]
                        · refine hcanR.less fun x => ?_
                          by_cases xR : R x
                          · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                            have xw : x ≠ w₁ := (hsubR x xR).2.1
                            simp [MR, hop, xR, xy, xw]
                          · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hE2_eq, hEM_eq]; omega
                            by_cases xw : x = w₃ ∨ x = w₄
                            · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw34.1, hbw34.2])
                            · simp [MR, xR, xc, xw]
                      · have hbw1 : hop B₁ y v w₁ = B₁ w₁ := by simp [hop, hy.2.1.symm, Ne.symm vw1]
                        by_cases vc : v = c
                        · subst v
                          have hEM_eq : EM (hop B₁ y c) = EM B₁ := by
                            simp only [fM, if_neg nMy, if_neg (fun m : Mid c => m.2.2.2.2.2.2.2.2.2 rfl)] at hEM_s; omega
                          have hbc : hop B₁ y c c = B₁ c + 1 := by simp [hop, dyc.symm]
                          refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                          · refine hcan2.less fun x => ?_
                            by_cases x2 : U₂ x
                            · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ x2)
                              have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ x2)
                              simp [M2, hop, x2, xy, xc]
                            · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, hEM_eq, RC, hbc, hER_eq]; omega
                              by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw2]
                              simp [M2, x2, xy, xw]
                          · refine hcanR.less fun x => ?_
                            by_cases xR : R x
                            · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                              have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.2 (e ▸ xR)
                              simp [MR, hop, xR, xy, xc]
                            · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hE2_eq, hEM_eq]; omega
                              by_cases xw : x = w₃ ∨ x = w₄
                              · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw34.1, hbw34.2])
                              · simp [MR, xR, xc, xw]
                        · have hbc : hop B₁ y v c = B₁ c := by simp [hop, dyc.symm, Ne.symm vc]
                          have hEM_le : EM (hop B₁ y v) ≤ EM B₁ + 1 := by
                            have hfu : fM y (B₁ y) = 0 ∧ fM y (B₁ y - 2) = 0 := by simp [fM, nMy]
                            have hfv : fM v (B₁ v + 1) ≤ fM v (B₁ v) + 1 := by by_cases mv : Mid v <;> simp [fM, mv] <;> omega
                            omega
                          refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                          · refine hcan2.less fun x => ?_
                            by_cases x2 : U₂ x
                            · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ x2)
                              have xv : x ≠ v := fun e => v2 (e ▸ x2)
                              simp [M2, hop, x2, xy, xv]
                            · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, RC, hbc, hER_eq]; omega
                              by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw2]
                              simp [M2, x2, xy, xw]
                          · refine hcanR.less fun x => ?_
                            by_cases xR : R x
                            · have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ xR)
                              have xv : x ≠ v := fun e => hvR (e ▸ xR)
                              simp [MR, hop, xR, xy, xv]
                            · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hE2_eq]; omega
                              by_cases xw : x = w₃ ∨ x = w₄
                              · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw34.1, hbw34.2])
                              · simp [MR, xR, xc, xw]
              · -- `u ∈ {c} ∪ Mid`: `exMid` gives `v ∉ {r, w₁, w₂, w₃, w₄}`, and `v ∉ U₁ ∪ U₂`!
                have hex := exMid u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 u1 u2 uR uy huv
                have hv1 : ¬ U₁ v := fun v1 => by
                  rcases ex1 v u v1 (G.symm huv) with u1' | hu | hu
                  · exact u1 u1'
                  · exact uy hu
                  · exact hu_nw1 hu
                have hv2 : ¬ U₂ v := fun v2 => by
                  rcases ex2 v u v2 (G.symm huv) with u2' | hu | hu
                  · exact u2 u2'
                  · exact uy hu
                  · exact hu_nw2 hu
                have hE1_eq : E1 (hop B₁ u v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hv1] at hE1_s; omega
                have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg hv2] at hE2_s; omega
                have hbw : hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v w₂ = B₁ w₂ ∧ hop B₁ u v w₃ = B₁ w₃ ∧ hop B₁ u v w₄ = B₁ w₄ := by
                  simp [hop, hu_nw1.symm, hex.2.1.symm, hu_nw2.symm, hex.2.2.1.symm, hu_nw3.symm, hex.2.2.2.1.symm, hu_nw4.symm, hex.2.2.2.2.symm]
                by_cases uc : u = c
                · subst u
                  have nMc : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2.2 rfl
                  have hbc : hop B₁ c v c = B₁ c - 2 := by simp [hop]
                  by_cases vR : R v
                  · have hER_le : ER (hop B₁ c v) ≤ ER B₁ + 1 := by simp only [fR, if_neg uR, if_pos vR] at hER_s; omega
                    have hEM_eq : EM (hop B₁ c v) = EM B₁ := by
                      simp only [fM, if_neg nMc, if_neg (fun m : Mid v => m.2.2.2.2.2.2.2.1 vR)] at hEM_s; omega
                    have vy : v ≠ y := fun e => hy.2.2.2.2.2.2.2 (e ▸ vR)
                    have hby : hop B₁ c v y = B₁ y := by simp [hop, dyc, vy.symm]
                    refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                    · refine hcan2.less fun x => ?_
                      by_cases x2 : U₂ x
                      · have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ x2)
                        have xv : x ≠ v := fun e => hv2 (e ▸ x2)
                        simp [M2, hop, x2, xc, xv]
                      · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, hEM_eq, RC, hbc]; omega
                        by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw.2.1]
                        simp [M2, x2, xy, xw]
                    · refine (hcanR.trans (can_of_step_eng (hop_step huv (by simp [MR, uR]; omega)))).less fun x => ?_
                      by_cases xc : x = c; · subst x; simp [MR, hop, uR, hE1_eq, dyc, vy.symm, hE2_eq, hEM_eq]; omega
                      by_cases xv : x = v; · subst x; simp [MR, hop, vR, xc]
                      by_cases xR : R x; · simp [MR, hop, xR, xc, xv]
                      by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xR, xc, xw, xv]
                      simp [MR, xR, xc, xw]
                  · have hER_eq : ER (hop B₁ c v) = ER B₁ := by simp only [fR, if_neg uR, if_neg vR] at hER_s; omega
                    by_cases vy : v = y
                    · subst v
                      have hEM_eq : EM (hop B₁ c y) = EM B₁ := by
                        simp only [fM, if_neg nMc, if_neg (fun m : Mid y => m.2.2.2.2.2.2.2.2.1 rfl)] at hEM_s; omega
                      have hby : hop B₁ c y y = B₁ y + 1 := by simp [hop, dyc]
                      refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                      · refine hcan2.less fun x => ?_
                        by_cases x2 : U₂ x
                        · have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ x2)
                          have xy : x ≠ y := fun e => hy.2.2.2.2.2.2.1 (e ▸ x2)
                          simp [M2, hop, x2, xc, xy]
                        · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, hEM_eq, RC, hbc, hER_eq]; omega
                          by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw.2.1]
                          simp [M2, x2, xy, xw]
                      · refine hcanR.less fun x => ?_
                        by_cases xR : R x
                        · have xc : x ≠ c := fun e => uR (e ▸ xR)
                          have xy : x ≠ y := fun e => vR (e ▸ xR)
                          simp [MR, hop, xR, xc, xy]
                        · by_cases xc : x = c; · subst x; simp [MR, uR, hbc, hE1_eq, hby, hE2_eq, hEM_eq]; omega
                          by_cases xw : x = w₃ ∨ x = w₄
                          · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw.2.2.1, hbw.2.2.2])
                          · simp [MR, xR, xc, xw]
                    · have hby : hop B₁ c v y = B₁ y := by simp [hop, dyc, Ne.symm vy]
                      have hEM_le : EM (hop B₁ c v) ≤ EM B₁ + 1 := by
                        have hfu : fM c (B₁ c) = 0 ∧ fM c (B₁ c - 2) = 0 := by simp [fM, nMc]
                        have hfv : fM v (B₁ v + 1) ≤ fM v (B₁ v) + 1 := by by_cases mv : Mid v <;> simp [fM, mv] <;> omega
                        omega
                      refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                      · refine hcan2.less fun x => ?_
                        by_cases x2 : U₂ x
                        · have xc : x ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ x2)
                          have xv : x ≠ v := fun e => hv2 (e ▸ x2)
                          simp [M2, hop, x2, xc, xv]
                        · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, RC, hbc, hER_eq]; omega
                          by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw.2.1]
                          simp [M2, x2, xy, xw]
                      · refine hcanR.less fun x => ?_
                        by_cases xR : R x
                        · have xc : x ≠ c := fun e => uR (e ▸ xR)
                          have xv : x ≠ v := fun e => vR (e ▸ xR)
                          simp [MR, hop, xR, xc, xv]
                        · by_cases xc : x = c; · subst x; simp [MR, uR, hbc, hE1_eq, hby, hE2_eq]; omega
                          by_cases xw : x = w₃ ∨ x = w₄
                          · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw.2.2.1, hbw.2.2.2])
                          · simp [MR, xR, xc, xw]
                · -- `u ∈ Mid`: `v ∉ R` too (`exR`!)!
                  have mu : Mid u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, u1, u2, uR, uy, uc⟩
                  have hvR : ¬ R v := fun vR => by
                    rcases exR v u vR (G.symm huv) with uR' | hu | hu | hu
                    · exact uR uR'
                    · exact uc hu
                    · exact hu_nw3 hu
                    · exact hu_nw4 hu
                  have hER_eq : ER (hop B₁ u v) = ER B₁ := by simp only [fR, if_neg uR, if_neg hvR] at hER_s; omega
                  by_cases vy : v = y
                  · subst v
                    have hEM_d : EM (hop B₁ u y) + 1 ≤ EM B₁ := by
                      simp only [fM, if_pos mu, if_neg (fun m : Mid y => m.2.2.2.2.2.2.2.2.1 rfl)] at hEM_s; omega
                    have hby : hop B₁ u y y = B₁ y + 1 := by simp [hop, Ne.symm uy]
                    have hbc : hop B₁ u y c = B₁ c := by simp [hop, Ne.symm uc, dyc.symm]
                    refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                    · refine hcan2.less fun x => ?_
                      by_cases x2 : U₂ x
                      · have xu : x ≠ u := fun e => u2 (e ▸ x2)
                        have xy : x ≠ y := fun e => hv2 (e ▸ x2)
                        simp [M2, hop, x2, xu, xy]
                      · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, RC, hbc, hER_eq]; omega
                        by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw.2.1]
                        simp [M2, x2, xy, xw]
                    · refine hcanR.less fun x => ?_
                      by_cases xR : R x
                      · have xu : x ≠ u := fun e => uR (e ▸ xR)
                        have xy : x ≠ y := fun e => hvR (e ▸ xR)
                        simp [MR, hop, xR, xu, xy]
                      · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hE2_eq]; omega
                        by_cases xw : x = w₃ ∨ x = w₄
                        · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw.2.2.1, hbw.2.2.2])
                        · simp [MR, xR, xc, xw]
                  · have hby : hop B₁ u v y = B₁ y := by simp [hop, Ne.symm uy, Ne.symm vy]
                    by_cases vc : v = c
                    · subst v
                      have hEM_d : EM (hop B₁ u c) + 1 ≤ EM B₁ := by
                        simp only [fM, if_pos mu, if_neg (fun m : Mid c => m.2.2.2.2.2.2.2.2.2 rfl)] at hEM_s; omega
                      have hbc : hop B₁ u c c = B₁ c + 1 := by simp [hop, Ne.symm uc]
                      refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                      · refine hcan2.less fun x => ?_
                        by_cases x2 : U₂ x
                        · have xu : x ≠ u := fun e => u2 (e ▸ x2)
                          have xc : x ≠ c := fun e => hv2 (e ▸ x2)
                          simp [M2, hop, x2, xu, xc]
                        · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, RC, hbc, hER_eq]; omega
                          by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw.2.1]
                          simp [M2, x2, xy, xw]
                      · refine hcanR.less fun x => ?_
                        by_cases xR : R x
                        · have xu : x ≠ u := fun e => uR (e ▸ xR)
                          have xc : x ≠ c := fun e => hvR (e ▸ xR)
                          simp [MR, hop, xR, xu, xc]
                        · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hE2_eq]; omega
                          by_cases xw : x = w₃ ∨ x = w₄
                          · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw.2.2.1, hbw.2.2.2])
                          · simp [MR, xR, xc, xw]
                    · have hbc : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
                      have hEM_le : EM (hop B₁ u v) ≤ EM B₁ := by
                        have hfu : fM u (B₁ u - 2) + 1 ≤ fM u (B₁ u) := by simp [fM, mu]; omega
                        have hfv : fM v (B₁ v + 1) ≤ fM v (B₁ v) + 1 := by by_cases mv : Mid v <;> simp [fM, mv] <;> omega
                        omega
                      refine ⟨by dsimp only [Phi1, RC]; omega, ?_, ?_⟩
                      · refine hcan2.less fun x => ?_
                        by_cases x2 : U₂ x
                        · have xu : x ≠ u := fun e => u2 (e ▸ x2)
                          have xv : x ≠ v := fun e => hv2 (e ▸ x2)
                          simp [M2, hop, x2, xu, xv]
                        · by_cases xy : x = y; · subst x; simp [M2, hy.2.2.2.2.2.2.1, hby, hE1_eq, RC, hbc, hER_eq]; omega
                          by_cases xw : x = w₂; · subst x; simp [M2, x2, xy, hbw.2.1]
                          simp [M2, x2, xy, xw]
                      · refine hcanR.less fun x => ?_
                        by_cases xR : R x
                        · have xu : x ≠ u := fun e => uR (e ▸ xR)
                          have xv : x ≠ v := fun e => hvR (e ▸ xR)
                          simp [MR, hop, xR, xu, xv]
                        · by_cases xc : x = c; · subst x; simp [MR, hc.2.2.2.2.2.2.2, hbc, hE1_eq, hby, hE2_eq]; omega
                          by_cases xw : x = w₃ ∨ x = w₄
                          · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hbw.2.2.1, hbw.2.2.2])
                          · simp [MR, xR, xc, xw]
      have hPhi1' : Phi1 (hop B₁ u v) ≤ 3 := Nat.le_trans hstep.1 hPhi1
      have hbw1' : hop B₁ u v w₁ ≤ 1 := by dsimp only [Phi1] at hPhi1'; omega
      have hbw2' : hop B₁ u v w₂ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno2 (Can.deliver.1 (hstep.2.1.less fun x => ?_))
        by_cases xw : x = w₂
        · subst x
          have nu : ¬ U₂ w₂ := fun h => (hsub2 w₂ h).2.2.1 rfl
          simp [M2, single, nu, hy.2.2.1.symm]; omega
        · simp [single, xw]
      have hbw3' : hop B₁ u v w₃ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno3 (Can.deliver.1 (hstep.2.2.less fun x => ?_))
        by_cases xw : x = w₃
        · subst x
          have nr : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
          simp [MR, single, nr, hc.2.2.2.1.symm]; omega
        · simp [single, xw]
      have hbw4' : hop B₁ u v w₄ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno4 (Can.deliver.1 (hstep.2.2.less fun x => ?_))
        by_cases xw : x = w₄
        · subst x
          have nr : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
          simp [MR, single, nr, hc.2.2.2.2.1.symm]; omega
        · simp [single, xw]
      exact ⟨hbr', hbw1', hbw2', hbw3', hbw4', hPhi1', hstep.2.1, hstep.2.2⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1
  omega

end Seven
#print axioms Seven.L8_two_cut_contradiction
#print axioms Seven.c_eq_h3_three_cuts_contradiction
#print axioms Seven.single_cut_c_contradiction
#print axioms Seven.shared_cut_y_contradiction
