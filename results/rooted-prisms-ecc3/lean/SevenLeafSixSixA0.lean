import SevenLeafSixEngines

/-! # Shape `6A` (`FFHH`) — Part 0: Two Small Corner Engines, `FFHH` Basics, Disconnected `O`, and `GoodCut6A`

    Contains:
    1. `L6_singleton_c_contradiction`: 6-zero `Phi ≤ 7` engine for the `M = {c}` corner of Subcase A.
    2. `Z8_q1_h2_h3_contradiction`: 8-zero `Psi ≤ 3, Th₁ ≤ 3, MR` engine for `c = h₃`, `U₁ ~ w₂`.
    3. `structure FFHH`, `swap12`, `swap34`, `full_two_pairs`, `K_joined_win`, `two_full_win_rest`,
       `win_K_plus_w1`.
    4. Disconnected `O`: `not_joined_12` and `not_both_34`.
    5. Connected `O` (`h₁, h₂, h₃, h₄ ∈ K`): `GoodCut6A`, `goodCut6A_or_win`, `shrink`, `exists_maximal`. -/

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

private theorem total_zero_6a0 (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

private theorem total_ones_6a0 : total G.verts (fun _ => 1) = G.order := by
  unfold Graph.order
  induction G.verts with
  | nil => rfl
  | cons x xs ih => simp [total, ih]; omega

private theorem half_four_6a0 {P : Board V} (h4 : mass G P = 4) (hev : ∀ v, P v % 2 = 0) :
    mass G (fun v => P v / 2) = 2 := by
  have h2 : total G.verts (fun v => P v / 2 + P v / 2) = mass G P :=
    total_congr fun v _ => by have := hev v; omega
  rw [total_add] at h2; unfold mass; omega

private theorem can_of_step_6a0 {A B : Board V} (h : Step G A B) : Can G A B :=
  ⟨B, reach_step h, fun _ => Nat.le_refl _⟩

private theorem step_eq_hop_6a0 {B₁ B₂ : Board V} (hst : Step G B₁ B₂) :
    ∃ u v, G.adj u v ∧ 2 ≤ B₁ u ∧ B₂ = hop B₁ u v := by
  obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
  refine ⟨u, v, huv, hu2, funext fun x => ?_⟩
  by_cases xu : x = u
  · subst x; simp [hop]; omega
  · by_cases xv : x = v
    · subst x; simp [hop, xu, hbv]
    · simp [hop, xu, xv, hrest x xu xv]

private theorem total_step_one_6a0 : ∀ (xs : List V) (f g : V → Nat) {u : V},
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
      have ih := total_step_one_6a0 xs f g nd.2 hu' (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      omega

private theorem total_step_two_6a0 : ∀ (xs : List V) (f g : V → Nat) {u v : V},
    xs.Nodup → u ∈ xs → v ∈ xs → u ≠ v → (∀ x, x ∈ xs → x ≠ u → x ≠ v → f x = g x) →
    total xs f + g u + g v = total xs g + f u + f v
  | [], _, _, _, _, _, hu, _, _, _ => by cases hu
  | x :: xs, f, g, u, v, nd, hu, hv, uv, hfg => by
    rw [List.nodup_cons] at nd
    simp only [total]
    by_cases xu : x = u
    · subst xu
      have hv' : v ∈ xs := by rcases List.mem_cons.mp hv with e | h; exact absurd e.symm uv; exact h
      have ih := total_step_one_6a0 xs f g nd.2 hv' fun y hy yv =>
        hfg y (List.mem_cons_of_mem _ hy) (fun e => nd.1 (e ▸ hy)) yv
      omega
    · by_cases xv : x = v
      · subst xv
        have hu' : u ∈ xs := by rcases List.mem_cons.mp hu with e | h; exact absurd e uv; exact h
        have ih := total_step_one_6a0 xs f g nd.2 hu' fun y hy yu =>
          hfg y (List.mem_cons_of_mem _ hy) yu (fun e => nd.1 (e ▸ hy))
        omega
      · have hu' : u ∈ xs := by rcases List.mem_cons.mp hu with rfl | h; exact absurd rfl xu; exact h
        have hv' : v ∈ xs := by rcases List.mem_cons.mp hv with rfl | h; exact absurd rfl xv; exact h
        have hx : f x = g x := hfg x (List.mem_cons_self ..) xu xv
        have ih := total_step_two_6a0 xs f g nd.2 hu' hv' uv (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
        omega

private theorem total_hop_6a0 (B : Board V) {u v : V} (uv : u ≠ v) (f : V → Nat → Nat) :
    total G.verts (fun x => f x (hop B u v x)) + f u (B u) + f v (B v) =
    total G.verts (fun x => f x (B x)) + f u (B u - 2) + f v (B v + 1) := by
  have h := total_step_two_6a0 G.verts (fun x => f x (hop B u v x)) (fun x => f x (B x))
    G.nodup (G.complete u) (G.complete v) uv (fun x _ xu xv => by simp [hop, xu, xv])
  have hu : hop B u v u = B u - 2 := by simp [hop]
  have hv : hop B u v v = B v + 1 := by simp [hop, uv.symm]
  rw [hu, hv] at h; exact h

theorem sites_eq_one_6a (x : V) : sites G (fun v => v = x) = 1 := by
  classical
  unfold sites
  exact (total_congr fun v _ => by by_cases e : v = x <;> simp [e]).trans (total_ite_eq G.nodup (G.complete x) 1)

theorem two_mul_single_6a (a b : V) : 2 * single a 1 b = single a 2 b := by
  by_cases e : b = a <;> simp [single, e]

/-! ## Section 1: Two Small Corner Potential Engines (`L6_singleton_c`, `Z8_q1_h2_h3`) -/

/-- **Corner Engine A (`L6_singleton_c_contradiction`):**
    6-zero `L` (`r, w₁, w₂, w₃, w₄, s₁`) with `L = onSet (V \ Zero) ⊞ P₃₄ ⊞ single c 2` (`L c = 3`, `L s₂ = 1`),
    when `N(c) ⊆ R ∪ {s₁, s₂}` and `R ⊞ P₃₄ ⊞ single c 3` fails `w₃ (2), w₄ (2)`. -/
theorem L6_singleton_c_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ c s₁ s₂ : V} {R : V → Prop} {P₃₄ : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r)
    (dcs1 : c ≠ s₁) (dcs2 : c ≠ s₂) (ds12 : s₁ ≠ s₂)
    (hsubR : ∀ v, R v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hc : c ≠ r ∧ c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ w₃ ∧ c ≠ w₄ ∧ ¬ R c)
    (hs1 : s₁ ≠ r ∧ s₁ ≠ w₁ ∧ s₁ ≠ w₂ ∧ s₁ ≠ w₃ ∧ s₁ ≠ w₄ ∧ ¬ R s₁)
    (hs2 : s₂ ≠ r ∧ s₂ ≠ w₁ ∧ s₂ ≠ w₂ ∧ s₂ ≠ w₃ ∧ s₂ ≠ w₄ ∧ ¬ R s₂)
    (exR : ∀ u v, R u → G.adj u v → R v ∨ v = c ∨ v = w₃ ∨ v = w₄)
    (exc : ∀ v, G.adj c v → R v ∨ v = s₁ ∨ v = s₂)
    (exT : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ → ¬ R u → u ≠ c → G.adj u v →
      v ≠ r ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hP3_supp : ∀ v, 1 ≤ P₃₄ v → R v) (hP3_four : mass G P₃₄ = 4) (hP3_ev : ∀ v, P₃₄ v % 2 = 0)
    (hno3 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 3) w₃ 2)
    (hno4 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 3) w₄ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = s₁
  let T : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ R v ∧ v ≠ c ∧ v ≠ s₁ ∧ v ≠ s₂
  let L : Board V := fun v => (if Zero v then 0 else 1) + P₃₄ v + single c 2 v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 6 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = s₁ then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hs1.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hs1.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hs1.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hs1.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hs1.2.2.2.2.1.symm]
          by_cases e5 : v = s₁; · subst v; simp [Zero, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1]
          simp [Zero, e0, e1, e2, e3, e4, e5]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6a0
    unfold mass at hP3_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₃₄ v + single c 2 v) = G.order
    rw [total_add, total_add]
    have mc : total G.verts (single c 2) = 2 := mass_single (G := G) c 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let fR : V → Nat → Nat := fun x n => if R x then n / 2 else 0
  let fT : V → Nat → Nat := fun x n => if T x then 4 * (n - 1) else 0
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let ET : Board V → Nat := fun B => total G.verts (fun x => fT x (B x))
  let Phi_out : Board V → Nat := fun B => 2 * (B s₁ + B s₂) + ET B
  let E12 : Board V → Nat := fun B => Phi_out B + ER B + B c + 4 * (B w₁ + B w₂)
  let MR : Board V → Board V := fun B x =>
    if R x then B x else if x = c then B c + (Phi_out B - 2) / 2 else if x = w₃ ∨ x = w₄ then B x else 0
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ + B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧ E12 B ≤ 7 ∧
      Can G (onSet R ⊞ P₃₄ ⊞ single c 3) (MR B) := by
    intro B hr
    induction hr with
    | refl =>
      have hnzR : ∀ x, R x → ¬ Zero x := fun x rx hz => by
        have h := hsubR x rx
        rcases hz with e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hs1.2.2.2.2.2 (e ▸ rx)
      have hnz_c : ¬ Zero c := fun hz => by
        rcases hz with e | e | e | e | e | e
        · exact hc.1 e
        · exact hc.2.1 e
        · exact hc.2.2.1 e
        · exact hc.2.2.2.1 e
        · exact hc.2.2.2.2.1 e
        · exact dcs1 e
      have hnz_s2 : ¬ Zero s₂ := fun hz => by
        rcases hz with e | e | e | e | e | e
        · exact hs2.1 e
        · exact hs2.2.1 e
        · exact hs2.2.2.1 e
        · exact hs2.2.2.2.1 e
        · exact hs2.2.2.2.2.1 e
        · exact ds12.symm e
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have hp3 : P₃₄ z = 0 := Classical.byContradiction fun hn => hnzR z (hP3_supp z (by omega)) hz
        have nc : z ≠ c := fun e => hnz_c (e ▸ hz)
        simp [L, hz, hp3, single, nc]
      have hER0 : ER L = 2 := by
        have h1 : total G.verts (fun x => fR x (L x)) = total G.verts (fun x => P₃₄ x / 2) :=
          total_congr fun x _ => by
            by_cases rx : R x
            · have xc : x ≠ c := fun e => hc.2.2.2.2.2 (e ▸ rx)
              have ev := hP3_ev x
              simp only [fR, if_pos rx, L, if_neg (hnzR x rx), single, if_neg xc, Nat.add_zero]; omega
            · have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => rx (hP3_supp x (by omega))
              simp [fR, rx, hp3]
        exact h1.trans (half_four_6a0 hP3_four hP3_ev)
      have hET0 : ET L = 0 := by
        have h1 : total G.verts (fun x => fT x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases tx : T x
            · have nz : ¬ Zero x := fun hz => by
                rcases hz with e | e | e | e | e | e
                · exact tx.1 e
                · exact tx.2.1 e
                · exact tx.2.2.1 e
                · exact tx.2.2.2.1 e
                · exact tx.2.2.2.2.1 e
                · exact tx.2.2.2.2.2.2.2.1 e
              have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => tx.2.2.2.2.2.1 (hP3_supp x (by omega))
              simp [fT, tx, L, nz, hp3, single, tx.2.2.2.2.2.2.1]
            · simp [fT, tx]
        exact h1.trans (total_zero_6a0 G.verts)
      have hLc : L c = 3 := by
        have hp3 : P₃₄ c = 0 := Classical.byContradiction fun hn => hc.2.2.2.2.2 (hP3_supp c (by omega))
        simp [L, hnz_c, hp3, single]
      have hLs2 : L s₂ = 1 := by
        have hp3 : P₃₄ s₂ = 0 := Classical.byContradiction fun hn => hs2.2.2.2.2.2 (hP3_supp s₂ (by omega))
        simp [L, hnz_s2, hp3, single, dcs2.symm]
      have hLr := hLz r (.inl rfl)
      have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl)))
      have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLw4 := hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))
      have hLs1 := hLz s₁ (.inr (.inr (.inr (.inr (.inr rfl)))))
      have hPhi0 : Phi_out L = 2 := by dsimp only [Phi_out]; omega
      refine ⟨hLr, by omega, by omega, by omega, by dsimp only [E12]; omega, ?_⟩
      refine (Can.refl _).less fun x => ?_
      by_cases rx : R x
      · have xc : x ≠ c := fun e => hc.2.2.2.2.2 (e ▸ rx)
        simp [MR, L, hnzR x rx, rx, onSet, addBoard, single, xc]
      · by_cases xc : x = c; · subst x; simp [MR, rx, hLc, hPhi0, addBoard, onSet, single]
        by_cases xw : x = w₃ ∨ x = w₄
        · rcases xw with e | e <;> (subst x; simp [MR, rx, xc, hLw3, hLw4])
        · simp [MR, rx, xc, xw]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hbr, hbw12, hbw3, hbw4, hE12, hcanR⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6a0 hst
      have uv : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hu_nr : u ≠ r := fun e => by subst u; omega
      have hu_nw1 : u ≠ w₁ := fun e => by subst u; omega
      have hu_nw2 : u ≠ w₂ := fun e => by subst u; omega
      have hu_nw3 : u ≠ w₃ := fun e => by subst u; omega
      have hu_nw4 : u ≠ w₄ := fun e => by subst u; omega
      have hbr' : hop B₁ u v r = 0 := by
        have vr : v ≠ r := by
          intro e; subst v
          by_cases ru : R u
          · rcases exR u r ru huv with rr | rc | rw3 | rw4
            · exact (hsubR r rr).1 rfl
            · exact hc.1 rc.symm
            · exact wr₃ rw3.symm
            · exact wr₄ rw4.symm
          · by_cases uc : u = c
            · rcases exc r (uc ▸ huv) with rr | rs1 | rs2
              · exact (hsubR r rr).1 rfl
              · exact hs1.1 rs1.symm
              · exact hs2.1 rs2.symm
            · exact (exT u r hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 ru uc huv).1 rfl
        simp [hop, hu_nr.symm, vr.symm, hbr]
      let wP : V → Nat → Nat := fun x n =>
        if x = s₁ ∨ x = s₂ then 2 * n else if T x then 4 * (n - 1) else 0
      have hP_step : Phi_out (hop B₁ u v) + wP u (B₁ u) + wP v (B₁ v) =
          Phi_out B₁ + wP u (B₁ u - 2) + wP v (B₁ v + 1) := by
        have h1 : ∀ B : Board V, total G.verts (fun x => wP x (B x)) = Phi_out B := fun B => by
          have hcon : total G.verts (fun x => wP x (B x)) =
              total G.verts (fun x => (if x = s₁ then 2 * B s₁ else 0) + (if x = s₂ then 2 * B s₂ else 0) + fT x (B x)) :=
            total_congr fun x _ => by
              by_cases xs1 : x = s₁
              · subst x; have nt : ¬ T s₁ := fun t => t.2.2.2.2.2.2.2.1 rfl
                simp [wP, fT, ds12, nt]
              · by_cases xs2 : x = s₂
                · subst x; have nt : ¬ T s₂ := fun t => t.2.2.2.2.2.2.2.2 rfl
                  simp [wP, fT, xs1, nt]
                · simp [wP, fT, xs1, xs2]
          refine hcon.trans ?_
          simp only [total_add, total_ite_eq G.nodup (G.complete _), Phi_out, ET]; omega
        have htot := total_hop_6a0 (G := G) B₁ uv wP
        rw [h1 (hop B₁ u v), h1 B₁] at htot; exact htot
      let wQ : V → Nat → Nat := fun x n =>
        if R x then n / 2 else if x = c then n else if x = w₁ ∨ x = w₂ then 4 * n else 0
      have hQ_step : (ER (hop B₁ u v) + hop B₁ u v c + 4 * (hop B₁ u v w₁ + hop B₁ u v w₂)) + wQ u (B₁ u) + wQ v (B₁ v) =
          (ER B₁ + B₁ c + 4 * (B₁ w₁ + B₁ w₂)) + wQ u (B₁ u - 2) + wQ v (B₁ v + 1) := by
        have h1 : ∀ B : Board V, total G.verts (fun x => wQ x (B x)) = ER B + B c + 4 * (B w₁ + B w₂) := fun B => by
          have hcon : total G.verts (fun x => wQ x (B x)) =
              total G.verts (fun x => fR x (B x) + (if x = c then B c else 0) +
                (if x = w₁ then 4 * B w₁ else 0) + (if x = w₂ then 4 * B w₂ else 0)) :=
            total_congr fun x _ => by
              by_cases rx : R x
              · have hr0 := hsubR x rx
                have xc : x ≠ c := fun e => hc.2.2.2.2.2 (e ▸ rx)
                simp [wQ, fR, rx, xc, hr0.2.1, hr0.2.2.1]
              · by_cases xc : x = c; · subst x; simp [wQ, fR, rx, hc.2.1, hc.2.2.1]
                by_cases xw1 : x = w₁; · subst x; simp [wQ, fR, rx, xc, dw₁₂]
                by_cases xw2 : x = w₂; · subst x; simp [wQ, fR, rx, xc, xw1]
                simp [wQ, fR, rx, xc, xw1, xw2]
          refine hcon.trans ?_
          simp only [total_add, total_ite_eq G.nodup (G.complete _), ER]; omega
        have htot := total_hop_6a0 (G := G) B₁ uv wQ
        rw [h1 (hop B₁ u v), h1 B₁] at htot; exact htot
      have hPhi_E : E12 (hop B₁ u v) ≤ E12 B₁ ∧
          ((¬ R u ∧ u ≠ c) → (v = c → B₁ c + 1 + (Phi_out (hop B₁ u v) - 2) / 2 ≤ B₁ c + (Phi_out B₁ - 2) / 2) ∧
            (v ≠ c → ¬ R v → Phi_out (hop B₁ u v) ≤ Phi_out B₁)) ∧
          (u = c → ¬ R v → (B₁ c - 2) + (Phi_out (hop B₁ u v) - 2) / 2 ≤ B₁ c + (Phi_out B₁ - 2) / 2) ∧
          (R u → Phi_out (hop B₁ u v) = Phi_out B₁) := by
        by_cases ru : R u
        · have nu_s : ¬ (u = s₁ ∨ u = s₂) := fun h => h.elim (fun e => hs1.2.2.2.2.2 (e ▸ ru)) (fun e => hs2.2.2.2.2.2 (e ▸ ru))
          have ntu : ¬ T u := fun t => t.2.2.2.2.2.1 ru
          have hPu : wP u (B₁ u) = 0 ∧ wP u (B₁ u - 2) = 0 := by simp [wP, nu_s, ntu]
          have hQu : wQ u (B₁ u - 2) + 1 = wQ u (B₁ u) := by simp [wQ, ru]; omega
          have hPv : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by
            rcases exR u v ru huv with rv | hv | hv | hv
            · have n1 : ¬ (v = s₁ ∨ v = s₂) := fun h => h.elim (fun e => hs1.2.2.2.2.2 (e ▸ rv)) (fun e => hs2.2.2.2.2.2 (e ▸ rv))
              have n2 : ¬ T v := fun t => t.2.2.2.2.2.1 rv
              simp [wP, n1, n2]
            · subst v; have n1 : ¬ (c = s₁ ∨ c = s₂) := fun h => h.elim dcs1 dcs2
              have n2 : ¬ T c := fun t => t.2.2.2.2.2.2.1 rfl
              simp [wP, n1, n2]
            · subst v; have n1 : ¬ (w₃ = s₁ ∨ w₃ = s₂) := fun h => h.elim hs1.2.2.2.1.symm hs2.2.2.2.1.symm
              have n2 : ¬ T w₃ := fun t => t.2.2.2.1 rfl
              simp [wP, n1, n2]
            · subst v; have n1 : ¬ (w₄ = s₁ ∨ w₄ = s₂) := fun h => h.elim hs1.2.2.2.2.1.symm hs2.2.2.2.2.1.symm
              have n2 : ¬ T w₄ := fun t => t.2.2.2.2.1 rfl
              simp [wP, n1, n2]
          have hQv : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 1 := by
            rcases exR u v ru huv with rv | hv | hv | hv
            · simp [wQ, rv]; omega
            · subst v; simp [wQ, hc.2.2.2.2.2]
            · subst v; have nr : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
              simp [wQ, nr, hc.2.2.2.1.symm, dw₁₃.symm, dw₂₃.symm]
            · subst v; have nr : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
              simp [wQ, nr, hc.2.2.2.2.1.symm, dw₁₄.symm, dw₂₄.symm]
          refine ⟨by dsimp only [E12]; omega, fun h => absurd ru h.1, fun e => absurd (e ▸ ru) hc.2.2.2.2.2,
            fun _ => by omega⟩
        · by_cases uc : u = c
          · subst u
            have hPu : wP c (B₁ c) = 0 ∧ wP c (B₁ c - 2) = 0 := by
              have n1 : ¬ (c = s₁ ∨ c = s₂) := fun h => h.elim dcs1 dcs2
              have n2 : ¬ T c := fun t => t.2.2.2.2.2.2.1 rfl
              simp [wP, n1, n2]
            have hQu : wQ c (B₁ c - 2) + 2 = wQ c (B₁ c) := by simp [wQ, ru]; omega
            rcases exc v huv with rv | hv | hv
            · have hPv : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by
                have n1 : ¬ (v = s₁ ∨ v = s₂) := fun h => h.elim (fun e => hs1.2.2.2.2.2 (e ▸ rv)) (fun e => hs2.2.2.2.2.2 (e ▸ rv))
                have n2 : ¬ T v := fun t => t.2.2.2.2.2.1 rv
                simp [wP, n1, n2]
              have hQv : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 1 := by simp [wQ, rv]; omega
              refine ⟨by dsimp only [E12]; omega, fun h => absurd rfl h.2, fun _ h => absurd rv h, fun h => absurd h ru⟩
            · subst v
              have hPv : wP s₁ (B₁ s₁ + 1) = wP s₁ (B₁ s₁) + 2 := by simp [wP]; omega
              have hQv : wQ s₁ (B₁ s₁ + 1) = wQ s₁ (B₁ s₁) := by simp [wQ, hs1.2.2.2.2.2, dcs1.symm, hs1.2.1, hs1.2.2.1]
              refine ⟨by dsimp only [E12]; omega, fun h => absurd rfl h.2, fun _ _ => by omega, fun h => absurd h ru⟩
            · subst v
              have hPv : wP s₂ (B₁ s₂ + 1) = wP s₂ (B₁ s₂) + 2 := by simp [wP]; omega
              have hQv : wQ s₂ (B₁ s₂ + 1) = wQ s₂ (B₁ s₂) := by simp [wQ, hs2.2.2.2.2.2, dcs2.symm, hs2.2.1, hs2.2.2.1]
              refine ⟨by dsimp only [E12]; omega, fun h => absurd rfl h.2, fun _ _ => by omega, fun h => absurd h ru⟩
          · -- `u ∈ {s₁, s₂} ∪ T`! `wP u` drops by `≥ 4`, AND `Phi_out B₁ ≥ wP u (B₁ u) ≥ 4`!
            have hPu_ge : 4 ≤ wP u (B₁ u) ∧ wP u (B₁ u - 2) + 4 ≤ wP u (B₁ u) := by
              by_cases us : u = s₁ ∨ u = s₂
              · simp [wP, us]; omega
              · have tu : T u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, ru, uc,
                  fun e => us (.inl e), fun e => us (.inr e)⟩
                simp [wP, us, tu]; omega
            have hPhi_ge4 : 4 ≤ Phi_out B₁ := by
              by_cases us1 : u = s₁
              · subst u; dsimp only [Phi_out]; omega
              · by_cases us2 : u = s₂
                · subst u; dsimp only [Phi_out]; omega
                · have tu : T u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, ru, uc, us1, us2⟩
                  have hle := le_total_of_mem (f := fun x => fT x (B₁ x)) (G.complete u)
                  have hfu : fT u (B₁ u) = 4 * (B₁ u - 1) := by simp [fT, tu]
                  rw [hfu] at hle; dsimp only [Phi_out, ET]; omega
            have hQu : wQ u (B₁ u) = 0 ∧ wQ u (B₁ u - 2) = 0 := by simp [wQ, ru, uc, hu_nw1, hu_nw2]
            have nrv : ¬ R v := fun rv => by
              rcases exR v u rv (G.symm huv) with ru' | hu | hu | hu
              · exact ru ru'
              · exact uc hu
              · exact hu_nw3 hu
              · exact hu_nw4 hu
            have hPv : wP v (B₁ v + 1) ≤ wP v (B₁ v) + 4 := by
              by_cases vs : v = s₁ ∨ v = s₂; · simp [wP, vs]; omega
              by_cases tv : T v; · simp [wP, vs, tv]; omega
              simp [wP, vs, tv]
            have hQv : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 4 := by
              by_cases vc : v = c; · subst v; simp [wQ, nrv]
              by_cases vw : v = w₁ ∨ v = w₂; · simp [wQ, nrv, vc, vw]; omega
              simp [wQ, nrv, vc, vw]
            have hPv_c : v = c → wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := fun e => by
              subst v
              have n1 : ¬ (c = s₁ ∨ c = s₂) := fun h => h.elim dcs1 dcs2
              have n2 : ¬ T c := fun t => t.2.2.2.2.2.2.1 rfl
              simp [wP, n1, n2]
            refine ⟨?_, fun _ => ⟨fun vc => by have := hPv_c vc; omega, fun _ _ => by omega⟩,
              fun h => absurd h uc, fun h => absurd h ru⟩
            by_cases vc : v = c
            · have := hPv_c vc; dsimp only [E12]; omega
            · by_cases vw : v = w₁ ∨ v = w₂
              · have hPv0 : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by
                  rcases vw with hv | hv
                  · subst v; have n1 : ¬ (w₁ = s₁ ∨ w₁ = s₂) := fun h => h.elim hs1.2.1.symm hs2.2.1.symm
                    have n2 : ¬ T w₁ := fun t => t.2.1 rfl
                    simp [wP, n1, n2]
                  · subst v; have n1 : ¬ (w₂ = s₁ ∨ w₂ = s₂) := fun h => h.elim hs1.2.2.1.symm hs2.2.2.1.symm
                    have n2 : ¬ T w₂ := fun t => t.2.2.1 rfl
                    simp [wP, n1, n2]
                dsimp only [E12]; omega
              · have hQv0 : wQ v (B₁ v + 1) = wQ v (B₁ v) := by simp [wQ, nrv, vc, vw]
                dsimp only [E12]; omega
      have hE12' : E12 (hop B₁ u v) ≤ 7 := Nat.le_trans hPhi_E.1 hE12
      have hbw12' : hop B₁ u v w₁ + hop B₁ u v w₂ ≤ 1 := by dsimp only [E12] at hE12'; omega
      have hcanR' : Can G (onSet R ⊞ P₃₄ ⊞ single c 3) (MR (hop B₁ u v)) := by
        have nrc : ¬ R c := hc.2.2.2.2.2
        have nrw3 : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
        have nrw4 : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
        by_cases ru : R u
        · have hPhi_eq : Phi_out (hop B₁ u v) = Phi_out B₁ := hPhi_E.2.2.2 ru
          refine (hcanR.trans (can_of_step_6a0 (hop_step huv (by simp [MR, ru]; omega)))).less fun x => ?_
          by_cases xu : x = u; · subst x; simp [MR, hop, ru]
          by_cases xv : x = v
          · subst x
            rcases exR u v ru huv with rv | hv | hv | hv
            · simp [MR, hop, xu, rv]
            · subst v; simp [MR, hop, xu, nrc, hPhi_eq]; omega
            · subst v; simp [MR, hop, xu, nrw3, hc.2.2.2.1.symm]
            · subst v; simp [MR, hop, xu, nrw4, hc.2.2.2.2.1.symm]
          · by_cases rx : R x; · simp [MR, hop, xu, xv, rx]
            by_cases xc : x = c; · subst x; simp [MR, hop, xu, xv, nrc, hPhi_eq]
            by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xu, xv, rx, xc, xw]
            simp [MR, rx, xc, xw]
        · by_cases uc : u = c
          · subst u
            by_cases rv : R v
            · have hPhi_eq : Phi_out (hop B₁ c v) = Phi_out B₁ := by
                have hET_eq : ET (hop B₁ c v) = ET B₁ := total_congr fun x _ => by
                  by_cases tx : T x
                  · have xv : x ≠ v := fun e => tx.2.2.2.2.2.1 (e ▸ rv)
                    simp [fT, tx, hop, tx.2.2.2.2.2.2.1, xv]
                  · simp [fT, tx]
                have hs1_eq : hop B₁ c v s₁ = B₁ s₁ := by
                  have sv : s₁ ≠ v := fun e => hs1.2.2.2.2.2 (e ▸ rv)
                  simp [hop, dcs1.symm, sv]
                have hs2_eq : hop B₁ c v s₂ = B₁ s₂ := by
                  have sv : s₂ ≠ v := fun e => hs2.2.2.2.2.2 (e ▸ rv)
                  simp [hop, dcs2.symm, sv]
                dsimp only [Phi_out]; omega
              refine (hcanR.trans (can_of_step_6a0 (hop_step huv (by simp [MR, nrc]; omega)))).less fun x => ?_
              by_cases xc : x = c; · subst x; simp [MR, hop, nrc, hPhi_eq]; omega
              by_cases xv : x = v; · subst x; simp [MR, hop, xc, rv]
              by_cases rx : R x; · simp [MR, hop, xc, xv, rx]
              by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xc, xv, rx, xc, xw]
              simp [MR, rx, xc, xw]
            · have hdrop := hPhi_E.2.2.1 rfl rv
              have hnv_w : v ≠ w₃ ∧ v ≠ w₄ := by
                rcases exc v huv with rv' | hv | hv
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
              rcases exR v u rv (G.symm huv) with ru' | hu | hu | hu
              · exact ru ru'
              · exact uc hu
              · exact hu_nw3 hu
              · exact hu_nw4 hu
            have hnv_w := exT u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 ru uc huv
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
                  have xv : x ≠ v := fun e => xw.elim (fun h => hnv_w.2.1 (e ▸ h)) (fun h => hnv_w.2.2 (e ▸ h))
                  simp [MR, hop, rx, xc, xw, xu, xv]
                · simp [MR, rx, xc, xw]
      have hbw3' : hop B₁ u v w₃ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno3 (Can.deliver.1 (hcanR'.less fun x => ?_))
        by_cases xw : x = w₃
        · subst x; have nrw : ¬ R w₃ := fun h => (hsubR w₃ h).2.2.2.1 rfl
          simp [MR, single, nrw, hc.2.2.2.1.symm]; omega
        · simp [single, xw]
      have hbw4' : hop B₁ u v w₄ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno4 (Can.deliver.1 (hcanR'.less fun x => ?_))
        by_cases xw : x = w₄
        · subst x; have nrw : ¬ R w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
          simp [MR, single, nrw, hc.2.2.2.2.1.symm]; omega
        · simp [single, xw]
      exact ⟨hbr', hbw12', hbw3', hbw4', hE12', hcanR'⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1
  omega

/-- **Corner Engine B (`Z8_q1_h2_h3_contradiction`):**
    8-zero `L` (`r, w₁, w₂, w₃, w₄, q₁, h₂, h₃`) with `single a₁ 2` in `M₁` (`q₁, w₁`),
    `single a₂ 2` in `U₂'` (`h₂, h₃`, missing ALL of `r, w₁..w₄`), and `P₃₄` (`4`, even) in `R'` (`h₃, w₃, w₄`),
    while `Mid`, `q₁`, `h₃`, `h₂` MAY touch `w₂` and `w₃`! -/
theorem Z8_q1_h2_h3_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ q₁ h₂ h₃ a₁ a₂ : V} {M₁ U₂' R' : V → Prop} {P₃₄ : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r)
    (dq1h2 : q₁ ≠ h₂) (dq1h3 : q₁ ≠ h₃) (dh23 : h₂ ≠ h₃)
    (hsub1 : ∀ v, M₁ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub2 : ∀ v, U₂' v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubR : ∀ v, R' v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hq1 : q₁ ≠ r ∧ q₁ ≠ w₁ ∧ q₁ ≠ w₂ ∧ q₁ ≠ w₃ ∧ q₁ ≠ w₄ ∧ ¬ M₁ q₁ ∧ ¬ U₂' q₁ ∧ ¬ R' q₁)
    (hh2 : h₂ ≠ r ∧ h₂ ≠ w₁ ∧ h₂ ≠ w₂ ∧ h₂ ≠ w₃ ∧ h₂ ≠ w₄ ∧ ¬ M₁ h₂ ∧ ¬ U₂' h₂ ∧ ¬ R' h₂)
    (hh3 : h₃ ≠ r ∧ h₃ ≠ w₁ ∧ h₃ ≠ w₂ ∧ h₃ ≠ w₃ ∧ h₃ ≠ w₄ ∧ ¬ M₁ h₃ ∧ ¬ U₂' h₃ ∧ ¬ R' h₃)
    (disj12 : ∀ v, M₁ v → ¬ U₂' v) (disj1R : ∀ v, M₁ v → ¬ R' v) (disj2R : ∀ v, U₂' v → ¬ R' v)
    (ha1 : M₁ a₁) (ha2 : U₂' a₂)
    (hP3_supp : ∀ v, 1 ≤ P₃₄ v → R' v) (hP3_four : mass G P₃₄ = 4) (hP3_ev : ∀ v, P₃₄ v % 2 = 0)
    (ex1 : ∀ u v, M₁ u → G.adj u v → M₁ v ∨ v = q₁ ∨ v = w₁)
    (ex2 : ∀ u v, U₂' u → G.adj u v → U₂' v ∨ v = h₂ ∨ v = h₃)
    (exR : ∀ u v, R' u → G.adj u v → R' v ∨ v = h₃ ∨ v = w₄)
    (exq1 : ∀ v, G.adj q₁ v → v ≠ r ∧ v ≠ w₄ ∧ ¬ U₂' v ∧ ¬ R' v)
    (exh2 : ∀ v, G.adj h₂ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₄ ∧ v ≠ q₁ ∧ ¬ M₁ v ∧ ¬ R' v)
    (exMid : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ →
      ¬ M₁ u → ¬ U₂' u → ¬ R' u → u ≠ q₁ → u ≠ h₂ → G.adj u v →
      v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₄)
    (hno4 : ¬ Delivers G (onSet R' ⊞ P₃₄ ⊞ single h₃ 1) w₄ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = q₁ ∨ v = h₂ ∨ v = h₃
  let Mid : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ M₁ v ∧ ¬ U₂' v ∧ ¬ R' v ∧ v ≠ q₁ ∧ v ≠ h₂ ∧ v ≠ h₃
  let L : Board V := fun v => (if Zero v then 0 else 1) + single a₁ 2 v + single a₂ 2 v + P₃₄ v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 8 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = q₁ then 1 else 0) + (if v = h₂ then 1 else 0) + (if v = h₃ then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hq1.1.symm, hh2.1.symm, hh3.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hq1.2.1.symm, hh2.2.1.symm, hh3.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hq1.2.2.1.symm, hh2.2.2.1.symm, hh3.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hq1.2.2.2.1.symm, hh2.2.2.2.1.symm, hh3.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hq1.2.2.2.2.1.symm, hh2.2.2.2.2.1.symm, hh3.2.2.2.2.1.symm]
          by_cases e5 : v = q₁; · subst v; simp [Zero, hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1, dq1h2, dq1h3]
          by_cases e6 : v = h₂; · subst v; simp [Zero, hh2.1, hh2.2.1, hh2.2.2.1, hh2.2.2.2.1, hh2.2.2.2.2.1, dq1h2.symm, dh23]
          by_cases e7 : v = h₃; · subst v; simp [Zero, hh3.1, hh3.2.1, hh3.2.2.1, hh3.2.2.2.1, hh3.2.2.2.2.1, dq1h3.symm, dh23.symm]
          simp [Zero, e0, e1, e2, e3, e4, e5, e6, e7]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6a0
    unfold mass at hP3_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + single a₁ 2 v + single a₂ 2 v + P₃₄ v) = G.order
    rw [total_add, total_add, total_add]
    have m1 : total G.verts (single a₁ 2) = 2 := mass_single (G := G) a₁ 2
    have m2 : total G.verts (single a₂ 2) = 2 := mass_single (G := G) a₂ 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let f1 : V → Nat → Nat := fun x n => if M₁ x then n / 2 else 0
  let f2 : V → Nat → Nat := fun x n => if U₂' x then n / 2 else 0
  let fR : V → Nat → Nat := fun x n => if R' x then n / 2 else 0
  let fM : V → Nat → Nat := fun x n => if Mid x then n - 1 else 0
  let E1 : Board V → Nat := fun B => total G.verts (fun x => f1 x (B x))
  let E2 : Board V → Nat := fun B => total G.verts (fun x => f2 x (B x))
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let EM : Board V → Nat := fun B => total G.verts (fun x => fM x (B x))
  let T1 : Board V → Nat := fun B => E1 B + B q₁ + B w₁
  let Core : Board V → Nat := fun B => E2 B + B h₂ + ER B + B h₃ + 2 * EM B + 2 * B w₂ + 2 * B w₃
  let Psi : Board V → Nat := fun B => 2 * (T1 B - 1) + Core B
  let Th1 : Board V → Nat := fun B => 2 * E1 B + 2 * B w₁ + B q₁ + Core B / 2
  let MR : Board V → Board V := fun B x =>
    if R' x then B x else if x = h₃ then B h₃ + E2 B + B h₂ + (T1 B - 1) + EM B
    else if x = w₄ then B w₄ else 0
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ ≤ 1 ∧ B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧ Psi B ≤ 3 ∧ Th1 B ≤ 3 ∧
      Can G (onSet R' ⊞ P₃₄ ⊞ single h₃ 1) (MR B) := by
    intro B hr
    induction hr with
    | refl =>
      have da12 : a₁ ≠ a₂ := fun e => disj12 a₁ ha1 (e ▸ ha2)
      have hnz1 : ∀ x, M₁ x → ¬ Zero x := fun x hx hz => by
        have h := hsub1 x hx
        rcases hz with e | e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hq1.2.2.2.2.2.1 (e ▸ hx)
        · exact hh2.2.2.2.2.2.1 (e ▸ hx)
        · exact hh3.2.2.2.2.2.1 (e ▸ hx)
      have hnz2 : ∀ x, U₂' x → ¬ Zero x := fun x hx hz => by
        have h := hsub2 x hx
        rcases hz with e | e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hq1.2.2.2.2.2.2.1 (e ▸ hx)
        · exact hh2.2.2.2.2.2.2.1 (e ▸ hx)
        · exact hh3.2.2.2.2.2.2.1 (e ▸ hx)
      have hnzR : ∀ x, R' x → ¬ Zero x := fun x hx hz => by
        have h := hsubR x hx
        rcases hz with e | e | e | e | e | e | e | e
        · exact h.1 e
        · exact h.2.1 e
        · exact h.2.2.1 e
        · exact h.2.2.2.1 e
        · exact h.2.2.2.2 e
        · exact hq1.2.2.2.2.2.2.2 (e ▸ hx)
        · exact hh2.2.2.2.2.2.2.2 (e ▸ hx)
        · exact hh3.2.2.2.2.2.2.2 (e ▸ hx)
      have hnzM : ∀ x, Mid x → ¬ Zero x := fun x hx hz => by
        rcases hz with e | e | e | e | e | e | e | e
        · exact hx.1 e
        · exact hx.2.1 e
        · exact hx.2.2.1 e
        · exact hx.2.2.2.1 e
        · exact hx.2.2.2.2.1 e
        · exact hx.2.2.2.2.2.2.2.2.1 e
        · exact hx.2.2.2.2.2.2.2.2.2.1 e
        · exact hx.2.2.2.2.2.2.2.2.2.2 e
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have n1 : z ≠ a₁ := fun e => hnz1 a₁ ha1 (e ▸ hz)
        have n2 : z ≠ a₂ := fun e => hnz2 a₂ ha2 (e ▸ hz)
        have hp3 : P₃₄ z = 0 := Classical.byContradiction fun hn => hnzR z (hP3_supp z (by omega)) hz
        simp [L, hz, single, n1, n2, hp3]
      have hE1 : E1 L = 1 := by
        have h : total G.verts (fun x => f1 x (L x)) = total G.verts (fun x => if x = a₁ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases e : x = a₁
            · subst x; have hp3 : P₃₄ a₁ = 0 := Classical.byContradiction fun hn => disj1R a₁ ha1 (hP3_supp a₁ (by omega))
              simp [f1, ha1, L, hnz1 a₁ ha1, single, da12, hp3]
            · by_cases hx : M₁ x
              · have n2 : x ≠ a₂ := fun eq => disj12 x hx (eq ▸ ha2)
                have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => disj1R x hx (hP3_supp x (by omega))
                simp [f1, hx, L, hnz1 x hx, single, e, n2, hp3]
              · simp [f1, hx, e]
        exact h.trans (total_ite_eq G.nodup (G.complete a₁) 1)
      have hE2 : E2 L = 1 := by
        have h : total G.verts (fun x => f2 x (L x)) = total G.verts (fun x => if x = a₂ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases e : x = a₂
            · subst x; have hp3 : P₃₄ a₂ = 0 := Classical.byContradiction fun hn => disj2R a₂ ha2 (hP3_supp a₂ (by omega))
              simp [f2, ha2, L, hnz2 a₂ ha2, single, da12.symm, hp3]
            · by_cases hx : U₂' x
              · have n1 : x ≠ a₁ := fun eq => disj12 a₁ ha1 (eq ▸ hx)
                have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => disj2R x hx (hP3_supp x (by omega))
                simp [f2, hx, L, hnz2 x hx, single, e, n1, hp3]
              · simp [f2, hx, e]
        exact h.trans (total_ite_eq G.nodup (G.complete a₂) 1)
      have hER : ER L = 2 := by
        have h : total G.verts (fun x => fR x (L x)) = total G.verts (fun x => P₃₄ x / 2) :=
          total_congr fun x _ => by
            by_cases hx : R' x
            · have n1 : x ≠ a₁ := fun eq => disj1R a₁ ha1 (eq ▸ hx)
              have n2 : x ≠ a₂ := fun eq => disj2R a₂ ha2 (eq ▸ hx)
              have ev := hP3_ev x
              simp only [fR, if_pos hx, L, if_neg (hnzR x hx), single, if_neg n1, if_neg n2, Nat.add_zero]; omega
            · have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => hx (hP3_supp x (by omega))
              simp [fR, hx, hp3]
        exact h.trans (half_four_6a0 hP3_four hP3_ev)
      have hEM : EM L = 0 := by
        have h : total G.verts (fun x => fM x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases mx : Mid x
            · have n1 : x ≠ a₁ := fun e => mx.2.2.2.2.2.1 (e ▸ ha1)
              have n2 : x ≠ a₂ := fun e => mx.2.2.2.2.2.2.1 (e ▸ ha2)
              have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => mx.2.2.2.2.2.2.2.1 (hP3_supp x (by omega))
              simp [fM, mx, L, hnzM x mx, single, n1, n2, hp3]
            · simp [fM, mx]
        exact h.trans (total_zero_6a0 G.verts)
      have hLr := hLz r (.inl rfl)
      have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl)))
      have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLw4 := hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))
      have hLq1 := hLz q₁ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      have hLh2 := hLz h₂ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
      have hLh3 := hLz h₃ (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
      refine ⟨hLr, by omega, by omega, by omega, by omega,
        by dsimp only [Psi, T1, Core]; omega, by dsimp only [Th1, Core]; omega, ?_⟩
      refine (Can.refl _).less fun x => ?_
      by_cases rx : R' x
      · have n1 : x ≠ a₁ := fun e => disj1R a₁ ha1 (e ▸ rx)
        have n2 : x ≠ a₂ := fun e => disj2R a₂ ha2 (e ▸ rx)
        have xh3 : x ≠ h₃ := fun e => hh3.2.2.2.2.2.2.2 (e ▸ rx)
        simp [MR, rx, L, hnzR x rx, single, n1, n2, xh3, addBoard, onSet]
      · by_cases xh3 : x = h₃; · subst x; simp [MR, rx, hLh3, hE2, hLh2, T1, hE1, hLq1, hLw1, hEM, addBoard, onSet, single]
        by_cases xw4 : x = w₄; · subst x; simp [MR, rx, xh3, hLw4]
        simp [MR, rx, xh3, xw4]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hbr, hbw1, hbw2, hbw3, hbw4, hPsi, hTh1, hcanR⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6a0 hst
      have uv : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hu_nr : u ≠ r := fun e => by subst u; omega
      have hu_nw1 : u ≠ w₁ := fun e => by subst u; omega
      have hu_nw2 : u ≠ w₂ := fun e => by subst u; omega
      have hu_nw3 : u ≠ w₃ := fun e => by subst u; omega
      have hu_nw4 : u ≠ w₄ := fun e => by subst u; omega
      have hE1_s : E1 (hop B₁ u v) + f1 u (B₁ u) + f1 v (B₁ v) = E1 B₁ + f1 u (B₁ u - 2) + f1 v (B₁ v + 1) :=
        total_hop_6a0 (G := G) B₁ uv f1
      have hE2_s : E2 (hop B₁ u v) + f2 u (B₁ u) + f2 v (B₁ v) = E2 B₁ + f2 u (B₁ u - 2) + f2 v (B₁ v + 1) :=
        total_hop_6a0 (G := G) B₁ uv f2
      have hER_s : ER (hop B₁ u v) + fR u (B₁ u) + fR v (B₁ v) = ER B₁ + fR u (B₁ u - 2) + fR v (B₁ v + 1) :=
        total_hop_6a0 (G := G) B₁ uv fR
      have hEM_s : EM (hop B₁ u v) + fM u (B₁ u) + fM v (B₁ v) = EM B₁ + fM u (B₁ u - 2) + fM v (B₁ v + 1) :=
        total_hop_6a0 (G := G) B₁ uv fM
      have hbr' : hop B₁ u v r = 0 := by
        have vr : v ≠ r := by
          intro e; subst v
          by_cases u1 : M₁ u
          · rcases ex1 u r u1 huv with v1 | hrq | hrw
            · exact (hsub1 r v1).1 rfl
            · exact hq1.1 hrq.symm
            · exact wr₁ hrw.symm
          · by_cases u2 : U₂' u
            · rcases ex2 u r u2 huv with v2 | hr2 | hr3
              · exact (hsub2 r v2).1 rfl
              · exact hh2.1 hr2.symm
              · exact hh3.1 hr3.symm
            · by_cases uR : R' u
              · rcases exR u r uR huv with vR | hr3 | hrw4
                · exact (hsubR r vR).1 rfl
                · exact hh3.1 hr3.symm
                · exact wr₄ hrw4.symm
              · by_cases uq1 : u = q₁; · exact (exq1 r (uq1 ▸ huv)).1 rfl
                by_cases uh2 : u = h₂; · exact (exh2 r (uh2 ▸ huv)).1 rfl
                exact (exMid u r hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 u1 u2 uR uq1 uh2 huv).1 rfl
        simp [hop, hu_nr.symm, vr.symm, hbr]
      -- Track `Core` via a single weight function `wC`:
      let wC : V → Nat → Nat := fun x n =>
        if U₂' x ∨ R' x then n / 2 else if x = h₂ ∨ x = h₃ then n else
        if Mid x then 2 * (n - 1) else if x = w₂ ∨ x = w₃ then 2 * n else 0
      have hC_s : Core (hop B₁ u v) + wC u (B₁ u) + wC v (B₁ v) =
          Core B₁ + wC u (B₁ u - 2) + wC v (B₁ v + 1) := by
        have h1 : ∀ B : Board V, total G.verts (fun x => wC x (B x)) = Core B := fun B => by
          have hcon : total G.verts (fun x => wC x (B x)) =
              total G.verts (fun x => f2 x (B x) + fR x (B x) + (if x = h₂ then B h₂ else 0) +
                (if x = h₃ then B h₃ else 0) + 2 * fM x (B x) +
                (if x = w₂ then 2 * B w₂ else 0) + (if x = w₃ then 2 * B w₃ else 0)) :=
            total_congr fun x _ => by
              by_cases x2 : U₂' x
              · have h := hsub2 x x2
                have xh2 : x ≠ h₂ := fun e => hh2.2.2.2.2.2.2.1 (e ▸ x2)
                have xh3 : x ≠ h₃ := fun e => hh3.2.2.2.2.2.2.1 (e ▸ x2)
                have nm : ¬ Mid x := fun m => m.2.2.2.2.2.2.1 x2
                simp [wC, f2, fR, fM, x2, disj2R x x2, xh2, xh3, nm, h.2.2.1, h.2.2.2.1]
              · by_cases xR : R' x
                · have h := hsubR x xR
                  have xh2 : x ≠ h₂ := fun e => hh2.2.2.2.2.2.2.2 (e ▸ xR)
                  have xh3 : x ≠ h₃ := fun e => hh3.2.2.2.2.2.2.2 (e ▸ xR)
                  have nm : ¬ Mid x := fun m => m.2.2.2.2.2.2.2.1 xR
                  simp [wC, f2, fR, fM, x2, xR, xh2, xh3, nm, h.2.2.1, h.2.2.2.1]
                · by_cases xh2 : x = h₂
                  · subst x; have nm : ¬ Mid h₂ := fun m => m.2.2.2.2.2.2.2.2.2.1 rfl
                    simp [wC, f2, fR, fM, x2, xR, dh23, nm, hh2.2.2.1, hh2.2.2.2.1]
                  · by_cases xh3 : x = h₃
                    · subst x; have nm : ¬ Mid h₃ := fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
                      simp [wC, f2, fR, fM, x2, xR, xh2, nm, hh3.2.2.1, hh3.2.2.2.1]
                    · by_cases mx : Mid x
                      · simp [wC, f2, fR, fM, x2, xR, xh2, xh3, mx, mx.2.2.1, mx.2.2.2.1]
                      · by_cases xw2 : x = w₂; · subst x; simp [wC, f2, fR, fM, x2, xR, xh2, xh3, mx, dw₂₃]
                        by_cases xw3 : x = w₃; · subst x; simp [wC, f2, fR, fM, x2, xR, xh2, xh3, mx, xw2]
                        simp [wC, f2, fR, fM, x2, xR, xh2, xh3, mx, xw2, xw3]
          refine hcon.trans ?_
          have h2m : total G.verts (fun x => 2 * fM x (B x)) = 2 * EM B := by
            have := total_add G.verts (fun x => fM x (B x)) (fun x => fM x (B x))
            have hc : total G.verts (fun x => 2 * fM x (B x)) = total G.verts (fun x => fM x (B x) + fM x (B x)) :=
              total_congr fun x _ => by omega
            dsimp only [EM]; omega
          simp only [total_add, total_ite_eq G.nodup (G.complete _), Core, E2, ER, h2m]; omega
        have htot := total_hop_6a0 (G := G) B₁ uv wC
        rw [h1 (hop B₁ u v), h1 B₁] at htot; exact htot
      have hwC_bound : ∀ x, wC x (B₁ x + 1) ≤ wC x (B₁ x) + 2 := fun x => by
        by_cases a : U₂' x ∨ R' x; · simp [wC, a]; omega
        by_cases b : x = h₂ ∨ x = h₃; · simp [wC, a, b]
        by_cases c : Mid x; · simp [wC, a, b, c]; omega
        by_cases d : x = w₂ ∨ x = w₃; · simp [wC, a, b, c, d]; omega
        simp [wC, a, b, c, d]
      have hwC_zero : ∀ x, (M₁ x ∨ x = q₁ ∨ x = w₁) →
          wC x (B₁ x) = 0 ∧ wC x (B₁ x - 2) = 0 ∧ wC x (B₁ x + 1) = 0 := fun x hx => by
        have n1 : ¬ (U₂' x ∨ R' x) := fun h => h.elim
          (fun x2 => hx.elim (fun x1 => disj12 x x1 x2) (fun h => h.elim (fun e => hq1.2.2.2.2.2.2.1 (e ▸ x2)) (fun e => (hsub2 w₁ (e ▸ x2)).2.1 rfl)))
          (fun xR => hx.elim (fun x1 => disj1R x x1 xR) (fun h => h.elim (fun e => hq1.2.2.2.2.2.2.2 (e ▸ xR)) (fun e => (hsubR w₁ (e ▸ xR)).2.1 rfl)))
        have n2 : ¬ (x = h₂ ∨ x = h₃) := fun h => h.elim
          (fun e => by subst x; rcases hx with h1 | e1 | e1; exact hh2.2.2.2.2.2.1 h1; exact dq1h2 e1.symm; exact hh2.2.1 e1)
          (fun e => by subst x; rcases hx with h1 | e1 | e1; exact hh3.2.2.2.2.2.1 h1; exact dq1h3 e1.symm; exact hh3.2.1 e1)
        have n3 : ¬ Mid x := fun mx => hx.elim (fun x1 => mx.2.2.2.2.2.1 x1)
          (fun h => h.elim (fun e => mx.2.2.2.2.2.2.2.2.1 e) (fun e => mx.2.1 e))
        have n4 : ¬ (x = w₂ ∨ x = w₃) := fun h => h.elim
          (fun e => by subst x; rcases hx with h1 | e1 | e1; exact (hsub1 w₂ h1).2.2.1 rfl; exact hq1.2.2.1 e1.symm; exact dw₁₂ e1.symm)
          (fun e => by subst x; rcases hx with h1 | e1 | e1; exact (hsub1 w₃ h1).2.2.2.1 rfl; exact hq1.2.2.2.1 e1.symm; exact dw₁₃ e1.symm)
        simp [wC, n1, n2, n3, n4]
      -- Step `Psi`, `Th1`, and `MR` by cases on `u`!
      have hstep : Psi (hop B₁ u v) ≤ Psi B₁ ∧ Th1 (hop B₁ u v) ≤ Th1 B₁ ∧
          Can G (onSet R' ⊞ P₃₄ ⊞ single h₃ 1) (MR (hop B₁ u v)) := by
        by_cases u1 : M₁ u
        · have huC := hwC_zero u (.inl u1)
          have nu2 : ¬ U₂' u := disj12 u u1
          have nuR : ¬ R' u := disj1R u u1
          have nuM : ¬ Mid u := fun m => m.2.2.2.2.2.1 u1
          have uq1 : u ≠ q₁ := fun e => hq1.2.2.2.2.2.1 (e ▸ u1)
          have uh2 : u ≠ h₂ := fun e => hh2.2.2.2.2.2.1 (e ▸ u1)
          have uh3 : u ≠ h₃ := fun e => hh3.2.2.2.2.2.1 (e ▸ u1)
          rcases ex1 u v u1 huv with v1 | hv | hv
          · have hvC := hwC_zero v (.inl v1)
            have hE1_le : E1 (hop B₁ u v) ≤ E1 B₁ := by simp only [f1, if_pos u1, if_pos v1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg nu2, if_neg (disj12 v v1)] at hE2_s; omega
            have hEM_eq : EM (hop B₁ u v) = EM B₁ := by simp only [fM, if_neg nuM, if_neg (fun m : Mid v => m.2.2.2.2.2.1 v1)] at hEM_s; omega
            have hC_eq : Core (hop B₁ u v) = Core B₁ := by omega
            have vq1 : v ≠ q₁ := fun e => hq1.2.2.2.2.2.1 (e ▸ v1)
            have vh2 : v ≠ h₂ := fun e => hh2.2.2.2.2.2.1 (e ▸ v1)
            have vh3 : v ≠ h₃ := fun e => hh3.2.2.2.2.2.1 (e ▸ v1)
            have hh : hop B₁ u v q₁ = B₁ q₁ ∧ hop B₁ u v w₁ = B₁ w₁ ∧ hop B₁ u v h₂ = B₁ h₂ ∧ hop B₁ u v h₃ = B₁ h₃ ∧ hop B₁ u v w₄ = B₁ w₄ := by
              simp [hop, uq1.symm, vq1.symm, hu_nw1.symm, (hsub1 v v1).2.1.symm, uh2.symm, vh2.symm, uh3.symm, vh3.symm, hu_nw4.symm, (hsub1 v v1).2.2.2.2.symm]
            refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, hcanR.less fun x => ?_⟩
            by_cases xR : R' x
            · have xu : x ≠ u := fun e => nuR (e ▸ xR)
              have xv : x ≠ v := fun e => disj1R v v1 (e ▸ xR)
              simp [MR, hop, xR, xu, xv]
            · by_cases xh3 : x = h₃; · subst x; simp [MR, xR, hh.2.2.2.1, hE2_eq, hh.2.2.1, T1, hh.1, hh.2.1, hEM_eq]; omega
              by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hh.2.2.2.2]
              simp [MR, xR, xh3, xw4]
          · subst v
            have hvC := hwC_zero q₁ (.inr (.inl rfl))
            have hE1_d : E1 (hop B₁ u q₁) + 1 = E1 B₁ := by simp only [f1, if_pos u1, if_neg hq1.2.2.2.2.2.1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u q₁) = E2 B₁ := by simp only [f2, if_neg nu2, if_neg hq1.2.2.2.2.2.2.1] at hE2_s; omega
            have hEM_eq : EM (hop B₁ u q₁) = EM B₁ := by simp only [fM, if_neg nuM, if_neg (fun m : Mid q₁ => m.2.2.2.2.2.2.2.2.1 rfl)] at hEM_s; omega
            have hC_eq : Core (hop B₁ u q₁) = Core B₁ := by omega
            have hh : hop B₁ u q₁ q₁ = B₁ q₁ + 1 ∧ hop B₁ u q₁ w₁ = B₁ w₁ ∧ hop B₁ u q₁ h₂ = B₁ h₂ ∧ hop B₁ u q₁ h₃ = B₁ h₃ ∧ hop B₁ u q₁ w₄ = B₁ w₄ := by
              simp [hop, uq1.symm, hu_nw1.symm, hq1.2.1.symm, uh2.symm, dq1h2.symm, uh3.symm, dq1h3.symm, hu_nw4.symm, hq1.2.2.2.2.1.symm]
            refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, hcanR.less fun x => ?_⟩
            by_cases xR : R' x
            · have xu : x ≠ u := fun e => nuR (e ▸ xR)
              have xq : x ≠ q₁ := fun e => hq1.2.2.2.2.2.2.2 (e ▸ xR)
              simp [MR, hop, xR, xu, xq]
            · by_cases xh3 : x = h₃; · subst x; simp [MR, xR, hh.2.2.2.1, hE2_eq, hh.2.2.1, T1, hh.1, hh.2.1, hEM_eq]; omega
              by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hh.2.2.2.2]
              simp [MR, xR, xh3, xw4]
          · subst v
            have hvC := hwC_zero w₁ (.inr (.inr rfl))
            have nw1_1 : ¬ M₁ w₁ := fun h => (hsub1 w₁ h).2.1 rfl
            have nw1_2 : ¬ U₂' w₁ := fun h => (hsub2 w₁ h).2.1 rfl
            have nw1_M : ¬ Mid w₁ := fun m => m.2.1 rfl
            have hE1_d : E1 (hop B₁ u w₁) + 1 = E1 B₁ := by simp only [f1, if_pos u1, if_neg nw1_1] at hE1_s; omega
            have hE2_eq : E2 (hop B₁ u w₁) = E2 B₁ := by simp only [f2, if_neg nu2, if_neg nw1_2] at hE2_s; omega
            have hEM_eq : EM (hop B₁ u w₁) = EM B₁ := by simp only [fM, if_neg nuM, if_neg nw1_M] at hEM_s; omega
            have hC_eq : Core (hop B₁ u w₁) = Core B₁ := by omega
            have hh : hop B₁ u w₁ q₁ = B₁ q₁ ∧ hop B₁ u w₁ w₁ = B₁ w₁ + 1 ∧ hop B₁ u w₁ h₂ = B₁ h₂ ∧ hop B₁ u w₁ h₃ = B₁ h₃ ∧ hop B₁ u w₁ w₄ = B₁ w₄ := by
              simp [hop, uq1.symm, hq1.2.1, hu_nw1.symm, uh2.symm, hh2.2.1, uh3.symm, hh3.2.1, hu_nw4.symm, dw₁₄.symm]
            refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, hcanR.less fun x => ?_⟩
            by_cases xR : R' x
            · have xu : x ≠ u := fun e => nuR (e ▸ xR)
              have xw : x ≠ w₁ := (hsubR x xR).2.1
              simp [MR, hop, xR, xu, xw]
            · by_cases xh3 : x = h₃; · subst x; simp [MR, xR, hh.2.2.2.1, hE2_eq, hh.2.2.1, T1, hh.1, hh.2.1, hEM_eq]; omega
              by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hh.2.2.2.2]
              simp [MR, xR, xh3, xw4]
        · by_cases uq1 : u = q₁
          · subst u
            have huC := hwC_zero q₁ (.inr (.inl rfl))
            have hex := exq1 v huv
            have hq1_hop : hop B₁ q₁ v q₁ = B₁ q₁ - 2 := by simp [hop]
            have hE2_eq : E2 (hop B₁ q₁ v) = E2 B₁ := by simp only [f2, if_neg hq1.2.2.2.2.2.2.1, if_neg hex.2.2.1] at hE2_s; omega
            have hw4_eq : hop B₁ q₁ v w₄ = B₁ w₄ := by simp [hop, hq1.2.2.2.2.1.symm, hex.2.1.symm]
            have hh2_eq : hop B₁ q₁ v h₂ = B₁ h₂ := by
              have vh2 : v ≠ h₂ := fun e => (exh2 q₁ (G.symm (e ▸ huv))).2.2.2.1 rfl
              simp [hop, dq1h2.symm, vh2.symm]
            by_cases v1 : M₁ v
            · have hvC := hwC_zero v (.inl v1)
              have hE1_le : E1 (hop B₁ q₁ v) ≤ E1 B₁ + 1 := by simp only [f1, if_neg u1, if_pos v1] at hE1_s; omega
              have hEM_eq : EM (hop B₁ q₁ v) = EM B₁ := by
                simp only [fM, if_neg (fun m : Mid q₁ => m.2.2.2.2.2.2.2.2.1 rfl), if_neg (fun m : Mid v => m.2.2.2.2.2.1 v1)] at hEM_s; omega
              have hC_eq : Core (hop B₁ q₁ v) = Core B₁ := by omega
              have vw1 : v ≠ w₁ := (hsub1 v v1).2.1
              have vh3 : v ≠ h₃ := fun e => hh3.2.2.2.2.2.1 (e ▸ v1)
              have hh : hop B₁ q₁ v w₁ = B₁ w₁ ∧ hop B₁ q₁ v h₃ = B₁ h₃ := by
                simp [hop, hq1.2.1.symm, vw1.symm, dq1h3.symm, vh3.symm]
              refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, hcanR.less fun x => ?_⟩
              by_cases xR : R' x
              · have xq : x ≠ q₁ := fun e => hq1.2.2.2.2.2.2.2 (e ▸ xR)
                have xv : x ≠ v := fun e => hex.2.2.2 (e ▸ xR)
                simp [MR, hop, xR, xq, xv]
              · by_cases xh3 : x = h₃; · subst x; simp [MR, xR, hh.2, hE2_eq, hh2_eq, T1, hq1_hop, hh.1, hEM_eq]; omega
                by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hw4_eq]
                simp [MR, xR, xh3, xw4]
            · have hE1_eq : E1 (hop B₁ q₁ v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg v1] at hE1_s; omega
              by_cases vw1 : v = w₁
              · subst v
                have hvC := hwC_zero w₁ (.inr (.inr rfl))
                have hEM_eq : EM (hop B₁ q₁ w₁) = EM B₁ := by
                  simp only [fM, if_neg (fun m : Mid q₁ => m.2.2.2.2.2.2.2.2.1 rfl), if_neg (fun m : Mid w₁ => m.2.1 rfl)] at hEM_s; omega
                have hC_eq : Core (hop B₁ q₁ w₁) = Core B₁ := by omega
                have hh : hop B₁ q₁ w₁ w₁ = B₁ w₁ + 1 ∧ hop B₁ q₁ w₁ h₃ = B₁ h₃ := by
                  simp [hop, hq1.2.1.symm, dq1h3.symm, hh3.2.1]
                refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, hcanR.less fun x => ?_⟩
                by_cases xR : R' x
                · have xq : x ≠ q₁ := fun e => hq1.2.2.2.2.2.2.2 (e ▸ xR)
                  have xw : x ≠ w₁ := (hsubR x xR).2.1
                  simp [MR, hop, xR, xq, xw]
                · by_cases xh3 : x = h₃; · subst x; simp [MR, xR, hh.2, hE2_eq, hh2_eq, T1, hq1_hop, hh.1, hEM_eq]; omega
                  by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hw4_eq]
                  simp [MR, xR, xh3, xw4]
              · have hw1_eq : hop B₁ q₁ v w₁ = B₁ w₁ := by simp [hop, hq1.2.1.symm, Ne.symm vw1]
                have hC_le : Core (hop B₁ q₁ v) ≤ Core B₁ + 2 := by have := hwC_bound v; omega
                have hEM_le : EM (hop B₁ q₁ v) ≤ EM B₁ + 1 := by
                  have nmq : ¬ Mid q₁ := fun m => m.2.2.2.2.2.2.2.2.1 rfl
                  have hfu : fM q₁ (B₁ q₁) = 0 ∧ fM q₁ (B₁ q₁ - 2) = 0 := by simp [fM, nmq]
                  have hfv : fM v (B₁ v + 1) ≤ fM v (B₁ v) + 1 := by by_cases mv : Mid v <;> simp [fM, mv] <;> omega
                  omega
                refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, hcanR.less fun x => ?_⟩
                by_cases xR : R' x
                · have xq : x ≠ q₁ := fun e => hq1.2.2.2.2.2.2.2 (e ▸ xR)
                  have xv : x ≠ v := fun e => hex.2.2.2 (e ▸ xR)
                  simp [MR, hop, xR, xq, xv]
                · by_cases xh3 : x = h₃
                  · subst x
                    by_cases vh3 : v = h₃
                    · subst v
                      have hEM_eq : EM (hop B₁ q₁ h₃) = EM B₁ := by
                        simp only [fM, if_neg (fun m : Mid q₁ => m.2.2.2.2.2.2.2.2.1 rfl), if_neg (fun m : Mid h₃ => m.2.2.2.2.2.2.2.2.2.2 rfl)] at hEM_s; omega
                      have hh3_eq : hop B₁ q₁ h₃ h₃ = B₁ h₃ + 1 := by simp [hop, dq1h3.symm]
                      simp [MR, xR, hh3_eq, hE2_eq, hh2_eq, T1, hq1_hop, hw1_eq, hEM_eq]; omega
                    · have hh3_eq : hop B₁ q₁ v h₃ = B₁ h₃ := by simp [hop, dq1h3.symm, Ne.symm vh3]
                      simp [MR, xR, hh3_eq, hE2_eq, hh2_eq, T1, hq1_hop, hw1_eq]; omega
                  · by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hw4_eq]
                    simp [MR, xR, xh3, xw4]
          · -- `u ∈ U₂' ∪ R' ∪ {h₂, h₃} ∪ Mid`! `v ∉ M₁ ∪ {w₁}`!
            have hv1 : ¬ M₁ v := fun v1 => by
              rcases ex1 v u v1 (G.symm huv) with u1' | hu | hu
              · exact u1 u1'
              · exact uq1 hu
              · exact hu_nw1 hu
            have hE1_eq : E1 (hop B₁ u v) = E1 B₁ := by simp only [f1, if_neg u1, if_neg hv1] at hE1_s; omega
            have hvw1 : v ≠ w₁ := by
              by_cases u2 : U₂' u
              · rcases ex2 u v u2 huv with v2 | hv | hv
                · exact (hsub2 v v2).2.1
                · subst v; exact hh2.2.1
                · subst v; exact hh3.2.1
              · by_cases uR : R' u
                · rcases exR u v uR huv with vR | hv | hv
                  · exact (hsubR v vR).2.1
                  · subst v; exact hh3.2.1
                  · subst v; exact dw₁₄.symm
                · by_cases uh2 : u = h₂; · exact (exh2 v (uh2 ▸ huv)).2.1
                  exact (exMid u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 u1 u2 uR uq1 uh2 huv).2.1
            have hw1_eq : hop B₁ u v w₁ = B₁ w₁ := by simp [hop, hu_nw1.symm, hvw1.symm]
            by_cases uR : R' u
            · have nu2 : ¬ U₂' u := fun h => disj2R u h uR
              have nuM : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 uR
              have uh2 : u ≠ h₂ := fun e => hh2.2.2.2.2.2.2.2 (e ▸ uR)
              have uh3 : u ≠ h₃ := fun e => hh3.2.2.2.2.2.2.2 (e ▸ uR)
              have hnv : ¬ U₂' v ∧ ¬ Mid v ∧ v ≠ q₁ ∧ v ≠ h₂ := by
                rcases exR u v uR huv with vR | hv | hv
                · exact ⟨fun h => disj2R v h vR, fun m => m.2.2.2.2.2.2.2.1 vR, fun e => hq1.2.2.2.2.2.2.2 (e ▸ vR), fun e => hh2.2.2.2.2.2.2.2 (e ▸ vR)⟩
                · subst v; exact ⟨hh3.2.2.2.2.2.2.1, fun m => m.2.2.2.2.2.2.2.2.2.2 rfl, dq1h3.symm, dh23.symm⟩
                · subst v; exact ⟨fun h => (hsub2 w₄ h).2.2.2.2 rfl, fun m => m.2.2.2.2.1 rfl, hq1.2.2.2.2.1.symm, hh2.2.2.2.2.1.symm⟩
              have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg nu2, if_neg hnv.1] at hE2_s; omega
              have hEM_eq : EM (hop B₁ u v) = EM B₁ := by simp only [fM, if_neg nuM, if_neg hnv.2.1] at hEM_s; omega
              have hq1_eq : hop B₁ u v q₁ = B₁ q₁ := by simp [hop, Ne.symm uq1, hnv.2.2.1.symm]
              have hh2_eq : hop B₁ u v h₂ = B₁ h₂ := by simp [hop, uh2.symm, hnv.2.2.2.symm]
              have hC_le : Core (hop B₁ u v) ≤ Core B₁ := by
                have huC : wC u (B₁ u - 2) + 1 = wC u (B₁ u) := by simp [wC, uR]; omega
                rcases exR u v uR huv with vR | hv | hv
                · have : wC v (B₁ v + 1) ≤ wC v (B₁ v) + 1 := by simp [wC, vR]; omega
                  omega
                · subst v; have : wC h₃ (B₁ h₃ + 1) = wC h₃ (B₁ h₃) + 1 := by simp [wC, hh3.2.2.2.2.2.2.1, hh3.2.2.2.2.2.2.2]
                  omega
                · subst v
                  have nw2 : ¬ U₂' w₄ := fun h => (hsub2 w₄ h).2.2.2.2 rfl
                  have nwR : ¬ R' w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
                  have nwM : ¬ Mid w₄ := fun m => m.2.2.2.2.1 rfl
                  have : wC w₄ (B₁ w₄ + 1) = wC w₄ (B₁ w₄) := by
                    simp [wC, nw2, nwR, hh2.2.2.2.2.1.symm, hh3.2.2.2.2.1.symm, nwM, dw₂₄.symm, dw₃₄.symm]
                  omega
              refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, ?_⟩
              refine (hcanR.trans (can_of_step_6a0 (hop_step huv (by simp [MR, uR]; omega)))).less fun x => ?_
              by_cases xu : x = u; · subst x; simp [MR, hop, uR]
              by_cases xv : x = v
              · subst x
                rcases exR u v uR huv with vR | hv | hv
                · simp [MR, hop, xu, vR]
                · subst v
                  have hh3_eq : hop B₁ u h₃ h₃ = B₁ h₃ + 1 := by simp [hop, uh3.symm]
                  have hlhs : MR (hop B₁ u h₃) h₃ = B₁ h₃ + 1 + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ := by
                    simp only [MR, if_neg hh3.2.2.2.2.2.2.2, ite_true, hh3_eq, hE2_eq, hh2_eq, T1, hE1_eq, hq1_eq, hw1_eq, hEM_eq]
                  have hrhs : hop (MR B₁) u h₃ h₃ = B₁ h₃ + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ + 1 := by
                    simp only [hop, if_neg uh3.symm, ite_true, MR, if_neg hh3.2.2.2.2.2.2.2]
                  omega
                · subst v; simp [MR, hop, xu, fun h => (hsubR w₄ h).2.2.2.2 rfl, hh3.2.2.2.2.1.symm]
              · by_cases xR : R' x; · simp [MR, hop, xu, xv, xR]
                by_cases xh3 : x = h₃
                · subst x
                  have hh3_eq : hop B₁ u v h₃ = B₁ h₃ := by simp [hop, xu, xv]
                  have hlhs : MR (hop B₁ u v) h₃ = B₁ h₃ + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ := by
                    simp only [MR, if_neg xR, ite_true, hh3_eq, hE2_eq, hh2_eq, T1, hE1_eq, hq1_eq, hw1_eq, hEM_eq]
                  have hrhs : hop (MR B₁) u v h₃ = B₁ h₃ + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ := by
                    simp only [hop, if_neg xu, if_neg xv, MR, if_neg xR, ite_true]
                  omega
                by_cases xw4 : x = w₄; · subst x; simp [MR, hop, xu, xv, xR, xh3]
                simp [MR, xR, xh3, xw4]
            · by_cases u2 : U₂' u
              · have nuM : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 u2
                have uh2 : u ≠ h₂ := fun e => hh2.2.2.2.2.2.2.1 (e ▸ u2)
                have uh3 : u ≠ h₃ := fun e => hh3.2.2.2.2.2.2.1 (e ▸ u2)
                have hnv : ¬ R' v ∧ ¬ Mid v ∧ v ≠ q₁ ∧ v ≠ w₄ := by
                  rcases ex2 u v u2 huv with v2 | hv | hv
                  · exact ⟨disj2R v v2, fun m => m.2.2.2.2.2.2.1 v2, fun e => hq1.2.2.2.2.2.2.1 (e ▸ v2), (hsub2 v v2).2.2.2.2⟩
                  · subst v; exact ⟨hh2.2.2.2.2.2.2.2, fun m => m.2.2.2.2.2.2.2.2.2.1 rfl, dq1h2.symm, hh2.2.2.2.2.1⟩
                  · subst v; exact ⟨hh3.2.2.2.2.2.2.2, fun m => m.2.2.2.2.2.2.2.2.2.2 rfl, dq1h3.symm, hh3.2.2.2.2.1⟩
                have hEM_eq : EM (hop B₁ u v) = EM B₁ := by simp only [fM, if_neg nuM, if_neg hnv.2.1] at hEM_s; omega
                have hq1_eq : hop B₁ u v q₁ = B₁ q₁ := by simp [hop, Ne.symm uq1, hnv.2.2.1.symm]
                have hw4_eq : hop B₁ u v w₄ = B₁ w₄ := by simp [hop, hu_nw4.symm, hnv.2.2.2.symm]
                have hC_le : Core (hop B₁ u v) ≤ Core B₁ := by
                  have huC : wC u (B₁ u - 2) + 1 = wC u (B₁ u) := by simp [wC, u2]; omega
                  have hvC : wC v (B₁ v + 1) ≤ wC v (B₁ v) + 1 := by
                    rcases ex2 u v u2 huv with v2 | hv | hv
                    · simp [wC, v2]; omega
                    · subst v; simp [wC, hh2.2.2.2.2.2.2.1, hh2.2.2.2.2.2.2.2]
                    · subst v; simp [wC, hh3.2.2.2.2.2.2.1, hh3.2.2.2.2.2.2.2]
                  omega
                have hMR_h3 : hop B₁ u v h₃ + E2 (hop B₁ u v) + hop B₁ u v h₂ ≤ B₁ h₃ + E2 B₁ + B₁ h₂ := by
                  rcases ex2 u v u2 huv with v2 | hv | hv
                  · have hE2_le : E2 (hop B₁ u v) ≤ E2 B₁ := by simp only [f2, if_pos u2, if_pos v2] at hE2_s; omega
                    have vh2 : v ≠ h₂ := fun e => hh2.2.2.2.2.2.2.1 (e ▸ v2)
                    have vh3 : v ≠ h₃ := fun e => hh3.2.2.2.2.2.2.1 (e ▸ v2)
                    have hh : hop B₁ u v h₂ = B₁ h₂ ∧ hop B₁ u v h₃ = B₁ h₃ := by simp [hop, uh2.symm, vh2.symm, uh3.symm, vh3.symm]
                    omega
                  · subst v
                    have hE2_d : E2 (hop B₁ u h₂) + 1 = E2 B₁ := by simp only [f2, if_pos u2, if_neg hh2.2.2.2.2.2.2.1] at hE2_s; omega
                    have hh : hop B₁ u h₂ h₂ = B₁ h₂ + 1 ∧ hop B₁ u h₂ h₃ = B₁ h₃ := by simp [hop, uh2.symm, uh3.symm, dh23.symm]
                    omega
                  · subst v
                    have hE2_d : E2 (hop B₁ u h₃) + 1 = E2 B₁ := by simp only [f2, if_pos u2, if_neg hh3.2.2.2.2.2.2.1] at hE2_s; omega
                    have hh : hop B₁ u h₃ h₂ = B₁ h₂ ∧ hop B₁ u h₃ h₃ = B₁ h₃ + 1 := by simp [hop, uh2.symm, dh23, uh3.symm]
                    omega
                refine ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega, hcanR.less fun x => ?_⟩
                by_cases xR : R' x
                · have xu : x ≠ u := fun e => uR (e ▸ xR)
                  have xv : x ≠ v := fun e => hnv.1 (e ▸ xR)
                  simp [MR, hop, xR, xu, xv]
                · by_cases xh3 : x = h₃; · subst x; simp [MR, xR, T1, hE1_eq, hq1_eq, hw1_eq, hEM_eq]; omega
                  by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hw4_eq]
                  simp [MR, xR, xh3, xw4]
              · -- `u ∈ {h₂, h₃} ∪ Mid`! `wC u` drops by `≥ 2`!
                have hvw4 : v ≠ w₄ := by
                  by_cases uh2 : u = h₂; · exact (exh2 v (uh2 ▸ huv)).2.2.1
                  exact (exMid u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 u1 u2 uR uq1 uh2 huv).2.2
                have hw4_eq : hop B₁ u v w₄ = B₁ w₄ := by simp [hop, hu_nw4.symm, hvw4.symm]
                have huC : wC u (B₁ u - 2) + 2 ≤ wC u (B₁ u) := by
                  by_cases uh2 : u = h₂; · subst u; simp [wC, u2, uR]; omega
                  by_cases uh3 : u = h₃; · subst u; simp [wC, u2, uR, dh23.symm]; omega
                  have mu : Mid u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, u1, u2, uR, uq1, uh2, uh3⟩
                  simp [wC, u2, uR, uh2, uh3, mu]; omega
                have hPsi_Th : Psi (hop B₁ u v) ≤ Psi B₁ ∧ Th1 (hop B₁ u v) ≤ Th1 B₁ := by
                  by_cases vq1 : v = q₁
                  · subst v
                    have hvC := hwC_zero q₁ (.inr (.inl rfl))
                    have hC_d : Core (hop B₁ u q₁) + 2 ≤ Core B₁ := by omega
                    have hq1_eq : hop B₁ u q₁ q₁ = B₁ q₁ + 1 := by simp [hop, Ne.symm uq1]
                    exact ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega⟩
                  · have hq1_eq : hop B₁ u v q₁ = B₁ q₁ := by simp [hop, Ne.symm uq1, Ne.symm vq1]
                    have hC_le : Core (hop B₁ u v) ≤ Core B₁ := by have := hwC_bound v; omega
                    exact ⟨by dsimp only [Psi, T1]; omega, by dsimp only [Th1]; omega⟩
                refine ⟨hPsi_Th.1, hPsi_Th.2, ?_⟩
                -- Update `MR` for `u = h₃`, `u = h₂`, or `u ∈ Mid`!
                by_cases uh3 : u = h₃
                · subst u
                  have nMh3 : ¬ Mid h₃ := fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
                  by_cases vR : R' v
                  · have hv2 : ¬ U₂' v := fun h => disj2R v h vR
                    have hE2_eq : E2 (hop B₁ h₃ v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg hv2] at hE2_s; omega
                    have hEM_eq : EM (hop B₁ h₃ v) = EM B₁ := by simp only [fM, if_neg nMh3, if_neg (fun m : Mid v => m.2.2.2.2.2.2.2.1 vR)] at hEM_s; omega
                    have vq1 : v ≠ q₁ := fun e => hq1.2.2.2.2.2.2.2 (e ▸ vR)
                    have vh2 : v ≠ h₂ := fun e => hh2.2.2.2.2.2.2.2 (e ▸ vR)
                    have hh : hop B₁ h₃ v q₁ = B₁ q₁ ∧ hop B₁ h₃ v h₂ = B₁ h₂ := by simp [hop, dq1h3, vq1.symm, dh23, vh2.symm]
                    refine (hcanR.trans (can_of_step_6a0 (hop_step huv (by simp [MR, uR]; omega)))).less fun x => ?_
                    by_cases xh3 : x = h₃
                    · subst x
                      have hh3_eq : hop B₁ h₃ v h₃ = B₁ h₃ - 2 := by simp [hop]
                      have hlhs : MR (hop B₁ h₃ v) h₃ = B₁ h₃ - 2 + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ := by
                        simp only [MR, if_neg uR, ite_true, hh3_eq, hE2_eq, hh.2, T1, hE1_eq, hh.1, hw1_eq, hEM_eq]
                      have hrhs : hop (MR B₁) h₃ v h₃ = B₁ h₃ + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ - 2 := by
                        simp only [hop, ite_true, MR, if_neg uR]
                      omega
                    by_cases xv : x = v; · subst x; simp [MR, hop, vR, xh3]
                    by_cases xR : R' x; · simp [MR, hop, xR, xh3, xv]
                    by_cases xw4 : x = w₄; · subst x; simp [MR, hop, xR, xh3, xv]
                    simp [MR, xR, xh3, xw4]
                  · -- `h₃ → v ∉ R'`: `B h₃` drops `2`, at most ONE of `E2, B h₂, B q₁, EM` rises by `1`!
                    have hE2_le : E2 (hop B₁ h₃ v) ≤ E2 B₁ + (if U₂' v then 1 else 0) := by
                      by_cases v2 : U₂' v
                      · simp only [f2, if_neg u2, if_pos v2] at hE2_s; simp [v2]; omega
                      · simp only [f2, if_neg u2, if_neg v2] at hE2_s; simp [v2]; omega
                    have hEM_le : EM (hop B₁ h₃ v) ≤ EM B₁ + (if Mid v then 1 else 0) := by
                      have hfu : fM h₃ (B₁ h₃) = 0 ∧ fM h₃ (B₁ h₃ - 2) = 0 := by simp [fM, nMh3]
                      by_cases mv : Mid v
                      · have hfv : fM v (B₁ v + 1) ≤ fM v (B₁ v) + 1 := by simp [fM, mv]; omega
                        simp [mv]; omega
                      · have hfv : fM v (B₁ v) = 0 ∧ fM v (B₁ v + 1) = 0 := by simp [fM, mv]
                        simp [mv]; omega
                    have hsum_le : hop B₁ h₃ v h₃ + E2 (hop B₁ h₃ v) + hop B₁ h₃ v h₂ + (T1 (hop B₁ h₃ v) - 1) + EM (hop B₁ h₃ v) ≤
                        B₁ h₃ + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ := by
                      have hh3_d : hop B₁ h₃ v h₃ = B₁ h₃ - 2 := by simp [hop]
                      have hq_le : hop B₁ h₃ v q₁ ≤ B₁ q₁ + (if v = q₁ then 1 else 0) := by
                        by_cases e : v = q₁; · subst v; simp [hop, dq1h3]
                        · simp [hop, dq1h3, Ne.symm e]
                      have hh2_le : hop B₁ h₃ v h₂ ≤ B₁ h₂ + (if v = h₂ then 1 else 0) := by
                        by_cases e : v = h₂; · subst v; simp [hop, dh23]
                        · simp [hop, dh23, Ne.symm e]
                      have hdisj : (if U₂' v then 1 else 0) + (if v = h₂ then 1 else 0) + (if v = q₁ then 1 else 0) + (if Mid v then 1 else 0) ≤ 1 := by
                        by_cases v2 : U₂' v
                        · have n1 : v ≠ h₂ := fun e => hh2.2.2.2.2.2.2.1 (e ▸ v2)
                          have n2 : v ≠ q₁ := fun e => hq1.2.2.2.2.2.2.1 (e ▸ v2)
                          have n3 : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 v2
                          simp [v2, n1, n2, n3]
                        · by_cases vh2 : v = h₂
                          · subst v; have n3 : ¬ Mid h₂ := fun m => m.2.2.2.2.2.2.2.2.2.1 rfl
                            simp [v2, dq1h2.symm, n3]
                          · by_cases vq1 : v = q₁
                            · subst v; have n3 : ¬ Mid q₁ := fun m => m.2.2.2.2.2.2.2.2.1 rfl
                              simp [v2, vh2, n3]
                            · by_cases mv : Mid v <;> simp [v2, vh2, vq1, mv]
                      dsimp only [T1]; omega
                    refine hcanR.less fun x => ?_
                    by_cases xR : R' x
                    · have xh : x ≠ h₃ := fun e => uR (e ▸ xR)
                      have xv : x ≠ v := fun e => vR (e ▸ xR)
                      simp [MR, hop, xR, xh, xv]
                    · by_cases xh3 : x = h₃; · subst x; simp [MR, xR]; omega
                      by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hw4_eq]
                      simp [MR, xR, xh3, xw4]
                · -- `u ∈ {h₂} ∪ Mid`: `v ∉ R'`!
                  have hvR : ¬ R' v := fun vR => by
                    by_cases uh2 : u = h₂; · exact (exh2 v (uh2 ▸ huv)).2.2.2.2.2 vR
                    rcases exR v u vR (G.symm huv) with uR' | hu | hu
                    · exact uR uR'
                    · exact uh3 hu
                    · exact hu_nw4 hu
                  -- Show `MR h₃` is non-increasing!
                  have hMR_h3 : hop B₁ u v h₃ + E2 (hop B₁ u v) + hop B₁ u v h₂ + (T1 (hop B₁ u v) - 1) + EM (hop B₁ u v) ≤
                      B₁ h₃ + E2 B₁ + B₁ h₂ + (T1 B₁ - 1) + EM B₁ := by
                    by_cases uh2 : u = h₂
                    · subst u
                      have hex := exh2 v huv
                      have hh2_d : hop B₁ h₂ v h₂ = B₁ h₂ - 2 := by simp [hop]
                      have hq_eq : hop B₁ h₂ v q₁ = B₁ q₁ := by simp [hop, dq1h2, hex.2.2.2.1.symm]
                      have hh3_le : hop B₁ h₂ v h₃ ≤ B₁ h₃ + 1 := by
                        by_cases e : v = h₃; · subst v; simp [hop, dh23.symm]
                        · simp [hop, dh23.symm, Ne.symm e]
                      have hE2_le : E2 (hop B₁ h₂ v) ≤ E2 B₁ + (if U₂' v then 1 else 0) := by
                        by_cases v2 : U₂' v
                        · simp only [f2, if_neg u2, if_pos v2] at hE2_s; simp [v2]; omega
                        · simp only [f2, if_neg u2, if_neg v2] at hE2_s; simp [v2]; omega
                      have hEM_le : EM (hop B₁ h₂ v) ≤ EM B₁ + (if Mid v then 1 else 0) := by
                        have nmh2 : ¬ Mid h₂ := fun m => m.2.2.2.2.2.2.2.2.2.1 rfl
                        have hfu : fM h₂ (B₁ h₂) = 0 ∧ fM h₂ (B₁ h₂ - 2) = 0 := by simp [fM, nmh2]
                        by_cases mv : Mid v
                        · have hfv : fM v (B₁ v + 1) ≤ fM v (B₁ v) + 1 := by simp [fM, mv]; omega
                          simp [mv]; omega
                        · have hfv : fM v (B₁ v) = 0 ∧ fM v (B₁ v + 1) = 0 := by simp [fM, mv]
                          simp [mv]; omega
                      have hdisj : (if v = h₃ then 1 else 0) + (if U₂' v then 1 else 0) + (if Mid v then 1 else 0) ≤ 1 := by
                        by_cases vh3 : v = h₃
                        · subst v; have nmh3 : ¬ Mid h₃ := fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
                          simp [hh3.2.2.2.2.2.2.1, nmh3]
                        · by_cases v2 : U₂' v
                          · have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 v2
                            simp [vh3, v2, nmv]
                          · by_cases mv : Mid v <;> simp [vh3, v2, mv]
                      have hh3_le' : hop B₁ h₂ v h₃ ≤ B₁ h₃ + (if v = h₃ then 1 else 0) := by
                        by_cases e : v = h₃; · subst v; simp [hop, dh23.symm]
                        · simp [hop, dh23.symm, Ne.symm e]
                      dsimp only [T1]; omega
                    · -- `u ∈ Mid`: `EM` drops by `≥ 1` (if `v ∉ Mid`), OR stays `≤ EM` (if `v ∈ Mid`)!
                      have mu : Mid u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, u1, u2, uR, uq1, uh2, uh3⟩
                      have hv2 : ¬ U₂' v := fun v2 => by
                        rcases ex2 v u v2 (G.symm huv) with u2' | hu | hu
                        · exact u2 u2'
                        · exact uh2 hu
                        · exact uh3 hu
                      have hE2_eq : E2 (hop B₁ u v) = E2 B₁ := by simp only [f2, if_neg u2, if_neg hv2] at hE2_s; omega
                      have hfu : fM u (B₁ u - 2) + 1 ≤ fM u (B₁ u) := by simp [fM, mu]; omega
                      by_cases mv : Mid v
                      · have hfv : fM v (B₁ v + 1) ≤ fM v (B₁ v) + 1 := by simp [fM, mv]; omega
                        have hEM_le : EM (hop B₁ u v) ≤ EM B₁ := by omega
                        have hh : hop B₁ u v h₃ = B₁ h₃ ∧ hop B₁ u v h₂ = B₁ h₂ ∧ hop B₁ u v q₁ = B₁ q₁ := by
                          simp [hop, Ne.symm uh3, mv.2.2.2.2.2.2.2.2.2.2.symm, Ne.symm uh2, mv.2.2.2.2.2.2.2.2.2.1.symm, Ne.symm uq1, mv.2.2.2.2.2.2.2.2.1.symm]
                        dsimp only [T1]; omega
                      · have hfv : fM v (B₁ v) = 0 ∧ fM v (B₁ v + 1) = 0 := by simp [fM, mv]
                        have hEM_d : EM (hop B₁ u v) + 1 ≤ EM B₁ := by omega
                        have hh3_le : hop B₁ u v h₃ ≤ B₁ h₃ + (if v = h₃ then 1 else 0) := by
                          by_cases e : v = h₃; · subst v; simp [hop, Ne.symm uh3]
                          · simp [hop, Ne.symm uh3, Ne.symm e]
                        have hh2_le : hop B₁ u v h₂ ≤ B₁ h₂ + (if v = h₂ then 1 else 0) := by
                          by_cases e : v = h₂; · subst v; simp [hop, Ne.symm uh2]
                          · simp [hop, Ne.symm uh2, Ne.symm e]
                        have hq1_le : hop B₁ u v q₁ ≤ B₁ q₁ + (if v = q₁ then 1 else 0) := by
                          by_cases e : v = q₁; · subst v; simp [hop, Ne.symm uq1]
                          · simp [hop, Ne.symm uq1, Ne.symm e]
                        have hdisj : (if v = h₃ then 1 else 0) + (if v = h₂ then 1 else 0) + (if v = q₁ then 1 else 0) ≤ 1 := by
                          by_cases e1 : v = h₃; · subst v; simp [dh23.symm, dq1h3.symm]
                          by_cases e2 : v = h₂; · subst v; simp [e1, dq1h2.symm]
                          by_cases e3 : v = q₁
                          · simp only [if_neg e1, if_neg e2, if_pos e3]; omega
                          · simp only [if_neg e1, if_neg e2, if_neg e3]; omega
                        dsimp only [T1]; omega
                  refine hcanR.less fun x => ?_
                  by_cases xR : R' x
                  · have xu : x ≠ u := fun e => uR (e ▸ xR)
                    have xv : x ≠ v := fun e => hvR (e ▸ xR)
                    simp [MR, hop, xR, xu, xv]
                  · by_cases xh3 : x = h₃; · subst x; simp [MR, xR]; omega
                    by_cases xw4 : x = w₄; · subst x; simp [MR, xR, xh3, hw4_eq]
                    simp [MR, xR, xh3, xw4]
      have hPsi' : Psi (hop B₁ u v) ≤ 3 := Nat.le_trans hstep.1 hPsi
      have hTh1' : Th1 (hop B₁ u v) ≤ 3 := Nat.le_trans hstep.2.1 hTh1
      have hbw4' : hop B₁ u v w₄ ≤ 1 := by
        apply Classical.byContradiction; intro h2
        refine hno4 (Can.deliver.1 (hstep.2.2.less fun x => ?_))
        by_cases xw : x = w₄
        · subst x; have nrw : ¬ R' w₄ := fun h => (hsubR w₄ h).2.2.2.2 rfl
          simp [MR, single, nrw, hh3.2.2.2.2.1.symm]; omega
        · simp [single, xw]
      exact ⟨hbr', by dsimp only [Th1] at hTh1'; omega, by dsimp only [Psi, Core] at hPsi'; omega,
        by dsimp only [Psi, Core] at hPsi'; omega, hbw4', hPsi', hTh1', hstep.2.2⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1
  omega

/-! ## Section 2: `structure FFHH`, Basic Helpers, and `win_K_plus_w1` -/

/-- Canonical data for Shape `6A` (`FFHH`: 6 pairs, 5 even sites, `FillFree`, 2 full + 2 half groups). -/
structure FFHH (G : Graph V) (r : V) (C : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  root : C r = 0
  ff : FillFree G C
  w₁ : V
  w₂ : V
  w₃ : V
  w₄ : V
  h₁ : V
  h₂ : V
  h₃ : V
  h₄ : V
  P₁ : Board V
  P₂ : Board V
  x₃ : V
  x₄ : V
  f₁ : FullAt G r C P₁ h₁ w₁
  f₂ : FullAt G r C P₂ h₂ w₂
  disjP12 : ∀ v, 1 ≤ P₁ v → P₂ v = 0
  x₃h₃ : G.adj x₃ h₃
  h₃w₃ : G.adj h₃ w₃
  ch₃ : C h₃ = 1
  door₃ : Exit G r C w₃
  x₄h₄ : G.adj x₄ h₄
  h₄w₄ : G.adj h₄ w₄
  ch₄ : C h₄ = 1
  door₄ : Exit G r C w₄
  dw₁₂ : w₁ ≠ w₂
  dw₁₃ : w₁ ≠ w₃
  dw₁₄ : w₁ ≠ w₄
  dw₂₃ : w₂ ≠ w₃
  dw₂₄ : w₂ ≠ w₄
  dw₃₄ : w₃ ≠ w₄
  dh₁₂ : h₁ ≠ h₂
  dh₁₃ : h₁ ≠ h₃
  dh₁₄ : h₁ ≠ h₄
  dh₂₃ : h₂ ≠ h₃
  dh₂₄ : h₂ ≠ h₄
  dh₃₄ : h₃ ≠ h₄
  dx₃₄ : x₃ ≠ x₄
  h₁_nr : ¬ G.adj h₁ r
  h₂_nr : ¬ G.adj h₂ r
  h₃_nr : ¬ G.adj h₃ r
  h₄_nr : ¬ G.adj h₄ r
  h₁_nw : ∀ w, (w = w₂ ∨ w = w₃ ∨ w = w₄) → ¬ G.adj h₁ w
  h₂_nw : ∀ w, (w = w₁ ∨ w = w₃ ∨ w = w₄) → ¬ G.adj h₂ w
  h₃_nw : ∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₄) → ¬ G.adj h₃ w
  h₄_nw : ∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₃) → ¬ G.adj h₄ w
  only_zero : ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄
  cover : ∀ v, onSet (fun x => C x % 2 = 1) v + P₁ v + P₂ v + single x₃ 2 v + single x₄ 2 v ≤ C v

namespace FFHH
variable {C : Board V} (D : FFHH G r C)

abbrev O (_ : FFHH G r C) (v : V) : Prop := C v % 2 = 1
abbrev K (D : FFHH G r C) (v : V) : Prop := Join G D.O D.h₁ v
abbrev AllD (D : FFHH G r C) (v : V) : Prop := v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄

theorem not_O_iff_zero (v : V) : ¬ D.O v ↔ C v = 0 := by
  have := D.ff.1 v; simp only [O]; omega

theorem O_h₁ : D.O D.h₁ := by simp [O, D.f₁.hub]
theorem O_h₂ : D.O D.h₂ := by simp [O, D.f₂.hub]
theorem O_h₃ : D.O D.h₃ := by simp [O, D.ch₃]
theorem O_h₄ : D.O D.h₄ := by simp [O, D.ch₄]
theorem O_x₃ : D.O D.x₃ := by
  have hc := D.cover D.x₃; have ho := D.ff.1 D.x₃; simp only [single, if_true] at hc; simp only [O]; omega
theorem O_x₄ : D.O D.x₄ := by
  have hc := D.cover D.x₄; have ho := D.ff.1 D.x₄; simp only [single, if_true] at hc; simp only [O]; omega

theorem w_ne_r : D.w₁ ≠ r ∧ D.w₂ ≠ r ∧ D.w₃ ≠ r ∧ D.w₄ ≠ r :=
  ⟨fun e => G.irrefl _ (e ▸ D.f₁.door.1), fun e => G.irrefl _ (e ▸ D.f₂.door.1),
   fun e => G.irrefl _ (e ▸ D.door₃.1), fun e => G.irrefl _ (e ▸ D.door₄.1)⟩

theorem allD_adj_r {d : V} (hd : D.AllD d) : G.adj d r := by
  rcases hd with e | e | e | e <;> subst d
  · exact D.f₁.door.1
  · exact D.f₂.door.1
  · exact D.door₃.1
  · exact D.door₄.1

theorem allD_zero {d : V} (hd : D.AllD d) : C d = 0 := by
  rcases hd with e | e | e | e <;> subst d
  · exact D.f₁.door.2
  · exact D.f₂.door.2
  · exact D.door₃.2
  · exact D.door₄.2

theorem allD_nr : ¬ D.AllD r := fun h => G.irrefl _ (D.allD_adj_r h)

theorem O_ne_r_w {v : V} (hv : D.O v) : v ≠ r ∧ v ≠ D.w₁ ∧ v ≠ D.w₂ ∧ v ≠ D.w₃ ∧ v ≠ D.w₄ := by
  refine ⟨fun e => by rw [e] at hv; simp [O, D.root] at hv,
    fun e => by rw [e] at hv; have := D.f₁.door.2; unfold O at hv; omega,
    fun e => by rw [e] at hv; have := D.f₂.door.2; unfold O at hv; omega,
    fun e => by rw [e] at hv; have := D.door₃.2; unfold O at hv; omega,
    fun e => by rw [e] at hv; have := D.door₄.2; unfold O at hv; omega⟩

theorem sites_allD : sites G D.AllD ≤ 4 := by
  classical
  have h1 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄)
  have h2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃ ∨ v = D.w₄)
  have h3 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄)
  have := sites_eq_one_6a (G := G) D.w₁; have := sites_eq_one_6a (G := G) D.w₂
  have := sites_eq_one_6a (G := G) D.w₃; have := sites_eq_one_6a (G := G) D.w₄
  unfold AllD; omega

theorem deliver_of_can (_ : FFHH G r C) {A B : Board V} (hA : Can G A (single r 1)) (hB : Can G B (single r 1))
    (hle : ∀ v, A v + B v ≤ C v) : Delivers G C r 2 :=
  delivers_mono (G := G) hle (LeafFiveProof.can_two_wins hA hB)

def swap12 : FFHH G r C where
  up := D.up; conn := D.conn; root := D.root; ff := D.ff
  w₁ := D.w₂; w₂ := D.w₁; w₃ := D.w₃; w₄ := D.w₄
  h₁ := D.h₂; h₂ := D.h₁; h₃ := D.h₃; h₄ := D.h₄
  P₁ := D.P₂; P₂ := D.P₁; x₃ := D.x₃; x₄ := D.x₄
  f₁ := D.f₂; f₂ := D.f₁
  disjP12 := fun v hv => Classical.byContradiction fun hn => by have := D.disjP12 v (by omega); omega
  x₃h₃ := D.x₃h₃; h₃w₃ := D.h₃w₃; ch₃ := D.ch₃; door₃ := D.door₃
  x₄h₄ := D.x₄h₄; h₄w₄ := D.h₄w₄; ch₄ := D.ch₄; door₄ := D.door₄
  dw₁₂ := D.dw₁₂.symm; dw₁₃ := D.dw₂₃; dw₁₄ := D.dw₂₄; dw₂₃ := D.dw₁₃; dw₂₄ := D.dw₁₄; dw₃₄ := D.dw₃₄
  dh₁₂ := D.dh₁₂.symm; dh₁₃ := D.dh₂₃; dh₁₄ := D.dh₂₄; dh₂₃ := D.dh₁₃; dh₂₄ := D.dh₁₄; dh₃₄ := D.dh₃₄
  dx₃₄ := D.dx₃₄
  h₁_nr := D.h₂_nr; h₂_nr := D.h₁_nr; h₃_nr := D.h₃_nr; h₄_nr := D.h₄_nr
  h₁_nw := D.h₂_nw; h₂_nw := D.h₁_nw
  h₃_nw := fun w hw => D.h₃_nw w (by rcases hw with h | h | h <;> simp [h])
  h₄_nw := fun w hw => D.h₄_nw w (by rcases hw with h | h | h <;> simp [h])
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega

def swap34 : FFHH G r C where
  up := D.up; conn := D.conn; root := D.root; ff := D.ff
  w₁ := D.w₁; w₂ := D.w₂; w₃ := D.w₄; w₄ := D.w₃
  h₁ := D.h₁; h₂ := D.h₂; h₃ := D.h₄; h₄ := D.h₃
  P₁ := D.P₁; P₂ := D.P₂; x₃ := D.x₄; x₄ := D.x₃
  f₁ := D.f₁; f₂ := D.f₂; disjP12 := D.disjP12
  x₃h₃ := D.x₄h₄; h₃w₃ := D.h₄w₄; ch₃ := D.ch₄; door₃ := D.door₄
  x₄h₄ := D.x₃h₃; h₄w₄ := D.h₃w₃; ch₄ := D.ch₃; door₄ := D.door₃
  dw₁₂ := D.dw₁₂; dw₁₃ := D.dw₁₄; dw₁₄ := D.dw₁₃; dw₂₃ := D.dw₂₄; dw₂₄ := D.dw₂₃; dw₃₄ := D.dw₃₄.symm
  dh₁₂ := D.dh₁₂; dh₁₃ := D.dh₁₄; dh₁₄ := D.dh₁₃; dh₂₃ := D.dh₂₄; dh₂₄ := D.dh₂₃; dh₃₄ := D.dh₃₄.symm
  dx₃₄ := D.dx₃₄.symm
  h₁_nr := D.h₁_nr; h₂_nr := D.h₂_nr; h₃_nr := D.h₄_nr; h₄_nr := D.h₃_nr
  h₁_nw := fun w hw => D.h₁_nw w (by rcases hw with h | h | h <;> simp [h])
  h₂_nw := fun w hw => D.h₂_nw w (by rcases hw with h | h | h <;> simp [h])
  h₃_nw := D.h₄_nw; h₄_nw := D.h₃_nw
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega

/-- Split any `FullAt` pair board `P` (`mass = 4`, even) into `single a 2 ⊞ single b 2` (allowing `a = b`). -/
theorem full_two_pairs (_ : FFHH G r C) {P : Board V} {h w : V} (f : FullAt G r C P h w) :
    ∃ a b, G.adj a h ∧ G.adj b h ∧ ∀ v, P v = single a 2 v + single b 2 v := by
  classical
  obtain ⟨a, pa, ah⟩ := LeafFiveProof.full_some_pair f
  by_cases h4 : 4 ≤ P a
  · refine ⟨a, a, ah, ah, fun v => ?_⟩
    by_cases e : v = a
    · subst v
      have hle := le_total_of_mem (f := P) (G.complete a)
      have h4' : mass G P = 4 := f.four
      unfold mass at h4'; simp [single]; omega
    · apply Classical.byContradiction; intro hne
      have hle : total G.verts (fun x => if x = a then P a else if x = v then P v else 0) ≤ total G.verts P :=
        total_le_total fun x _ => by
          by_cases xa : x = a; · subst x; simp
          by_cases xv : x = v; · subst x; simp [xa]
          simp [xa, xv]
      have hsum : total G.verts (fun x => if x = a then P a else if x = v then P v else 0) = P a + P v := by
        have hc : total G.verts (fun x => if x = a then P a else if x = v then P v else 0) =
            total G.verts (fun x => (if x = a then P a else 0) + (if x = v then P v else 0)) :=
          total_congr fun x _ => by by_cases xa : x = a <;> by_cases xv : x = v <;> simp [xa, xv, e, Ne.symm e]
        rw [hc, total_add, total_ite_eq G.nodup (G.complete a), total_ite_eq G.nodup (G.complete v)]
      have h4' : total G.verts P = 4 := f.four
      simp [single, e] at hne; omega
  · have pa2 : P a = 2 := by have := f.even a; omega
    let P' : Board V := fun v => if v = a then 0 else P v
    have hstep := total_step_one_6a0 G.verts P' P G.nodup (G.complete a) (fun x _ xa => by simp [P', xa])
    have hPa : P' a = 0 := by simp [P']
    have h4' : total G.verts P = 4 := f.four
    have hm' : total G.verts P' = 2 := by omega
    have hex : ∃ b, 1 ≤ P' b := by
      apply Classical.byContradiction; intro no
      have h0 : total G.verts P' = 0 := (total_congr fun x _ => by
        have : ¬ 1 ≤ P' x := fun h => no ⟨x, h⟩; omega).trans (total_zero_6a0 G.verts)
      omega
    obtain ⟨b, pb'⟩ := hex
    have ba : b ≠ a := fun e => by rw [e, hPa] at pb'; omega
    have pb2 : 2 ≤ P b := by simp [P', ba] at pb'; have := f.even b; omega
    have bh : G.adj b h := f.near b (by omega)
    have hle : ∀ v, single a 2 v + single b 2 v ≤ P v := fun v => by
      by_cases e1 : v = a; · subst v; simp [single, ba.symm]; omega
      by_cases e2 : v = b; · subst v; simp [single, e1]; omega
      simp [single, e1, e2]
    have hms : total G.verts (fun v => single a 2 v + single b 2 v) = total G.verts P := by
      rw [total_add]
      have m1 : total G.verts (single a 2) = 2 := mass_single (G := G) a 2
      have m2 : total G.verts (single b 2) = 2 := mass_single (G := G) b 2
      omega
    refine ⟨a, b, ah, bh, fun v => ?_⟩
    apply Classical.byContradiction; intro hne
    have hlt : single a 2 v + single b 2 v < P v := by have := hle v; omega
    have hbig : total G.verts (fun x => single a 2 x + single b 2 x + if x = v then 1 else 0) ≤ total G.verts P :=
      total_le_total fun x _ => by
        by_cases e : x = v; · subst x; simp; omega
        · simp [e]; exact hle x
    rw [total_add, total_ite_eq G.nodup (G.complete v) 1] at hbig; omega

theorem K_h₁ : D.K D.h₁ := .refl D.O_h₁
theorem K_conn : ∀ a b, D.K a → D.K b → Join G D.K a b := fun a b ha hb =>
  Join.in_comp (ha.symm.trans hb) ha
theorem sP₁_O : ∀ v, 1 ≤ D.P₁ v → D.O v := fun v hv => by
  have := D.f₁.le v; have := D.ff.1 v; simp [O]; omega
theorem sP₂_O : ∀ v, 1 ≤ D.P₂ v → D.O v := fun v hv => by
  have := D.f₂.le v; have := D.ff.1 v; simp [O]; omega
theorem sP₁_K : ∀ v, 1 ≤ D.P₁ v → D.K v := fun v hv =>
  D.K_h₁.tail (G.symm (D.f₁.near v hv)) (D.sP₁_O v hv)
theorem sP₂_K (j12 : D.K D.h₂) : ∀ v, 1 ≤ D.P₂ v → D.K v := fun v hv =>
  j12.tail (G.symm (D.f₂.near v hv)) (D.sP₂_O v hv)

theorem K_joined_win (j12 : D.K D.h₂) : Can G (onSet D.K ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
  obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
  have jx12 : Join G D.K x₁ D.h₂ := D.K_conn x₁ D.h₂ (D.sP₁_K x₁ (by omega)) j12
  exact (LeafFiveProof.full_win_with_extra D.f₂ jx12).more fun v => by
    by_cases e : v = x₁; · subst v; simp [addBoard, single]; omega
    · simp [addBoard, single, e]

/-- **Reusable pigeonhole win (`two_full_win_rest`):**
    Any `K_rest ⊆ K \ {c}` holding `h₁, h₂, P₁, P₂`, whose ONLY exits are `{c, r} ∪ AllD` (`|AllD| ≤ 4`),
    with BOTH `K₁ := Join G K_rest h₁` and `K₂ := Join G K_rest h₂` touching `c` (when disconnected),
    UNCONDITIONALLY delivers `1` pebble to `r` via `onSet K_rest ⊞ P₁ ⊞ P₂`! -/
theorem two_full_win_rest {K_rest : V → Prop} {c : V}
    (sub : ∀ v, K_rest v → D.K v) (nc : ¬ K_rest c) (cr : c ≠ r)
    (h₁R : K_rest D.h₁) (h₂R : K_rest D.h₂)
    (sP₁ : ∀ v, 1 ≤ D.P₁ v → K_rest v) (sP₂ : ∀ v, 1 ≤ D.P₂ v → K_rest v)
    (ex : ∀ u v, K_rest u → G.adj u v → K_rest v ∨ v = c ∨ v = r ∨ D.AllD v)
    (c_hit1 : ∃ z, Join G K_rest D.h₁ z ∧ G.adj z c)
    (c_hit2 : ∃ z, Join G K_rest D.h₂ z ∧ G.adj c z) :
    Can G (onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
  classical
  by_cases j12 : Join G K_rest D.h₁ D.h₂
  · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
    have jx12 : Join G K_rest x₁ D.h₂ := ((Join.refl (sP₁ x₁ (by omega))).tail x₁h₁ h₁R).trans j12
    exact (LeafFiveProof.full_win_with_extra D.f₂ jx12).more fun v => by
      by_cases e : v = x₁; · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  let K₁ : V → Prop := Join G K_rest D.h₁
  let K₂ : V → Prop := Join G K_rest D.h₂
  have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => j12 (a.trans b.symm)
  obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
  obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
  have x1K1 : K₁ x₁ := (Join.refl h₁R).tail (G.symm x₁h₁) (sP₁ x₁ (by omega))
  have x2K2 : K₂ x₂ := (Join.refl h₂R).tail (G.symm x₂h₂) (sP₂ x₂ (by omega))
  have nr1 : ¬ K₁ r := fun h => (D.O_ne_r_w (sub r h.last).last).1 rfl
  have nr2 : ¬ K₂ r := fun h => (D.O_ne_r_w (sub r h.last).last).1 rfl
  by_cases r1 : ∃ u, K₁ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := r1
    exact (LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1K1.symm.trans hu) x1K1) ur nr1).more fun v => by
      by_cases k : K₁ v; · simp [addBoard, onSet, K₁, k, k.last]
      · simp [addBoard, onSet, K₁, k]; omega
  by_cases r2 : ∃ u, K₂ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := r2
    exact (LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hu) x2K2) ur nr2).more fun v => by
      by_cases k : K₂ v; · simp [addBoard, onSet, K₂, k, k.last]
      · simp [addBoard, onSet, K₂, k]
  by_cases sh : ∃ d, D.AllD d ∧ (∃ u, K₁ u ∧ G.adj u d) ∧ (∃ u, K₂ u ∧ G.adj u d)
  · obtain ⟨d, hd, ⟨u₁, hu₁, u₁d⟩, ⟨u₂, hu₂, u₂d⟩⟩ := sh
    have nd1 : ¬ K₁ d := fun h => by have := (sub d h.last).last; have := D.allD_zero hd; unfold O at this; omega
    have nd2 : ¬ K₂ d := fun h => by have := (sub d h.last).last; have := D.allD_zero hd; unfold O at this; omega
    have s1 := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1K1.symm.trans hu₁) x1K1) u₁d nd1
    have s2 := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hu₂) x2K2) u₂d nd2
    refine (LeafFiveProof.can_join_door (D.allD_adj_r hd) s1 s2).more fun v => ?_
    have hon : onSet K₁ v + onSet K₂ v ≤ onSet K_rest v := by
      by_cases k1 : K₁ v; · simp [onSet, k1, disj12 v k1, k1.last]
      by_cases k2 : K₂ v; · simp [onSet, k1, k2, k2.last]
      simp [onSet, k1, k2]
    dsimp only [K₁, K₂] at hon; simp only [addBoard]; omega
  let D₁ : V → Prop := fun d => D.AllD d ∧ ∃ u, K₁ u ∧ G.adj u d
  let D₂ : V → Prop := fun d => D.AllD d ∧ ∃ u, K₂ u ∧ G.adj u d
  have hsumD : sites G D₁ + sites G D₂ ≤ 4 := by
    have h12 : sites G D₁ + sites G D₂ = sites G (fun d => D₁ d ∨ D₂ d) := by
      unfold sites; rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases a : D₁ v
      · have nb : ¬ D₂ v := fun b => sh ⟨v, a.1, a.2, b.2⟩
        simp [a, nb]
      · by_cases b : D₂ v <;> simp [a, b]
    have hle : sites G (fun d => D₁ d ∨ D₂ d) ≤ sites G D.AllD :=
      sites_mono fun v hv => hv.elim (fun a => a.1) (fun b => b.1)
    have := D.sites_allD; omega
  have win_via_L1 : ∀ (Kₐ K_b : V → Prop) (Pₐ P_b : Board V) (hₐ wₐ h_b w_b : V)
      (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
      (subA : ∀ v, Kₐ v → K_rest v) (subB : ∀ v, K_b v → K_rest v)
      (disjAB : ∀ v, Kₐ v → ¬ K_b v) (suppA : ∀ v, 1 ≤ Pₐ v → Kₐ v)
      (nrA : ¬ Kₐ r) (noRA : ∀ u, Kₐ u → ¬ G.adj u r)
      (exA : ∀ u v, Kₐ u → G.adj u v → Kₐ v ∨ v = c ∨ (D.AllD v ∧ ∃ u', Kₐ u' ∧ G.adj u' v))
      (fewA : sites G (fun d => D.AllD d ∧ ∃ u', Kₐ u' ∧ G.adj u' d) ≤ 2)
      (h_bB : K_b h_b) (connB : ∀ v, K_b v → Join G K_b v h_b)
      (cB : ∃ z, K_b z ∧ G.adj c z),
      Can G (onSet K_rest ⊞ Pₐ ⊞ P_b) (single r 1) := by
    intro Kₐ K_b Pₐ P_b hₐ wₐ h_b w_b fa fb subA subB disjAB suppA nrA noRA exA fewA h_bB connB ⟨z_b, hz_b, cz_b⟩
    let D' : V → Prop := fun v => v = c ∨ (D.AllD v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
    have dr' : ¬ D' r := fun h => h.elim cr.symm (fun a => D.allD_nr a.1)
    have disjA : ∀ v, Kₐ v → ¬ D' v := fun v kv hd => hd.elim
      (fun e => nc (e ▸ subA v kv))
      (fun a => by have := (sub v (subA v kv)).last; have := D.allD_zero a.1; unfold O at this; omega)
    have fewD' : sites G D' ≤ 3 := by
      have h := sites_or (G := G) (fun v => v = c) (fun v => D.AllD v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
      have sc : sites G (fun v => v = c) = 1 := sites_eq_one_6a (G := G) c
      dsimp only [D']; omega
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrA dr' disjA exA
      (fun v hv => suppA v (by omega)) (Nat.le_of_eq (half_four_6a0 fa.four fa.even).symm) fewD'
    have hcan : Can G (onSet Kₐ ⊞ Pₐ) (single d 2) := (Can.deliver.2 hdel).more fun v => by
      have ev := fa.even v; simp only [addBoard]; omega
    rcases hd with e | ⟨hd_all, _⟩
    · subst d
      have step : Can G (onSet K_b ⊞ P_b ⊞ single c 2) (single r 1) :=
        (((Can.move cz_b).left (onSet K_b ⊞ P_b)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra fb (connB z_b hz_b)).more fun v => by simp only [addBoard]; omega)
      refine ((hcan.left (onSet K_b ⊞ P_b)).trans (step.more fun v => by simp only [addBoard]; omega)).more fun v => ?_
      have hon : onSet Kₐ v + onSet K_b v ≤ onSet K_rest v := by
        by_cases a : Kₐ v; · simp [onSet, a, disjAB v a, subA v a]
        by_cases b : K_b v; · simp [onSet, a, b, subB v b]
        simp [onSet, a, b]
      simp only [addBoard]; omega
    · exact (hcan.trans (Can.move (D.allD_adj_r hd_all))).more fun v => by
        by_cases a : Kₐ v; · simp [addBoard, onSet, a, subA v a]
        · simp [addBoard, onSet, a]; omega
  by_cases h1 : sites G D₁ ≤ 2
  · obtain ⟨z₂, jz₂, cz₂⟩ := c_hit2
    refine win_via_L1 K₁ K₂ D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂
      (fun _ j => j.last) (fun _ j => j.last) disj12
      (fun v hv => (Join.refl h₁R).tail (G.symm (D.f₁.near v hv)) (sP₁ v hv))
      nr1 (fun u hu ur => r1 ⟨u, hu, ur⟩) (fun u v hu uv => ?_) h1 (.refl h₂R)
      (fun v j => Join.in_comp j.symm j) ⟨z₂, jz₂, cz₂⟩
    rcases ex u v hu.last uv with kr | e | e | hd
    · exact .inl (hu.tail uv kr)
    · exact .inr (.inl e)
    · exact absurd ⟨u, hu, e ▸ uv⟩ r1
    · exact .inr (.inr ⟨hd, u, hu, uv⟩)
  · obtain ⟨z₁, jz₁, z₁c⟩ := c_hit1
    have h2 : sites G D₂ ≤ 2 := by omega
    refine (win_via_L1 K₂ K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁
      (fun _ j => j.last) (fun _ j => j.last) (fun v a b => disj12 v b a)
      (fun v hv => (Join.refl h₂R).tail (G.symm (D.f₂.near v hv)) (sP₂ v hv))
      nr2 (fun u hu ur => r2 ⟨u, hu, ur⟩) (fun u v hu uv => ?_) h2 (.refl h₁R)
      (fun v j => Join.in_comp j.symm j) ⟨z₁, jz₁, G.symm z₁c⟩).more fun v => by simp only [addBoard]; omega
    rcases ex u v hu.last uv with kr | e | e | hd
    · exact .inl (hu.tail uv kr)
    · exact .inr (.inl e)
    · exact absurd ⟨u, hu, e ▸ uv⟩ r2
    · exact .inr (.inr ⟨hd, u, hu, uv⟩)

/-- **Reusable `K ⊞ single w₁ 1` win (`win_K_plus_w1`):**
    If `h₁, h₂ ∈ K`, `h₃, h₄ ∉ K`, and some `S_p ⊆ O \ K` (with `P₃₄` disjoint from `K`)
    delivers `1` pebble to `w₁`, then `Delivers G C r 2`! Works even for a stack `a₁ = b₁`! -/
theorem win_K_plus_w1 (j12 : D.K D.h₂) (nh₃ : ¬ D.K D.h₃) (nh₄ : ¬ D.K D.h₄)
    {S_p : V → Prop} (disjK : ∀ v, D.K v → ¬ S_p v) (subO : ∀ v, S_p v → D.O v)
    (s1 : Can G (onSet S_p ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.w₁ 1)) : Delivers G C r 2 := by
  classical
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  have a1K : D.K a₁ := D.sP₁_K a₁ (by rw [hP₁ a₁]; simp [single]; omega)
  have b1K : D.K b₁ := D.sP₁_K b₁ (by rw [hP₁ b₁]; simp [single])
  have a1_nh1 : a₁ ≠ D.h₁ := fun e => G.irrefl _ (e ▸ ha₁)
  have b1_nh1 : b₁ ≠ D.h₁ := fun e => G.irrefl _ (e ▸ hb₁)
  have hcov : ∀ v, onSet D.K v + onSet S_p v ≤ onSet D.O v := fun v => by
    by_cases kv : D.K v; · simp [onSet, O, kv, disjK v kv, kv.last]
    by_cases sp : S_p v; · simp [onSet, O, kv, sp, subO v sp]
    simp [onSet, kv, sp]
  let K' : V → Prop := fun v => D.K v ∧ v ≠ D.h₁
  have h2K' : K' D.h₂ := ⟨j12, D.dh₁₂.symm⟩
  have a1K' : K' a₁ := ⟨a1K, a1_nh1⟩
  have b1K' : K' b₁ := ⟨b1K, b1_nh1⟩
  have win_from_join : ∀ {a b : V}, G.adj a D.h₁ → G.adj b D.h₁ →
      (∀ v, D.P₁ v = single a 2 v + single b 2 v) → Join G K' b D.h₂ → Delivers G C r 2 := by
    intro a b ha hb hP jbh2
    have w1 : Can G (onSet S_p ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (single a 2 ⊞ single D.h₁ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door ha D.f₁.hw)
    have w2 : Can G (onSet K' ⊞ D.P₂ ⊞ single b 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D.f₂ jbh2).more fun v => by
        by_cases e : v = b <;> simp [addBoard, single, e] <;> omega
    refine D.deliver_of_can w1 w2 fun v => ?_
    have hc := D.cover v; have hs := hcov v; have hp := hP v
    have hon : single D.h₁ 1 v + onSet K' v ≤ onSet D.K v := by
      by_cases e : v = D.h₁; · subst v; simp [onSet, single, K', D.K_h₁]
      by_cases kv : D.K v <;> simp [onSet, single, K', e, kv]
    unfold FFHH.O at hs; simp only [addBoard]; omega
  by_cases jb : Join G K' b₁ D.h₂
  · exact win_from_join ha₁ hb₁ hP₁ jb
  by_cases ja : Join G K' a₁ D.h₂
  · exact win_from_join hb₁ ha₁ (fun v => by rw [hP₁ v]; omega) ja
  -- `h₁` separates `A₁ := Join G K' a₁` from `h₂`! By 2-connectivity (`cutless_of_two`), `A₁` touches `{r, w₁..w₄}`!
  let A₁ : V → Prop := Join G K' a₁
  have nrA : ¬ A₁ r := fun j => (D.O_ne_r_w j.last.1.last).1 rfl
  have h1r : D.h₁ ≠ r := (D.O_ne_r_w D.O_h₁).1
  obtain ⟨u, z, hu, nz, uz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ h1r ⟨a₁, .refl a1K'⟩ nrA (fun _ _ => id)
  have cz : C z = 0 := (D.not_O_iff_zero z).1 fun oz =>
    nz (hu.tail uz ⟨hu.last.1.tail uz oz, zh1⟩)
  have sendA : Can G (onSet A₁ ⊞ single a₁ 2) (single z 1) :=
    LeafFiveProof.FFFH.comp_send_rim (single a₁ 2) (by simp [single])
      (Join.in_comp hu (.refl a1K')) uz nz
  have nA_h1 : ¬ A₁ D.h₁ := fun j => j.last.2 rfl
  have nA_h2 : ¬ A₁ D.h₂ := fun j => ja j
  have disjA_S : ∀ v, A₁ v → ¬ S_p v := fun v a => disjK v a.last.1
  -- Note `K \ A₁` is connected (shell is `{h₁}`), holds `h₁, h₂, P₂`!
  have hKA_conn : Join G (fun v => D.K v ∧ ¬ A₁ v) D.h₁ D.h₂ := by
    refine comp_compl_of_shell_one D.K_conn (y := D.h₁) (fun x y hx xy ky nay => ?_) D.K_h₁ nA_h1 j12 nA_h2
    apply Classical.byContradiction; intro yh1
    exact nay (hx.tail xy ⟨ky, yh1⟩)
  have hb_K_w2 : Can G (onSet (fun v => D.K v ∧ ¬ A₁ v) ⊞ D.P₂ ⊞ single b₁ 2) (single r 1) :=
    (((Can.move hb₁).left (onSet (fun v => D.K v ∧ ¬ A₁ v) ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
      ((LeafFiveProof.full_win_with_extra D.f₂ hKA_conn).more fun v => by simp only [addBoard]; omega)
  have hon_split : ∀ v, onSet A₁ v + onSet (fun v => D.K v ∧ ¬ A₁ v) v ≤ onSet D.K v := fun v => by
    by_cases av : A₁ v; · simp [onSet, av, av.last.1]
    by_cases kv : D.K v <;> simp [onSet, av, kv]
  rcases D.only_zero z cz with e | e | e | e | e
  · subst z
    exact D.deliver_of_can sendA hb_K_w2 fun v => by
      have hc := D.cover v; have hp := hP₁ v; have hs := hon_split v; have hkv : onSet D.K v ≤ onSet D.O v := by
        by_cases kv : D.K v; · simp [onSet, O, kv, kv.last]
        · simp [onSet, kv]
      unfold FFHH.O at hkv; simp only [addBoard]; omega
  · subst z
    -- Even better: `S_p → w₁ (1)` + `A₁ ⊞ a₁ → w₁ (1)` = `w₁ (2) → r (1)` (first delivery), AND `hb_K_w2` (second delivery)!
    have w1 := LeafFiveProof.can_join_door D.f₁.door.1 s1 sendA
    exact D.deliver_of_can w1 hb_K_w2 fun v => by
      have hc := D.cover v; have hp := hP₁ v; have hs := hon_split v; have hcv := hcov v
      unfold FFHH.O at hcv; simp only [addBoard]; omega
  · subst z
    have w1 : Can G (onSet S_p ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
    have w2 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (D.P₂ ⊞ single D.h₂ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 sendA
        ((LeafFiveProof.full_neutral D.f₂).less fun v => by
          by_cases e : v = D.w₂; · subst v; simp [addBoard, single, (D.O_ne_r_w D.O_h₂).2.2.1.symm]
          · simp [single, e])
    refine D.deliver_of_can w1 w2 fun v => ?_
    have hc := D.cover v; have hp := hP₁ v; have hcv := hcov v
    have hon : onSet A₁ v + single D.h₁ 1 v + single D.h₂ 1 v ≤ onSet D.K v := by
      by_cases e1 : v = D.h₁; · subst v; simp [onSet, single, nA_h1, D.dh₁₂, D.K_h₁]
      by_cases e2 : v = D.h₂; · subst v; simp [onSet, single, nA_h2, e1, j12]
      by_cases av : A₁ v; · simp [onSet, single, e1, e2, av, av.last.1]
      simp [onSet, single, e1, e2, av]
    unfold FFHH.O at hcv; simp only [addBoard]; omega
  · subst z
    have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.door₃.1 sendA (LeafFiveProof.can_half_door D.x₃h₃ D.h₃w₃)
    refine D.deliver_of_can w1 hb_K_w2 fun v => ?_
    have hc := D.cover v; have hp := hP₁ v; have hs := hon_split v
    have hon : onSet D.K v + single D.h₃ 1 v ≤ onSet D.O v := by
      by_cases e : v = D.h₃; · subst v; simp [onSet, O, single, nh₃, D.O_h₃]
      by_cases kv : D.K v; · simp [onSet, O, single, e, kv, kv.last]
      simp [onSet, single, e, kv]
    unfold FFHH.O at hon; simp only [addBoard]; omega
  · subst z
    have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.door₄.1 sendA (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
    refine D.deliver_of_can w1 hb_K_w2 fun v => ?_
    have hc := D.cover v; have hp := hP₁ v; have hs := hon_split v
    have hon : onSet D.K v + single D.h₄ 1 v ≤ onSet D.O v := by
      by_cases e : v = D.h₄; · subst v; simp [onSet, O, single, nh₄, D.O_h₄]
      by_cases kv : D.K v; · simp [onSet, O, single, e, kv, kv.last]
      simp [onSet, single, e, kv]
    unfold FFHH.O at hon; simp only [addBoard]; omega

/-! ## Section 3: Disconnected `O` (`not_joined_12` and `not_both_34`) -/

/-- **Branch 0a (`¬ Join G O h₁ h₂`):** closed completely in ~70 lines! -/
theorem not_joined_12 (nj12 : ¬ D.K D.h₂) : Delivers G C r 2 := by
  classical
  let S₁ : V → Prop := D.K
  let S₂ : V → Prop := Join G D.O D.h₂
  have disj12 : ∀ v, S₁ v → ¬ S₂ v := fun v s1 s2 => nj12 (s1.trans s2.symm)
  have x3_S1_iff : S₁ D.x₃ ↔ S₁ D.h₃ :=
    ⟨fun j => j.tail D.x₃h₃ D.O_h₃, fun j => j.tail (G.symm D.x₃h₃) D.O_x₃⟩
  have x4_S1_iff : S₁ D.x₄ ↔ S₁ D.h₄ :=
    ⟨fun j => j.tail D.x₄h₄ D.O_h₄, fun j => j.tail (G.symm D.x₄h₄) D.O_x₄⟩
  have x3_S2_iff : S₂ D.x₃ ↔ S₂ D.h₃ :=
    ⟨fun j => j.tail D.x₃h₃ D.O_h₃, fun j => j.tail (G.symm D.x₃h₃) D.O_x₃⟩
  have x4_S2_iff : S₂ D.x₄ ↔ S₂ D.h₄ :=
    ⟨fun j => j.tail D.x₄h₄ D.O_h₄, fun j => j.tail (G.symm D.x₄h₄) D.O_x₄⟩
  have hcov12 : ∀ v, onSet S₁ v + onSet S₂ v ≤ onSet D.O v := fun v => by
    by_cases a : S₁ v; · simp [onSet, O, a, disj12 v a, a.last]
    by_cases b : S₂ v; · simp [onSet, O, a, b, b.last]
    simp [onSet, a, b]
  -- Helper: win when `x₃ ∈ S₁, x₄ ∈ S₂`!
  have win_1_and_2 : ∀ (D' : FFHH G r C), ¬ D'.K D'.h₂ → D'.K D'.x₃ → Join G D'.O D'.h₂ D'.x₄ → Delivers G C r 2 := by
    intro D' nj' h3 h4
    let S₁' : V → Prop := D'.K
    let S₂' : V → Prop := Join G D'.O D'.h₂
    have disj' : ∀ v, S₁' v → ¬ S₂' v := fun v a b => nj' (a.trans b.symm)
    have hcov' : ∀ v, onSet S₁' v + onSet S₂' v ≤ onSet D'.O v := fun v => by
      by_cases a : S₁' v; · simp [onSet, O, a, disj' v a, a.last]
      by_cases b : S₂' v; · simp [onSet, O, a, b, b.last]
      simp [onSet, a, b]
    have w1 : Can G (onSet S₁' ⊞ D'.P₁ ⊞ single D'.x₃ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D'.f₁ (Join.in_comp h3.symm h3)).more fun v => by
        by_cases e : v = D'.x₃ <;> simp [addBoard, single, S₁', e] <;> omega
    have w2 : Can G (onSet S₂' ⊞ D'.P₂ ⊞ single D'.x₄ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp h4.symm h4)).more fun v => by
        by_cases e : v = D'.x₄ <;> simp [addBoard, single, S₂', e] <;> omega
    exact D'.deliver_of_can w1 w2 fun v => by
      have hc := D'.cover v; have h12 := hcov' v; unfold FFHH.O at h12; simp only [addBoard]; omega
  -- Helper: win when `x₃ ∈ S₁, x₄ ∈ S₁` (symmetric via `swap12`)!
  have win_both_in_1 : ∀ (D' : FFHH G r C), ¬ D'.K D'.h₂ → D'.K D'.x₃ → D'.K D'.x₄ → Delivers G C r 2 := by
    intro D' nj h3 h4
    let S₁' : V → Prop := D'.K
    let S₂' : V → Prop := Join G D'.O D'.h₂
    have disj' : ∀ v, S₁' v → ¬ S₂' v := fun v a b => nj (a.trans b.symm)
    have hcov' : ∀ v, onSet S₁' v + onSet S₂' v ≤ onSet D'.O v := fun v => by
      by_cases a : S₁' v; · simp [onSet, O, a, disj' v a, a.last]
      by_cases b : S₂' v; · simp [onSet, O, a, b, b.last]
      simp [onSet, a, b]
    have w1_x3 : Can G (onSet S₁' ⊞ D'.P₁ ⊞ single D'.x₃ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D'.f₁ (Join.in_comp h3.symm h3)).more fun v => by
        by_cases e : v = D'.x₃ <;> simp [addBoard, single, S₁', e] <;> omega
    obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
    have x2S2 : S₂' x₂ := (Join.refl D'.O_h₂).tail (G.symm x₂h₂) (D'.sP₂_O x₂ (by omega))
    have nr2 : ¬ S₂' r := fun j => (D'.O_ne_r_w j.last).1 rfl
    by_cases r2 : ∃ u, S₂' u ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := r2
      have w2 : Can G (onSet S₂' ⊞ D'.P₂) (single r 1) :=
        LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ (Join.in_comp (x2S2.symm.trans hu) x2S2) ur nr2
      exact D'.deliver_of_can w1_x3 w2 fun v => by
        have hc := D'.cover v; have h12 := hcov' v; unfold FFHH.O at h12; simp only [addBoard]; omega
    -- Check if `S₂'` misses some door `w ∈ AllD` → `L1` (`upN_region_two_pairs`) wins #2!
    by_cases miss : ∃ w, D'.AllD w ∧ ∀ u, S₂' u → ¬ G.adj u w
    · obtain ⟨w₀, hw₀, hno⟩ := miss
      let D3 : V → Prop := fun d => D'.AllD d ∧ d ≠ w₀
      have few3 : sites G D3 ≤ 3 := by
        have hdrop := sites_drop (G := G) (p := D'.AllD) hw₀
        have h4s := D'.sites_allD
        dsimp only [D3]; omega
      have dr3 : ¬ D3 r := fun h => D'.allD_nr h.1
      have disj3 : ∀ v, S₂' v → ¬ D3 v := fun v s2 hd => by
        have ov := s2.last; have := D'.allD_zero hd.1; unfold O at ov; omega
      have exS2 : ∀ u v, S₂' u → G.adj u v → S₂' v ∨ D3 v := fun u v hu uv => by
        by_cases ov : D'.O v; · exact .inl (hu.tail uv ov)
        have cz : C v = 0 := (D'.not_O_iff_zero v).1 ov
        rcases D'.only_zero v cz with e | e | e | e | e
        · exact absurd ⟨u, hu, e ▸ uv⟩ r2
        · exact .inr ⟨.inl e, fun eq => hno u hu (eq ▸ uv)⟩
        · exact .inr ⟨.inr (.inl e), fun eq => hno u hu (eq ▸ uv)⟩
        · exact .inr ⟨.inr (.inr (.inl e)), fun eq => hno u hu (eq ▸ uv)⟩
        · exact .inr ⟨.inr (.inr (.inr e)), fun eq => hno u hu (eq ▸ uv)⟩
      obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D'.up nr2 dr3 disj3 exS2
        (fun v hv => (Join.refl D'.O_h₂).tail (G.symm (D'.f₂.near v (by omega))) (D'.sP₂_O v (by omega)))
        (Nat.le_of_eq (half_four_6a0 D'.f₂.four D'.f₂.even).symm) few3
      have w2 : Can G (onSet S₂' ⊞ D'.P₂) (single r 1) :=
        ((Can.deliver.2 hdel).more fun v => by have := D'.f₂.even v; simp only [addBoard]; omega).trans
          (Can.move (D'.allD_adj_r hd.1))
      exact D'.deliver_of_can w1_x3 w2 fun v => by
        have hc := D'.cover v; have h12 := hcov' v; unfold FFHH.O at h12; simp only [addBoard]; omega
    -- `S₂'` touches ALL 4 doors (including `w₃` and `w₄`!)!
    have hit3 : ∃ u, S₂' u ∧ G.adj u D'.w₃ := Classical.byContradiction fun no =>
      miss ⟨D'.w₃, .inr (.inr (.inl rfl)), fun u hu uw => no ⟨u, hu, uw⟩⟩
    have hit4 : ∃ u, S₂' u ∧ G.adj u D'.w₄ := Classical.byContradiction fun no =>
      miss ⟨D'.w₄, .inr (.inr (.inr rfl)), fun u hu uw => no ⟨u, hu, uw⟩⟩
    have win_drop_h4 : ∀ (D'' : FFHH G r C), ¬ D''.K D''.h₂ → D''.K D''.x₃ → D''.K D''.x₄ →
        (∃ u, Join G D''.O D''.h₂ u ∧ G.adj u D''.w₄) →
        Join G (fun v => D''.K v ∧ v ≠ D''.h₄) D''.h₁ D''.h₃ → Delivers G C r 2 := by
      intro D'' nj'' h3'' h4'' ⟨u4, hu4, u4w4⟩ j13
      let S₂'' : V → Prop := Join G D''.O D''.h₂
      obtain ⟨x₂', px₂', x₂h₂'⟩ := LeafFiveProof.full_some_pair D''.f₂
      have x2S2' : S₂'' x₂' := (Join.refl D''.O_h₂).tail (G.symm x₂h₂') (D''.sP₂_O x₂' (by omega))
      have nw4 : ¬ S₂'' D''.w₄ := fun j => (D''.O_ne_r_w j.last).2.2.2.2 rfl
      have s4 : Can G (onSet S₂'' ⊞ D''.P₂) (single D''.w₄ 1) :=
        LeafFiveProof.FFFH.comp_send_rim D''.P₂ px₂' (Join.in_comp (x2S2'.symm.trans hu4) x2S2') u4w4 nw4
      have w1 : Can G (onSet S₂'' ⊞ D''.P₂ ⊞ (single D''.x₄ 2 ⊞ single D''.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D''.door₄.1 s4 (LeafFiveProof.can_half_door D''.x₄h₄ D''.h₄w₄)
      have x3_nh4 : D''.x₃ ≠ D''.h₄ := fun e => by
        have hc := D''.cover D''.h₄; rw [D''.ch₄] at hc; rw [e] at hc; simp [onSet, single, D''.O_h₄] at hc; omega
      have jx31 : Join G (fun v => D''.K v ∧ v ≠ D''.h₄) D''.x₃ D''.h₁ :=
        ((Join.refl ⟨h3'', x3_nh4⟩).tail D''.x₃h₃ ⟨h3''.tail D''.x₃h₃ D''.O_h₃, D''.dh₃₄⟩).trans j13.symm
      have w2 : Can G (onSet (fun v => D''.K v ∧ v ≠ D''.h₄) ⊞ D''.P₁ ⊞ single D''.x₃ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D''.f₁ jx31).more fun v => by
          by_cases e : v = D''.x₃ <;> simp [addBoard, single, e] <;> omega
      refine D''.deliver_of_can w1 w2 fun v => ?_
      have hc := D''.cover v
      have hon : onSet S₂'' v + single D''.h₄ 1 v + onSet (fun v => D''.K v ∧ v ≠ D''.h₄) v ≤ onSet D''.O v := by
        by_cases e : v = D''.h₄
        · subst v; have n2 : ¬ S₂'' D''.h₄ := fun j => nj'' ((h4''.tail D''.x₄h₄ D''.O_h₄).trans j.symm)
          simp [onSet, O, single, n2, D''.O_h₄]
        · by_cases k : D''.K v
          · have n2 : ¬ S₂'' v := fun j => nj'' (k.trans j.symm)
            simp [onSet, O, single, e, k, n2, k.last]
          · by_cases s2 : S₂'' v
            · simp [onSet, O, single, e, k, s2, s2.last]
            · simp [onSet, single, e, k, s2]
      unfold FFHH.O at hon; simp only [addBoard]; omega
    -- Walk in `S₁'` from `h₁` to `h₃`: whichever of `h₃, h₄` is hit first gives a walk avoiding the other!
    have h3K : D'.K D'.h₃ := h3.tail D'.x₃h₃ D'.O_h₃
    have hwalk : ∀ y, Join G D'.K D'.h₁ y →
        Join G (fun v => D'.K v ∧ v ≠ D'.h₃ ∧ v ≠ D'.h₄) D'.h₁ y ∨
        Join G (fun v => D'.K v ∧ v ≠ D'.h₄) D'.h₁ D'.h₃ ∨
        Join G (fun v => D'.K v ∧ v ≠ D'.h₃) D'.h₁ D'.h₄ := by
      intro y jy
      induction jy with
      | refl => exact .inl (.refl ⟨D'.K_h₁, D'.dh₁₃, D'.dh₁₄⟩)
      | @tail b c _ bc kc ih =>
        rcases ih with j1b | j13 | j14
        · by_cases ch3 : c = D'.h₃
          · subst c; exact .inr (.inl ((j1b.mono fun _ h => ⟨h.1, h.2.2⟩).tail bc ⟨kc, D'.dh₃₄⟩))
          · by_cases ch4 : c = D'.h₄
            · subst c; exact .inr (.inr ((j1b.mono fun _ h => ⟨h.1, h.2.1⟩).tail bc ⟨kc, D'.dh₃₄.symm⟩))
            · exact .inl (j1b.tail bc ⟨kc, ch3, ch4⟩)
        · exact .inr (.inl j13)
        · exact .inr (.inr j14)
    rcases hwalk D'.h₃ (D'.K_conn D'.h₁ D'.h₃ D'.K_h₁ h3K) with jboth | j13 | j14
    · exact absurd rfl jboth.last.2.1
    · exact win_drop_h4 D' nj h3 h4 hit4 j13
    · exact win_drop_h4 D'.swap34 nj h4 h3 hit3 j14
  -- Helper: win when `x₃ ∈ S₁` and `x₄ ∉ S₁ ∪ S₂`!
  have win_one_and_out : ∀ (D' : FFHH G r C), ¬ D'.K D'.h₂ → D'.K D'.x₃ →
      ¬ D'.K D'.x₄ → ¬ Join G D'.O D'.h₂ D'.x₄ → Delivers G C r 2 := by
    intro D' nj h3 n41 n42
    let S₁' : V → Prop := D'.K
    let S₂' : V → Prop := Join G D'.O D'.h₂
    let S₄' : V → Prop := Join G D'.O D'.h₄
    let S₂₄ : V → Prop := fun v => S₂' v ∨ S₄' v
    have h4_S4 : S₄' D'.x₄ := (Join.refl D'.O_h₄).tail (G.symm D'.x₄h₄) D'.O_x₄
    have disj1_24 : ∀ v, S₁' v → ¬ S₂₄ v := fun v s1 s24 => s24.elim
      (fun s2 => nj (s1.trans s2.symm))
      (fun s4 => n41 (s1.trans (s4.symm.trans h4_S4)))
    have hcov' : ∀ v, onSet S₁' v + onSet S₂₄ v ≤ onSet D'.O v := fun v => by
      by_cases a : S₁' v; · simp [onSet, O, a, disj1_24 v a, a.last]
      by_cases b : S₂₄ v
      · have ov : D'.O v := b.elim (fun j => j.last) (fun j => j.last)
        simp [onSet, O, a, b, ov]
      · simp [onSet, a, b]
    have w1 : Can G (onSet S₁' ⊞ D'.P₁ ⊞ single D'.x₃ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D'.f₁ (Join.in_comp h3.symm h3)).more fun v => by
        by_cases e : v = D'.x₃ <;> simp [addBoard, single, S₁', e] <;> omega
    have nr24 : ¬ S₂₄ r := fun h => by
      have ov : D'.O r := h.elim (fun j => j.last) (fun j => j.last)
      exact (D'.O_ne_r_w ov).1 rfl
    by_cases r24 : ∃ u, S₂₄ u ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := r24
      have w2 : Can G (onSet S₂₄ ⊞ D'.P₂ ⊞ single D'.x₄ 2) (single r 1) := by
        rcases hu with j2 | j4
        · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
          have x2S2 : S₂' x₂ := (Join.refl D'.O_h₂).tail (G.symm x₂h₂) (D'.sP₂_O x₂ (by omega))
          exact (LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂
            ((Join.in_comp (x2S2.symm.trans j2) x2S2).mono fun _ h => .inl h) ur nr24).more fun v => by simp only [addBoard]; omega
        · exact (LeafFiveProof.FFFH.comp_send_rim (single D'.x₄ 2) (by simp [single])
            ((Join.in_comp (h4_S4.symm.trans j4) h4_S4).mono fun _ h => .inr h) ur nr24).more fun v => by simp only [addBoard]; omega
      exact D'.deliver_of_can w1 w2 fun v => by
        have hc := D'.cover v; have h12 := hcov' v; unfold FFHH.O at h12; simp only [addBoard]; omega
    -- `N(S₂₄) ⊆ AllD` (`sites ≤ 4 ≤ 5`) → `L1` with `3` pairs (`P₂ / 2 + single x₄ 1`)!
    have disjD : ∀ v, S₂₄ v → ¬ D'.AllD v := fun v hv hd => by
      have ov : D'.O v := hv.elim (fun j => j.last) (fun j => j.last)
      have := D'.allD_zero hd; unfold O at ov; omega
    have ex24 : ∀ u v, S₂₄ u → G.adj u v → S₂₄ v ∨ D'.AllD v := fun u v hu uv => by
      by_cases ov : D'.O v
      · exact .inl (hu.elim (fun j => .inl (j.tail uv ov)) (fun j => .inr (j.tail uv ov)))
      · have cz : C v = 0 := (D'.not_O_iff_zero v).1 ov
        rcases D'.only_zero v cz with e | e | e | e | e
        · exact absurd ⟨u, hu, e ▸ uv⟩ r24
        · exact .inr (.inl e)
        · exact .inr (.inr (.inl e))
        · exact .inr (.inr (.inr (.inl e)))
        · exact .inr (.inr (.inr (.inr e)))
    let U : Board V := (fun v => D'.P₂ v / 2) ⊞ single D'.x₄ 1
    have mU : mass G U = 3 := by
      show mass G ((fun v => D'.P₂ v / 2) ⊞ single D'.x₄ 1) = 3
      rw [mass_add, half_four_6a0 D'.f₂.four D'.f₂.even, mass_single]
    have suppU : ∀ v, 1 ≤ U v → S₂₄ v := fun v hv => by
      by_cases e : v = D'.x₄; · exact e ▸ .inr h4_S4
      have : 1 ≤ D'.P₂ v := by simp [U, addBoard, single, e] at hv; omega
      exact .inl ((Join.refl D'.O_h₂).tail (G.symm (D'.f₂.near v this)) (D'.sP₂_O v this))
    obtain ⟨d, hd, hdel⟩ := upN_region_three_pairs D'.up nr24 D'.allD_nr disjD ex24 suppU (by omega) (by have := D'.sites_allD; omega)
    have w2 : Can G (onSet S₂₄ ⊞ D'.P₂ ⊞ single D'.x₄ 2) (single r 1) :=
      ((Can.deliver.2 hdel).more fun v => by
        have ev := D'.f₂.even v; simp only [U, addBoard, Nat.mul_add, two_mul_single_6a]; omega).trans
        (Can.move (D'.allD_adj_r hd))
    exact D'.deliver_of_can w1 w2 fun v => by
      have hc := D'.cover v; have h12 := hcov' v; unfold FFHH.O at h12; simp only [addBoard]; omega
  -- Case split on membership of `x₃, x₄` in `S₁, S₂`!
  by_cases h31 : S₁ D.x₃
  · by_cases h42 : S₂ D.x₄; · exact win_1_and_2 D nj12 h31 h42
    by_cases h41 : S₁ D.x₄; · exact win_both_in_1 D nj12 h31 h41
    exact win_one_and_out D nj12 h31 h41 h42
  by_cases h41 : S₁ D.x₄
  · by_cases h32 : S₂ D.x₃
    · exact win_1_and_2 D.swap34 nj12 h41 h32
    · exact win_one_and_out D.swap34 nj12 h41 h31 h32
  by_cases h32 : S₂ D.x₃
  · by_cases h42 : S₂ D.x₄
    · exact win_both_in_1 D.swap12 (fun j => nj12 j.symm) h32 h42
    · exact win_one_and_out D.swap12 (fun j => nj12 j.symm) h32 h42 h41
  by_cases h42 : S₂ D.x₄
  · exact win_one_and_out D.swap12.swap34 (fun j => nj12 j.symm) h42 h32 h31
  -- Case 4: `x₃, x₄ ∉ S₁ ∪ S₂`!
  let S_p : V → Prop := fun v => Join G D.O D.h₃ v ∨ Join G D.O D.h₄ v
  have x3Sp : S_p D.x₃ := .inl ((Join.refl D.O_h₃).tail (G.symm D.x₃h₃) D.O_x₃)
  have x4Sp : S_p D.x₄ := .inr ((Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄)
  have disj1p : ∀ v, S₁ v → ¬ S_p v := fun v s1 sp => sp.elim
    (fun j => h31 (s1.trans (j.symm.trans ((Join.refl D.O_h₃).tail (G.symm D.x₃h₃) D.O_x₃))))
    (fun j => h41 (s1.trans (j.symm.trans ((Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄))))
  have disj2p : ∀ v, S₂ v → ¬ S_p v := fun v s2 sp => sp.elim
    (fun j => h32 (s2.trans (j.symm.trans ((Join.refl D.O_h₃).tail (G.symm D.x₃h₃) D.O_x₃))))
    (fun j => h42 (s2.trans (j.symm.trans ((Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄))))
  -- Helper: `S₂ ∪ S_p` (`4` pairs!) ALWAYS delivers `r (1)`!
  have w2p : Can G (onSet (fun v => S₂ v ∨ S_p v) ⊞ D.P₂ ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single r 1) := by
    let T : V → Prop := fun v => S₂ v ∨ S_p v
    have nrT : ¬ T r := fun h => by
      have ov : D.O r := h.elim (fun j => j.last) (fun h' => h'.elim (fun j => j.last) (fun j => j.last))
      exact (D.O_ne_r_w ov).1 rfl
    by_cases rT : ∃ u, T u ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := rT
      rcases hu with j2 | (j3 | j4)
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
        have x2S2 : S₂ x₂ := (Join.refl D.O_h₂).tail (G.symm x₂h₂) (D.sP₂_O x₂ (by omega))
        exact (LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂
          ((Join.in_comp (x2S2.symm.trans j2) x2S2).mono fun _ h => .inl h) ur nrT).more fun v => by simp only [T, addBoard]; omega
      · have x3S3 : Join G D.O D.h₃ D.x₃ := (Join.refl D.O_h₃).tail (G.symm D.x₃h₃) D.O_x₃
        exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₃ 2) (by simp [single])
          ((Join.in_comp (x3S3.symm.trans j3) x3S3).mono fun _ h => .inr (.inl h)) ur nrT).more fun v => by simp only [T, addBoard]; omega
      · have x4S4 : Join G D.O D.h₄ D.x₄ := (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄
        exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₄ 2) (by simp [single])
          ((Join.in_comp (x4S4.symm.trans j4) x4S4).mono fun _ h => .inr (.inr h)) ur nrT).more fun v => by simp only [T, addBoard]; omega
    have disjD : ∀ v, T v → ¬ D.AllD v := fun v hv hd => by
      have ov : D.O v := hv.elim (fun j => j.last) (fun h' => h'.elim (fun j => j.last) (fun j => j.last))
      have := D.allD_zero hd; unfold O at ov; omega
    have exT : ∀ u v, T u → G.adj u v → T v ∨ D.AllD v := fun u v hu uv => by
      by_cases ov : D.O v
      · exact .inl (hu.elim (fun j => .inl (j.tail uv ov)) (fun h => .inr (h.elim (fun j => .inl (j.tail uv ov)) (fun j => .inr (j.tail uv ov)))))
      · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
        rcases D.only_zero v cz with e | e | e | e | e
        · exact absurd ⟨u, hu, e ▸ uv⟩ rT
        · exact .inr (.inl e)
        · exact .inr (.inr (.inl e))
        · exact .inr (.inr (.inr (.inl e)))
        · exact .inr (.inr (.inr (.inr e)))
    let U : Board V := (fun v => D.P₂ v / 2) ⊞ single D.x₃ 1
    have mU : mass G U = 3 := by
      show mass G ((fun v => D.P₂ v / 2) ⊞ single D.x₃ 1) = 3
      rw [mass_add, half_four_6a0 D.f₂.four D.f₂.even, mass_single]
    have suppU : ∀ v, 1 ≤ U v → T v := fun v hv => by
      by_cases e : v = D.x₃; · exact e ▸ .inr x3Sp
      have : 1 ≤ D.P₂ v := by simp [U, addBoard, single, e] at hv; omega
      exact .inl ((Join.refl D.O_h₂).tail (G.symm (D.f₂.near v this)) (D.sP₂_O v this))
    obtain ⟨d, hd, hdel⟩ := upN_region_three_pairs D.up nrT D.allD_nr disjD exT suppU (by omega) (by have := D.sites_allD; omega)
    exact ((Can.deliver.2 hdel).more fun v => by
      have ev := D.f₂.even v; simp only [T, U, addBoard, Nat.mul_add, two_mul_single_6a]; omega).trans
      (Can.move (D.allD_adj_r hd))
  have hcov_1_2p : ∀ v, onSet S₁ v + onSet (fun v => S₂ v ∨ S_p v) v ≤ onSet D.O v := fun v => by
    by_cases a : S₁ v
    · have n2p : ¬ (S₂ v ∨ S_p v) := fun h => h.elim (disj12 v a) (disj1p v a)
      simp [onSet, O, a, n2p, a.last]
    · by_cases b : S₂ v ∨ S_p v
      · have ov : D.O v := b.elim (fun j => j.last) (fun h => h.elim (fun j => j.last) (fun j => j.last))
        simp [onSet, O, a, b, ov]
      · simp [onSet, a, b]
  have nr1 : ¬ S₁ r := fun j => (D.O_ne_r_w j.last).1 rfl
  obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
  have x1S1 : S₁ x₁ := D.sP₁_K x₁ (by omega)
  by_cases r1 : ∃ u, S₁ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := r1
    have w1 : Can G (onSet S₁ ⊞ D.P₁) (single r 1) :=
      LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1S1.symm.trans hu) x1S1) ur nr1
    exact D.deliver_of_can w1 w2p fun v => by
      have hc := D.cover v; have hcv := hcov_1_2p v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases miss1 : ∃ w, D.AllD w ∧ ∀ u, S₁ u → ¬ G.adj u w
  · obtain ⟨w₀, hw₀, hno⟩ := miss1
    let D3 : V → Prop := fun d => D.AllD d ∧ d ≠ w₀
    have few3 : sites G D3 ≤ 3 := by
      have hdrop := sites_drop (G := G) (p := D.AllD) hw₀; have := D.sites_allD; dsimp only [D3]; omega
    have dr3 : ¬ D3 r := fun h => D.allD_nr h.1
    have disj3 : ∀ v, S₁ v → ¬ D3 v := fun v s1 hd => by
      have ov := s1.last; have := D.allD_zero hd.1; unfold O at ov; omega
    have ex1 : ∀ u v, S₁ u → G.adj u v → S₁ v ∨ D3 v := fun u v hu uv => by
      by_cases ov : D.O v; · exact .inl (hu.tail uv ov)
      have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cz with e | e | e | e | e
      · exact absurd ⟨u, hu, e ▸ uv⟩ r1
      · exact .inr ⟨.inl e, fun eq => hno u hu (eq ▸ uv)⟩
      · exact .inr ⟨.inr (.inl e), fun eq => hno u hu (eq ▸ uv)⟩
      · exact .inr ⟨.inr (.inr (.inl e)), fun eq => hno u hu (eq ▸ uv)⟩
      · exact .inr ⟨.inr (.inr (.inr e)), fun eq => hno u hu (eq ▸ uv)⟩
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nr1 dr3 disj3 ex1
      (fun v hv => D.sP₁_K v (by omega)) (Nat.le_of_eq (half_four_6a0 D.f₁.four D.f₁.even).symm) few3
    have w1 : Can G (onSet S₁ ⊞ D.P₁) (single r 1) :=
      ((Can.deliver.2 hdel).more fun v => by have := D.f₁.even v; simp only [addBoard]; omega).trans
        (Can.move (D.allD_adj_r hd.1))
    exact D.deliver_of_can w1 w2p fun v => by
      have hc := D.cover v; have hcv := hcov_1_2p v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  -- Symmetrically check `S₂`: either `S₂` wins alone (and `S₁ ∪ S_p` wins by symmetric `w2p`), OR `S₁ ~ w₃` AND `S₂ ~ w₄`!
  have hit1_w3 : ∃ u, S₁ u ∧ G.adj u D.w₃ := Classical.byContradiction fun no =>
    miss1 ⟨D.w₃, .inr (.inr (.inl rfl)), fun u hu uw => no ⟨u, hu, uw⟩⟩
  by_cases hit2_w4 : ∃ u, S₂ u ∧ G.adj u D.w₄
  · obtain ⟨u₁, hu₁, u1w3⟩ := hit1_w3
    obtain ⟨u₂, hu₂, u2w4⟩ := hit2_w4
    obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
    have x2S2 : S₂ x₂ := (Join.refl D.O_h₂).tail (G.symm x₂h₂) (D.sP₂_O x₂ (by omega))
    have nw3 : ¬ S₁ D.w₃ := fun j => (D.O_ne_r_w j.last).2.2.2.1 rfl
    have nw4 : ¬ S₂ D.w₄ := fun j => (D.O_ne_r_w j.last).2.2.2.2 rfl
    have s1 := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1S1.symm.trans hu₁) x1S1) u1w3 nw3
    have s2 := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2S2.symm.trans hu₂) x2S2) u2w4 nw4
    have w1 : Can G (onSet S₁ ⊞ D.P₁ ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.door₃.1 s1 (LeafFiveProof.can_half_door D.x₃h₃ D.h₃w₃)
    have w2 : Can G (onSet S₂ ⊞ D.P₂ ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.door₄.1 s2 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
    refine D.deliver_of_can w1 w2 fun v => ?_
    have hc := D.cover v
    have hon : onSet S₁ v + single D.h₃ 1 v + onSet S₂ v + single D.h₄ 1 v ≤ onSet D.O v := by
      have nh3_1 : ¬ S₁ D.h₃ := fun j => h31 (x3_S1_iff.2 j)
      have nh3_2 : ¬ S₂ D.h₃ := fun j => h32 (x3_S2_iff.2 j)
      have nh4_1 : ¬ S₁ D.h₄ := fun j => h41 (x4_S1_iff.2 j)
      have nh4_2 : ¬ S₂ D.h₄ := fun j => h42 (x4_S2_iff.2 j)
      by_cases e3 : v = D.h₃; · subst v; simp [onSet, O, single, nh3_1, nh3_2, D.dh₃₄, D.O_h₃]
      by_cases e4 : v = D.h₄; · subst v; simp [onSet, O, single, nh4_1, nh4_2, e3, D.O_h₄]
      by_cases a : S₁ v; · simp [onSet, O, single, e3, e4, a, disj12 v a, a.last]
      by_cases b : S₂ v; · simp [onSet, O, single, e3, e4, a, b, b.last]
      simp [onSet, single, e3, e4, a, b]
    unfold FFHH.O at hon; simp only [addBoard]; omega
  · -- `S₂` misses `w₄`! So `S₂` wins alone (via `r` or `L1` on `AllD \ {w₄}`), and `S₁ ∪ S_p` wins by `L1` (3 pairs)!
    have nr2 : ¬ S₂ r := fun j => (D.O_ne_r_w j.last).1 rfl
    have w2_alone : Can G (onSet S₂ ⊞ D.P₂) (single r 1) := by
      by_cases r2 : ∃ u, S₂ u ∧ G.adj u r
      · obtain ⟨u, hu, ur⟩ := r2
        obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
        have x2S2 : S₂ x₂ := (Join.refl D.O_h₂).tail (G.symm x₂h₂) (D.sP₂_O x₂ (by omega))
        exact LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2S2.symm.trans hu) x2S2) ur nr2
      · let D3 : V → Prop := fun d => D.AllD d ∧ d ≠ D.w₄
        have few3 : sites G D3 ≤ 3 := by
          have hdrop := sites_drop (G := G) (p := D.AllD) (a := D.w₄) (.inr (.inr (.inr rfl)))
          have := D.sites_allD; dsimp only [D3]; omega
        have dr3 : ¬ D3 r := fun h => D.allD_nr h.1
        have disj3 : ∀ v, S₂ v → ¬ D3 v := fun v s2 hd => by
          have ov := s2.last; have := D.allD_zero hd.1; unfold O at ov; omega
        have ex2 : ∀ u v, S₂ u → G.adj u v → S₂ v ∨ D3 v := fun u v hu uv => by
          by_cases ov : D.O v; · exact .inl (hu.tail uv ov)
          have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cz with e | e | e | e | e
          · exact absurd ⟨u, hu, e ▸ uv⟩ r2
          · exact .inr ⟨.inl e, e ▸ D.dw₁₄⟩
          · exact .inr ⟨.inr (.inl e), e ▸ D.dw₂₄⟩
          · exact .inr ⟨.inr (.inr (.inl e)), e ▸ D.dw₃₄⟩
          · exact absurd ⟨u, hu, e ▸ uv⟩ hit2_w4
        obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nr2 dr3 disj3 ex2
          (fun v hv => (Join.refl D.O_h₂).tail (G.symm (D.f₂.near v (by omega))) (D.sP₂_O v (by omega)))
          (Nat.le_of_eq (half_four_6a0 D.f₂.four D.f₂.even).symm) few3
        exact ((Can.deliver.2 hdel).more fun v => by have := D.f₂.even v; simp only [addBoard]; omega).trans
          (Can.move (D.allD_adj_r hd.1))
    -- And `S₁ ∪ S_p` wins (`3` pairs: `P₁ / 2 + single x₃ 1`)!
    let T1 : V → Prop := fun v => S₁ v ∨ S_p v
    have nrT1 : ¬ T1 r := fun h => by
      have ov : D.O r := h.elim (fun j => j.last) (fun h' => h'.elim (fun j => j.last) (fun j => j.last))
      exact (D.O_ne_r_w ov).1 rfl
    have w1p : Can G (onSet T1 ⊞ D.P₁ ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single r 1) := by
      by_cases rT : ∃ u, T1 u ∧ G.adj u r
      · obtain ⟨u, hu, ur⟩ := rT
        rcases hu with j1 | (j3 | j4)
        · exact (LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
            ((Join.in_comp (x1S1.symm.trans j1) x1S1).mono fun _ h => .inl h) ur nrT1).more fun v => by simp only [addBoard]; omega
        · have x3S3 : Join G D.O D.h₃ D.x₃ := (Join.refl D.O_h₃).tail (G.symm D.x₃h₃) D.O_x₃
          exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₃ 2) (by simp [single])
            ((Join.in_comp (x3S3.symm.trans j3) x3S3).mono fun _ h => .inr (.inl h)) ur nrT1).more fun v => by simp only [addBoard]; omega
        · have x4S4 : Join G D.O D.h₄ D.x₄ := (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄
          exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₄ 2) (by simp [single])
            ((Join.in_comp (x4S4.symm.trans j4) x4S4).mono fun _ h => .inr (.inr h)) ur nrT1).more fun v => by simp only [addBoard]; omega
      have disjD : ∀ v, T1 v → ¬ D.AllD v := fun v hv hd => by
        have ov : D.O v := hv.elim (fun j => j.last) (fun h' => h'.elim (fun j => j.last) (fun j => j.last))
        have := D.allD_zero hd; unfold O at ov; omega
      have exT1 : ∀ u v, T1 u → G.adj u v → T1 v ∨ D.AllD v := fun u v hu uv => by
        by_cases ov : D.O v
        · exact .inl (hu.elim (fun j => .inl (j.tail uv ov)) (fun h => .inr (h.elim (fun j => .inl (j.tail uv ov)) (fun j => .inr (j.tail uv ov)))))
        · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cz with e | e | e | e | e
          · exact absurd ⟨u, hu, e ▸ uv⟩ rT
          · exact .inr (.inl e)
          · exact .inr (.inr (.inl e))
          · exact .inr (.inr (.inr (.inl e)))
          · exact .inr (.inr (.inr (.inr e)))
      let U : Board V := (fun v => D.P₁ v / 2) ⊞ single D.x₃ 1
      have mU : mass G U = 3 := by
        show mass G ((fun v => D.P₁ v / 2) ⊞ single D.x₃ 1) = 3
        rw [mass_add, half_four_6a0 D.f₁.four D.f₁.even, mass_single]
      have suppU : ∀ v, 1 ≤ U v → T1 v := fun v hv => by
        by_cases e : v = D.x₃; · exact e ▸ .inr x3Sp
        have : 1 ≤ D.P₁ v := by simp [U, addBoard, single, e] at hv; omega
        exact .inl (D.sP₁_K v this)
      obtain ⟨d, hd, hdel⟩ := upN_region_three_pairs D.up nrT1 D.allD_nr disjD exT1 suppU (by omega) (by have := D.sites_allD; omega)
      exact ((Can.deliver.2 hdel).more fun v => by
        have ev := D.f₁.even v; simp only [U, addBoard, Nat.mul_add, two_mul_single_6a]; omega).trans
        (Can.move (D.allD_adj_r hd))
    exact D.deliver_of_can w1p w2_alone fun v => by
      have hc := D.cover v
      have hon : onSet T1 v + onSet S₂ v ≤ onSet D.O v := by
        by_cases a : S₂ v
        · have nt : ¬ T1 v := fun h => h.elim (fun s1 => disj12 v s1 a) (fun sp => disj2p v a sp)
          simp [onSet, O, a, nt, a.last]
        · by_cases b : T1 v
          · have ov : D.O v := b.elim (fun j => j.last) (fun h => h.elim (fun j => j.last) (fun j => j.last))
            simp [onSet, O, a, b, ov]
          · simp [onSet, a, b]
      unfold FFHH.O at hon; simp only [addBoard]; omega

/-- **Branch 0b (`Join G O h₁ h₂`, and `h₃ ∉ K ∨ h₄ ∉ K`):** closed completely via `win_K_plus_w1` + `two_full_win_rest`! -/
theorem not_both_34 (j12 : D.K D.h₂) (hmiss : ¬ D.K D.h₃ ∨ ¬ D.K D.h₄) : Delivers G C r 2 := by
  classical
  -- Helper for `h₃ ∈ K, h₄ ∉ K` (symmetric via `swap34`):
  have one_out : ∀ (D' : FFHH G r C), D'.K D'.h₂ → D'.K D'.h₃ → ¬ D'.K D'.h₄ → Delivers G C r 2 := by
    intro D' j12' jh3' nh4'
    let K₄ : V → Prop := Join G D'.O D'.h₄
    have disjK : ∀ v, D'.K v → ¬ K₄ v := fun v kv k4 => nh4' (kv.trans k4.symm)
    have x4K4 : K₄ D'.x₄ := (Join.refl D'.O_h₄).tail (G.symm D'.x₄h₄) D'.O_x₄
    have nr4 : ¬ K₄ r := fun j => (D'.O_ne_r_w j.last).1 rfl
    have hcov4 : ∀ v, onSet D'.K v + onSet K₄ v ≤ onSet D'.O v := fun v => by
      by_cases a : D'.K v; · simp [onSet, O, a, disjK v a, a.last]
      by_cases b : K₄ v; · simp [onSet, O, a, b, b.last]
      simp [onSet, a, b]
    obtain ⟨u₄, z, hu₄, nz, u₄z, zw4, _⟩ :=
      cutless_of_two D'.conn K₄ D'.w₄ D'.w_ne_r.2.2.2 ⟨D'.h₄, .refl D'.O_h₄⟩ nr4 (fun _ _ => id)
    have cz : C z = 0 := (D'.not_O_iff_zero z).1 fun oz => nz (hu₄.tail u₄z oz)
    have send4 : Can G (onSet K₄ ⊞ single D'.x₄ 2) (single z 1) :=
      LeafFiveProof.FFFH.comp_send_rim (single D'.x₄ 2) (by simp [single])
        (Join.in_comp (x4K4.symm.trans hu₄) x4K4) u₄z nz
    have win_w1 : ∀ (D'' : FFHH G r C), D''.K D''.h₂ → D''.K D''.h₃ →
        ∀ (K4'' : V → Prop), (∀ v, onSet D''.K v + onSet K4'' v ≤ onSet D''.O v) →
        Can G (onSet K4'' ⊞ single D''.x₄ 2) (single D''.w₁ 1) → Delivers G C r 2 := by
      intro D'' j12'' jh3'' K4'' hcov'' s1
      have x3K'' : D''.K D''.x₃ := jh3''.tail (G.symm D''.x₃h₃) D''.O_x₃
      have w2 : Can G (onSet D''.K ⊞ D''.P₂ ⊞ single D''.x₃ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D''.f₂ (D''.K_conn D''.x₃ D''.h₂ x3K'' j12'')).more fun v => by
          by_cases e : v = D''.x₃ <;> simp [addBoard, single, e] <;> omega
      have w1 : Can G (onSet K4'' ⊞ single D''.x₄ 2 ⊞ single D''.w₁ 1) (single r 1) :=
        LeafFiveProof.can_join_door D''.f₁.door.1 s1 (Can.refl _)
      have step1 := (LeafFiveProof.full_neutral D''.f₁).left
        (onSet (fun v => D''.K v ∧ v ≠ D''.h₁) ⊞ D''.P₂ ⊞ single D''.x₃ 2 ⊞ (onSet K4'' ⊞ single D''.x₄ 2))
      have step2 : Can G ((single D''.h₁ 1 ⊞ single D''.w₁ 1) ⊞
          (onSet (fun v => D''.K v ∧ v ≠ D''.h₁) ⊞ D''.P₂ ⊞ single D''.x₃ 2 ⊞ (onSet K4'' ⊞ single D''.x₄ 2)))
          (single r 2) :=
        ((w2.add w1).more fun v => by
          have hon : onSet D''.K v ≤ single D''.h₁ 1 v + onSet (fun v => D''.K v ∧ v ≠ D''.h₁) v := by
            by_cases e : v = D''.h₁; · subst v; simp [onSet, single, D''.K_h₁]
            by_cases kv : D''.K v <;> simp [onSet, single, e, kv]
          simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      refine Can.deliver.1 ((step1.trans step2).more fun v => ?_)
      have hc := D''.cover v; have hcv := hcov'' v
      have hon : single D''.h₁ 1 v + onSet (fun v => D''.K v ∧ v ≠ D''.h₁) v ≤ onSet D''.K v := by
        by_cases e : v = D''.h₁; · subst v; simp [onSet, single, D''.K_h₁]
        by_cases kv : D''.K v <;> simp [onSet, single, e, kv]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    rcases D'.only_zero z cz with e | e | e | e | e
    · subst z
      exact D'.deliver_of_can (D'.K_joined_win j12') send4 fun v => by
        have hc := D'.cover v; have h4 := hcov4 v; unfold FFHH.O at h4; simp only [addBoard]; omega
    · subst z; exact win_w1 D' j12' jh3' K₄ hcov4 send4
    · subst z
      have hKeq : ∀ v, D'.swap12.K v ↔ D'.K v := fun v => ⟨fun j => j12'.trans j, fun j => j12'.symm.trans j⟩
      exact win_w1 D'.swap12 ((hKeq D'.h₁).2 D'.K_h₁) ((hKeq D'.h₃).2 jh3') K₄
        (fun v => by have := hcov4 v; by_cases kv : D'.K v <;> simp [onSet, O, hKeq v, kv] at this ⊢ <;> omega) send4
    · subst z
      -- `K₄ ~ w₃`: `K₄ ⊞ x₄ → w₃ (1)` + `x₃, h₃ → w₃ (1)` (first delivery), AND `two_full_win_rest` on `K \ {h₃}` (second delivery)!
      let K' : V → Prop := fun v => D'.K v ∧ v ≠ D'.h₃
      have h1' : K' D'.h₁ := ⟨D'.K_h₁, D'.dh₁₃⟩
      have h2' : K' D'.h₂ := ⟨j12', D'.dh₂₃⟩
      have sP1' : ∀ v, 1 ≤ D'.P₁ v → K' v := fun v hv =>
        ⟨D'.sP₁_K v hv, fun e => by have h1 := D'.f₁.le D'.h₃; have h2 := D'.f₁.even D'.h₃; rw [D'.ch₃] at h1; rw [e] at hv; omega⟩
      have sP2' : ∀ v, 1 ≤ D'.P₂ v → K' v := fun v hv =>
        ⟨D'.sP₂_K j12' v hv, fun e => by have h1 := D'.f₂.le D'.h₃; have h2 := D'.f₂.even D'.h₃; rw [D'.ch₃] at h1; rw [e] at hv; omega⟩
      have exK' : ∀ u v, K' u → G.adj u v → K' v ∨ v = D'.h₃ ∨ v = r ∨ D'.AllD v := fun u v hu uv => by
        by_cases vh : v = D'.h₃; · exact .inr (.inl vh)
        by_cases ov : D'.O v; · exact .inl ⟨hu.1.tail uv ov, vh⟩
        have cz' : C v = 0 := (D'.not_O_iff_zero v).1 ov
        rcases D'.only_zero v cz' with eq | eq | eq | eq | eq
        · exact .inr (.inr (.inl eq))
        · exact .inr (.inr (.inr (.inl eq)))
        · exact .inr (.inr (.inr (.inr (.inl eq))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl eq)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr eq)))))
      have hit1 : ∃ z', Join G K' D'.h₁ z' ∧ G.adj z' D'.h₃ :=
        (D'.K_conn D'.h₁ D'.h₃ D'.K_h₁ jh3').hit_first D'.dh₁₃
      have hit2 : ∃ z', Join G K' D'.h₂ z' ∧ G.adj D'.h₃ z' := by
        obtain ⟨z', jz', zh⟩ := (D'.K_conn D'.h₂ D'.h₃ j12' jh3').hit_first D'.dh₂₃
        exact ⟨z', jz', G.symm zh⟩
      have w2 : Can G (onSet K' ⊞ D'.P₁ ⊞ D'.P₂) (single r 1) :=
        D'.two_full_win_rest (fun _ h => h.1) (fun h => h.2 rfl) (D'.O_ne_r_w D'.O_h₃).1 h1' h2' sP1' sP2' exK' hit1 hit2
      have w1 : Can G (onSet K₄ ⊞ single D'.x₄ 2 ⊞ (single D'.x₃ 2 ⊞ single D'.h₃ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D'.door₃.1 send4 (LeafFiveProof.can_half_door D'.x₃h₃ D'.h₃w₃)
      refine D'.deliver_of_can w1 w2 fun v => ?_
      have hc := D'.cover v; have h4 := hcov4 v
      have hon : onSet K' v + single D'.h₃ 1 v ≤ onSet D'.K v := by
        by_cases e : v = D'.h₃; · subst v; simp [onSet, single, K', jh3']
        by_cases kv : D'.K v <;> simp [onSet, single, K', e, kv]
      unfold FFHH.O at h4; simp only [addBoard]; omega
    · exact absurd e zw4
  by_cases jh3 : D.K D.h₃
  · exact one_out D j12 jh3 (hmiss.resolve_left fun n => n jh3)
  by_cases jh4 : D.K D.h₄
  · exact one_out D.swap34 j12 jh4 jh3
  -- Both `h₃ ∉ K` and `h₄ ∉ K`!
  let K₃ : V → Prop := Join G D.O D.h₃
  let K₄ : V → Prop := Join G D.O D.h₄
  let S_p : V → Prop := fun v => K₃ v ∨ K₄ v
  have disjK : ∀ v, D.K v → ¬ S_p v := fun v kv sp => sp.elim (fun j => jh3 (kv.trans j.symm)) (fun j => jh4 (kv.trans j.symm))
  have subO : ∀ v, S_p v → D.O v := fun v sp => sp.elim (fun j => j.last) (fun j => j.last)
  have x3K3 : K₃ D.x₃ := (Join.refl D.O_h₃).tail (G.symm D.x₃h₃) D.O_x₃
  have x4K4 : K₄ D.x₄ := (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄
  have send_Sp : ∀ {z : V}, ¬ S_p z → (∃ u, S_p u ∧ G.adj u z) →
      Can G (onSet S_p ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single z 1) := fun {z} nz ⟨u, hu, uz⟩ => by
    rcases hu with j3 | j4
    · exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₃ 2) (by simp [single])
        ((Join.in_comp (x3K3.symm.trans j3) x3K3).mono fun _ h => .inl h) uz nz).more fun v => by simp only [addBoard]; omega
    · exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₄ 2) (by simp [single])
        ((Join.in_comp (x4K4.symm.trans j4) x4K4).mono fun _ h => .inr h) uz nz).more fun v => by simp only [addBoard]; omega
  have nrS : ¬ S_p r := fun h => (D.O_ne_r_w (subO r h)).1 rfl
  by_cases rS : ∃ u, S_p u ∧ G.adj u r
  · exact D.deliver_of_can (D.K_joined_win j12) (send_Sp nrS rS) fun v => by
      have hc := D.cover v
      have hon : onSet D.K v + onSet S_p v ≤ onSet D.O v := by
        by_cases a : D.K v; · simp [onSet, O, a, disjK v a, a.last]
        by_cases b : S_p v; · simp [onSet, O, a, b, subO v b]
        simp [onSet, a, b]
      unfold FFHH.O at hon; simp only [addBoard]; omega
  by_cases w1S : ∃ u, S_p u ∧ G.adj u D.w₁
  · have nw1 : ¬ S_p D.w₁ := fun h => (D.O_ne_r_w (subO D.w₁ h)).2.1 rfl
    exact D.win_K_plus_w1 j12 jh3 jh4 disjK subO (send_Sp nw1 w1S)
  by_cases w2S : ∃ u, S_p u ∧ G.adj u D.w₂
  · have nw2 : ¬ S_p D.w₂ := fun h => (D.O_ne_r_w (subO D.w₂ h)).2.2.1 rfl
    have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
    exact D.swap12.win_K_plus_w1 ((hKeq D.h₁).2 D.K_h₁) (fun j => jh3 ((hKeq D.h₃).1 j))
      (fun j => jh4 ((hKeq D.h₄).1 j)) (fun v kv => disjK v ((hKeq v).1 kv)) subO (send_Sp nw2 w2S)
  -- `S_p` misses `r, w₁, w₂` ⇒ `N(S_p) ⊆ {w₃, w₄}` (`sites ≤ 2 ≤ 3`) ⇒ `L1` (`upN_region_two_pairs`) wins #2!
  let D2 : V → Prop := fun d => d = D.w₃ ∨ d = D.w₄
  have few2 : sites G D2 ≤ 3 := by
    have h := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄)
    have := sites_eq_one_6a (G := G) D.w₃; have := sites_eq_one_6a (G := G) D.w₄
    dsimp only [D2]; omega
  have dr2 : ¬ D2 r := fun h => D.allD_nr (.inr (.inr h))
  have disjD2 : ∀ v, S_p v → ¬ D2 v := fun v sp hd => by
    have ov := subO v sp; have := D.allD_zero (.inr (.inr hd)); unfold O at ov; omega
  have exS : ∀ u v, S_p u → G.adj u v → S_p v ∨ D2 v := fun u v hu uv => by
    by_cases ov : D.O v; · exact .inl (hu.elim (fun j => .inl (j.tail uv ov)) (fun j => .inr (j.tail uv ov)))
    have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
    rcases D.only_zero v cz with e | e | e | e | e
    · exact absurd ⟨u, hu, e ▸ uv⟩ rS
    · exact absurd ⟨u, hu, e ▸ uv⟩ w1S
    · exact absurd ⟨u, hu, e ▸ uv⟩ w2S
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  let U : Board V := single D.x₃ 1 ⊞ single D.x₄ 1
  have mU : mass G U = 2 := by simp only [U, mass_add, mass_single]
  have suppU : ∀ v, 1 ≤ U v → S_p v := fun v hv => by
    by_cases e3 : v = D.x₃; · exact e3 ▸ .inl x3K3
    by_cases e4 : v = D.x₄; · exact e4 ▸ .inr x4K4
    simp [U, addBoard, single, e3, e4] at hv
  obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrS dr2 disjD2 exS suppU (by omega) few2
  have w2 : Can G (onSet S_p ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single r 1) :=
    ((Can.deliver.2 hdel).more fun v => by simp only [U, addBoard, Nat.mul_add, two_mul_single_6a]; omega).trans
      (Can.move (D.allD_adj_r (.inr (.inr hd))))
  exact D.deliver_of_can (D.K_joined_win j12) w2 fun v => by
    have hc := D.cover v
    have hon : onSet D.K v + onSet S_p v ≤ onSet D.O v := by
      by_cases a : D.K v; · simp [onSet, O, a, disjK v a, a.last]
      by_cases b : S_p v; · simp [onSet, O, a, b, subO v b]
      simp [onSet, a, b]
    unfold FFHH.O at hon; simp only [addBoard]; omega

/-! ## Section 4: `GoodCut6A`, `goodCut6A_or_win`, `shrink`, and `exists_maximal` -/

/-- A `GoodCut6A` is a subset `R ⊆ K` holding `x₃, x₄` with a single `K`-exit `c ∈ K \ R`,
    missing `r, w₁, w₂`. -/
structure GoodCut6A (R : V → Prop) (c : V) : Prop where
  sub : ∀ v, R v → D.K v
  x3 : R D.x₃
  x4 : R D.x₄
  cK : D.K c
  nc : ¬ R c
  exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c
  noR : ∀ u, R u → ¬ G.adj u r
  no1 : ∀ u, R u → ¬ G.adj u D.w₁
  no2 : ∀ u, R u → ¬ G.adj u D.w₂

theorem GoodCut6A.nh1 {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c) : ¬ R D.h₁ :=
  fun h => Gcut.no1 D.h₁ h D.f₁.hw

theorem GoodCut6A.nh2 {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c) : ¬ R D.h₂ :=
  fun h => Gcut.no2 D.h₂ h D.f₂.hw

theorem GoodCut6A.ex_all {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c) :
    ∀ u v, R u → G.adj u v → R v ∨ v = c ∨ v = D.w₃ ∨ v = D.w₄ := fun u v hu uv => by
  by_cases rv : R v; · exact .inl rv
  by_cases ov : D.O v; · exact .inr (.inl (Gcut.exitK u v hu uv ((Gcut.sub u hu).tail uv ov) rv))
  have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
  rcases D.only_zero v cz with e | e | e | e | e
  · exact absurd (e ▸ uv) (Gcut.noR u hu)
  · exact absurd (e ▸ uv) (Gcut.no1 u hu)
  · exact absurd (e ▸ uv) (Gcut.no2 u hu)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr e))

theorem GoodCut6A.shrink {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c) :
    ∃ R' : V → Prop, D.GoodCut6A R' c ∧ (∀ v, R' v → R v) ∧
      (∀ v, R' v → Join G R' D.x₃ v ∨ Join G R' D.x₄ v) := by
  let R' : V → Prop := fun v => Join G R D.x₃ v ∨ Join G R D.x₄ v
  have subR : ∀ v, R' v → R v := fun v hv => hv.elim (fun j => j.last) (fun j => j.last)
  refine ⟨R', ⟨fun v hv => Gcut.sub v (subR v hv), .inl (.refl Gcut.x3), .inr (.refl Gcut.x4),
    Gcut.cK, fun h => Gcut.nc (subR c h), fun u v hu uv kv nrv => ?_,
    fun u hu => Gcut.noR u (subR u hu), fun u hu => Gcut.no1 u (subR u hu), fun u hu => Gcut.no2 u (subR u hu)⟩,
    subR, fun v hv => hv.elim (fun j => .inl ((Join.in_comp j (.refl Gcut.x3)).mono fun _ h => .inl h))
      (fun j => .inr ((Join.in_comp j (.refl Gcut.x4)).mono fun _ h => .inr h))⟩
  have nrvR : ¬ R v := fun rv => nrv (hu.elim (fun j => .inl (j.tail uv rv)) (fun j => .inr (j.tail uv rv)))
  exact Gcut.exitK u v (subR u hu) uv kv nrvR

theorem GoodCut6A.exists_maximal {R₀ : V → Prop} {c₀ : V} (G0 : D.GoodCut6A R₀ c₀) :
    ∃ R c, D.GoodCut6A R c ∧ ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R := by
  classical
  have haux : ∀ k, (∃ R c, D.GoodCut6A R c ∧ G.order - sites G R ≤ k) →
      ∃ R c, D.GoodCut6A R c ∧ ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R := by
    intro k
    induction k with
    | zero =>
      rintro ⟨R, c, hG, hle⟩
      refine ⟨R, c, hG, fun R' _ _ => ?_⟩
      have h1 : sites G R' ≤ G.order := by
        unfold sites
        exact Nat.le_trans (total_le_total (f := fun v => if R' v then 1 else 0) (g := fun _ => 1) fun _ _ => by split <;> omega)
          (Nat.le_of_eq total_ones_6a0)
      omega
    | succ k ih =>
      rintro ⟨R, c, hG, hle⟩
      by_cases hmax : ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R
      · exact ⟨R, c, hG, hmax⟩
      · have hex : ∃ R' c', D.GoodCut6A R' c' ∧ sites G R < sites G R' :=
          Classical.byContradiction fun no => hmax fun R' c' h' =>
            Classical.byContradiction fun gt => no ⟨R', c', h', by omega⟩
        obtain ⟨R', c', hG', hgt⟩ := hex
        exact ih ⟨R', c', hG', by omega⟩
  exact haux G.order ⟨R₀, c₀, G0, by omega⟩

theorem goodCut6A_or_win (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄) :
    Delivers G C r 2 ∨ ∃ R c, D.GoodCut6A R c := by
  classical
  let Pass : V → Prop := D.K
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₁ ∨ v = D.w₂
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := single D.x₃ 1 ⊞ single D.x₄ 1
  have x3K : D.K D.x₃ := jh₃.tail (G.symm D.x₃h₃) D.O_x₃
  have x4K : D.K D.x₄ := jh₄.tail (G.symm D.x₄h₄) D.O_x₄
  have nSink_K : ∀ v, D.K v → ¬ Sink v := fun v kv hs => by
    have h := D.O_ne_r_w kv.last
    rcases hs with e | e | e <;> subst v
    · exact h.1 rfl
    · exact h.2.1 rfl
    · exact h.2.2.1 rfl
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have n3 : v ≠ D.x₃ := fun e => nSink_K D.x₃ x3K (e ▸ hs)
    have n4 : v ≠ D.x₄ := fun e => nSink_K D.x₄ x4K (e ▸ hs)
    simp [sup, addBoard, single, n3, n4]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨R, hR0, hcut⟩
  · left
    have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₁ ∨ v = D.w₂ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₁ ∨ v = D.w₂ <;> simp [Sink, h]).trans mhit
    refine LeafFiveProof.flow2_wins D.f₁ D.f₂ D.dw₁₂ D.dh₁₂ D.root sup Pass (fun v => ?_) m madj mstop mhit' mcap mbal
    have hc := D.cover v
    have h2 : 2 * sup v = single D.x₃ 2 v + single D.x₄ 2 v := by
      simp only [sup, addBoard, Nat.mul_add, two_mul_single_6a]
    by_cases kv : D.K v
    · simp only [Pass, if_pos kv, h2]; have ov := kv.last; simp only [onSet, if_pos ov] at hc; omega
    · simp only [Pass, if_neg kv, h2]; omega
  · right
    let U : V → Prop := fun v => R v ∧ D.K v
    have cutU : total G.verts (fun v => if ¬ U v then sup v else 0) +
        sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
        (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) ≤ 1 := by
      have hsup : total G.verts (fun v => if ¬ U v then sup v else 0) =
          total G.verts (fun v => if ¬ R v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases kv : D.K v; · by_cases rv : R v <;> simp [U, rv, kv]
          · have n3 : v ≠ D.x₃ := fun e => kv (e ▸ x3K)
            have n4 : v ≠ D.x₄ := fun e => kv (e ▸ x4K)
            simp [sup, addBoard, single, n3, n4]
      have eq_rhs : sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
          (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) =
          total G.verts (fun w =>
            (if ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, U u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₁ then (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₁),
          total_ite_eq G.nodup (G.complete D.w₂)]
        unfold sites; congr 3
        exact total_congr fun w _ => by by_cases h : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w <;> simp [h]
      have le_cut : total G.verts (fun w =>
            (if ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, U u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₁ then (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        have nrK : ¬ D.K r := fun k => nSink_K r k (.inl rfl)
        have nw1K : ¬ D.K D.w₁ := fun k => nSink_K D.w₁ k (.inr (.inl rfl))
        have nw2K : ¬ D.K D.w₂ := fun k => nSink_K D.w₂ k (.inr (.inr rfl))
        by_cases wr : w = r
        · subst w; have hnr : ¬ R r := fun hr => hR0 r hr (.inl rfl)
          simp only [nrK, D.w_ne_r.1.symm, D.w_ne_r.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, U u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            have h1 : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩
            have h2 : ¬ R r ∧ ∃ u, R u ∧ G.adj u r := ⟨hnr, u, hu.1, ur⟩
            have hs : Sink r := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_pos rfl]; omega
          · simp only [if_neg ex]; omega
        · by_cases ww1 : w = D.w₁
          · subst w; have hnw : ¬ R D.w₁ := fun hr => hR0 D.w₁ hr (.inr (.inl rfl))
            simp only [nw1K, D.w_ne_r.1, D.dw₁₂, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, U u ∧ G.adj u D.w₁
            · obtain ⟨u, hu, uw⟩ := ex
              have h1 : ∃ u, U u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩
              have h2 : ¬ R D.w₁ ∧ ∃ u, R u ∧ G.adj u D.w₁ := ⟨hnw, u, hu.1, uw⟩
              have hs : Sink D.w₁ := .inr (.inl rfl)
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.1]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww2 : w = D.w₂
            · subst w; have hnw : ¬ R D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inr rfl))
              simp only [nw2K, D.w_ne_r.2.1, D.dw₁₂.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, U u ∧ G.adj u D.w₂
              · obtain ⟨u, hu, uw⟩ := ex
                have h1 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
                have h2 : ¬ R D.w₂ ∧ ∃ u, R u ∧ G.adj u D.w₂ := ⟨hnw, u, hu.1, uw⟩
                have hs : Sink D.w₂ := .inr (.inr rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
              · simp only [if_neg ex]; omega
            · simp only [wr, ww1, ww2, if_false]
              by_cases hw : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w
              · obtain ⟨nuw, kw, u, hu, uw⟩ := hw
                have h1 : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w := ⟨nuw, kw, u, hu, uw⟩
                have nrw : ¬ R w := fun hr => nuw ⟨hr, kw⟩
                have h2 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w := ⟨nrw, u, hu.1, uw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww1 ww2)
                have hp : Pass w := kw
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos hp]; omega
              · simp only [if_neg hw]; omega
      omega
    have u_some : ∃ x, U x := by
      apply Classical.byContradiction; intro no
      have h2 : total G.verts sup ≤ total G.verts (fun v => if ¬ U v then sup v else 0) :=
        total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
      have ms : total G.verts sup = 2 := by
        show mass G (single D.x₃ 1 ⊞ single D.x₄ 1) = 2; simp only [mass_add, mass_single]
      omega
    have nh12 : ¬ U D.h₁ ∨ ¬ U D.h₂ := by
      apply Classical.byContradiction; intro h
      have h1 : U D.h₁ := Classical.byContradiction fun n => h (.inl n)
      have h2 : U D.h₂ := Classical.byContradiction fun n => h (.inr n)
      have e1 : ∃ u, U u ∧ G.adj u D.w₁ := ⟨D.h₁, h1, D.f₁.hw⟩
      have e2 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨D.h₂, h2, D.f₂.hw⟩
      rw [if_pos e1, if_pos e2] at cutU; omega
    have hsh1 : 1 ≤ sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) := by
      obtain ⟨a₀, ha₀⟩ := u_some
      rcases nh12 with n1 | n2
      · obtain ⟨a, b, ua, kb, nub, ab⟩ := exists_shell_of_conn D.K_conn ha₀.2 ha₀ D.K_h₁ n1
        have := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) (a := b) ⟨nub, kb, a, ua, ab⟩
        omega
      · obtain ⟨a, b, ua, kb, nub, ab⟩ := exists_shell_of_conn D.K_conn ha₀.2 ha₀ j12 n2
        have := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) (a := b) ⟨nub, kb, a, ua, ab⟩
        omega
    have hsh_eq1 : sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) = 1 := by omega
    have hsup0 : total G.verts (fun v => if ¬ U v then sup v else 0) = 0 := by omega
    have hx3 : U D.x₃ := by
      apply Classical.byContradiction; intro nx
      have hle := le_total_of_mem (f := fun v => if ¬ U v then sup v else 0) (G.complete D.x₃)
      have hpos : (if ¬ U D.x₃ then sup D.x₃ else 0) ≥ 1 := by simp [nx, sup, addBoard, single]
      omega
    have hx4 : U D.x₄ := by
      apply Classical.byContradiction; intro nx
      have hle := le_total_of_mem (f := fun v => if ¬ U v then sup v else 0) (G.complete D.x₄)
      have hpos : (if ¬ U D.x₄ then sup D.x₄ else 0) ≥ 1 := by simp [nx, sup, addBoard, single]
      omega
    have hnoR : ∀ u, U u → ¬ G.adj u r := fun u hu ur => by
      have : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩; rw [if_pos this] at cutU; omega
    have hno1 : ∀ u, U u → ¬ G.adj u D.w₁ := fun u hu uw => by
      have : ∃ u, U u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩; rw [if_pos this] at cutU; omega
    have hno2 : ∀ u, U u → ¬ G.adj u D.w₂ := fun u hu uw => by
      have : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩; rw [if_pos this] at cutU; omega
    obtain ⟨c, hc⟩ := site_of (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) (by omega)
    refine ⟨U, c, fun _ h => h.2, hx3, hx4, hc.2.1, hc.1, fun u v hu uv kv nuv => ?_, hnoR, hno1, hno2⟩
    apply Classical.byContradiction; intro vc
    have d1 := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) hc
    have d2 := sites_drop (G := G) (p := fun w => (¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ c)
      (a := v) ⟨⟨nuv, kv, u, hu, uv⟩, vc⟩
    omega

end FFHH
end Seven
#print axioms Seven.L6_singleton_c_contradiction
#print axioms Seven.Z8_q1_h2_h3_contradiction
#print axioms Seven.FFHH.not_joined_12
#print axioms Seven.FFHH.not_both_34
#print axioms Seven.FFHH.goodCut6A_or_win
