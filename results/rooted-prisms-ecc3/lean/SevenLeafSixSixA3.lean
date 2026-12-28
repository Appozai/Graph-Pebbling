import SevenLeafSixSixA2

/-! # Shape `6A` (`FFHH`) — Part 3: `case_c_generic` and `FFHH.delivers_two` (CLOSES 6A)

    1. Section 1: `not_delivers_one_pair_one_extra` (`Phi ≤ 1`) and `L6_general_M_contradiction`
       (generalization of `L6_singleton_c_contradiction` to any `M ∋ c` exiting `K` at `{s₁, s₂}`).
    2. Section 2: `FFHH.clear_Kout_r_w3_w4_generic` (for `P₁ c = P₂ c = 0`) and
       `FFHH.clear_Kout_r_w3_w4_P1c` (for `1 ≤ P₁ c`).
    3. Section 3: `FFHH.generic_c_sep_h1_h2` and `FFHH.case_c_generic_subcaseA`.
    4. Section 4: `FFHH.case_c_generic_subcaseB`, `FFHH.case_c_generic`, and `FFHH.delivers_two`. -/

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

/-! ## Section 1: `not_delivers_one_pair_one_extra` and `L6_general_M_contradiction` -/

private theorem total_zero_6a3 (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

private theorem total_ones_6a3 : total G.verts (fun _ => 1) = G.order := by
  change total G.verts (fun _ => 1) = G.verts.length
  induction G.verts with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]; omega

private theorem can_of_step_6a3 {A B : Board V} (h : Step G A B) : Can G A B :=
  ⟨B, Reach.tail (Reach.refl A) h, fun _ => Nat.le_refl _⟩

private theorem step_eq_hop_6a3 {B₁ B₂ : Board V} (hst : Step G B₁ B₂) :
    ∃ u v, G.adj u v ∧ 2 ≤ B₁ u ∧ B₂ = hop B₁ u v := by
  rcases hst with ⟨u, v, huv, hu, h1, h2, h3⟩
  refine ⟨u, v, huv, hu, funext fun x => ?_⟩
  by_cases xu : x = u
  · subst xu; simp [hop]; omega
  · by_cases xv : x = v
    · subst xv; simp [hop, xu, h2]
    · simp [hop, xu, xv, h3 x xu xv]

private theorem total_hop_step_6a3 (B : Board V) {u v : V} (uv : u ≠ v) (f : V → Nat → Nat) :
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
      rw [List.nodup_cons] at nd; simp only [total]
      by_cases ca : c = a
      · subst ca
        have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left ab.symm
        have aux : ∀ (ys : List V), ys.Nodup → b ∈ ys → (∀ x, x ∈ ys → x ≠ b → p x = q x) →
            total ys p + q b = total ys q + p b := by
          intro ys; induction ys with
          | nil => intro _ h; simp at h
          | cons d ys ihy =>
            intro ndy hby hpy; rw [List.nodup_cons] at ndy; simp only [total]
            by_cases db : d = b
            · subst db
              have hr : total ys p = total ys q := total_congr fun x hx =>
                hpy x (List.mem_cons_of_mem _ hx) fun e => ndy.1 (e ▸ hx)
              omega
            · have hby' : b ∈ ys := (List.mem_cons.1 hby).resolve_left (Ne.symm db)
              have hd : p d = q d := hpy d (List.mem_cons_self ..) db
              have := ihy ndy.2 hby' fun x hx xb => hpy x (List.mem_cons_of_mem _ hx) xb
              omega
        have := aux xs nd.2 hb' fun x hx xb => heq x (List.mem_cons_of_mem _ hx) (fun e => nd.1 (e ▸ hx)) xb
        omega
      · by_cases cb : c = b
        · subst cb
          have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left ab
          have aux : ∀ (ys : List V), ys.Nodup → a ∈ ys → (∀ x, x ∈ ys → x ≠ a → p x = q x) →
              total ys p + q a = total ys q + p a := by
            intro ys; induction ys with
            | nil => intro _ h; simp at h
            | cons d ys ihy =>
              intro ndy hay hpy; rw [List.nodup_cons] at ndy; simp only [total]
              by_cases da : d = a
              · subst da
                have hr : total ys p = total ys q := total_congr fun x hx =>
                  hpy x (List.mem_cons_of_mem _ hx) fun e => ndy.1 (e ▸ hx)
                omega
              · have hay' : a ∈ ys := (List.mem_cons.1 hay).resolve_left (Ne.symm da)
                have hd : p d = q d := hpy d (List.mem_cons_self ..) da
                have := ihy ndy.2 hay' fun x hx xa => hpy x (List.mem_cons_of_mem _ hx) xa
                omega
          have := aux xs nd.2 ha' fun x hx xa => heq x (List.mem_cons_of_mem _ hx) xa (fun e => nd.1 (e ▸ hx))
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

/-- Universal 1-pair barrier: `onSet M ⊞ single a 2 ⊞ single q 1` NEVER delivers `2` to any `w ∉ M ∪ {q}`! -/
theorem not_delivers_one_pair_one_extra {M : V → Prop} {a q w : V}
    (ha : M a) (nq : ¬ M q) (nw : ¬ M w) (qw : q ≠ w) :
    ¬ Delivers G (onSet M ⊞ single a 2 ⊞ single q 1) w 2 := by
  classical
  let B₀ : Board V := onSet M ⊞ single a 2 ⊞ single q 1
  let f : V → Nat → Nat := fun x n => if M x ∨ x = q then n / 2 else n
  let Phi : Board V → Nat := fun B => total G.verts (fun x => f x (B x))
  have hinv : ∀ B, Reach G B₀ B → Phi B ≤ 1 := by
    intro B hr
    induction hr with
    | refl =>
      have h1 : Phi B₀ = total G.verts (fun x => if x = a then 1 else 0) :=
        total_congr fun x _ => by
          by_cases xa : x = a
          · subst x; have aq : a ≠ q := fun e => nq (e ▸ ha)
            simp [f, B₀, addBoard, onSet, single, ha, aq]
          · by_cases mx : M x
            · have xq : x ≠ q := fun e => nq (e ▸ mx)
              simp [f, B₀, addBoard, onSet, single, mx, xa, xq]
            · by_cases xq : x = q
              · subst x; simp [f, B₀, addBoard, onSet, single, nq, xa]
              · simp [f, B₀, addBoard, onSet, single, mx, xa, xq]
      rw [h1, total_ite_eq G.nodup (G.complete a)]; omega
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6a3 hst
      have uv : u ≠ v := fun e => G.irrefl u (e ▸ huv)
      have hs : Phi (hop B₁ u v) + f u (B₁ u) + f v (B₁ v) = Phi B₁ + f u (B₁ u - 2) + f v (B₁ v + 1) :=
        total_hop_step_6a3 (G := G) B₁ uv f
      have hd : f u (B₁ u - 2) + 1 ≤ f u (B₁ u) := by
        dsimp only [f]; split <;> omega
      have hg : f v (B₁ v + 1) ≤ f v (B₁ v) + 1 := by
        dsimp only [f]; split <;> omega
      omega
  intro ⟨B, hr, hbw⟩
  have h1 := hinv B hr
  have hle := le_total_of_mem (f := fun x => f x (B x)) (G.complete w)
  have hfw : f w (B w) = B w := by simp [f, nw, qw.symm]
  dsimp only [Phi] at h1; omega

/-- **Generalized 6-zero 2-cut contradiction (`L6_general_M_contradiction`):**
    Any `M ⊆ V \ {r, w₁..w₄, s₁, s₂}` with `c ∈ M` exiting ONLY to `R ∪ {s₁, s₂}` (`M \ {c} ≁ R`),
    while `V \ (R ∪ M ∪ {r, w₁..w₄})` misses `r, w₃, w₄`, and `R ⊞ P₃₄ ⊞ single c 3` fails `w₃, w₄ (2)`,
    contradicts `UpN G r`! -/
theorem L6_general_M_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ c s₁ s₂ : V} {R M : V → Prop} {P₃₄ : Board V}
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
    (hP3_supp : ∀ v, 1 ≤ P₃₄ v → R v) (hP3_four : mass G P₃₄ = 4) (hP3_ev : ∀ v, P₃₄ v % 2 = 0)
    (hno3 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 3) w₃ 2)
    (hno4 : ¬ Delivers G (onSet R ⊞ P₃₄ ⊞ single c 3) w₄ 2) : False := by
  classical
  have hc0 := hsubM c hc
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = s₁
  let M' : V → Prop := fun v => M v ∧ v ≠ c
  let T : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ R v ∧ ¬ M v ∧ v ≠ s₁ ∧ v ≠ s₂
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
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6a3
    unfold mass at hP3_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₃₄ v + single c 2 v) = G.order
    rw [total_add, total_add]
    have mc : total G.verts (single c 2) = 2 := mass_single (G := G) c 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let fR : V → Nat → Nat := fun x n => if R x then n / 2 else 0
  let fM' : V → Nat → Nat := fun x n => if M' x then 2 * (n - 1) else 0
  let fT : V → Nat → Nat := fun x n => if T x then 4 * (n - 1) else 0
  let ER : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let EM' : Board V → Nat := fun B => total G.verts (fun x => fM' x (B x))
  let ET : Board V → Nat := fun B => total G.verts (fun x => fT x (B x))
  let Phi_out : Board V → Nat := fun B => EM' B + 2 * (B s₁ + B s₂) + ET B
  let E12 : Board V → Nat := fun B => Phi_out B + ER B + B c + 4 * (B w₁ + B w₂)
  let fQout : V → Nat → Nat := fun x n =>
    if ¬ R x ∧ x ≠ c ∧ x ≠ w₃ ∧ x ≠ w₄ then (if Zero x then n else n - 1) else 0
  let Q_out : Board V → Nat := fun B => total G.verts (fun x => fQout x (B x))
  let MR : Board V → Board V := fun B x =>
    if R x then B x else if x = c then B c + Q_out B else if x = w₃ ∨ x = w₄ then B x else 0
  have hinv : ∀ B, Reach G L B →
      B r = 0 ∧ B w₁ + B w₂ ≤ 1 ∧ B w₃ ≤ 1 ∧ B w₄ ≤ 1 ∧ E12 B ≤ 7 ∧
      Can G (onSet R ⊞ P₃₄ ⊞ single c 3) (MR B) := by
    intro B hr
    induction hr with
    | refl =>
      have hnzR : ∀ x, R x → ¬ Zero x := fun x rx hz => by
        have h := hsubR x rx
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h.1 rfl
        · exact h.2.1 rfl
        · exact h.2.2.1 rfl
        · exact h.2.2.2.1 rfl
        · exact h.2.2.2.2 rfl
        · exact hs1.2.2.2.2.2 rx
      have hnz_c : ¬ Zero c := fun hz => by
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hc0.1 rfl
        · exact hc0.2.1 rfl
        · exact hc0.2.2.1 rfl
        · exact hc0.2.2.2.1 rfl
        · exact hc0.2.2.2.2.1 rfl
        · exact dcs1 rfl
      have hnz_s2 : ¬ Zero s₂ := fun hz => by
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs2.1 rfl
        · exact hs2.2.1 rfl
        · exact hs2.2.2.1 rfl
        · exact hs2.2.2.2.1 rfl
        · exact hs2.2.2.2.2.1 rfl
        · exact ds12.symm rfl
      have hLz : ∀ z, Zero z → L z = 0 := fun z hz => by
        have hp3 : P₃₄ z = 0 := Classical.byContradiction fun hn => hnzR z (hP3_supp z (by omega)) hz
        have nc : z ≠ c := fun e => hnz_c (e ▸ hz)
        simp [L, hz, hp3, single, nc]
      have hER0 : ER L = 2 := by
        have h1 : total G.verts (fun x => fR x (L x)) = total G.verts (fun x => P₃₄ x / 2) :=
          total_congr fun x _ => by
            by_cases rx : R x
            · have xc : x ≠ c := fun e => hc0.2.2.2.2.2.1 (e ▸ rx)
              have ev := hP3_ev x
              simp only [fR, if_pos rx, L, if_neg (hnzR x rx), single, if_neg xc, Nat.add_zero]; omega
            · have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => rx (hP3_supp x (by omega))
              simp [fR, rx, hp3]
        have h2 : total G.verts (fun x => P₃₄ x / 2) + total G.verts (fun x => P₃₄ x / 2) = total G.verts P₃₄ := by
          rw [← total_add]; exact total_congr fun x _ => by have := hP3_ev x; omega
        unfold mass at hP3_four; dsimp only [ER]; omega
      have hEM'0 : EM' L = 0 := by
        have h1 : total G.verts (fun x => fM' x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases mx : M' x
            · have hm := hsubM x mx.1
              have nz : ¬ Zero x := fun hz => by
                rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hm.1 rfl
                · exact hm.2.1 rfl
                · exact hm.2.2.1 rfl
                · exact hm.2.2.2.1 rfl
                · exact hm.2.2.2.2.1 rfl
                · exact hm.2.2.2.2.2.2.1 rfl
              have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => hm.2.2.2.2.2.1 (hP3_supp x (by omega))
              simp [fM', mx, L, nz, hp3, single, mx.2]
            · simp [fM', mx]
        exact h1.trans (total_zero_6a3 G.verts)
      have hET0 : ET L = 0 := by
        have h1 : total G.verts (fun x => fT x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases tx : T x
            · have nz : ¬ Zero x := fun hz => by
                rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
                · exact tx.1 rfl
                · exact tx.2.1 rfl
                · exact tx.2.2.1 rfl
                · exact tx.2.2.2.1 rfl
                · exact tx.2.2.2.2.1 rfl
                · exact tx.2.2.2.2.2.2.2.1 rfl
              have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => tx.2.2.2.2.2.1 (hP3_supp x (by omega))
              have xc : x ≠ c := fun e => tx.2.2.2.2.2.2.1 (e ▸ hc)
              simp [fT, tx, L, nz, hp3, single, xc]
            · simp [fT, tx]
        exact h1.trans (total_zero_6a3 G.verts)
      have hLc : L c = 3 := by
        have hp3 : P₃₄ c = 0 := Classical.byContradiction fun hn => hc0.2.2.2.2.2.1 (hP3_supp c (by omega))
        simp [L, hnz_c, hp3, single]
      have hLs2 : L s₂ = 1 := by
        have hp3 : P₃₄ s₂ = 0 := Classical.byContradiction fun hn => hs2.2.2.2.2.2 (hP3_supp s₂ (by omega))
        simp [L, hnz_s2, hp3, single, dcs2.symm]
      have hLr := hLz r (.inl rfl); have hLw1 := hLz w₁ (.inr (.inl rfl))
      have hLw2 := hLz w₂ (.inr (.inr (.inl rfl))); have hLw3 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      have hLw4 := hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl))))); have hLs1 := hLz s₁ (.inr (.inr (.inr (.inr (.inr rfl)))))
      have hPhi0 : Phi_out L = 2 := by dsimp only [Phi_out]; omega
      have hQout0 : Q_out L = 0 := by
        have h1 : total G.verts (fun x => fQout x (L x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases hx : ¬ R x ∧ x ≠ c ∧ x ≠ w₃ ∧ x ≠ w₄
            · by_cases zx : Zero x
              · simp [fQout, hx, zx, hLz x zx]
              · have hp3 : P₃₄ x = 0 := Classical.byContradiction fun hn => hx.1 (hP3_supp x (by omega))
                simp [fQout, hx, zx, L, hp3, single, hx.2.1]
            · simp [fQout, hx]
        exact h1.trans (total_zero_6a3 G.verts)
      refine ⟨hLr, by omega, by omega, by omega, by dsimp only [E12]; omega, ?_⟩
      refine (Can.refl _).less fun x => ?_
      by_cases rx : R x
      · have xc : x ≠ c := fun e => hc0.2.2.2.2.2.1 (e ▸ rx)
        simp [MR, L, hnzR x rx, rx, onSet, addBoard, single, xc]
      · by_cases xc : x = c; · subst x; simp [MR, rx, hLc, hQout0, addBoard, onSet, single]
        by_cases xw : x = w₃ ∨ x = w₄
        · rcases xw with e | e <;> (subst x; simp [MR, rx, xc, hLw3, hLw4])
        · simp [MR, rx, xc, xw]
    | @tail B₁ B₂ _ hst ih =>
      rcases ih with ⟨hbr, hbw12, hbw3, hbw4, hE12, hcanR⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop_6a3 hst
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
            · exact hc0.1 rc.symm
            · exact wr₃ rw3.symm
            · exact wr₄ rw4.symm
          · by_cases mu : M u
            · rcases exM u r mu huv with rm | rr | rs1 | rs2
              · exact (hsubM r rm).1 rfl
              · exact (hsubR r rr).1 rfl
              · exact hs1.1 rs1.symm
              · exact hs2.1 rs2.symm
            · exact (exT u r hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 ru mu huv).1 rfl
        simp [hop, hu_nr.symm, vr.symm, hbr]
      let wP : V → Nat → Nat := fun x n =>
        if M' x then 2 * (n - 1) else if x = s₁ ∨ x = s₂ then 2 * n else if T x then 4 * (n - 1) else 0
      have hP_step : Phi_out (hop B₁ u v) + wP u (B₁ u) + wP v (B₁ v) =
          Phi_out B₁ + wP u (B₁ u - 2) + wP v (B₁ v + 1) := by
        have h1 : ∀ B : Board V, total G.verts (fun x => wP x (B x)) = Phi_out B := fun B => by
          have hcon : total G.verts (fun x => wP x (B x)) =
              total G.verts (fun x => fM' x (B x) + (if x = s₁ then 2 * B s₁ else 0) + (if x = s₂ then 2 * B s₂ else 0) + fT x (B x)) :=
            total_congr fun x _ => by
              by_cases mx : M' x
              · have hm := hsubM x mx.1
                have nt : ¬ T x := fun t => t.2.2.2.2.2.2.1 mx.1
                simp [wP, fM', fT, mx, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, nt]
              · by_cases xs1 : x = s₁
                · subst x; have nt : ¬ T s₁ := fun t => t.2.2.2.2.2.2.2.1 rfl
                  simp [wP, fM', fT, mx, ds12, nt]
                · by_cases xs2 : x = s₂
                  · subst x; have nt : ¬ T s₂ := fun t => t.2.2.2.2.2.2.2.2 rfl
                    simp [wP, fM', fT, mx, xs1, nt]
                  · simp [wP, fM', fT, mx, xs1, xs2]
          refine hcon.trans ?_
          simp only [total_add, total_ite_eq G.nodup (G.complete _), Phi_out, EM', ET]; omega
        have htot := total_hop_step_6a3 (G := G) B₁ uv wP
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
              · have h := hsubR x rx; have xc : x ≠ c := fun e => hc0.2.2.2.2.2.1 (e ▸ rx)
                simp [wQ, fR, rx, xc, h.2.1, h.2.2.1]
              · by_cases xc : x = c; · subst x; simp [wQ, fR, rx, hc0.2.1, hc0.2.2.1]
                by_cases xw1 : x = w₁; · subst x; simp [wQ, fR, rx, xc, dw₁₂]
                by_cases xw2 : x = w₂; · subst x; simp [wQ, fR, rx, xc, xw1]
                simp [wQ, fR, rx, xc, xw1, xw2]
          refine hcon.trans ?_
          simp only [total_add, total_ite_eq G.nodup (G.complete _), ER]; omega
        have htot := total_hop_step_6a3 (G := G) B₁ uv wQ
        rw [h1 (hop B₁ u v), h1 B₁] at htot; exact htot
      have hQout_step : Q_out (hop B₁ u v) + fQout u (B₁ u) + fQout v (B₁ v) =
          Q_out B₁ + fQout u (B₁ u - 2) + fQout v (B₁ v + 1) :=
        total_hop_step_6a3 (G := G) B₁ uv fQout
      have hcore : E12 (hop B₁ u v) ≤ 7 ∧ Can G (onSet R ⊞ P₃₄ ⊞ single c 3) (MR (hop B₁ u v)) := by
        by_cases ru : R u
        · have hnv : ¬ M' v ∧ v ≠ s₁ ∧ v ≠ s₂ ∧ ¬ T v ∧ v ≠ w₁ ∧ v ≠ w₂ := by
            rcases exR u v ru huv with rv | hv | hv | hv
            · exact ⟨fun m => (hsubM v m.1).2.2.2.2.2.1 rv, fun e => hs1.2.2.2.2.2 (e ▸ rv), fun e => hs2.2.2.2.2.2 (e ▸ rv),
                fun t => t.2.2.2.2.2.1 rv, (hsubR v rv).2.1, (hsubR v rv).2.2.1⟩
            · subst v; exact ⟨fun m => m.2 rfl, dcs1, dcs2, fun t => t.2.2.2.2.2.2.1 hc, hc0.2.1, hc0.2.2.1⟩
            · subst v; exact ⟨fun m => (hsubM w₃ m.1).2.2.2.1 rfl, hs1.2.2.2.1.symm, hs2.2.2.2.1.symm,
                fun t => t.2.2.2.1 rfl, dw₁₃.symm, dw₂₃.symm⟩
            · subst v; exact ⟨fun m => (hsubM w₄ m.1).2.2.2.2.1 rfl, hs1.2.2.2.2.1.symm, hs2.2.2.2.2.1.symm,
                fun t => t.2.2.2.2.1 rfl, dw₁₄.symm, dw₂₄.symm⟩
          have hP_eq : Phi_out (hop B₁ u v) = Phi_out B₁ := by
            have h1 : wP u (B₁ u) = 0 ∧ wP u (B₁ u - 2) = 0 := by
              have h := hsubR u ru
              simp [wP, show ¬ M' u from fun m => (hsubM u m.1).2.2.2.2.2.1 ru,
                show u ≠ s₁ from fun e => hs1.2.2.2.2.2 (e ▸ ru), show u ≠ s₂ from fun e => hs2.2.2.2.2.2 (e ▸ ru),
                show ¬ T u from fun t => t.2.2.2.2.2.1 ru]
            have h2 : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by simp [wP, hnv.1, hnv.2.1, hnv.2.2.1, hnv.2.2.2.1]
            omega
          have hQo_eq : Q_out (hop B₁ u v) = Q_out B₁ := by
            have h1 : fQout u (B₁ u) = 0 ∧ fQout u (B₁ u - 2) = 0 := by simp [fQout, ru]
            have h2 : fQout v (B₁ v) = 0 ∧ fQout v (B₁ v + 1) = 0 := by
              rcases exR u v ru huv with rv | hv | hv | hv
              · simp [fQout, rv]
              · subst v; simp [fQout]
              · subst v; simp [fQout]
              · subst v; simp [fQout]
            omega
          have hQ_le : ER (hop B₁ u v) + hop B₁ u v c + 4 * (hop B₁ u v w₁ + hop B₁ u v w₂) ≤
              ER B₁ + B₁ c + 4 * (B₁ w₁ + B₁ w₂) := by
            have h1 : wQ u (B₁ u - 2) + 1 = wQ u (B₁ u) := by simp [wQ, ru]; omega
            have h2 : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 1 := by
              by_cases rv : R v; · simp [wQ, rv]; omega
              by_cases vc : v = c; · subst v; simp [wQ, rv]
              simp [wQ, rv, vc, hnv.2.2.2.2.1, hnv.2.2.2.2.2]
            omega
          refine ⟨by dsimp only [E12] at hE12 ⊢; omega, ?_⟩
          refine (hcanR.trans (can_of_step_6a3 (hop_step huv (by simp [MR, ru]; omega)))).less fun x => ?_
          by_cases xu : x = u; · subst x; simp [MR, hop, ru]
          by_cases xv : x = v
          · subst x
            rcases exR u v ru huv with rv | hv | hv | hv
            · simp [MR, hop, xu, rv]
            · subst v; have hc' : hop B₁ u c c = B₁ c + 1 := by simp [hop, xu]
              simp only [MR, if_neg hc0.2.2.2.2.2.1, ite_true, hc', hQo_eq]
              simp only [hop, if_neg xu, ite_true, MR, if_neg hc0.2.2.2.2.2.1]; omega
            · subst v; simp [MR, hop, xu, show ¬ R w₃ from fun h => (hsubR w₃ h).2.2.2.1 rfl, hc0.2.2.2.1.symm]
            · subst v; simp [MR, hop, xu, show ¬ R w₄ from fun h => (hsubR w₄ h).2.2.2.2 rfl, hc0.2.2.2.2.1.symm]
          · by_cases xR : R x; · simp [MR, hop, xu, xv, xR]
            by_cases xc : x = c
            · subst x; have hc' : hop B₁ u v c = B₁ c := by simp [hop, xu, xv]
              simp only [MR, if_neg xR, ite_true, hc', hQo_eq]
              simp only [hop, if_neg xu, if_neg xv, MR, if_neg xR, ite_true]; omega
            by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xu, xv, xR, xc, xw]
            simp [MR, xR, xc, xw]
        by_cases uc : u = c
        · subst u
          have huP : wP c (B₁ c) = 0 ∧ wP c (B₁ c - 2) = 0 := by
            simp [wP, show ¬ M' c from fun m => m.2 rfl, dcs1, dcs2, show ¬ T c from fun t => t.2.2.2.2.2.2.1 hc]
          have hnw34 : v ≠ w₃ ∧ v ≠ w₄ := by
            rcases exM c v hc huv with mv | rv | hv | hv
            · have hm := hsubM v mv; exact ⟨hm.2.2.2.1, hm.2.2.2.2.1⟩
            · have hr := hsubR v rv; exact ⟨hr.2.2.2.1, hr.2.2.2.2⟩
            · subst v; exact ⟨hs1.2.2.2.1, hs1.2.2.2.2.1⟩
            · subst v; exact ⟨hs2.2.2.2.1, hs2.2.2.2.2.1⟩
          have hw3_eq : hop B₁ c v w₃ = B₁ w₃ := by simp [hop, hc0.2.2.2.1.symm, hnw34.1.symm]
          have hw4_eq : hop B₁ c v w₄ = B₁ w₄ := by simp [hop, hc0.2.2.2.2.1.symm, hnw34.2.symm]
          by_cases rv : R v
          · have hP_eq : Phi_out (hop B₁ c v) = Phi_out B₁ := by
              have hvP : wP v (B₁ v) = 0 ∧ wP v (B₁ v + 1) = 0 := by
                simp [wP, show ¬ M' v from fun m => (hsubM v m.1).2.2.2.2.2.1 rv,
                  show v ≠ s₁ from fun e => hs1.2.2.2.2.2 (e ▸ rv), show v ≠ s₂ from fun e => hs2.2.2.2.2.2 (e ▸ rv),
                  show ¬ T v from fun t => t.2.2.2.2.2.1 rv]
              omega
            have hQo_eq : Q_out (hop B₁ c v) = Q_out B₁ := by
              have h1 : fQout c (B₁ c) = 0 ∧ fQout c (B₁ c - 2) = 0 := by simp [fQout]
              have h2 : fQout v (B₁ v) = 0 ∧ fQout v (B₁ v + 1) = 0 := by simp [fQout, rv]
              omega
            have hQ_d : ER (hop B₁ c v) + hop B₁ c v c + 4 * (hop B₁ c v w₁ + hop B₁ c v w₂) ≤
                ER B₁ + B₁ c + 4 * (B₁ w₁ + B₁ w₂) := by
              have h1 : wQ c (B₁ c - 2) + 2 = wQ c (B₁ c) := by simp [wQ, hc0.2.2.2.2.2.1]; omega
              have h2 : wQ v (B₁ v + 1) ≤ wQ v (B₁ v) + 1 := by simp [wQ, rv]; omega
              omega
            refine ⟨by dsimp only [E12] at hE12 ⊢; omega, ?_⟩
            refine (hcanR.trans (can_of_step_6a3 (hop_step huv (by simp [MR, hc0.2.2.2.2.2.1]; omega)))).less fun x => ?_
            by_cases xc : x = c
            · subst x; have hc' : hop B₁ c v c = B₁ c - 2 := by simp [hop]
              simp only [MR, if_neg hc0.2.2.2.2.2.1, ite_true, hc', hQo_eq]
              simp only [hop, ite_true, MR, if_neg hc0.2.2.2.2.2.1]; omega
            by_cases xv : x = v; · subst x; simp [MR, hop, xc, rv]
            by_cases xR : R x; · simp [MR, hop, xc, xv, xR]
            by_cases xw : x = w₃ ∨ x = w₄; · simp [MR, hop, xc, xv, xR, xc, xw]
            simp [MR, xR, xc, xw]
          · have hv_cases : M' v ∨ v = s₁ ∨ v = s₂ := by
              rcases exM c v hc huv with mv | rv' | hv | hv
              · exact .inl ⟨mv, uv.symm⟩
              · exact absurd rv' rv
              · exact .inr (.inl hv)
              · exact .inr (.inr hv)
            have hP_le : Phi_out (hop B₁ c v) ≤ Phi_out B₁ + 2 := by
              have hvP : wP v (B₁ v + 1) ≤ wP v (B₁ v) + 2 := by
                rcases hv_cases with mv | hv | hv
                · simp [wP, mv]; omega
                · subst v; simp [wP, show ¬ M' s₁ from fun m => (hsubM s₁ m.1).2.2.2.2.2.2.1 rfl]; omega
                · subst v; simp [wP, show ¬ M' s₂ from fun m => (hsubM s₂ m.1).2.2.2.2.2.2.2 rfl]; omega
              omega
            have hQo_le : Q_out (hop B₁ c v) ≤ Q_out B₁ + 1 := by
              have h1 : fQout c (B₁ c) = 0 ∧ fQout c (B₁ c - 2) = 0 := by simp [fQout]
              have h2 : fQout v (B₁ v + 1) ≤ fQout v (B₁ v) + 1 := by
                by_cases ho : ¬ R v ∧ v ≠ c ∧ v ≠ w₃ ∧ v ≠ w₄ <;> by_cases hz : Zero v <;> simp [fQout, ho, hz] <;> omega
              omega
            have hQ_d : ER (hop B₁ c v) + hop B₁ c v c + 4 * (hop B₁ c v w₁ + hop B₁ c v w₂) + 2 =
                ER B₁ + B₁ c + 4 * (B₁ w₁ + B₁ w₂) := by
              have h1 : wQ c (B₁ c - 2) + 2 = wQ c (B₁ c) := by simp [wQ, hc0.2.2.2.2.2.1]; omega
              have h2 : wQ v (B₁ v) = 0 ∧ wQ v (B₁ v + 1) = 0 := by
                rcases hv_cases with mv | hv | hv
                · have hm := hsubM v mv.1; simp [wQ, rv, mv.2, hm.2.1, hm.2.2.1]
                · subst v; simp [wQ, rv, dcs1.symm, hs1.2.1, hs1.2.2.1]
                · subst v; simp [wQ, rv, dcs2.symm, hs2.2.1, hs2.2.2.1]
              omega
            refine ⟨by dsimp only [E12] at hE12 ⊢; omega, hcanR.less fun x => ?_⟩
            by_cases xR : R x
            · have xc : x ≠ c := fun e => hc0.2.2.2.2.2.1 (e ▸ xR)
              have xv : x ≠ v := fun e => rv (e ▸ xR)
              simp [MR, hop, xR, xc, xv]
            · by_cases xc : x = c
              · subst x; have hc' : hop B₁ c v c = B₁ c - 2 := by simp [hop]
                simp [MR, xR, hc']; omega
              by_cases xw : x = w₃ ∨ x = w₄
              · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hw3_eq, hw4_eq])
              · simp [MR, xR, xc, xw]
        · -- `u ∈ M' ∪ {s₁, s₂} ∪ T` (`u ∉ R`, `u ≠ c`)! So `v ∉ R` AND `v ≠ w₃, w₄`!
          have hnvR : ¬ R v := fun rv => by
            rcases exR v u rv (G.symm huv) with ru' | uc' | uw3 | uw4
            · exact ru ru'
            · exact uc uc'
            · exact hu_nw3 uw3
            · exact hu_nw4 uw4
          have hnw34 : v ≠ w₃ ∧ v ≠ w₄ := by
            by_cases mu : M u
            · rcases exM u v mu huv with mv | rv | hv | hv
              · have hm := hsubM v mv; exact ⟨hm.2.2.2.1, hm.2.2.2.2.1⟩
              · exact absurd rv hnvR
              · subst v; exact ⟨hs1.2.2.2.1, hs1.2.2.2.2.1⟩
              · subst v; exact ⟨hs2.2.2.2.1, hs2.2.2.2.2.1⟩
            · have hex := exT u v hu_nr hu_nw1 hu_nw2 hu_nw3 hu_nw4 ru mu huv
              exact ⟨hex.2.1, hex.2.2⟩
          have hw3_eq : hop B₁ u v w₃ = B₁ w₃ := by simp [hop, hu_nw3.symm, hnw34.1.symm]
          have hw4_eq : hop B₁ u v w₄ = B₁ w₄ := by simp [hop, hu_nw4.symm, hnw34.2.symm]
          have huQ : wQ u (B₁ u) = 0 ∧ wQ u (B₁ u - 2) = 0 := by simp [wQ, ru, uc, hu_nw1, hu_nw2]
          have huQo : fQout u (B₁ u - 2) + 1 ≤ fQout u (B₁ u) := by
            have hu_out : ¬ R u ∧ u ≠ c ∧ u ≠ w₃ ∧ u ≠ w₄ := ⟨ru, uc, hu_nw3, hu_nw4⟩
            simp only [fQout, if_pos hu_out]; split <;> omega
          have hQo_vc : v = c → Q_out (hop B₁ u v) + 1 ≤ Q_out B₁ := fun hvc => by
            have h2 : fQout v (B₁ v) = 0 ∧ fQout v (B₁ v + 1) = 0 := by rw [hvc]; simp [fQout]
            omega
          have hQo_nvc : Q_out (hop B₁ u v) ≤ Q_out B₁ := by
            have h2 : fQout v (B₁ v + 1) ≤ fQout v (B₁ v) + 1 := by
              by_cases ho : ¬ R v ∧ v ≠ c ∧ v ≠ w₃ ∧ v ≠ w₄ <;> by_cases hz : Zero v <;> simp [fQout, ho, hz] <;> omega
            omega
          by_cases mu : M u
          · have mu' : M' u := ⟨mu, uc⟩
            have huP : wP u (B₁ u - 2) + 2 ≤ wP u (B₁ u) := by simp [wP, mu']; omega
            by_cases vc : v = c
            · subst v
              have hQo_drop := hQo_vc rfl
              have hvP : wP c (B₁ c) = 0 ∧ wP c (B₁ c + 1) = 0 := by
                simp [wP, show ¬ M' c from fun m => m.2 rfl, dcs1, dcs2, show ¬ T c from fun t => t.2.2.2.2.2.2.1 hc]
              have hvQ : wQ c (B₁ c + 1) = wQ c (B₁ c) + 1 := by simp [wQ, hc0.2.2.2.2.2.1]
              have hc_s : hop B₁ u c c = B₁ c + 1 := by simp [hop, Ne.symm uc]
              refine ⟨by dsimp only [E12] at hE12 ⊢; omega, hcanR.less fun x => ?_⟩
              by_cases xR : R x
              · have xu : x ≠ u := fun e => ru (e ▸ xR)
                have xc : x ≠ c := fun e => hnvR (e ▸ xR)
                simp [MR, hop, xR, xu, xc]
              · by_cases xc : x = c; · subst x; simp [MR, xR, hc_s]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hw3_eq, hw4_eq])
                · simp [MR, xR, xc, xw]
            · have hv_cases : M' v ∨ v = s₁ ∨ v = s₂ := by
                rcases exM u v mu huv with mv | rv | hv | hv
                · exact .inl ⟨mv, vc⟩
                · exact absurd rv hnvR
                · exact .inr (.inl hv)
                · exact .inr (.inr hv)
              have hvP : wP v (B₁ v + 1) ≤ wP v (B₁ v) + 2 := by
                rcases hv_cases with mv | hv | hv
                · simp [wP, mv]; omega
                · subst v; simp [wP, show ¬ M' s₁ from fun m => (hsubM s₁ m.1).2.2.2.2.2.2.1 rfl]; omega
                · subst v; simp [wP, show ¬ M' s₂ from fun m => (hsubM s₂ m.1).2.2.2.2.2.2.2 rfl]; omega
              have hvQ : wQ v (B₁ v) = 0 ∧ wQ v (B₁ v + 1) = 0 := by
                rcases hv_cases with mv | hv | hv
                · have hm := hsubM v mv.1; simp [wQ, hnvR, mv.2, hm.2.1, hm.2.2.1]
                · subst v; simp [wQ, hnvR, dcs1.symm, hs1.2.1, hs1.2.2.1]
                · subst v; simp [wQ, hnvR, dcs2.symm, hs2.2.1, hs2.2.2.1]
              have hc_eq : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
              refine ⟨by dsimp only [E12] at hE12 ⊢; omega, hcanR.less fun x => ?_⟩
              by_cases xR : R x
              · have xu : x ≠ u := fun e => ru (e ▸ xR)
                have xv : x ≠ v := fun e => hnvR (e ▸ xR)
                simp [MR, hop, xR, xu, xv]
              · by_cases xc : x = c; · subst x; simp [MR, xR, hc_eq]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hw3_eq, hw4_eq])
                · simp [MR, xR, xc, xw]
          · -- `u ∈ {s₁, s₂} ∪ T`! `wP u` drops by `≥ 4`!
            have huP : wP u (B₁ u - 2) + 4 ≤ wP u (B₁ u) := by
              have nmu' : ¬ M' u := fun m => mu m.1
              by_cases us : u = s₁ ∨ u = s₂; · simp [wP, nmu', us]; omega
              have tu : T u := ⟨hu_nr, hu_nw1, hu_nw2, hu_nw3, hu_nw4, ru, mu, fun e => us (.inl e), fun e => us (.inr e)⟩
              simp [wP, nmu', us, tu]; omega
            by_cases vc : v = c
            · subst v
              have hQo_drop := hQo_vc rfl
              have hvP : wP c (B₁ c) = 0 ∧ wP c (B₁ c + 1) = 0 := by
                simp [wP, show ¬ M' c from fun m => m.2 rfl, dcs1, dcs2, show ¬ T c from fun t => t.2.2.2.2.2.2.1 hc]
              have hvQ : wQ c (B₁ c + 1) = wQ c (B₁ c) + 1 := by simp [wQ, hc0.2.2.2.2.2.1]
              have hc_s : hop B₁ u c c = B₁ c + 1 := by simp [hop, Ne.symm uc]
              refine ⟨by dsimp only [E12] at hE12 ⊢; omega, hcanR.less fun x => ?_⟩
              by_cases xR : R x
              · have xu : x ≠ u := fun e => ru (e ▸ xR)
                have xc : x ≠ c := fun e => hnvR (e ▸ xR)
                simp [MR, hop, xR, xu, xc]
              · by_cases xc : x = c; · subst x; simp [MR, xR, hc_s]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hw3_eq, hw4_eq])
                · simp [MR, xR, xc, xw]
            · have hv_gain : (wP v (B₁ v + 1) - wP v (B₁ v)) + (wQ v (B₁ v + 1) - wQ v (B₁ v)) ≤ 4 := by
                by_cases mv : M' v
                · have hm := hsubM v mv.1; simp [wP, wQ, mv, hnvR, vc, hm.2.1, hm.2.2.1]; omega
                by_cases vs : v = s₁ ∨ v = s₂
                · have hvw : v ≠ w₁ ∧ v ≠ w₂ := vs.elim (fun e => e ▸ ⟨hs1.2.1, hs1.2.2.1⟩) (fun e => e ▸ ⟨hs2.2.1, hs2.2.2.1⟩)
                  simp [wP, wQ, mv, vs, hnvR, vc, hvw.1, hvw.2]; omega
                by_cases tv : T v
                · simp [wP, wQ, mv, vs, tv, hnvR, vc, tv.2.1, tv.2.2.1]; omega
                · simp [wP, wQ, mv, vs, tv, hnvR, vc]; by_cases hw : v = w₁ ∨ v = w₂ <;> simp [hw] <;> omega
              have hQ_le : (ER (hop B₁ u v) + hop B₁ u v c + 4 * (hop B₁ u v w₁ + hop B₁ u v w₂)) +
                  (Phi_out (hop B₁ u v)) ≤ (ER B₁ + B₁ c + 4 * (B₁ w₁ + B₁ w₂)) + Phi_out B₁ := by
                have hP_pos : wP v (B₁ v) ≤ wP v (B₁ v + 1) := by
                  by_cases h1 : M' v <;> by_cases h2 : v = s₁ ∨ v = s₂ <;> by_cases h3 : T v <;> simp [wP, h1, h2, h3] <;> omega
                have hQ_pos : wQ v (B₁ v) ≤ wQ v (B₁ v + 1) := by
                  by_cases h3 : v = w₁ ∨ v = w₂ <;> simp [wQ, hnvR, vc, h3] <;> omega
                omega
              have hc_eq : hop B₁ u v c = B₁ c := by simp [hop, Ne.symm uc, Ne.symm vc]
              refine ⟨by dsimp only [E12] at hE12 ⊢; omega, hcanR.less fun x => ?_⟩
              by_cases xR : R x
              · have xu : x ≠ u := fun e => ru (e ▸ xR)
                have xv : x ≠ v := fun e => hnvR (e ▸ xR)
                simp [MR, hop, xR, xu, xv]
              · by_cases xc : x = c; · subst x; simp [MR, xR, hc_eq]; omega
                by_cases xw : x = w₃ ∨ x = w₄
                · rcases xw with e | e <;> (subst x; simp [MR, xR, xc, hw3_eq, hw4_eq])
                · simp [MR, xR, xc, xw]
      have hbw12' : hop B₁ u v w₁ + hop B₁ u v w₂ ≤ 1 := by dsimp only [E12] at hcore; omega
      have hbw3' : hop B₁ u v w₃ ≤ 1 := Classical.byContradiction fun h =>
        hno3 (Can.deliver.1 (hcore.2.less fun x => by
          by_cases e : x = w₃; · subst x; simp [MR, single, show ¬ R w₃ from fun hr => (hsubR w₃ hr).2.2.2.1 rfl, hc0.2.2.2.1.symm]; omega
          simp [single, e]))
      have hbw4' : hop B₁ u v w₄ ≤ 1 := Classical.byContradiction fun h =>
        hno4 (Can.deliver.1 (hcore.2.less fun x => by
          by_cases e : x = w₄; · subst x; simp [MR, single, show ¬ R w₄ from fun hr => (hsubR w₄ hr).2.2.2.2 rfl, hc0.2.2.2.2.1.symm]; omega
          simp [single, e]))
      exact ⟨hbr', hbw12', hbw3', hbw4', hcore.1, hcore.2⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).1; omega

namespace FFHH
variable {C : Board V} (D : FFHH G r C)

/-! ## Section 2: Clearing `K_out ~ r, w₃, w₄` in `case_c_generic` -/

/-- When `c ∉ {h₁, h₂, h₃, h₄}`, `P₁ c = 0`, `P₂ c = 0`, and `R ⊞ P₃₄ → c (2)`:
    either `Delivers G C r 2`, or `K_out = K \ R` misses ALL of `r, w₃, w₄`! -/
theorem clear_Kout_r_w3_w4_generic (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut0 : D.GoodCut6A R c)
    (hmax : ∀ R_new c', D.GoodCut6A R_new c' → sites G R_new ≤ sites G R)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dch3 : c ≠ D.h₃) (dch4 : c ≠ D.h₄)
    (hp1c : D.P₁ c = 0) (hp2c : D.P₂ c = 0)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2)) :
    Delivers G C r 2 ∨
    ((∀ u, D.K u → ¬ R u → ¬ G.adj u r) ∧
     (∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃) ∧
     (∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)) := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_out' : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut0.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut0.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  have hon_c_K' : ∀ v, single c 1 v + onSet K_out' v ≤ onSet K_out v := fun v => by
    by_cases e : v = c; · subst v; simp [onSet, single, K_out, K_out', Gcut0.cK, Gcut0.nc]
    by_cases kv : K_out v <;> simp [onSet, single, K_out, K_out', e, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have sP1_K' : ∀ v, 1 ≤ D.P₁ v → K_out' v := fun v hv => by
    have kv : D.K v := D.sP₁_K v hv
    have nrv : ¬ R v := fun rv => by
      have vh1 : G.adj v D.h₁ := by
        by_cases e1 : v = a₁; · exact e1 ▸ ha₁
        by_cases e2 : v = b₁; · exact e2 ▸ hb₁
        rw [hP₁ v] at hv; simp [single, e1, e2] at hv
      exact dch1 (Gcut0.exitK v D.h₁ rv vh1 D.K_h₁ Gcut0.nh1).symm
    exact ⟨kv, nrv, fun e => by rw [e] at hv; omega⟩
  have sP2_K' : ∀ v, 1 ≤ D.P₂ v → K_out' v := fun v hv => by
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R v := fun rv => by
      have vh2 : G.adj v D.h₂ := by
        by_cases e1 : v = a₂; · exact e1 ▸ ha₂
        by_cases e2 : v = b₂; · exact e2 ▸ hb₂
        rw [hP₂ v] at hv; simp [single, e1, e2] at hv
      exact dch2 (Gcut0.exitK v D.h₂ rv vh2 j12 Gcut0.nh2).symm
    exact ⟨kv, nrv, fun e => by rw [e] at hv; omega⟩
  have hh1K' : K_out' D.h₁ := ⟨D.K_h₁, Gcut0.nh1, Ne.symm dch1⟩
  have hh2K' : K_out' D.h₂ := ⟨j12, Gcut0.nh2, Ne.symm dch2⟩
  have hcK : K_out c := ⟨Gcut0.cK, Gcut0.nc⟩
  have hrest : Can G (onSet K_out' ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
    have c_hit1 : ∃ z, Join G K_out' D.h₁ z ∧ G.adj z c := by
      obtain ⟨z, jz, zc⟩ := (hKout_conn D.h₁ c ⟨D.K_h₁, Gcut0.nh1⟩ hcK).hit_first (Ne.symm dch1)
      exact ⟨z, jz.mono (Q := K_out') fun _ h => ⟨h.1.1, h.1.2, h.2⟩, zc⟩
    have c_hit2 : ∃ z, Join G K_out' D.h₂ z ∧ G.adj c z := by
      obtain ⟨z, jz, zc⟩ := (hKout_conn D.h₂ c ⟨j12, Gcut0.nh2⟩ hcK).hit_first (Ne.symm dch2)
      exact ⟨z, jz.mono (Q := K_out') fun _ h => ⟨h.1.1, h.1.2, h.2⟩, G.symm zc⟩
    exact D.two_full_win_rest (fun _ h => h.1) (fun h => h.2.2 rfl) (D.O_ne_r_w Gcut0.cK.last).1
      hh1K' hh2K' sP1_K' sP2_K' (fun u v hu uv => by
        by_cases ov : D.O v
        · have kv : D.K v := hu.1.tail uv ov
          by_cases rv : R v; · exact absurd (Gcut0.exitK v u rv (G.symm uv) hu.1 hu.2.1) hu.2.2
          by_cases vc : v = c; · exact .inr (.inl vc)
          exact .inl ⟨kv, rv, vc⟩
        · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))) c_hit1 c_hit2
  have hR_flow3 := D.R_flow_c_w3 jh₃ Gcut0 dch3 hR_to_c
  have hR_flow4 := D.R_flow_c_w4 jh₄ Gcut0 dch4 hR_to_c
  -- Clear `c ~ r`, `c ~ w₃`, `c ~ w₄` first!
  by_cases hcr : G.adj c r
  · exact .inl (D.deliver_of_can (hR_to_c.trans (Can.move hcr)) hrest fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h1 := hon_c_K' v
      unfold FFHH.O at hkr; simp only [addBoard]; omega)
  by_cases hcw3 : G.adj c D.w₃
  · have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) (single r 1) :=
      ((hR_flow3.left (single c 1)).trans
        (((Can.refl (G := G) (single c 2)).trans (Can.move hcw3)).left (single D.w₃ 1)
          |>.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).trans
        (((Can.refl (G := G) (single D.w₃ 2)).trans (Can.move D.door₃.1)).more fun v => by
          by_cases e : v = D.w₃ <;> simp [addBoard, single, e] <;> omega)
    exact .inl (D.deliver_of_can w1 hrest fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h1 := hon_c_K' v
      unfold FFHH.O at hkr; simp only [addBoard]; omega)
  by_cases hcw4 : G.adj c D.w₄
  · have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) (single r 1) :=
      ((hR_flow4.left (single c 1)).trans
        (((Can.refl (G := G) (single c 2)).trans (Can.move hcw4)).left (single D.w₄ 1)
          |>.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).trans
        (((Can.refl (G := G) (single D.w₄ 2)).trans (Can.move D.door₄.1)).more fun v => by
          by_cases e : v = D.w₄ <;> simp [addBoard, single, e] <;> omega)
    exact .inl (D.deliver_of_can w1 hrest fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h1 := hon_c_K' v
      unfold FFHH.O at hkr; simp only [addBoard]; omega)
  -- Split on `Join G K_out' h₁ h₂` vs `¬ Join G K_out' h₁ h₂`!
  by_cases j12' : Join G K_out' D.h₁ D.h₂
  · -- Helper: nested L4 cut `(M, y), (M', y')` for any `t ∈ {r, w₃, w₄}` gives an immediate 2-win!
    have close_L4_cuts : ∀ {t : V} (ht_r_or_d : t = r ∨ (t = D.w₃ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₃ 1)) ∨
          (t = D.w₄ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₄ 1)))
        (no_S_r : ∀ S : V → Prop, (∀ v, S v → K_out v) → S c → (∃ u, S u ∧ G.adj u r) → t ≠ r → Delivers G C r 2),
        ∀ (M M' : V → Prop) (y y' : V),
          (∀ v, M v → K_out v) → ¬ M D.h₁ → (∀ v, 1 ≤ D.P₁ v → ¬ M v) →
          M D.h₂ → (∀ v, 1 ≤ D.P₂ v → M v) → M c → (∀ a, M a → ¬ G.adj a t) →
          K_out y → ¬ M y → (∀ a b, M a → G.adj a b → K_out b → ¬ M b → b = y) → ¬ Join G M c D.h₂ →
          (∀ v, M' v → K_out v) → ¬ M' D.h₂ → (∀ v, 1 ≤ D.P₂ v → ¬ M' v) →
          M' D.h₁ → (∀ v, 1 ≤ D.P₁ v → M' v) → M' c → (∀ a, M' a → ¬ G.adj a t) →
          K_out y' → ¬ M' y' → (∀ a b, M' a → G.adj a b → K_out b → ¬ M' b → b = y') → ¬ Join G M' c D.h₁ →
          (∀ v, Join G M c v → Join G M' c v) → (∃ u, K_out u ∧ G.adj u t) → Delivers G C r 2 := by
      intro t ht_r_or_d no_S_r M M' y y' sM nh1M nP1M h2M sP2M cM noMt yK nyM exM nch2 sM' nh2M' nP2M' h1M' sP1M' cM' noM't y'K ny'M' exM' nch1 hsubS ⟨u, huK, hut⟩
      let S : V → Prop := Join G M c
      have hS_subM : ∀ v, S v → M v := fun _ j => j.last
      have hS_subM' : ∀ v, S v → M' v := fun v j => (hsubS v j).last
      have hS_exK : ∀ a b, S a → G.adj a b → K_out b → ¬ S b → b = y := fun a b ha ab kb nb =>
        exM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
      have hS_hit : (∃ a, S a ∧ G.adj a r) ∨ (∃ a, S a ∧ G.adj a D.w₁) ∨ (∃ a, S a ∧ G.adj a D.w₂) := by
        apply Classical.byContradiction; intro no
        let R_new : V → Prop := fun v => R v ∨ S v
        have Gnew : D.GoodCut6A R_new y :=
          ⟨fun v hv => hv.elim (Gcut0.sub v) (fun j => (sM v j.last).1), .inl Gcut0.x3, .inl Gcut0.x4, yK.1,
           fun h => h.elim yK.2 (fun j => nyM j.last),
           fun a b ha ab kb nrb => by
             rcases ha with ra | sa
             · exact absurd (.inr ((Gcut0.exitK a b ra ab kb (fun rb => nrb (.inl rb))) ▸ Join.refl cM)) nrb
             · exact hS_exK a b sa ab ⟨kb, fun rb => nrb (.inl rb)⟩ (fun sb => nrb (.inr sb)),
           fun a ha ar => ha.elim (fun r' => Gcut0.noR a r' ar) (fun s' => no (.inl ⟨a, s', ar⟩)),
           fun a ha aw => ha.elim (fun r' => Gcut0.no1 a r' aw) (fun s' => no (.inr (.inl ⟨a, s', aw⟩))),
           fun a ha aw => ha.elim (fun r' => Gcut0.no2 a r' aw) (fun s' => no (.inr (.inr ⟨a, s', aw⟩)))⟩
        have hle := hmax R_new y Gnew
        have hdrop := sites_drop (G := G) (p := R_new) (a := c) (.inr (.refl cM))
        have hleR : sites G R ≤ sites G (fun v => R_new v ∧ v ≠ c) :=
          sites_mono fun v rv => ⟨.inl rv, fun e => Gcut0.nc (e ▸ rv)⟩
        omega
      have send_from_S_w : ∀ (d : V), (∃ a, S a ∧ G.adj a d) → ¬ S d →
          Can G (onSet S ⊞ single c 1) (single d 1) := fun d ⟨a, ha, ad⟩ nd =>
        D.send_one_from_extra (Join.in_comp ha (.refl cM)) ad nd
      have win_side : ∀ (M_s : V → Prop) (y_s : V) (P_out P_in : Board V) (h_out w_out h_in w_in : V)
          (f_out : FullAt G r C P_out h_out w_out) (f_in : FullAt G r C P_in h_in w_in)
          (a_o b_o : V) (ha_o : G.adj a_o h_out) (hb_o : G.adj b_o h_out)
          (hPo : ∀ v, P_out v = single a_o 2 v + single b_o 2 v),
          (∀ v, M_s v → K_out v) → ¬ M_s h_out → K_out h_out → K_out a_o → ¬ M_s a_o →
          M_s h_in → (∀ v, S v → M_s v) → ¬ S h_in → (∀ a, M_s a → ¬ G.adj a t) →
          (∀ a b, M_s a → G.adj a b → K_out b → ¬ M_s b → b = y_s) →
          (∃ a, S a ∧ G.adj a w_in) → (∀ v, P_out v + P_in v ≤ D.P₁ v + D.P₂ v) →
          Delivers G C r 2 := by
        intro M_s y_s P_out P_in h_out w_out h_in w_in f_out f_in a_o b_o ha_o hb_o hPo sMs nh_o hoK haoK naoM h_iM hSMs nh_iS noMst exMs hs_wi hPsum
        have hu_noM : K_out u ∧ ¬ M_s u := ⟨huK, fun mu => noMst u mu hut⟩
        have hKnoM_conn : ∀ a b, (K_out a ∧ ¬ M_s a) → (K_out b ∧ ¬ M_s b) → Join G (fun v => K_out v ∧ ¬ M_s v) a b :=
          fun a b ha hb => comp_compl_of_shell_one hKout_conn exMs ha.1 ha.2 hb.1 hb.2
        have hcov_Ms : ∀ v, onSet (fun v => K_out v ∧ ¬ M_s v) v + onSet S v + single h_in 1 v ≤ onSet K_out v := fun v => by
          by_cases e : v = h_in
          · subst v; have n1 : ¬ (K_out h_in ∧ ¬ M_s h_in) := fun h => h.2 h_iM
            simp [onSet, single, h_iM, n1, nh_iS, sMs h_in h_iM]
          · by_cases ms : M_s v
            · have n1 : ¬ (K_out v ∧ ¬ M_s v) := fun h => h.2 ms
              by_cases sv : S v <;> simp [onSet, single, e, ms, n1, sv, sMs v ms]
            · have ns : ¬ S v := fun sv => ms (hSMs v sv)
              by_cases kv : K_out v <;> simp [onSet, single, e, ms, ns, kv]
        have s_out_t : Can G (onSet (fun v => K_out v ∧ ¬ M_s v) ⊞ P_out) (single t 1) := by
          have nt : ¬ (K_out t ∧ ¬ M_s t) := fun h => by
            have ot := h.1.1.last
            rcases ht_r_or_d with tr | ⟨tr, _⟩ | ⟨tr, _⟩
            · exact (D.O_ne_r_w ot).1 tr
            · exact (D.O_ne_r_w ot).2.2.2.1 tr
            · exact (D.O_ne_r_w ot).2.2.2.2 tr
          exact (D.send_one_from_comp (hKnoM_conn a_o u ⟨haoK, naoM⟩ hu_noM) hut nt).more fun v => by
            have := hPo v; simp only [addBoard]; omega
        have nwiS : ¬ S w_in := fun j => by
          have ov := (sM _ j.last).1.last; have := f_in.door.2; unfold FFHH.O at ov; omega
        have s_in_w : Can G (P_in ⊞ single h_in 1) (single w_in 1) :=
          (LeafFiveProof.full_neutral f_in).less fun v => by
            by_cases e : v = w_in
            · subst v; have hw : w_in ≠ h_in := fun eq => G.irrefl _ (eq ▸ f_in.hw)
              simp [addBoard, single, hw]
            · simp [single, e]
        rcases ht_r_or_d with tr | ⟨tr, hflow⟩ | ⟨tr, hflow⟩
        · subst t
          have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet S ⊞ (P_in ⊞ single h_in 1)) (single r 1) :=
            LeafFiveProof.can_join_door f_in.door.1
              (((hR_to_c.left (onSet S)).trans ((send_from_S_w w_in hs_wi nwiS).more fun v => by
                by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega) s_in_w
          exact D.deliver_of_can s_out_t w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hms := hcov_Ms v; have hp := hPsum v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1_step : Can G (single D.w₃ 1 ⊞ (onSet (fun v => K_out v ∧ ¬ M_s v) ⊞ P_out)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) s_out_t
          have w2_step : Can G (single c 1 ⊞ (onSet S ⊞ (P_in ⊞ single h_in 1))) (single r 1) :=
            (LeafFiveProof.can_join_door f_in.door.1 (send_from_S_w w_in hs_wi nwiS) s_in_w).more fun v => by
              simp only [addBoard]; omega
          refine Can.deliver.1 ((hflow.left ((onSet (fun v => K_out v ∧ ¬ M_s v) ⊞ P_out) ⊞ (onSet S ⊞ (P_in ⊞ single h_in 1)))).trans
            (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega) |>.more fun v => ?_)
          have hc := D.cover v; have hkr := hcov_KR v; have hms := hcov_Ms v; have hp := hPsum v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1_step : Can G (single D.w₄ 1 ⊞ (onSet (fun v => K_out v ∧ ¬ M_s v) ⊞ P_out)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) s_out_t
          have w2_step : Can G (single c 1 ⊞ (onSet S ⊞ (P_in ⊞ single h_in 1))) (single r 1) :=
            (LeafFiveProof.can_join_door f_in.door.1 (send_from_S_w w_in hs_wi nwiS) s_in_w).more fun v => by
              simp only [addBoard]; omega
          refine Can.deliver.1 ((hflow.left ((onSet (fun v => K_out v ∧ ¬ M_s v) ⊞ P_out) ⊞ (onSet S ⊞ (P_in ⊞ single h_in 1)))).trans
            (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega) |>.more fun v => ?_)
          have hc := D.cover v; have hkr := hcov_KR v; have hms := hcov_Ms v; have hp := hPsum v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      rcases hS_hit with ⟨a, ha, ar⟩ | hSw1 | hSw2
      · by_cases tr : t = r
        · subst tr; exact absurd ar (noMt a ha.last)
        · exact no_S_r S (fun v j => sM v j.last) (.refl cM) ⟨a, ha, ar⟩ tr
      · have ha2K : K_out a₂ := have h := sP2_K' a₂ (by rw [hP₂ a₂]; simp [single]; omega); ⟨h.1, h.2.1⟩
        exact win_side M' y' D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁ a₂ b₂ ha₂ hb₂ hP₂
          sM' nh2M' ⟨j12, Gcut0.nh2⟩ ha2K (nP2M' a₂ (by rw [hP₂ a₂]; simp [single]; omega))
          h1M' hS_subM' (fun j => nch1 (hsubS D.h₁ j)) noM't exM' hSw1 (fun v => by omega)
      · have ha1K : K_out a₁ := have h := sP1_K' a₁ (by rw [hP₁ a₁]; simp [single]; omega); ⟨h.1, h.2.1⟩
        exact win_side M y D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂ a₁ b₁ ha₁ hb₁ hP₁
          sM nh1M ⟨D.K_h₁, Gcut0.nh1⟩ ha1K (nP1M a₁ (by rw [hP₁ a₁]; simp [single]; omega))
          h2M hS_subM nch2 noMt exM hSw2 (fun v => by omega)
    -- Step 1: Clear `K_out ~ r`!
    by_cases kr : ∃ u, K_out u ∧ G.adj u r
    · left
      rcases menger_hub_exit_four_r hKout_conn D.f₁ D.f₂ D.dh₁₂ ⟨D.K_h₁, Gcut0.nh1⟩ ⟨j12, Gcut0.nh2⟩
          (fun v hv => have h := sP1_K' v hv; ⟨h.1, h.2.1⟩) (fun v hv => have h := sP2_K' v hv; ⟨h.1, h.2.1⟩)
          hcK dch1 dch2 (j12'.mono fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun h => (D.O_ne_r_w h.1.last).1 rfl) kr D.h₁_nr D.h₂_nr with
        hwin | ⟨M, M', y, y', hM⟩
      · refine Can.deliver.1 (((hR_to_c.left (onSet K_out ⊞ D.P₁ ⊞ D.P₂)).trans
          ((Can.deliver.2 hwin).more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; unfold FFHH.O at hkr; simp only [addBoard]; omega
      · rcases hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with hsub | hsub
        · exact close_L4_cuts (.inl rfl) (fun _ _ _ _ h => absurd rfl h) M M' y y'
            hM.1 hM.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2.1 hM.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hsub kr
        · -- Swap `M ↔ M'` using `D.swap12`? Or directly call `close_L4_cuts` on `D.swap12`!
          have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
          have G0' : D.swap12.GoodCut6A R c :=
            ⟨fun v rv => (hKeq v).2 (Gcut0.sub v rv), Gcut0.x3, Gcut0.x4, (hKeq c).2 Gcut0.cK, Gcut0.nc,
             fun u v hu uv kv nrv => Gcut0.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut0.noR, Gcut0.no2, Gcut0.no1⟩
          -- Direct symmetric witness on `S' := Join M' c ⊆ Join M c`:
          let S' : V → Prop := Join G M' c
          have hS'_hit : (∃ a, S' a ∧ G.adj a D.w₁) ∨ (∃ a, S' a ∧ G.adj a D.w₂) := by
            apply Classical.byContradiction; intro no
            let R_new : V → Prop := fun v => R v ∨ S' v
            have Gnew : D.GoodCut6A R_new y' :=
              ⟨fun v hv => hv.elim (Gcut0.sub v) (fun j => (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v j.last).1),
               .inl Gcut0.x3, .inl Gcut0.x4, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
               fun h => h.elim hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 (fun j => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j.last),
               fun a b ha ab kb nrb => by
                 rcases ha with ra | sa
                 · exact absurd (.inr ((Gcut0.exitK a b ra ab kb (fun rb => nrb (.inl rb))) ▸ Join.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) nrb
                 · exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b sa.last ab ⟨kb, fun rb => nrb (.inl rb)⟩ (fun sb => nrb (.inr (sa.tail ab sb))),
               fun a ha ar => ha.elim (fun r' => Gcut0.noR a r' ar) (fun s' => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a s'.last ar),
               fun a ha aw => ha.elim (fun r' => Gcut0.no1 a r' aw) (fun s' => no (.inl ⟨a, s', aw⟩)),
               fun a ha aw => ha.elim (fun r' => Gcut0.no2 a r' aw) (fun s' => no (.inr ⟨a, s', aw⟩))⟩
            have hle := hmax R_new y' Gnew
            have hdrop := sites_drop (G := G) (p := R_new) (a := c) (.inr (.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            have hleR : sites G R ≤ sites G (fun v => R_new v ∧ v ≠ c) :=
              sites_mono fun v rv => ⟨.inl rv, fun e => Gcut0.nc (e ▸ rv)⟩
            omega
          obtain ⟨u, huK, hur⟩ := kr
          rcases hS'_hit with ⟨a, ha, aw1⟩ | ⟨a, ha, aw2⟩
          · have hu_noM' : K_out u ∧ ¬ M' u := ⟨huK, fun mu => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u mu hur⟩
            have hKnoM'_conn : ∀ x z, (K_out x ∧ ¬ M' x) → (K_out z ∧ ¬ M' z) → Join G (fun v => K_out v ∧ ¬ M' v) x z :=
              fun x z hx hz => comp_compl_of_shell_one hKout_conn hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.1 hx.2 hz.1 hz.2
            have ha2K : K_out a₂ := have h := sP2_K' a₂ (by rw [hP₂ a₂]; simp [single]; omega); ⟨h.1, h.2.1⟩
            have w1 : Can G (onSet (fun v => K_out v ∧ ¬ M' v) ⊞ D.P₂) (single r 1) :=
              (D.send_one_from_comp (hKnoM'_conn a₂ u ⟨ha2K, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ (by rw [hP₂ a₂]; simp [single]; omega)⟩ hu_noM')
                hur (fun h => (D.O_ne_r_w h.1.1.last).1 rfl)).more fun v => by have := hP₂ v; simp only [addBoard]; omega
            have s1 : Can G (onSet S' ⊞ single c 1) (single D.w₁ 1) :=
              D.send_one_from_extra (Join.in_comp ha (.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) aw1
                (fun j => (D.O_ne_r_w (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ j.last).1.last).2.1 rfl)
            have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet S' ⊞ (D.P₁ ⊞ single D.h₁ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D.f₁.door.1
                (((hR_to_c.left (onSet S')).trans (s1.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
                  simp only [addBoard]; omega)
                ((LeafFiveProof.full_neutral D.f₁).less fun v => by
                  by_cases e : v = D.w₁; · subst v; simp [addBoard, single, (D.O_ne_r_w D.O_h₁).2.1.symm]
                  simp [single, e])
            exact D.deliver_of_can w1 w2 fun v => by
              have hc := D.cover v; have hkr := hcov_KR v
              have hon : onSet (fun v => K_out v ∧ ¬ M' v) v + onSet S' v + single D.h₁ 1 v ≤ onSet K_out v := by
                by_cases e : v = D.h₁
                · subst v; have n1 : ¬ (K_out D.h₁ ∧ ¬ M' D.h₁) := fun h => h.2 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  simp [onSet, single, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, n1, S', hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, D.K_h₁, Gcut0.nh1, K_out]
                · by_cases mv : M' v
                  · have n1 : ¬ (K_out v ∧ ¬ M' v) := fun h => h.2 mv
                    by_cases sv : S' v <;> simp [onSet, single, e, mv, n1, sv, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v mv]
                  · have ns : ¬ S' v := fun sv => mv sv.last
                    by_cases kv : K_out v <;> simp [onSet, single, e, mv, ns, kv]
              unfold FFHH.O at hkr; simp only [addBoard]; omega
          · have hu_noM : K_out u ∧ ¬ M u := ⟨huK, fun mu => hM.2.2.2.2.2.2.2.1 u mu hur⟩
            have hKnoM_conn : ∀ x z, (K_out x ∧ ¬ M x) → (K_out z ∧ ¬ M z) → Join G (fun v => K_out v ∧ ¬ M v) x z :=
              fun x z hx hz => comp_compl_of_shell_one hKout_conn hM.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.1 hx.2 hz.1 hz.2
            have ha1K : K_out a₁ := have h := sP1_K' a₁ (by rw [hP₁ a₁]; simp [single]; omega); ⟨h.1, h.2.1⟩
            have w1 : Can G (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₁) (single r 1) :=
              (D.send_one_from_comp (hKnoM_conn a₁ u ⟨ha1K, hM.2.2.2.1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)⟩ hu_noM)
                hur (fun h => (D.O_ne_r_w h.1.1.last).1 rfl)).more fun v => by have := hP₁ v; simp only [addBoard]; omega
            have s2 : Can G (onSet S' ⊞ single c 1) (single D.w₂ 1) :=
              D.send_one_from_extra (Join.in_comp ha (.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) aw2
                (fun j => (D.O_ne_r_w (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ j.last).1.last).2.2.1 rfl)
            have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet S' ⊞ (D.P₂ ⊞ single D.h₂ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D.f₂.door.1
                (((hR_to_c.left (onSet S')).trans (s2.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
                  simp only [addBoard]; omega)
                ((LeafFiveProof.full_neutral D.f₂).less fun v => by
                  by_cases e : v = D.w₂; · subst v; simp [addBoard, single, (D.O_ne_r_w D.O_h₂).2.2.1.symm]
                  simp [single, e])
            exact D.deliver_of_can w1 w2 fun v => by
              have hc := D.cover v; have hkr := hcov_KR v
              have hon : onSet (fun v => K_out v ∧ ¬ M v) v + onSet S' v + single D.h₂ 1 v ≤ onSet K_out v := by
                by_cases e : v = D.h₂
                · subst v; have n1 : ¬ (K_out D.h₂ ∧ ¬ M D.h₂) := fun h => h.2 hM.2.2.2.2.1
                  have ns : ¬ S' D.h₂ := fun j => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hsub D.h₂ j)
                  simp [onSet, single, hM.2.2.2.2.1, n1, ns, j12, Gcut0.nh2, K_out]
                · by_cases mv : M v
                  · have n1 : ¬ (K_out v ∧ ¬ M v) := fun h => h.2 mv
                    by_cases sv : S' v <;> simp [onSet, single, e, mv, n1, sv, hM.1 v mv]
                  · have ns : ¬ S' v := fun sv => mv (hsub v sv).last
                    by_cases kv : K_out v <;> simp [onSet, single, e, mv, ns, kv]
              unfold FFHH.O at hkr; simp only [addBoard]; omega
    have hKout_nr : ∀ u, K_out u → ¬ G.adj u r := fun u hu ur => kr ⟨u, hu, ur⟩
    -- Step 2: Clear `K_out ~ w₃` and `K_out ~ w₄`!
    have clear_door : ∀ (w_t : V),
        (w_t = D.w₃ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₃ 1)) ∨
        (w_t = D.w₄ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₄ 1)) →
        (∃ u, K_out u ∧ G.adj u w_t) → Delivers G C r 2 := by
      intro w_t hwt kw
      have hwr : G.adj w_t r := hwt.elim (fun h => h.1 ▸ D.door₃.1) (fun h => h.1 ▸ D.door₄.1)
      have hnwK : ¬ K_out w_t := fun k => hwt.elim (fun h => (D.O_ne_r_w k.1.last).2.2.2.1 h.1) (fun h => (D.O_ne_r_w k.1.last).2.2.2.2 h.1)
      have nh1w : ¬ G.adj D.h₁ w_t := hwt.elim (fun h => D.h₁_nw w_t (.inr (.inl h.1))) (fun h => D.h₁_nw w_t (.inr (.inr h.1)))
      have nh2w : ¬ G.adj D.h₂ w_t := hwt.elim (fun h => D.h₂_nw w_t (.inr (.inl h.1))) (fun h => D.h₂_nw w_t (.inr (.inr h.1)))
      have hflow : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single w_t 1) :=
        hwt.elim (fun h => h.1 ▸ h.2) (fun h => h.1 ▸ h.2)
      rcases menger_hub_exit_four_door hKout_conn D.f₁ D.f₂ D.dh₁₂ ⟨D.K_h₁, Gcut0.nh1⟩ ⟨j12, Gcut0.nh2⟩
          (fun v hv => have h := sP1_K' v hv; ⟨h.1, h.2.1⟩) (fun v hv => have h := sP2_K' v hv; ⟨h.1, h.2.1⟩)
          hcK dch1 dch2 (j12'.mono fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) hnwK kw hwr nh1w nh2w with
        hwin | ⟨M, M', y, y', hM⟩
      · refine Can.deliver.1 (((hflow.left (onSet K_out ⊞ D.P₁ ⊞ D.P₂)).trans
          ((Can.deliver.2 hwin).more fun v => by simp only [addBoard]; omega)).more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; unfold FFHH.O at hkr; simp only [addBoard]; omega
      · rcases hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with hsub | hsub
        · exact close_L4_cuts (.inr hwt) (fun S hS _ ⟨a, ha, ar⟩ _ => absurd ar (hKout_nr a (hS a ha))) M M' y y'
            hM.1 hM.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2.1 hM.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hsub kw
        · let S' : V → Prop := Join G M' c
          have hS'_hit : (∃ a, S' a ∧ G.adj a D.w₁) ∨ (∃ a, S' a ∧ G.adj a D.w₂) := by
            apply Classical.byContradiction; intro no
            let R_new : V → Prop := fun v => R v ∨ S' v
            have Gnew : D.GoodCut6A R_new y' :=
              ⟨fun v hv => hv.elim (Gcut0.sub v) (fun j => (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v j.last).1),
               .inl Gcut0.x3, .inl Gcut0.x4, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
               fun h => h.elim hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 (fun j => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j.last),
               fun a b ha ab kb nrb => by
                 rcases ha with ra | sa
                 · exact absurd (.inr ((Gcut0.exitK a b ra ab kb (fun rb => nrb (.inl rb))) ▸ Join.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) nrb
                 · exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b sa.last ab ⟨kb, fun rb => nrb (.inl rb)⟩ (fun sb => nrb (.inr (sa.tail ab sb))),
               fun a ha ar => ha.elim (fun r' => Gcut0.noR a r' ar) (fun s' => hKout_nr a (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a s'.last) ar),
               fun a ha aw => ha.elim (fun r' => Gcut0.no1 a r' aw) (fun s' => no (.inl ⟨a, s', aw⟩)),
               fun a ha aw => ha.elim (fun r' => Gcut0.no2 a r' aw) (fun s' => no (.inr ⟨a, s', aw⟩))⟩
            have hle := hmax R_new y' Gnew
            have hdrop := sites_drop (G := G) (p := R_new) (a := c) (.inr (.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            have hleR : sites G R ≤ sites G (fun v => R_new v ∧ v ≠ c) :=
              sites_mono fun v rv => ⟨.inl rv, fun e => Gcut0.nc (e ▸ rv)⟩
            omega
          obtain ⟨u, huK, huw⟩ := kw
          rcases hS'_hit with ⟨a, ha, aw1⟩ | ⟨a, ha, aw2⟩
          · have hu_noM' : K_out u ∧ ¬ M' u := ⟨huK, fun mu => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u mu huw⟩
            have hKnoM'_conn : ∀ x z, (K_out x ∧ ¬ M' x) → (K_out z ∧ ¬ M' z) → Join G (fun v => K_out v ∧ ¬ M' v) x z :=
              fun x z hx hz => comp_compl_of_shell_one hKout_conn hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.1 hx.2 hz.1 hz.2
            have ha2K : K_out a₂ := have h := sP2_K' a₂ (by rw [hP₂ a₂]; simp [single]; omega); ⟨h.1, h.2.1⟩
            have swt : Can G (onSet (fun v => K_out v ∧ ¬ M' v) ⊞ D.P₂) (single w_t 1) :=
              (D.send_one_from_comp (hKnoM'_conn a₂ u ⟨ha2K, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ (by rw [hP₂ a₂]; simp [single]; omega)⟩ hu_noM')
                huw (fun h => hnwK h.1)).more fun v => by have := hP₂ v; simp only [addBoard]; omega
            have s1 : Can G (onSet S' ⊞ single c 1) (single D.w₁ 1) :=
              D.send_one_from_extra (Join.in_comp ha (.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) aw1
                (fun j => (D.O_ne_r_w (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ j.last).1.last).2.1 rfl)
            have w1_step : Can G (single w_t 1 ⊞ (onSet (fun v => K_out v ∧ ¬ M' v) ⊞ D.P₂)) (single r 1) :=
              LeafFiveProof.can_join_door hwr (Can.refl _) swt
            have w2_step : Can G (single c 1 ⊞ (onSet S' ⊞ (D.P₁ ⊞ single D.h₁ 1))) (single r 1) :=
              (LeafFiveProof.can_join_door D.f₁.door.1 s1
                ((LeafFiveProof.full_neutral D.f₁).less fun v => by
                  by_cases e : v = D.w₁; · subst v; simp [addBoard, single, (D.O_ne_r_w D.O_h₁).2.1.symm]
                  simp [single, e])).more fun v => by simp only [addBoard]; omega
            refine Can.deliver.1 ((hflow.left ((onSet (fun v => K_out v ∧ ¬ M' v) ⊞ D.P₂) ⊞ (onSet S' ⊞ (D.P₁ ⊞ single D.h₁ 1)))).trans
              (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
                simp only [addBoard]; omega) |>.more fun v => ?_)
            have hc := D.cover v; have hkr := hcov_KR v
            have hon : onSet (fun v => K_out v ∧ ¬ M' v) v + onSet S' v + single D.h₁ 1 v ≤ onSet K_out v := by
              by_cases e : v = D.h₁
              · subst v; have n1 : ¬ (K_out D.h₁ ∧ ¬ M' D.h₁) := fun h => h.2 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                simp [onSet, single, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, n1, S', hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, D.K_h₁, Gcut0.nh1, K_out]
              · by_cases mv : M' v
                · have n1 : ¬ (K_out v ∧ ¬ M' v) := fun h => h.2 mv
                  by_cases sv : S' v <;> simp [onSet, single, e, mv, n1, sv, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v mv]
                · have ns : ¬ S' v := fun sv => mv sv.last
                  by_cases kv : K_out v <;> simp [onSet, single, e, mv, ns, kv]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
          · have hu_noM : K_out u ∧ ¬ M u := ⟨huK, fun mu => hM.2.2.2.2.2.2.2.1 u mu huw⟩
            have hKnoM_conn : ∀ x z, (K_out x ∧ ¬ M x) → (K_out z ∧ ¬ M z) → Join G (fun v => K_out v ∧ ¬ M v) x z :=
              fun x z hx hz => comp_compl_of_shell_one hKout_conn hM.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.1 hx.2 hz.1 hz.2
            have ha1K : K_out a₁ := have h := sP1_K' a₁ (by rw [hP₁ a₁]; simp [single]; omega); ⟨h.1, h.2.1⟩
            have swt : Can G (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₁) (single w_t 1) :=
              (D.send_one_from_comp (hKnoM_conn a₁ u ⟨ha1K, hM.2.2.2.1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)⟩ hu_noM)
                huw (fun h => hnwK h.1)).more fun v => by have := hP₁ v; simp only [addBoard]; omega
            have s2 : Can G (onSet S' ⊞ single c 1) (single D.w₂ 1) :=
              D.send_one_from_extra (Join.in_comp ha (.refl hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) aw2
                (fun j => (D.O_ne_r_w (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ j.last).1.last).2.2.1 rfl)
            have w1_step : Can G (single w_t 1 ⊞ (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₁)) (single r 1) :=
              LeafFiveProof.can_join_door hwr (Can.refl _) swt
            have w2_step : Can G (single c 1 ⊞ (onSet S' ⊞ (D.P₂ ⊞ single D.h₂ 1))) (single r 1) :=
              (LeafFiveProof.can_join_door D.f₂.door.1 s2
                ((LeafFiveProof.full_neutral D.f₂).less fun v => by
                  by_cases e : v = D.w₂; · subst v; simp [addBoard, single, (D.O_ne_r_w D.O_h₂).2.2.1.symm]
                  simp [single, e])).more fun v => by simp only [addBoard]; omega
            refine Can.deliver.1 ((hflow.left ((onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₁) ⊞ (onSet S' ⊞ (D.P₂ ⊞ single D.h₂ 1)))).trans
              (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
                simp only [addBoard]; omega) |>.more fun v => ?_)
            have hc := D.cover v; have hkr := hcov_KR v
            have hon : onSet (fun v => K_out v ∧ ¬ M v) v + onSet S' v + single D.h₂ 1 v ≤ onSet K_out v := by
              by_cases e : v = D.h₂
              · subst v; have n1 : ¬ (K_out D.h₂ ∧ ¬ M D.h₂) := fun h => h.2 hM.2.2.2.2.1
                have ns : ¬ S' D.h₂ := fun j => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hsub D.h₂ j)
                simp [onSet, single, hM.2.2.2.2.1, n1, ns, j12, Gcut0.nh2, K_out]
              · by_cases mv : M v
                · have n1 : ¬ (K_out v ∧ ¬ M v) := fun h => h.2 mv
                  by_cases sv : S' v <;> simp [onSet, single, e, mv, n1, sv, hM.1 v mv]
                · have ns : ¬ S' v := fun sv => mv (hsub v sv).last
                  by_cases kv : K_out v <;> simp [onSet, single, e, mv, ns, kv]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
    by_cases kw3 : ∃ u, K_out u ∧ G.adj u D.w₃
    · exact .inl (clear_door D.w₃ (.inl ⟨rfl, hR_flow3⟩) kw3)
    by_cases kw4 : ∃ u, K_out u ∧ G.adj u D.w₄
    · exact .inl (clear_door D.w₄ (.inr ⟨rfl, hR_flow4⟩) kw4)
    exact .inr ⟨fun u ku nru => hKout_nr u ⟨ku, nru⟩, fun u ku nru uw => kw3 ⟨u, ⟨ku, nru⟩, uw⟩, fun u ku nru uw => kw4 ⟨u, ⟨ku, nru⟩, uw⟩⟩
  · -- `¬ Join G K_out' h₁ h₂`: `U₁ := Join K_out' h₁`, `U₂ := Join K_out' h₂`, `Rest := K_out' \ (U₁ ∪ U₂)`!
    let U₁ : V → Prop := Join G K_out' D.h₁
    let U₂ : V → Prop := Join G K_out' D.h₂
    let Rest : V → Prop := fun v => K_out' v ∧ ¬ U₁ v ∧ ¬ U₂ v
    have disj12 : ∀ v, U₁ v → ¬ U₂ v := fun v a b => j12' (a.trans b.symm)
    have hU1_exK : ∀ a b, U₁ a → G.adj a b → K_out b → ¬ U₁ b → b = c := fun a b ha ab kb nb =>
      Classical.byContradiction fun bc => nb (ha.tail ab ⟨kb.1, kb.2, bc⟩)
    have hU2_exK : ∀ a b, U₂ a → G.adj a b → K_out b → ¬ U₂ b → b = c := fun a b ha ab kb nb =>
      Classical.byContradiction fun bc => nb (ha.tail ab ⟨kb.1, kb.2, bc⟩)
    obtain ⟨z₁, jz₁, z1c⟩ := reach_unique_shell hKout_conn (M := U₁) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
      (Join.refl hh1K') hcK (fun j => j.last.2.2 rfl) hU1_exK
    obtain ⟨z₂, jz₂, z2c⟩ := reach_unique_shell hKout_conn (M := U₂) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
      (Join.refl hh2K') hcK (fun j => j.last.2.2 rfl) hU2_exK
    have ha1U1 : U₁ a₁ := (Join.refl hh1K').tail (G.symm ha₁) (sP1_K' a₁ (by rw [hP₁ a₁]; simp [single]; omega))
    have ha2U2 : U₂ a₂ := (Join.refl hh2K').tail (G.symm ha₂) (sP2_K' a₂ (by rw [hP₂ a₂]; simp [single]; omega))
    have hcov_U : ∀ v, onSet U₁ v + onSet U₂ v + onSet Rest v + single c 1 v ≤ onSet K_out v := fun v => by
      by_cases e : v = c
      · subst v; have n1 : ¬ U₁ c := fun j => j.last.2.2 rfl
        have n2 : ¬ U₂ c := fun j => j.last.2.2 rfl
        have nr : ¬ Rest c := fun h => h.1.2.2 rfl
        simp [onSet, single, n1, n2, nr, hcK]
      · by_cases u1 : U₁ v; · simp [onSet, single, Rest, e, u1, disj12 v u1, K_out, u1.last.1, u1.last.2.1]
        by_cases u2 : U₂ v; · simp [onSet, single, Rest, e, u1, u2, K_out, u2.last.1, u2.last.2.1]
        by_cases rs : Rest v; · simp [onSet, single, e, u1, u2, rs, K_out, rs.1.1, rs.1.2.1]
        simp [onSet, single, e, u1, u2, rs]
    have hKno12_conn : ∀ a b, (K_out a ∧ ¬ U₁ a ∧ ¬ U₂ a) → (K_out b ∧ ¬ U₁ b ∧ ¬ U₂ b) →
        Join G (fun v => K_out v ∧ ¬ U₁ v ∧ ¬ U₂ v) a b := fun a b ha hb =>
      (comp_compl_of_shell_one (fun x y hx hy => comp_compl_of_shell_one hKout_conn hU1_exK hx.1 hx.2 hy.1 hy.2)
        (fun x y hx xy ky ny => hU2_exK x y hx xy ky.1 ny) ⟨ha.1, ha.2.1⟩ ha.2.2 ⟨hb.1, hb.2.1⟩ hb.2.2).mono fun _ h =>
          ⟨h.1.1, h.1.2, h.2⟩
    have clear_t : ∀ (t : V),
        (t = r ∨ (t = D.w₃ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₃ 1)) ∨
          (t = D.w₄ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₄ 1))) →
        (∃ u, K_out u ∧ G.adj u t) → Delivers G C r 2 := by
      intro t ht ⟨u, huK, hut⟩
      have uc : u ≠ c := fun e => by
        subst e
        rcases ht with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hcr hut
        · exact hcw3 hut
        · exact hcw4 hut
      have ntO : ¬ D.O t := fun ot => by
        rcases ht with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (D.O_ne_r_w ot).1 rfl
        · exact (D.O_ne_r_w ot).2.2.2.1 rfl
        · exact (D.O_ne_r_w ot).2.2.2.2 rfl
      by_cases u1 : U₁ u
      · have s1 : Can G (onSet U₁ ⊞ D.P₁) (single t 1) :=
          (D.send_one_from_comp (Join.in_comp (ha1U1.symm.trans u1) ha1U1) hut (fun j => ntO j.last.1.last)).more fun v => by
            have := hP₁ v; simp only [addBoard, U₁]; omega
        rcases ht with htr | ⟨ht3, hflow⟩ | ⟨ht4, hflow⟩
        · subst t
          have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet U₂ ⊞ D.P₂)) (single r 1) :=
            (((hR_to_c.trans (Can.move (G.symm z2c))).left (onSet U₂ ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
                simp only [addBoard]; omega
          exact D.deliver_of_can s1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hcu := hcov_U v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1_step : Can G (single D.w₃ 1 ⊞ (onSet U₁ ⊞ D.P₁)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) s1
          have w2_step : Can G (single c 1 ⊞ (single c 1 ⊞ (onSet U₂ ⊞ D.P₂))) (single r 1) :=
            ((((Can.refl (single c 1 ⊞ single c 1)).less (U := single c 2) fun v => by
                by_cases e : v = c <;> simp [addBoard, single, e]).trans (Can.move (G.symm z2c))).left (onSet U₂ ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega)
              |>.more fun v => by simp only [addBoard]; omega
          refine Can.deliver.1 ((hflow.left ((onSet U₁ ⊞ D.P₁) ⊞ (single c 1 ⊞ (onSet U₂ ⊞ D.P₂)))).trans
            (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega) |>.more fun v => ?_)
          have hc := D.cover v; have hkr := hcov_KR v; have hcu := hcov_U v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1_step : Can G (single D.w₄ 1 ⊞ (onSet U₁ ⊞ D.P₁)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) s1
          have w2_step : Can G (single c 1 ⊞ (single c 1 ⊞ (onSet U₂ ⊞ D.P₂))) (single r 1) :=
            ((((Can.refl (single c 1 ⊞ single c 1)).less (U := single c 2) fun v => by
                by_cases e : v = c <;> simp [addBoard, single, e]).trans (Can.move (G.symm z2c))).left (onSet U₂ ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega)
              |>.more fun v => by simp only [addBoard]; omega
          refine Can.deliver.1 ((hflow.left ((onSet U₁ ⊞ D.P₁) ⊞ (single c 1 ⊞ (onSet U₂ ⊞ D.P₂)))).trans
            (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega) |>.more fun v => ?_)
          have hc := D.cover v; have hkr := hcov_KR v; have hcu := hcov_U v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      by_cases u2 : U₂ u
      · have s2 : Can G (onSet U₂ ⊞ D.P₂) (single t 1) :=
          (D.send_one_from_comp (Join.in_comp (ha2U2.symm.trans u2) ha2U2) hut (fun j => ntO j.last.1.last)).more fun v => by
            have := hP₂ v; simp only [addBoard, U₂]; omega
        rcases ht with htr | ⟨ht3, hflow⟩ | ⟨ht4, hflow⟩
        · subst t
          have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet U₁ ⊞ D.P₁)) (single r 1) :=
            (((hR_to_c.trans (Can.move (G.symm z1c))).left (onSet U₁ ⊞ D.P₁)).trans
              ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
                simp only [addBoard]; omega
          exact D.deliver_of_can s2 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hcu := hcov_U v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1_step : Can G (single D.w₃ 1 ⊞ (onSet U₂ ⊞ D.P₂)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) s2
          have w2_step : Can G (single c 1 ⊞ (single c 1 ⊞ (onSet U₁ ⊞ D.P₁))) (single r 1) :=
            ((((Can.refl (single c 1 ⊞ single c 1)).less (U := single c 2) fun v => by
                by_cases e : v = c <;> simp [addBoard, single, e]).trans (Can.move (G.symm z1c))).left (onSet U₁ ⊞ D.P₁)).trans
              ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega)
              |>.more fun v => by simp only [addBoard]; omega
          refine Can.deliver.1 ((hflow.left ((onSet U₂ ⊞ D.P₂) ⊞ (single c 1 ⊞ (onSet U₁ ⊞ D.P₁)))).trans
            (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega) |>.more fun v => ?_)
          have hc := D.cover v; have hkr := hcov_KR v; have hcu := hcov_U v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1_step : Can G (single D.w₄ 1 ⊞ (onSet U₂ ⊞ D.P₂)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) s2
          have w2_step : Can G (single c 1 ⊞ (single c 1 ⊞ (onSet U₁ ⊞ D.P₁))) (single r 1) :=
            ((((Can.refl (single c 1 ⊞ single c 1)).less (U := single c 2) fun v => by
                by_cases e : v = c <;> simp [addBoard, single, e]).trans (Can.move (G.symm z1c))).left (onSet U₁ ⊞ D.P₁)).trans
              ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega)
              |>.more fun v => by simp only [addBoard]; omega
          refine Can.deliver.1 ((hflow.left ((onSet U₂ ⊞ D.P₂) ⊞ (single c 1 ⊞ (onSet U₁ ⊞ D.P₁)))).trans
            (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega) |>.more fun v => ?_)
          have hc := D.cover v; have hkr := hcov_KR v; have hcu := hcov_U v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- `u ∈ Rest`! Send `single c 2` along `Rest` to `t`, and win #2 with `hrest` on `U₁ ∪ U₂` (`K_out' \ Rest`)!
        have jcu := hKno12_conn c u ⟨hcK, fun j => j.last.2.2 rfl, fun j => j.last.2.2 rfl⟩ ⟨huK, u1, u2⟩
        obtain ⟨z, cz, jzu⟩ := jcu.leave_last (Ne.symm uc)
        have jzu' : Join G Rest z u := jzu.mono (Q := Rest) fun _ h => ⟨⟨h.1.1.1, h.1.1.2, h.2⟩, h.1.2.1, h.1.2.2⟩
        have sc_t : Can G (single c 2 ⊞ onSet Rest) (single t 1) :=
          (((Can.move cz).left (onSet Rest)).trans
            ((D.send_one_from_extra jzu' hut (fun h => ntO h.1.1.last)).more fun v => by simp only [addBoard]; omega)).more fun v => by
              simp only [addBoard]; omega
        have hrest12 : Can G (onSet (fun v => U₁ v ∨ U₂ v) ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
          have c_hit1' : ∃ z, Join G (fun v => U₁ v ∨ U₂ v) D.h₁ z ∧ G.adj z c :=
            ⟨z₁, jz₁.mono (Q := fun v => U₁ v ∨ U₂ v) fun _ h => .inl h, z1c⟩
          have c_hit2' : ∃ z, Join G (fun v => U₁ v ∨ U₂ v) D.h₂ z ∧ G.adj c z :=
            ⟨z₂, jz₂.mono (Q := fun v => U₁ v ∨ U₂ v) fun _ h => .inr h, G.symm z2c⟩
          exact D.two_full_win_rest (fun _ h => h.elim (fun j => j.last.1) (fun j => j.last.1))
            (fun h => h.elim (fun j => j.last.2.2 rfl) (fun j => j.last.2.2 rfl)) (D.O_ne_r_w Gcut0.cK.last).1
            (.inl (.refl hh1K')) (.inr (.refl hh2K'))
            (fun v hv => .inl ((Join.refl hh1K').tail (G.symm (by
              by_cases e1 : v = a₁; · exact e1 ▸ ha₁
              by_cases e2 : v = b₁; · exact e2 ▸ hb₁
              rw [hP₁ v] at hv; simp [single, e1, e2] at hv)) (sP1_K' v hv)))
            (fun v hv => .inr ((Join.refl hh2K').tail (G.symm (by
              by_cases e1 : v = a₂; · exact e1 ▸ ha₂
              by_cases e2 : v = b₂; · exact e2 ▸ hb₂
              rw [hP₂ v] at hv; simp [single, e1, e2] at hv)) (sP2_K' v hv)))
            (fun x y hx xy => by
              by_cases ov : D.O y
              · have ky : D.K y := hx.elim (fun j => j.last.1.tail xy ov) (fun j => j.last.1.tail xy ov)
                by_cases ry : R y
                · exact hx.elim (fun j => absurd (Gcut0.exitK y x ry (G.symm xy) j.last.1 j.last.2.1) j.last.2.2)
                    (fun j => absurd (Gcut0.exitK y x ry (G.symm xy) j.last.1 j.last.2.1) j.last.2.2)
                by_cases yc : y = c; · exact .inr (.inl yc)
                exact .inl (hx.elim (fun j => .inl (j.tail xy ⟨ky, ry, yc⟩)) (fun j => .inr (j.tail xy ⟨ky, ry, yc⟩)))
              · have cz' : C y = 0 := (D.not_O_iff_zero y).1 ov
                rcases D.only_zero y cz' with rfl | rfl | rfl | rfl | rfl
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inr (.inr (.inl rfl)))
                · exact .inr (.inr (.inr (.inr (.inl rfl))))
                · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))) c_hit1' c_hit2'
        have hon12 : ∀ v, onSet (fun v => U₁ v ∨ U₂ v) v + onSet Rest v + single c 1 v ≤ onSet K_out v := fun v => by
          have h := hcov_U v
          by_cases e : v = c
          · subst v; have n1 : ¬ U₁ c := fun j => j.last.2.2 rfl
            have n2 : ¬ U₂ c := fun j => j.last.2.2 rfl
            simp [onSet, single, n1, n2] at h ⊢; omega
          · by_cases u1 : U₁ v; · simp [onSet, u1, disj12 v u1] at h ⊢; omega
            by_cases u2 : U₂ v <;> simp [onSet, u1, u2] at h ⊢ <;> omega
        rcases ht with htr | ⟨ht3, hflow⟩ | ⟨ht4, hflow⟩
        · subst t
          exact D.deliver_of_can ((hR_to_c.left (onSet Rest)).trans sc_t) hrest12 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have h12 := hon12 v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1 ⊞ onSet Rest) (single r 1) :=
            (((hflow.left (single c 1 ⊞ onSet Rest)).trans
              ((sc_t.left (single D.w₃ 1)).more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).trans
              (((Can.refl (G := G) (single D.w₃ 2)).trans (Can.move D.door₃.1)).more fun v => by
                by_cases e : v = D.w₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
          exact D.deliver_of_can w1 hrest12 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have h12 := hon12 v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst t
          have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1 ⊞ onSet Rest) (single r 1) :=
            (((hflow.left (single c 1 ⊞ onSet Rest)).trans
              ((sc_t.left (single D.w₄ 1)).more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).trans
              (((Can.refl (G := G) (single D.w₄ 2)).trans (Can.move D.door₄.1)).more fun v => by
                by_cases e : v = D.w₄ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
          exact D.deliver_of_can w1 hrest12 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have h12 := hon12 v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
    by_cases kr : ∃ u, K_out u ∧ G.adj u r
    · exact .inl (clear_t r (.inl rfl) kr)
    by_cases kw3 : ∃ u, K_out u ∧ G.adj u D.w₃
    · exact .inl (clear_t D.w₃ (.inr (.inl ⟨rfl, hR_flow3⟩)) kw3)
    by_cases kw4 : ∃ u, K_out u ∧ G.adj u D.w₄
    · exact .inl (clear_t D.w₄ (.inr (.inr ⟨rfl, hR_flow4⟩)) kw4)
    exact .inr ⟨fun u ku nru ur => kr ⟨u, ⟨ku, nru⟩, ur⟩, fun u ku nru uw => kw3 ⟨u, ⟨ku, nru⟩, uw⟩, fun u ku nru uw => kw4 ⟨u, ⟨ku, nru⟩, uw⟩⟩

/-- When `1 ≤ P₁ c` (`c ~ h₁`, `P₂ c = 0`, `c ∉ {h₁..h₄}`) and `R ⊞ P₃₄ → c (2)`:
    either `Delivers G C r 2`, or `K_out = K \ R` misses ALL of `r, w₃, w₄`! -/
theorem clear_Kout_r_w3_w4_P1c (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut0 : D.GoodCut6A R c)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dch3 : c ≠ D.h₃) (dch4 : c ≠ D.h₄)
    (hp1c : 1 ≤ D.P₁ c)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2)) :
    Delivers G C r 2 ∨
    ((∀ u, D.K u → ¬ R u → ¬ G.adj u r) ∧
     (∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃) ∧
     (∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)) := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut0.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut0.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hp2c : D.P₂ c = 0 := D.disjP12 c hp1c
  have hch1 : G.adj c D.h₁ := D.f₁.near c hp1c
  have hp1c2 : 2 ≤ D.P₁ c := by have := D.f₁.even c; omega
  have hP1_to_h1 : Can G D.P₁ (single D.h₁ 2) :=
    (((Can.move ha₁).add (Can.move hb₁)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).more fun v => by
      have := hP₁ v; simp only [addBoard]; omega
  have w_R_P1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) :=
    ((((hR_to_c.trans (Can.move hch1)).add hP1_to_h1).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
      by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
      |>.more fun v => by simp only [addBoard]; omega
  have sP2_Kout : ∀ v, 1 ≤ D.P₂ v → K_out v ∧ v ≠ c ∧ v ≠ D.h₁ := fun v hv => by
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R v := fun rv => by
      have vh2 : G.adj v D.h₂ := by
        by_cases e1 : v = a₂; · exact e1 ▸ ha₂
        by_cases e2 : v = b₂; · exact e2 ▸ hb₂
        rw [hP₂ v] at hv; simp [single, e1, e2] at hv
      exact dch2 (Gcut0.exitK v D.h₂ rv vh2 j12 Gcut0.nh2).symm
    have nh1 : v ≠ D.h₁ := fun e => by have hc := D.cover D.h₁; rw [e] at hv; simp [onSet, D.f₁.hub] at hc; omega
    exact ⟨⟨kv, nrv⟩, fun e => by rw [e] at hv; omega, nh1⟩
  have hh2_ch : K_out D.h₂ ∧ D.h₂ ≠ c ∧ D.h₂ ≠ D.h₁ := ⟨⟨j12, Gcut0.nh2⟩, Ne.symm dch2, D.dh₁₂.symm⟩
  have ha2_ch := sP2_Kout a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2_ch := sP2_Kout b₂ (by rw [hP₂ b₂]; simp [single])
  have hR_flow3 := D.R_flow_c_w3 jh₃ Gcut0 dch3 hR_to_c
  have hR_flow4 := D.R_flow_c_w4 jh₄ Gcut0 dch4 hR_to_c
  -- Step 1: Clear `K_out ~ r`!
  by_cases kr : ∃ u, K_out u ∧ G.adj u r
  · left
    obtain ⟨u, huK, hur⟩ := kr
    have uh1 : u ≠ D.h₁ := fun e => D.h₁_nr (e ▸ hur)
    let K₂ : V → Prop := Join G (fun v => K_out v ∧ v ≠ D.h₁) D.h₂
    by_cases huK2 : K₂ u
    · have ha2K2 : K₂ a₂ := (Join.refl ⟨⟨j12, Gcut0.nh2⟩, D.dh₁₂.symm⟩).tail (G.symm ha₂) ⟨ha2_ch.1, ha2_ch.2.2⟩
      have w2 : Can G (onSet K₂ ⊞ D.P₂) (single r 1) :=
        (D.send_one_from_comp (Join.in_comp (ha2K2.symm.trans huK2) ha2K2) hur (fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl)).more fun v => by
          have := hP₂ v; simp only [addBoard, K₂]; omega
      exact D.deliver_of_can w_R_P1 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v
        have hon : single D.h₁ 1 v + onSet K₂ v ≤ onSet K_out v := by
          by_cases e : v = D.h₁; · subst v; have n2 : ¬ K₂ D.h₁ := fun j => j.last.2 rfl; simp [onSet, single, n2, K_out, D.K_h₁, Gcut0.nh1]
          by_cases k2 : K₂ v; · simp [onSet, single, e, k2, k2.last.1]
          simp [onSet, single, e, k2]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · let Uu : V → Prop := Join G (fun v => K_out v ∧ v ≠ D.h₁) u
      have hUu_exK : ∀ a b, Uu a → G.adj a b → K_out b → ¬ Uu b → b = D.h₁ := fun a b ha ab kb nb =>
        Classical.byContradiction fun bh1 => nb (ha.tail ab ⟨kb, bh1⟩)
      have hKnoUu_conn : ∀ a b, (K_out a ∧ ¬ Uu a) → (K_out b ∧ ¬ Uu b) → Join G (fun v => K_out v ∧ ¬ Uu v) a b :=
        fun a b ha hb => comp_compl_of_shell_one hKout_conn hUu_exK ha.1 ha.2 hb.1 hb.2
      have nh2Uu : ¬ Uu D.h₂ := fun j => huK2 j.symm
      by_cases hcUu : Uu c
      · have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Uu) (single r 1) :=
          ((hR_to_c.left (onSet Uu)).trans
            ((D.send_one_from_comp (Join.in_comp (hcUu.symm.trans (.refl ⟨huK, uh1⟩)) hcUu) hur
              (fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl)).more fun v => by simp only [addBoard, Uu]; omega)).more fun v => by
                simp only [addBoard]; omega
        have w2 : Can G (D.P₁ ⊞ onSet (fun v => K_out v ∧ ¬ Uu v) ⊞ D.P₂) (single r 1) :=
          ((hP1_to_h1.left (onSet (fun v => K_out v ∧ ¬ Uu v) ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoUu_conn D.h₁ D.h₂ ⟨⟨D.K_h₁, Gcut0.nh1⟩, fun j => j.last.2 rfl⟩ ⟨⟨j12, Gcut0.nh2⟩, nh2Uu⟩)).more fun v => by
              by_cases e : v = D.h₁ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
        exact D.deliver_of_can w1 w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v
          have hon : onSet Uu v + onSet (fun v => K_out v ∧ ¬ Uu v) v ≤ onSet K_out v := by
            by_cases uv : Uu v; · simp [onSet, uv, uv.last.1]
            by_cases kv : K_out v <;> simp [onSet, uv, kv]
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · obtain ⟨z, jz, zh1⟩ := reach_unique_shell hKout_conn (M := Uu) (fun _ j => j.last.1) (.refl ⟨huK, uh1⟩)
          ⟨D.K_h₁, Gcut0.nh1⟩ (fun j => j.last.2 rfl) hUu_exK
        have w1 : Can G (D.P₁ ⊞ onSet Uu) (single r 1) :=
          (((hP1_to_h1.trans (Can.move (G.symm zh1))).left (onSet Uu)).trans
            ((D.send_one_from_extra jz.symm hur (fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl)).more fun v => by
              simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
        have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ Uu v) ⊞ D.P₂)) (single r 1) :=
          ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ Uu v) ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoUu_conn c D.h₂ ⟨⟨Gcut0.cK, Gcut0.nc⟩, hcUu⟩ ⟨⟨j12, Gcut0.nh2⟩, nh2Uu⟩)).more fun v => by
              by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
        exact D.deliver_of_can w1 w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v
          have hon : onSet Uu v + onSet (fun v => K_out v ∧ ¬ Uu v) v ≤ onSet K_out v := by
            by_cases uv : Uu v; · simp [onSet, uv, uv.last.1]
            by_cases kv : K_out v <;> simp [onSet, uv, kv]
          unfold FFHH.O at hkr; simp only [addBoard]; omega
  -- Step 2: Clear `K_out ~ w₃` and `K_out ~ w₄`!
  have clear_door : ∀ (w_t : V),
      (w_t = D.w₃ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₃ 1)) ∨
      (w_t = D.w₄ ∧ Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single D.w₄ 1)) →
      (∃ u, K_out u ∧ G.adj u w_t) → Delivers G C r 2 := by
    intro w_t hwt ⟨u, huK, huw⟩
    have hwr : G.adj w_t r := hwt.elim (fun h => h.1 ▸ D.door₃.1) (fun h => h.1 ▸ D.door₄.1)
    have hflow : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 1 ⊞ single w_t 1) :=
      hwt.elim (fun h => h.1 ▸ h.2) (fun h => h.1 ▸ h.2)
    have nh1w : ¬ G.adj D.h₁ w_t := hwt.elim (fun h => D.h₁_nw w_t (.inr (.inl h.1))) (fun h => D.h₁_nw w_t (.inr (.inr h.1)))
    have nwtO : ¬ D.O w_t := fun ot => hwt.elim (fun h => (D.O_ne_r_w ot).2.2.2.1 h.1) (fun h => (D.O_ne_r_w ot).2.2.2.2 h.1)
    have uh1 : u ≠ D.h₁ := fun e => nh1w (e ▸ huw)
    let K₂' : V → Prop := Join G (fun v => K_out v ∧ v ≠ c ∧ v ≠ D.h₁) D.h₂
    have ha2K2' : K₂' a₂ := (Join.refl (P := fun v => K_out v ∧ v ≠ c ∧ v ≠ D.h₁) hh2_ch).tail (G.symm ha₂) ha2_ch
    have hch1_win : Can G (single c 1 ⊞ (single c 1 ⊞ D.P₁ ⊞ single D.h₁ 1)) (single r 1) :=
      (((((Can.refl (single c 1 ⊞ single c 1)).less (U := single c 2) fun v => by
          by_cases e : v = c <;> simp [addBoard, single, e]).trans (Can.move hch1)).add hP1_to_h1).left (single D.h₁ 1)
        |>.less (U := single D.h₁ 4) fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans
        (D.can_hub4_r D.f₁.hw D.f₁.door.1) |>.more fun v => by simp only [addBoard]; omega
    by_cases huK2' : K₂' u
    · have swt : Can G (onSet K₂' ⊞ D.P₂) (single w_t 1) :=
        (D.send_one_from_comp (Join.in_comp (ha2K2'.symm.trans huK2') ha2K2') huw (fun j => nwtO j.last.1.1.last)).more fun v => by
          have := hP₂ v; simp only [addBoard, K₂']; omega
      have w1_step : Can G (single w_t 1 ⊞ (onSet K₂' ⊞ D.P₂)) (single r 1) := LeafFiveProof.can_join_door hwr (Can.refl _) swt
      refine Can.deliver.1 ((hflow.left ((onSet K₂' ⊞ D.P₂) ⊞ (single c 1 ⊞ D.P₁ ⊞ single D.h₁ 1))).trans
        (((w1_step.add hch1_win).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
          simp only [addBoard]; omega) |>.more fun v => ?_)
      have hc := D.cover v; have hkr := hcov_KR v
      have hon : onSet K₂' v + single c 1 v + single D.h₁ 1 v ≤ onSet K_out v := by
        by_cases e1 : v = c
        · subst v; have n2 : ¬ K₂' c := fun j => j.last.2.1 rfl
          simp [onSet, single, n2, dch1, K_out, Gcut0.cK, Gcut0.nc]
        · by_cases e2 : v = D.h₁
          · subst v; have n2 : ¬ K₂' D.h₁ := fun j => j.last.2.2 rfl
            simp [onSet, single, e1, n2, K_out, D.K_h₁, Gcut0.nh1]
          · by_cases k2 : K₂' v; · simp [onSet, single, e1, e2, k2, k2.last.1]
            simp [onSet, single, e1, e2, k2]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
    by_cases uc : u = c
    · subst u
      have hP1_split : ∃ b', G.adj b' D.h₁ ∧ ∀ v, single c 2 v + single b' 2 v ≤ D.P₁ v := by
        by_cases e1 : c = a₁; · exact ⟨b₁, hb₁, fun v => by have := hP₁ v; subst e1; omega⟩
        by_cases e2 : c = b₁; · exact ⟨a₁, ha₁, fun v => by have := hP₁ v; subst e2; omega⟩
        exfalso; have := hP₁ c; simp [single, e1, e2] at this; omega
      obtain ⟨b', hb', hP1s⟩ := hP1_split
      have w1_step : Can G (single w_t 1 ⊞ single c 2) (single r 1) :=
        LeafFiveProof.can_join_door hwr (Can.refl _) (Can.move huw)
      by_cases hcK2' : ∃ z, K₂' z ∧ G.adj c z
      · obtain ⟨z, hz, cz⟩ := hcK2'
        have w2_step : Can G (single c 1 ⊞ (single c 1 ⊞ (onSet K₂' ⊞ D.P₂))) (single r 1) :=
          ((((Can.refl (single c 1 ⊞ single c 1)).less (U := single c 2) fun v => by
              by_cases e : v = c <;> simp [addBoard, single, e]).trans (Can.move cz)).left (onSet K₂' ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp hz.symm hz)).more fun v => by simp only [addBoard, K₂']; omega)
            |>.more fun v => by simp only [addBoard]; omega
        refine Can.deliver.1 ((hflow.left (single c 2 ⊞ (single c 1 ⊞ (onSet K₂' ⊞ D.P₂)))).trans
          (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP1s v
        have hon : single c 1 v + onSet K₂' v ≤ onSet K_out v := by
          by_cases e : v = c; · subst v; have n2 : ¬ K₂' c := fun j => j.last.2.1 rfl; simp [onSet, single, n2, K_out, Gcut0.cK, Gcut0.nc]
          by_cases k2 : K₂' v; · simp [onSet, single, e, k2, k2.last.1]
          simp [onSet, single, e, k2]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- `K₂' ≁ c` ⇒ `K₂'` exits `K_out` ONLY at `h₁`, so `h₁` touches `K₂'`!
        obtain ⟨z, jz, zh1⟩ := reach_unique_shell hKout_conn (M := K₂') (fun _ j => j.last.1) (.refl hh2_ch)
          ⟨D.K_h₁, Gcut0.nh1⟩ (fun j => j.last.2.2 rfl) fun a b ha ab kb nb => by
            by_cases bc : b = c; · exact absurd ⟨a, ha, bc ▸ G.symm ab⟩ hcK2'
            exact Classical.byContradiction fun bh1 => nb (ha.tail ab ⟨kb, bc, bh1⟩)
        have w2 : Can G (single b' 2 ⊞ single D.h₁ 1 ⊞ (onSet K₂' ⊞ D.P₂)) (single r 1) :=
          ((((D.pair_to_hub_extra hb').trans (Can.move (G.symm zh1))).left (onSet K₂' ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ jz.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
              simp only [addBoard]; omega
        refine Can.deliver.1 ((hflow.left (single c 2 ⊞ (single b' 2 ⊞ single D.h₁ 1 ⊞ (onSet K₂' ⊞ D.P₂)))).trans
          (((w1_step.add w2).less fun v => by
            by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP1s v
        have hon : single D.h₁ 1 v + onSet K₂' v ≤ onSet K_out v := by
          by_cases e : v = D.h₁; · subst v; have n2 : ¬ K₂' D.h₁ := fun j => j.last.2.2 rfl; simp [onSet, single, n2, K_out, D.K_h₁, Gcut0.nh1]
          by_cases k2 : K₂' v; · simp [onSet, single, e, k2, k2.last.1]
          simp [onSet, single, e, k2]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · -- `u ∈ K_out \ (K₂' ∪ {c, h₁})`!
      let Uu : V → Prop := Join G (fun v => K_out v ∧ v ≠ c ∧ v ≠ D.h₁) u
      have disjU2 : ∀ v, Uu v → ¬ K₂' v := fun v a b => huK2' (b.trans a.symm)
      by_cases hUc : ∃ z, Uu z ∧ G.adj z c
      · obtain ⟨z, hz, zc⟩ := hUc
        have sU_wt : Can G (single c 1 ⊞ single c 1 ⊞ onSet Uu) (single w_t 1) :=
          ((((Can.refl (single c 1 ⊞ single c 1)).less (U := single c 2) fun v => by
              by_cases e : v = c <;> simp [addBoard, single, e]).trans (Can.move (G.symm zc))).left (onSet Uu)).trans
            ((D.send_one_from_extra (Join.in_comp hz.symm hz) huw (fun j => nwtO j.last.1.1.last)).more fun v => by
              simp only [addBoard, Uu]; omega) |>.more fun v => by simp only [addBoard]; omega
        have w1_step : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1 ⊞ onSet Uu) (single r 1) :=
          (((hflow.left (single c 1 ⊞ onSet Uu)).trans
            ((sU_wt.left (single w_t 1)).more fun v => by simp only [addBoard]; omega)).trans
            (((Can.refl (G := G) (single w_t 2)).trans (Can.move hwr)).more fun v => by
              by_cases e : v = w_t <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
        by_cases hK2h1 : ∃ p, K₂' p ∧ G.adj p D.h₁
        · obtain ⟨p, hp, ph1⟩ := hK2h1
          have w2 : Can G (D.P₁ ⊞ (onSet K₂' ⊞ D.P₂)) (single r 1) :=
            (((hP1_to_h1.trans (Can.move (G.symm ph1))).left (onSet K₂' ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp hp.symm hp)).more fun v => by simp only [addBoard, K₂']; omega)).more fun v => by
                simp only [addBoard]; omega
          exact D.deliver_of_can w1_step w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v
            have hon : single c 1 v + onSet Uu v + onSet K₂' v ≤ onSet K_out v := by
              by_cases e : v = c
              · subst v; have n1 : ¬ Uu c := fun j => j.last.2.1 rfl
                have n2 : ¬ K₂' c := fun j => j.last.2.1 rfl
                simp [onSet, single, n1, n2, K_out, Gcut0.cK, Gcut0.nc]
              · by_cases uv : Uu v; · simp [onSet, single, e, uv, disjU2 v uv, uv.last.1]
                by_cases k2 : K₂' v; · simp [onSet, single, e, uv, k2, k2.last.1]
                simp [onSet, single, e, uv, k2]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · obtain ⟨p, jp, pc⟩ := reach_unique_shell hKout_conn (M := K₂') (fun _ j => j.last.1) (.refl hh2_ch)
            ⟨Gcut0.cK, Gcut0.nc⟩ (fun j => j.last.2.1 rfl) fun a b ha ab kb nb => by
              by_cases bh1 : b = D.h₁; · exact absurd ⟨a, ha, bh1 ▸ ab⟩ hK2h1
              exact Classical.byContradiction fun bc => nb (ha.tail ab ⟨kb, bc, bh1⟩)
          have w2 : Can G (D.P₁ ⊞ (onSet K₂' ⊞ D.P₂)) (single r 1) :=
            (((Can.move (G.symm pc)).left (onSet K₂' ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jp.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
                by_cases e : v = c; · subst v; simp [addBoard, single]; omega
                simp [addBoard, single, e]
          exact D.deliver_of_can w1_step w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v
            have hon : single c 1 v + onSet Uu v + onSet K₂' v ≤ onSet K_out v := by
              by_cases e : v = c
              · subst v; have n1 : ¬ Uu c := fun j => j.last.2.1 rfl
                have n2 : ¬ K₂' c := fun j => j.last.2.1 rfl
                simp [onSet, single, n1, n2, K_out, Gcut0.cK, Gcut0.nc]
              · by_cases uv : Uu v; · simp [onSet, single, e, uv, disjU2 v uv, uv.last.1]
                by_cases k2 : K₂' v; · simp [onSet, single, e, uv, k2, k2.last.1]
                simp [onSet, single, e, uv, k2]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- `Uu ≁ c` ⇒ `Uu` exits `K_out` ONLY at `h₁`!
        have hUu_exK : ∀ a b, Uu a → G.adj a b → K_out b → ¬ Uu b → b = D.h₁ := fun a b ha ab kb nb => by
          by_cases bc : b = c; · exact absurd ⟨a, ha, bc ▸ ab⟩ hUc
          exact Classical.byContradiction fun bh1 => nb (ha.tail ab ⟨kb, bc, bh1⟩)
        obtain ⟨z, jz, zh1⟩ := reach_unique_shell hKout_conn (M := Uu) (fun _ j => j.last.1) (.refl ⟨huK, uc, uh1⟩)
          ⟨D.K_h₁, Gcut0.nh1⟩ (fun j => j.last.2.2 rfl) hUu_exK
        have sP1_wt : Can G (D.P₁ ⊞ onSet Uu) (single w_t 1) :=
          (((hP1_to_h1.trans (Can.move (G.symm zh1))).left (onSet Uu)).trans
            ((D.send_one_from_extra jz.symm huw (fun j => nwtO j.last.1.1.last)).more fun v => by
              simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
        have w1_step : Can G (single w_t 1 ⊞ (D.P₁ ⊞ onSet Uu)) (single r 1) := LeafFiveProof.can_join_door hwr (Can.refl _) sP1_wt
        have hKnoUu_conn : ∀ a b, (K_out a ∧ ¬ Uu a) → (K_out b ∧ ¬ Uu b) → Join G (fun v => K_out v ∧ ¬ Uu v) a b :=
          fun a b ha hb => comp_compl_of_shell_one hKout_conn hUu_exK ha.1 ha.2 hb.1 hb.2
        have w2_step : Can G (single c 1 ⊞ (onSet (fun v => K_out v ∧ ¬ Uu v) ⊞ D.P₂)) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₂ (hKnoUu_conn c D.h₂ ⟨⟨Gcut0.cK, Gcut0.nc⟩, fun j => j.last.2.1 rfl⟩
            ⟨⟨j12, Gcut0.nh2⟩, fun j => disjU2 D.h₂ j (.refl hh2_ch)⟩)).more fun v => by
              simp only [addBoard]; omega
        refine Can.deliver.1 ((hflow.left ((D.P₁ ⊞ onSet Uu) ⊞ (onSet (fun v => K_out v ∧ ¬ Uu v) ⊞ D.P₂))).trans
          (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hkr := hcov_KR v
        have hon : onSet Uu v + onSet (fun v => K_out v ∧ ¬ Uu v) v ≤ onSet K_out v := by
          by_cases uv : Uu v; · simp [onSet, uv, uv.last.1]
          by_cases kv : K_out v <;> simp [onSet, uv, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
  by_cases kw3 : ∃ u, K_out u ∧ G.adj u D.w₃
  · exact .inl (clear_door D.w₃ (.inl ⟨rfl, hR_flow3⟩) kw3)
  by_cases kw4 : ∃ u, K_out u ∧ G.adj u D.w₄
  · exact .inl (clear_door D.w₄ (.inr ⟨rfl, hR_flow4⟩) kw4)
  exact .inr ⟨fun u ku nru ur => kr ⟨u, ⟨ku, nru⟩, ur⟩, fun u ku nru uw => kw3 ⟨u, ⟨ku, nru⟩, uw⟩, fun u ku nru uw => kw4 ⟨u, ⟨ku, nru⟩, uw⟩⟩

end FFHH
end Seven
#print axioms Seven.not_delivers_one_pair_one_extra
#print axioms Seven.L6_general_M_contradiction
#print axioms Seven.FFHH.clear_Kout_r_w3_w4_generic
#print axioms Seven.FFHH.clear_Kout_r_w3_w4_P1c