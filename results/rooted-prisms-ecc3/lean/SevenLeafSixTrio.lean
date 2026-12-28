import SevenLeafSixBridge
import SevenLeafFive

/-! # Closure of Shape `6A` (`FFHH`: six pairs, five even sites, fill-free, 2 full + 2 half groups)

    Every fill-free board `C` with two full groups `(P₁, h₁, w₁)`, `(P₂, h₂, w₂)` and two half groups
    `(x₃, h₃, w₃)`, `(x₄, h₄, w₄)` against four empty doors `{w₁, w₂, w₃, w₄}` on a 2-connected
    `UpN G r` graph delivers two pebbles to `r`. -/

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

private theorem sites_eq_one_6a (a : V) : sites G (fun v => v = a) = 1 := by
  classical
  unfold sites
  exact (total_congr fun v _ => by by_cases e : v = a <;> simp [e]).trans (total_ite_eq G.nodup (G.complete a) 1)

private theorem two_mul_single_6a (a : V) (v : V) : 2 * single a 1 v = single a 2 v := by
  by_cases h : v = a <;> simp [single, h]

private theorem total_zero_6a (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

private theorem total_ones_6a : total G.verts (fun _ => 1) = G.order := by
  unfold Graph.order
  induction G.verts with
  | nil => rfl
  | cons x xs ih => simp [total, ih]; omega

private theorem half_four_6a {P : Board V} (h4 : mass G P = 4) (hev : ∀ v, P v % 2 = 0) :
    mass G (fun v => P v / 2) = 2 := by
  have h2 : total G.verts (fun v => P v / 2 + P v / 2) = mass G P :=
    total_congr fun v _ => by have := hev v; omega
  rw [total_add] at h2; unfold mass; omega

private theorem split_full_pairs_6a {C P : Board V} {h w : V} (f : FullAt G r C P h w) :
    ∃ a b : V, (∀ v, single a 2 v + single b 2 v ≤ P v) ∧ G.adj a h ∧ G.adj b h := by
  have h2 : mass G (fun v => P v / 2) = 2 := half_four_6a f.four f.even
  obtain ⟨a, b, hle⟩ := two_units h2
  have pa : 1 ≤ P a := by have := hle a; simp [single] at this; omega
  have pb : 1 ≤ P b := by have := hle b; simp [single] at this; omega
  refine ⟨a, b, fun v => ?_, f.near a pa, f.near b pb⟩
  have hv := hle v; have ev := f.even v
  by_cases ea : v = a
  · subst ea
    by_cases eb : v = b
    · subst eb; simp [single] at hv ⊢; omega
    · simp [single, eb] at hv ⊢; omega
  · by_cases eb : v = b
    · subst eb; simp [single, ea] at hv ⊢; omega
    · simp [single, ea, eb] at hv ⊢

private theorem can_of_step {A B : Board V} (h : Step G A B) : Can G A B :=
  ⟨B, reach_step h, fun _ => Nat.le_refl _⟩

private theorem step_eq_hop {B₁ B₂ : Board V} (hst : Step G B₁ B₂) :
    ∃ u v, G.adj u v ∧ 2 ≤ B₁ u ∧ B₂ = hop B₁ u v := by
  obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
  refine ⟨u, v, huv, hu2, funext fun x => ?_⟩
  by_cases xu : x = u
  · subst x; simp [hop]; omega
  · by_cases xv : x = v
    · subst x; simp [hop, xu, hbv]
    · simp [hop, xu, xv, hrest x xu xv]

private theorem total_step_one_list : ∀ (xs : List V) (f g : V → Nat) {u : V},
    xs.Nodup → u ∈ xs → (∀ x, x ∈ xs → x ≠ u → f x = g x) →
    total xs f + g u = total xs g + f u
  | [], _, _, _, _, hu, _ => by cases hu
  | x :: xs, f, g, u, hnd, hu, heq => by
    have ⟨hx_n, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases xu : x = u
    · subst xu
      have hys : total xs f = total xs g :=
        total_congr fun z hz => heq z (List.Mem.tail x hz) (fun e => hx_n (e ▸ hz))
      simp only [total, hys]; omega
    · have hu' : u ∈ xs := by cases hu with | head => exact absurd rfl xu | tail _ h => exact h
      have ih := total_step_one_list xs f g hnd' hu' fun z hz => heq z (List.Mem.tail x hz)
      simp only [total, heq x (List.Mem.head xs) xu]; omega

private theorem total_step_two_list : ∀ (xs : List V) (f g : V → Nat) {u v : V},
    xs.Nodup → u ∈ xs → v ∈ xs → u ≠ v →
    (∀ x, x ∈ xs → x ≠ u → x ≠ v → f x = g x) →
    total xs f + g u + g v = total xs g + f u + f v
  | [], _, _, _, _, _, hu, _, _, _ => by cases hu
  | x :: xs, f, g, u, v, hnd, hu, hv, uv, heq => by
    have ⟨hx_n, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases xu : x = u
    · subst xu
      have hv' : v ∈ xs := by cases hv with | head => exact absurd rfl uv | tail _ h => exact h
      have h1 := total_step_one_list xs f g hnd' hv' fun z hz zv =>
        heq z (List.Mem.tail x hz) (fun e => hx_n (e ▸ hz)) zv
      simp only [total]; omega
    · by_cases xv : x = v
      · subst xv
        have hu' : u ∈ xs := by cases hu with | head => exact absurd rfl uv.symm | tail _ h => exact h
        have h1 := total_step_one_list xs f g hnd' hu' fun z hz zu =>
          heq z (List.Mem.tail x hz) zu (fun e => hx_n (e ▸ hz))
        simp only [total]; omega
      · have hu' : u ∈ xs := by cases hu with | head => exact absurd rfl xu | tail _ h => exact h
        have hv' : v ∈ xs := by cases hv with | head => exact absurd rfl xv | tail _ h => exact h
        have ih := total_step_two_list xs f g hnd' hu' hv' uv fun z hz => heq z (List.Mem.tail x hz)
        simp only [total, heq x (List.Mem.head xs) xu xv]; omega

private theorem total_hop_step (B : Board V) {u v : V} (uv : u ≠ v) (f : V → Nat → Nat) :
    total G.verts (fun x => f x (hop B u v x)) + f u (B u) + f v (B v) =
    total G.verts (fun x => f x (B x)) + f u (B u - 2) + f v (B v + 1) := by
  have h := total_step_two_list G.verts (fun x => f x (hop B u v x)) (fun x => f x (B x))
    G.nodup (G.complete u) (G.complete v) uv fun x _ xu xv => by simp [hop, xu, xv]
  have hu : hop B u v u = B u - 2 := by simp [hop]
  have hv : hop B u v v = B v + 1 := by simp [hop, uv.symm]
  rw [hu, hv] at h; exact h

/-! ## Section 1: `cut_vertex_pair_pass` and `three_distinct_cuts_contradiction` -/

/-- **Cut-vertex pair-passing lemma (`cut_vertex_pair_pass`):**
    Suppose `R` is an odd region with `U` supported on `Q ⊆ R \ {h}` (`h ∈ R`), `Q` exits `R` only at `h`,
    `Q` has NO edge to `c`, `N(R) ⊆ R ∪ {c, w₃, w₄}` (`c, w₃, w₄ ∉ R`), and `onSet R ⊞ U` delivers `2` to `c`
    without delivering `2` to `w₃` or `w₄`. Then `onSet Q ⊞ U ⊞ single h 1` delivers `4` to `h`! -/
theorem cut_vertex_pair_pass {R Q : V → Prop} {U : Board V} {h c w₃ w₄ : V}
    (hsub : ∀ v, Q v → R v ∧ v ≠ h) (hhR : R h)
    (ncR : ¬ R c) (nw3R : ¬ R w₃) (nw4R : ¬ R w₄)
    (hQ_ex : ∀ u v, Q u → G.adj u v → R v → Q v ∨ v = h)
    (hQ_nc : ∀ u, Q u → ¬ G.adj u c)
    (hR_ex : ∀ u v, R u → G.adj u v → ¬ R v → v = c ∨ v = w₃ ∨ v = w₄)
    (hU_supp : ∀ v, 1 ≤ U v → Q v)
    (hdel_c : Delivers G (onSet R ⊞ U) c 2)
    (hno3 : ¬ Delivers G (onSet R ⊞ U) w₃ 2)
    (hno4 : ¬ Delivers G (onSet R ⊞ U) w₄ 2) :
    Can G (onSet Q ⊞ U ⊞ single h 1) (single h 4) := by
  classical
  let R_rest : V → Prop := fun v => R v ∧ ¬ Q v ∧ v ≠ h
  let fphi : V → Nat → Nat := fun x n => if R_rest x then n - 1 else if x = c then n else 0
  let Phi : Board V → Nat := fun B => total G.verts (fun x => fphi x (B x))
  let M : Board V → Board V := fun B x =>
    if Q x then B x else if x = h then B h + 2 * Phi B else 0
  have nh_Q : ¬ Q h := fun qh => (hsub h qh).2 rfl
  have nh_Rr : ¬ R_rest h := fun hr => hr.2.2 rfl
  have nc_Q : ¬ Q c := fun qc => ncR (hsub c qc).1
  have nc_Rr : ¬ R_rest c := fun hr => ncR hr.1
  have ch_ne : c ≠ h := fun e => ncR (e ▸ hhR)
  have hinv : ∀ B, Reach G (onSet R ⊞ U) B →
      Can G (onSet Q ⊞ U ⊞ single h 1) (single h 4) ∨
      ((∀ v, ¬ R v → v ≠ c → v ≠ w₃ → v ≠ w₄ → B v = 0) ∧ B c ≤ 1 ∧
        Can G (onSet Q ⊞ U ⊞ single h 1) (M B)) := by
    intro B hr
    induction hr with
    | refl =>
      right
      have hU_c : U c = 0 := Classical.byContradiction fun hne => ncR (hsub c (hU_supp c (by omega))).1
      have hPhi0 : Phi (onSet R ⊞ U) = 0 := by
        have h0 : total G.verts (fun v => fphi v ((onSet R ⊞ U) v)) = total G.verts (fun _ => 0) :=
          total_congr fun v _ => by
            by_cases hr' : R_rest v
            · have hu0 : U v = 0 := Classical.byContradiction fun hne => hr'.2.1 (hU_supp v (by omega))
              simp [fphi, addBoard, onSet, hr', hr'.1, hu0]
            · by_cases vc : v = c
              · subst v; simp [fphi, addBoard, onSet, hr', ncR, hU_c]
              · simp [fphi, hr', vc]
        exact h0.trans (total_zero_6a G.verts)
      refine ⟨fun v nr nc nw3 nw4 => ?_, by simp [addBoard, onSet, ncR, hU_c], ?_⟩
      · have hu0 : U v = 0 := Classical.byContradiction fun hne => nr (hsub v (hU_supp v (by omega))).1
        simp [addBoard, onSet, nr, hu0]
      · refine (Can.refl _).less fun v => ?_
        by_cases qv : Q v
        · have vh : v ≠ h := (hsub v qv).2
          simp [M, addBoard, onSet, single, qv, vh, (hsub v qv).1]
        · by_cases vh : v = h
          · subst v
            have hu0 : U h = 0 := Classical.byContradiction fun hne => qv (hU_supp h (by omega))
            simp [M, addBoard, onSet, single, qv, hhR, hu0, hPhi0]
          · simp [M, qv, vh]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with hwin | ⟨hsupp, hbc1, hcan⟩
      · exact .inl hwin
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop hst
      have uv_ne : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hbw3 : B₁ w₃ ≤ 1 := Classical.byContradiction fun hn => hno3 ⟨B₁, hr₁, by omega⟩
      have hbw4 : B₁ w₄ ≤ 1 := Classical.byContradiction fun hn => hno4 ⟨B₁, hr₁, by omega⟩
      have huR : R u := by
        apply Classical.byContradiction; intro hnr
        by_cases uc : u = c; · subst u; omega
        by_cases uw3 : u = w₃; · subst u; omega
        by_cases uw4 : u = w₄; · subst u; omega
        have := hsupp u hnr uc uw3 uw4; omega
      have hsupp' : ∀ x, ¬ R x → x ≠ c → x ≠ w₃ → x ≠ w₄ → hop B₁ u v x = 0 := fun x nr nc nw3 nw4 => by
        have hx0 := hsupp x nr nc nw3 nw4
        by_cases xu : x = u
        · subst x; exact absurd huR nr
        · by_cases xv : x = v
          · subst x
            rcases hR_ex u v huR huv nr with e | e | e
            · exact absurd e nc
            · exact absurd e nw3
            · exact absurd e nw4
          · simp [hop, xu, xv, hx0]
      have hst_phi : Phi (hop B₁ u v) + fphi u (B₁ u) + fphi v (B₁ v) =
          Phi B₁ + fphi u (B₁ u - 2) + fphi v (B₁ v + 1) :=
        total_hop_step (G := G) B₁ uv_ne fphi
      have hcan' : Can G (onSet Q ⊞ U ⊞ single h 1) (M (hop B₁ u v)) := by
        by_cases huQ : Q u
        · have hu_nr : ¬ R_rest u := fun hr => hr.2.1 huQ
          have hu_nc : u ≠ c := fun e => nc_Q (e ▸ huQ)
          have hu_nh : u ≠ h := (hsub u huQ).2
          have hfu0 : fphi u (B₁ u) = 0 ∧ fphi u (B₁ u - 2) = 0 := by simp [fphi, hu_nr, hu_nc]
          have hv_cases : Q v ∨ v = h ∨ ¬ R v := by
            by_cases rv : R v
            · rcases hQ_ex u v huQ huv rv with qv | vh
              · exact .inl qv
              · exact .inr (.inl vh)
            · exact .inr (.inr rv)
          rcases hv_cases with hvQ | hvh | hnvR
          · have hv_nr : ¬ R_rest v := fun hr => hr.2.1 hvQ
            have hv_nc : v ≠ c := fun e => nc_Q (e ▸ hvQ)
            have hv_nh : v ≠ h := (hsub v hvQ).2
            have hPhi_eq : Phi (hop B₁ u v) = Phi B₁ := by
              have : fphi v (B₁ v) = 0 ∧ fphi v (B₁ v + 1) = 0 := by simp [fphi, hv_nr, hv_nc]
              omega
            refine (hcan.trans (can_of_step (hop_step huv (by simp [M, huQ]; omega)))).less fun x => ?_
            by_cases xu : x = u; · subst x; simp [M, hop, huQ]
            by_cases xv : x = v; · subst x; simp [M, hop, hvQ, xu]
            by_cases xh : x = h; · subst x; simp [M, hop, nh_Q, hu_nh.symm, hv_nh.symm, hPhi_eq]
            simp [M, hop, xu, xv, xh]
          · subst v
            have hPhi_eq : Phi (hop B₁ u h) = Phi B₁ := by
              have : fphi h (B₁ h) = 0 ∧ fphi h (B₁ h + 1) = 0 := by simp [fphi, nh_Rr, ch_ne.symm]
              omega
            refine (hcan.trans (can_of_step (hop_step huv (by simp [M, huQ]; omega)))).less fun x => ?_
            by_cases xu : x = u; · subst x; simp [M, hop, huQ]
            by_cases xh : x = h; · subst x; simp [M, hop, nh_Q, xu, hPhi_eq]; omega
            simp [M, hop, xu, xh]
          · have hv_nc : v ≠ c := fun e => hQ_nc u huQ (e ▸ huv)
            have hv_nr : ¬ R_rest v := fun hr => hnvR hr.1
            have hv_nh : v ≠ h := fun e => hnvR (e ▸ hhR)
            have hPhi_eq : Phi (hop B₁ u v) = Phi B₁ := by
              have : fphi v (B₁ v) = 0 ∧ fphi v (B₁ v + 1) = 0 := by simp [fphi, hv_nr, hv_nc]
              omega
            refine hcan.less fun x => ?_
            by_cases xu : x = u; · subst x; simp [M, hop, huQ]
            by_cases xv : x = v
            · subst x; have nqv : ¬ Q v := fun q => hnvR (hsub v q).1
              simp [M, nqv, hv_nh]
            by_cases xh : x = h; · subst x; simp [M, hop, nh_Q, hu_nh.symm, hv_nh.symm, hPhi_eq]
            simp [M, hop, xu, xv, xh]
        · by_cases huh : u = h
          · subst u
            have hfu0 : fphi h (B₁ h) = 0 ∧ fphi h (B₁ h - 2) = 0 := by simp [fphi, nh_Rr, ch_ne.symm]
            by_cases hvQ : Q v
            · have hv_nr : ¬ R_rest v := fun hr => hr.2.1 hvQ
              have hv_nc : v ≠ c := fun e => nc_Q (e ▸ hvQ)
              have hPhi_eq : Phi (hop B₁ h v) = Phi B₁ := by
                have : fphi v (B₁ v) = 0 ∧ fphi v (B₁ v + 1) = 0 := by simp [fphi, hv_nr, hv_nc]
                omega
              refine (hcan.trans (can_of_step (hop_step huv (by simp [M, nh_Q]; omega)))).less fun x => ?_
              by_cases xh : x = h; · subst x; simp [M, hop, nh_Q, hPhi_eq]; omega
              by_cases xv : x = v; · subst x; simp [M, hop, hvQ, xh]
              simp [M, hop, xh, xv]
            · have hfv_le : fphi v (B₁ v + 1) ≤ fphi v (B₁ v) + 1 := by
                by_cases hvr : R_rest v
                · simp [fphi, hvr]; omega
                · by_cases hvc : v = c <;> simp [fphi, hvr, hvc, nc_Rr]
              have hPhi_le : Phi (hop B₁ h v) ≤ Phi B₁ + 1 := by omega
              refine hcan.less fun x => ?_
              by_cases xh : x = h; · subst x; simp [M, hop, nh_Q]; omega
              by_cases xv : x = v; · subst x; simp [M, hvQ, xh]
              simp [M, hop, xh, xv]
          · have hu_Rr : R_rest u := ⟨huR, huQ, huh⟩
            have hnvQ : ¬ Q v := fun qv => (hQ_ex v u qv (G.symm huv) huR).elim huQ huh
            have hfu_drop : fphi u (B₁ u - 2) + 1 ≤ fphi u (B₁ u) := by simp [fphi, hu_Rr]; omega
            by_cases hvh : v = h
            · subst v
              have hfv0 : fphi h (B₁ h) = 0 ∧ fphi h (B₁ h + 1) = 0 := by simp [fphi, nh_Rr, ch_ne.symm]
              have hPhi_drop : Phi (hop B₁ u h) + 1 ≤ Phi B₁ := by omega
              refine hcan.less fun x => ?_
              by_cases xu : x = u; · subst x; simp [M, huQ, huh]
              by_cases xh : x = h; · subst x; simp [M, hop, nh_Q, xu]; omega
              simp [M, hop, xu, xh]
            · have hfv_le : fphi v (B₁ v + 1) ≤ fphi v (B₁ v) + 1 := by
                by_cases hvr : R_rest v
                · simp [fphi, hvr]; omega
                · by_cases hvc : v = c <;> simp [fphi, hvr, hvc, nc_Rr]
              have hPhi_le : Phi (hop B₁ u v) ≤ Phi B₁ := by omega
              refine hcan.less fun x => ?_
              by_cases xu : x = u; · subst x; simp [M, huQ, huh]
              by_cases xv : x = v; · subst x; simp [M, hnvQ, hvh]
              by_cases xh : x = h; · subst x; simp [M, hop, nh_Q, Ne.symm huh, Ne.symm hvh]; omega
              simp [M, hop, xu, xv, xh]
      by_cases hbc2 : 2 ≤ hop B₁ u v c
      · left
        have hPhi2 : 2 ≤ Phi (hop B₁ u v) := by
          have hle := le_total_of_mem (f := fun x => fphi x (hop B₁ u v x)) (G.complete c)
          have hfc : fphi c (hop B₁ u v c) = hop B₁ u v c := by simp [fphi, nc_Rr]
          rw [hfc] at hle; dsimp only [Phi]; omega
        exact hcan'.less fun x => by
          by_cases xh : x = h
          · subst x; simp [M, single, nh_Q]; omega
          · simp [single, xh]
      · exact .inr ⟨hsupp', by omega, hcan'⟩
  obtain ⟨B, hr, hbc⟩ := hdel_c
  rcases hinv B hr with hwin | ⟨_, hbc1, _⟩
  · exact hwin
  · omega

/-- **Three-distinct-cuts universal contradiction (`three_distinct_cuts_contradiction`):**
    On an `UpN G r` graph with 4 doors `{w₁, w₂, w₃, w₄}`, suppose `O := V \ {r, w₁..w₄}`
    contains pairwise disjoint `K₁, K₂, R` and pairwise distinct cut vertices `y₁, y₂, c ∈ O \ (K₁ ∪ K₂ ∪ R)`
    such that `K₁` exits `O` only at `y₁`, `K₂` exits `O` only at `y₂` and misses `w₃, w₄`, `R` exits `O` only at `c`
    and misses `w₁, w₂`, and `K_mid` misses `r, w₁, w₂, w₃, w₄` (except possibly `c ~ w₃`).
    If `K₂ ⊞ P₂ ⊞ single y₂ 1` (`mass P₂ = 4`, even) fails `w₁, w₂ (2)`, and `R ⊞ P₃ ⊞ single c 1` (`mass P₃ = 4`, even)
    fails `w₃, w₄ (2)`, then `False`! -/
theorem three_distinct_cuts_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ y₁ y₂ c : V} {K₁ K₂ R : V → Prop} {P₂ P₃ : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r)
    (dy12 : y₁ ≠ y₂) (dy1c : y₁ ≠ c) (dy2c : y₂ ≠ c)
    (hsub1 : ∀ v, K₁ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub2 : ∀ v, K₂ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsubR : ∀ v, R v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hy1 : y₁ ≠ r ∧ y₁ ≠ w₁ ∧ y₁ ≠ w₂ ∧ y₁ ≠ w₃ ∧ y₁ ≠ w₄ ∧ ¬ K₁ y₁ ∧ ¬ K₂ y₁ ∧ ¬ R y₁)
    (hy2 : y₂ ≠ r ∧ y₂ ≠ w₁ ∧ y₂ ≠ w₂ ∧ y₂ ≠ w₃ ∧ y₂ ≠ w₄ ∧ ¬ K₁ y₂ ∧ ¬ K₂ y₂ ∧ ¬ R y₂)
    (hc : c ≠ r ∧ c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ w₃ ∧ c ≠ w₄ ∧ ¬ K₁ c ∧ ¬ K₂ c ∧ ¬ R c)
    (disj12 : ∀ v, K₁ v → ¬ K₂ v) (disj1R : ∀ v, K₁ v → ¬ R v) (disj2R : ∀ v, K₂ v → ¬ R v)
    (ex1 : ∀ u v, K₁ u → G.adj u v → K₁ v ∨ v = y₁ ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄)
    (ex2 : ∀ u v, K₂ u → G.adj u v → K₂ v ∨ v = y₂ ∨ v = w₁ ∨ v = w₂)
    (exR : ∀ u v, R u → G.adj u v → R v ∨ v = c ∨ v = w₃ ∨ v = w₄)
    (exMid : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ → ¬ K₁ u → ¬ K₂ u → ¬ R u → G.adj u v →
      (v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄) ∨ (u = c ∧ v = w₃))
    (hP2_supp : ∀ v, 1 ≤ P₂ v → K₂ v) (hP2_four : mass G P₂ = 4) (hP2_ev : ∀ v, P₂ v % 2 = 0)
    (hP3_supp : ∀ v, 1 ≤ P₃ v → R v) (hP3_four : mass G P₃ = 4) (hP3_ev : ∀ v, P₃ v % 2 = 0)
    (hno2_1 : ¬ Delivers G (onSet K₂ ⊞ P₂ ⊞ single y₂ 1) w₁ 2)
    (hno2_2 : ¬ Delivers G (onSet K₂ ⊞ P₂ ⊞ single y₂ 1) w₂ 2)
    (hno3_3 : ¬ Delivers G (onSet R ⊞ P₃ ⊞ single c 1) w₃ 2)
    (hno3_4 : ¬ Delivers G (onSet R ⊞ P₃ ⊞ single c 1) w₄ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = y₁ ∨ v = y₂ ∨ v = c
  let Mid : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ K₁ v ∧ ¬ K₂ v ∧ ¬ R v ∧ v ≠ y₁ ∧ v ≠ y₂ ∧ v ≠ c
  let O_all : V → Prop := fun v => v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄
  let L : Board V := fun v => (if Zero v then 0 else 1) + P₂ v + P₃ v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 8 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = y₁ then 1 else 0) + (if v = y₂ then 1 else 0) + (if v = c then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hy1.1.symm, hy2.1.symm, hc.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hy1.2.1.symm, hy2.2.1.symm, hc.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hy1.2.2.1.symm, hy2.2.2.1.symm, hc.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hy1.2.2.2.1.symm, hy2.2.2.2.1.symm, hc.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hy1.2.2.2.2.1.symm, hy2.2.2.2.2.1.symm, hc.2.2.2.2.1.symm]
          by_cases e5 : v = y₁; · subst v; simp [Zero, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2.1, dy12, dy1c]
          by_cases e6 : v = y₂; · subst v; simp [Zero, hy2.1, hy2.2.1, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2.1, dy12.symm, dy2c]
          by_cases e7 : v = c; · subst v; simp [Zero, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, dy1c.symm, dy2c.symm]
          simp [Zero, e0, e1, e2, e3, e4, e5, e6, e7]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6a
    unfold mass at hP2_four hP3_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + P₂ v + P₃ v) = G.order
    rw [total_add, total_add]; omega
  have hsol : Solves G L r := up L (by omega)
  let fk2 : V → Nat → Nat := fun x n => if K₂ x then n / 2 else 0
  let fR : V → Nat → Nat := fun x n => if R x then n / 2 else 0
  let fMid : V → Nat → Nat := fun x n => if Mid x then n - 1 else 0
  let fO : V → Nat → Nat := fun x n => if O_all x then n / 2 else 0
  let S2 : Board V → Nat := fun B => total G.verts (fun x => fk2 x (B x))
  let S3 : Board V → Nat := fun B => total G.verts (fun x => fR x (B x))
  let Em : Board V → Nat := fun B => total G.verts (fun x => fMid x (B x))
  let e1 : Board V → Nat := fun B => total G.verts (fun v => if K₁ v then B v - 1 else 0) + B y₁
  let e2 : Board V → Nat := fun B => S2 B + B y₂
  let e3 : Board V → Nat := fun B => S3 B + B c
  let Wsum : Board V → Nat := fun B => B w₁ + B w₂ + B w₃ + B w₄
  let Kall : Board V → Nat := fun B => 2 * e1 B + e2 B + e3 B + 2 * Em B + Wsum B
  let Pone : Board V → Nat := fun B => total G.verts (fun x => fO x (B x)) + Wsum B
  let M2 : Board V → Board V := fun B v =>
    if K₂ v ∨ v = w₁ ∨ v = w₂ then B v else if v = y₂ then B y₂ + (e3 B / 2 + Em B) else 0
  let M3 : Board V → Board V := fun B v =>
    if R v ∨ v = w₃ ∨ v = w₄ then B v else if v = c then B c + (e2 B / 2 + Em B) else 0
  -- Helper: no vertex in `O_all` is adjacent to `r`!
  have hO_nr : ∀ u, O_all u → ¬ G.adj u r := fun u huO hur => by
    by_cases k1 : K₁ u
    · rcases ex1 u r k1 hur with h | h | h | h | h | h
      · exact (hsub1 r h).1 rfl
      · exact hy1.1 h.symm
      · exact wr₁ h.symm
      · exact wr₂ h.symm
      · exact wr₃ h.symm
      · exact wr₄ h.symm
    by_cases k2 : K₂ u
    · rcases ex2 u r k2 hur with h | h | h | h
      · exact (hsub2 r h).1 rfl
      · exact hy2.1 h.symm
      · exact wr₁ h.symm
      · exact wr₂ h.symm
    by_cases kr : R u
    · rcases exR u r kr hur with h | h | h | h
      · exact (hsubR r h).1 rfl
      · exact hc.1 h.symm
      · exact wr₃ h.symm
      · exact wr₄ h.symm
    rcases exMid u r huO.1 huO.2.1 huO.2.2.1 huO.2.2.2.1 huO.2.2.2.2 k1 k2 kr hur with h | ⟨_, h⟩
    · exact h.1 rfl
    · exact wr₃ h.symm
  -- Helper for `Wsum (hop B u v)` when `O_all u`:
  have hW_hop : ∀ (B : Board V) {u v : V}, u ≠ v → O_all u →
      Wsum (hop B u v) = Wsum B + if v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ then 1 else 0 := fun B {u v} uv huO => by
    dsimp only [Wsum]
    have hu1 := Ne.symm huO.2.1; have hu2' := Ne.symm huO.2.2.1
    have hu3 := Ne.symm huO.2.2.2.1; have hu4 := Ne.symm huO.2.2.2.2
    have h1 : hop B u v w₁ = B w₁ + if v = w₁ then 1 else 0 := by by_cases e : v = w₁ <;> simp [hop, hu1, e, Ne.symm]
    have h2 : hop B u v w₂ = B w₂ + if v = w₂ then 1 else 0 := by by_cases e : v = w₂ <;> simp [hop, hu2', e, Ne.symm]
    have h3 : hop B u v w₃ = B w₃ + if v = w₃ then 1 else 0 := by by_cases e : v = w₃ <;> simp [hop, hu3, e, Ne.symm]
    have h4 : hop B u v w₄ = B w₄ + if v = w₄ then 1 else 0 := by by_cases e : v = w₄ <;> simp [hop, hu4, e, Ne.symm]
    rw [h1, h2, h3, h4]
    by_cases e1' : v = w₁; · subst v; simp [dw₁₂, dw₁₃, dw₁₄]; omega
    by_cases e2' : v = w₂; · subst v; simp [dw₁₂.symm, dw₂₃, dw₂₄]; omega
    by_cases e3' : v = w₃; · subst v; simp [dw₁₃.symm, dw₂₃.symm, dw₃₄]; omega
    by_cases e4' : v = w₄; · subst v; simp [dw₁₄.symm, dw₂₄.symm, dw₃₄.symm]; omega
    simp [e1', e2', e3', e4']
  -- Once `Pone B ≤ 1 ∧ B r = 0`, `B r` stays `0` forever!
  have hpone_inv : ∀ B B', Reach G B B' → Pone B ≤ 1 → B r = 0 → Pone B' ≤ 1 ∧ B' r = 0 := by
    intro B B' hr hp1 hbr0
    induction hr with
    | refl => exact ⟨hp1, hbr0⟩
    | @tail A₁ A₂ _ hst ih =>
      rcases ih with ⟨hp, hr0⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop hst
      have uv_ne : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have huO : O_all u := ⟨fun e => by subst u; omega,
        fun e => by subst u; dsimp only [Pone, Wsum] at hp; omega,
        fun e => by subst u; dsimp only [Pone, Wsum] at hp; omega,
        fun e => by subst u; dsimp only [Pone, Wsum] at hp; omega,
        fun e => by subst u; dsimp only [Pone, Wsum] at hp; omega⟩
      have hv_nr : v ≠ r := fun e => hO_nr u huO (e ▸ huv)
      have hst_o := total_hop_step (G := G) A₁ uv_ne fO
      have hW := hW_hop A₁ uv_ne huO
      refine ⟨?_, by simp [hop, Ne.symm hv_nr, Ne.symm huO.1, hr0]⟩
      dsimp only [Pone] at hp ⊢
      have hfu : fO u (A₁ u - 2) + 1 ≤ fO u (A₁ u) := by simp [fO, huO]; omega
      by_cases hvO : O_all v
      · have hfv : fO v (A₁ v + 1) ≤ fO v (A₁ v) + 1 := by simp [fO, hvO]; omega
        have hnw : ¬ (v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) := fun h => by
          rcases h with e | e | e | e
          · exact hvO.2.1 e
          · exact hvO.2.2.1 e
          · exact hvO.2.2.2.1 e
          · exact hvO.2.2.2.2 e
        simp only [if_neg hnw] at hW; omega
      · have hfv : fO v (A₁ v) = 0 ∧ fO v (A₁ v + 1) = 0 := by simp [fO, hvO]
        split at hW <;> omega
  -- Clean atomic step bounds for `e2`, `e3`, `Em`!
  have he2_step : ∀ (B : Board V) {u v : V}, u ≠ v → 2 ≤ B u →
      e2 (hop B u v) + (if K₂ u then 1 else if u = y₂ then 2 else 0) ≤
        e2 B + (if K₂ v ∨ v = y₂ then 1 else 0) := fun B {u v} uv hu2 => by
    have hst := total_hop_step (G := G) B uv fk2
    have hby : hop B u v y₂ + (if u = y₂ then 2 else 0) = B y₂ + (if v = y₂ then 1 else 0) := by
      by_cases e1' : u = y₂; · subst u; simp [hop, uv.symm]; omega
      by_cases e2' : v = y₂; · subst v; simp [hop, e1', Ne.symm e1']
      simp [hop, e1', Ne.symm e1', e2', Ne.symm e2']
    have hfu : fk2 u (B u - 2) + (if K₂ u then 1 else 0) ≤ fk2 u (B u) := by
      by_cases h : K₂ u <;> simp [fk2, h] <;> omega
    have hfv : fk2 v (B v + 1) ≤ fk2 v (B v) + (if K₂ v then 1 else 0) := by
      by_cases h : K₂ v <;> simp [fk2, h] <;> omega
    have nd : ¬ (K₂ u ∧ u = y₂) := fun h => hy2.2.2.2.2.2.2.1 (h.2 ▸ h.1)
    have ndv : ¬ (K₂ v ∧ v = y₂) := fun h => hy2.2.2.2.2.2.2.1 (h.2 ▸ h.1)
    have h1 : (if K₂ u then 1 else if u = y₂ then 2 else 0) = (if K₂ u then 1 else 0) + (if u = y₂ then 2 else 0) := by
      by_cases a : K₂ u <;> by_cases b : u = y₂
      · exact absurd ⟨a, b⟩ nd
      · simp only [if_pos a, if_neg b]
      · simp only [if_neg a, if_pos b]
      · simp only [if_neg a, if_neg b]
    have h2 : (if K₂ v ∨ v = y₂ then 1 else 0) = (if K₂ v then 1 else 0) + (if v = y₂ then 1 else 0) := by
      by_cases a : K₂ v <;> by_cases b : v = y₂
      · exact absurd ⟨a, b⟩ ndv
      · simp only [if_pos (Or.inl a), if_pos a, if_neg b]
      · simp only [if_pos (Or.inr b), if_neg a, if_pos b]
      · simp only [if_neg (not_or.2 ⟨a, b⟩), if_neg a, if_neg b]
    dsimp only [e2, S2]; rw [h1, h2]; omega
  have he3_step : ∀ (B : Board V) {u v : V}, u ≠ v → 2 ≤ B u →
      e3 (hop B u v) + (if R u then 1 else if u = c then 2 else 0) ≤
        e3 B + (if R v ∨ v = c then 1 else 0) := fun B {u v} uv hu2 => by
    have hst := total_hop_step (G := G) B uv fR
    have hbc : hop B u v c + (if u = c then 2 else 0) = B c + (if v = c then 1 else 0) := by
      by_cases e1' : u = c; · subst u; simp [hop, uv.symm]; omega
      by_cases e2' : v = c; · subst v; simp [hop, e1', Ne.symm e1']
      simp [hop, e1', Ne.symm e1', e2', Ne.symm e2']
    have hfu : fR u (B u - 2) + (if R u then 1 else 0) ≤ fR u (B u) := by
      by_cases h : R u <;> simp [fR, h] <;> omega
    have hfv : fR v (B v + 1) ≤ fR v (B v) + (if R v then 1 else 0) := by
      by_cases h : R v <;> simp [fR, h] <;> omega
    have nd : ¬ (R u ∧ u = c) := fun h => hc.2.2.2.2.2.2.2 (h.2 ▸ h.1)
    have ndv : ¬ (R v ∧ v = c) := fun h => hc.2.2.2.2.2.2.2 (h.2 ▸ h.1)
    have h1 : (if R u then 1 else if u = c then 2 else 0) = (if R u then 1 else 0) + (if u = c then 2 else 0) := by
      by_cases a : R u <;> by_cases b : u = c
      · exact absurd ⟨a, b⟩ nd
      · simp only [if_pos a, if_neg b]
      · simp only [if_neg a, if_pos b]
      · simp only [if_neg a, if_neg b]
    have h2 : (if R v ∨ v = c then 1 else 0) = (if R v then 1 else 0) + (if v = c then 1 else 0) := by
      by_cases a : R v <;> by_cases b : v = c
      · exact absurd ⟨a, b⟩ ndv
      · simp only [if_pos (Or.inl a), if_pos a, if_neg b]
      · simp only [if_pos (Or.inr b), if_neg a, if_pos b]
      · simp only [if_neg (not_or.2 ⟨a, b⟩), if_neg a, if_neg b]
    dsimp only [e3, S3]; rw [h1, h2]; omega
  have hEm_step : ∀ (B : Board V) {u v : V}, u ≠ v → 2 ≤ B u →
      Em (hop B u v) + (if Mid u then 1 else 0) ≤ Em B + (if Mid v then 1 else 0) := fun B {u v} uv hu2 => by
    have hst := total_hop_step (G := G) B uv fMid
    have hfu : fMid u (B u - 2) + (if Mid u then 1 else 0) ≤ fMid u (B u) := by
      by_cases h : Mid u <;> simp [fMid, h] <;> omega
    have hfv : fMid v (B v + 1) ≤ fMid v (B v) + (if Mid v then 1 else 0) := by
      by_cases h : Mid v <;> simp [fMid, h] <;> omega
    dsimp only [Em]; omega
  -- Main invariant along `Reach G L B`!
  have hinv : ∀ B, Reach G L B →
      (Pone B ≤ 1 ∧ B r = 0) ∨
      (Kall B ≤ 4 ∧ B r = 0 ∧ (∀ v, K₁ v → B v ≤ 1) ∧ B y₁ ≤ 2 ∧
        Can G (onSet K₂ ⊞ P₂ ⊞ single y₂ 1) (M2 B) ∧
        Can G (onSet R ⊞ P₃ ⊞ single c 1) (M3 B)) := by
    intro B hr
    induction hr with
    | refl =>
      right
      have hP2_0 : ∀ v, ¬ K₂ v → P₂ v = 0 := fun v nk => Classical.byContradiction fun h => nk (hP2_supp v (by omega))
      have hP3_0 : ∀ v, ¬ R v → P₃ v = 0 := fun v nk => Classical.byContradiction fun h => nk (hP3_supp v (by omega))
      have hLz : ∀ v, Zero v → L v = 0 := fun v z => by
        have nk2 : ¬ K₂ v := fun k => by
          rcases z with e | e | e | e | e | e | e | e <;> subst v
          · exact (hsub2 r k).1 rfl
          · exact (hsub2 w₁ k).2.1 rfl
          · exact (hsub2 w₂ k).2.2.1 rfl
          · exact (hsub2 w₃ k).2.2.2.1 rfl
          · exact (hsub2 w₄ k).2.2.2.2 rfl
          · exact hy1.2.2.2.2.2.2.1 k
          · exact hy2.2.2.2.2.2.2.1 k
          · exact hc.2.2.2.2.2.2.1 k
        have nR : ¬ R v := fun k => by
          rcases z with e | e | e | e | e | e | e | e <;> subst v
          · exact (hsubR r k).1 rfl
          · exact (hsubR w₁ k).2.1 rfl
          · exact (hsubR w₂ k).2.2.1 rfl
          · exact (hsubR w₃ k).2.2.2.1 rfl
          · exact (hsubR w₄ k).2.2.2.2 rfl
          · exact hy1.2.2.2.2.2.2.2 k
          · exact hy2.2.2.2.2.2.2.2 k
          · exact hc.2.2.2.2.2.2.2 k
        simp [L, z, hP2_0 v nk2, hP3_0 v nR]
      have he1_0 : e1 L = 0 := by
        have h0 : total G.verts (fun v => if K₁ v then L v - 1 else 0) = total G.verts (fun _ => 0) :=
          total_congr fun v _ => by
            by_cases k1 : K₁ v
            · simp [L, k1, hP2_0 v (disj12 v k1), hP3_0 v (disj1R v k1)]; split <;> omega
            · simp [k1]
        dsimp only [e1]; rw [h0, total_zero_6a, hLz y₁ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))]
      have he2_2 : e2 L = 2 := by
        have h2 : S2 L = total G.verts (fun v => P₂ v / 2) :=
          total_congr fun v _ => by
            by_cases k2 : K₂ v
            · have nz : ¬ Zero v := fun z => by
                rcases z with e | e | e | e | e | e | e | e <;> subst v
                · exact (hsub2 r k2).1 rfl
                · exact (hsub2 w₁ k2).2.1 rfl
                · exact (hsub2 w₂ k2).2.2.1 rfl
                · exact (hsub2 w₃ k2).2.2.2.1 rfl
                · exact (hsub2 w₄ k2).2.2.2.2 rfl
                · exact hy1.2.2.2.2.2.2.1 k2
                · exact hy2.2.2.2.2.2.2.1 k2
                · exact hc.2.2.2.2.2.2.1 k2
              have ev := hP2_ev v
              simp only [fk2, L, if_pos k2, if_neg nz, hP3_0 v (disj2R v k2), Nat.add_zero]; omega
            · simp [fk2, k2, hP2_0 v k2]
        dsimp only [e2]; rw [h2, hLz y₂ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
        exact half_four_6a hP2_four hP2_ev
      have he3_2 : e3 L = 2 := by
        have h2 : S3 L = total G.verts (fun v => P₃ v / 2) :=
          total_congr fun v _ => by
            by_cases kr : R v
            · have nz : ¬ Zero v := fun z => by
                rcases z with e | e | e | e | e | e | e | e <;> subst v
                · exact (hsubR r kr).1 rfl
                · exact (hsubR w₁ kr).2.1 rfl
                · exact (hsubR w₂ kr).2.2.1 rfl
                · exact (hsubR w₃ kr).2.2.2.1 rfl
                · exact (hsubR w₄ kr).2.2.2.2 rfl
                · exact hy1.2.2.2.2.2.2.2 kr
                · exact hy2.2.2.2.2.2.2.2 kr
                · exact hc.2.2.2.2.2.2.2 kr
              have ev := hP3_ev v
              simp only [fR, L, if_pos kr, if_neg nz, hP2_0 v (fun k2 => disj2R v k2 kr)]; omega
            · simp [fR, kr, hP3_0 v kr]
        dsimp only [e3]; rw [h2, hLz c (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))]
        exact half_four_6a hP3_four hP3_ev
      have hEm_0 : Em L = 0 := by
        have h0 : Em L = total G.verts (fun _ => 0) :=
          total_congr fun v _ => by
            by_cases m : Mid v
            · simp [fMid, L, m, hP2_0 v m.2.2.2.2.2.2.1, hP3_0 v m.2.2.2.2.2.2.2.1]; split <;> omega
            · simp [fMid, m]
        rw [h0, total_zero_6a]
      have hW0 : Wsum L = 0 := by
        dsimp only [Wsum]
        rw [hLz w₁ (.inr (.inl rfl)), hLz w₂ (.inr (.inr (.inl rfl))),
          hLz w₃ (.inr (.inr (.inr (.inl rfl)))), hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))]
      refine ⟨by dsimp only [Kall]; omega, hLz r (.inl rfl), fun v k1 => ?_,
        by rw [hLz y₁ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))]; omega, ?_, ?_⟩
      · simp [L, hP2_0 v (disj12 v k1), hP3_0 v (disj1R v k1)]; split <;> omega
      · refine (Can.refl _).less fun v => ?_
        by_cases h : K₂ v ∨ v = w₁ ∨ v = w₂
        · simp only [M2, if_pos h]
          rcases h with k2 | e | e
          · simp [L, addBoard, onSet, k2, hP3_0 v (disj2R v k2)]; split <;> omega
          · subst v; rw [hLz w₁ (.inr (.inl rfl))]; exact Nat.zero_le _
          · subst v; rw [hLz w₂ (.inr (.inr (.inl rfl)))]; exact Nat.zero_le _
        · by_cases vy : v = y₂
          · subst v; simp only [M2, if_neg h, if_true, addBoard, single, he3_2, hEm_0]
            rw [hLz y₂ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; omega
          · simp [M2, h, vy]
      · refine (Can.refl _).less fun v => ?_
        by_cases h : R v ∨ v = w₃ ∨ v = w₄
        · simp only [M3, if_pos h]
          rcases h with kr | e | e
          · simp [L, addBoard, onSet, kr, hP2_0 v (fun k2 => disj2R v k2 kr)]; split <;> omega
          · subst v; rw [hLz w₃ (.inr (.inr (.inr (.inl rfl))))]; omega
          · subst v; rw [hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))]; exact Nat.zero_le _
        · by_cases vc : v = c
          · subst v; simp only [M3, if_neg h, if_true, addBoard, single, he2_2, hEm_0]
            rw [hLz c (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))]; omega
          · simp [M3, h, vc]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hp1, hbr0⟩ | ⟨hKall, hbr0, hK1le, hy1le, hM2, hM3⟩
      · exact .inl (hpone_inv B₁ B₂ (reach_step hst) hp1 hbr0)
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop hst
      have uv_ne : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hbw1 : B₁ w₁ ≤ 1 := Classical.byContradiction fun h => hno2_1 (Can.deliver.1 (hM2.less fun x => by
        by_cases e : x = w₁; · subst x; simp [M2, single]; omega
        · simp [single, e]))
      have hbw2 : B₁ w₂ ≤ 1 := Classical.byContradiction fun h => hno2_2 (Can.deliver.1 (hM2.less fun x => by
        by_cases e : x = w₂; · subst x; simp [M2, single]; omega
        · simp [single, e]))
      have hbw3 : B₁ w₃ ≤ 1 := Classical.byContradiction fun h => hno3_3 (Can.deliver.1 (hM3.less fun x => by
        by_cases e : x = w₃; · subst x; simp [M3, single]; omega
        · simp [single, e]))
      have hbw4 : B₁ w₄ ≤ 1 := Classical.byContradiction fun h => hno3_4 (Can.deliver.1 (hM3.less fun x => by
        by_cases e : x = w₄; · subst x; simp [M3, single]; omega
        · simp [single, e]))
      have huO : O_all u := ⟨fun e => by subst u; omega, fun e => by subst u; omega,
        fun e => by subst u; omega, fun e => by subst u; omega, fun e => by subst u; omega⟩
      have hu_nK1 : ¬ K₁ u := fun k1 => by have := hK1le u k1; omega
      have hv_nr : v ≠ r := fun e => hO_nr u huO (e ▸ huv)
      have hbr0' : hop B₁ u v r = 0 := by simp [hop, Ne.symm hv_nr, Ne.symm huO.1, hbr0]
      -- Special case `u = y₁`: `Kall ≤ 4` forces `e2 = e3 = Em = Wsum = 0`, hence `Pone B₁ ≤ 1`!
      by_cases huy1 : u = y₁
      · left
        subst u
        have he1_ge2 : 2 ≤ e1 B₁ := by dsimp only [e1]; omega
        have he2_0 : e2 B₁ = 0 := by dsimp only [Kall] at hKall; omega
        have he3_0 : e3 B₁ = 0 := by dsimp only [Kall] at hKall; omega
        have hEm_0 : Em B₁ = 0 := by dsimp only [Kall] at hKall; omega
        have hW_0 : Wsum B₁ = 0 := by dsimp only [Kall] at hKall; omega
        have hPone1 : Pone B₁ ≤ 1 := by
          have hsum : total G.verts (fun x => fO x (B₁ x)) = 1 := by
            have heq : total G.verts (fun x => fO x (B₁ x)) = total G.verts (fun x => if x = y₁ then 1 else 0) :=
              total_congr fun x _ => by
                by_cases xy : x = y₁
                · subst x; have o : O_all y₁ := ⟨hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2.1⟩
                  simp [fO, o]; omega
                · by_cases ox : O_all x
                  · simp only [fO, if_pos ox, if_neg xy]
                    by_cases k1 : K₁ x; · have := hK1le x k1; omega
                    by_cases k2 : K₂ x
                    · have hle := le_total_of_mem (f := fun z => fk2 z (B₁ z)) (G.complete x)
                      have hfx : fk2 x (B₁ x) = B₁ x / 2 := by simp [fk2, k2]
                      rw [hfx] at hle; dsimp only [e2, S2] at he2_0; omega
                    by_cases kr : R x
                    · have hle := le_total_of_mem (f := fun z => fR z (B₁ z)) (G.complete x)
                      have hfx : fR x (B₁ x) = B₁ x / 2 := by simp [fR, kr]
                      rw [hfx] at hle; dsimp only [e3, S3] at he3_0; omega
                    by_cases xy2 : x = y₂; · subst x; dsimp only [e2] at he2_0; omega
                    by_cases xc : x = c; · subst x; dsimp only [e3] at he3_0; omega
                    have hm : Mid x := ⟨ox.1, ox.2.1, ox.2.2.1, ox.2.2.2.1, ox.2.2.2.2, k1, k2, kr, xy, xy2, xc⟩
                    have hle := le_total_of_mem (f := fun z => fMid z (B₁ z)) (G.complete x)
                    have hfx : fMid x (B₁ x) = B₁ x - 1 := by simp [fMid, hm]
                    rw [hfx] at hle; dsimp only [Em] at hEm_0; omega
                  · simp [fO, ox, xy]
            rw [heq, total_ite_eq G.nodup (G.complete y₁) 1]
          dsimp only [Pone]; omega
        exact hpone_inv B₁ (hop B₁ y₁ v) (reach_step (hop_step huv hu2)) hPone1 hbr0
      -- Now `u ≠ y₁` and `¬ K₁ u`, hence `v ∉ K₁`!
      have hv_nK1 : ¬ K₁ v := fun k1v => by
        rcases ex1 v u k1v (G.symm huv) with h | h | h | h | h | h
        · exact hu_nK1 h
        · exact huy1 h
        · exact huO.2.1 h
        · exact huO.2.2.1 h
        · exact huO.2.2.2.1 h
        · exact huO.2.2.2.2 h
      have hK1le' : ∀ x, K₁ x → hop B₁ u v x ≤ 1 := fun x k1x => by
        have xu : x ≠ u := fun e => hu_nK1 (e ▸ k1x)
        have xv : x ≠ v := fun e => hv_nK1 (e ▸ k1x)
        simp [hop, xu, xv]; exact hK1le x k1x
      have hde1 : e1 (hop B₁ u v) = e1 B₁ + if v = y₁ then 1 else 0 := by
        have hst_e1 : total G.verts (fun x => if K₁ x then hop B₁ u v x - 1 else 0) =
            total G.verts (fun x => if K₁ x then B₁ x - 1 else 0) :=
          total_congr fun x _ => by
            by_cases k1 : K₁ x
            · have xu : x ≠ u := fun e => hu_nK1 (e ▸ k1)
              have xv : x ≠ v := fun e => hv_nK1 (e ▸ k1)
              simp [k1, hop, xu, xv]
            · simp [k1]
        dsimp only [e1]; rw [hst_e1]
        by_cases e : v = y₁
        · subst v; simp [hop, huy1, Ne.symm huy1]; omega
        · simp [hop, huy1, Ne.symm huy1, e, Ne.symm e]
      have hde2 := he2_step B₁ uv_ne hu2
      have hde3 := he3_step B₁ uv_ne hu2
      have hdEm := hEm_step B₁ uv_ne hu2
      have hW := hW_hop B₁ uv_ne huO
      -- Classify `v`: at most ONE of `{y₁}, K₂ ∪ {y₂}, R ∪ {c}, Mid, {w₁..w₄}` holds!
      have hv_part : 2 * (if v = y₁ then 1 else 0) + (if K₂ v ∨ v = y₂ then 1 else 0) +
          (if R v ∨ v = c then 1 else 0) + 2 * (if Mid v then 1 else 0) +
          (if v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ then 1 else 0) ≤
          (if K₂ u then 1 else if R u then 1 else 2) := by
        by_cases huK2 : K₂ u
        · rcases ex2 u v huK2 huv with hvK2 | e | e | e
          · have n1 : v ≠ y₁ := fun e => hy1.2.2.2.2.2.2.1 (e ▸ hvK2)
            have n3 : ¬ (R v ∨ v = c) := fun h => h.elim (disj2R v hvK2) (fun e => hc.2.2.2.2.2.2.1 (e ▸ hvK2))
            have n4 : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 hvK2
            have n5 : ¬ (v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) := fun h => by
              rcases h with h' | h' | h' | h' <;> subst v
              · exact (hsub2 _ hvK2).2.1 rfl
              · exact (hsub2 _ hvK2).2.2.1 rfl
              · exact (hsub2 _ hvK2).2.2.2.1 rfl
              · exact (hsub2 _ hvK2).2.2.2.2 rfl
            simp [huK2, hvK2, n1, n3, n4, n5]
          · subst v
            have n3 : ¬ (R y₂ ∨ y₂ = c) := fun h => h.elim hy2.2.2.2.2.2.2.2 dy2c
            have n4 : ¬ Mid y₂ := fun m => m.2.2.2.2.2.2.2.2.2.1 rfl
            have n5 : ¬ (y₂ = w₁ ∨ y₂ = w₂ ∨ y₂ = w₃ ∨ y₂ = w₄) := fun h => by
              rcases h with e' | e' | e' | e'
              · exact hy2.2.1 e'
              · exact hy2.2.2.1 e'
              · exact hy2.2.2.2.1 e'
              · exact hy2.2.2.2.2.1 e'
            simp [huK2, dy12.symm, n3, n4, n5]
          · subst v
            have n2 : ¬ (K₂ w₁ ∨ w₁ = y₂) := fun h => h.elim (fun k => (hsub2 _ k).2.1 rfl) hy2.2.1.symm
            have n3 : ¬ (R w₁ ∨ w₁ = c) := fun h => h.elim (fun k => (hsubR _ k).2.1 rfl) hc.2.1.symm
            have n4 : ¬ Mid w₁ := fun m => m.2.1 rfl
            simp [huK2, hy1.2.1.symm, n2, n3, n4]
          · subst v
            have n2 : ¬ (K₂ w₂ ∨ w₂ = y₂) := fun h => h.elim (fun k => (hsub2 _ k).2.2.1 rfl) hy2.2.2.1.symm
            have n3 : ¬ (R w₂ ∨ w₂ = c) := fun h => h.elim (fun k => (hsubR _ k).2.2.1 rfl) hc.2.2.1.symm
            have n4 : ¬ Mid w₂ := fun m => m.2.2.1 rfl
            simp [huK2, hy1.2.2.1.symm, n2, n3, n4]
        by_cases huR : R u
        · rcases exR u v huR huv with hvR | e | e | e
          · have n1 : v ≠ y₁ := fun e => hy1.2.2.2.2.2.2.2 (e ▸ hvR)
            have n2 : ¬ (K₂ v ∨ v = y₂) := fun h => h.elim (fun k => disj2R v k hvR) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ hvR))
            have n4 : ¬ Mid v := fun m => m.2.2.2.2.2.2.2.1 hvR
            have n5 : ¬ (v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) := fun h => by
              rcases h with h' | h' | h' | h' <;> subst v
              · exact (hsubR _ hvR).2.1 rfl
              · exact (hsubR _ hvR).2.2.1 rfl
              · exact (hsubR _ hvR).2.2.2.1 rfl
              · exact (hsubR _ hvR).2.2.2.2 rfl
            simp [huK2, huR, hvR, n1, n2, n4, n5]
          · subst v
            have n2 : ¬ (K₂ c ∨ c = y₂) := fun h => h.elim hc.2.2.2.2.2.2.1 dy2c.symm
            have n4 : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
            have n5 : ¬ (c = w₁ ∨ c = w₂ ∨ c = w₃ ∨ c = w₄) := fun h => by
              rcases h with e' | e' | e' | e'
              · exact hc.2.1 e'
              · exact hc.2.2.1 e'
              · exact hc.2.2.2.1 e'
              · exact hc.2.2.2.2.1 e'
            simp [huK2, huR, dy1c.symm, n2, n4, n5]
          · subst v
            have n2 : ¬ (K₂ w₃ ∨ w₃ = y₂) := fun h => h.elim (fun k => (hsub2 _ k).2.2.2.1 rfl) hy2.2.2.2.1.symm
            have n3 : ¬ (R w₃ ∨ w₃ = c) := fun h => h.elim (fun k => (hsubR _ k).2.2.2.1 rfl) hc.2.2.2.1.symm
            have n4 : ¬ Mid w₃ := fun m => m.2.2.2.1 rfl
            simp [huK2, huR, hy1.2.2.2.1.symm, n2, n3, n4]
          · subst v
            have n2 : ¬ (K₂ w₄ ∨ w₄ = y₂) := fun h => h.elim (fun k => (hsub2 _ k).2.2.2.2 rfl) hy2.2.2.2.2.1.symm
            have n3 : ¬ (R w₄ ∨ w₄ = c) := fun h => h.elim (fun k => (hsubR _ k).2.2.2.2 rfl) hc.2.2.2.2.1.symm
            have n4 : ¬ Mid w₄ := fun m => m.2.2.2.2.1 rfl
            simp [huK2, huR, hy1.2.2.2.2.1.symm, n2, n3, n4]
        · simp only [if_neg huK2, if_neg huR]
          by_cases h1 : v = y₁; · subst v; simp [hy1.2.1, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2.1, hy1.2.2.2.2.2.2.1, hy1.2.2.2.2.2.2.2, dy12, dy1c, Mid]
          by_cases h2 : K₂ v ∨ v = y₂
          · have n3 : ¬ (R v ∨ v = c) := fun h => h2.elim (fun k => h.elim (disj2R v k) (fun e => hc.2.2.2.2.2.2.1 (e ▸ k)))
              (fun e => h.elim (fun kr => hy2.2.2.2.2.2.2.2 (e ▸ kr)) (fun ec => dy2c (e ▸ ec)))
            have n4 : ¬ Mid v := fun m => h2.elim m.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1
            have n5 : ¬ (v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) := fun h => h2.elim
              (fun k => by rcases h with h' | h' | h' | h' <;> subst v; exact (hsub2 _ k).2.1 rfl; exact (hsub2 _ k).2.2.1 rfl; exact (hsub2 _ k).2.2.2.1 rfl; exact (hsub2 _ k).2.2.2.2 rfl)
              (fun e => by subst v; rcases h with h' | h' | h' | h'; exact hy2.2.1 h'; exact hy2.2.2.1 h'; exact hy2.2.2.2.1 h'; exact hy2.2.2.2.2.1 h')
            simp [h1, h2, n3, n4, n5]
          by_cases h3 : R v ∨ v = c
          · have n4 : ¬ Mid v := fun m => h3.elim m.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2
            have n5 : ¬ (v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) := fun h => h3.elim
              (fun k => by rcases h with h' | h' | h' | h' <;> subst v; exact (hsubR _ k).2.1 rfl; exact (hsubR _ k).2.2.1 rfl; exact (hsubR _ k).2.2.2.1 rfl; exact (hsubR _ k).2.2.2.2 rfl)
              (fun e => by subst v; rcases h with h' | h' | h' | h'; exact hc.2.1 h'; exact hc.2.2.1 h'; exact hc.2.2.2.1 h'; exact hc.2.2.2.2.1 h')
            simp [h1, h2, h3, n4, n5]
          by_cases h4 : Mid v
          · have n5 : ¬ (v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) := fun h => by
              rcases h with h' | h' | h' | h' <;> subst v; exact h4.2.1 rfl; exact h4.2.2.1 rfl; exact h4.2.2.2.1 rfl; exact h4.2.2.2.2.1 rfl
            simp [h1, h2, h3, h4, n5]
          simp [h1, h2, h3, h4]; split <;> omega
      have hu_drop : (if K₂ u then 1 else if R u then 1 else 2) ≤
          (if K₂ u then 1 else if u = y₂ then 2 else 0) +
          (if R u then 1 else if u = c then 2 else 0) +
          2 * (if Mid u then 1 else 0) := by
        by_cases h1 : K₂ u; · simp only [if_pos h1]; omega
        by_cases h2 : R u; · simp only [if_neg h1, if_pos h2]; omega
        by_cases h3 : u = y₂; · simp only [if_neg h1, if_neg h2, if_pos h3]; omega
        by_cases h4 : u = c; · simp only [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; omega
        have hm : Mid u := ⟨huO.1, huO.2.1, huO.2.2.1, huO.2.2.2.1, huO.2.2.2.2, hu_nK1, h1, h2, huy1, h3, h4⟩
        simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos hm]; omega
      have hKall' : Kall (hop B₁ u v) ≤ 4 := by dsimp only [Kall] at hKall ⊢; omega
      -- Update `M2` cleanly using `he3_step` + `hEm_step`!
      have ny2_a : ¬ (K₂ y₂ ∨ y₂ = w₁ ∨ y₂ = w₂) := fun h => by
        rcases h with k | e | e; exact hy2.2.2.2.2.2.2.1 k; exact hy2.2.1 e; exact hy2.2.2.1 e
      have hM2' : Can G (onSet K₂ ⊞ P₂ ⊞ single y₂ 1) (M2 (hop B₁ u v)) := by
        by_cases huK2 : K₂ u
        · have hu_nR : ¬ R u := disj2R u huK2
          have hu_nM : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 huK2
          have huc : u ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ huK2)
          have hS_le : e3 (hop B₁ u v) / 2 + Em (hop B₁ u v) ≤ e3 B₁ / 2 + Em B₁ := by
            have hv_nRM : ¬ (R v ∨ v = c) ∧ ¬ Mid v := by
              rcases ex2 u v huK2 huv with hvK2 | e | e | e
              · exact ⟨fun h => h.elim (disj2R v hvK2) (fun e => hc.2.2.2.2.2.2.1 (e ▸ hvK2)), fun m => m.2.2.2.2.2.2.1 hvK2⟩
              · subst v; exact ⟨fun h => h.elim hy2.2.2.2.2.2.2.2 dy2c, fun m => m.2.2.2.2.2.2.2.2.2.1 rfl⟩
              · subst v; exact ⟨fun h => h.elim (fun k => (hsubR _ k).2.1 rfl) hc.2.1.symm, fun m => m.2.1 rfl⟩
              · subst v; exact ⟨fun h => h.elim (fun k => (hsubR _ k).2.2.1 rfl) hc.2.2.1.symm, fun m => m.2.2.1 rfl⟩
            simp only [if_neg hu_nR, if_neg huc, if_neg hu_nM, if_neg hv_nRM.1, if_neg hv_nRM.2] at hde3 hdEm; omega
          refine (hM2.trans (can_of_step (hop_step huv (by simp [M2, huK2]; omega)))).less fun x => ?_
          rcases ex2 u v huK2 huv with hvK2 | e | e | e
          · by_cases xu : x = u; · subst x; simp [M2, hop, huK2]
            by_cases xv : x = v; · subst x; simp [M2, hop, hvK2, xu]
            by_cases xy : x = y₂
            · subst x; simp only [M2, if_neg ny2_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [M2, hop, xu, xv, xy]
          · subst v
            by_cases xu : x = u; · subst x; simp [M2, hop, huK2]
            by_cases xy : x = y₂; · subst x; simp only [M2, if_neg ny2_a, if_true, hop, if_neg xu]; omega
            simp [M2, hop, xu, xy]
          · subst v
            by_cases xu : x = u; · subst x; simp [M2, hop, huK2]
            by_cases xv : x = w₁; · subst x; simp [M2, hop, xu]
            by_cases xy : x = y₂; · subst x; simp only [M2, if_neg ny2_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [M2, hop, xu, xv, xy]
          · subst v
            by_cases xu : x = u; · subst x; simp [M2, hop, huK2]
            by_cases xv : x = w₂; · subst x; simp [M2, hop, xu]
            by_cases xy : x = y₂; · subst x; simp only [M2, if_neg ny2_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [M2, hop, xu, xv, xy]
        by_cases huy2 : u = y₂
        · subst u
          have hu_nR : ¬ R y₂ := hy2.2.2.2.2.2.2.2
          have hu_nM : ¬ Mid y₂ := fun m => m.2.2.2.2.2.2.2.2.2.1 rfl
          by_cases hvK2 : K₂ v
          · have hS_le : e3 (hop B₁ y₂ v) / 2 + Em (hop B₁ y₂ v) ≤ e3 B₁ / 2 + Em B₁ := by
              have h1 : ¬ (R v ∨ v = c) := fun h => h.elim (disj2R v hvK2) (fun e => hc.2.2.2.2.2.2.1 (e ▸ hvK2))
              have h2 : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 hvK2
              simp only [if_neg hu_nR, if_neg dy2c, if_neg hu_nM, if_neg h1, if_neg h2] at hde3 hdEm; omega
            refine (hM2.trans (can_of_step (hop_step huv (by simp [M2, ny2_a]; omega)))).less fun x => ?_
            by_cases xy : x = y₂; · subst x; simp only [M2, if_neg ny2_a, if_true, hop, if_true]; omega
            by_cases xv : x = v; · subst x; simp [M2, hop, hvK2, xy]
            simp [M2, hop, xy, xv]
          · have hv_nw : v ≠ w₁ ∧ v ≠ w₂ := by
              rcases exMid y₂ v hy2.1 hy2.2.1 hy2.2.2.1 hy2.2.2.2.1 hy2.2.2.2.2.1
                hy2.2.2.2.2.2.1 hy2.2.2.2.2.2.2.1 hy2.2.2.2.2.2.2.2 huv with h | ⟨e, _⟩
              · exact ⟨h.2.1, h.2.2.1⟩
              · exact absurd e dy2c
            have hS_le : e3 (hop B₁ y₂ v) / 2 + Em (hop B₁ y₂ v) ≤ e3 B₁ / 2 + Em B₁ + 1 := by
              have hnd : ¬ ((R v ∨ v = c) ∧ Mid v) := fun ⟨a, m⟩ => a.elim m.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2
              simp only [if_neg hu_nR, if_neg dy2c, if_neg hu_nM] at hde3 hdEm
              by_cases h1 : R v ∨ v = c <;> by_cases h2 : Mid v
              · exact absurd ⟨h1, h2⟩ hnd
              · simp only [if_pos h1, if_neg h2] at hde3 hdEm; omega
              · simp only [if_neg h1, if_pos h2] at hde3 hdEm; omega
              · simp only [if_neg h1, if_neg h2] at hde3 hdEm; omega
            refine hM2.less fun x => ?_
            by_cases xy : x = y₂; · subst x; simp only [M2, if_neg ny2_a, if_true, hop, if_true]; omega
            by_cases xv : x = v; · subst x; simp [M2, hvK2, hv_nw.1, hv_nw.2, xy]
            simp [M2, hop, xy, xv]
        · have hv_nK2 : ¬ K₂ v := fun k2v => by
            rcases ex2 v u k2v (G.symm huv) with h | h | h | h
            · exact huK2 h
            · exact huy2 h
            · exact huO.2.1 h
            · exact huO.2.2.1 h
          have hv_nw : v ≠ w₁ ∧ v ≠ w₂ := by
            by_cases huR : R u
            · rcases exR u v huR huv with h | e | e | e
              · exact ⟨(hsubR _ h).2.1, (hsubR _ h).2.2.1⟩
              · subst v; exact ⟨hc.2.1, hc.2.2.1⟩
              · subst v; exact ⟨dw₁₃.symm, dw₂₃.symm⟩
              · subst v; exact ⟨dw₁₄.symm, dw₂₄.symm⟩
            · rcases exMid u v huO.1 huO.2.1 huO.2.2.1 huO.2.2.2.1 huO.2.2.2.2 hu_nK1 huK2 huR huv with h | ⟨_, e⟩
              · exact ⟨h.2.1, h.2.2.1⟩
              · subst v; exact ⟨dw₁₃.symm, dw₂₃.symm⟩
          have hY_le : hop B₁ u v y₂ + (e3 (hop B₁ u v) / 2 + Em (hop B₁ u v)) ≤
              B₁ y₂ + (e3 B₁ / 2 + Em B₁) := by
            have hby : hop B₁ u v y₂ = B₁ y₂ + if v = y₂ then 1 else 0 := by
              by_cases e : v = y₂
              · subst v; simp [hop, huy2, Ne.symm huy2]
              · simp [hop, huy2, Ne.symm huy2, e, Ne.symm e]
            by_cases huR : R u
            · have hu_nM : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 huR
              have hv_ny2 : v ≠ y₂ := fun e => by
                subst v; rcases exR u y₂ huR huv with h | h | h | h
                · exact hy2.2.2.2.2.2.2.2 h
                · exact dy2c h
                · exact hy2.2.2.2.1 h
                · exact hy2.2.2.2.2.1 h
              have hv_nM : ¬ Mid v := fun m => by
                rcases exR u v huR huv with h | e | e | e
                · exact m.2.2.2.2.2.2.2.1 h
                · subst v; exact m.2.2.2.2.2.2.2.2.2.2 rfl
                · subst v; exact m.2.2.2.1 rfl
                · subst v; exact m.2.2.2.2.1 rfl
              simp only [if_pos huR, if_neg hu_nM, if_neg hv_nM, if_neg hv_ny2] at hde3 hdEm hby
              split at hde3 <;> omega
            by_cases huc : u = c
            · have hu_nM : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.2.2 huc
              simp only [if_neg huR, if_pos huc, if_neg hu_nM] at hde3 hdEm
              by_cases e1' : v = y₂
              · simp only [if_pos e1'] at hby
                have h2 : ¬ (R v ∨ v = c) := by subst v; exact fun h => h.elim hy2.2.2.2.2.2.2.2 dy2c
                have h3 : ¬ Mid v := by subst v; exact fun m => m.2.2.2.2.2.2.2.2.2.1 rfl
                simp only [if_neg h2, if_neg h3] at hde3 hdEm; omega
              · simp only [if_neg e1'] at hby
                by_cases e2' : R v ∨ v = c
                · have h3 : ¬ Mid v := fun m => e2'.elim m.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2
                  simp only [if_pos e2', if_neg h3] at hde3 hdEm; omega
                · by_cases e3' : Mid v
                  · simp only [if_neg e2', if_pos e3'] at hde3 hdEm; omega
                  · simp only [if_neg e2', if_neg e3'] at hde3 hdEm; omega
            · have huM : Mid u := ⟨huO.1, huO.2.1, huO.2.2.1, huO.2.2.2.1, huO.2.2.2.2, hu_nK1, huK2, huR, huy1, huy2, huc⟩
              simp only [if_neg huR, if_neg huc, if_pos huM] at hde3 hdEm
              by_cases e1' : v = y₂
              · simp only [if_pos e1'] at hby
                have h2 : ¬ (R v ∨ v = c) := by subst v; exact fun h => h.elim hy2.2.2.2.2.2.2.2 dy2c
                have h3 : ¬ Mid v := by subst v; exact fun m => m.2.2.2.2.2.2.2.2.2.1 rfl
                simp only [if_neg h2, if_neg h3] at hde3 hdEm; omega
              · simp only [if_neg e1'] at hby
                by_cases e2' : R v ∨ v = c
                · have h3 : ¬ Mid v := fun m => e2'.elim m.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2
                  simp only [if_pos e2', if_neg h3] at hde3 hdEm; omega
                · by_cases e3' : Mid v
                  · simp only [if_neg e2', if_pos e3'] at hde3 hdEm; omega
                  · simp only [if_neg e2', if_neg e3'] at hde3 hdEm; omega
          refine hM2.less fun x => ?_
          by_cases xu : x = u; · subst x; simp [M2, huK2, huO.2.1, huO.2.2.1, huy2]
          by_cases xv : x = v
          · subst x
            by_cases xy : v = y₂; · subst v; simp only [M2, if_neg ny2_a, if_true]; exact hY_le
            simp [M2, hv_nK2, hv_nw.1, hv_nw.2, xy]
          by_cases xy : x = y₂; · subst x; simp only [M2, if_neg ny2_a, if_true]; exact hY_le
          simp [M2, hop, xu, xv, xy]
      -- Update `M3` cleanly using `he2_step` + `hEm_step`!
      have nc_a : ¬ (R c ∨ c = w₃ ∨ c = w₄) := fun h => by
        rcases h with k | e | e; exact hc.2.2.2.2.2.2.2 k; exact hc.2.2.2.1 e; exact hc.2.2.2.2.1 e
      have hM3' : Can G (onSet R ⊞ P₃ ⊞ single c 1) (M3 (hop B₁ u v)) := by
        by_cases huR : R u
        · have hu_nK2 : ¬ K₂ u := fun k => disj2R u k huR
          have hu_nM : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 huR
          have huy2 : u ≠ y₂ := fun e => hy2.2.2.2.2.2.2.2 (e ▸ huR)
          have hS_le : e2 (hop B₁ u v) / 2 + Em (hop B₁ u v) ≤ e2 B₁ / 2 + Em B₁ := by
            have hv_nKM : ¬ (K₂ v ∨ v = y₂) ∧ ¬ Mid v := by
              rcases exR u v huR huv with hvR | e | e | e
              · exact ⟨fun h => h.elim (fun k => disj2R v k hvR) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ hvR)), fun m => m.2.2.2.2.2.2.2.1 hvR⟩
              · subst v; exact ⟨fun h => h.elim hc.2.2.2.2.2.2.1 dy2c.symm, fun m => m.2.2.2.2.2.2.2.2.2.2 rfl⟩
              · subst v; exact ⟨fun h => h.elim (fun k => (hsub2 _ k).2.2.2.1 rfl) hy2.2.2.2.1.symm, fun m => m.2.2.2.1 rfl⟩
              · subst v; exact ⟨fun h => h.elim (fun k => (hsub2 _ k).2.2.2.2 rfl) hy2.2.2.2.2.1.symm, fun m => m.2.2.2.2.1 rfl⟩
            simp only [if_neg hu_nK2, if_neg huy2, if_neg hu_nM, if_neg hv_nKM.1, if_neg hv_nKM.2] at hde2 hdEm; omega
          refine (hM3.trans (can_of_step (hop_step huv (by simp [M3, huR]; omega)))).less fun x => ?_
          rcases exR u v huR huv with hvR | e | e | e
          · by_cases xu : x = u; · subst x; simp [M3, hop, huR]
            by_cases xv : x = v; · subst x; simp [M3, hop, hvR, xu]
            by_cases xc : x = c; · subst x; simp only [M3, if_neg nc_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [M3, hop, xu, xv, xc]
          · subst v
            by_cases xu : x = u; · subst x; simp [M3, hop, huR]
            by_cases xc : x = c; · subst x; simp only [M3, if_neg nc_a, if_true, hop, if_neg xu]; omega
            simp [M3, hop, xu, xc]
          · subst v
            by_cases xu : x = u; · subst x; simp [M3, hop, huR]
            by_cases xv : x = w₃; · subst x; simp [M3, hop, xu]
            by_cases xc : x = c; · subst x; simp only [M3, if_neg nc_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [M3, hop, xu, xv, xc]
          · subst v
            by_cases xu : x = u; · subst x; simp [M3, hop, huR]
            by_cases xv : x = w₄; · subst x; simp [M3, hop, xu]
            by_cases xc : x = c; · subst x; simp only [M3, if_neg nc_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [M3, hop, xu, xv, xc]
        by_cases huc : u = c
        · subst u
          have hu_nK2 : ¬ K₂ c := hc.2.2.2.2.2.2.1
          have hu_nM : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
          by_cases hvR3 : R v ∨ v = w₃
          · have hS_le : e2 (hop B₁ c v) / 2 + Em (hop B₁ c v) ≤ e2 B₁ / 2 + Em B₁ := by
              have h1 : ¬ (K₂ v ∨ v = y₂) := hvR3.elim
                (fun kr h => h.elim (fun k => disj2R v k kr) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ kr)))
                (fun e h => h.elim (fun k => (hsub2 _ (e ▸ k)).2.2.2.1 rfl) (fun e2 => hy2.2.2.2.1 (e2.symm.trans e)))
              have h2 : ¬ Mid v := hvR3.elim (fun kr m => m.2.2.2.2.2.2.2.1 kr) (fun e m => m.2.2.2.1 e)
              simp only [if_neg hu_nK2, if_neg dy2c.symm, if_neg hu_nM, if_neg h1, if_neg h2] at hde2 hdEm; omega
            refine (hM3.trans (can_of_step (hop_step huv (by simp [M3, nc_a]; omega)))).less fun x => ?_
            by_cases xc : x = c; · subst x; simp only [M3, if_neg nc_a, if_true, hop, if_true]; omega
            by_cases xv : x = v
            · subst x; have h3 : R v ∨ v = w₃ ∨ v = w₄ := hvR3.elim .inl (fun e => .inr (.inl e))
              simp [M3, hop, h3, xc]
            simp [M3, hop, xc, xv]
          · have hv_nR : ¬ R v := fun k => hvR3 (.inl k)
            have hv_nw : v ≠ w₃ ∧ v ≠ w₄ := by
              rcases exMid c v hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
                hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 huv with h | ⟨_, e⟩
              · exact ⟨h.2.2.2.1, h.2.2.2.2⟩
              · exact absurd (.inr e) hvR3
            have hS_le : e2 (hop B₁ c v) / 2 + Em (hop B₁ c v) ≤ e2 B₁ / 2 + Em B₁ + 1 := by
              have hnd : ¬ ((K₂ v ∨ v = y₂) ∧ Mid v) := fun ⟨a, m⟩ => a.elim m.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1
              simp only [if_neg hu_nK2, if_neg dy2c.symm, if_neg hu_nM] at hde2 hdEm
              by_cases h1 : K₂ v ∨ v = y₂ <;> by_cases h2 : Mid v
              · exact absurd ⟨h1, h2⟩ hnd
              · simp only [if_pos h1, if_neg h2] at hde2 hdEm; omega
              · simp only [if_neg h1, if_pos h2] at hde2 hdEm; omega
              · simp only [if_neg h1, if_neg h2] at hde2 hdEm; omega
            refine hM3.less fun x => ?_
            by_cases xc : x = c; · subst x; simp only [M3, if_neg nc_a, if_true, hop, if_true]; omega
            by_cases xv : x = v; · subst x; simp [M3, hv_nR, hv_nw.1, hv_nw.2, xc]
            simp [M3, hop, xc, xv]
        · have hv_nR : ¬ R v := fun rv => by
            rcases exR v u rv (G.symm huv) with h | h | h | h
            · exact huR h
            · exact huc h
            · exact huO.2.2.2.1 h
            · exact huO.2.2.2.2 h
          have hv_nw : v ≠ w₃ ∧ v ≠ w₄ := by
            by_cases huK2 : K₂ u
            · rcases ex2 u v huK2 huv with h | e | e | e
              · exact ⟨(hsub2 _ h).2.2.2.1, (hsub2 _ h).2.2.2.2⟩
              · subst v; exact ⟨hy2.2.2.2.1, hy2.2.2.2.2.1⟩
              · subst v; exact ⟨dw₁₃, dw₁₄⟩
              · subst v; exact ⟨dw₂₃, dw₂₄⟩
            · rcases exMid u v huO.1 huO.2.1 huO.2.2.1 huO.2.2.2.1 huO.2.2.2.2 hu_nK1 huK2 huR huv with h | ⟨e, _⟩
              · exact ⟨h.2.2.2.1, h.2.2.2.2⟩
              · exact absurd e huc
          have hC_le : hop B₁ u v c + (e2 (hop B₁ u v) / 2 + Em (hop B₁ u v)) ≤
              B₁ c + (e2 B₁ / 2 + Em B₁) := by
            have hbc : hop B₁ u v c = B₁ c + if v = c then 1 else 0 := by
              by_cases e : v = c
              · subst v; simp [hop, huc, Ne.symm huc]
              · simp [hop, huc, Ne.symm huc, e, Ne.symm e]
            by_cases huK2 : K₂ u
            · have hu_nM : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 huK2
              have hv_nc : v ≠ c := fun e => by
                subst v; rcases ex2 u c huK2 huv with h | h | h | h
                · exact hc.2.2.2.2.2.2.1 h
                · exact dy2c.symm h
                · exact hc.2.1 h
                · exact hc.2.2.1 h
              have hv_nM : ¬ Mid v := fun m => by
                rcases ex2 u v huK2 huv with h | e | e | e
                · exact m.2.2.2.2.2.2.1 h
                · subst v; exact m.2.2.2.2.2.2.2.2.2.1 rfl
                · subst v; exact m.2.1 rfl
                · subst v; exact m.2.2.1 rfl
              simp only [if_pos huK2, if_neg hu_nM, if_neg hv_nM, if_neg hv_nc] at hde2 hdEm hbc
              split at hde2 <;> omega
            by_cases huy2 : u = y₂
            · have hu_nM : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.2.1 huy2
              simp only [if_neg huK2, if_pos huy2, if_neg hu_nM] at hde2 hdEm
              by_cases e1' : v = c
              · simp only [if_pos e1'] at hbc
                have h2 : ¬ (K₂ v ∨ v = y₂) := by subst v; exact fun h => h.elim hc.2.2.2.2.2.2.1 dy2c.symm
                have h3 : ¬ Mid v := by subst v; exact fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
                simp only [if_neg h2, if_neg h3] at hde2 hdEm; omega
              · simp only [if_neg e1'] at hbc
                by_cases e2' : K₂ v ∨ v = y₂
                · have h3 : ¬ Mid v := fun m => e2'.elim m.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1
                  simp only [if_pos e2', if_neg h3] at hde2 hdEm; omega
                · by_cases e3' : Mid v
                  · simp only [if_neg e2', if_pos e3'] at hde2 hdEm; omega
                  · simp only [if_neg e2', if_neg e3'] at hde2 hdEm; omega
            · have huM : Mid u := ⟨huO.1, huO.2.1, huO.2.2.1, huO.2.2.2.1, huO.2.2.2.2, hu_nK1, huK2, huR, huy1, huy2, huc⟩
              simp only [if_neg huK2, if_neg huy2, if_pos huM] at hde2 hdEm
              by_cases e1' : v = c
              · simp only [if_pos e1'] at hbc
                have h2 : ¬ (K₂ v ∨ v = y₂) := by subst v; exact fun h => h.elim hc.2.2.2.2.2.2.1 dy2c.symm
                have h3 : ¬ Mid v := by subst v; exact fun m => m.2.2.2.2.2.2.2.2.2.2 rfl
                simp only [if_neg h2, if_neg h3] at hde2 hdEm; omega
              · simp only [if_neg e1'] at hbc
                by_cases e2' : K₂ v ∨ v = y₂
                · have h3 : ¬ Mid v := fun m => e2'.elim m.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1
                  simp only [if_pos e2', if_neg h3] at hde2 hdEm; omega
                · by_cases e3' : Mid v
                  · simp only [if_neg e2', if_pos e3'] at hde2 hdEm; omega
                  · simp only [if_neg e2', if_neg e3'] at hde2 hdEm; omega
          refine hM3.less fun x => ?_
          by_cases xu : x = u; · subst x; simp [M3, huR, huO.2.2.2.1, huO.2.2.2.2, huc]
          by_cases xv : x = v
          · subst x
            by_cases xc : v = c; · subst v; simp only [M3, if_neg nc_a, if_true]; exact hC_le
            simp [M3, hv_nR, hv_nw.1, hv_nw.2, xc]
          by_cases xc : x = c; · subst x; simp only [M3, if_neg nc_a, if_true]; exact hC_le
          simp [M3, hop, xu, xv, xc]
      exact .inr ⟨hKall', hbr0', hK1le', by dsimp only [Kall, e1] at hKall'; omega, hM2', hM3'⟩
  obtain ⟨B, hr, hbr⟩ := hsol
  rcases hinv B hr with ⟨_, h0⟩ | ⟨_, h0, _⟩ <;> omega

/-- **Single-cut trio contradiction (`single_cut_trio_contradiction`):**
    On an `UpN G r` graph with 4 empty sites `{w₁, w₂, w₃, w₄}` (`r ∉ {w₁..w₄}`), suppose a single vertex
    `c ∉ {r, w₁..w₄}` separates pairwise disjoint `U₁, U₂, U₃ ⊆ O \ {c}` (with `aᵢ ∈ Uᵢ`) and `Z_rest := O \ (U₁ ∪ U₂ ∪ U₃ ∪ {c})`,
    where `Uᵢ` exits `O` only at `c` and touches only door `w_i` (`w₁, w₂, w₄`), `Z_rest ∪ {c}` misses `r, w₁, w₂, w₄`
    (both `c` and `Z_rest` MAY touch `w₃`, and `w₃` may even be adjacent to `r`!).
    If `¬ Delivers (onSet Uᵢ ⊞ single aᵢ 2 ⊞ single c 2) w_i 2` for `i = 1, 2, 3` (`w₁, w₂, w₄`), then `False`! -/
theorem single_cut_trio_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ c a₁ a₂ a₃ : V} {U₁ U₂ U₃ : V → Prop}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r)
    (hsub1 : ∀ v, U₁ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub2 : ∀ v, U₂ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub3 : ∀ v, U₃ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hc : c ≠ r ∧ c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ w₃ ∧ c ≠ w₄ ∧ ¬ U₁ c ∧ ¬ U₂ c ∧ ¬ U₃ c)
    (disj12 : ∀ v, U₁ v → ¬ U₂ v) (disj13 : ∀ v, U₁ v → ¬ U₃ v) (disj23 : ∀ v, U₂ v → ¬ U₃ v)
    (ha1 : U₁ a₁) (ha2 : U₂ a₂) (ha3 : U₃ a₃)
    (ex1 : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ v = c ∨ v = w₁)
    (ex2 : ∀ u v, U₂ u → G.adj u v → U₂ v ∨ v = c ∨ v = w₂)
    (ex3 : ∀ u v, U₃ u → G.adj u v → U₃ v ∨ v = c ∨ v = w₄)
    (exMid : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ → ¬ U₁ u → ¬ U₂ u → ¬ U₃ u → G.adj u v →
      (v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄) ∨ v = w₃)
    (hno1 : ¬ Delivers G (onSet U₁ ⊞ single a₁ 2 ⊞ single c 2) w₁ 2)
    (hno2 : ¬ Delivers G (onSet U₂ ⊞ single a₂ 2 ⊞ single c 2) w₂ 2)
    (hno3 : ¬ Delivers G (onSet U₃ ⊞ single a₃ 2 ⊞ single c 2) w₄ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = c
  let Mid : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v ∧ v ≠ c
  let L : Board V := fun v => (if Zero v then 0 else 1) + single a₁ 2 v + single a₂ 2 v + single a₃ 2 v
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
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6a
    unfold mass
    change total G.verts (fun v => (if Zero v then 0 else 1) + single a₁ 2 v + single a₂ 2 v + single a₃ 2 v) = G.order
    rw [total_add, total_add, total_add]
    have m1 : total G.verts (single a₁ 2) = 2 := mass_single (G := G) a₁ 2
    have m2 : total G.verts (single a₂ 2) = 2 := mass_single (G := G) a₂ 2
    have m3 : total G.verts (single a₃ 2) = 2 := mass_single (G := G) a₃ 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let f1 : V → Nat → Nat := fun x n => if U₁ x then n / 2 else 0
  let f2 : V → Nat → Nat := fun x n => if U₂ x then n / 2 else 0
  let f3 : V → Nat → Nat := fun x n => if U₃ x then n / 2 else 0
  let fm : V → Nat → Nat := fun x n => if Mid x then n - 1 else 0
  let e1 : Board V → Nat := fun B => total G.verts (fun x => f1 x (B x))
  let e2 : Board V → Nat := fun B => total G.verts (fun x => f2 x (B x))
  let e3 : Board V → Nat := fun B => total G.verts (fun x => f3 x (B x))
  let Em : Board V → Nat := fun B => total G.verts (fun x => fm x (B x))
  let Eall : Board V → Nat := fun B => e1 B + e2 B + e3 B + 2 * Em B + B c + 2 * B w₃
  let M1 : Board V → Board V := fun B v =>
    if U₁ v ∨ v = w₁ then B v else if v = c then B c + e2 B + e3 B + 2 * Em B else 0
  let M2 : Board V → Board V := fun B v =>
    if U₂ v ∨ v = w₂ then B v else if v = c then B c + e1 B + e3 B + 2 * Em B else 0
  let M3 : Board V → Board V := fun B v =>
    if U₃ v ∨ v = w₄ then B v else if v = c then B c + e1 B + e2 B + 2 * Em B else 0
  have ha12 : a₁ ≠ a₂ := fun e => disj12 a₁ ha1 (e ▸ ha2)
  have ha13 : a₁ ≠ a₃ := fun e => disj13 a₁ ha1 (e ▸ ha3)
  have ha23 : a₂ ≠ a₃ := fun e => disj23 a₂ ha2 (e ▸ ha3)
  have hinv : ∀ B, Reach G L B →
      Eall B ≤ 3 ∧ B r = 0 ∧
      Can G (onSet U₁ ⊞ single a₁ 2 ⊞ single c 2) (M1 B) ∧
      Can G (onSet U₂ ⊞ single a₂ 2 ⊞ single c 2) (M2 B) ∧
      Can G (onSet U₃ ⊞ single a₃ 2 ⊞ single c 2) (M3 B) := by
    intro B hr
    induction hr with
    | refl =>
      have hnz : ∀ v, (U₁ v ∨ U₂ v ∨ U₃ v ∨ Mid v) → ¬ Zero v := fun v hv z => by
        rcases z with e | e | e | e | e | e <;> subst v <;> rcases hv with h | h | h | h
        · exact (hsub1 _ h).1 rfl
        · exact (hsub2 _ h).1 rfl
        · exact (hsub3 _ h).1 rfl
        · exact h.1 rfl
        · exact (hsub1 _ h).2.1 rfl
        · exact (hsub2 _ h).2.1 rfl
        · exact (hsub3 _ h).2.1 rfl
        · exact h.2.1 rfl
        · exact (hsub1 _ h).2.2.1 rfl
        · exact (hsub2 _ h).2.2.1 rfl
        · exact (hsub3 _ h).2.2.1 rfl
        · exact h.2.2.1 rfl
        · exact (hsub1 _ h).2.2.2.1 rfl
        · exact (hsub2 _ h).2.2.2.1 rfl
        · exact (hsub3 _ h).2.2.2.1 rfl
        · exact h.2.2.2.1 rfl
        · exact (hsub1 _ h).2.2.2.2 rfl
        · exact (hsub2 _ h).2.2.2.2 rfl
        · exact (hsub3 _ h).2.2.2.2 rfl
        · exact h.2.2.2.2.1 rfl
        · exact hc.2.2.2.2.2.1 h
        · exact hc.2.2.2.2.2.2.1 h
        · exact hc.2.2.2.2.2.2.2 h
        · exact h.2.2.2.2.2.2.2.2 rfl
      have hLz : ∀ v, Zero v → L v = 0 := fun v z => by
        have n1 : v ≠ a₁ := fun e => hnz a₁ (.inl ha1) (e ▸ z)
        have n2 : v ≠ a₂ := fun e => hnz a₂ (.inr (.inl ha2)) (e ▸ z)
        have n3 : v ≠ a₃ := fun e => hnz a₃ (.inr (.inr (.inl ha3))) (e ▸ z)
        simp [L, z, single, n1, n2, n3]
      have he1_1 : e1 L = 1 := by
        have h : e1 L = total G.verts (fun v => if v = a₁ then 1 else 0) :=
          total_congr fun v _ => by
            by_cases e : v = a₁
            · subst v; simp [f1, L, ha1, hnz a₁ (.inl ha1), single, ha12, ha13]
            · by_cases u1 : U₁ v
              · have n2 : v ≠ a₂ := fun e2 => disj12 v u1 (e2 ▸ ha2)
                have n3 : v ≠ a₃ := fun e3 => disj13 v u1 (e3 ▸ ha3)
                simp [f1, L, u1, hnz v (.inl u1), single, e, n2, n3]
              · simp [f1, u1, e]
        rw [h, total_ite_eq G.nodup (G.complete a₁) 1]
      have he2_1 : e2 L = 1 := by
        have h : e2 L = total G.verts (fun v => if v = a₂ then 1 else 0) :=
          total_congr fun v _ => by
            by_cases e : v = a₂
            · subst v; simp [f2, L, ha2, hnz a₂ (.inr (.inl ha2)), single, ha12.symm, ha23]
            · by_cases u2 : U₂ v
              · have n1 : v ≠ a₁ := fun e1 => disj12 v (e1 ▸ ha1) u2
                have n3 : v ≠ a₃ := fun e3 => disj23 v u2 (e3 ▸ ha3)
                simp [f2, L, u2, hnz v (.inr (.inl u2)), single, e, n1, n3]
              · simp [f2, u2, e]
        rw [h, total_ite_eq G.nodup (G.complete a₂) 1]
      have he3_1 : e3 L = 1 := by
        have h : e3 L = total G.verts (fun v => if v = a₃ then 1 else 0) :=
          total_congr fun v _ => by
            by_cases e : v = a₃
            · subst v; simp [f3, L, ha3, hnz a₃ (.inr (.inr (.inl ha3))), single, ha13.symm, ha23.symm]
            · by_cases u3 : U₃ v
              · have n1 : v ≠ a₁ := fun e1 => disj13 v (e1 ▸ ha1) u3
                have n2 : v ≠ a₂ := fun e2 => disj23 v (e2 ▸ ha2) u3
                simp [f3, L, u3, hnz v (.inr (.inr (.inl u3))), single, e, n1, n2]
              · simp [f3, u3, e]
        rw [h, total_ite_eq G.nodup (G.complete a₃) 1]
      have hEm_0 : Em L = 0 := by
        have h : Em L = total G.verts (fun _ => 0) := total_congr fun v _ => by
          by_cases m : Mid v
          · have n1 : v ≠ a₁ := fun e => m.2.2.2.2.2.1 (e ▸ ha1)
            have n2 : v ≠ a₂ := fun e => m.2.2.2.2.2.2.1 (e ▸ ha2)
            have n3 : v ≠ a₃ := fun e => m.2.2.2.2.2.2.2.1 (e ▸ ha3)
            simp [fm, L, m, hnz v (.inr (.inr (.inr m))), single, n1, n2, n3]
          · simp [fm, m]
        rw [h, total_zero_6a]
      have hLc : L c = 0 := hLz c (.inr (.inr (.inr (.inr (.inr rfl)))))
      have hLw3 : L w₃ = 0 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      refine ⟨by dsimp only [Eall]; omega, hLz r (.inl rfl), ?_, ?_, ?_⟩
      · refine (Can.refl _).less fun v => ?_
        by_cases h : U₁ v ∨ v = w₁
        · simp only [M1, if_pos h]
          rcases h with u1 | e
          · have n2 : v ≠ a₂ := fun e2 => disj12 v u1 (e2 ▸ ha2)
            have n3 : v ≠ a₃ := fun e3 => disj13 v u1 (e3 ▸ ha3)
            simp [L, addBoard, onSet, single, u1, hnz v (.inl u1), n2, n3]
          · subst v; rw [hLz w₁ (.inr (.inl rfl))]; exact Nat.zero_le _
        · by_cases vc : v = c
          · subst v; simp [M1, h, addBoard, single, hLc, he2_1, he3_1, hEm_0]
          · simp [M1, h, vc]
      · refine (Can.refl _).less fun v => ?_
        by_cases h : U₂ v ∨ v = w₂
        · simp only [M2, if_pos h]
          rcases h with u2 | e
          · have n1 : v ≠ a₁ := fun e1 => disj12 v (e1 ▸ ha1) u2
            have n3 : v ≠ a₃ := fun e3 => disj23 v u2 (e3 ▸ ha3)
            simp [L, addBoard, onSet, single, u2, hnz v (.inr (.inl u2)), n1, n3]
          · subst v; rw [hLz w₂ (.inr (.inr (.inl rfl)))]; exact Nat.zero_le _
        · by_cases vc : v = c
          · subst v; simp [M2, h, addBoard, single, hLc, he1_1, he3_1, hEm_0]
          · simp [M2, h, vc]
      · refine (Can.refl _).less fun v => ?_
        by_cases h : U₃ v ∨ v = w₄
        · simp only [M3, if_pos h]
          rcases h with u3 | e
          · have n1 : v ≠ a₁ := fun e1 => disj13 v (e1 ▸ ha1) u3
            have n2 : v ≠ a₂ := fun e2 => disj23 v (e2 ▸ ha2) u3
            simp [L, addBoard, onSet, single, u3, hnz v (.inr (.inr (.inl u3))), n1, n2]
          · subst v; rw [hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))]; exact Nat.zero_le _
        · by_cases vc : v = c
          · subst v; simp [M3, h, addBoard, single, hLc, he1_1, he2_1, hEm_0]
          · simp [M3, h, vc]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hE, hbr0, hM1, hM2, hM3⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop hst
      have uv_ne : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hbw1 : B₁ w₁ ≤ 1 := Classical.byContradiction fun h => hno1 (Can.deliver.1 (hM1.less fun x => by
        by_cases e : x = w₁; · subst x; simp [M1, single]; omega
        · simp [single, e]))
      have hbw2 : B₁ w₂ ≤ 1 := Classical.byContradiction fun h => hno2 (Can.deliver.1 (hM2.less fun x => by
        by_cases e : x = w₂; · subst x; simp [M2, single]; omega
        · simp [single, e]))
      have hbw3 : B₁ w₃ ≤ 1 := by dsimp only [Eall] at hE; omega
      have hbw4 : B₁ w₄ ≤ 1 := Classical.byContradiction fun h => hno3 (Can.deliver.1 (hM3.less fun x => by
        by_cases e : x = w₄; · subst x; simp [M3, single]; omega
        · simp [single, e]))
      have hur : u ≠ r := fun e => by subst u; omega
      have huw1 : u ≠ w₁ := fun e => by subst u; omega
      have huw2 : u ≠ w₂ := fun e => by subst u; omega
      have huw3 : u ≠ w₃ := fun e => by subst u; omega
      have huw4 : u ≠ w₄ := fun e => by subst u; omega
      have hv_nr : v ≠ r := fun e => by
        subst v
        by_cases u1 : U₁ u
        · rcases ex1 u r u1 huv with h | h | h
          · exact (hsub1 _ h).1 rfl
          · exact hc.1 h.symm
          · exact wr₁ h.symm
        by_cases u2 : U₂ u
        · rcases ex2 u r u2 huv with h | h | h
          · exact (hsub2 _ h).1 rfl
          · exact hc.1 h.symm
          · exact wr₂ h.symm
        by_cases u3 : U₃ u
        · rcases ex3 u r u3 huv with h | h | h
          · exact (hsub3 _ h).1 rfl
          · exact hc.1 h.symm
          · exact wr₄ h.symm
        rcases exMid u r hur huw1 huw2 huw3 huw4 u1 u2 u3 huv with h | h
        · exact h.1 rfl
        · exact wr₃ h.symm
      have hbr0' : hop B₁ u v r = 0 := by simp [hop, Ne.symm hv_nr, Ne.symm hur, hbr0]
      have de1 : e1 (hop B₁ u v) + (if U₁ u then 1 else 0) ≤ e1 B₁ + (if U₁ v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne f1
        have hfu : f1 u (B₁ u - 2) + (if U₁ u then 1 else 0) ≤ f1 u (B₁ u) := by by_cases h : U₁ u <;> simp [f1, h] <;> omega
        have hfv : f1 v (B₁ v + 1) ≤ f1 v (B₁ v) + (if U₁ v then 1 else 0) := by by_cases h : U₁ v <;> simp [f1, h] <;> omega
        dsimp only [e1]; omega
      have de2 : e2 (hop B₁ u v) + (if U₂ u then 1 else 0) ≤ e2 B₁ + (if U₂ v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne f2
        have hfu : f2 u (B₁ u - 2) + (if U₂ u then 1 else 0) ≤ f2 u (B₁ u) := by by_cases h : U₂ u <;> simp [f2, h] <;> omega
        have hfv : f2 v (B₁ v + 1) ≤ f2 v (B₁ v) + (if U₂ v then 1 else 0) := by by_cases h : U₂ v <;> simp [f2, h] <;> omega
        dsimp only [e2]; omega
      have de3 : e3 (hop B₁ u v) + (if U₃ u then 1 else 0) ≤ e3 B₁ + (if U₃ v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne f3
        have hfu : f3 u (B₁ u - 2) + (if U₃ u then 1 else 0) ≤ f3 u (B₁ u) := by by_cases h : U₃ u <;> simp [f3, h] <;> omega
        have hfv : f3 v (B₁ v + 1) ≤ f3 v (B₁ v) + (if U₃ v then 1 else 0) := by by_cases h : U₃ v <;> simp [f3, h] <;> omega
        dsimp only [e3]; omega
      have dEm : Em (hop B₁ u v) + (if Mid u then 1 else 0) ≤ Em B₁ + (if Mid v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne fm
        have hfu : fm u (B₁ u - 2) + (if Mid u then 1 else 0) ≤ fm u (B₁ u) := by by_cases h : Mid u <;> simp [fm, h] <;> omega
        have hfv : fm v (B₁ v + 1) ≤ fm v (B₁ v) + (if Mid v then 1 else 0) := by by_cases h : Mid v <;> simp [fm, h] <;> omega
        dsimp only [Em]; omega
      have dbc : hop B₁ u v c + (if u = c then 2 else 0) = B₁ c + (if v = c then 1 else 0) := by
        by_cases e1' : u = c; · subst u; simp [hop, uv_ne.symm]; omega
        by_cases e2' : v = c; · subst v; simp [hop, e1', Ne.symm e1']
        simp [hop, e1', Ne.symm e1', e2', Ne.symm e2']
      have dbw3 : hop B₁ u v w₃ = B₁ w₃ + (if v = w₃ then 1 else 0) := by
        by_cases e : v = w₃; · subst v; simp [hop, huw3, Ne.symm huw3]
        simp [hop, huw3, Ne.symm huw3, e, Ne.symm e]
      have hu_drop : (if U₁ u ∨ U₂ u ∨ U₃ u then 1 else 2) ≤
          (if U₁ u then 1 else 0) + (if U₂ u then 1 else 0) + (if U₃ u then 1 else 0) +
          2 * (if Mid u then 1 else 0) + (if u = c then 2 else 0) := by
        by_cases h1 : U₁ u; · simp only [if_pos (Or.inl h1), if_pos h1]; omega
        by_cases h2 : U₂ u; · simp only [if_pos (Or.inr (Or.inl h2)), if_pos h2]; omega
        by_cases h3 : U₃ u; · simp only [if_pos (Or.inr (Or.inr h3)), if_pos h3]; omega
        have n123 : ¬ (U₁ u ∨ U₂ u ∨ U₃ u) := fun h => h.elim h1 (fun h' => h'.elim h2 h3)
        by_cases h4 : u = c; · simp only [if_neg n123, if_pos h4]; omega
        have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, h1, h2, h3, h4⟩
        simp only [if_neg n123, if_pos hm]; omega
      have hv_rise : (if U₁ v then 1 else 0) + (if U₂ v then 1 else 0) + (if U₃ v then 1 else 0) +
          2 * (if Mid v then 1 else 0) + (if v = c then 1 else 0) + 2 * (if v = w₃ then 1 else 0) ≤
          (if U₁ u ∨ U₂ u ∨ U₃ u then 1 else 2) := by
        by_cases h1 : U₁ u
        · rcases ex1 u v h1 huv with hv1 | e | e
          · have n2 : ¬ U₂ v := disj12 v hv1; have n3 : ¬ U₃ v := disj13 v hv1
            have nm : ¬ Mid v := fun m => m.2.2.2.2.2.1 hv1
            have nc : v ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ hv1)
            have nw : v ≠ w₃ := (hsub1 _ hv1).2.2.2.1
            simp only [if_pos (Or.inl h1), if_pos hv1, if_neg n2, if_neg n3, if_neg nm, if_neg nc, if_neg nw]; omega
          · subst v
            have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            simp only [if_pos (Or.inl h1), if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.2,
              if_neg nm, if_true, if_neg hc.2.2.2.1]; omega
          · subst v
            have n1 : ¬ U₁ w₁ := fun k => (hsub1 _ k).2.1 rfl
            have n2 : ¬ U₂ w₁ := fun k => (hsub2 _ k).2.1 rfl
            have n3 : ¬ U₃ w₁ := fun k => (hsub3 _ k).2.1 rfl
            have nm : ¬ Mid w₁ := fun m => m.2.1 rfl
            simp only [if_pos (Or.inl h1), if_neg n1, if_neg n2, if_neg n3, if_neg nm, if_neg hc.2.1.symm, if_neg dw₁₃]; omega
        by_cases h2 : U₂ u
        · rcases ex2 u v h2 huv with hv2 | e | e
          · have n1 : ¬ U₁ v := fun k => disj12 v k hv2; have n3 : ¬ U₃ v := disj23 v hv2
            have nm : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 hv2
            have nc : v ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ hv2)
            have nw : v ≠ w₃ := (hsub2 _ hv2).2.2.2.1
            simp only [if_pos (Or.inr (Or.inl h2)), if_neg n1, if_pos hv2, if_neg n3, if_neg nm, if_neg nc, if_neg nw]; omega
          · subst v
            have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            simp only [if_pos (Or.inr (Or.inl h2)), if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.2,
              if_neg nm, if_true, if_neg hc.2.2.2.1]; omega
          · subst v
            have n1 : ¬ U₁ w₂ := fun k => (hsub1 _ k).2.2.1 rfl
            have n2 : ¬ U₂ w₂ := fun k => (hsub2 _ k).2.2.1 rfl
            have n3 : ¬ U₃ w₂ := fun k => (hsub3 _ k).2.2.1 rfl
            have nm : ¬ Mid w₂ := fun m => m.2.2.1 rfl
            simp only [if_pos (Or.inr (Or.inl h2)), if_neg n1, if_neg n2, if_neg n3, if_neg nm, if_neg hc.2.2.1.symm, if_neg dw₂₃]; omega
        by_cases h3 : U₃ u
        · rcases ex3 u v h3 huv with hv3 | e | e
          · have n1 : ¬ U₁ v := fun k => disj13 v k hv3; have n2 : ¬ U₂ v := fun k => disj23 v k hv3
            have nm : ¬ Mid v := fun m => m.2.2.2.2.2.2.2.1 hv3
            have nc : v ≠ c := fun e => hc.2.2.2.2.2.2.2 (e ▸ hv3)
            have nw : v ≠ w₃ := (hsub3 _ hv3).2.2.2.1
            simp only [if_pos (Or.inr (Or.inr h3)), if_neg n1, if_neg n2, if_pos hv3, if_neg nm, if_neg nc, if_neg nw]; omega
          · subst v
            have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            simp only [if_pos (Or.inr (Or.inr h3)), if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.2,
              if_neg nm, if_true, if_neg hc.2.2.2.1]; omega
          · subst v
            have n1 : ¬ U₁ w₄ := fun k => (hsub1 _ k).2.2.2.2 rfl
            have n2 : ¬ U₂ w₄ := fun k => (hsub2 _ k).2.2.2.2 rfl
            have n3 : ¬ U₃ w₄ := fun k => (hsub3 _ k).2.2.2.2 rfl
            have nm : ¬ Mid w₄ := fun m => m.2.2.2.2.1 rfl
            simp only [if_pos (Or.inr (Or.inr h3)), if_neg n1, if_neg n2, if_neg n3, if_neg nm, if_neg hc.2.2.2.2.1.symm, if_neg dw₃₄.symm]; omega
        · have n123 : ¬ (U₁ u ∨ U₂ u ∨ U₃ u) := fun h => h.elim h1 (fun h' => h'.elim h2 h3)
          simp only [if_neg n123]
          by_cases v1 : U₁ v
          · have n2 := disj12 v v1; have n3 := disj13 v v1; have nm : ¬ Mid v := fun m => m.2.2.2.2.2.1 v1
            have nc : v ≠ c := fun e => hc.2.2.2.2.2.1 (e ▸ v1); have nw := (hsub1 _ v1).2.2.2.1
            simp only [if_pos v1, if_neg n2, if_neg n3, if_neg nm, if_neg nc, if_neg nw]; omega
          by_cases v2 : U₂ v
          · have n3 := disj23 v v2; have nm : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 v2
            have nc : v ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ v2); have nw := (hsub2 _ v2).2.2.2.1
            simp only [if_neg v1, if_pos v2, if_neg n3, if_neg nm, if_neg nc, if_neg nw]; omega
          by_cases v3 : U₃ v
          · have nm : ¬ Mid v := fun m => m.2.2.2.2.2.2.2.1 v3
            have nc : v ≠ c := fun e => hc.2.2.2.2.2.2.2 (e ▸ v3); have nw := (hsub3 _ v3).2.2.2.1
            simp only [if_neg v1, if_neg v2, if_pos v3, if_neg nm, if_neg nc, if_neg nw]; omega
          by_cases vm : Mid v
          · simp only [if_neg v1, if_neg v2, if_neg v3, if_pos vm, if_neg vm.2.2.2.2.2.2.2.2, if_neg vm.2.2.2.1]; omega
          by_cases vc : v = c
          · subst v; simp only [if_neg v1, if_neg v2, if_neg v3, if_neg vm, if_true, if_neg hc.2.2.2.1]; omega
          by_cases vw : v = w₃
          · simp only [if_neg v1, if_neg v2, if_neg v3, if_neg vm, if_neg vc, if_pos vw]; omega
          simp only [if_neg v1, if_neg v2, if_neg v3, if_neg vm, if_neg vc, if_neg vw]; omega
      have hE' : Eall (hop B₁ u v) ≤ 3 := by dsimp only [Eall] at hE ⊢; omega
      -- Reusable updater for any one of the 3 symmetric `(U_i, w_i, M_i)` simulations!
      have upd : ∀ (Ui : V → Prop) (wi ai : V) (hi : ∀ v, Ui v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
          (nci : ¬ Ui c) (hwi_c : wi ≠ c) (hwi_nU : ¬ Ui wi)
          (exi : ∀ a b, Ui a → G.adj a b → Ui b ∨ b = c ∨ b = wi)
          (hno_out_wi : ¬ Ui u → v ≠ wi)
          (hRest_step : ∀ (Rest : Board V → Nat),
            (Ui u → Rest (hop B₁ u v) ≤ Rest B₁) →
            (u = c → Ui v → Rest (hop B₁ u v) ≤ Rest B₁) →
            (u = c → ¬ Ui v → Rest (hop B₁ u v) ≤ Rest B₁ + 2) →
            (¬ Ui u → u ≠ c → hop B₁ u v c + Rest (hop B₁ u v) ≤ B₁ c + Rest B₁) →
            Can G (onSet Ui ⊞ single ai 2 ⊞ single c 2)
              (fun x => if Ui x ∨ x = wi then B₁ x else if x = c then B₁ c + Rest B₁ else 0) →
            Can G (onSet Ui ⊞ single ai 2 ⊞ single c 2)
              (fun x => if Ui x ∨ x = wi then hop B₁ u v x else if x = c then hop B₁ u v c + Rest (hop B₁ u v) else 0)),
          True := fun _ _ _ _ _ _ _ _ _ _ => trivial
      have sim_upd : ∀ (Ui : V → Prop) (wi ai : V) (Rest : Board V → Nat)
          (nci : ¬ Ui c) (hwi_c : wi ≠ c) (hwi_nU : ¬ Ui wi) (hu_nwi : u ≠ wi)
          (exi : ∀ a b, Ui a → G.adj a b → Ui b ∨ b = c ∨ b = wi)
          (hno_out_wi : ¬ Ui u → v ≠ wi)
          (hr1 : Ui u → Rest (hop B₁ u v) ≤ Rest B₁)
          (hr2 : u = c → Ui v → Rest (hop B₁ u v) ≤ Rest B₁)
          (hr3 : u = c → ¬ Ui v → Rest (hop B₁ u v) ≤ Rest B₁ + 2)
          (hr4 : ¬ Ui u → u ≠ c → hop B₁ u v c + Rest (hop B₁ u v) ≤ B₁ c + Rest B₁)
          (hcan : Can G (onSet Ui ⊞ single ai 2 ⊞ single c 2)
            (fun x => if Ui x ∨ x = wi then B₁ x else if x = c then B₁ c + Rest B₁ else 0)),
          Can G (onSet Ui ⊞ single ai 2 ⊞ single c 2)
            (fun x => if Ui x ∨ x = wi then hop B₁ u v x else if x = c then hop B₁ u v c + Rest (hop B₁ u v) else 0) := by
        intro Ui wi ai Rest nci hwi_c hwi_nU hu_nwi exi hno_out_wi hr1 hr2 hr3 hr4 hcan
        have nc_a : ¬ (Ui c ∨ c = wi) := fun h => h.elim nci hwi_c.symm
        by_cases hui : Ui u
        · have hR := hr1 hui
          refine (hcan.trans (can_of_step (hop_step huv (by simp only [if_pos (Or.inl hui)]; exact hu2)))).less fun x => ?_
          rcases exi u v hui huv with hvi | e | e
          · by_cases xu : x = u; · subst x; simp [hop, hui]
            by_cases xv : x = v; · subst x; simp [hop, hvi, xu]
            by_cases xc : x = c; · subst x; simp only [if_neg nc_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [hop, xu, xv, xc]
          · subst v
            by_cases xu : x = u; · subst x; simp [hop, hui]
            by_cases xc : x = c; · subst x; simp only [if_neg nc_a, if_true, hop, if_neg xu]; omega
            simp [hop, xu, xc]
          · subst v
            by_cases xu : x = u; · subst x; simp [hop, hui]
            by_cases xw : x = wi; · subst x; simp [hop, xu]
            by_cases xc : x = c; · subst x; simp only [if_neg nc_a, if_true, hop, if_neg xu, if_neg xw]; omega
            simp [hop, xu, xw, xc]
        by_cases huc : u = c
        · subst u
          by_cases hvi : Ui v
          · have hR := hr2 rfl hvi
            refine (hcan.trans (can_of_step (hop_step huv (by simp only [if_neg nc_a, if_true]; omega)))).less fun x => ?_
            by_cases xc : x = c; · subst x; simp only [if_neg nc_a, if_true, hop, if_true]; omega
            by_cases xv : x = v; · subst x; simp [hop, hvi, xc]
            simp [hop, xc, xv]
          · have hR := hr3 rfl hvi
            have hvw : v ≠ wi := hno_out_wi hui
            refine hcan.less fun x => ?_
            by_cases xc : x = c; · subst x; simp only [if_neg nc_a, if_true, hop, if_true]; omega
            by_cases xv : x = v; · subst x; simp [hvi, hvw, xc]
            simp [hop, xc, xv]
        · have hR := hr4 hui huc
          have hvi : ¬ Ui v := fun kv => (exi v u kv (G.symm huv)).elim hui (fun h => h.elim huc hu_nwi)
          have hvw : v ≠ wi := hno_out_wi hui
          refine hcan.less fun x => ?_
          by_cases xu : x = u; · subst x; simp [hui, hu_nwi, huc]
          by_cases xv : x = v
          · subst x
            by_cases xc : v = c; · subst v; simp only [if_neg nc_a, if_true]; exact hR
            simp [hvi, hvw, xc]
          by_cases xc : x = c; · subst x; simp only [if_neg nc_a, if_true]; exact hR
          simp [hop, xu, xv, xc]
      refine ⟨hE', hbr0', ?_, ?_, ?_⟩
      · -- `M1` (`Ui = U₁, wi = w₁, Rest = e2 + e3 + 2 * Em`)
        have hM1' := sim_upd U₁ w₁ a₁ (fun B => e2 B + e3 B + 2 * Em B) hc.2.2.2.2.2.1 hc.2.1.symm
          (fun k => (hsub1 _ k).2.1 rfl) huw1 ex1 (fun nu1 e => by
            subst v
            by_cases u2 : U₂ u
            · rcases ex2 u w₁ u2 huv with h | h | h
              · exact (hsub2 _ h).2.1 rfl
              · exact hc.2.1 h.symm
              · exact dw₁₂ h
            by_cases u3 : U₃ u
            · rcases ex3 u w₁ u3 huv with h | h | h
              · exact (hsub3 _ h).2.1 rfl
              · exact hc.2.1 h.symm
              · exact dw₁₄ h
            rcases exMid u w₁ hur huw1 huw2 huw3 huw4 nu1 u2 u3 huv with h | h
            · exact h.2.1 rfl
            · exact dw₁₃ h)
          (fun hu1 => by
            have n2 := disj12 u hu1; have n3 := disj13 u hu1; have nm : ¬ Mid u := fun m => m.2.2.2.2.2.1 hu1
            have hv_n : ¬ U₂ v ∧ ¬ U₃ v ∧ ¬ Mid v := by
              rcases ex1 u v hu1 huv with hv1 | e | e
              · exact ⟨disj12 v hv1, disj13 v hv1, fun m => m.2.2.2.2.2.1 hv1⟩
              · subst v; exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2, fun m => m.2.2.2.2.2.2.2.2 rfl⟩
              · subst v; exact ⟨fun k => (hsub2 _ k).2.1 rfl, fun k => (hsub3 _ k).2.1 rfl, fun m => m.2.1 rfl⟩
            simp only [if_neg n2, if_neg n3, if_neg nm, if_neg hv_n.1, if_neg hv_n.2.1, if_neg hv_n.2.2] at de2 de3 dEm; omega)
          (fun huc hv1 => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            have n2 := disj12 v hv1; have n3 := disj13 v hv1; have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.1 hv1
            simp only [if_neg hc.2.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.2, if_neg nm, if_neg n2, if_neg n3, if_neg nmv] at de2 de3 dEm; omega)
          (fun huc _ => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            have h12 : (if U₂ v then 1 else 0) + (if U₃ v then 1 else 0) + 2 * (if Mid v then 1 else 0) ≤ 2 := by
              by_cases v2 : U₂ v
              · have n3 := disj23 v v2; have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 v2
                simp only [if_pos v2, if_neg n3, if_neg nmv]; omega
              by_cases v3 : U₃ v
              · have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.2.2.1 v3
                simp only [if_neg v2, if_pos v3, if_neg nmv]; omega
              simp only [if_neg v2, if_neg v3]; split <;> omega
            simp only [if_neg hc.2.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.2, if_neg nm] at de2 de3 dEm; omega)
          (fun nu1 nuc => by
            have hv1 : ¬ U₁ v := fun kv => (ex1 v u kv (G.symm huv)).elim nu1 (fun h => h.elim nuc huw1)
            have h_u : (if U₂ u ∨ U₃ u then 1 else 2) ≤ (if U₂ u then 1 else 0) + (if U₃ u then 1 else 0) + 2 * (if Mid u then 1 else 0) := by
              by_cases u2 : U₂ u; · simp only [if_pos (Or.inl u2), if_pos u2]; omega
              by_cases u3 : U₃ u; · simp only [if_pos (Or.inr u3), if_pos u3]; omega
              have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, nu1, u2, u3, nuc⟩
              simp only [if_neg (not_or.2 ⟨u2, u3⟩), if_pos hm]; omega
            simp only [if_neg nu1, if_neg hv1, if_neg nuc] at de1 dbc hu_drop hv_rise
            by_cases u23 : U₂ u ∨ U₃ u
            · have : U₁ u ∨ U₂ u ∨ U₃ u := .inr u23
              simp only [if_pos this] at hv_rise; simp only [if_pos u23] at h_u; omega
            · have : ¬ (U₁ u ∨ U₂ u ∨ U₃ u) := fun h => h.elim nu1 u23
              simp only [if_neg this] at hv_rise; simp only [if_neg u23] at h_u; omega)
          (hM1.less fun x => by dsimp only [M1]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _)
        exact hM1'.less fun x => by dsimp only [M1]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _
      · -- `M2` (`Ui = U₂, wi = w₂, Rest = e1 + e3 + 2 * Em`)
        have hM2' := sim_upd U₂ w₂ a₂ (fun B => e1 B + e3 B + 2 * Em B) hc.2.2.2.2.2.2.1 hc.2.2.1.symm
          (fun k => (hsub2 _ k).2.2.1 rfl) huw2 ex2 (fun nu2 e => by
            subst v
            by_cases u1 : U₁ u
            · rcases ex1 u w₂ u1 huv with h | h | h
              · exact (hsub1 _ h).2.2.1 rfl
              · exact hc.2.2.1 h.symm
              · exact dw₁₂.symm h
            by_cases u3 : U₃ u
            · rcases ex3 u w₂ u3 huv with h | h | h
              · exact (hsub3 _ h).2.2.1 rfl
              · exact hc.2.2.1 h.symm
              · exact dw₂₄ h
            rcases exMid u w₂ hur huw1 huw2 huw3 huw4 u1 nu2 u3 huv with h | h
            · exact h.2.2.1 rfl
            · exact dw₂₃ h)
          (fun hu2' => by
            have n1 : ¬ U₁ u := fun k => disj12 u k hu2'; have n3 := disj23 u hu2'; have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 hu2'
            have hv_n : ¬ U₁ v ∧ ¬ U₃ v ∧ ¬ Mid v := by
              rcases ex2 u v hu2' huv with hv2 | e | e
              · exact ⟨fun k => disj12 v k hv2, disj23 v hv2, fun m => m.2.2.2.2.2.2.1 hv2⟩
              · subst v; exact ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2, fun m => m.2.2.2.2.2.2.2.2 rfl⟩
              · subst v; exact ⟨fun k => (hsub1 _ k).2.2.1 rfl, fun k => (hsub3 _ k).2.2.1 rfl, fun m => m.2.2.1 rfl⟩
            simp only [if_neg n1, if_neg n3, if_neg nm, if_neg hv_n.1, if_neg hv_n.2.1, if_neg hv_n.2.2] at de1 de3 dEm; omega)
          (fun huc hv2 => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            have n1 : ¬ U₁ v := fun k => disj12 v k hv2; have n3 := disj23 v hv2; have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 hv2
            simp only [if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.2, if_neg nm, if_neg n1, if_neg n3, if_neg nmv] at de1 de3 dEm; omega)
          (fun huc _ => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            have h12 : (if U₁ v then 1 else 0) + (if U₃ v then 1 else 0) + 2 * (if Mid v then 1 else 0) ≤ 2 := by
              by_cases v1 : U₁ v
              · have n3 := disj13 v v1; have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.1 v1
                simp only [if_pos v1, if_neg n3, if_neg nmv]; omega
              by_cases v3 : U₃ v
              · have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.2.2.1 v3
                simp only [if_neg v1, if_pos v3, if_neg nmv]; omega
              simp only [if_neg v1, if_neg v3]; split <;> omega
            simp only [if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.2, if_neg nm] at de1 de3 dEm; omega)
          (fun nu2 nuc => by
            have hv2 : ¬ U₂ v := fun kv => (ex2 v u kv (G.symm huv)).elim nu2 (fun h => h.elim nuc huw2)
            have h_u : (if U₁ u ∨ U₃ u then 1 else 2) ≤ (if U₁ u then 1 else 0) + (if U₃ u then 1 else 0) + 2 * (if Mid u then 1 else 0) := by
              by_cases u1 : U₁ u; · simp only [if_pos (Or.inl u1), if_pos u1]; omega
              by_cases u3 : U₃ u; · simp only [if_pos (Or.inr u3), if_pos u3]; omega
              have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, u1, nu2, u3, nuc⟩
              simp only [if_neg (not_or.2 ⟨u1, u3⟩), if_pos hm]; omega
            simp only [if_neg nu2, if_neg hv2, if_neg nuc] at de2 dbc hu_drop hv_rise
            by_cases u13 : U₁ u ∨ U₃ u
            · have : U₁ u ∨ U₂ u ∨ U₃ u := u13.elim .inl (fun h => .inr (.inr h))
              simp only [if_pos this] at hv_rise; simp only [if_pos u13] at h_u; omega
            · have : ¬ (U₁ u ∨ U₂ u ∨ U₃ u) := fun h => h.elim (fun a => u13 (.inl a)) (fun h' => h'.elim nu2 (fun b => u13 (.inr b)))
              simp only [if_neg this] at hv_rise; simp only [if_neg u13] at h_u; omega)
          (hM2.less fun x => by dsimp only [M2]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _)
        exact hM2'.less fun x => by dsimp only [M2]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _
      · -- `M3` (`Ui = U₃, wi = w₄, Rest = e1 + e2 + 2 * Em`)
        have hM3' := sim_upd U₃ w₄ a₃ (fun B => e1 B + e2 B + 2 * Em B) hc.2.2.2.2.2.2.2 hc.2.2.2.2.1.symm
          (fun k => (hsub3 _ k).2.2.2.2 rfl) huw4 ex3 (fun nu3 e => by
            subst v
            by_cases u1 : U₁ u
            · rcases ex1 u w₄ u1 huv with h | h | h
              · exact (hsub1 _ h).2.2.2.2 rfl
              · exact hc.2.2.2.2.1 h.symm
              · exact dw₁₄.symm h
            by_cases u2 : U₂ u
            · rcases ex2 u w₄ u2 huv with h | h | h
              · exact (hsub2 _ h).2.2.2.2 rfl
              · exact hc.2.2.2.2.1 h.symm
              · exact dw₂₄.symm h
            rcases exMid u w₄ hur huw1 huw2 huw3 huw4 u1 u2 nu3 huv with h | h
            · exact h.2.2.2.2 rfl
            · exact dw₃₄.symm h)
          (fun hu3 => by
            have n1 : ¬ U₁ u := fun k => disj13 u k hu3; have n2 : ¬ U₂ u := fun k => disj23 u k hu3
            have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 hu3
            have hv_n : ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ Mid v := by
              rcases ex3 u v hu3 huv with hv3 | e | e
              · exact ⟨fun k => disj13 v k hv3, fun k => disj23 v k hv3, fun m => m.2.2.2.2.2.2.2.1 hv3⟩
              · subst v; exact ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, fun m => m.2.2.2.2.2.2.2.2 rfl⟩
              · subst v; exact ⟨fun k => (hsub1 _ k).2.2.2.2 rfl, fun k => (hsub2 _ k).2.2.2.2 rfl, fun m => m.2.2.2.2.1 rfl⟩
            simp only [if_neg n1, if_neg n2, if_neg nm, if_neg hv_n.1, if_neg hv_n.2.1, if_neg hv_n.2.2] at de1 de2 dEm; omega)
          (fun huc hv3 => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            have n1 : ¬ U₁ v := fun k => disj13 v k hv3; have n2 : ¬ U₂ v := fun k => disj23 v k hv3
            have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.2.2.1 hv3
            simp only [if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.1, if_neg nm, if_neg n1, if_neg n2, if_neg nmv] at de1 de2 dEm; omega)
          (fun huc _ => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2 rfl
            have h12 : (if U₁ v then 1 else 0) + (if U₂ v then 1 else 0) + 2 * (if Mid v then 1 else 0) ≤ 2 := by
              by_cases v1 : U₁ v
              · have n2 := disj12 v v1; have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.1 v1
                simp only [if_pos v1, if_neg n2, if_neg nmv]; omega
              by_cases v2 : U₂ v
              · have nmv : ¬ Mid v := fun m => m.2.2.2.2.2.2.1 v2
                simp only [if_neg v1, if_pos v2, if_neg nmv]; omega
              simp only [if_neg v1, if_neg v2]; split <;> omega
            simp only [if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.1, if_neg nm] at de1 de2 dEm; omega)
          (fun nu3 nuc => by
            have hv3 : ¬ U₃ v := fun kv => (ex3 v u kv (G.symm huv)).elim nu3 (fun h => h.elim nuc huw4)
            have h_u : (if U₁ u ∨ U₂ u then 1 else 2) ≤ (if U₁ u then 1 else 0) + (if U₂ u then 1 else 0) + 2 * (if Mid u then 1 else 0) := by
              by_cases u1 : U₁ u; · simp only [if_pos (Or.inl u1), if_pos u1]; omega
              by_cases u2 : U₂ u; · simp only [if_pos (Or.inr u2), if_pos u2]; omega
              have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, u1, u2, nu3, nuc⟩
              simp only [if_neg (not_or.2 ⟨u1, u2⟩), if_pos hm]; omega
            simp only [if_neg nu3, if_neg hv3, if_neg nuc] at de3 dbc hu_drop hv_rise
            by_cases u12 : U₁ u ∨ U₂ u
            · have : U₁ u ∨ U₂ u ∨ U₃ u := u12.elim .inl (fun h => .inr (.inl h))
              simp only [if_pos this] at hv_rise; simp only [if_pos u12] at h_u; omega
            · have : ¬ (U₁ u ∨ U₂ u ∨ U₃ u) := fun h => h.elim (fun a => u12 (.inl a)) (fun h' => h'.elim (fun b => u12 (.inr b)) nu3)
              simp only [if_neg this] at hv_rise; simp only [if_neg u12] at h_u; omega)
          (hM3.less fun x => by dsimp only [M3]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _)
        exact hM3'.less fun x => by dsimp only [M3]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).2.1; omega

/-- **Two-cut trio contradiction (`two_cut_trio_contradiction`):**
    On an `UpN G r` graph with 4 empty sites `{w₁, w₂, w₃, w₄}`, suppose `c ≠ y₂` (both in `O \ (U₁ ∪ U₂ ∪ U₃)`)
    serve as single odd exits for `U₁` (`c`, door `w₁`), `U₃` (`c`, door `w₄`, 2 pairs `P₃`),
    and `U₂` (`y₂`, door `w₂`), while `Mid := O \ (U₁ ∪ U₂ ∪ U₃ ∪ {c, y₂})` (and `c, y₂`) miss `r, w₁, w₂, w₄`
    (all of `c, y₂, Mid` MAY touch `w₃`, and `w₃` may even touch `r`!).
    If `U₁ ⊞ single a₁ 2 ⊞ single c 2` fails `w₁ (2)`, `U₂ ⊞ single a₂ 2 ⊞ single y₂ 2` fails `w₂ (2)`,
    and `U₃ ⊞ P₃ ⊞ single c 1` fails `w₄ (2)`, then `False`! -/
theorem two_cut_trio_contradiction (up : UpN G r)
    {w₁ w₂ w₃ w₄ c y₂ a₁ a₂ : V} {U₁ U₂ U₃ : V → Prop} {P₃ : Board V}
    (dw₁₂ : w₁ ≠ w₂) (dw₁₃ : w₁ ≠ w₃) (dw₁₄ : w₁ ≠ w₄) (dw₂₃ : w₂ ≠ w₃) (dw₂₄ : w₂ ≠ w₄) (dw₃₄ : w₃ ≠ w₄)
    (wr₁ : w₁ ≠ r) (wr₂ : w₂ ≠ r) (wr₃ : w₃ ≠ r) (wr₄ : w₄ ≠ r) (dcy : c ≠ y₂)
    (hsub1 : ∀ v, U₁ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub2 : ∀ v, U₂ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hsub3 : ∀ v, U₃ v → v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄)
    (hc : c ≠ r ∧ c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ w₃ ∧ c ≠ w₄ ∧ ¬ U₁ c ∧ ¬ U₂ c ∧ ¬ U₃ c)
    (hy2 : y₂ ≠ r ∧ y₂ ≠ w₁ ∧ y₂ ≠ w₂ ∧ y₂ ≠ w₃ ∧ y₂ ≠ w₄ ∧ ¬ U₁ y₂ ∧ ¬ U₂ y₂ ∧ ¬ U₃ y₂)
    (disj12 : ∀ v, U₁ v → ¬ U₂ v) (disj13 : ∀ v, U₁ v → ¬ U₃ v) (disj23 : ∀ v, U₂ v → ¬ U₃ v)
    (ha1 : U₁ a₁) (ha2 : U₂ a₂)
    (hP3_supp : ∀ v, 1 ≤ P₃ v → U₃ v) (hP3_four : mass G P₃ = 4) (hP3_ev : ∀ v, P₃ v % 2 = 0)
    (ex1 : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ v = c ∨ v = w₁)
    (ex2 : ∀ u v, U₂ u → G.adj u v → U₂ v ∨ v = y₂ ∨ v = w₂)
    (ex3 : ∀ u v, U₃ u → G.adj u v → U₃ v ∨ v = c ∨ v = w₄)
    (exMid : ∀ u v, u ≠ r → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → u ≠ w₄ → ¬ U₁ u → ¬ U₂ u → ¬ U₃ u → G.adj u v →
      (v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄) ∨ v = w₃)
    (hno1 : ¬ Delivers G (onSet U₁ ⊞ single a₁ 2 ⊞ single c 2) w₁ 2)
    (hno2 : ¬ Delivers G (onSet U₂ ⊞ single a₂ 2 ⊞ single y₂ 2) w₂ 2)
    (hno3_4 : ¬ Delivers G (onSet U₃ ⊞ P₃ ⊞ single c 1) w₄ 2) : False := by
  classical
  let Zero : V → Prop := fun v => v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = c ∨ v = y₂
  let Mid : V → Prop := fun v =>
    v ≠ r ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v ∧ v ≠ c ∧ v ≠ y₂
  let L : Board V := fun v => (if Zero v then 0 else 1) + single a₁ 1 v + single a₂ 2 v + P₃ v
  have hmassL : mass G L = G.order := by
    have hZ : sites G Zero = 7 := by
      have hsplit : total G.verts (fun v => if Zero v then 1 else 0) =
          total G.verts (fun v => (if v = r then 1 else 0) + (if v = w₁ then 1 else 0) +
            (if v = w₂ then 1 else 0) + (if v = w₃ then 1 else 0) + (if v = w₄ then 1 else 0) +
            (if v = c then 1 else 0) + (if v = y₂ then 1 else 0)) :=
        total_congr fun v _ => by
          by_cases e0 : v = r; · subst v; simp [Zero, wr₁.symm, wr₂.symm, wr₃.symm, wr₄.symm, hc.1.symm, hy2.1.symm]
          by_cases e1 : v = w₁; · subst v; simp [Zero, wr₁, dw₁₂, dw₁₃, dw₁₄, hc.2.1.symm, hy2.2.1.symm]
          by_cases e2 : v = w₂; · subst v; simp [Zero, wr₂, dw₁₂.symm, dw₂₃, dw₂₄, hc.2.2.1.symm, hy2.2.2.1.symm]
          by_cases e3 : v = w₃; · subst v; simp [Zero, wr₃, dw₁₃.symm, dw₂₃.symm, dw₃₄, hc.2.2.2.1.symm, hy2.2.2.2.1.symm]
          by_cases e4 : v = w₄; · subst v; simp [Zero, wr₄, dw₁₄.symm, dw₂₄.symm, dw₃₄.symm, hc.2.2.2.2.1.symm, hy2.2.2.2.2.1.symm]
          by_cases e5 : v = c; · subst v; simp [Zero, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, dcy]
          by_cases e6 : v = y₂; · subst v; simp [Zero, hy2.1, hy2.2.1, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2.1, dcy.symm]
          simp [Zero, e0, e1, e2, e3, e4, e5, e6]
      unfold sites
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans
        (hsplit.trans (by simp only [total_add, total_ite_eq G.nodup (G.complete _)]))
    have hcomp : total G.verts (fun v => if Zero v then 0 else 1) + sites G Zero = G.order := by
      unfold sites; rw [← total_add]
      exact (total_congr fun v _ => by by_cases h : Zero v <;> simp [h]).trans total_ones_6a
    unfold mass at hP3_four ⊢
    change total G.verts (fun v => (if Zero v then 0 else 1) + single a₁ 1 v + single a₂ 2 v + P₃ v) = G.order
    rw [total_add, total_add, total_add]
    have m1 : total G.verts (single a₁ 1) = 1 := mass_single (G := G) a₁ 1
    have m2 : total G.verts (single a₂ 2) = 2 := mass_single (G := G) a₂ 2
    omega
  have hsol : Solves G L r := up L (by omega)
  let f1 : V → Nat → Nat := fun x n => if U₁ x then n / 2 else 0
  let f2 : V → Nat → Nat := fun x n => if U₂ x then n / 2 else 0
  let f3 : V → Nat → Nat := fun x n => if U₃ x then n / 2 else 0
  let fm : V → Nat → Nat := fun x n => if Mid x then n - 1 else 0
  let e1 : Board V → Nat := fun B => total G.verts (fun x => f1 x (B x))
  let S2 : Board V → Nat := fun B => total G.verts (fun x => f2 x (B x))
  let e3 : Board V → Nat := fun B => total G.verts (fun x => f3 x (B x))
  let Em : Board V → Nat := fun B => total G.verts (fun x => fm x (B x))
  let e13 : Board V → Nat := fun B => e1 B + e3 B + B c
  let e2 : Board V → Nat := fun B => S2 B + B y₂
  let Iall : Board V → Nat := fun B => e13 B / 2 + e2 B / 2 + Em B + B w₃
  let M1 : Board V → Board V := fun B v =>
    if U₁ v ∨ v = w₁ then B v else if v = c then B c + e3 B + 2 * (e2 B / 2 + Em B) else 0
  let M2 : Board V → Board V := fun B v =>
    if U₂ v ∨ v = w₂ then B v else if v = y₂ then B y₂ + 2 * (e13 B / 2 + Em B) else 0
  let M3 : Board V → Board V := fun B v =>
    if U₃ v ∨ v = w₄ then B v else if v = c then B c + e1 B + 2 * (e2 B / 2 + Em B) else 0
  have ha12 : a₁ ≠ a₂ := fun e => disj12 a₁ ha1 (e ▸ ha2)
  have hP3_0 : ∀ v, ¬ U₃ v → P₃ v = 0 := fun v nu => Classical.byContradiction fun h => nu (hP3_supp v (by omega))
  have hinv : ∀ B, Reach G L B →
      Iall B ≤ 1 ∧ B r = 0 ∧
      Can G (onSet U₁ ⊞ single a₁ 2 ⊞ single c 2) (M1 B) ∧
      Can G (onSet U₂ ⊞ single a₂ 2 ⊞ single y₂ 2) (M2 B) ∧
      Can G (onSet U₃ ⊞ P₃ ⊞ single c 1) (M3 B) := by
    intro B hr
    induction hr with
    | refl =>
      have hnz : ∀ v, (U₁ v ∨ U₂ v ∨ U₃ v ∨ Mid v) → ¬ Zero v := fun v hv z => by
        rcases z with e | e | e | e | e | e | e <;> subst v <;> rcases hv with h | h | h | h
        · exact (hsub1 _ h).1 rfl
        · exact (hsub2 _ h).1 rfl
        · exact (hsub3 _ h).1 rfl
        · exact h.1 rfl
        · exact (hsub1 _ h).2.1 rfl
        · exact (hsub2 _ h).2.1 rfl
        · exact (hsub3 _ h).2.1 rfl
        · exact h.2.1 rfl
        · exact (hsub1 _ h).2.2.1 rfl
        · exact (hsub2 _ h).2.2.1 rfl
        · exact (hsub3 _ h).2.2.1 rfl
        · exact h.2.2.1 rfl
        · exact (hsub1 _ h).2.2.2.1 rfl
        · exact (hsub2 _ h).2.2.2.1 rfl
        · exact (hsub3 _ h).2.2.2.1 rfl
        · exact h.2.2.2.1 rfl
        · exact (hsub1 _ h).2.2.2.2 rfl
        · exact (hsub2 _ h).2.2.2.2 rfl
        · exact (hsub3 _ h).2.2.2.2 rfl
        · exact h.2.2.2.2.1 rfl
        · exact hc.2.2.2.2.2.1 h
        · exact hc.2.2.2.2.2.2.1 h
        · exact hc.2.2.2.2.2.2.2 h
        · exact h.2.2.2.2.2.2.2.2.1 rfl
        · exact hy2.2.2.2.2.2.1 h
        · exact hy2.2.2.2.2.2.2.1 h
        · exact hy2.2.2.2.2.2.2.2 h
        · exact h.2.2.2.2.2.2.2.2.2 rfl
      have hLz : ∀ v, Zero v → L v = 0 := fun v z => by
        have n1 : v ≠ a₁ := fun e => hnz a₁ (.inl ha1) (e ▸ z)
        have n2 : v ≠ a₂ := fun e => hnz a₂ (.inr (.inl ha2)) (e ▸ z)
        have n3 : ¬ U₃ v := fun k => hnz v (.inr (.inr (.inl k))) z
        simp [L, z, single, n1, n2, hP3_0 v n3]
      have he1_1 : e1 L = 1 := by
        have h : e1 L = total G.verts (fun v => if v = a₁ then 1 else 0) :=
          total_congr fun v _ => by
            by_cases e : v = a₁
            · subst v; simp [f1, L, ha1, hnz a₁ (.inl ha1), single, ha12, hP3_0 a₁ (disj13 a₁ ha1)]
            · by_cases u1 : U₁ v
              · have n2 : v ≠ a₂ := fun e2 => disj12 v u1 (e2 ▸ ha2)
                simp [f1, L, u1, hnz v (.inl u1), single, e, n2, hP3_0 v (disj13 v u1)]
              · simp [f1, u1, e]
        rw [h, total_ite_eq G.nodup (G.complete a₁) 1]
      have hS2_1 : S2 L = 1 := by
        have h : S2 L = total G.verts (fun v => if v = a₂ then 1 else 0) :=
          total_congr fun v _ => by
            by_cases e : v = a₂
            · subst v; simp [f2, L, ha2, hnz a₂ (.inr (.inl ha2)), single, ha12.symm, hP3_0 a₂ (disj23 a₂ ha2)]
            · by_cases u2 : U₂ v
              · have n1 : v ≠ a₁ := fun e1 => disj12 v (e1 ▸ ha1) u2
                simp [f2, L, u2, hnz v (.inr (.inl u2)), single, e, n1, hP3_0 v (disj23 v u2)]
              · simp [f2, u2, e]
        rw [h, total_ite_eq G.nodup (G.complete a₂) 1]
      have he3_2 : e3 L = 2 := by
        have h : e3 L = total G.verts (fun v => P₃ v / 2) :=
          total_congr fun v _ => by
            by_cases u3 : U₃ v
            · have n1 : v ≠ a₁ := fun e1 => disj13 v (e1 ▸ ha1) u3
              have n2 : v ≠ a₂ := fun e2 => disj23 v (e2 ▸ ha2) u3
              have ev := hP3_ev v
              simp only [f3, L, if_pos u3, if_neg (hnz v (.inr (.inr (.inl u3)))), single, if_neg n1, if_neg n2]
              omega
            · simp [f3, u3, hP3_0 v u3]
        rw [h]; exact half_four_6a hP3_four hP3_ev
      have hEm_0 : Em L = 0 := by
        have h : Em L = total G.verts (fun _ => 0) := total_congr fun v _ => by
          by_cases m : Mid v
          · have n1 : v ≠ a₁ := fun e => m.2.2.2.2.2.1 (e ▸ ha1)
            have n2 : v ≠ a₂ := fun e => m.2.2.2.2.2.2.1 (e ▸ ha2)
            simp [fm, L, m, hnz v (.inr (.inr (.inr m))), single, n1, n2, hP3_0 v m.2.2.2.2.2.2.2.1]
          · simp [fm, m]
        rw [h, total_zero_6a]
      have hLc : L c = 0 := hLz c (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      have hLy2 : L y₂ = 0 := hLz y₂ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      have hLw3 : L w₃ = 0 := hLz w₃ (.inr (.inr (.inr (.inl rfl))))
      refine ⟨by dsimp only [Iall, e13, e2]; omega, hLz r (.inl rfl), ?_, ?_, ?_⟩
      · refine (Can.refl _).less fun v => ?_
        by_cases h : U₁ v ∨ v = w₁
        · simp only [M1, if_pos h]
          rcases h with u1 | e
          · have n2 : v ≠ a₂ := fun e2 => disj12 v u1 (e2 ▸ ha2)
            simp [L, addBoard, onSet, single, u1, hnz v (.inl u1), n2, hP3_0 v (disj13 v u1)]; split <;> omega
          · subst v; rw [hLz w₁ (.inr (.inl rfl))]; exact Nat.zero_le _
        · by_cases vc : v = c
          · subst v; simp only [M1, if_neg h, if_true, e2, hS2_1, hLy2, he3_2, hEm_0, hLc, addBoard, single]; omega
          · simp [M1, h, vc]
      · refine (Can.refl _).less fun v => ?_
        by_cases h : U₂ v ∨ v = w₂
        · simp only [M2, if_pos h]
          rcases h with u2 | e
          · have n1 : v ≠ a₁ := fun e1 => disj12 v (e1 ▸ ha1) u2
            simp [L, addBoard, onSet, single, u2, hnz v (.inr (.inl u2)), n1, hP3_0 v (disj23 v u2)]
          · subst v; rw [hLz w₂ (.inr (.inr (.inl rfl)))]; exact Nat.zero_le _
        · by_cases vy : v = y₂
          · subst v; simp only [M2, if_neg h, if_true, e13, he1_1, he3_2, hLc, hEm_0, hLy2, addBoard, single]; omega
          · simp [M2, h, vy]
      · refine (Can.refl _).less fun v => ?_
        by_cases h : U₃ v ∨ v = w₄
        · simp only [M3, if_pos h]
          rcases h with u3 | e
          · have n1 : v ≠ a₁ := fun e1 => disj13 v (e1 ▸ ha1) u3
            have n2 : v ≠ a₂ := fun e2 => disj23 v (e2 ▸ ha2) u3
            simp [L, addBoard, onSet, single, u3, hnz v (.inr (.inr (.inl u3))), n1, n2]
          · subst v; rw [hLz w₄ (.inr (.inr (.inr (.inr (.inl rfl)))))]; exact Nat.zero_le _
        · by_cases vc : v = c
          · subst v; simp only [M3, if_neg h, if_true, e2, hS2_1, hLy2, he1_1, hEm_0, hLc, addBoard, single]; omega
          · simp [M3, h, vc]
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with ⟨hI, hbr0, hM1, hM2, hM3⟩
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop hst
      have uv_ne : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hbw1 : B₁ w₁ ≤ 1 := Classical.byContradiction fun h => hno1 (Can.deliver.1 (hM1.less fun x => by
        by_cases e : x = w₁; · subst x; simp [M1, single]; omega
        · simp [single, e]))
      have hbw2 : B₁ w₂ ≤ 1 := Classical.byContradiction fun h => hno2 (Can.deliver.1 (hM2.less fun x => by
        by_cases e : x = w₂; · subst x; simp [M2, single]; omega
        · simp [single, e]))
      have hbw3 : B₁ w₃ ≤ 1 := by dsimp only [Iall] at hI; omega
      have hbw4 : B₁ w₄ ≤ 1 := Classical.byContradiction fun h => hno3_4 (Can.deliver.1 (hM3.less fun x => by
        by_cases e : x = w₄; · subst x; simp [M3, single]; omega
        · simp [single, e]))
      have hur : u ≠ r := fun e => by subst u; omega
      have huw1 : u ≠ w₁ := fun e => by subst u; omega
      have huw2 : u ≠ w₂ := fun e => by subst u; omega
      have huw3 : u ≠ w₃ := fun e => by subst u; omega
      have huw4 : u ≠ w₄ := fun e => by subst u; omega
      have hv_nr : v ≠ r := fun e => by
        subst v
        by_cases u1 : U₁ u
        · rcases ex1 u r u1 huv with h | h | h
          · exact (hsub1 _ h).1 rfl
          · exact hc.1 h.symm
          · exact wr₁ h.symm
        by_cases u2 : U₂ u
        · rcases ex2 u r u2 huv with h | h | h
          · exact (hsub2 _ h).1 rfl
          · exact hy2.1 h.symm
          · exact wr₂ h.symm
        by_cases u3 : U₃ u
        · rcases ex3 u r u3 huv with h | h | h
          · exact (hsub3 _ h).1 rfl
          · exact hc.1 h.symm
          · exact wr₄ h.symm
        rcases exMid u r hur huw1 huw2 huw3 huw4 u1 u2 u3 huv with h | h
        · exact h.1 rfl
        · exact wr₃ h.symm
      have hbr0' : hop B₁ u v r = 0 := by simp [hop, Ne.symm hv_nr, Ne.symm hur, hbr0]
      have de1 : e1 (hop B₁ u v) + (if U₁ u then 1 else 0) ≤ e1 B₁ + (if U₁ v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne f1
        have hfu : f1 u (B₁ u - 2) + (if U₁ u then 1 else 0) ≤ f1 u (B₁ u) := by by_cases h : U₁ u <;> simp [f1, h] <;> omega
        have hfv : f1 v (B₁ v + 1) ≤ f1 v (B₁ v) + (if U₁ v then 1 else 0) := by by_cases h : U₁ v <;> simp [f1, h] <;> omega
        dsimp only [e1]; omega
      have dS2 : S2 (hop B₁ u v) + (if U₂ u then 1 else 0) ≤ S2 B₁ + (if U₂ v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne f2
        have hfu : f2 u (B₁ u - 2) + (if U₂ u then 1 else 0) ≤ f2 u (B₁ u) := by by_cases h : U₂ u <;> simp [f2, h] <;> omega
        have hfv : f2 v (B₁ v + 1) ≤ f2 v (B₁ v) + (if U₂ v then 1 else 0) := by by_cases h : U₂ v <;> simp [f2, h] <;> omega
        dsimp only [S2]; omega
      have de3 : e3 (hop B₁ u v) + (if U₃ u then 1 else 0) ≤ e3 B₁ + (if U₃ v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne f3
        have hfu : f3 u (B₁ u - 2) + (if U₃ u then 1 else 0) ≤ f3 u (B₁ u) := by by_cases h : U₃ u <;> simp [f3, h] <;> omega
        have hfv : f3 v (B₁ v + 1) ≤ f3 v (B₁ v) + (if U₃ v then 1 else 0) := by by_cases h : U₃ v <;> simp [f3, h] <;> omega
        dsimp only [e3]; omega
      have dEm : Em (hop B₁ u v) + (if Mid u then 1 else 0) ≤ Em B₁ + (if Mid v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne fm
        have hfu : fm u (B₁ u - 2) + (if Mid u then 1 else 0) ≤ fm u (B₁ u) := by by_cases h : Mid u <;> simp [fm, h] <;> omega
        have hfv : fm v (B₁ v + 1) ≤ fm v (B₁ v) + (if Mid v then 1 else 0) := by by_cases h : Mid v <;> simp [fm, h] <;> omega
        dsimp only [Em]; omega
      have dbc : hop B₁ u v c + (if u = c then 2 else 0) = B₁ c + (if v = c then 1 else 0) := by
        by_cases e1' : u = c; · subst u; simp [hop, uv_ne.symm]; omega
        by_cases e2' : v = c; · subst v; simp [hop, e1', Ne.symm e1']
        simp [hop, e1', Ne.symm e1', e2', Ne.symm e2']
      have dby : hop B₁ u v y₂ + (if u = y₂ then 2 else 0) = B₁ y₂ + (if v = y₂ then 1 else 0) := by
        by_cases e1' : u = y₂; · subst u; simp [hop, uv_ne.symm]; omega
        by_cases e2' : v = y₂; · subst v; simp [hop, e1', Ne.symm e1']
        simp [hop, e1', Ne.symm e1', e2', Ne.symm e2']
      have dbw3 : hop B₁ u v w₃ = B₁ w₃ + (if v = w₃ then 1 else 0) := by
        by_cases e : v = w₃; · subst v; simp [hop, huw3, Ne.symm huw3]
        simp [hop, huw3, Ne.symm huw3, e, Ne.symm e]
      have de13 : e13 (hop B₁ u v) + (if U₁ u ∨ U₃ u then 1 else if u = c then 2 else 0) ≤
          e13 B₁ + (if U₁ v ∨ U₃ v ∨ v = c then 1 else 0) := by
        have ndu : ¬ (U₁ u ∧ U₃ u) := fun h => disj13 u h.1 h.2
        have nduc1 : ¬ (U₁ u ∧ u = c) := fun h => hc.2.2.2.2.2.1 (h.2 ▸ h.1)
        have nduc3 : ¬ (U₃ u ∧ u = c) := fun h => hc.2.2.2.2.2.2.2 (h.2 ▸ h.1)
        have ndv : ¬ (U₁ v ∧ U₃ v) := fun h => disj13 v h.1 h.2
        have ndvc1 : ¬ (U₁ v ∧ v = c) := fun h => hc.2.2.2.2.2.1 (h.2 ▸ h.1)
        have ndvc3 : ¬ (U₃ v ∧ v = c) := fun h => hc.2.2.2.2.2.2.2 (h.2 ▸ h.1)
        have h1 : (if U₁ u ∨ U₃ u then 1 else if u = c then 2 else 0) =
            (if U₁ u then 1 else 0) + (if U₃ u then 1 else 0) + (if u = c then 2 else 0) := by
          by_cases a : U₁ u
          · have b : ¬ U₃ u := fun k => ndu ⟨a, k⟩; have d : u ≠ c := fun k => nduc1 ⟨a, k⟩
            simp only [if_pos (Or.inl a), if_pos a, if_neg b, if_neg d]
          by_cases b : U₃ u
          · have d : u ≠ c := fun k => nduc3 ⟨b, k⟩
            simp only [if_pos (Or.inr b), if_neg a, if_pos b, if_neg d]
          by_cases d : u = c
          · simp only [if_neg (not_or.2 ⟨a, b⟩), if_neg a, if_neg b, if_pos d]
          · simp only [if_neg (not_or.2 ⟨a, b⟩), if_neg a, if_neg b, if_neg d]
        have h2 : (if U₁ v ∨ U₃ v ∨ v = c then 1 else 0) =
            (if U₁ v then 1 else 0) + (if U₃ v then 1 else 0) + (if v = c then 1 else 0) := by
          by_cases a : U₁ v
          · have b : ¬ U₃ v := fun k => ndv ⟨a, k⟩; have d : v ≠ c := fun k => ndvc1 ⟨a, k⟩
            simp only [if_pos (Or.inl a), if_pos a, if_neg b, if_neg d]
          by_cases b : U₃ v
          · have d : v ≠ c := fun k => ndvc3 ⟨b, k⟩
            simp only [if_pos (Or.inr (Or.inl b)), if_neg a, if_pos b, if_neg d]
          by_cases d : v = c
          · simp only [if_pos (Or.inr (Or.inr d)), if_neg a, if_neg b, if_pos d]
          · simp only [if_neg (not_or.2 ⟨a, not_or.2 ⟨b, d⟩⟩), if_neg a, if_neg b, if_neg d]
        dsimp only [e13]; rw [h1, h2]; omega
      have de2 : e2 (hop B₁ u v) + (if U₂ u then 1 else if u = y₂ then 2 else 0) ≤
          e2 B₁ + (if U₂ v ∨ v = y₂ then 1 else 0) := by
        have ndu : ¬ (U₂ u ∧ u = y₂) := fun h => hy2.2.2.2.2.2.2.1 (h.2 ▸ h.1)
        have ndv : ¬ (U₂ v ∧ v = y₂) := fun h => hy2.2.2.2.2.2.2.1 (h.2 ▸ h.1)
        have h1 : (if U₂ u then 1 else if u = y₂ then 2 else 0) = (if U₂ u then 1 else 0) + (if u = y₂ then 2 else 0) := by
          by_cases a : U₂ u <;> by_cases b : u = y₂
          · exact absurd ⟨a, b⟩ ndu
          · simp only [if_pos a, if_neg b]
          · simp only [if_neg a, if_pos b]
          · simp only [if_neg a, if_neg b]
        have h2 : (if U₂ v ∨ v = y₂ then 1 else 0) = (if U₂ v then 1 else 0) + (if v = y₂ then 1 else 0) := by
          by_cases a : U₂ v <;> by_cases b : v = y₂
          · exact absurd ⟨a, b⟩ ndv
          · simp only [if_pos (Or.inl a), if_pos a, if_neg b]
          · simp only [if_pos (Or.inr b), if_neg a, if_pos b]
          · simp only [if_neg (not_or.2 ⟨a, b⟩), if_neg a, if_neg b]
        dsimp only [e2]; rw [h1, h2]; omega
      -- Disjointness of `v` across the 4 buckets `{U₁ ∪ U₃ ∪ {c}}, {U₂ ∪ {y₂}}, {Mid}, {w₃}`!
      have hv_4 : (if U₁ v ∨ U₃ v ∨ v = c then 1 else 0) + (if U₂ v ∨ v = y₂ then 1 else 0) +
          (if Mid v then 1 else 0) + (if v = w₃ then 1 else 0) ≤ 1 := by
        by_cases a : U₁ v ∨ U₃ v ∨ v = c
        · have b : ¬ (U₂ v ∨ v = y₂) := fun h => a.elim
            (fun k => h.elim (disj12 v k) (fun e => hy2.2.2.2.2.2.1 (e ▸ k)))
            (fun a' => a'.elim (fun k => h.elim (fun k2 => disj23 v k2 k) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ k)))
              (fun e => h.elim (fun k2 => hc.2.2.2.2.2.2.1 (e ▸ k2)) (fun e2 => dcy (e.symm.trans e2))))
          have m : ¬ Mid v := fun mv => a.elim mv.2.2.2.2.2.1 (fun a' => a'.elim mv.2.2.2.2.2.2.2.1 mv.2.2.2.2.2.2.2.2.1)
          have nw : v ≠ w₃ := fun e => a.elim (fun k => (hsub1 _ k).2.2.2.1 e)
            (fun a' => a'.elim (fun k => (hsub3 _ k).2.2.2.1 e) (fun ec => hc.2.2.2.1 (ec.symm.trans e)))
          simp only [if_pos a, if_neg b, if_neg m, if_neg nw]; omega
        by_cases b : U₂ v ∨ v = y₂
        · have m : ¬ Mid v := fun mv => b.elim mv.2.2.2.2.2.2.1 mv.2.2.2.2.2.2.2.2.2
          have nw : v ≠ w₃ := fun e => b.elim (fun k => (hsub2 _ k).2.2.2.1 e) (fun ey => hy2.2.2.2.1 (ey.symm.trans e))
          simp only [if_neg a, if_pos b, if_neg m, if_neg nw]; omega
        by_cases m : Mid v
        · simp only [if_neg a, if_neg b, if_pos m, if_neg m.2.2.2.1]; omega
        · simp only [if_neg a, if_neg b, if_neg m]; split <;> omega
      -- Update `Iall ≤ 1`!
      have hI' : Iall (hop B₁ u v) ≤ 1 := by
        dsimp only [Iall] at hI ⊢
        by_cases hu1 : U₁ u
        · have n2 := disj12 u hu1; have nm : ¬ Mid u := fun m => m.2.2.2.2.2.1 hu1
          have nuy : u ≠ y₂ := fun e => hy2.2.2.2.2.2.1 (e ▸ hu1)
          have hvn : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v ∧ v ≠ w₃ := by
            rcases ex1 u v hu1 huv with hv1 | e | e
            · exact ⟨fun h => h.elim (disj12 v hv1) (fun e => hy2.2.2.2.2.2.1 (e ▸ hv1)), fun m => m.2.2.2.2.2.1 hv1, (hsub1 _ hv1).2.2.2.1⟩
            · subst v; exact ⟨fun h => h.elim hc.2.2.2.2.2.2.1 dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl, hc.2.2.2.1⟩
            · subst v; exact ⟨fun h => h.elim (fun k => (hsub2 _ k).2.1 rfl) hy2.2.1.symm, fun m => m.2.1 rfl, dw₁₃⟩
          simp only [if_pos (Or.inl hu1), if_neg n2, if_neg nuy, if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de13 de2 dEm dbw3
          split at de13 <;> omega
        by_cases hu2' : U₂ u
        · have n13 : ¬ (U₁ u ∨ U₃ u) := fun h => h.elim (fun k => disj12 u k hu2') (disj23 u hu2')
          have nuc : u ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ hu2')
          have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 hu2'
          have hvn : ¬ (U₁ v ∨ U₃ v ∨ v = c) ∧ ¬ Mid v ∧ v ≠ w₃ := by
            rcases ex2 u v hu2' huv with hv2 | e | e
            · exact ⟨fun h => h.elim (fun k => disj12 v k hv2) (fun h' => h'.elim (disj23 v hv2) (fun e => hc.2.2.2.2.2.2.1 (e ▸ hv2))),
                fun m => m.2.2.2.2.2.2.1 hv2, (hsub2 _ hv2).2.2.2.1⟩
            · subst v; exact ⟨fun h => h.elim hy2.2.2.2.2.2.1 (fun h' => h'.elim hy2.2.2.2.2.2.2.2 dcy.symm),
                fun m => m.2.2.2.2.2.2.2.2.2 rfl, hy2.2.2.2.1⟩
            · subst v; exact ⟨fun h => h.elim (fun k => (hsub1 _ k).2.2.1 rfl) (fun h' => h'.elim (fun k => (hsub3 _ k).2.2.1 rfl) hc.2.2.1.symm),
                fun m => m.2.2.1 rfl, dw₂₃⟩
          simp only [if_neg n13, if_neg nuc, if_pos hu2', if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de13 de2 dEm dbw3
          split at de2 <;> omega
        by_cases hu3 : U₃ u
        · have n2 : ¬ U₂ u := fun k => disj23 u k hu3; have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 hu3
          have nuy : u ≠ y₂ := fun e => hy2.2.2.2.2.2.2.2 (e ▸ hu3)
          have hvn : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v ∧ v ≠ w₃ := by
            rcases ex3 u v hu3 huv with hv3 | e | e
            · exact ⟨fun h => h.elim (fun k => disj23 v k hv3) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ hv3)), fun m => m.2.2.2.2.2.2.2.1 hv3, (hsub3 _ hv3).2.2.2.1⟩
            · subst v; exact ⟨fun h => h.elim hc.2.2.2.2.2.2.1 dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl, hc.2.2.2.1⟩
            · subst v; exact ⟨fun h => h.elim (fun k => (hsub2 _ k).2.2.2.2 rfl) hy2.2.2.2.2.1.symm, fun m => m.2.2.2.2.1 rfl, dw₃₄.symm⟩
          simp only [if_pos (Or.inr hu3), if_neg n2, if_neg nuy, if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de13 de2 dEm dbw3
          split at de13 <;> omega
        · have n13 : ¬ (U₁ u ∨ U₃ u) := not_or.2 ⟨hu1, hu3⟩
          have h_drop : (if u = c then 1 else 0) + (if u = y₂ then 1 else 0) + (if Mid u then 1 else 0) = 1 := by
            by_cases hc' : u = c
            · have ny : u ≠ y₂ := hc'.symm ▸ dcy; have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.1 hc'
              simp only [if_pos hc', if_neg ny, if_neg nm]
            by_cases hy' : u = y₂
            · have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.2 hy'
              simp only [if_neg hc', if_pos hy', if_neg nm]
            have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, hu1, hu2', hu3, hc', hy'⟩
            simp only [if_neg hc', if_neg hy', if_pos hm]
          simp only [if_neg n13, if_neg hu2'] at de13 de2
          by_cases hc' : u = c
          · have ny : u ≠ y₂ := hc'.symm ▸ dcy; have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.1 hc'
            simp only [if_pos hc', if_neg ny, if_neg nm] at de13 de2 dEm
            by_cases v1 : U₁ v ∨ U₃ v ∨ v = c
            · have : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v ∧ v ≠ w₃ := by
                refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
                · simp only [if_pos v1, if_pos h] at hv_4; omega
                · simp only [if_pos v1, if_pos h] at hv_4; omega
                · simp only [if_pos v1, if_pos h] at hv_4; omega
              simp only [if_pos v1, if_neg this.1, if_neg this.2.1, if_neg this.2.2] at de13 de2 dEm dbw3; omega
            by_cases v2 : U₂ v ∨ v = y₂
            · have : ¬ Mid v ∧ v ≠ w₃ := ⟨fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega,
                fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega⟩
              simp only [if_neg v1, if_pos v2, if_neg this.1, if_neg this.2] at de13 de2 dEm dbw3; omega
            by_cases vm : Mid v
            · have : v ≠ w₃ := fun h => by simp only [if_pos vm, if_pos h] at hv_4; omega
              simp only [if_neg v1, if_neg v2, if_pos vm, if_neg this] at de13 de2 dEm dbw3; omega
            · simp only [if_neg v1, if_neg v2, if_neg vm] at de13 de2 dEm dbw3; split at dbw3 <;> omega
          by_cases hy' : u = y₂
          · have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.2 hy'
            simp only [if_neg hc', if_pos hy', if_neg nm] at de13 de2 dEm
            by_cases v1 : U₁ v ∨ U₃ v ∨ v = c
            · have : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v ∧ v ≠ w₃ := ⟨fun h => by simp only [if_pos v1, if_pos h] at hv_4; omega,
                fun h => by simp only [if_pos v1, if_pos h] at hv_4; omega, fun h => by simp only [if_pos v1, if_pos h] at hv_4; omega⟩
              simp only [if_pos v1, if_neg this.1, if_neg this.2.1, if_neg this.2.2] at de13 de2 dEm dbw3; omega
            by_cases v2 : U₂ v ∨ v = y₂
            · have : ¬ Mid v ∧ v ≠ w₃ := ⟨fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega,
                fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega⟩
              simp only [if_neg v1, if_pos v2, if_neg this.1, if_neg this.2] at de13 de2 dEm dbw3; omega
            by_cases vm : Mid v
            · have : v ≠ w₃ := fun h => by simp only [if_pos vm, if_pos h] at hv_4; omega
              simp only [if_neg v1, if_neg v2, if_pos vm, if_neg this] at de13 de2 dEm dbw3; omega
            · simp only [if_neg v1, if_neg v2, if_neg vm] at de13 de2 dEm dbw3; split at dbw3 <;> omega
          · have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, hu1, hu2', hu3, hc', hy'⟩
            simp only [if_neg hc', if_neg hy', if_pos hm] at de13 de2 dEm
            by_cases v1 : U₁ v ∨ U₃ v ∨ v = c
            · have : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v ∧ v ≠ w₃ := ⟨fun h => by simp only [if_pos v1, if_pos h] at hv_4; omega,
                fun h => by simp only [if_pos v1, if_pos h] at hv_4; omega, fun h => by simp only [if_pos v1, if_pos h] at hv_4; omega⟩
              simp only [if_pos v1, if_neg this.1, if_neg this.2.1, if_neg this.2.2] at de13 de2 dEm dbw3; omega
            by_cases v2 : U₂ v ∨ v = y₂
            · have : ¬ Mid v ∧ v ≠ w₃ := ⟨fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega,
                fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega⟩
              simp only [if_neg v1, if_pos v2, if_neg this.1, if_neg this.2] at de13 de2 dEm dbw3; omega
            by_cases vm : Mid v
            · have : v ≠ w₃ := fun h => by simp only [if_pos vm, if_pos h] at hv_4; omega
              simp only [if_neg v1, if_neg v2, if_pos vm, if_neg this] at de13 de2 dEm dbw3; omega
            · simp only [if_neg v1, if_neg v2, if_neg vm] at de13 de2 dEm dbw3; split at dbw3 <;> omega
      -- Reusable updater for `M1`, `M2`, `M3`!
      have sim_upd : ∀ (Ui : V → Prop) (wi ci : V) (Init : Board V) (Rest : Board V → Nat)
          (nci : ¬ Ui ci) (hwi_c : wi ≠ ci) (hu_nwi : u ≠ wi)
          (exi : ∀ a b, Ui a → G.adj a b → Ui b ∨ b = ci ∨ b = wi)
          (hno_out_wi : ¬ Ui u → v ≠ wi)
          (hr1 : Ui u → Rest (hop B₁ u v) ≤ Rest B₁)
          (hr2 : u = ci → Ui v → Rest (hop B₁ u v) ≤ Rest B₁)
          (hr3 : u = ci → ¬ Ui v → Rest (hop B₁ u v) ≤ Rest B₁ + 2)
          (hr4 : ¬ Ui u → u ≠ ci → hop B₁ u v ci + Rest (hop B₁ u v) ≤ B₁ ci + Rest B₁)
          (hcan : Can G Init (fun x => if Ui x ∨ x = wi then B₁ x else if x = ci then B₁ ci + Rest B₁ else 0)),
          Can G Init (fun x => if Ui x ∨ x = wi then hop B₁ u v x else if x = ci then hop B₁ u v ci + Rest (hop B₁ u v) else 0) := by
        intro Ui wi ci Init Rest nci hwi_c hu_nwi exi hno_out_wi hr1 hr2 hr3 hr4 hcan
        have nc_a : ¬ (Ui ci ∨ ci = wi) := fun h => h.elim nci hwi_c.symm
        by_cases hui : Ui u
        · have hR := hr1 hui
          refine (hcan.trans (can_of_step (hop_step huv (by simp only [if_pos (Or.inl hui)]; exact hu2)))).less fun x => ?_
          rcases exi u v hui huv with hvi | e | e
          · by_cases xu : x = u; · subst x; simp [hop, hui]
            by_cases xv : x = v; · subst x; simp [hop, hvi, xu]
            by_cases xc : x = ci; · subst x; simp only [if_neg nc_a, if_true, hop, if_neg xu, if_neg xv]; omega
            simp [hop, xu, xv, xc]
          · subst v
            by_cases xu : x = u; · subst x; simp [hop, hui]
            by_cases xc : x = ci; · subst x; simp only [if_neg nc_a, if_true, hop, if_neg xu]; omega
            simp [hop, xu, xc]
          · subst v
            by_cases xu : x = u; · subst x; simp [hop, hui]
            by_cases xw : x = wi; · subst x; simp [hop, xu]
            by_cases xc : x = ci; · subst x; simp only [if_neg nc_a, if_true, hop, if_neg xu, if_neg xw]; omega
            simp [hop, xu, xw, xc]
        by_cases huc : u = ci
        · subst u
          by_cases hvi : Ui v
          · have hR := hr2 rfl hvi
            refine (hcan.trans (can_of_step (hop_step huv (by simp only [if_neg nc_a, if_true]; omega)))).less fun x => ?_
            by_cases xc : x = ci; · subst x; simp only [if_neg nc_a, if_true, hop, if_true]; omega
            by_cases xv : x = v; · subst x; simp [hop, hvi, xc]
            simp [hop, xc, xv]
          · have hR := hr3 rfl hvi
            have hvw : v ≠ wi := hno_out_wi hui
            refine hcan.less fun x => ?_
            by_cases xc : x = ci; · subst x; simp only [if_neg nc_a, if_true, hop, if_true]; omega
            by_cases xv : x = v; · subst x; simp [hvi, hvw, xc]
            simp [hop, xc, xv]
        · have hR := hr4 hui huc
          have hvi : ¬ Ui v := fun kv => (exi v u kv (G.symm huv)).elim hui (fun h => h.elim huc hu_nwi)
          have hvw : v ≠ wi := hno_out_wi hui
          refine hcan.less fun x => ?_
          by_cases xu : x = u; · subst x; simp [hui, hu_nwi, huc]
          by_cases xv : x = v
          · subst x
            by_cases xc : v = ci; · subst v; simp only [if_neg nc_a, if_true]; exact hR
            simp [hvi, hvw, xc]
          by_cases xc : x = ci; · subst x; simp only [if_neg nc_a, if_true]; exact hR
          simp [hop, xu, xv, xc]
      -- Helper for `v` out-of-`U₁`/`U₂`/`U₃` missing `w₁`/`w₂`/`w₄`:
      have hno_w1 : ¬ U₁ u → v ≠ w₁ := fun nu1 e => by
        subst v
        by_cases u2 : U₂ u; · rcases ex2 u w₁ u2 huv with h | h | h; exact (hsub2 _ h).2.1 rfl; exact hy2.2.1 h.symm; exact dw₁₂ h
        by_cases u3 : U₃ u; · rcases ex3 u w₁ u3 huv with h | h | h; exact (hsub3 _ h).2.1 rfl; exact hc.2.1 h.symm; exact dw₁₄ h
        rcases exMid u w₁ hur huw1 huw2 huw3 huw4 nu1 u2 u3 huv with h | h; exact h.2.1 rfl; exact dw₁₃ h
      have hno_w2 : ¬ U₂ u → v ≠ w₂ := fun nu2 e => by
        subst v
        by_cases u1 : U₁ u; · rcases ex1 u w₂ u1 huv with h | h | h; exact (hsub1 _ h).2.2.1 rfl; exact hc.2.2.1 h.symm; exact dw₁₂.symm h
        by_cases u3 : U₃ u; · rcases ex3 u w₂ u3 huv with h | h | h; exact (hsub3 _ h).2.2.1 rfl; exact hc.2.2.1 h.symm; exact dw₂₄ h
        rcases exMid u w₂ hur huw1 huw2 huw3 huw4 u1 nu2 u3 huv with h | h; exact h.2.2.1 rfl; exact dw₂₃ h
      have hno_w4 : ¬ U₃ u → v ≠ w₄ := fun nu3 e => by
        subst v
        by_cases u1 : U₁ u; · rcases ex1 u w₄ u1 huv with h | h | h; exact (hsub1 _ h).2.2.2.2 rfl; exact hc.2.2.2.2.1 h.symm; exact dw₁₄.symm h
        by_cases u2 : U₂ u; · rcases ex2 u w₄ u2 huv with h | h | h; exact (hsub2 _ h).2.2.2.2 rfl; exact hy2.2.2.2.2.1 h.symm; exact dw₂₄.symm h
        rcases exMid u w₄ hur huw1 huw2 huw3 huw4 u1 u2 nu3 huv with h | h; exact h.2.2.2.2 rfl; exact dw₃₄.symm h
      refine ⟨hI', hbr0', ?_, ?_, ?_⟩
      · -- `M1` (`Rest = e3 + 2 * (e2 / 2 + Em)`)
        have hM1' := sim_upd U₁ w₁ c (onSet U₁ ⊞ single a₁ 2 ⊞ single c 2) (fun B => e3 B + 2 * (e2 B / 2 + Em B))
          hc.2.2.2.2.2.1 hc.2.1.symm huw1 ex1 hno_w1
          (fun hu1 => by
            have n3 := disj13 u hu1; have n2 := disj12 u hu1; have nuy : u ≠ y₂ := fun e => hy2.2.2.2.2.2.1 (e ▸ hu1)
            have nm : ¬ Mid u := fun m => m.2.2.2.2.2.1 hu1
            have hvn : ¬ U₃ v ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v := by
              rcases ex1 u v hu1 huv with hv1 | e | e
              · exact ⟨disj13 v hv1, fun h => h.elim (disj12 v hv1) (fun e => hy2.2.2.2.2.2.1 (e ▸ hv1)), fun m => m.2.2.2.2.2.1 hv1⟩
              · subst v; exact ⟨hc.2.2.2.2.2.2.2, fun h => h.elim hc.2.2.2.2.2.2.1 dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl⟩
              · subst v; exact ⟨fun k => (hsub3 _ k).2.1 rfl, fun h => h.elim (fun k => (hsub2 _ k).2.1 rfl) hy2.2.1.symm, fun m => m.2.1 rfl⟩
            simp only [if_neg n3, if_neg n2, if_neg nuy, if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de3 de2 dEm; omega)
          (fun huc hv1 => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2.1 rfl
            have hvn : ¬ U₃ v ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
              ⟨disj13 v hv1, fun h => h.elim (disj12 v hv1) (fun e => hy2.2.2.2.2.2.1 (e ▸ hv1)), fun m => m.2.2.2.2.2.1 hv1⟩
            simp only [if_neg hc.2.2.2.2.2.2.2, if_neg hc.2.2.2.2.2.2.1, if_neg dcy, if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de3 de2 dEm; omega)
          (fun huc _ => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2.1 rfl
            simp only [if_neg hc.2.2.2.2.2.2.2, if_neg hc.2.2.2.2.2.2.1, if_neg dcy, if_neg nm] at de3 de2 dEm
            by_cases v3 : U₃ v
            · have h2 : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v := ⟨fun h => by simp only [if_pos (Or.inr (Or.inl v3)), if_pos h] at hv_4; omega,
                fun h => by simp only [if_pos (Or.inr (Or.inl v3)), if_pos h] at hv_4; omega⟩
              simp only [if_pos v3, if_neg h2.1, if_neg h2.2] at de3 de2 dEm; omega
            by_cases v2 : U₂ v ∨ v = y₂
            · have hm : ¬ Mid v := fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega
              simp only [if_neg v3, if_pos v2, if_neg hm] at de3 de2 dEm; omega
            by_cases vm : Mid v
            · simp only [if_neg v3, if_neg v2, if_pos vm] at de3 de2 dEm; omega
            · simp only [if_neg v3, if_neg v2, if_neg vm] at de3 de2 dEm; omega)
          (fun nu1 nuc => by
            have hv1 : ¬ U₁ v := fun kv => (ex1 v u kv (G.symm huv)).elim nu1 (fun h => h.elim nuc huw1)
            by_cases hu3 : U₃ u
            · have n2 : ¬ U₂ u := fun k => disj23 u k hu3; have nuy : u ≠ y₂ := fun e => hy2.2.2.2.2.2.2.2 (e ▸ hu3)
              have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 hu3
              have hvn : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v := by
                rcases ex3 u v hu3 huv with hv3 | e | e
                · exact ⟨fun h => h.elim (fun k => disj23 v k hv3) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ hv3)), fun m => m.2.2.2.2.2.2.2.1 hv3⟩
                · subst v; exact ⟨fun h => h.elim hc.2.2.2.2.2.2.1 dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl⟩
                · subst v; exact ⟨fun h => h.elim (fun k => (hsub2 _ k).2.2.2.2 rfl) hy2.2.2.2.2.1.symm, fun m => m.2.2.2.2.1 rfl⟩
              have hvc : ¬ (U₃ v ∧ v = c) := fun h => hc.2.2.2.2.2.2.2 (h.2 ▸ h.1)
              simp only [if_pos hu3, if_neg nuc, if_neg n2, if_neg nuy, if_neg nm, if_neg hvn.1, if_neg hvn.2] at de3 dbc de2 dEm
              by_cases v3 : U₃ v <;> by_cases vc : v = c
              · exact absurd ⟨v3, vc⟩ hvc
              · simp only [if_pos v3, if_neg vc] at de3 dbc; omega
              · simp only [if_neg v3, if_pos vc] at de3 dbc; omega
              · simp only [if_neg v3, if_neg vc] at de3 dbc; omega
            by_cases hu2' : U₂ u
            · have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 hu2'
              have hvn : ¬ U₃ v ∧ v ≠ c ∧ ¬ Mid v := by
                rcases ex2 u v hu2' huv with hv2 | e | e
                · exact ⟨disj23 v hv2, fun e => hc.2.2.2.2.2.2.1 (e ▸ hv2), fun m => m.2.2.2.2.2.2.1 hv2⟩
                · subst v; exact ⟨hy2.2.2.2.2.2.2.2, dcy.symm, fun m => m.2.2.2.2.2.2.2.2.2 rfl⟩
                · subst v; exact ⟨fun k => (hsub3 _ k).2.2.1 rfl, hc.2.2.1.symm, fun m => m.2.2.1 rfl⟩
              simp only [if_neg hu3, if_neg nuc, if_pos hu2', if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de3 dbc de2 dEm
              split at de2 <;> omega
            by_cases huy : u = y₂
            · have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.2 huy
              simp only [if_neg hu3, if_neg nuc, if_neg hu2', if_pos huy, if_neg nm] at de3 dbc de2 dEm
              by_cases v3 : U₃ v
              · have h1 : v ≠ c ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun e => hc.2.2.2.2.2.2.2 (e ▸ v3), fun h => by simp only [if_pos (Or.inr (Or.inl v3)), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr (Or.inl v3)), if_pos h] at hv_4; omega⟩
                simp only [if_pos v3, if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2] at de3 dbc de2 dEm; omega
              by_cases vc : v = c
              · have h1 : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega⟩
                simp only [if_neg v3, if_pos vc, if_neg h1.1, if_neg h1.2] at de3 dbc de2 dEm; omega
              by_cases v2 : U₂ v ∨ v = y₂
              · have hm : ¬ Mid v := fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega
                simp only [if_neg v3, if_neg vc, if_pos v2, if_neg hm] at de3 dbc de2 dEm; omega
              by_cases vm : Mid v
              · simp only [if_neg v3, if_neg vc, if_neg v2, if_pos vm] at de3 dbc de2 dEm; omega
              · simp only [if_neg v3, if_neg vc, if_neg v2, if_neg vm] at de3 dbc de2 dEm; omega
            · have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, nu1, hu2', hu3, nuc, huy⟩
              simp only [if_neg hu3, if_neg nuc, if_neg hu2', if_neg huy, if_pos hm] at de3 dbc de2 dEm
              by_cases v3 : U₃ v
              · have h1 : v ≠ c ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun e => hc.2.2.2.2.2.2.2 (e ▸ v3), fun h => by simp only [if_pos (Or.inr (Or.inl v3)), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr (Or.inl v3)), if_pos h] at hv_4; omega⟩
                simp only [if_pos v3, if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2] at de3 dbc de2 dEm; omega
              by_cases vc : v = c
              · have h1 : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega⟩
                simp only [if_neg v3, if_pos vc, if_neg h1.1, if_neg h1.2] at de3 dbc de2 dEm; omega
              by_cases v2 : U₂ v ∨ v = y₂
              · have hm' : ¬ Mid v := fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega
                simp only [if_neg v3, if_neg vc, if_pos v2, if_neg hm'] at de3 dbc de2 dEm; omega
              by_cases vm : Mid v
              · simp only [if_neg v3, if_neg vc, if_neg v2, if_pos vm] at de3 dbc de2 dEm; omega
              · simp only [if_neg v3, if_neg vc, if_neg v2, if_neg vm] at de3 dbc de2 dEm; omega)
          (hM1.less fun x => by dsimp only [M1]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _)
        exact hM1'.less fun x => by dsimp only [M1]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _
      · -- `M2` (`Rest = 2 * (e13 / 2 + Em)`)
        have hM2' := sim_upd U₂ w₂ y₂ (onSet U₂ ⊞ single a₂ 2 ⊞ single y₂ 2) (fun B => 2 * (e13 B / 2 + Em B))
          hy2.2.2.2.2.2.2.1 hy2.2.2.1.symm huw2 ex2 hno_w2
          (fun hu2' => by
            have n13 : ¬ (U₁ u ∨ U₃ u) := fun h => h.elim (fun k => disj12 u k hu2') (disj23 u hu2')
            have nuc : u ≠ c := fun e => hc.2.2.2.2.2.2.1 (e ▸ hu2'); have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 hu2'
            have hvn : ¬ (U₁ v ∨ U₃ v ∨ v = c) ∧ ¬ Mid v := by
              rcases ex2 u v hu2' huv with hv2 | e | e
              · exact ⟨fun h => h.elim (fun k => disj12 v k hv2) (fun h' => h'.elim (disj23 v hv2) (fun e => hc.2.2.2.2.2.2.1 (e ▸ hv2))),
                  fun m => m.2.2.2.2.2.2.1 hv2⟩
              · subst v; exact ⟨fun h => h.elim hy2.2.2.2.2.2.1 (fun h' => h'.elim hy2.2.2.2.2.2.2.2 dcy.symm), fun m => m.2.2.2.2.2.2.2.2.2 rfl⟩
              · subst v; exact ⟨fun h => h.elim (fun k => (hsub1 _ k).2.2.1 rfl) (fun h' => h'.elim (fun k => (hsub3 _ k).2.2.1 rfl) hc.2.2.1.symm), fun m => m.2.2.1 rfl⟩
            simp only [if_neg n13, if_neg nuc, if_neg nm, if_neg hvn.1, if_neg hvn.2] at de13 dEm; omega)
          (fun huy hv2 => by
            subst u; have n13 : ¬ (U₁ y₂ ∨ U₃ y₂) := not_or.2 ⟨hy2.2.2.2.2.2.1, hy2.2.2.2.2.2.2.2⟩
            have nm : ¬ Mid y₂ := fun m => m.2.2.2.2.2.2.2.2.2 rfl
            have hvn : ¬ (U₁ v ∨ U₃ v ∨ v = c) ∧ ¬ Mid v :=
              ⟨fun h => h.elim (fun k => disj12 v k hv2) (fun h' => h'.elim (disj23 v hv2) (fun e => hc.2.2.2.2.2.2.1 (e ▸ hv2))),
               fun m => m.2.2.2.2.2.2.1 hv2⟩
            simp only [if_neg n13, if_neg dcy.symm, if_neg nm, if_neg hvn.1, if_neg hvn.2] at de13 dEm; omega)
          (fun huy _ => by
            subst u; have n13 : ¬ (U₁ y₂ ∨ U₃ y₂) := not_or.2 ⟨hy2.2.2.2.2.2.1, hy2.2.2.2.2.2.2.2⟩
            have nm : ¬ Mid y₂ := fun m => m.2.2.2.2.2.2.2.2.2 rfl
            simp only [if_neg n13, if_neg dcy.symm, if_neg nm] at de13 dEm
            by_cases v13 : U₁ v ∨ U₃ v ∨ v = c
            · have hm : ¬ Mid v := fun h => by simp only [if_pos v13, if_pos h] at hv_4; omega
              simp only [if_pos v13, if_neg hm] at de13 dEm; omega
            by_cases vm : Mid v
            · simp only [if_neg v13, if_pos vm] at de13 dEm; omega
            · simp only [if_neg v13, if_neg vm] at de13 dEm; omega)
          (fun nu2 nuy => by
            by_cases hu13 : U₁ u ∨ U₃ u
            · have nm : ¬ Mid u := fun m => hu13.elim m.2.2.2.2.2.1 m.2.2.2.2.2.2.2.1
              have hvn : v ≠ y₂ ∧ ¬ Mid v := by
                rcases hu13 with hu1 | hu3
                · rcases ex1 u v hu1 huv with hv1 | e | e
                  · exact ⟨fun e => hy2.2.2.2.2.2.1 (e ▸ hv1), fun m => m.2.2.2.2.2.1 hv1⟩
                  · subst v; exact ⟨dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl⟩
                  · subst v; exact ⟨hy2.2.1.symm, fun m => m.2.1 rfl⟩
                · rcases ex3 u v hu3 huv with hv3 | e | e
                  · exact ⟨fun e => hy2.2.2.2.2.2.2.2 (e ▸ hv3), fun m => m.2.2.2.2.2.2.2.1 hv3⟩
                  · subst v; exact ⟨dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl⟩
                  · subst v; exact ⟨hy2.2.2.2.2.1.symm, fun m => m.2.2.2.2.1 rfl⟩
              simp only [if_pos hu13, if_neg nuy, if_neg nm, if_neg hvn.1, if_neg hvn.2] at de13 dby dEm
              split at de13 <;> omega
            by_cases huc : u = c
            · have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.1 huc
              simp only [if_neg hu13, if_pos huc, if_neg nuy, if_neg nm] at de13 dby dEm
              by_cases vy : v = y₂
              · have h1 : ¬ (U₁ v ∨ U₃ v ∨ v = c) ∧ ¬ Mid v :=
                  ⟨fun h => by simp only [if_pos (Or.inr vy), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr vy), if_pos h] at hv_4; omega⟩
                simp only [if_pos vy, if_neg h1.1, if_neg h1.2] at de13 dby dEm; omega
              by_cases v13 : U₁ v ∨ U₃ v ∨ v = c
              · have hm : ¬ Mid v := fun h => by simp only [if_pos v13, if_pos h] at hv_4; omega
                simp only [if_neg vy, if_pos v13, if_neg hm] at de13 dby dEm; omega
              by_cases vm : Mid v
              · simp only [if_neg vy, if_neg v13, if_pos vm] at de13 dby dEm; omega
              · simp only [if_neg vy, if_neg v13, if_neg vm] at de13 dby dEm; omega
            · have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, fun h => hu13 (.inl h), nu2, fun h => hu13 (.inr h), huc, nuy⟩
              simp only [if_neg hu13, if_neg huc, if_neg nuy, if_pos hm] at de13 dby dEm
              by_cases vy : v = y₂
              · have h1 : ¬ (U₁ v ∨ U₃ v ∨ v = c) ∧ ¬ Mid v :=
                  ⟨fun h => by simp only [if_pos (Or.inr vy), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr vy), if_pos h] at hv_4; omega⟩
                simp only [if_pos vy, if_neg h1.1, if_neg h1.2] at de13 dby dEm; omega
              by_cases v13 : U₁ v ∨ U₃ v ∨ v = c
              · have hm' : ¬ Mid v := fun h => by simp only [if_pos v13, if_pos h] at hv_4; omega
                simp only [if_neg vy, if_pos v13, if_neg hm'] at de13 dby dEm; omega
              by_cases vm : Mid v
              · simp only [if_neg vy, if_neg v13, if_pos vm] at de13 dby dEm; omega
              · simp only [if_neg vy, if_neg v13, if_neg vm] at de13 dby dEm; omega)
          (hM2.less fun x => by dsimp only [M2]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _)
        exact hM2'.less fun x => by dsimp only [M2]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _
      · -- `M3` (`Rest = e1 + 2 * (e2 / 2 + Em)`)
        have hM3' := sim_upd U₃ w₄ c (onSet U₃ ⊞ P₃ ⊞ single c 1) (fun B => e1 B + 2 * (e2 B / 2 + Em B))
          hc.2.2.2.2.2.2.2 hc.2.2.2.2.1.symm huw4 ex3 hno_w4
          (fun hu3 => by
            have n1 : ¬ U₁ u := fun k => disj13 u k hu3; have n2 : ¬ U₂ u := fun k => disj23 u k hu3
            have nuy : u ≠ y₂ := fun e => hy2.2.2.2.2.2.2.2 (e ▸ hu3); have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.1 hu3
            have hvn : ¬ U₁ v ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v := by
              rcases ex3 u v hu3 huv with hv3 | e | e
              · exact ⟨fun k => disj13 v k hv3, fun h => h.elim (fun k => disj23 v k hv3) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ hv3)), fun m => m.2.2.2.2.2.2.2.1 hv3⟩
              · subst v; exact ⟨hc.2.2.2.2.2.1, fun h => h.elim hc.2.2.2.2.2.2.1 dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl⟩
              · subst v; exact ⟨fun k => (hsub1 _ k).2.2.2.2 rfl, fun h => h.elim (fun k => (hsub2 _ k).2.2.2.2 rfl) hy2.2.2.2.2.1.symm, fun m => m.2.2.2.2.1 rfl⟩
            simp only [if_neg n1, if_neg n2, if_neg nuy, if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de1 de2 dEm; omega)
          (fun huc hv3 => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2.1 rfl
            have hvn : ¬ U₁ v ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
              ⟨fun k => disj13 v k hv3, fun h => h.elim (fun k => disj23 v k hv3) (fun e => hy2.2.2.2.2.2.2.2 (e ▸ hv3)), fun m => m.2.2.2.2.2.2.2.1 hv3⟩
            simp only [if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.1, if_neg dcy, if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de1 de2 dEm; omega)
          (fun huc _ => by
            subst u; have nm : ¬ Mid c := fun m => m.2.2.2.2.2.2.2.2.1 rfl
            simp only [if_neg hc.2.2.2.2.2.1, if_neg hc.2.2.2.2.2.2.1, if_neg dcy, if_neg nm] at de1 de2 dEm
            by_cases v1 : U₁ v
            · have h2 : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v := ⟨fun h => by simp only [if_pos (Or.inl v1), if_pos h] at hv_4; omega,
                fun h => by simp only [if_pos (Or.inl v1), if_pos h] at hv_4; omega⟩
              simp only [if_pos v1, if_neg h2.1, if_neg h2.2] at de1 de2 dEm; omega
            by_cases v2 : U₂ v ∨ v = y₂
            · have hm : ¬ Mid v := fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega
              simp only [if_neg v1, if_pos v2, if_neg hm] at de1 de2 dEm; omega
            by_cases vm : Mid v
            · simp only [if_neg v1, if_neg v2, if_pos vm] at de1 de2 dEm; omega
            · simp only [if_neg v1, if_neg v2, if_neg vm] at de1 de2 dEm; omega)
          (fun nu3 nuc => by
            by_cases hu1 : U₁ u
            · have n2 := disj12 u hu1; have nuy : u ≠ y₂ := fun e => hy2.2.2.2.2.2.1 (e ▸ hu1)
              have nm : ¬ Mid u := fun m => m.2.2.2.2.2.1 hu1
              have hvn : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v := by
                rcases ex1 u v hu1 huv with hv1 | e | e
                · exact ⟨fun h => h.elim (disj12 v hv1) (fun e => hy2.2.2.2.2.2.1 (e ▸ hv1)), fun m => m.2.2.2.2.2.1 hv1⟩
                · subst v; exact ⟨fun h => h.elim hc.2.2.2.2.2.2.1 dcy, fun m => m.2.2.2.2.2.2.2.2.1 rfl⟩
                · subst v; exact ⟨fun h => h.elim (fun k => (hsub2 _ k).2.1 rfl) hy2.2.1.symm, fun m => m.2.1 rfl⟩
              have hvc : ¬ (U₁ v ∧ v = c) := fun h => hc.2.2.2.2.2.1 (h.2 ▸ h.1)
              simp only [if_pos hu1, if_neg nuc, if_neg n2, if_neg nuy, if_neg nm, if_neg hvn.1, if_neg hvn.2] at de1 dbc de2 dEm
              by_cases v1 : U₁ v <;> by_cases vc : v = c
              · exact absurd ⟨v1, vc⟩ hvc
              · simp only [if_pos v1, if_neg vc] at de1 dbc; omega
              · simp only [if_neg v1, if_pos vc] at de1 dbc; omega
              · simp only [if_neg v1, if_neg vc] at de1 dbc; omega
            by_cases hu2' : U₂ u
            · have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.1 hu2'
              have hvn : ¬ U₁ v ∧ v ≠ c ∧ ¬ Mid v := by
                rcases ex2 u v hu2' huv with hv2 | e | e
                · exact ⟨fun k => disj12 v k hv2, fun e => hc.2.2.2.2.2.2.1 (e ▸ hv2), fun m => m.2.2.2.2.2.2.1 hv2⟩
                · subst v; exact ⟨hy2.2.2.2.2.2.1, dcy.symm, fun m => m.2.2.2.2.2.2.2.2.2 rfl⟩
                · subst v; exact ⟨fun k => (hsub1 _ k).2.2.1 rfl, hc.2.2.1.symm, fun m => m.2.2.1 rfl⟩
              simp only [if_neg hu1, if_neg nuc, if_pos hu2', if_neg nm, if_neg hvn.1, if_neg hvn.2.1, if_neg hvn.2.2] at de1 dbc de2 dEm
              split at de2 <;> omega
            by_cases huy : u = y₂
            · have nm : ¬ Mid u := fun m => m.2.2.2.2.2.2.2.2.2 huy
              simp only [if_neg hu1, if_neg nuc, if_neg hu2', if_pos huy, if_neg nm] at de1 dbc de2 dEm
              by_cases v1 : U₁ v
              · have h1 : v ≠ c ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun e => hc.2.2.2.2.2.1 (e ▸ v1), fun h => by simp only [if_pos (Or.inl v1), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inl v1), if_pos h] at hv_4; omega⟩
                simp only [if_pos v1, if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2] at de1 dbc de2 dEm; omega
              by_cases vc : v = c
              · have h1 : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega⟩
                simp only [if_neg v1, if_pos vc, if_neg h1.1, if_neg h1.2] at de1 dbc de2 dEm; omega
              by_cases v2 : U₂ v ∨ v = y₂
              · have hm : ¬ Mid v := fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega
                simp only [if_neg v1, if_neg vc, if_pos v2, if_neg hm] at de1 dbc de2 dEm; omega
              by_cases vm : Mid v
              · simp only [if_neg v1, if_neg vc, if_neg v2, if_pos vm] at de1 dbc de2 dEm; omega
              · simp only [if_neg v1, if_neg vc, if_neg v2, if_neg vm] at de1 dbc de2 dEm; omega
            · have hm : Mid u := ⟨hur, huw1, huw2, huw3, huw4, hu1, hu2', nu3, nuc, huy⟩
              simp only [if_neg hu1, if_neg nuc, if_neg hu2', if_neg huy, if_pos hm] at de1 dbc de2 dEm
              by_cases v1 : U₁ v
              · have h1 : v ≠ c ∧ ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun e => hc.2.2.2.2.2.1 (e ▸ v1), fun h => by simp only [if_pos (Or.inl v1), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inl v1), if_pos h] at hv_4; omega⟩
                simp only [if_pos v1, if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2] at de1 dbc de2 dEm; omega
              by_cases vc : v = c
              · have h1 : ¬ (U₂ v ∨ v = y₂) ∧ ¬ Mid v :=
                  ⟨fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega,
                   fun h => by simp only [if_pos (Or.inr (Or.inr vc)), if_pos h] at hv_4; omega⟩
                simp only [if_neg v1, if_pos vc, if_neg h1.1, if_neg h1.2] at de1 dbc de2 dEm; omega
              by_cases v2 : U₂ v ∨ v = y₂
              · have hm' : ¬ Mid v := fun h => by simp only [if_pos v2, if_pos h] at hv_4; omega
                simp only [if_neg v1, if_neg vc, if_pos v2, if_neg hm'] at de1 dbc de2 dEm; omega
              by_cases vm : Mid v
              · simp only [if_neg v1, if_neg vc, if_neg v2, if_pos vm] at de1 dbc de2 dEm; omega
              · simp only [if_neg v1, if_neg vc, if_neg v2, if_neg vm] at de1 dbc de2 dEm; omega)
          (hM3.less fun x => by dsimp only [M3]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _)
        exact hM3'.less fun x => by dsimp only [M3]; split; exact Nat.le_refl _; split; omega; exact Nat.le_refl _
  obtain ⟨B, hr, hbr⟩ := hsol
  have := (hinv B hr).2.1; omega

/-- **Weak-pair-plus-two dichotomy (`weak_pair_add_two`):**
    Let `Q₁ ⊆ V \ {r, w₁..w₄}` hold full group `(P₁, h₁, w₁)` (`single a₁ 2 ⊞ single b₁ 2 ≤ P₁`, `a₁, b₁ ~ h₁`),
    exiting only at `{q₁, w₁}` (`q₁ ∉ Q₁, q₁ ≠ w₁`).
    If `onSet Q₁ ⊞ P₁` does NOT deliver `2` to `w₁`, yet `onSet Q₁ ⊞ single a₁ 2 ⊞ single q₁ 2` DOES deliver `2` to `w₁`,
    then there exist disjoint `S₁, S₂ ⊆ Q₁ \ {h₁}` such that:
    - `Can G (onSet S₁ ⊞ single a₁ 2) (single q₁ 1)`
    - `Can G (onSet S₂ ⊞ single q₁ 2) (single w₁ 1)`
    (and `Can G (single b₁ 2 ⊞ single h₁ 1) (single w₁ 1)` is immediate from `b₁ ~ h₁ ~ w₁`!).
    In particular, `Can G (onSet Q₁ ⊞ P₁ ⊞ single q₁ 1) (single w₁ 2)`! -/
theorem weak_pair_add_two (conn : IsKConnected G 2)
    {C P₁ : Board V} {h₁ w₁ q₁ a₁ b₁ : V} {Q₁ : V → Prop}
    (f₁ : FullAt G r C P₁ h₁ w₁)
    (hP1_ab : ∀ v, single a₁ 2 v + single b₁ 2 v ≤ P₁ v)
    (ha₁h : G.adj a₁ h₁) (hb₁h : G.adj b₁ h₁)
    (hh1Q : Q₁ h₁) (ha1Q : Q₁ a₁) (hb1Q : Q₁ b₁) (nq1Q : ¬ Q₁ q₁) (nq1w1 : q₁ ≠ w₁)
    (hsub : ∀ v, Q₁ v → v ≠ r ∧ v ≠ w₁)
    (exQ : ∀ u v, Q₁ u → G.adj u v → Q₁ v ∨ v = q₁ ∨ v = w₁)
    (hno_alone : ¬ Delivers G (onSet Q₁ ⊞ P₁) w₁ 2)
    (hdel_add2 : Delivers G (onSet Q₁ ⊞ single a₁ 2 ⊞ single q₁ 2) w₁ 2) :
    ∃ S₁ S₂ : V → Prop,
      (∀ v, S₁ v → Q₁ v ∧ v ≠ h₁) ∧ (∀ v, S₂ v → Q₁ v ∧ v ≠ h₁) ∧ (∀ v, S₁ v → ¬ S₂ v) ∧
      Can G (onSet S₁ ⊞ single a₁ 2) (single q₁ 1) ∧
      Can G (onSet S₂ ⊞ single q₁ 2) (single w₁ 1) := by
  classical
  let Q' : V → Prop := fun v => Q₁ v ∧ v ≠ h₁
  have a1_nh1 : a₁ ≠ h₁ := fun e => G.irrefl _ (e ▸ ha₁h)
  have ha1Q' : Q' a₁ := ⟨ha1Q, a1_nh1⟩
  have nw1Q : ¬ Q₁ w₁ := fun k => (hsub _ k).2 rfl
  have nh1r : h₁ ≠ r := (hsub _ hh1Q).1
  have nh1w1 : h₁ ≠ w₁ := (hsub _ hh1Q).2
  have nh1q1 : h₁ ≠ q₁ := fun e => nq1Q (e ▸ hh1Q)
  -- Helper: NO walk in `Q'` from `a₁` to a neighbor of `w₁` (else `onSet Q₁ ⊞ P₁` wins `w₁ (2)` alone!).
  have hno_a1_w1 : ∀ u, Join G Q' a₁ u → ¬ G.adj u w₁ := fun u ju uw1 => by
    have c1 : Can G (onSet Q' ⊞ single a₁ 2) (single w₁ 1) :=
      (go ju uw1 (fun h => nw1Q h.1)).more fun v => by
        by_cases e : v = a₁ <;> simp [addBoard, single, e]
    have c2 : Can G (single b₁ 2 ⊞ single h₁ 1) (single w₁ 1) :=
      (((Can.move hb₁h).left (single h₁ 1)).less fun v => by
        by_cases e : v = h₁ <;> simp [addBoard, single, e]).trans (Can.move f₁.hw)
    refine hno_alone (Can.deliver.1 (((c1.add c2).less fun v => by
      by_cases e : v = w₁ <;> simp [addBoard, single, e]).more fun v => ?_))
    have hP := hP1_ab v
    have hon : onSet Q' v + single h₁ 1 v ≤ onSet Q₁ v := by
      by_cases e : v = h₁; · subst v; simp [onSet, single, Q', hh1Q]
      by_cases qv : Q₁ v <;> simp [onSet, single, Q', e, qv]
    simp only [addBoard]; omega
  -- `S₁ := Join G Q' a₁` touches `q₁` by 2-connectivity (`cutless_of_two conn`)!
  let S₁ : V → Prop := Join G Q' a₁
  have hS1_q1 : ∃ u, S₁ u ∧ G.adj u q₁ := by
    have nrS1 : ¬ S₁ r := fun jr => (hsub _ jr.last.1).1 rfl
    obtain ⟨u, v, su, nsv, uv, vh1, _⟩ :=
      cutless_of_two conn S₁ h₁ nh1r ⟨a₁, .refl ha1Q'⟩ nrS1 (fun _ _ => id)
    rcases exQ u v su.last.1 uv with qv | rfl | rfl
    · exact absurd (su.tail uv ⟨qv, vh1⟩) nsv
    · exact ⟨u, su, uv⟩
    · exact absurd uv (hno_a1_w1 u su)
  obtain ⟨u_q, hu_q, u_q_q1⟩ := hS1_q1
  have hcan1 : Can G (onSet S₁ ⊞ single a₁ 2) (single q₁ 1) :=
    (go (Join.in_comp hu_q (.refl ha1Q')) u_q_q1 (fun j => nq1Q j.last.1)).more fun v => by
      by_cases e : v = a₁ <;> simp [addBoard, single, S₁, e]
  -- Case A: `G.adj q₁ w₁` directly! Then `S₂ := ∅` works immediately!
  by_cases hqw : G.adj q₁ w₁
  · refine ⟨S₁, fun _ => False, fun v j => j.last, fun _ h => False.elim h, fun _ _ h => False.elim h, hcan1, ?_⟩
    exact (Can.move hqw).more fun v => by simp [addBoard, onSet]
  -- Case B: `∃ z u, G.adj q₁ z ∧ Join G Q' z u ∧ G.adj u w₁`!
  by_cases hreach : ∃ z u, G.adj q₁ z ∧ Join G Q' z u ∧ G.adj u w₁
  · obtain ⟨z, u, qz, jzu, uw⟩ := hreach
    let S₂ : V → Prop := Join G Q' z
    have hdisj : ∀ v, S₁ v → ¬ S₂ v := fun v s1 s2 =>
      hno_a1_w1 u ((s1.trans s2.symm).trans jzu) uw
    have hcan2 : Can G (onSet S₂ ⊞ single q₁ 2) (single w₁ 1) :=
      (((Can.move qz).left (onSet S₂)).more fun v => by simp only [addBoard]; omega).trans
        ((go (Join.in_comp jzu (.refl jzu.first)) uw (fun j => nw1Q j.last.1)).more fun v => by simp only [addBoard, S₂]; omega)
    exact ⟨S₁, S₂, fun v j => j.last, fun v j => j.last, hdisj, hcan1, hcan2⟩
  -- Case C: Neither `q₁ ~ w₁` nor `q₁` reaches `w₁` in `Q'` → potential `e(B) ≤ 3` contradicts `hdel_add2`!
  exfalso
  let Q_in : V → Prop := fun v => Q' v ∧ ¬ ∃ u, Join G Q' v u ∧ G.adj u w₁
  let Q_far : V → Prop := fun v => Q' v ∧ ∃ u, Join G Q' v u ∧ G.adj u w₁
  let Q_ext : V → Prop := fun v => ¬ Q₁ v ∧ v ≠ q₁ ∧ v ≠ w₁
  have hQin_a1 : Q_in a₁ := ⟨ha1Q', fun ⟨u, ju, uw⟩ => hno_a1_w1 u ju uw⟩
  have hQin_nw1 : ∀ u, Q_in u → ¬ G.adj u w₁ := fun u hu uw => hu.2 ⟨u, .refl hu.1, uw⟩
  have hQin_nfar : ∀ u v, Q_in u → G.adj u v → ¬ Q_far v := fun u v hu uv ⟨hv', w, jvw, ww1⟩ =>
    hu.2 ⟨w, (Join.refl hu.1).tail uv hv' |>.trans jvw, ww1⟩
  have hq1_nfar : ∀ v, G.adj q₁ v → ¬ Q_far v := fun v qv ⟨_, w, jvw, ww1⟩ => hreach ⟨v, w, qv, jvw, ww1⟩
  have hQext_nQ1 : ∀ u v, Q_ext u → G.adj u v → ¬ Q₁ v := fun u v hu uv qv => by
    rcases exQ v u qv (G.symm uv) with qu | eq | ew
    · exact hu.1 qu
    · exact hu.2.1 eq
    · exact hu.2.2 ew
  let fin : V → Nat → Nat := fun x n => if Q_in x then n / 2 else 0
  let ffar : V → Nat → Nat := fun x n => if Q_far x then n - 1 else 0
  let fext : V → Nat → Nat := fun x n => if Q_ext x then n else 0
  let E : Board V → Nat := fun B =>
    total G.verts (fun x => fin x (B x)) + B q₁ / 2 + B h₁ +
    2 * total G.verts (fun x => ffar x (B x)) + total G.verts (fun x => fext x (B x)) + 2 * B w₁
  have hE_inv : ∀ B, Reach G (onSet Q₁ ⊞ single a₁ 2 ⊞ single q₁ 2) B → E B ≤ 3 := by
    intro B hr
    induction hr with
    | refl =>
      let B0 : Board V := onSet Q₁ ⊞ single a₁ 2 ⊞ single q₁ 2
      have h1 : total G.verts (fun x => fin x (B0 x)) = 1 := by
        have h : total G.verts (fun x => fin x (B0 x)) = total G.verts (fun x => if x = a₁ then 1 else 0) :=
          total_congr fun x _ => by
            by_cases e : x = a₁
            · subst x; have aq : a₁ ≠ q₁ := fun eq => nq1Q (eq ▸ ha1Q)
              simp [fin, B0, addBoard, onSet, single, hQin_a1, ha1Q, aq]
            · by_cases qi : Q_in x
              · have xq : x ≠ q₁ := fun eq => nq1Q (eq ▸ qi.1.1)
                simp [fin, B0, addBoard, onSet, single, qi, qi.1.1, e, xq]
              · simp [fin, qi, e]
        rw [h, total_ite_eq G.nodup (G.complete a₁) 1]
      have h2 : total G.verts (fun x => ffar x (B0 x)) = 0 := by
        have h : total G.verts (fun x => ffar x (B0 x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases qf : Q_far x
            · have xa : x ≠ a₁ := fun e => hQin_a1.2 (e ▸ qf.2)
              have xq : x ≠ q₁ := fun eq => nq1Q (eq ▸ qf.1.1)
              simp [ffar, B0, addBoard, onSet, single, qf, qf.1.1, xa, xq]
            · simp [ffar, qf]
        rw [h, total_zero_6a]
      have h3 : total G.verts (fun x => fext x (B0 x)) = 0 := by
        have h : total G.verts (fun x => fext x (B0 x)) = total G.verts (fun _ => 0) :=
          total_congr fun x _ => by
            by_cases qe : Q_ext x
            · have xa : x ≠ a₁ := fun e => qe.1 (e ▸ ha1Q)
              simp [fext, B0, addBoard, onSet, single, qe, qe.1, xa, qe.2.1]
            · simp [fext, qe]
        rw [h, total_zero_6a]
      have hq : B0 q₁ = 2 := by have qa : q₁ ≠ a₁ := fun e => nq1Q (e ▸ ha1Q); simp [B0, addBoard, onSet, single, nq1Q, qa]
      have hh : B0 h₁ = 1 := by simp [B0, addBoard, onSet, single, hh1Q, a1_nh1.symm, nh1q1]
      have hw : B0 w₁ = 0 := by have wa : w₁ ≠ a₁ := (hsub _ ha1Q).2.symm; simp [B0, addBoard, onSet, single, nw1Q, wa, nq1w1.symm]
      dsimp only [E]; change total G.verts (fun x => fin x (B0 x)) + B0 q₁ / 2 + B0 h₁ +
        2 * total G.verts (fun x => ffar x (B0 x)) + total G.verts (fun x => fext x (B0 x)) + 2 * B0 w₁ ≤ 3
      omega
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨u, v, huv, hu2, rfl⟩ := step_eq_hop hst
      have uv_ne : u ≠ v := fun e => G.irrefl _ (e ▸ huv)
      have hbw1 : B₁ w₁ ≤ 1 := by dsimp only [E] at ih; omega
      have huw1 : u ≠ w₁ := fun e => by subst u; omega
      have din : total G.verts (fun x => fin x (hop B₁ u v x)) + (if Q_in u then 1 else 0) ≤
          total G.verts (fun x => fin x (B₁ x)) + (if Q_in v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne fin
        have hfu : fin u (B₁ u - 2) + (if Q_in u then 1 else 0) ≤ fin u (B₁ u) := by by_cases h : Q_in u <;> simp [fin, h] <;> omega
        have hfv : fin v (B₁ v + 1) ≤ fin v (B₁ v) + (if Q_in v then 1 else 0) := by by_cases h : Q_in v <;> simp [fin, h] <;> omega
        omega
      have dfar : total G.verts (fun x => ffar x (hop B₁ u v x)) + (if Q_far u then 1 else 0) ≤
          total G.verts (fun x => ffar x (B₁ x)) + (if Q_far v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne ffar
        have hfu : ffar u (B₁ u - 2) + (if Q_far u then 1 else 0) ≤ ffar u (B₁ u) := by by_cases h : Q_far u <;> simp [ffar, h] <;> omega
        have hfv : ffar v (B₁ v + 1) ≤ ffar v (B₁ v) + (if Q_far v then 1 else 0) := by by_cases h : Q_far v <;> simp [ffar, h] <;> omega
        omega
      have dext : total G.verts (fun x => fext x (hop B₁ u v x)) + (if Q_ext u then 2 else 0) ≤
          total G.verts (fun x => fext x (B₁ x)) + (if Q_ext v then 1 else 0) := by
        have hst := total_hop_step (G := G) B₁ uv_ne fext
        have hfu : fext u (B₁ u - 2) + (if Q_ext u then 2 else 0) ≤ fext u (B₁ u) := by by_cases h : Q_ext u <;> simp [fext, h] <;> omega
        have hfv : fext v (B₁ v + 1) ≤ fext v (B₁ v) + (if Q_ext v then 1 else 0) := by by_cases h : Q_ext v <;> simp [fext, h] <;> omega
        omega
      have dq : hop B₁ u v q₁ / 2 + (if u = q₁ then 1 else 0) ≤ B₁ q₁ / 2 + (if v = q₁ then 1 else 0) := by
        by_cases e1 : u = q₁; · subst u; simp [hop, uv_ne.symm]; omega
        by_cases e2 : v = q₁; · subst v; simp [hop, e1, Ne.symm e1]; omega
        simp [hop, e1, Ne.symm e1, e2, Ne.symm e2]
      have dh : hop B₁ u v h₁ + (if u = h₁ then 2 else 0) = B₁ h₁ + (if v = h₁ then 1 else 0) := by
        by_cases e1 : u = h₁; · subst u; simp [hop, uv_ne.symm]; omega
        by_cases e2 : v = h₁; · subst v; simp [hop, e1, Ne.symm e1]
        simp [hop, e1, Ne.symm e1, e2, Ne.symm e2]
      have dw : hop B₁ u v w₁ = B₁ w₁ + (if v = w₁ then 1 else 0) := by
        by_cases e : v = w₁; · subst v; simp [hop, huw1, Ne.symm huw1]
        simp [hop, huw1, Ne.symm huw1, e, Ne.symm e]
      -- Disjointness of `v` across the 6 buckets `{Q_in, q₁, h₁, Q_far, Q_ext, w₁}`!
      have hv_bound : (if Q_in v then 1 else 0) + (if v = q₁ then 1 else 0) + (if v = h₁ then 1 else 0) +
          2 * (if Q_far v then 1 else 0) + (if Q_ext v then 1 else 0) + 2 * (if v = w₁ then 1 else 0) ≤
          (if Q_in u ∨ u = q₁ then 1 else 2) := by
        by_cases h1 : Q_in u
        · have nfar : ¬ Q_far v := hQin_nfar u v h1 huv
          have nw : v ≠ w₁ := fun e => hQin_nw1 u h1 (e ▸ huv)
          have nq1_in : ¬ (Q_in v ∧ v = q₁) := fun h => nq1Q (h.2 ▸ h.1.1.1)
          by_cases v1 : Q_in v
          · have vq : v ≠ q₁ := fun e => nq1Q (e ▸ v1.1.1)
            have ve : ¬ Q_ext v := fun ke => ke.1 v1.1.1
            simp only [if_pos (Or.inl h1), if_pos v1, if_neg vq, if_neg v1.1.2, if_neg nfar, if_neg ve, if_neg nw]; omega
          by_cases vq : v = q₁
          · subst v; have ve : ¬ Q_ext q₁ := fun ke => ke.2.1 rfl
            simp only [if_pos (Or.inl h1), if_neg v1, if_true, if_neg nh1q1.symm, if_neg nfar, if_neg ve, if_neg nw]; omega
          by_cases vh : v = h₁
          · subst v; have ve : ¬ Q_ext h₁ := fun ke => ke.1 hh1Q
            simp only [if_pos (Or.inl h1), if_neg v1, if_neg vq, if_true, if_neg nfar, if_neg ve, if_neg nw]; omega
          · simp only [if_pos (Or.inl h1), if_neg v1, if_neg vq, if_neg vh, if_neg nfar, if_neg nw]; split <;> omega
        by_cases h2 : u = q₁
        · have nfar : ¬ Q_far v := hq1_nfar v (h2 ▸ huv)
          have nw : v ≠ w₁ := fun e => hqw (h2 ▸ e ▸ huv)
          have vnq : v ≠ q₁ := fun e => uv_ne (h2.trans e.symm)
          by_cases v1 : Q_in v
          · have ve : ¬ Q_ext v := fun ke => ke.1 v1.1.1
            simp only [if_pos (Or.inr h2), if_pos v1, if_neg vnq, if_neg v1.1.2, if_neg nfar, if_neg ve, if_neg nw]; omega
          by_cases vh : v = h₁
          · have ve : ¬ Q_ext v := fun ke => ke.1 (vh.symm ▸ hh1Q)
            simp only [if_pos (Or.inr h2), if_neg v1, if_neg vnq, if_pos vh, if_neg nfar, if_neg ve, if_neg nw]; omega
          · simp only [if_pos (Or.inr h2), if_neg v1, if_neg vnq, if_neg vh, if_neg nfar, if_neg nw]; split <;> omega
        · have n12 : ¬ (Q_in u ∨ u = q₁) := not_or.2 ⟨h1, h2⟩
          simp only [if_neg n12]
          by_cases v1 : Q_in v
          · have vq : v ≠ q₁ := fun e => nq1Q (e ▸ v1.1.1); have nf : ¬ Q_far v := fun k => v1.2 k.2
            have ve : ¬ Q_ext v := fun ke => ke.1 v1.1.1; have nw : v ≠ w₁ := (hsub _ v1.1.1).2
            simp only [if_pos v1, if_neg vq, if_neg v1.1.2, if_neg nf, if_neg ve, if_neg nw]; omega
          by_cases vq : v = q₁
          · subst v; have nf : ¬ Q_far q₁ := fun k => nq1Q k.1.1; have ve : ¬ Q_ext q₁ := fun ke => ke.2.1 rfl
            simp only [if_neg v1, if_true, if_neg nh1q1.symm, if_neg nf, if_neg ve, if_neg nq1w1]; omega
          by_cases vh : v = h₁
          · subst v; have nf : ¬ Q_far h₁ := fun k => k.1.2 rfl; have ve : ¬ Q_ext h₁ := fun ke => ke.1 hh1Q
            simp only [if_neg v1, if_neg vq, if_true, if_neg nf, if_neg ve, if_neg nh1w1]; omega
          by_cases vf : Q_far v
          · have ve : ¬ Q_ext v := fun ke => ke.1 vf.1.1; have nw : v ≠ w₁ := (hsub _ vf.1.1).2
            simp only [if_neg v1, if_neg vq, if_neg vh, if_pos vf, if_neg ve, if_neg nw]; omega
          by_cases ve : Q_ext v
          · simp only [if_neg v1, if_neg vq, if_neg vh, if_neg vf, if_pos ve, if_neg ve.2.2]; omega
          · simp only [if_neg v1, if_neg vq, if_neg vh, if_neg vf, if_neg ve]; split <;> omega
      have hu_drop : (if Q_in u ∨ u = q₁ then 1 else 2) ≤
          (if Q_in u then 1 else 0) + (if u = q₁ then 1 else 0) + (if u = h₁ then 2 else 0) +
          2 * (if Q_far u then 1 else 0) + (if Q_ext u then 2 else 0) := by
        by_cases h1 : Q_in u; · simp only [if_pos (Or.inl h1), if_pos h1]; omega
        by_cases h2 : u = q₁; · simp only [if_pos (Or.inr h2), if_pos h2]; omega
        have n12 := not_or.2 ⟨h1, h2⟩
        by_cases h3 : u = h₁; · simp only [if_neg n12, if_pos h3]; omega
        by_cases h4 : Q_far u; · simp only [if_neg n12, if_pos h4]; omega
        have nQ1 : ¬ Q₁ u := fun qu => by
          by_cases ex : ∃ w, Join G Q' u w ∧ G.adj w w₁
          · exact h4 ⟨⟨qu, h3⟩, ex⟩
          · exact h1 ⟨⟨qu, h3⟩, ex⟩
        have he : Q_ext u := ⟨nQ1, h2, huw1⟩
        simp only [if_neg n12, if_pos he]; omega
      dsimp only [E] at ih ⊢; omega
  obtain ⟨B, hr, hbw⟩ := hdel_add2
  have := hE_inv B hr; dsimp only [E] at this; omega

end Seven
#print axioms Seven.cut_vertex_pair_pass
#print axioms Seven.three_distinct_cuts_contradiction
#print axioms Seven.single_cut_trio_contradiction
#print axioms Seven.two_cut_trio_contradiction
#print axioms Seven.weak_pair_add_two

