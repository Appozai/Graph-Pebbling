import SevenGroups

/-! **Universal Fill-Free Prism Closure (`fill_free_prism_wins`) & Universal `s ≥ 2` Cheap/Small-Fill Closures.**

    Completes the universal closure of ALL fill-free donors on ALL 2-connected ecc-3 graphs
    by eliminating the single remaining fill-free parameter tuple `(p = n, e = 3, f = 6, s = 2)`
    using ONLY `flow_cut_strong` and `vertexCut_deliver_defeat` (zero Menger's theorem, zero brute force):
    1. `S2F6Geom.case1`: eliminates the case where no component of `G - {r, w_0, w_1, w_2, v_0}`
       touches both `v_0` and `r`, using the `p = n` test board `X_1` and `flow_cut_strong`.
    2. `S2F6Geom.case2`: eliminates the case where some component touches both `v_0` and `r`,
       extracting the unique cut-vertex `d` via `vertexCut_deliver_defeat`, forcing `out(v_0) = 2`,
       `out(d) = 1`, `out(b) = out(w_i) = 0` on the `p = n` test board `X_2(b)` via `flow_cut_strong`,
       and using `vertexCut_deliver_defeat` again to prove `v_0 → d` delivers 3 and `d → r` delivers 2.
    3. `fill_free_prism_wins`: EVERY fill-free donor `B` on ANY 2-connected ecc-3 graph wins
       `(Cart G K2Graph) (two A B) (r, 0)` at mass `≥ 2p` (all `n, δ, s, f, j, |Void|`).
    4. `surplus_two_cheap_wins`: EVERY donor `B` (not necessarily fill-free!) with `s ≥ 2` and
       `f + j + s ≤ 8` wins `(two A B)` universally.
    5. `surplus_two_small_fill_wins`: EVERY donor `B` with `s ≥ 2`, fill count `k ≤ δ + 1`, and
       `f(B^) + s ≥ 9` wins `(two A B)` universally via `Covers.wins` on `B^`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Common Helpers on `S2F6Geom` -/

namespace S2F6Geom

variable {B : Board V} (g : S2F6Geom G r B)

def Ban (a : V) : Prop := a = r ∨ a = g.v₀ ∨ ∃ i : Fin 3, a = g.w i
def H : Graph V := off G g.Ban
def Q (i : Fin 3) (z : V) : Prop := ∃ l, WalkLen g.H (g.u i) z l
def H_noE : Graph V := off G (fun a => a = r ∨ ∃ i : Fin 3, a = g.w i)

theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  match t with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

theorem u_notBan (i : Fin 3) : ¬ g.Ban (g.u i) := fun hb => by
  have h2 := (g.u_spec i).1
  rcases hb with h | h | ⟨t, h⟩
  · rw [h] at h2; have := g.L.zero; omega
  · rw [h] at h2; have := g.v0_spec.1; omega
  · rw [h] at h2; have := (g.w_spec t).1; omega

theorem grp_notBan (i : Fin 3) {x : V} (hx : g.grp i x) : ¬ g.Ban x := fun hb => by
  have h3 := (g.grp_spec i x hx).1
  have h2 := (g.grp_spec i x hx).2.1
  rcases hb with rfl | rfl | ⟨t, rfl⟩
  · have := g.L.zero; omega
  · have := g.v0_spec.2; omega
  · have := (g.w_spec t).1; omega

theorem notBan_odd {z : V} (h : ¬ g.Ban z) : B z % 2 = 1 := by
  by_cases hev : B z % 2 = 0
  · rcases (g.even_iff z).mp hev with rfl | ⟨t, rfl⟩
    · exact (h (Or.inl rfl)).elim
    · exact (h (Or.inr (Or.inr ⟨t, rfl⟩))).elim
  · omega

theorem walk_end_notBan {S : V → Prop} : ∀ {l : Nat} {a b : V},
    WalkLen (off G S) a b (l + 1) → ¬ S b := by
  intro l
  induction l with
  | zero => intro a b hw; cases hw with | step e r' => cases r'; exact e.2.2
  | succ k ih => intro a b hw; cases hw with | step _ r' => exact ih r'

theorem Q_notBan (i : Fin 3) {z : V} (hz : g.Q i z) : ¬ g.Ban z := by
  rcases hz with ⟨l, hw⟩
  cases hw with
  | refl => exact g.u_notBan i
  | step e rest => exact walk_end_notBan (.step e rest)

theorem Q_mem_grp (i : Fin 3) {x : V} (hx : g.grp i x) : g.Q i x :=
  ⟨1, .step ⟨G.symm (g.grp_spec i x hx).2.2.2.1, g.u_notBan i, g.grp_notBan i hx⟩ (.refl x)⟩

theorem Q_nbr (i : Fin 3) {z y : V} (hz : g.Q i z) (hadj : G.adj z y) :
    g.Q i y ∨ y = g.v₀ ∨ y = g.w i := by
  by_cases hby : g.Ban y
  · rcases hby with rfl | rfl | ⟨j, rfl⟩
    · exact (g.Q_no_r i z hz hadj).elim
    · exact Or.inr (Or.inl rfl)
    · by_cases hij : i = j
      · subst hij; exact Or.inr (Or.inr rfl)
      · exact (g.Q_no_other_w i j z hij hz hadj).elim
  · have hnbz := g.Q_notBan i hz
    obtain ⟨l, hw⟩ := hz
    exact Or.inl ⟨l + 1, walkLen_trans hw (.step ⟨hadj, hnbz, hby⟩ (.refl y))⟩

/-- Any bypass walk from `P_i` to `N(w i)` inside `G - (Ban ∪ {u i})` enables `Q i` ALONE
    to solve `(G, r)`! -/
theorem win_of_bypass (i : Fin 3) [DecidablePred (g.Q i)]
    (hbyp : ∃ x y l, g.grp i x ∧ ¬ g.Ban y ∧ y ≠ g.u i ∧ G.adj y (g.w i) ∧
      WalkLen (off G (fun a => g.Ban a ∨ a = g.u i)) x y l) :
    Solves G (fun v => if g.Q i v then B v else 0) r := by
  classical
  let Hi := off G (fun a => g.Ban a ∨ a = g.u i)
  let S (a : V) : Prop := g.grp i a
  let T (a : V) : Prop := ¬ g.Ban a ∧ a ≠ g.u i ∧ G.adj a (g.w i)
  obtain ⟨x0, y0, l0, hx0, hy0_nb, hy0_u, hy0_w, hw0⟩ := hbyp
  obtain ⟨x, y, Int, _, hx, ⟨hy_nb, hy_u, hy_w⟩, hInt_spec, hdel_Hi⟩ :=
    shortest_walk_delivers (H := Hi) S T ⟨l0, x0, y0, hx0, ⟨hy0_nb, hy0_u, hy0_w⟩, hw0⟩
  have hdel_G : Delivers G (fun v => if v = x then 2 else if Int v then 1 else 0) y 1 := by
    obtain ⟨E, hre, hE⟩ := hdel_Hi
    exact ⟨E, reach_sub (H := Hi) (K := G) (fun _ _ h => h.1) hre, hE⟩
  -- Every walk in `Hi` lifts to a walk in `H`!
  have hlift : ∀ {l : Nat} {a b : V}, WalkLen Hi a b l → WalkLen g.H a b l := by
    intro l; induction l with
    | zero => intro a b hw; cases hw; exact .refl _
    | succ k ih => intro a b hw; cases hw with | step e r' => exact .step ⟨e.1, fun q => e.2.1 (Or.inl q), fun q => e.2.2 (Or.inl q)⟩ (ih r')
  have hInt_in_Q : ∀ v, Int v → g.Q i v := fun v hv => by
    obtain ⟨l1, hw1⟩ := g.Q_mem_grp i hx
    obtain ⟨l2, hw2⟩ := (hInt_spec v hv).2.2.2.2.1
    exact ⟨l1 + l2, walkLen_trans hw1 (hlift hw2)⟩
  have hInt_ne_u : ∀ v, Int v → v ≠ g.u i := fun v hv => by
    obtain ⟨hvx, _, _, _, ⟨l2, hw2⟩, _⟩ := hInt_spec v hv
    cases hw2 with
    | refl => exact (hvx rfl).elim
    | step e rest => exact fun q => walk_end_notBan (.step e rest) (Or.inr q)
  have hy_in_Q : g.Q i y := by
    have hreach_Q : ∀ {X Y : Board V}, Reach Hi X Y →
        (∀ v, 0 < X v → g.Q i v) → ∀ v, 0 < Y v → g.Q i v := by
      intro X Y hr; induction hr with
      | refl => intro h v hv; exact h v hv
      | tail _ hstep ih =>
        intro h v hv
        obtain ⟨a, b, hab, ha2, _, _, hoth⟩ := hstep
        by_cases hvb : v = b
        · subst v; obtain ⟨l, hwa⟩ := ih h a (by omega)
          exact ⟨l + 1, walkLen_trans hwa (.step ⟨hab.1, fun q => hab.2.1 (Or.inl q), fun q => hab.2.2 (Or.inl q)⟩ (.refl _))⟩
        · by_cases hva : v = a
          · subst v; exact ih h a (by omega)
          · rw [hoth v hva hvb] at hv; exact ih h v hv
    obtain ⟨E, hrE, hEy⟩ := hdel_Hi
    refine hreach_Q hrE (fun v hv => ?_) y (by omega)
    by_cases hvx : v = x
    · subst v; exact g.Q_mem_grp i hx
    · have hIv : Int v := by by_cases hc : Int v <;> simp [hvx, hc] at hv ⊢
      exact hInt_in_Q v hIv
  -- Check: if `g.grp i y`, then `y` has `G.adj y (g.w i)`, so `single y 2` delivers `1` to `w i`, and `x'` delivers `1` to `w i` via `u i`, giving `2` at `w i` and `1` at `r` inside `Q i`.
  by_cases hyg : g.grp i y
  · obtain ⟨y', hy', hsp⟩ := g.grp_split i y hyg
    have hd1 : Delivers G (single y 2) (g.w i) 1 := parcel hy_w 1
    have hd2 : Delivers G (addBoard (single y' 2) (single (g.u i) 1)) (g.w i) 1 :=
      send (plus (parcel (g.grp_spec i y' hy').2.2.2.1 1) (self (H := G) (t := g.u i) 1))
        (g.u_spec i).2.2 (k := 1) (by omega)
    have hwin := send (plus hd1 hd2) (g.w_spec i).2.2 (k := 1) (by omega)
    refine delivers_mono G (fun v => ?_) hwin
    have hsv := hsp v; dsimp only [addBoard, single] at hsv ⊢
    by_cases hvg : g.grp i v
    · have hvu : v ≠ g.u i := fun q => by have := (g.grp_spec i v hvg).1; have := (g.u_spec i).1; rw [q] at *; omega
      rw [if_pos hvg] at hsv; rw [if_pos (g.Q_mem_grp i hvg)]; simp only [if_neg hvu, Nat.add_zero]; exact hsv
    · rw [if_neg hvg] at hsv
      have hvy : v ≠ y := fun q => hvg (q ▸ hyg)
      have hvy' : v ≠ y' := fun q => hvg (q ▸ hy')
      by_cases hvu : v = g.u i
      · subst v; have := (g.u_spec i).2.1
        have huQ : g.Q i (g.u i) := ⟨0, .refl _⟩
        simp [huQ, hvy, hvy']; omega
      · simp [hvy, hvy', hvu]
  · -- `¬ g.grp i y`: combine `(x(2) + Int(1) → y) + y(1) → w i` with `x'(2) → u i(1) → w i`!
    obtain ⟨x', hx', hsp⟩ := g.grp_split i x hx
    have hd1 : Delivers G (addBoard (fun v => if v = x then 2 else if Int v then 1 else 0) (single y 1)) (g.w i) 1 :=
      send (plus hdel_G (self (H := G) (t := y) 1)) hy_w (k := 1) (by omega)
    have hd2 : Delivers G (addBoard (single x' 2) (single (g.u i) 1)) (g.w i) 1 :=
      send (plus (parcel (g.grp_spec i x' hx').2.2.2.1 1) (self (H := G) (t := g.u i) 1))
        (g.u_spec i).2.2 (k := 1) (by omega)
    have hwin := send (plus hd1 hd2) (g.w_spec i).2.2 (k := 1) (by omega)
    refine delivers_mono G (fun v => ?_) hwin
    have hsv := hsp v; dsimp only [addBoard, single] at hsv ⊢
    by_cases hvg : g.grp i v
    · have hvy : v ≠ y := fun q => hyg (q ▸ hvg)
      have hvu : v ≠ g.u i := fun q => by have := (g.grp_spec i v hvg).1; have := (g.u_spec i).1; rw [q] at *; omega
      have hnI : ¬ Int v := fun q => (hInt_spec v q).2.2.1 hvg
      rw [if_pos hvg] at hsv; rw [if_pos (g.Q_mem_grp i hvg)]
      simp only [if_neg hnI, if_neg hvy, if_neg hvu, Nat.add_zero]
      by_cases h1 : v = x <;> by_cases h2 : v = x' <;> simp [h1, h2] at hsv ⊢ <;> omega
    · rw [if_neg hvg] at hsv
      have hvx : v ≠ x := fun q => hvg (q ▸ hx)
      have hvx' : v ≠ x' := fun q => hvg (q ▸ hx')
      simp only [if_neg hvx, if_neg hvx', Nat.zero_add]
      by_cases hvy : v = y
      · subst v
        have hnI : ¬ Int y := fun q => (hInt_spec y q).2.1 rfl
        have hodd := g.notBan_odd hy_nb
        rw [if_pos hy_in_Q]; simp [hnI, hy_u]; omega
      by_cases hvu : v = g.u i
      · subst v
        have hnI : ¬ Int (g.u i) := fun q => hInt_ne_u (g.u i) q rfl
        have huQ : g.Q i (g.u i) := ⟨0, .refl _⟩
        have := (g.u_spec i).2.1
        simp [huQ, hnI, hvy]; omega
      · simp only [if_neg hvy, if_neg hvu, Nat.add_zero]
        by_cases hIv : Int v
        · have hqi := hInt_in_Q v hIv
          have hodd := g.notBan_odd (g.Q_notBan i hqi)
          rw [if_pos hIv, if_pos hqi]; omega
        · simp [hIv]

/-! ## 2. Case 1: No component of `G - {r, w_0, w_1, w_2, v_0}` touches both `v_0` and `r` -/

theorem case1 (up : HasRootedUpper G r 1 G.order) (hfail2 : ¬ Delivers G B r 2)
    (hnoM : ¬ ∃ z, G.adj z r ∧ ¬ g.Ban z ∧ ∃ l, WalkLen g.H_noE g.v₀ z l) : False := by
  classical
  -- Show EVERY group `i` has a bypass from `P_i` to `w i` avoiding `u i`!
  have hbyp_all : ∀ i : Fin 3,
      ∃ x y l, g.grp i x ∧ ¬ g.Ban y ∧ y ≠ g.u i ∧ G.adj y (g.w i) ∧
        WalkLen (off G (fun a => g.Ban a ∨ a = g.u i)) x y l := by
    intro i
    obtain ⟨xi, hxi⟩ := g.grp_nonempty i
    let Hi := off G (fun a => g.Ban a ∨ a = g.u i)
    let Si (z : V) : Prop := ∃ l, WalkLen Hi xi z l
    apply Classical.byContradiction; intro hnobyp
    have hSi_in_Q : ∀ z, Si z → g.Q i z := fun z ⟨l, hw⟩ => by
      have hlift : ∀ {n : Nat} {a b : V}, WalkLen Hi a b n → WalkLen g.H a b n := by
        intro n; induction n with
        | zero => intro a b w; cases w; exact .refl _
        | succ k ih => intro a b w; cases w with | step e r' => exact .step ⟨e.1, fun q => e.2.1 (Or.inl q), fun q => e.2.2 (Or.inl q)⟩ (ih r')
      obtain ⟨l0, hw0⟩ := g.Q_mem_grp i hxi
      exact ⟨l0 + l, walkLen_trans hw0 (hlift hw)⟩
    have hSi_ne_u : ∀ z, Si z → z ≠ g.u i := fun z ⟨l, hw⟩ => by
      cases hw with
      | refl => exact fun q => by have := (g.grp_spec i xi hxi).1; have := (g.u_spec i).1; rw [q] at *; omega
      | step e rest => exact fun q => walk_end_notBan (.step e rest) (Or.inr q)
    -- Every neighbor of `Si` outside `Si` is `u i` or `v₀`!
    have hSi_nbr : ∀ z y, Si z → G.adj z y → Si y ∨ y = g.u i ∨ y = g.v₀ := by
      intro z y hz hadj
      rcases g.Q_nbr i (hSi_in_Q z hz) hadj with hyQ | rfl | rfl
      · by_cases hyu : y = g.u i
        · exact Or.inr (Or.inl hyu)
        · have hnbz : ¬ (g.Ban z ∨ z = g.u i) := fun h => h.elim (g.Q_notBan i (hSi_in_Q z hz)) (hSi_ne_u z hz)
          have hnby : ¬ (g.Ban y ∨ y = g.u i) := fun h => h.elim (g.Q_notBan i hyQ) hyu
          obtain ⟨l, hw⟩ := hz
          exact Or.inl ⟨l + 1, walkLen_trans hw (.step ⟨hadj, hnbz, hnby⟩ (.refl y))⟩
      · exact Or.inr (Or.inr rfl)
      · obtain ⟨l, hw⟩ := hz
        exact (hnobyp ⟨xi, z, l, hxi, g.Q_notBan i (hSi_in_Q z ⟨l, hw⟩), hSi_ne_u z ⟨l, hw⟩, hadj, hw⟩).elim
    -- Build test board `X₁`: `0` on `F = {r, w 0, w 1, w 2, v₀, u i}`, `7` on `xi`, `1` elsewhere!
    let F (z : V) : Prop := g.Ban z ∨ z = g.u i
    let X₁ : Board V := fun z => if F z then 0 else if z = xi then 7 else 1
    have hxi_notF : ¬ F xi := fun h => h.elim (g.grp_notBan i hxi)
      (fun q => by have := (g.grp_spec i xi hxi).1; have := (g.u_spec i).1; rw [q] at *; omega)
    have hF_card : total G.verts (fun z => if F z then 1 else 0) = 6 := by
      have h1 : total G.verts (fun z => if F z then 1 else 0) =
          total G.verts (fun z =>
            (if z = r then 1 else 0) + (if z = g.v₀ then 1 else 0) + (if z = g.u i then 1 else 0) +
            (if z = g.w 0 then 1 else 0) + (if z = g.w 1 then 1 else 0) + (if z = g.w 2 then 1 else 0)) := by
        refine total_congr fun z _ => ?_
        have hr_v0 : r ≠ g.v₀ := fun q => by have h1 := g.v0_spec.1; rw [← q] at h1; have := g.L.zero; omega
        have hr_u : r ≠ g.u i := fun q => by have h1 := (g.u_spec i).1; rw [← q] at h1; have := g.L.zero; omega
        have hr_w : ∀ t, r ≠ g.w t := fun t q => by have h1 := (g.w_spec t).1; rw [← q] at h1; have := g.L.zero; omega
        have hv0_u : g.v₀ ≠ g.u i := fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.u_spec i).1; omega
        have hv0_w : ∀ t, g.v₀ ≠ g.w t := fun t q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.w_spec t).1; omega
        have hu_w : ∀ t, g.u i ≠ g.w t := fun t q => by have h1 := (g.u_spec i).1; rw [q] at h1; have := (g.w_spec t).1; omega
        have hw01 : g.w 0 ≠ g.w 1 := fun q => by have := g.w_inj 0 1 q; exact absurd this (by decide)
        have hw02 : g.w 0 ≠ g.w 2 := fun q => by have := g.w_inj 0 2 q; exact absurd this (by decide)
        have hw12 : g.w 1 ≠ g.w 2 := fun q => by have := g.w_inj 1 2 q; exact absurd this (by decide)
        have hFw : ∀ t, F (g.w t) := fun t => Or.inl (Or.inr (Or.inr ⟨t, rfl⟩))
        by_cases h1 : z = r
        · subst z; simp [F, Ban, hr_v0, hr_u, hr_w]
        by_cases h2 : z = g.v₀
        · subst z; simp [F, Ban, h1, hv0_u, hv0_w]
        by_cases h3 : z = g.u i
        · subst z; simp [F, Ban, h1, h2, hu_w]
        by_cases h4 : z = g.w 0
        · subst z; simp [hFw 0, h1, h2, h3, hw01, hw02]
        by_cases h5 : z = g.w 1
        · subst z; simp [hFw 1, h1, h2, h3, h4, hw12]
        by_cases h6 : z = g.w 2
        · subst z; simp [hFw 2, h1, h2, h3, h4, h5]
        · have hnF : ¬ F z := by
            rintro ((rfl | rfl | ⟨t, rfl⟩) | rfl)
            · exact h1 rfl
            · exact h2 rfl
            · match t with
              | ⟨0, _⟩ => exact h4 rfl
              | ⟨1, _⟩ => exact h5 rfl
              | ⟨2, _⟩ => exact h6 rfl
            · exact h3 rfl
          simp [hnF, h1, h2, h3, h4, h5, h6]
      rw [h1, total_add, total_add, total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete g.v₀),
          total_ite_eq G.nodup (G.complete (g.u i)), total_ite_eq G.nodup (G.complete (g.w 0)),
          total_ite_eq G.nodup (G.complete (g.w 1)), total_ite_eq G.nodup (G.complete (g.w 2))]
    have hX1_mass : mass G X₁ = G.order := by
      have h1 : total G.verts (fun z => X₁ z + (if F z then 1 else 0)) =
          total G.verts (fun z => 1 + (if z = xi then 6 else 0)) := by
        refine total_congr fun z _ => ?_
        dsimp only [X₁]
        by_cases hFz : F z
        · have hzx : z ≠ xi := fun q => hxi_notF (q ▸ hFz)
          simp [hFz, hzx]
        · by_cases hzx : z = xi
          · subst z; simp [hxi_notF]
          · simp [hFz, hzx]
      rw [total_add, total_add, total_ite_eq G.nodup (G.complete xi)] at h1
      have hord : total G.verts (fun _ => 1) = G.order := by simp [total_const, Graph.order]
      change mass G X₁ + total G.verts (fun z => if F z then 1 else 0) = _ at h1
      omega
    obtain ⟨m, fm⟩ := flow_of_win (up X₁ (Nat.le_of_eq hX1_mass.symm))
    have hXr : X₁ r = 0 := by
      have hFr : F r := Or.inl (Or.inl rfl)
      simp [X₁, hFr]
    have hin_r : 1 ≤ into G m r := by have := fm.hit; omega
    -- Step 1: Some `w j` MUST emit (`outOf G m (g.w j) ≥ 1`), via `flow_cut_strong` on `ReachR`!
    let ReachR (z : V) : Prop := ¬ (z = r ∨ ∃ t : Fin 3, z = g.w t) ∧
      ∃ y, G.adj y r ∧ ¬ (y = r ∨ ∃ t : Fin 3, y = g.w t) ∧ ∃ l, WalkLen g.H_noE z y l
    have hReachR_not_v0 : ∀ z, ReachR z → z ≠ g.v₀ := fun z ⟨_, y, hyr, hynE, l, hw⟩ hzv => by
      subst z
      have hy_notBan : ¬ g.Ban y := by
        rintro (rfl | rfl | ⟨t, rfl⟩)
        · exact hynE (Or.inl rfl)
        · have := g.v0_spec.1; exact G.irrefl g.v₀ (by
            exfalso
            obtain ⟨a, ha⟩ := g.grp_nonempty 0
            obtain ⟨a', ha', hsp⟩ := g.grp_split 0 a ha
            obtain ⟨b, hb⟩ := g.grp_nonempty 1
            have hdel4 : Delivers G (addBoard (addBoard (addBoard (single a 2) (single a' 2)) (single b 2)) (single g.v₀ 1)) g.v₀ 4 :=
              plus (plus (plus (parcel (g.grp_spec 0 a ha).2.2.2.2 1) (parcel (g.grp_spec 0 a' ha').2.2.2.2 1))
                (parcel (g.grp_spec 1 b hb).2.2.2.2 1)) (self (H := G) (t := g.v₀) 1)
            have hle : leBoard (addBoard (addBoard (addBoard (single a 2) (single a' 2)) (single b 2)) (single g.v₀ 1)) B := fun v => by
              have hsv := hsp v; dsimp only [addBoard, single] at hsv ⊢
              by_cases h0 : g.grp 0 v
              · have hvb : v ≠ b := fun q => absurd (g.grp_disj 0 1 v h0 (q ▸ hb)) (by decide)
                have hvv0 : v ≠ g.v₀ := fun q => g.grp_notBan 0 h0 (Or.inr (Or.inl q))
                rw [if_pos h0] at hsv; simp [hvb, hvv0] at hsv ⊢; omega
              · rw [if_neg h0] at hsv
                have hva : v ≠ a := fun q => h0 (q ▸ ha)
                have hva' : v ≠ a' := fun q => h0 (q ▸ ha')
                by_cases hvb : v = b
                · subst v; have hvv0 : b ≠ g.v₀ := fun q => g.grp_notBan 1 hb (Or.inr (Or.inl q))
                  have := (g.grp_spec 1 b hb).2.1; simp [hva, hva', hvv0]; omega
                by_cases hvv0 : v = g.v₀
                · subst v; have := g.v0_spec.2; simp [hva, hva', hvb]; omega
                · simp [hva, hva', hvb, hvv0]
            exact hfail2 (send (delivers_mono G hle hdel4) hyr (k := 2) (by omega)))
        · exact hynE (Or.inr ⟨t, rfl⟩)
      exact hnoM ⟨y, hyr, hy_notBan, l, hw⟩
    have hReachR_not_Si : ∀ z, ReachR z → ¬ Si z := fun z hRz hSz => by
      -- Every vertex of `Si` is in `Q i`, and `H_noE` only exits `Q i` at `v₀`, impossible by `hReachR_not_v0`!
      obtain ⟨_, y, hyr, hynE, l, hw⟩ := hRz
      have hwalk_Q_or_v0 : ∀ {n : Nat} {a b : V}, WalkLen g.H_noE a b n → g.Q i a → g.Q i b ∨ ∃ l', WalkLen g.H_noE g.v₀ b l' := by
        intro n; induction n with
        | zero => intro a b w ha; cases w; exact Or.inl ha
        | succ k ih =>
          intro a b w ha
          cases w with
          | @step _ mid _ _ e rest =>
            rcases g.Q_nbr i ha e.1 with hmidQ | rfl | rfl
            · exact ih rest hmidQ
            · exact Or.inr ⟨k, rest⟩
            · exact (e.2.2 (Or.inr ⟨i, rfl⟩)).elim
      rcases hwalk_Q_or_v0 hw (hSi_in_Q z hSz) with hyQ | ⟨l', hw'⟩
      · exact g.Q_no_r i y hyQ hyr
      · exact hReachR_not_v0 g.v₀ ⟨fun h => by
          rcases h with h | ⟨t, h⟩
          · have h1 := g.v0_spec.1; rw [h] at h1; have := g.L.zero; omega
          · have h1 := g.v0_spec.1; rw [h] at h1; have := (g.w_spec t).1; omega,
          y, hyr, hynE, l', hw'⟩ rfl
    have hReachR_nbr : ∀ z y, ReachR z → G.adj z y → ReachR y ∨ y = r ∨ ∃ t : Fin 3, y = g.w t := by
      intro z y ⟨hznE, y0, hy0r, hy0nE, l, hw⟩ hadj
      by_cases hynE : y = r ∨ ∃ t : Fin 3, y = g.w t
      · exact Or.inr hynE
      · exact Or.inl ⟨hynE, y0, hy0r, hy0nE, l + 1, .step ⟨G.symm hadj, hynE, hznE⟩ hw⟩
    have hw_active : 1 ≤ outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) := by
      apply Nat.le_of_not_gt; intro h0
      have hw0 : ∀ t : Fin 3, outOf G m (g.w t) = 0 := fun t => by
        have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
          match t with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr (Or.inl rfl) | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
        rcases ht with rfl | rfl | rfl <;> omega
      have hfc := flow_cut_strong (G := G) (C := X₁) (m := m) ReachR (fun x hx => fm.bal x fun q => hx.1 (Or.inl q))
      -- `∑_{ReachR} X₁ / 2 = 0` since `xi ∈ Si` so `xi ∉ ReachR`!
      have hpair0 : total G.verts (fun x => if ReachR x then X₁ x / 2 else 0) = 0 :=
        total_zero_of_all_zero fun x _ => by
          by_cases hx : ReachR x
          · have hxxi : x ≠ xi := fun q => hReachR_not_Si xi (q ▸ hx) ⟨0, .refl _⟩
            by_cases hF : F x <;> simp [X₁, hx, hxxi, hF]
          · simp [hx]
      -- `cutIn(m, ReachR_act) = 0` since every neighbor of `ReachR` outside `ReachR` is `r` or `w t`, all with `out = 0`!
      have hcutIn0 : cutIn G m (fun x => ReachR x ∧ 0 < outOf G m x) = 0 := by
        unfold cutIn
        refine total_zero_of_all_zero fun u _ => ?_
        by_cases hu : ¬ (ReachR u ∧ 0 < outOf G m u)
        · simp only [if_pos hu]
          refine total_zero_of_all_zero fun v _ => ?_
          by_cases hv : ReachR v ∧ 0 < outOf G m v
          · simp only [if_pos hv]
            apply Nat.eq_zero_of_not_pos; intro hpos
            have hadj := fm.adj u v hpos
            rcases hReachR_nbr v u hv.1 (G.symm hadj) with huR | rfl | ⟨t, rfl⟩
            · exact hu ⟨huR, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
            · have := fm.stop v; omega
            · have := le_out (G := G) m (g.w t) v; have := hw0 t; omega
          · simp [hv]
        · simp [hu]
      -- `in(m, r) ≤ cutOut(m, ReachR_act)` since every `u` with `0 < m u r` is `∉ {r, w t}`, hence in `ReachR`!
      have hin_le_out : into G m r ≤ cutOut G m (fun x => ReachR x ∧ 0 < outOf G m x) := by
        have hcov : ∀ u, 0 < m u r → ReachR u ∧ 0 < outOf G m u := fun u hpos => by
          have hadj := fm.adj u r hpos
          have hur : u ≠ r := fun q => G.irrefl r (q ▸ hadj)
          have hunw : ∀ t, u ≠ g.w t := fun t q => by
            subst q; have := le_out (G := G) m (g.w t) r; have := hw0 t; omega
          have hunE : ¬ (u = r ∨ ∃ t : Fin 3, u = g.w t) := by
            rintro (rfl | ⟨t, rfl⟩)
            · exact hur rfl
            · exact hunw t rfl
          exact ⟨⟨hunE, u, hadj, hunE, 0, .refl u⟩, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
        have heq := arcSum_eq_in_of_cov (G := G) (m := m) (P := fun x => ReachR x ∧ 0 < outOf G m x) r hcov
        rw [← heq]
        exact arcSum_mono (fun _ h => h) (fun v hv => by subst hv; exact fun q => q.1.1 (Or.inl rfl))
      omega
    -- Step 2: Global `flow_cut_strong` on `V \ {r}` gives:
    -- `in(m, r) + out(v₀) + out(u i) + out(w 0) + out(w 1) + out(w 2) ≤ 3`!
    have hglob : into G m r + outOf G m g.v₀ + outOf G m (g.u i) +
        outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) ≤ 3 := by
      have hfc := flow_cut_strong (G := G) (C := X₁) (m := m) (fun z => z ≠ r) (fun x hx => fm.bal x hx)
      have hcutIn0 : cutIn G m (fun x => x ≠ r ∧ 0 < outOf G m x) = 0 := by
        unfold cutIn
        refine total_zero_of_all_zero fun u _ => ?_
        by_cases hu : ¬ (u ≠ r ∧ 0 < outOf G m u)
        · simp only [if_pos hu]
          refine total_zero_of_all_zero fun v _ => ?_
          by_cases hv : v ≠ r ∧ 0 < outOf G m v
          · simp only [if_pos hv]
            apply Nat.eq_zero_of_not_pos; intro hpos
            by_cases hur : u = r
            · subst u; have := fm.stop v; omega
            · exact hu ⟨hur, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
          · simp [hv]
        · simp [hu]
      have hcutOut_ge : into G m r ≤ cutOut G m (fun x => x ≠ r ∧ 0 < outOf G m x) := by
        have hcov : ∀ u, 0 < m u r → u ≠ r ∧ 0 < outOf G m u := fun u hpos =>
          ⟨fun q => by subst u; have := fm.stop r; omega, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
        rw [← arcSum_eq_in_of_cov (G := G) (m := m) (P := fun x => x ≠ r ∧ 0 < outOf G m x) r hcov]
        exact arcSum_mono (fun _ h => h) (fun v hv => by rw [hv]; exact fun q => q.1 rfl)
      have hpair3 : total G.verts (fun x => if x ≠ r then X₁ x / 2 else 0) = 3 := by
        have h1 : total G.verts (fun x => if x ≠ r then X₁ x / 2 else 0) =
            total G.verts (fun x => if x = xi then 3 else 0) :=
          total_congr fun x _ => by
            by_cases hxr : x = r
            · have hrx : r ≠ xi := fun q => hxi_notF (Or.inl (Or.inl q.symm))
              rw [hxr]; simp [hrx]
            · by_cases hxxi : x = xi
              · subst x; simp [hxr, X₁, hxi_notF]
              · by_cases hF : F x <;> simp [X₁, hxr, hxxi, hF]
        rw [h1, total_ite_eq G.nodup (G.complete xi)]
      have hX_w : ∀ t, X₁ (g.w t) = 0 := fun t => by
        have hFw : F (g.w t) := Or.inl (Or.inr (Or.inr ⟨t, rfl⟩))
        simp [X₁, hFw]
      have hzero_ge : outOf G m g.v₀ + outOf G m (g.u i) +
          outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) ≤
          total G.verts (fun x => if x ≠ r ∧ X₁ x = 0 then outOf G m x else 0) := by
        have hr_v0 : g.v₀ ≠ r := fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := g.L.zero; omega
        have hr_u : g.u i ≠ r := fun q => by have h1 := (g.u_spec i).1; rw [q] at h1; have := g.L.zero; omega
        have hr_w : ∀ t, g.w t ≠ r := fun t q => by have h1 := (g.w_spec t).1; rw [q] at h1; have := g.L.zero; omega
        have hv0_u : g.v₀ ≠ g.u i := fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.u_spec i).1; omega
        have hv0_w : ∀ t, g.v₀ ≠ g.w t := fun t q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.w_spec t).1; omega
        have hu_w : ∀ t, g.u i ≠ g.w t := fun t q => by have h1 := (g.u_spec i).1; rw [q] at h1; have := (g.w_spec t).1; omega
        have hw01 : g.w 0 ≠ g.w 1 := fun q => absurd (g.w_inj 0 1 q) (by decide)
        have hw02 : g.w 0 ≠ g.w 2 := fun q => absurd (g.w_inj 0 2 q) (by decide)
        have hw12 : g.w 1 ≠ g.w 2 := fun q => absurd (g.w_inj 1 2 q) (by decide)
        have hsum : total G.verts (fun x =>
            (if x = g.v₀ then outOf G m g.v₀ else 0) + (if x = g.u i then outOf G m (g.u i) else 0) +
            (if x = g.w 0 then outOf G m (g.w 0) else 0) + (if x = g.w 1 then outOf G m (g.w 1) else 0) +
            (if x = g.w 2 then outOf G m (g.w 2) else 0)) ≤
            total G.verts (fun x => if x ≠ r ∧ X₁ x = 0 then outOf G m x else 0) := by
          apply total_le_total; intro x _
          by_cases h1 : x = g.v₀
          · subst x; have h0 : X₁ g.v₀ = 0 := by simp [X₁, F, Ban]
            simp [hr_v0, h0, hv0_u, hv0_w]
          by_cases h2 : x = g.u i
          · subst x; have h0 : X₁ (g.u i) = 0 := by simp [X₁, F]
            simp [hr_u, h0, h1, hu_w]
          by_cases h3 : x = g.w 0
          · subst x; simp [hr_w 0, hX_w 0, h1, h2, hw01, hw02]
          by_cases h4 : x = g.w 1
          · subst x; simp [hr_w 1, hX_w 1, h1, h2, h3, hw12]
          by_cases h5 : x = g.w 2
          · subst x; simp [hr_w 2, hX_w 2, h1, h2, h3, h4]
          · simp [h1, h2, h3, h4, h5]
        rw [total_add, total_add, total_add, total_add,
            total_ite_eq G.nodup (G.complete g.v₀), total_ite_eq G.nodup (G.complete (g.u i)),
            total_ite_eq G.nodup (G.complete (g.w 0)), total_ite_eq G.nodup (G.complete (g.w 1)),
            total_ite_eq G.nodup (G.complete (g.w 2))] at hsum
        exact hsum
      omega
    -- Step 3: Apply `flow_cut_strong` on `U_rest z := ¬ Si z ∧ z ≠ r ∧ z ≠ g.u i ∧ z ≠ g.v₀`!
    -- `in(m, r) + ∑ out(w t) ≤ cutIn(U_rest_act) ≤ out(u i) + out(v₀) ≤ 1`, contradicting `2 ≤ 1`!
    let Urest (z : V) : Prop := ¬ Si z ∧ z ≠ r ∧ z ≠ g.u i ∧ z ≠ g.v₀
    have hfc_U := flow_cut_strong (G := G) (C := X₁) (m := m) Urest (fun x hx => fm.bal x hx.2.1)
    have hpairU0 : total G.verts (fun x => if Urest x then X₁ x / 2 else 0) = 0 :=
      total_zero_of_all_zero fun x _ => by
        by_cases hx : Urest x
        · have hxxi : x ≠ xi := fun q => hx.1 (q ▸ ⟨0, .refl _⟩)
          by_cases hF : F x <;> simp [X₁, hx, hxxi, hF]
        · simp [hx]
    have hU_w_ge : outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) ≤
        total G.verts (fun x => if Urest x ∧ X₁ x = 0 then outOf G m x else 0) := by
      have hX_w : ∀ t, X₁ (g.w t) = 0 := fun t => by
        have hFw : F (g.w t) := Or.inl (Or.inr (Or.inr ⟨t, rfl⟩))
        simp [X₁, hFw]
      have hw_U : ∀ t, Urest (g.w t) := fun t =>
        ⟨fun h => g.Q_notBan i (hSi_in_Q (g.w t) h) (Or.inr (Or.inr ⟨t, rfl⟩)),
         fun q => by have h1 := (g.w_spec t).1; rw [q] at h1; have := g.L.zero; omega,
         fun q => by have h1 := (g.w_spec t).1; rw [q] at h1; have := (g.u_spec i).1; omega,
         fun q => by have h1 := (g.w_spec t).1; rw [q] at h1; have := g.v0_spec.1; omega⟩
      have hw01 : g.w 0 ≠ g.w 1 := fun q => absurd (g.w_inj 0 1 q) (by decide)
      have hw02 : g.w 0 ≠ g.w 2 := fun q => absurd (g.w_inj 0 2 q) (by decide)
      have hw12 : g.w 1 ≠ g.w 2 := fun q => absurd (g.w_inj 1 2 q) (by decide)
      have hsum : total G.verts (fun x =>
          (if x = g.w 0 then outOf G m (g.w 0) else 0) + (if x = g.w 1 then outOf G m (g.w 1) else 0) +
          (if x = g.w 2 then outOf G m (g.w 2) else 0)) ≤
          total G.verts (fun x => if Urest x ∧ X₁ x = 0 then outOf G m x else 0) := by
        apply total_le_total; intro x _
        by_cases h1 : x = g.w 0
        · subst x; simp [hw_U 0, hX_w 0, hw01, hw02]
        by_cases h2 : x = g.w 1
        · subst x; simp [hw_U 1, hX_w 1, h1, hw12]
        by_cases h3 : x = g.w 2
        · subst x; simp [hw_U 2, hX_w 2, h1, h2]
        · simp [h1, h2, h3]
      rw [total_add, total_add, total_ite_eq G.nodup (G.complete (g.w 0)),
          total_ite_eq G.nodup (G.complete (g.w 1)), total_ite_eq G.nodup (G.complete (g.w 2))] at hsum
      exact hsum
    -- Every arc into `r` comes from `Urest_act`! (Neither `Si` nor `u i` nor `v₀` is adjacent to `r`!)
    have hnot_u_r : ¬ G.adj (g.u i) r := fun hadj => g.Q_no_r i (g.u i) ⟨0, .refl _⟩ hadj
    have hnot_v0_r : ¬ G.adj g.v₀ r := fun hadj => by
      obtain ⟨a, ha⟩ := g.grp_nonempty 0
      obtain ⟨a', ha', hsp⟩ := g.grp_split 0 a ha
      obtain ⟨b, hb⟩ := g.grp_nonempty 1
      have hdel4 : Delivers G (addBoard (addBoard (addBoard (single a 2) (single a' 2)) (single b 2)) (single g.v₀ 1)) g.v₀ 4 :=
        plus (plus (plus (parcel (g.grp_spec 0 a ha).2.2.2.2 1) (parcel (g.grp_spec 0 a' ha').2.2.2.2 1))
          (parcel (g.grp_spec 1 b hb).2.2.2.2 1)) (self (H := G) (t := g.v₀) 1)
      have hle : leBoard (addBoard (addBoard (addBoard (single a 2) (single a' 2)) (single b 2)) (single g.v₀ 1)) B := fun v => by
        have hsv := hsp v; dsimp only [addBoard, single] at hsv ⊢
        by_cases h0 : g.grp 0 v
        · have hvb : v ≠ b := fun q => absurd (g.grp_disj 0 1 v h0 (q ▸ hb)) (by decide)
          have hvv0 : v ≠ g.v₀ := fun q => g.grp_notBan 0 h0 (Or.inr (Or.inl q))
          rw [if_pos h0] at hsv; simp [hvb, hvv0] at hsv ⊢; omega
        · rw [if_neg h0] at hsv
          have hva : v ≠ a := fun q => h0 (q ▸ ha)
          have hva' : v ≠ a' := fun q => h0 (q ▸ ha')
          by_cases hvb : v = b
          · subst v; have hvv0 : b ≠ g.v₀ := fun q => g.grp_notBan 1 hb (Or.inr (Or.inl q))
            have := (g.grp_spec 1 b hb).2.1; simp [hva, hva', hvv0]; omega
          by_cases hvv0 : v = g.v₀
          · subst v; have := g.v0_spec.2; simp [hva, hva', hvb]; omega
          · simp [hva, hva', hvb, hvv0]
      exact hfail2 (send (delivers_mono G hle hdel4) hadj (k := 2) (by omega))
    have hcutOutU_ge : into G m r ≤ cutOut G m (fun x => Urest x ∧ 0 < outOf G m x) := by
      have hcov : ∀ u, 0 < m u r → Urest u ∧ 0 < outOf G m u := fun u hpos => by
        have hadj := fm.adj u r hpos
        refine ⟨⟨fun hS => g.Q_no_r i u (hSi_in_Q u hS) hadj,
          fun q => G.irrefl r (q ▸ hadj),
          fun q => hnot_u_r (q ▸ hadj),
          fun q => hnot_v0_r (q ▸ hadj)⟩, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
      rw [← arcSum_eq_in_of_cov (G := G) (m := m) (P := fun x => Urest x ∧ 0 < outOf G m x) r hcov]
      exact arcSum_mono (fun _ h => h) (fun v hv => by subst hv; exact fun q => q.1.2.1 rfl)
    -- Every arc entering `Urest_act` from outside comes from `{u i, v₀}`!
    have hcutInU_le : cutIn G m (fun x => Urest x ∧ 0 < outOf G m x) ≤ outOf G m (g.u i) + outOf G m g.v₀ := by
      have hle1 : cutIn G m (fun x => Urest x ∧ 0 < outOf G m x) ≤
          arcSum G m (fun u => u = g.u i ∨ u = g.v₀) (fun x => Urest x ∧ 0 < outOf G m x) := by
        unfold cutIn arcSum
        apply total_le_total; intro u _
        by_cases hu_uv : u = g.u i ∨ u = g.v₀
        · have hu_notU : ¬ (Urest u ∧ 0 < outOf G m u) := fun q => hu_uv.elim q.1.2.2.1 q.1.2.2.2
          simp [hu_uv, hu_notU]
        · simp only [if_neg hu_uv]
          by_cases hu_not : ¬ (Urest u ∧ 0 < outOf G m u)
          · simp only [if_pos hu_not]
            have hz : total G.verts (fun v => if Urest v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
              total_zero_of_all_zero fun v _ => by
                by_cases hv : Urest v ∧ 0 < outOf G m v
                · simp only [if_pos hv]
                  apply Nat.eq_zero_of_not_pos; intro hpos
                  have hadj := fm.adj u v hpos
                  by_cases hur : u = r
                  · subst u; have := fm.stop v; omega
                  by_cases huS : Si u
                  · rcases hSi_nbr u v huS hadj with hvS | hvu | hvv0
                    · exact hv.1.1 hvS
                    · exact hv.1.2.2.1 hvu
                    · exact hv.1.2.2.2 hvv0
                  · exact hu_not ⟨⟨huS, hur, fun q => hu_uv (Or.inl q), fun q => hu_uv (Or.inr q)⟩,
                      Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                · simp [hv]
            omega
          · simp [hu_not]
      have hne_uv : g.u i ≠ g.v₀ := fun q => by have := (g.u_spec i).1; have := g.v0_spec.1; rw [q] at *; omega
      have hsp := arcSum_disj_left (G := G) (m := m) (P₁ := fun u => u = g.u i) (P₂ := fun u => u = g.v₀)
        (Q := fun x => Urest x ∧ 0 < outOf G m x) (fun u ⟨h1, h2⟩ => hne_uv (h1.symm.trans h2))
      have ha1 := arcSum_le_out (G := G) (m := m) (g.u i) (fun x => Urest x ∧ 0 < outOf G m x)
      have ha2 := arcSum_le_out (G := G) (m := m) g.v₀ (fun x => Urest x ∧ 0 < outOf G m x)
      omega
    omega
  -- Now both `Q 0` and `Q 1` solve `r` disjointly -> `Delivers G B r 2`!
  have hw0 := g.win_of_bypass 0 (hbyp_all 0)
  have hw1 := g.win_of_bypass 1 (hbyp_all 1)
  have hle : leBoard (addBoard (fun v => if g.Q 0 v then B v else 0) (fun v => if g.Q 1 v then B v else 0)) B := fun v => by
    dsimp only [addBoard]
    by_cases h0 : g.Q 0 v
    · have h1 : ¬ g.Q 1 v := fun q => absurd (g.Q_disj 0 1 v h0 q) (by decide)
      simp [h0, h1]
    · by_cases h1 : g.Q 1 v <;> simp [h0, h1]
  exact hfail2 (delivers_mono G hle (plus hw0 hw1))

/-! ## 3. Case 2: Some component of `G - {r, w_0, w_1, w_2, v_0}` touches both `v_0` and `r` -/

theorem case2 (up : HasRootedUpper G r 1 G.order) (hfail2 : ¬ Delivers G B r 2)
    (hM : ∃ z, G.adj z r ∧ ¬ g.Ban z ∧ ∃ l, WalkLen g.H_noE g.v₀ z l) : False := by
  classical
  -- Step 1: Extract a walk in `H_M` (avoiding `r`, `w i`, AND `Q i`) from `g.v₀` to some `yM0 ∼ r`!
  let BanM (a : V) : Prop := a = r ∨ (∃ t : Fin 3, a = g.w t) ∨ (∃ t : Fin 3, g.Q t a)
  let H_M : Graph V := off G BanM
  have hv0_notBanM : ¬ BanM g.v₀ := by
    rintro (h | ⟨t, h⟩ | ⟨t, h⟩)
    · have h1 := g.v0_spec.1; rw [h] at h1; have := g.L.zero; omega
    · have h1 := g.v0_spec.1; rw [h] at h1; have := (g.w_spec t).1; omega
    · exact g.Q_notBan t h (Or.inr (Or.inl rfl))
  have hex_HM : ∃ y l, G.adj y r ∧ ¬ g.Ban y ∧ ¬ BanM y ∧ WalkLen H_M g.v₀ y l := by
    obtain ⟨z0, hz0r, hz0nb, l0, hw0⟩ := hM
    obtain ⟨l, ⟨y, hyr, hynb, hw⟩, hlmin⟩ := nat_least
      (fun n => ∃ z, G.adj z r ∧ ¬ g.Ban z ∧ WalkLen g.H_noE g.v₀ z n) ⟨l0, z0, hz0r, hz0nb, hw0⟩
    have hnotQ_walk : ∀ {k : Nat} {a : V}, k ≤ l → WalkLen g.H_noE g.v₀ a k →
        WalkLen g.H_noE a y (l - k) → ¬ (∃ t : Fin 3, g.Q t a) := by
      intro k a hkl hwa hway ⟨t, hat⟩
      have hwalk_Q_or_v0 : ∀ {n : Nat} {p q : V}, WalkLen g.H_noE p q n → g.Q t p →
          g.Q t q ∨ ∃ n', n' < n ∧ WalkLen g.H_noE g.v₀ q n' := by
        intro n; induction n with
        | zero => intro p q w hp; cases w; exact Or.inl hp
        | succ m ih =>
          intro p q w hp
          cases w with
          | @step _ mid _ _ e rest =>
            rcases g.Q_nbr t hp e.1 with hmidQ | rfl | rfl
            · rcases ih rest hmidQ with hq | ⟨n', hn', hw'⟩
              · exact Or.inl hq
              · exact Or.inr ⟨n', by omega, hw'⟩
            · exact Or.inr ⟨m, by omega, rest⟩
            · exact (e.2.2 (Or.inr ⟨t, rfl⟩)).elim
      rcases hwalk_Q_or_v0 hway hat with hyQ | ⟨n', hn', hw'⟩
      · exact g.Q_no_r t y hyQ hyr
      · exact hlmin n' (by omega) ⟨y, hyr, hynb, hw'⟩
    have aux : ∀ (m k : Nat) (a : V), k + m = l →
        WalkLen g.H_noE g.v₀ a k → WalkLen g.H_noE a y m → WalkLen H_M a y m := by
      intro m; induction m with
      | zero => intro k a _ _ hway; cases hway; exact .refl _
      | succ m ih =>
        intro k a hkm hwa hway
        cases hway with
        | @step _ b _ _ e rest =>
          have hna : ¬ BanM a := by
            rintro (h | ⟨t, h⟩ | ⟨t, h⟩)
            · exact e.2.1 (Or.inl h)
            · exact e.2.1 (Or.inr ⟨t, h⟩)
            · exact hnotQ_walk (k := k) (by omega) hwa (by rw [show l - k = m + 1 by omega]; exact .step e rest) ⟨t, h⟩
          have hwb : WalkLen g.H_noE g.v₀ b (k + 1) := walkLen_trans hwa (.step e (.refl b))
          have hnb : ¬ BanM b := by
            rintro (h | ⟨t, h⟩ | ⟨t, h⟩)
            · exact e.2.2 (Or.inl h)
            · exact e.2.2 (Or.inr ⟨t, h⟩)
            · exact hnotQ_walk (k := k + 1) (by omega) hwb (by rw [show l - (k + 1) = m by omega]; exact rest) ⟨t, h⟩
          exact .step ⟨e.1, hna, hnb⟩ (ih (k + 1) b (by omega) hwb rest)
    have hy_notBanM : ¬ BanM y := by
      rintro (rfl | ⟨t, rfl⟩ | ⟨t, hyQ⟩)
      · exact hynb (Or.inl rfl)
      · exact hynb (Or.inr (Or.inr ⟨t, rfl⟩))
      · exact g.Q_no_r t y hyQ hyr
    exact ⟨y, l, hyr, hynb, hy_notBanM, aux l 0 g.v₀ (by omega) (.refl g.v₀) hw⟩
  obtain ⟨yM0, lM0, hyM0r, hyM0_nb, hyM0_nBM, hwM0⟩ := hex_HM
  have hM_solves : ∀ j : Fin 3, ∃ xj, g.grp j xj ∧
      Solves G (fun v => if v = xj then 2 else if v = g.v₀ ∨ (¬ g.Ban v ∧ ¬ (∃ t : Fin 3, g.Q t v)) then 1 else 0) r := by
    intro j
    obtain ⟨xj, hxj⟩ := g.grp_nonempty j
    let SM (a : V) : Prop := a = g.v₀
    let TM (a : V) : Prop := ¬ g.Ban a ∧ ¬ BanM a ∧ G.adj a r
    obtain ⟨v_start, yM, IntM, _, hv_eq, ⟨hyM_nb, hyM_nBM, hyMr⟩, hIntM_spec, hdel_HM⟩ :=
      shortest_walk_delivers (H := H_M) SM TM ⟨lM0, g.v₀, yM0, rfl, ⟨hyM0_nb, hyM0_nBM, hyM0r⟩, hwM0⟩
    subst v_start
    have hdel_G : Delivers G (fun v => if v = g.v₀ then 2 else if IntM v then 1 else 0) yM 1 := by
      obtain ⟨E, hre, hE⟩ := hdel_HM
      exact ⟨E, reach_sub (H := H_M) (K := G) (fun _ _ h => h.1) hre, hE⟩
    have hIntM_ok : ∀ v, IntM v → ¬ g.Ban v ∧ ¬ (∃ t : Fin 3, g.Q t v) := fun v hv => by
      obtain ⟨hvv0, _, _, _, ⟨l1, hw1⟩, _⟩ := hIntM_spec v hv
      have hnBM : ¬ BanM v := by
        cases hw1 with
        | refl => exact (hvv0 rfl).elim
        | step e rest => exact walk_end_notBan (.step e rest)
      exact ⟨by rintro (rfl | rfl | ⟨t, rfl⟩)
                · exact hnBM (Or.inl rfl)
                · exact hvv0 rfl
                · exact hnBM (Or.inr (Or.inl ⟨t, rfl⟩)),
             fun h => hnBM (Or.inr (Or.inr h))⟩
    have hdel_v0 : Delivers G (addBoard (single xj 2) (single g.v₀ 1)) g.v₀ 2 :=
      plus (parcel (g.grp_spec j xj hxj).2.2.2.2 1) (self (H := G) (t := g.v₀) 1)
    have hwinM : Solves G (addBoard (addBoard (single xj 2) (single g.v₀ 1))
        (fun v => if IntM v ∨ v = yM then 1 else 0)) r := by
      obtain ⟨E1, hr1, hE1⟩ := hdel_v0
      have hr := reach_add_right G (fun v => if IntM v ∨ v = yM then 1 else 0) hr1
      have hwin_from_v0 : Solves G (addBoard (fun v => if v = g.v₀ then 2 else if IntM v then 1 else 0) (single yM 1)) r :=
        send (plus hdel_G (self (H := G) (t := yM) 1)) hyMr (k := 1) (by omega)
      have hle_mid : leBoard (addBoard (fun v => if v = g.v₀ then 2 else if IntM v then 1 else 0) (single yM 1))
          (addBoard E1 (fun v => if IntM v ∨ v = yM then 1 else 0)) := fun v => by
        dsimp only [addBoard, single]
        have hyM_ne_v0 : yM ≠ g.v₀ := fun q => hyM_nb (Or.inr (Or.inl q))
        have hyM_nInt : ¬ IntM yM := fun q => (hIntM_spec yM q).2.1 rfl
        by_cases hv0 : v = g.v₀
        · subst v; simp [hyM_ne_v0.symm]; omega
        by_cases hvy : v = yM
        · subst v; simp [hv0, hyM_nInt]
        · by_cases hI : IntM v <;> simp [hv0, hvy, hI]
      obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle_mid hwin_from_v0
      exact ⟨E2, reach_trans hr hr2, hE2⟩
    refine ⟨xj, hxj, delivers_mono G (fun v => ?_) hwinM⟩
    dsimp only [addBoard, single]
    have hxj_ne_v0 : xj ≠ g.v₀ := fun q => g.grp_notBan j hxj (Or.inr (Or.inl q))
    have hxj_inQ : ∃ t : Fin 3, g.Q t xj := ⟨j, g.Q_mem_grp j hxj⟩
    have hxj_nInt : ¬ IntM xj := fun q => (hIntM_ok xj q).2 hxj_inQ
    have hxj_ne_yM : xj ≠ yM := fun q => hyM_nBM (Or.inr (Or.inr (q ▸ hxj_inQ)))
    by_cases hvx : v = xj
    · subst v; simp [hxj_ne_v0, hxj_nInt, hxj_ne_yM]
    by_cases hv0 : v = g.v₀
    · subst v; have hv0_nInt : ¬ IntM g.v₀ := fun q => (hIntM_spec g.v₀ q).1 rfl
      have hv0_ne_yM : g.v₀ ≠ yM := fun q => hyM_nb (Or.inr (Or.inl q.symm))
      simp [hvx, hv0_nInt, hv0_ne_yM]
    · simp only [if_neg hvx, if_neg hv0, Nat.zero_add]
      by_cases hIv : IntM v
      · have hok := hIntM_ok v hIv
        simp [hIv, hok.1, hok.2]
      by_cases hvy : v = yM
      · subst v; have hnQ : ¬ ∃ t : Fin 3, g.Q t yM := fun h => hyM_nBM (Or.inr (Or.inr h))
        simp [hIv, hyM_nb, hnQ]
      · simp [hIv, hvy]
  -- Step 2: Therefore NO group `i` has a bypass to `w i` avoiding `u i`!
  let N (i : Fin 3) (z : V) : Prop :=
    ∃ x l, g.grp i x ∧ WalkLen (off G (fun a => g.Ban a ∨ a = g.u i)) x z l
  have hN_in_Q : ∀ i z, N i z → g.Q i z := fun i z ⟨x, l, hx, hw⟩ => by
    have hlift : ∀ {n : Nat} {a b : V}, WalkLen (off G (fun a => g.Ban a ∨ a = g.u i)) a b n → WalkLen g.H a b n := by
      intro n; induction n with
      | zero => intro a b w; cases w; exact .refl _
      | succ k ih => intro a b w; cases w with | step e r' => exact .step ⟨e.1, fun q => e.2.1 (Or.inl q), fun q => e.2.2 (Or.inl q)⟩ (ih r')
    obtain ⟨l0, hw0⟩ := g.Q_mem_grp i hx
    exact ⟨l0 + l, walkLen_trans hw0 (hlift hw)⟩
  have hN_ne_u : ∀ i z, N i z → z ≠ g.u i := fun i z ⟨x, l, hx, hw⟩ => by
    cases hw with
    | refl => exact fun q => by have h1 := (g.grp_spec i z hx).1; rw [q] at h1; have := (g.u_spec i).1; omega
    | step e rest => exact fun q => walk_end_notBan (.step e rest) (Or.inr q)
  have hN_no_w : ∀ i z, N i z → ¬ G.adj z (g.w i) := by
    intro i z ⟨x, l, hx, hw⟩ hzw
    have hzQ := hN_in_Q i z ⟨x, l, hx, hw⟩
    have hw1 := g.win_of_bypass i ⟨x, z, l, hx, g.Q_notBan i hzQ, hN_ne_u i z ⟨x, l, hx, hw⟩, hzw, hw⟩
    obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i :=
      if h : i = 0 then ⟨1, by rw [h]; decide⟩ else ⟨0, Ne.symm h⟩
    obtain ⟨xj, hxj, hw2⟩ := hM_solves j
    have hle : leBoard (addBoard (fun v => if g.Q i v then B v else 0)
        (fun v => if v = xj then 2 else if v = g.v₀ ∨ (¬ g.Ban v ∧ ¬ (∃ t : Fin 3, g.Q t v)) then 1 else 0)) B := fun v => by
      dsimp only [addBoard]
      by_cases hvQ : g.Q i v
      · have hne_xj : v ≠ xj := fun q => hji (g.Q_disj j i v (q ▸ g.Q_mem_grp j hxj) hvQ)
        have hne_v0 : v ≠ g.v₀ := fun q => g.Q_notBan i hvQ (Or.inr (Or.inl q))
        have hExQ : ∃ t : Fin 3, g.Q t v := ⟨i, hvQ⟩
        simp [hvQ, hne_xj, hne_v0, hExQ]
      · simp only [if_neg hvQ, Nat.zero_add]
        by_cases hvx : v = xj
        · subst v; have := (g.grp_spec j xj hxj).2.1; simp; omega
        by_cases hv0 : v = g.v₀
        · subst v; have := g.v0_spec.2; simp [hvx]; omega
        · by_cases hok : ¬ g.Ban v ∧ ¬ (∃ t : Fin 3, g.Q t v)
          · have hodd := g.notBan_odd hok.1
            have hcond : v = g.v₀ ∨ ¬ g.Ban v ∧ ¬ ∃ t : Fin 3, g.Q t v := Or.inr hok
            rw [if_neg hvx, if_pos hcond]; omega
          · have hncond : ¬ (v = g.v₀ ∨ ¬ g.Ban v ∧ ¬ ∃ t : Fin 3, g.Q t v) := fun h => h.elim hv0 hok
            rw [if_neg hvx, if_neg hncond]; omega
    exact hfail2 (delivers_mono G hle (plus hw1 hw2))
  have hN_nbr : ∀ i z y, N i z → G.adj z y → N i y ∨ y = g.u i ∨ y = g.v₀ := by
    intro i z y hz hadj
    rcases g.Q_nbr i (hN_in_Q i z hz) hadj with hyQ | rfl | rfl
    · by_cases hyu : y = g.u i
      · exact Or.inr (Or.inl hyu)
      · have hnbz : ¬ (g.Ban z ∨ z = g.u i) := fun h => h.elim (g.Q_notBan i (hN_in_Q i z hz)) (hN_ne_u i z hz)
        have hnby : ¬ (g.Ban y ∨ y = g.u i) := fun h => h.elim (g.Q_notBan i hyQ) hyu
        obtain ⟨x, l, hx, hw⟩ := hz
        exact Or.inl ⟨x, l + 1, hx, walkLen_trans hw (.step ⟨hadj, hnbz, hnby⟩ (.refl y))⟩
    · exact Or.inr (Or.inr rfl)
    · exact (hN_no_w i z hz hadj).elim
  -- Step 3: Delete `Del_sub := ⋃ (N i ∪ {u i})`, apply `vertexCut_deliver_defeat` (`k = 2`) to extract cut-vertex `d`!
  let Del_sub (z : V) : Prop := ∃ i : Fin 3, N i z ∨ z = g.u i
  let G' : Graph V := off G Del_sub
  let S_ext (z : V) : Prop := ¬ Del_sub z ∧ z ≠ r ∧ z ≠ g.v₀
  have hDel_in_Q : ∀ z, Del_sub z → ∃ i : Fin 3, g.Q i z := by
    rintro z ⟨i, hz | rfl⟩
    · exact ⟨i, hN_in_Q i z hz⟩
    · exact ⟨i, ⟨0, .refl _⟩⟩
  have hBan_notDel : ∀ z, g.Ban z → ¬ Del_sub z := fun z hbz hd => by
    obtain ⟨i, hi⟩ := hDel_in_Q z hd; exact g.Q_notBan i hi hbz
  have hBstar_fail : ¬ Delivers G' (fun v => if v = g.v₀ then 4 else if S_ext v then 1 else 0) r 2 := by
    intro hdel
    obtain ⟨x0, hx0⟩ := g.grp_nonempty 0; obtain ⟨x0', hx0', hsp0⟩ := g.grp_split 0 x0 hx0
    obtain ⟨x1, hx1⟩ := g.grp_nonempty 1; obtain ⟨x1', hx1', hsp1⟩ := g.grp_split 1 x1 hx1
    obtain ⟨x2, hx2⟩ := g.grp_nonempty 2; obtain ⟨x2', hx2', hsp2⟩ := g.grp_split 2 x2 hx2
    have hdv0 : Delivers G (addBoard (addBoard (addBoard (single x0 2) (single x1 2)) (single x2 2)) (single g.v₀ 1)) g.v₀ 4 :=
      plus (plus (plus (parcel (g.grp_spec 0 x0 hx0).2.2.2.2 1) (parcel (g.grp_spec 1 x1 hx1).2.2.2.2 1))
        (parcel (g.grp_spec 2 x2 hx2).2.2.2.2 1)) (self (H := G) (t := g.v₀) 1)
    have hdw0 : Delivers G (addBoard (single x0' 2) (single (g.u 0) 1)) (g.w 0) 1 :=
      send (plus (parcel (g.grp_spec 0 x0' hx0').2.2.2.1 1) (self (H := G) (t := g.u 0) 1)) (g.u_spec 0).2.2 (k := 1) (by omega)
    have hdw1 : Delivers G (addBoard (single x1' 2) (single (g.u 1) 1)) (g.w 1) 1 :=
      send (plus (parcel (g.grp_spec 1 x1' hx1').2.2.2.1 1) (self (H := G) (t := g.u 1) 1)) (g.u_spec 1).2.2 (k := 1) (by omega)
    have hdw2 : Delivers G (addBoard (single x2' 2) (single (g.u 2) 1)) (g.w 2) 1 :=
      send (plus (parcel (g.grp_spec 2 x2' hx2').2.2.2.1 1) (self (H := G) (t := g.u 2) 1)) (g.u_spec 2).2.2 (k := 1) (by omega)
    obtain ⟨Ev0, hrv0, hEv0⟩ := hdv0
    obtain ⟨Ew0, hrw0, hEw0⟩ := hdw0
    obtain ⟨Ew1, hrw1, hEw1⟩ := hdw1
    obtain ⟨Ew2, hrw2, hEw2⟩ := hdw2
    let Rem : Board V := fun v => if S_ext v ∧ ∀ t : Fin 3, v ≠ g.w t then 1 else 0
    let Pre : Board V := addBoard (addBoard (addBoard (addBoard
      (addBoard (addBoard (addBoard (single x0 2) (single x1 2)) (single x2 2)) (single g.v₀ 1))
      (addBoard (single x0' 2) (single (g.u 0) 1)))
      (addBoard (single x1' 2) (single (g.u 1) 1)))
      (addBoard (single x2' 2) (single (g.u 2) 1))) Rem
    have hPre_le : leBoard Pre B := fun v => by
      have hs0 := hsp0 v; have hs1 := hsp1 v; have hs2 := hsp2 v
      dsimp only [Pre, Rem, addBoard, single] at hs0 hs1 hs2 ⊢
      by_cases h0 : g.grp 0 v
      · have h1 : ¬ g.grp 1 v := fun q => absurd (g.grp_disj 0 1 v h0 q) (by decide)
        have h2 : ¬ g.grp 2 v := fun q => absurd (g.grp_disj 0 2 v h0 q) (by decide)
        have hvx1 : v ≠ x1 := fun q => h1 (q ▸ hx1)
        have hvx1' : v ≠ x1' := fun q => h1 (q ▸ hx1')
        have hvx2 : v ≠ x2 := fun q => h2 (q ▸ hx2)
        have hvx2' : v ≠ x2' := fun q => h2 (q ▸ hx2')
        have hvv0 : v ≠ g.v₀ := fun q => g.grp_notBan 0 h0 (Or.inr (Or.inl q))
        have hvu : ∀ t, v ≠ g.u t := fun t q => by have h1' := (g.grp_spec 0 v h0).1; rw [q] at h1'; have := (g.u_spec t).1; omega
        have hnS : ¬ S_ext v := fun q => q.1 ⟨0, Or.inl ⟨v, 0, h0, .refl _⟩⟩
        rw [if_pos h0] at hs0
        simp only [if_neg hvx1, if_neg hvx1', if_neg hvx2, if_neg hvx2', if_neg hvv0, if_neg (hvu 0),
          if_neg (hvu 1), if_neg (hvu 2), if_neg (fun q : S_ext v ∧ _ => hnS q.1)]
        by_cases a : v = x0 <;> by_cases b : v = x0' <;> simp [a, b] at hs0 ⊢ <;> omega
      by_cases h1 : g.grp 1 v
      · have h2 : ¬ g.grp 2 v := fun q => absurd (g.grp_disj 1 2 v h1 q) (by decide)
        have hvx0 : v ≠ x0 := fun q => h0 (q ▸ hx0)
        have hvx0' : v ≠ x0' := fun q => h0 (q ▸ hx0')
        have hvx2 : v ≠ x2 := fun q => h2 (q ▸ hx2)
        have hvx2' : v ≠ x2' := fun q => h2 (q ▸ hx2')
        have hvv0 : v ≠ g.v₀ := fun q => g.grp_notBan 1 h1 (Or.inr (Or.inl q))
        have hvu : ∀ t, v ≠ g.u t := fun t q => by have h1' := (g.grp_spec 1 v h1).1; rw [q] at h1'; have := (g.u_spec t).1; omega
        have hnS : ¬ S_ext v := fun q => q.1 ⟨1, Or.inl ⟨v, 0, h1, .refl _⟩⟩
        rw [if_pos h1] at hs1
        simp only [if_neg hvx0, if_neg hvx0', if_neg hvx2, if_neg hvx2', if_neg hvv0, if_neg (hvu 0),
          if_neg (hvu 1), if_neg (hvu 2), if_neg (fun q : S_ext v ∧ _ => hnS q.1)]
        by_cases a : v = x1 <;> by_cases b : v = x1' <;> simp [a, b] at hs1 ⊢ <;> omega
      by_cases h2 : g.grp 2 v
      · have hvx0 : v ≠ x0 := fun q => h0 (q ▸ hx0)
        have hvx0' : v ≠ x0' := fun q => h0 (q ▸ hx0')
        have hvx1 : v ≠ x1 := fun q => h1 (q ▸ hx1)
        have hvx1' : v ≠ x1' := fun q => h1 (q ▸ hx1')
        have hvv0 : v ≠ g.v₀ := fun q => g.grp_notBan 2 h2 (Or.inr (Or.inl q))
        have hvu : ∀ t, v ≠ g.u t := fun t q => by have h1' := (g.grp_spec 2 v h2).1; rw [q] at h1'; have := (g.u_spec t).1; omega
        have hnS : ¬ S_ext v := fun q => q.1 ⟨2, Or.inl ⟨v, 0, h2, .refl _⟩⟩
        rw [if_pos h2] at hs2
        simp only [if_neg hvx0, if_neg hvx0', if_neg hvx1, if_neg hvx1', if_neg hvv0, if_neg (hvu 0),
          if_neg (hvu 1), if_neg (hvu 2), if_neg (fun q : S_ext v ∧ _ => hnS q.1)]
        by_cases a : v = x2 <;> by_cases b : v = x2' <;> simp [a, b] at hs2 ⊢ <;> omega
      · have hvx0 : v ≠ x0 := fun q => h0 (q ▸ hx0)
        have hvx0' : v ≠ x0' := fun q => h0 (q ▸ hx0')
        have hvx1 : v ≠ x1 := fun q => h1 (q ▸ hx1)
        have hvx1' : v ≠ x1' := fun q => h1 (q ▸ hx1')
        have hvx2 : v ≠ x2 := fun q => h2 (q ▸ hx2)
        have hvx2' : v ≠ x2' := fun q => h2 (q ▸ hx2')
        simp only [if_neg hvx0, if_neg hvx0', if_neg hvx1, if_neg hvx1', if_neg hvx2, if_neg hvx2', Nat.zero_add]
        have hu01 : g.u 0 ≠ g.u 1 := fun q => absurd (g.u_inj 0 1 q) (by decide)
        have hu02 : g.u 0 ≠ g.u 2 := fun q => absurd (g.u_inj 0 2 q) (by decide)
        have hu12 : g.u 1 ≠ g.u 2 := fun q => absurd (g.u_inj 1 2 q) (by decide)
        have hv0u : ∀ t, g.v₀ ≠ g.u t := fun t q => by have h1' := g.v0_spec.1; rw [q] at h1'; have := (g.u_spec t).1; omega
        by_cases hvv0 : v = g.v₀
        · subst v; have hnR : ¬ (S_ext g.v₀ ∧ ∀ t : Fin 3, g.v₀ ≠ g.w t) := fun q => q.1.2.2 rfl
          have := g.v0_spec.2
          simp [hv0u, hnR]; omega
        by_cases hvu0 : v = g.u 0
        · subst v; have hnR : ¬ (S_ext (g.u 0) ∧ ∀ t : Fin 3, g.u 0 ≠ g.w t) := fun q => q.1.1 ⟨0, Or.inr rfl⟩
          have := (g.u_spec 0).2.1
          simp [hvv0, hu01, hu02, hnR]; omega
        by_cases hvu1 : v = g.u 1
        · subst v; have hnR : ¬ (S_ext (g.u 1) ∧ ∀ t : Fin 3, g.u 1 ≠ g.w t) := fun q => q.1.1 ⟨1, Or.inr rfl⟩
          have := (g.u_spec 1).2.1
          simp [hvv0, hvu0, hu12, hnR]; omega
        by_cases hvu2 : v = g.u 2
        · subst v; have hnR : ¬ (S_ext (g.u 2) ∧ ∀ t : Fin 3, g.u 2 ≠ g.w t) := fun q => q.1.1 ⟨2, Or.inr rfl⟩
          have := (g.u_spec 2).2.1
          simp [hvv0, hvu0, hvu1, hnR]; omega
        · simp only [if_neg hvv0, if_neg hvu0, if_neg hvu1, if_neg hvu2, Nat.zero_add]
          by_cases hR : S_ext v ∧ ∀ t : Fin 3, v ≠ g.w t
          · have hnb : ¬ g.Ban v := by
              rintro (rfl | rfl | ⟨t, rfl⟩)
              · exact hR.1.2.1 rfl
              · exact hR.1.2.2 rfl
              · exact hR.2 t rfl
            have hodd := g.notBan_odd hnb
            simp [hR]; omega
          · simp [hR]
    let Post := addBoard (addBoard (addBoard (addBoard Ev0 Ew0) Ew1) Ew2) Rem
    have hreach_post : Reach G Pre Post := by
      have r1 := reach_add_right G (addBoard (single x0' 2) (single (g.u 0) 1)) hrv0
      have r2 := reach_add_left G Ev0 hrw0
      have r12 := reach_trans r1 r2
      have r3 := reach_add_right G (addBoard (single x1' 2) (single (g.u 1) 1)) r12
      have r4 := reach_add_left G (addBoard Ev0 Ew0) hrw1
      have r123 := reach_trans r3 r4
      have r5 := reach_add_right G (addBoard (single x2' 2) (single (g.u 2) 1)) r123
      have r6 := reach_add_left G (addBoard (addBoard Ev0 Ew0) Ew1) hrw2
      have r1234 := reach_trans r5 r6
      exact reach_add_right G Rem r1234
    have hBstar_le : leBoard (fun v => if v = g.v₀ then 4 else if S_ext v then 1 else 0) Post := fun v => by
      dsimp only [Post, Rem, addBoard]
      by_cases hv0 : v = g.v₀
      · subst v; simp; omega
      simp only [if_neg hv0]
      by_cases hSv : S_ext v
      · rw [if_pos hSv]
        by_cases h0 : v = g.w 0
        · subst v; omega
        by_cases h1 : v = g.w 1
        · subst v; omega
        by_cases h2 : v = g.w 2
        · subst v; omega
        · have hall : ∀ t : Fin 3, v ≠ g.w t := fun t => by
            match t with
            | ⟨0, _⟩ => exact h0
            | ⟨1, _⟩ => exact h1
            | ⟨2, _⟩ => exact h2
          simp [hSv, hall]
      · simp [hSv]
    obtain ⟨Ef, hrf, hEf⟩ := hdel
    have hdel_G : Delivers G Post r 2 := delivers_mono G hBstar_le ⟨Ef, reach_sub (H := G') (K := G) (fun _ _ h => h.1) hrf, hEf⟩
    obtain ⟨Ef2, hrf2, hEf2⟩ := hdel_G
    exact hfail2 (delivers_mono G hPre_le ⟨Ef2, reach_trans hreach_post hrf2, hEf2⟩)
  obtain ⟨c, hc_r_in, hc_v0_nin, hc_v0_nmid, hc_mid_lt2⟩ :=
    vertexCut_deliver_defeat (H := G') (src := g.v₀) (tgt := r) 2 S_ext (fun h => h.2.2 rfl) hBstar_fail
  have hc_v0_a : c.a g.v₀ = true := by
    cases ha : c.a g.v₀
    · exfalso
      cases hb : c.b g.v₀
      · simp [Prepub.VertexCut.inner, hb] at hc_v0_nin
      · simp [Prepub.mid, ha, hb] at hc_v0_nmid
    · rfl
  have hc_r_b : c.b r = false := by
    cases hb : c.b r
    · rfl
    · simp [Prepub.VertexCut.inner, hb] at hc_r_in
  have hc_r_a : c.a r = false := by
    cases ha : c.a r
    · rfl
    · have := c.closed r r ha (Or.inl rfl); rw [this] at hc_r_b; simp at hc_r_b
  have hHM_to_G' : ∀ a b, H_M.adj a b → G'.adj a b := fun a b h =>
    ⟨h.1, fun hd => by obtain ⟨t, ht⟩ := hDel_in_Q a hd; exact h.2.1 (Or.inr (Or.inr ⟨t, ht⟩)),
          fun hd => by obtain ⟨t, ht⟩ := hDel_in_Q b hd; exact h.2.2 (Or.inr (Or.inr ⟨t, ht⟩))⟩
  have hc_yM0_a : c.a yM0 = false := by
    cases ha : c.a yM0
    · rfl
    · have hnr : ¬ Del_sub r := hBan_notDel r (Or.inl rfl)
      have hny : ¬ Del_sub yM0 := fun hd => by obtain ⟨t, ht⟩ := hDel_in_Q yM0 hd; exact hyM0_nBM (Or.inr (Or.inr ⟨t, ht⟩))
      have := c.closed yM0 r ha (Or.inr ⟨hyM0r, hny, hnr⟩); rw [this] at hc_r_b; simp at hc_r_b
  have hex_d : ∃ d l1 l2, mid G' c d = true ∧ ¬ BanM d ∧ ¬ g.Ban d ∧ S_ext d ∧
      WalkLen H_M g.v₀ d l1 ∧ WalkLen H_M d yM0 l2 := by
    have cross : ∀ (l : Nat) (a : V), c.a a = true → ¬ BanM a → WalkLen H_M a yM0 l →
        ∃ d l1 l2, mid G' c d = true ∧ ¬ BanM d ∧ WalkLen H_M a d l1 ∧ WalkLen H_M d yM0 l2 := by
      intro l; induction l with
      | zero => intro a ha _ hw; cases hw; rw [hc_yM0_a] at ha; simp at ha
      | succ k ih =>
        intro a ha hna hw
        cases hw with
        | @step _ b _ _ e rest =>
          cases hb : c.a b
          · have hcb : c.b b = true := c.closed a b ha (Or.inr (hHM_to_G' a b e))
            have hmid : mid G' c b = true := by simp [Prepub.mid, hb, hcb]
            exact ⟨b, 1, k, hmid, e.2.2, .step e (.refl b), rest⟩
          · obtain ⟨d, l1, l2, hm, hnd, hw1, hw2⟩ := ih b hb e.2.2 rest
            exact ⟨d, l1 + 1, l2, hm, hnd, .step e hw1, hw2⟩
    obtain ⟨d, l1, l2, hmid, hndBM, hw1, hw2⟩ := cross lM0 g.v₀ hc_v0_a hv0_notBanM hwM0
    have hd_ne_v0 : d ≠ g.v₀ := fun q => by rw [q] at hmid; rw [hc_v0_nmid] at hmid; simp at hmid
    have hd_nb : ¬ g.Ban d := by
      rintro (rfl | rfl | ⟨t, rfl⟩)
      · exact hndBM (Or.inl rfl)
      · exact hd_ne_v0 rfl
      · exact hndBM (Or.inr (Or.inl ⟨t, rfl⟩))
    have hd_S : S_ext d := ⟨fun hd => by obtain ⟨t, ht⟩ := hDel_in_Q d hd; exact hndBM (Or.inr (Or.inr ⟨t, ht⟩)),
      fun q => hd_nb (Or.inl q), hd_ne_v0⟩
    exact ⟨d, l1, l2, hmid, hndBM, hd_nb, hd_S, hw1, hw2⟩
  obtain ⟨d, ld1, ld2, hd_mid, hd_nBM, hd_nb, hd_S, hwd1, hwd2⟩ := hex_d
  have hd_a_false : c.a d = false := by
    cases ha : c.a d
    · rfl
    · simp [Prepub.mid, ha] at hd_mid
  have hmid_uniq : ∀ z, mid G' c z = true → S_ext z → z = d := by
    intro z hmz hSz
    apply Classical.byContradiction; intro hne
    have hge2 : 2 ≤ total G'.verts (fun v => if mid G' c v = true ∧ S_ext v then 1 else 0) := by
      have h1 : total G'.verts (fun v => (if v = d then 1 else 0) + (if v = z then 1 else 0)) ≤
          total G'.verts (fun v => if mid G' c v = true ∧ S_ext v then 1 else 0) := by
        apply total_le_total; intro v _
        by_cases h1 : v = d
        · subst v; simp [Ne.symm hne, hd_mid, hd_S]
        by_cases h2 : v = z
        · subst v; simp [h1, hmz, hSz]
        · simp [h1, h2]
      rw [total_add, total_ite_eq G'.nodup (G'.complete d), total_ite_eq G'.nodup (G'.complete z)] at h1; exact h1
    omega
  let L_side (z : V) : Prop := ¬ Del_sub z ∧ c.a z = true
  let R_side (z : V) : Prop := ¬ Del_sub z ∧ c.a z = false ∧ z ≠ d
  have hL_v0 : L_side g.v₀ := ⟨hBan_notDel g.v₀ (Or.inr (Or.inl rfl)), hc_v0_a⟩
  have hR_r : R_side r := ⟨hBan_notDel r (Or.inl rfl), hc_r_a, fun q => hd_nb (Or.inl q.symm)⟩
  have hR_w : ∀ t : Fin 3, R_side (g.w t) := fun t => by
    have hnw : ¬ Del_sub (g.w t) := hBan_notDel (g.w t) (Or.inr (Or.inr ⟨t, rfl⟩))
    have hca : c.a (g.w t) = false := by
      cases ha : c.a (g.w t)
      · rfl
      · have hcb := c.closed (g.w t) r ha (Or.inr ⟨(g.w_spec t).2.2, hnw, hBan_notDel r (Or.inl rfl)⟩)
        rw [hcb] at hc_r_b; simp at hc_r_b
    exact ⟨hnw, hca, fun q => hd_nb (Or.inr (Or.inr ⟨t, q.symm⟩))⟩
  have hLR_no_edge : ∀ a b, L_side a → R_side b → ¬ G.adj a b := by
    intro a b ha hb hadj
    have hcb : c.b b = true := c.closed a b ha.2 (Or.inr ⟨hadj, ha.1, hb.1⟩)
    have hmb : mid G' c b = true := by simp [Prepub.mid, hb.2.1, hcb]
    by_cases hbr : b = r
    · subst b; rw [hc_r_b] at hcb; simp at hcb
    have hbv0 : b ≠ g.v₀ := fun q => by have h := hb.2.1; rw [q, hc_v0_a] at h; simp at h
    exact hb.2.2 (hmid_uniq b hmb ⟨hb.1, hbr, hbv0⟩)
  let Ri (i : Fin 3) (z : V) : Prop := g.Q i z ∧ R_side z
  let Rcore (z : V) : Prop := R_side z ∧ z ≠ r ∧ ¬ (∃ i : Fin 3, g.Q i z)
  let Lcore (z : V) : Prop := L_side z ∧ z ≠ g.v₀ ∧ ¬ (∃ i : Fin 3, g.Q i z)
  let Bi (i : Fin 3) (z : V) : Prop := N i z ∨ (L_side z ∧ g.Q i z)
  have hRcore_w : ∀ t : Fin 3, Rcore (g.w t) := fun t =>
    ⟨hR_w t, fun q => by have h1 := (g.w_spec t).1; rw [q] at h1; have := g.L.zero; omega,
     fun ⟨j, hj⟩ => g.Q_notBan j hj (Or.inr (Or.inr ⟨t, rfl⟩))⟩
  have hRi_nbr : ∀ i z y, Ri i z → G.adj z y → Ri i y ∨ y = g.u i ∨ y = g.w i := by
    intro i z y ⟨hzQ, hzR⟩ hadj
    rcases g.Q_nbr i hzQ hadj with hyQ | hyv0 | hyw
    · by_cases hyu : y = g.u i
      · exact Or.inr (Or.inl hyu)
      · have hynDel : ¬ Del_sub y := by
          rintro ⟨j, hyN | hyuj⟩
          · have hij : j = i := g.Q_disj j i y (hN_in_Q j y hyN) hyQ
            subst hij
            rcases hN_nbr j y z hyN (G.symm hadj) with hzN | hzu | hzv0
            · exact hzR.1 ⟨j, Or.inl hzN⟩
            · exact hzR.1 ⟨j, Or.inr hzu⟩
            · have h := hzR.2.1; rw [hzv0, hc_v0_a] at h; exact absurd h (by decide)
          · have hij : j = i := g.Q_disj j i y (hyuj ▸ ⟨0, .refl _⟩) hyQ
            subst hij; exact hyu hyuj
        have hyca : c.a y = false := by
          cases ha : c.a y
          · rfl
          · exact (hLR_no_edge y z ⟨hynDel, ha⟩ hzR (G.symm hadj)).elim
        have hyd : y ≠ d := fun q => hd_nBM (Or.inr (Or.inr ⟨i, q ▸ hyQ⟩))
        exact Or.inl ⟨hyQ, hynDel, hyca, hyd⟩
    · exact (hLR_no_edge g.v₀ z hL_v0 hzR (hyv0 ▸ G.symm hadj)).elim
    · exact Or.inr (Or.inr hyw)
  have hRcore_nbr : ∀ z y, Rcore z → G.adj z y →
      Rcore y ∨ y = r ∨ y = d ∨ (∃ i : Fin 3, z = g.w i ∧ (Ri i y ∨ y = g.u i)) := by
    intro z y ⟨hzR, hzr, hznQ⟩ hadj
    by_cases hyr : y = r
    · exact Or.inr (Or.inl hyr)
    by_cases hyd : y = d
    · exact Or.inr (Or.inr (Or.inl hyd))
    by_cases hyQ : ∃ i : Fin 3, g.Q i y
    · obtain ⟨i, hiQ⟩ := hyQ
      rcases g.Q_nbr i hiQ (G.symm hadj) with hzQ | hzv0 | hzw
      · exact (hznQ ⟨i, hzQ⟩).elim
      · have h := hzR.2.1; rw [hzv0, hc_v0_a] at h; exact absurd h (by decide)
      · by_cases hyu : y = g.u i
        · exact Or.inr (Or.inr (Or.inr ⟨i, hzw, Or.inr hyu⟩))
        · have hynDel : ¬ Del_sub y := by
            rintro ⟨j, hyN | hyuj⟩
            · have hij : j = i := g.Q_disj j i y (hN_in_Q j y hyN) hiQ
              subst hij; exact hN_no_w j y hyN (hzw ▸ G.symm hadj)
            · have hij : j = i := g.Q_disj j i y (hyuj ▸ ⟨0, .refl _⟩) hiQ
              subst hij; exact hyu hyuj
          have hyca : c.a y = false := by
            cases ha : c.a y
            · rfl
            · exact (hLR_no_edge y z ⟨hynDel, ha⟩ hzR (G.symm hadj)).elim
          exact Or.inr (Or.inr (Or.inr ⟨i, hzw, Or.inl ⟨hiQ, hynDel, hyca, hyd⟩⟩))
    · have hynDel : ¬ Del_sub y := fun hd => hyQ (hDel_in_Q y hd)
      have hyca : c.a y = false := by
        cases ha : c.a y
        · rfl
        · exact (hLR_no_edge y z ⟨hynDel, ha⟩ hzR (G.symm hadj)).elim
      exact Or.inl ⟨⟨hynDel, hyca, hyd⟩, hyr, hyQ⟩
  have hLcore_nbr : ∀ z y, Lcore z → G.adj z y → Lcore y ∨ y = g.v₀ ∨ y = d := by
    intro z y ⟨hzL, hzv0, hznQ⟩ hadj
    by_cases hyv0 : y = g.v₀
    · exact Or.inr (Or.inl hyv0)
    by_cases hyd : y = d
    · exact Or.inr (Or.inr hyd)
    have hynQ : ¬ (∃ i : Fin 3, g.Q i y) := fun ⟨i, hiQ⟩ => by
      rcases g.Q_nbr i hiQ (G.symm hadj) with hzQ | hzv0' | hzw
      · exact hznQ ⟨i, hzQ⟩
      · exact hzv0 hzv0'
      · have hwR := (hR_w i).2.1; rw [← hzw, hzL.2] at hwR; exact absurd hwR (by decide)
    have hynDel : ¬ Del_sub y := fun hd => hynQ (hDel_in_Q y hd)
    have hyca : c.a y = true := by
      cases ha : c.a y
      · exact (hLR_no_edge z y hzL ⟨hynDel, ha, hyd⟩ hadj).elim
      · rfl
    exact Or.inl ⟨⟨hynDel, hyca⟩, hyv0, hynQ⟩
  have hBi_nbr : ∀ i z y, Bi i z → G.adj z y → Bi i y ∨ y = g.u i ∨ y = g.v₀ := by
    intro i z y hz hadj
    rcases hz with hzN | ⟨hzL, hzQ⟩
    · rcases hN_nbr i z y hzN hadj with hyN | h1 | h2
      · exact Or.inl (Or.inl hyN)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rcases g.Q_nbr i hzQ hadj with hyQ | hyv0 | hyw
      · by_cases hyu : y = g.u i
        · exact Or.inr (Or.inl hyu)
        by_cases hyN : N i y
        · exact Or.inl (Or.inl hyN)
        · have hynDel : ¬ Del_sub y := by
            rintro ⟨j, hjN | hyuj⟩
            · have hij : j = i := g.Q_disj j i y (hN_in_Q j y hjN) hyQ
              subst hij; exact hyN hjN
            · have hij : j = i := g.Q_disj j i y (hyuj ▸ ⟨0, .refl _⟩) hyQ
              subst hij; exact hyu hyuj
          have hyd : y ≠ d := fun q => hd_nBM (Or.inr (Or.inr ⟨i, q ▸ hyQ⟩))
          have hyca : c.a y = true := by
            cases ha : c.a y
            · exact (hLR_no_edge z y hzL ⟨hynDel, ha, hyd⟩ hadj).elim
            · rfl
          exact Or.inl (Or.inr ⟨⟨hynDel, hyca⟩, hyQ⟩)
      · exact Or.inr (Or.inr hyv0)
      · exact (hLR_no_edge z (g.w i) hzL (hR_w i) (hyw ▸ hadj)).elim
  have hui_nbr : ∀ i y, G.adj (g.u i) y → Bi i y ∨ y = g.v₀ ∨ Ri i y ∨ y = g.w i := by
    intro i y hadj
    rcases g.Q_nbr i ⟨0, .refl _⟩ hadj with hyQ | hyv0 | hyw
    · by_cases hyN : N i y
      · exact Or.inl (Or.inl hyN)
      · have hynDel : ¬ Del_sub y := by
          rintro ⟨j, hjN | hyuj⟩
          · have hij : j = i := g.Q_disj j i y (hN_in_Q j y hjN) hyQ
            subst hij; exact hyN hjN
          · have hij : j = i := g.Q_disj j i y (hyuj ▸ ⟨0, .refl _⟩) hyQ
            subst j; exact G.irrefl (g.u i) (hyuj ▸ hadj)
        have hyd : y ≠ d := fun q => hd_nBM (Or.inr (Or.inr ⟨i, q ▸ hyQ⟩))
        cases ha : c.a y
        · exact Or.inr (Or.inr (Or.inl ⟨hyQ, hynDel, ha, hyd⟩))
        · exact Or.inl (Or.inr ⟨⟨hynDel, ha⟩, hyQ⟩)
    · exact Or.inr (Or.inl hyv0)
    · exact Or.inr (Or.inr (Or.inr hyw))
  -- Step 4: Test board `X₂(b)`!
  obtain ⟨x0, hx0⟩ := g.grp_nonempty 0
  obtain ⟨x1, hx1⟩ := g.grp_nonempty 1
  obtain ⟨x2, hx2⟩ := g.grp_nonempty 2
  have hx01 : x0 ≠ x1 := fun q => absurd (g.grp_disj 0 1 x0 hx0 (q ▸ hx1)) (by decide)
  have hx02 : x0 ≠ x2 := fun q => absurd (g.grp_disj 0 2 x0 hx0 (q ▸ hx2)) (by decide)
  have hx12 : x1 ≠ x2 := fun q => absurd (g.grp_disj 1 2 x1 hx1 (q ▸ hx2)) (by decide)
  have hX2_flow : ∀ b : V, S_ext b → b ≠ d → (∀ t : Fin 3, b ≠ g.w t) →
      let F2 : V → Prop := fun z => g.Ban z ∨ z = g.u 0 ∨ z = d ∨ z = b
      let X2 : Board V := fun z => if F2 z then 0 else if z = x0 then 5 else if z = x1 ∨ z = x2 then 3 else 1
      ∃ m : Arcs V, Flow G r X2 m ∧
        into G m r = 1 ∧ outOf G m g.v₀ = 2 ∧ outOf G m d = 1 ∧
        outOf G m b = 0 ∧ outOf G m (g.u 0) = 0 ∧
        (∀ t : Fin 3, outOf G m (g.w t) = 0) := by
    intro b hbS hbd hbw F2 X2
    have hx_notF2 : ∀ i x, g.grp i x → ¬ F2 x := by
      intro i x hx hF
      rcases hF with hB | hU | hD | hbb
      · exact g.grp_notBan i hx hB
      · have h1 := (g.grp_spec i x hx).1; rw [hU] at h1; have := (g.u_spec 0).1; omega
      · exact hd_S.1 ⟨i, Or.inl ⟨x, 0, hx, hD ▸ .refl _⟩⟩
      · exact hbS.1 ⟨i, Or.inl ⟨x, 0, hx, hbb ▸ .refl _⟩⟩
    have hF2_card : total G.verts (fun z => if F2 z then 1 else 0) = 8 := by
      have hr_v0 : r ≠ g.v₀ := fun q => by have h1 := g.v0_spec.1; rw [← q] at h1; have := g.L.zero; omega
      have hr_u0 : r ≠ g.u 0 := fun q => by have h1 := (g.u_spec 0).1; rw [← q] at h1; have := g.L.zero; omega
      have hr_w : ∀ t, r ≠ g.w t := fun t q => by have h1 := (g.w_spec t).1; rw [← q] at h1; have := g.L.zero; omega
      have hv0_u0 : g.v₀ ≠ g.u 0 := fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.u_spec 0).1; omega
      have hv0_w : ∀ t, g.v₀ ≠ g.w t := fun t q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.w_spec t).1; omega
      have hu0_w : ∀ t, g.u 0 ≠ g.w t := fun t q => by have h1 := (g.u_spec 0).1; rw [q] at h1; have := (g.w_spec t).1; omega
      have hw01 : g.w 0 ≠ g.w 1 := fun q => absurd (g.w_inj 0 1 q) (by decide)
      have hw02 : g.w 0 ≠ g.w 2 := fun q => absurd (g.w_inj 0 2 q) (by decide)
      have hw12 : g.w 1 ≠ g.w 2 := fun q => absurd (g.w_inj 1 2 q) (by decide)
      have hd_ne_u0 : d ≠ g.u 0 := fun q => hd_S.1 ⟨0, Or.inr q⟩
      have hb_ne_u0 : b ≠ g.u 0 := fun q => hbS.1 ⟨0, Or.inr q⟩
      have hFw : ∀ t, F2 (g.w t) := fun t => Or.inl (Or.inr (Or.inr ⟨t, rfl⟩))
      have h1 : total G.verts (fun z => if F2 z then 1 else 0) =
          total G.verts (fun z =>
            (if z = r then 1 else 0) + (if z = g.v₀ then 1 else 0) + (if z = g.u 0 then 1 else 0) +
            (if z = d then 1 else 0) + (if z = b then 1 else 0) +
            (if z = g.w 0 then 1 else 0) + (if z = g.w 1 then 1 else 0) + (if z = g.w 2 then 1 else 0)) := by
        refine total_congr fun z _ => ?_
        by_cases h1 : z = r
        · subst z; simp [F2, Ban, hr_v0, hr_u0, hd_S.2.1.symm, hbS.2.1.symm, hr_w]
        by_cases h2 : z = g.v₀
        · subst z; simp [F2, Ban, h1, hv0_u0, hd_S.2.2.symm, hbS.2.2.symm, hv0_w]
        by_cases h3 : z = g.u 0
        · subst z; simp [F2, Ban, h1, h2, hd_ne_u0.symm, hb_ne_u0.symm, hu0_w]
        by_cases h4 : z = d
        · subst z; have hdw : ∀ t, d ≠ g.w t := fun t q => hd_nb (Or.inr (Or.inr ⟨t, q⟩))
          simp [F2, h1, h2, h3, hbd.symm, hdw]
        by_cases h5 : z = b
        · subst z; simp [F2, h1, h2, h3, h4, hbw]
        by_cases h6 : z = g.w 0
        · subst z; simp [hFw 0, h1, h2, h3, h4, h5, hw01, hw02]
        by_cases h7 : z = g.w 1
        · subst z; simp [hFw 1, h1, h2, h3, h4, h5, h6, hw12]
        by_cases h8 : z = g.w 2
        · subst z; simp [hFw 2, h1, h2, h3, h4, h5, h6, h7]
        · have hnF : ¬ F2 z := by
            rintro ((rfl | rfl | ⟨t, rfl⟩) | rfl | rfl | rfl)
            · exact h1 rfl
            · exact h2 rfl
            · match t with
              | ⟨0, _⟩ => exact h6 rfl
              | ⟨1, _⟩ => exact h7 rfl
              | ⟨2, _⟩ => exact h8 rfl
            · exact h3 rfl
            · exact h4 rfl
            · exact h5 rfl
          simp [hnF, h1, h2, h3, h4, h5, h6, h7, h8]
      rw [h1, total_add, total_add, total_add, total_add, total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete g.v₀),
          total_ite_eq G.nodup (G.complete (g.u 0)), total_ite_eq G.nodup (G.complete d),
          total_ite_eq G.nodup (G.complete b), total_ite_eq G.nodup (G.complete (g.w 0)),
          total_ite_eq G.nodup (G.complete (g.w 1)), total_ite_eq G.nodup (G.complete (g.w 2))]
    have hX2_mass : mass G X2 = G.order := by
      have h1 : total G.verts (fun z => X2 z + (if F2 z then 1 else 0)) =
          total G.verts (fun z => 1 + (if z = x0 then 4 else 0) + (if z = x1 then 2 else 0) + (if z = x2 then 2 else 0)) := by
        refine total_congr fun z _ => ?_
        dsimp only [X2]
        by_cases hFz : F2 z
        · have h0 : z ≠ x0 := fun q => hx_notF2 0 x0 hx0 (q ▸ hFz)
          have h1 : z ≠ x1 := fun q => hx_notF2 1 x1 hx1 (q ▸ hFz)
          have h2 : z ≠ x2 := fun q => hx_notF2 2 x2 hx2 (q ▸ hFz)
          simp [hFz, h0, h1, h2]
        · by_cases h0 : z = x0
          · subst z; simp [hx_notF2 0 x0 hx0, hx01, hx02]
          by_cases h1 : z = x1
          · subst z; simp [hx_notF2 1 x1 hx1, h0, hx12]
          by_cases h2 : z = x2
          · subst z; simp [hx_notF2 2 x2 hx2, h0, h1]
          · simp [hFz, h0, h1, h2]
      rw [total_add, total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete x0), total_ite_eq G.nodup (G.complete x1),
          total_ite_eq G.nodup (G.complete x2)] at h1
      have hord : total G.verts (fun _ => 1) = G.order := by simp [total_const, Graph.order]
      change mass G X2 + total G.verts (fun z => if F2 z then 1 else 0) = _ at h1
      omega
    obtain ⟨m, fm⟩ := flow_of_win (up X2 (Nat.le_of_eq hX2_mass.symm))
    have hX2r : X2 r = 0 := by have hF : F2 r := Or.inl (Or.inl rfl); simp [X2, hF]
    have hin_r : 1 ≤ into G m r := by have := fm.hit; omega
    have hglob : into G m r + outOf G m g.v₀ + outOf G m (g.u 0) + outOf G m d + outOf G m b +
        outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) ≤ 4 := by
      have hfc := flow_cut_strong (G := G) (C := X2) (m := m) (fun z => z ≠ r) (fun x hx => fm.bal x hx)
      have hcutIn0 : cutIn G m (fun x => x ≠ r ∧ 0 < outOf G m x) = 0 := by
        unfold cutIn
        refine total_zero_of_all_zero fun u _ => ?_
        by_cases hu : ¬ (u ≠ r ∧ 0 < outOf G m u)
        · simp only [if_pos hu]
          refine total_zero_of_all_zero fun v _ => ?_
          by_cases hv : v ≠ r ∧ 0 < outOf G m v
          · simp only [if_pos hv]
            apply Nat.eq_zero_of_not_pos; intro hpos
            by_cases hur : u = r
            · subst u; have := fm.stop v; omega
            · exact hu ⟨hur, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
          · simp [hv]
        · simp [hu]
      have hcutOut_ge : into G m r ≤ cutOut G m (fun x => x ≠ r ∧ 0 < outOf G m x) := by
        have hcov : ∀ u, 0 < m u r → u ≠ r ∧ 0 < outOf G m u := fun u hpos =>
          ⟨fun q => by subst u; have := fm.stop r; omega, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
        rw [← arcSum_eq_in_of_cov (G := G) (m := m) (P := fun x => x ≠ r ∧ 0 < outOf G m x) r hcov]
        exact arcSum_mono (fun _ h => h) (fun v hv => by rw [hv]; exact fun q => q.1 rfl)
      have hpair4 : total G.verts (fun x => if x ≠ r then X2 x / 2 else 0) = 4 := by
        have h1 : total G.verts (fun x => if x ≠ r then X2 x / 2 else 0) =
            total G.verts (fun x => (if x = x0 then 2 else 0) + (if x = x1 then 1 else 0) + (if x = x2 then 1 else 0)) :=
          total_congr fun x _ => by
            by_cases hxr : x = r
            · have h0 : r ≠ x0 := fun q => hx_notF2 0 x0 hx0 (Or.inl (Or.inl q.symm))
              have h1 : r ≠ x1 := fun q => hx_notF2 1 x1 hx1 (Or.inl (Or.inl q.symm))
              have h2 : r ≠ x2 := fun q => hx_notF2 2 x2 hx2 (Or.inl (Or.inl q.symm))
              rw [hxr]; simp [h0, h1, h2]
            · by_cases h0 : x = x0
              · subst x; simp [hxr, X2, hx_notF2 0 x0 hx0, hx01, hx02]
              by_cases h1 : x = x1
              · subst x; simp [hxr, X2, hx_notF2 1 x1 hx1, h0, hx12]
              by_cases h2 : x = x2
              · subst x; simp [hxr, X2, hx_notF2 2 x2 hx2, h0, h1]
              · by_cases hF : F2 x <;> simp [X2, hxr, h0, h1, h2, hF]
        rw [h1, total_add, total_add, total_ite_eq G.nodup (G.complete x0),
            total_ite_eq G.nodup (G.complete x1), total_ite_eq G.nodup (G.complete x2)]
      have hX2_w : ∀ t, X2 (g.w t) = 0 := fun t => by
        have hFw : F2 (g.w t) := Or.inl (Or.inr (Or.inr ⟨t, rfl⟩)); simp [X2, hFw]
      have hzero_ge : outOf G m g.v₀ + outOf G m (g.u 0) + outOf G m d + outOf G m b +
          outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) ≤
          total G.verts (fun x => if x ≠ r ∧ X2 x = 0 then outOf G m x else 0) := by
        have hr_v0 : g.v₀ ≠ r := fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := g.L.zero; omega
        have hr_u0 : g.u 0 ≠ r := fun q => by have h1 := (g.u_spec 0).1; rw [q] at h1; have := g.L.zero; omega
        have hr_w : ∀ t, g.w t ≠ r := fun t q => by have h1 := (g.w_spec t).1; rw [q] at h1; have := g.L.zero; omega
        have hv0_u0 : g.v₀ ≠ g.u 0 := fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.u_spec 0).1; omega
        have hv0_w : ∀ t, g.v₀ ≠ g.w t := fun t q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.w_spec t).1; omega
        have hu0_w : ∀ t, g.u 0 ≠ g.w t := fun t q => by have h1 := (g.u_spec 0).1; rw [q] at h1; have := (g.w_spec t).1; omega
        have hw01 : g.w 0 ≠ g.w 1 := fun q => absurd (g.w_inj 0 1 q) (by decide)
        have hw02 : g.w 0 ≠ g.w 2 := fun q => absurd (g.w_inj 0 2 q) (by decide)
        have hw12 : g.w 1 ≠ g.w 2 := fun q => absurd (g.w_inj 1 2 q) (by decide)
        have hd_ne_u0 : d ≠ g.u 0 := fun q => hd_S.1 ⟨0, Or.inr q⟩
        have hb_ne_u0 : b ≠ g.u 0 := fun q => hbS.1 ⟨0, Or.inr q⟩
        have hdw : ∀ t, d ≠ g.w t := fun t q => hd_nb (Or.inr (Or.inr ⟨t, q⟩))
        have hsum : total G.verts (fun x =>
            (if x = g.v₀ then outOf G m g.v₀ else 0) + (if x = g.u 0 then outOf G m (g.u 0) else 0) +
            (if x = d then outOf G m d else 0) + (if x = b then outOf G m b else 0) +
            (if x = g.w 0 then outOf G m (g.w 0) else 0) + (if x = g.w 1 then outOf G m (g.w 1) else 0) +
            (if x = g.w 2 then outOf G m (g.w 2) else 0)) ≤
            total G.verts (fun x => if x ≠ r ∧ X2 x = 0 then outOf G m x else 0) := by
          apply total_le_total; intro x _
          by_cases h1 : x = g.v₀
          · subst x; have h0 : X2 g.v₀ = 0 := by simp [X2, F2, Ban]
            simp [hr_v0, h0, hv0_u0, hd_S.2.2.symm, hbS.2.2.symm, hv0_w]
          by_cases h2 : x = g.u 0
          · subst x; have h0 : X2 (g.u 0) = 0 := by simp [X2, F2]
            simp [hr_u0, h0, h1, hd_ne_u0.symm, hb_ne_u0.symm, hu0_w]
          by_cases h3 : x = d
          · subst x; have h0 : X2 d = 0 := by simp [X2, F2]
            simp [hd_S.2.1, h0, h1, h2, hbd.symm, hdw]
          by_cases h4 : x = b
          · subst x; have h0 : X2 b = 0 := by simp [X2, F2]
            simp [hbS.2.1, h0, h1, h2, h3, hbw]
          by_cases h5 : x = g.w 0
          · subst x; simp [hr_w 0, hX2_w 0, h1, h2, h3, h4, hw01, hw02]
          by_cases h6 : x = g.w 1
          · subst x; simp [hr_w 1, hX2_w 1, h1, h2, h3, h4, h5, hw12]
          by_cases h7 : x = g.w 2
          · subst x; simp [hr_w 2, hX2_w 2, h1, h2, h3, h4, h5, h6]
          · simp [h1, h2, h3, h4, h5, h6, h7]
        rw [total_add, total_add, total_add, total_add, total_add, total_add,
            total_ite_eq G.nodup (G.complete g.v₀), total_ite_eq G.nodup (G.complete (g.u 0)),
            total_ite_eq G.nodup (G.complete d), total_ite_eq G.nodup (G.complete b),
            total_ite_eq G.nodup (G.complete (g.w 0)), total_ite_eq G.nodup (G.complete (g.w 1)),
            total_ite_eq G.nodup (G.complete (g.w 2))] at hsum
        exact hsum
      omega
    have hki_le : (outOf G m d = 0 ∨ outOf G m g.v₀ ≤ 1) →
        ∀ i : Fin 3, 0 < outOf G m (g.w i) →
        arcSum G m (fun z => Ri i z ∨ z = g.u i) (fun z => z = g.w i) ≤
        arcSum G m (fun z => z = g.w i) (fun z => Ri i z ∨ z = g.u i) + 1 := by
      intro hcond i hwi_pos
      apply Nat.le_of_not_gt; intro hgt
      have hfc_Ri := flow_cut_strong (G := G) (C := X2) (m := m) (Ri i)
        (fun z hz => fm.bal z (fun q => g.Q_notBan i hz.1 (Or.inl q)))
      have hRi_pair0 : total G.verts (fun z => if Ri i z then X2 z / 2 else 0) = 0 :=
        total_zero_of_all_zero fun z _ => by
          by_cases hz : Ri i z
          · have h0 : z ≠ x0 := fun q => hz.2.1 ⟨0, Or.inl ⟨x0, 0, hx0, q ▸ .refl _⟩⟩
            have h1 : z ≠ x1 := fun q => hz.2.1 ⟨1, Or.inl ⟨x1, 0, hx1, q ▸ .refl _⟩⟩
            have h2 : z ≠ x2 := fun q => hz.2.1 ⟨2, Or.inl ⟨x2, 0, hx2, q ▸ .refl _⟩⟩
            by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
          · simp [hz]
      have hRi_n_uw : ∀ z, Ri i z → z ≠ g.u i ∧ z ≠ g.w i := fun z hz =>
        ⟨fun q => hz.2.1 ⟨i, Or.inr q⟩, fun q => g.Q_notBan i hz.1 (Or.inr (Or.inr ⟨i, q⟩))⟩
      have huw_ne : g.u i ≠ g.w i := fun q => by have h1 := (g.u_spec i).1; rw [q] at h1; have := (g.w_spec i).1; omega
      have hcutOut_Ri : arcSum G m (Ri i) (fun z => z = g.w i) + arcSum G m (Ri i) (fun z => z = g.u i) ≤
          cutOut G m (fun z => Ri i z ∧ 0 < outOf G m z) := by
        rw [← arcSum_filter_act_left (Ri i), ← arcSum_filter_act_left (Ri i),
            arcSum_disj_right (fun v ⟨h1, h2⟩ => huw_ne (h2.symm.trans h1))]
        exact arcSum_mono (fun _ h => h) (fun v hv => by
          rcases hv with rfl | rfl
          · exact fun q => (hRi_n_uw _ q.1).2 rfl
          · exact fun q => (hRi_n_uw _ q.1).1 rfl)
      have hcutIn_Ri : cutIn G m (fun z => Ri i z ∧ 0 < outOf G m z) ≤
          arcSum G m (fun z => z = g.u i) (Ri i) + arcSum G m (fun z => z = g.w i) (Ri i) := by
        rw [arcSum_disj_left (fun u ⟨h1, h2⟩ => huw_ne (h1.symm.trans h2))]
        unfold cutIn arcSum
        apply total_le_total; intro u _
        by_cases hu : u = g.u i ∨ u = g.w i
        · have hnR : ¬ (Ri i u ∧ 0 < outOf G m u) := fun q => hu.elim (hRi_n_uw u q.1).1 (hRi_n_uw u q.1).2
          simp only [if_pos hu, if_pos hnR]
          apply total_le_total; intro v _
          by_cases hv : Ri i v ∧ 0 < outOf G m v
          · simp only [if_pos hv, if_pos hv.1]; exact Nat.le_refl _
          · simp [hv]
        · simp only [if_neg hu]
          by_cases hnR : ¬ (Ri i u ∧ 0 < outOf G m u)
          · simp only [if_pos hnR]
            have hz : total G.verts (fun v => if Ri i v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
              total_zero_of_all_zero fun v _ => by
                by_cases hv : Ri i v ∧ 0 < outOf G m v
                · simp only [if_pos hv]
                  apply Nat.eq_zero_of_not_pos; intro hpos
                  rcases hRi_nbr i v u hv.1 (G.symm (fm.adj u v hpos)) with huR | h1 | h2
                  · exact hnR ⟨huR, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · exact hu (Or.inl h1)
                  · exact hu (Or.inr h2)
                · simp [hv]
            omega
          · simp [hnR]
      have hBv_disj_Rw : ∀ y, ¬ ((Bi i y ∨ y = g.v₀) ∧ (Ri i y ∨ y = g.w i)) := by
        rintro y ⟨h1 | hyv0, h2 | hyw⟩
        · rcases h1 with hN | ⟨hL, _⟩
          · exact h2.2.1 ⟨i, Or.inl hN⟩
          · have h := h2.2.2.1; rw [hL.2] at h; exact absurd h (by decide)
        · rcases h1 with hN | ⟨_, hQ⟩
          · exact g.Q_notBan i (hN_in_Q i y hN) (Or.inr (Or.inr ⟨i, hyw⟩))
          · exact g.Q_notBan i hQ (Or.inr (Or.inr ⟨i, hyw⟩))
        · exact g.Q_notBan i h2.1 (Or.inr (Or.inl hyv0))
        · have h1 := g.v0_spec.1; rw [← hyv0, hyw] at h1; have := (g.w_spec i).1; omega
      have hout_ui_ge : arcSum G m (fun z => z = g.u i) (fun z => Bi i z ∨ z = g.v₀) +
          arcSum G m (fun z => z = g.u i) (Ri i) + arcSum G m (fun z => z = g.u i) (fun z => z = g.w i) ≤
          outOf G m (g.u i) := by
        rw [Nat.add_assoc, arcSum_disj_right (fun v ⟨h1, h2⟩ => (hRi_n_uw v h1).2 h2),
            arcSum_disj_right (fun v ⟨h1, h2⟩ => hBv_disj_Rw v ⟨h1, h2⟩)]
        exact arcSum_le_out (g.u i) _
      have hin_ui_le : into G m (g.u i) ≤
          arcSum G m (fun z => Bi i z ∨ z = g.v₀) (fun z => z = g.u i) +
          arcSum G m (Ri i) (fun z => z = g.u i) + arcSum G m (fun z => z = g.w i) (fun z => z = g.u i) := by
        have hcov : ∀ z, 0 < m z (g.u i) → (Bi i z ∨ z = g.v₀) ∨ (Ri i z ∨ z = g.w i) := fun z hpos => by
          rcases hui_nbr i z (G.symm (fm.adj z (g.u i) hpos)) with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4)
        rw [Nat.add_assoc, ← arcSum_eq_in_of_cov (G := G) (m := m) (g.u i) hcov,
            ← arcSum_disj_left (fun z ⟨h1, h2⟩ => hBv_disj_Rw z ⟨h1, h2⟩),
            ← arcSum_disj_left (fun z ⟨h1, h2⟩ => (hRi_n_uw z h1).2 h2)]
        exact Nat.le_refl _
      have hsp_k : arcSum G m (fun z => Ri i z ∨ z = g.u i) (fun z => z = g.w i) =
          arcSum G m (Ri i) (fun z => z = g.w i) + arcSum G m (fun z => z = g.u i) (fun z => z = g.w i) :=
        (arcSum_disj_left (fun z ⟨h1, h2⟩ => (hRi_n_uw z h1).1 h2)).symm
      have hsp_b : arcSum G m (fun z => z = g.w i) (fun z => Ri i z ∨ z = g.u i) =
          arcSum G m (fun z => z = g.w i) (Ri i) + arcSum G m (fun z => z = g.w i) (fun z => z = g.u i) :=
        (arcSum_disj_right (fun z ⟨h1, h2⟩ => (hRi_n_uw z h1).1 h2)).symm
      have hbal_ui := fm.bal (g.u i) (fun q => by have h1 := (g.u_spec i).1; rw [q] at h1; have := g.L.zero; omega)
      have hfc_Bi := flow_cut_strong (G := G) (C := X2) (m := m) (Bi i)
        (fun z hz => fm.bal z (fun q => by
          rcases hz with hN | ⟨_, hQ⟩
          · exact g.Q_notBan i (hN_in_Q i z hN) (Or.inl q)
          · exact g.Q_notBan i hQ (Or.inl q)))
      have hBi_n_uv : ∀ z, Bi i z → z ≠ g.u i ∧ z ≠ g.v₀ := fun z hz => by
        rcases hz with hN | ⟨hL, hQ⟩
        · exact ⟨hN_ne_u i z hN, fun q => g.Q_notBan i (hN_in_Q i z hN) (Or.inr (Or.inl q))⟩
        · exact ⟨fun q => hL.1 ⟨i, Or.inr q⟩, fun q => g.Q_notBan i hQ (Or.inr (Or.inl q))⟩
      have huv_ne : g.u i ≠ g.v₀ := fun q => by have h1 := (g.u_spec i).1; rw [q] at h1; have := g.v0_spec.1; omega
      have hcutOut_Bi : arcSum G m (Bi i) (fun z => z = g.u i) + arcSum G m (Bi i) (fun z => z = g.v₀) ≤
          cutOut G m (fun z => Bi i z ∧ 0 < outOf G m z) := by
        rw [← arcSum_filter_act_left (Bi i), ← arcSum_filter_act_left (Bi i),
            arcSum_disj_right (fun v ⟨h1, h2⟩ => huv_ne (h1.symm.trans h2))]
        exact arcSum_mono (fun _ h => h) (fun v hv => by
          rcases hv with rfl | rfl
          · exact fun q => (hBi_n_uv _ q.1).1 rfl
          · exact fun q => (hBi_n_uv _ q.1).2 rfl)
      have hcutIn_Bi : cutIn G m (fun z => Bi i z ∧ 0 < outOf G m z) ≤
          arcSum G m (fun z => z = g.u i) (Bi i) + arcSum G m (fun z => z = g.v₀) (Bi i) := by
        rw [arcSum_disj_left (fun u ⟨h1, h2⟩ => huv_ne (h1.symm.trans h2))]
        unfold cutIn arcSum
        apply total_le_total; intro u _
        by_cases hu : u = g.u i ∨ u = g.v₀
        · have hnB : ¬ (Bi i u ∧ 0 < outOf G m u) := fun q => hu.elim (hBi_n_uv u q.1).1 (hBi_n_uv u q.1).2
          simp only [if_pos hu, if_pos hnB]
          apply total_le_total; intro v _
          by_cases hv : Bi i v ∧ 0 < outOf G m v
          · simp only [if_pos hv, if_pos hv.1]; exact Nat.le_refl _
          · simp [hv]
        · simp only [if_neg hu]
          by_cases hnB : ¬ (Bi i u ∧ 0 < outOf G m u)
          · simp only [if_pos hnB]
            have hz : total G.verts (fun v => if Bi i v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
              total_zero_of_all_zero fun v _ => by
                by_cases hv : Bi i v ∧ 0 < outOf G m v
                · simp only [if_pos hv]
                  apply Nat.eq_zero_of_not_pos; intro hpos
                  rcases hBi_nbr i v u hv.1 (G.symm (fm.adj u v hpos)) with huB | h1 | h2
                  · exact hnB ⟨huB, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · exact hu (Or.inl h1)
                  · exact hu (Or.inr h2)
                · simp [hv]
            omega
          · simp [hnB]
      have hsp_Bv_in : arcSum G m (fun z => Bi i z ∨ z = g.v₀) (fun z => z = g.u i) =
          arcSum G m (Bi i) (fun z => z = g.u i) + arcSum G m (fun z => z = g.v₀) (fun z => z = g.u i) :=
        (arcSum_disj_left (fun z ⟨h1, h2⟩ => (hBi_n_uv z h1).2 h2)).symm
      have hsp_Bv_out : arcSum G m (fun z => z = g.u i) (fun z => Bi i z ∨ z = g.v₀) =
          arcSum G m (fun z => z = g.u i) (Bi i) + arcSum G m (fun z => z = g.u i) (fun z => z = g.v₀) :=
        (arcSum_disj_right (fun z ⟨h1, h2⟩ => (hBi_n_uv z h1).2 h2)).symm
      have hv0_out_ge : arcSum G m (fun z => z = g.v₀) (Bi i) + arcSum G m (fun z => z = g.v₀) (fun z => z = g.u i) ≤
          outOf G m g.v₀ := by
        rw [arcSum_disj_right (fun v ⟨h1, h2⟩ => (hBi_n_uv v h1).1 h2)]
        exact arcSum_le_out g.v₀ _
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
        match i with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
      rcases hi_cases with rfl | rfl | rfl
      · have hX2_u0 : X2 (g.u 0) = 0 := by simp [X2, F2]
        have hBi0_pair : total G.verts (fun z => if Bi 0 z then X2 z / 2 else 0) ≤ 2 := by
          have h1 : total G.verts (fun z => if Bi 0 z then X2 z / 2 else 0) ≤
              total G.verts (fun z => if z = x0 then 2 else 0) := by
            apply total_le_total; intro z _
            by_cases hz : Bi 0 z
            · have hzQ : g.Q 0 z := hz.elim (hN_in_Q 0 z) (fun q => q.2)
              have h1 : z ≠ x1 := fun q => absurd (g.Q_disj 0 1 z hzQ (q ▸ g.Q_mem_grp 1 hx1)) (by decide)
              have h2 : z ≠ x2 := fun q => absurd (g.Q_disj 0 2 z hzQ (q ▸ g.Q_mem_grp 2 hx2)) (by decide)
              by_cases h0 : z = x0
              · subst z; simp [hz, X2, hx_notF2 0 x0 hx0]
              · by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
            · simp [hz]
          rw [total_ite_eq G.nodup (G.complete x0)] at h1; exact h1
        omega
      · have hX2_u1 : X2 (g.u 1) ≤ 1 := by
          have hne0 : g.u 1 ≠ x0 := fun q => by have h1 := (g.u_spec 1).1; rw [q] at h1; have := (g.grp_spec 0 x0 hx0).1; omega
          have hne1 : g.u 1 ≠ x1 := fun q => by have h1 := (g.u_spec 1).1; rw [q] at h1; have := (g.grp_spec 1 x1 hx1).1; omega
          have hne2 : g.u 1 ≠ x2 := fun q => by have h1 := (g.u_spec 1).1; rw [q] at h1; have := (g.grp_spec 2 x2 hx2).1; omega
          by_cases hF : F2 (g.u 1) <;> simp [X2, hne0, hne1, hne2, hF]
        have hBi1_pair : total G.verts (fun z => if Bi 1 z then X2 z / 2 else 0) ≤ 1 := by
          have h1 : total G.verts (fun z => if Bi 1 z then X2 z / 2 else 0) ≤
              total G.verts (fun z => if z = x1 then 1 else 0) := by
            apply total_le_total; intro z _
            by_cases hz : Bi 1 z
            · have hzQ : g.Q 1 z := hz.elim (hN_in_Q 1 z) (fun q => q.2)
              have h0 : z ≠ x0 := fun q => absurd (g.Q_disj 1 0 z hzQ (q ▸ g.Q_mem_grp 0 hx0)) (by decide)
              have h2 : z ≠ x2 := fun q => absurd (g.Q_disj 1 2 z hzQ (q ▸ g.Q_mem_grp 2 hx2)) (by decide)
              by_cases h1 : z = x1
              · subst z; simp [hz, X2, hx_notF2 1 x1 hx1, hx01.symm]
              · by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
            · simp [hz]
          rw [total_ite_eq G.nodup (G.complete x1)] at h1; exact h1
        have hv0_ge2 : 2 ≤ outOf G m g.v₀ := by omega
        have hd0 : outOf G m d = 0 := by rcases hcond with h | h <;> omega
        have hw0_0 : outOf G m (g.w 0) = 0 := by omega
        have hw2_0 : outOf G m (g.w 2) = 0 := by omega
        let Sall (z : V) : Prop := z ≠ r ∧ ¬ Rcore z ∧ ¬ Ri 1 z ∧ z ≠ g.u 1
        have hfc_S := flow_cut_strong (G := G) (C := X2) (m := m) Sall (fun z hz => fm.bal z hz.1)
        have hS_pair : total G.verts (fun z => if Sall z then X2 z / 2 else 0) ≤ 4 := by
          have h1 : total G.verts (fun z => if Sall z then X2 z / 2 else 0) ≤
              total G.verts (fun z => (if z = x0 then 2 else 0) + (if z = x1 then 1 else 0) + (if z = x2 then 1 else 0)) := by
            apply total_le_total; intro z _
            by_cases hz : Sall z
            · by_cases h0 : z = x0
              · subst z; simp [hz, X2, hx_notF2 0 x0 hx0, hx01, hx02]
              by_cases h1 : z = x1
              · subst z; simp [hz, X2, hx_notF2 1 x1 hx1, h0, hx12]
              by_cases h2 : z = x2
              · subst z; simp [hz, X2, hx_notF2 2 x2 hx2, h0, h1]
              · by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
            · simp [hz]
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete x0),
              total_ite_eq G.nodup (G.complete x1), total_ite_eq G.nodup (G.complete x2)] at h1; exact h1
        have hS_v0 : Sall g.v₀ := ⟨fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := g.L.zero; omega,
          fun q => by have h := q.1.2.1; rw [hc_v0_a] at h; exact absurd h (by decide),
          fun q => g.Q_notBan 1 q.1 (Or.inr (Or.inl rfl)),
          fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.u_spec 1).1; omega⟩
        have hS_zero : outOf G m g.v₀ ≤ total G.verts (fun z => if Sall z ∧ X2 z = 0 then outOf G m z else 0) := by
          have h1 := le_total_of_mem (f := fun z => if Sall z ∧ X2 z = 0 then outOf G m z else 0) (G.complete g.v₀)
          have hX0 : X2 g.v₀ = 0 := by simp [X2, F2, Ban]
          rw [if_pos ⟨hS_v0, hX0⟩] at h1; exact h1
        have hS_out : arcSum G m (fun z => Bi 1 z ∨ z = g.v₀) (fun z => z = g.u 1) ≤
            cutOut G m (fun z => Sall z ∧ 0 < outOf G m z) := by
          rw [← arcSum_filter_act_left (fun z => Bi 1 z ∨ z = g.v₀)]
          refine arcSum_mono (fun z ⟨hz, hpos⟩ => ⟨?_, hpos⟩) (fun v hv => by rw [hv]; exact fun q => q.1.2.2.2 rfl)
          rcases hz with hB1 | rfl
          · have hQ1 : g.Q 1 z := hB1.elim (hN_in_Q 1 z) (fun q => q.2)
            exact ⟨fun q => g.Q_notBan 1 hQ1 (Or.inl q), fun q => q.2.2 ⟨1, hQ1⟩,
              fun q => hBv_disj_Rw z ⟨Or.inl hB1, Or.inl q⟩, (hBi_n_uv z hB1).1⟩
          · exact hS_v0
        have hS_in : cutIn G m (fun z => Sall z ∧ 0 < outOf G m z) ≤
            arcSum G m (fun z => z = g.u 1) (fun z => Bi 1 z ∨ z = g.v₀) := by
          unfold cutIn arcSum
          apply total_le_total; intro u _
          by_cases hu : u = g.u 1
          · subst u
            have hnS : ¬ (Sall (g.u 1) ∧ 0 < outOf G m (g.u 1)) := fun q => q.1.2.2.2 rfl
            simp only [if_pos hnS]
            apply total_le_total; intro v _
            by_cases hv : Sall v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hBv : Bi 1 v ∨ v = g.v₀
              · simp [hBv]
              · simp only [if_neg hBv]
                apply Nat.le_of_not_gt; intro hpos
                rcases hui_nbr 1 v (fm.adj (g.u 1) v hpos) with h1 | h2 | h3 | h4
                · exact hBv (Or.inl h1)
                · exact hBv (Or.inr h2)
                · exact hv.1.2.2.1 h3
                · exact hv.1.2.1 (h4 ▸ hRcore_w 1)
            · simp [hv]
          · simp only [if_neg hu]
            by_cases hnS : ¬ (Sall u ∧ 0 < outOf G m u)
            · simp only [if_pos hnS]
              have hz : total G.verts (fun v => if Sall v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
                total_zero_of_all_zero fun v _ => by
                  by_cases hv : Sall v ∧ 0 < outOf G m v
                  · simp only [if_pos hv]
                    apply Nat.eq_zero_of_not_pos; intro hpos
                    have hadj := fm.adj u v hpos
                    by_cases hur : u = r
                    · subst u; have := fm.stop v; omega
                    by_cases huR1 : Ri 1 u
                    · rcases hRi_nbr 1 u v huR1 hadj with hvR1 | hvu | hvw
                      · exact hv.1.2.2.1 hvR1
                      · exact hv.1.2.2.2 hvu
                      · exact hv.1.2.1 (hvw ▸ hRcore_w 1)
                    by_cases huRc : Rcore u
                    · rcases hRcore_nbr u v huRc hadj with hvRc | hvr | hvd | ⟨t, huw, hvRt⟩
                      · exact hv.1.2.1 hvRc
                      · exact hv.1.1 hvr
                      · rw [hvd] at hv; omega
                      · subst huw
                        rcases fin3_cases t with rfl | rfl | rfl
                        · have := le_out (G := G) m (g.w 0) v; omega
                        · rcases hvRt with h1 | h2
                          · exact hv.1.2.2.1 h1
                          · exact hv.1.2.2.2 h2
                        · have := le_out (G := G) m (g.w 2) v; omega
                    · exact hnS ⟨⟨hur, huRc, huR1, hu⟩, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · simp [hv]
              omega
            · simp [hnS]
        omega
      · have hX2_u2 : X2 (g.u 2) ≤ 1 := by
          have hne0 : g.u 2 ≠ x0 := fun q => by have h1 := (g.u_spec 2).1; rw [q] at h1; have := (g.grp_spec 0 x0 hx0).1; omega
          have hne1 : g.u 2 ≠ x1 := fun q => by have h1 := (g.u_spec 2).1; rw [q] at h1; have := (g.grp_spec 1 x1 hx1).1; omega
          have hne2 : g.u 2 ≠ x2 := fun q => by have h1 := (g.u_spec 2).1; rw [q] at h1; have := (g.grp_spec 2 x2 hx2).1; omega
          by_cases hF : F2 (g.u 2) <;> simp [X2, hne0, hne1, hne2, hF]
        have hBi2_pair : total G.verts (fun z => if Bi 2 z then X2 z / 2 else 0) ≤ 1 := by
          have h1 : total G.verts (fun z => if Bi 2 z then X2 z / 2 else 0) ≤
              total G.verts (fun z => if z = x2 then 1 else 0) := by
            apply total_le_total; intro z _
            by_cases hz : Bi 2 z
            · have hzQ : g.Q 2 z := hz.elim (hN_in_Q 2 z) (fun q => q.2)
              have h0 : z ≠ x0 := fun q => absurd (g.Q_disj 2 0 z hzQ (q ▸ g.Q_mem_grp 0 hx0)) (by decide)
              have h1 : z ≠ x1 := fun q => absurd (g.Q_disj 2 1 z hzQ (q ▸ g.Q_mem_grp 1 hx1)) (by decide)
              by_cases h2 : z = x2
              · subst z; simp [hz, X2, hx_notF2 2 x2 hx2, hx02.symm]
              · by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
            · simp [hz]
          rw [total_ite_eq G.nodup (G.complete x2)] at h1; exact h1
        have hv0_ge2 : 2 ≤ outOf G m g.v₀ := by omega
        have hd0 : outOf G m d = 0 := by rcases hcond with h | h <;> omega
        have hw0_0 : outOf G m (g.w 0) = 0 := by omega
        have hw1_0 : outOf G m (g.w 1) = 0 := by omega
        let Sall (z : V) : Prop := z ≠ r ∧ ¬ Rcore z ∧ ¬ Ri 2 z ∧ z ≠ g.u 2
        have hfc_S := flow_cut_strong (G := G) (C := X2) (m := m) Sall (fun z hz => fm.bal z hz.1)
        have hS_pair : total G.verts (fun z => if Sall z then X2 z / 2 else 0) ≤ 4 := by
          have h1 : total G.verts (fun z => if Sall z then X2 z / 2 else 0) ≤
              total G.verts (fun z => (if z = x0 then 2 else 0) + (if z = x1 then 1 else 0) + (if z = x2 then 1 else 0)) := by
            apply total_le_total; intro z _
            by_cases hz : Sall z
            · by_cases h0 : z = x0
              · subst z; simp [hz, X2, hx_notF2 0 x0 hx0, hx01, hx02]
              by_cases h1 : z = x1
              · subst z; simp [hz, X2, hx_notF2 1 x1 hx1, h0, hx12]
              by_cases h2 : z = x2
              · subst z; simp [hz, X2, hx_notF2 2 x2 hx2, h0, h1]
              · by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
            · simp [hz]
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete x0),
              total_ite_eq G.nodup (G.complete x1), total_ite_eq G.nodup (G.complete x2)] at h1; exact h1
        have hS_v0 : Sall g.v₀ := ⟨fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := g.L.zero; omega,
          fun q => by have h := q.1.2.1; rw [hc_v0_a] at h; exact absurd h (by decide),
          fun q => g.Q_notBan 2 q.1 (Or.inr (Or.inl rfl)),
          fun q => by have h1 := g.v0_spec.1; rw [q] at h1; have := (g.u_spec 2).1; omega⟩
        have hS_zero : outOf G m g.v₀ ≤ total G.verts (fun z => if Sall z ∧ X2 z = 0 then outOf G m z else 0) := by
          have h1 := le_total_of_mem (f := fun z => if Sall z ∧ X2 z = 0 then outOf G m z else 0) (G.complete g.v₀)
          have hX0 : X2 g.v₀ = 0 := by simp [X2, F2, Ban]
          rw [if_pos ⟨hS_v0, hX0⟩] at h1; exact h1
        have hS_out : arcSum G m (fun z => Bi 2 z ∨ z = g.v₀) (fun z => z = g.u 2) ≤
            cutOut G m (fun z => Sall z ∧ 0 < outOf G m z) := by
          rw [← arcSum_filter_act_left (fun z => Bi 2 z ∨ z = g.v₀)]
          refine arcSum_mono (fun z ⟨hz, hpos⟩ => ⟨?_, hpos⟩) (fun v hv => by rw [hv]; exact fun q => q.1.2.2.2 rfl)
          rcases hz with hB2 | rfl
          · have hQ2 : g.Q 2 z := hB2.elim (hN_in_Q 2 z) (fun q => q.2)
            exact ⟨fun q => g.Q_notBan 2 hQ2 (Or.inl q), fun q => q.2.2 ⟨2, hQ2⟩,
              fun q => hBv_disj_Rw z ⟨Or.inl hB2, Or.inl q⟩, (hBi_n_uv z hB2).1⟩
          · exact hS_v0
        have hS_in : cutIn G m (fun z => Sall z ∧ 0 < outOf G m z) ≤
            arcSum G m (fun z => z = g.u 2) (fun z => Bi 2 z ∨ z = g.v₀) := by
          unfold cutIn arcSum
          apply total_le_total; intro u _
          by_cases hu : u = g.u 2
          · subst u
            have hnS : ¬ (Sall (g.u 2) ∧ 0 < outOf G m (g.u 2)) := fun q => q.1.2.2.2 rfl
            simp only [if_pos hnS]
            apply total_le_total; intro v _
            by_cases hv : Sall v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hBv : Bi 2 v ∨ v = g.v₀
              · simp [hBv]
              · simp only [if_neg hBv]
                apply Nat.le_of_not_gt; intro hpos
                rcases hui_nbr 2 v (fm.adj (g.u 2) v hpos) with h1 | h2 | h3 | h4
                · exact hBv (Or.inl h1)
                · exact hBv (Or.inr h2)
                · exact hv.1.2.2.1 h3
                · exact hv.1.2.1 (h4 ▸ hRcore_w 2)
            · simp [hv]
          · simp only [if_neg hu]
            by_cases hnS : ¬ (Sall u ∧ 0 < outOf G m u)
            · simp only [if_pos hnS]
              have hz : total G.verts (fun v => if Sall v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
                total_zero_of_all_zero fun v _ => by
                  by_cases hv : Sall v ∧ 0 < outOf G m v
                  · simp only [if_pos hv]
                    apply Nat.eq_zero_of_not_pos; intro hpos
                    have hadj := fm.adj u v hpos
                    by_cases hur : u = r
                    · subst u; have := fm.stop v; omega
                    by_cases huR2 : Ri 2 u
                    · rcases hRi_nbr 2 u v huR2 hadj with hvR2 | hvu | hvw
                      · exact hv.1.2.2.1 hvR2
                      · exact hv.1.2.2.2 hvu
                      · exact hv.1.2.1 (hvw ▸ hRcore_w 2)
                    by_cases huRc : Rcore u
                    · rcases hRcore_nbr u v huRc hadj with hvRc | hvr | hvd | ⟨t, huw, hvRt⟩
                      · exact hv.1.2.1 hvRc
                      · exact hv.1.1 hvr
                      · rw [hvd] at hv; omega
                      · subst huw
                        rcases fin3_cases t with rfl | rfl | rfl
                        · have := le_out (G := G) m (g.w 0) v; omega
                        · have := le_out (G := G) m (g.w 1) v; omega
                        · rcases hvRt with h1 | h2
                          · exact hv.1.2.2.1 h1
                          · exact hv.1.2.2.2 h2
                    · exact hnS ⟨⟨hur, huRc, huR2, hu⟩, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · simp [hv]
              omega
            · simp [hnS]
        omega
    have hd_pos : 1 ≤ outOf G m d := by
      apply Nat.le_of_not_gt; intro hd0
      have hfc_Rc := flow_cut_strong (G := G) (C := X2) (m := m) Rcore (fun z hz => fm.bal z hz.2.1)
      have hRc_pair0 : total G.verts (fun z => if Rcore z then X2 z / 2 else 0) = 0 :=
        total_zero_of_all_zero fun z _ => by
          by_cases hz : Rcore z
          · have h0 : z ≠ x0 := fun q => hz.2.2 ⟨0, q ▸ g.Q_mem_grp 0 hx0⟩
            have h1 : z ≠ x1 := fun q => hz.2.2 ⟨1, q ▸ g.Q_mem_grp 1 hx1⟩
            have h2 : z ≠ x2 := fun q => hz.2.2 ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩
            by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
          · simp [hz]
      have hX2_w : ∀ t, X2 (g.w t) = 0 := fun t => by
        have hFw : F2 (g.w t) := Or.inl (Or.inr (Or.inr ⟨t, rfl⟩)); simp [X2, hFw]
      have hw01 : g.w 0 ≠ g.w 1 := fun q => absurd (g.w_inj 0 1 q) (by decide)
      have hw02 : g.w 0 ≠ g.w 2 := fun q => absurd (g.w_inj 0 2 q) (by decide)
      have hw12 : g.w 1 ≠ g.w 2 := fun q => absurd (g.w_inj 1 2 q) (by decide)
      have hRc_zero : outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) ≤
          total G.verts (fun z => if Rcore z ∧ X2 z = 0 then outOf G m z else 0) := by
        have hsum : total G.verts (fun x =>
            (if x = g.w 0 then outOf G m (g.w 0) else 0) + (if x = g.w 1 then outOf G m (g.w 1) else 0) +
            (if x = g.w 2 then outOf G m (g.w 2) else 0)) ≤
            total G.verts (fun z => if Rcore z ∧ X2 z = 0 then outOf G m z else 0) := by
          apply total_le_total; intro x _
          by_cases h1 : x = g.w 0
          · subst x; simp [hRcore_w 0, hX2_w 0, hw01, hw02]
          by_cases h2 : x = g.w 1
          · subst x; simp [hRcore_w 1, hX2_w 1, h1, hw12]
          by_cases h3 : x = g.w 2
          · subst x; simp [hRcore_w 2, hX2_w 2, h1, h2]
          · simp [h1, h2, h3]
        rw [total_add, total_add, total_ite_eq G.nodup (G.complete (g.w 0)),
            total_ite_eq G.nodup (G.complete (g.w 1)), total_ite_eq G.nodup (G.complete (g.w 2))] at hsum
        exact hsum
      have hRc_out_ge : into G m r +
          (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => z = g.w 0) (fun z => Ri 0 z ∨ z = g.u 0) else 0) +
          (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => z = g.w 1) (fun z => Ri 1 z ∨ z = g.u 1) else 0) +
          (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => z = g.w 2) (fun z => Ri 2 z ∨ z = g.u 2) else 0) ≤
          cutOut G m (fun z => Rcore z ∧ 0 < outOf G m z) := by
        have hcov_r : ∀ u, 0 < m u r → Rcore u ∧ 0 < outOf G m u := fun u hpos => by
          have hadj := fm.adj u r hpos
          have hur : u ≠ r := fun q => G.irrefl r (q ▸ hadj)
          have hud : u ≠ d := fun q => by subst u; have := le_out (G := G) m d r; omega
          have hunQ : ¬ (∃ t : Fin 3, g.Q t u) := fun ⟨t, ht⟩ => g.Q_no_r t u ht hadj
          have hunDel : ¬ Del_sub u := fun hd => hunQ (hDel_in_Q u hd)
          have huca : c.a u = false := by
            cases ha : c.a u
            · rfl
            · exact (hLR_no_edge u r ⟨hunDel, ha⟩ hR_r hadj).elim
          exact ⟨⟨⟨hunDel, huca, hud⟩, hur, hunQ⟩, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
        have ha_r := arcSum_eq_in_of_cov (G := G) (m := m) (P := fun z => Rcore z ∧ 0 < outOf G m z) r hcov_r
        have ha_w : ∀ t : Fin 3, (if 0 < outOf G m (g.w t) then
            arcSum G m (fun z => z = g.w t) (fun z => Ri t z ∨ z = g.u t) else 0) ≤
            arcSum G m (fun z => Rcore z ∧ 0 < outOf G m z) (fun z => Ri t z ∨ z = g.u t) := fun t => by
          by_cases hp : 0 < outOf G m (g.w t)
          · simp only [if_pos hp]; exact arcSum_mono (fun z hz => by rw [hz]; exact ⟨hRcore_w t, hp⟩) (fun _ h => h)
          · simp [hp]
        have hdisj_t : ∀ i j : Fin 3, i ≠ j → ∀ v, ¬ ((Ri i v ∨ v = g.u i) ∧ (Ri j v ∨ v = g.u j)) := by
          intro i j hij v ⟨h1, h2⟩
          exact hij (g.Q_disj i j v (h1.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩))
            (h2.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)))
        have hdisj_r : ∀ t : Fin 3, ∀ v, ¬ (v = r ∧ (Ri t v ∨ v = g.u t)) := by
          intro t v ⟨hvr, h⟩; rcases h with ⟨hQ, _⟩ | h2
          · exact g.Q_notBan t hQ (Or.inl hvr)
          · exact g.u_notBan t (h2 ▸ Or.inl hvr)
        have hsum_le : arcSum G m (fun z => Rcore z ∧ 0 < outOf G m z) (fun v => v = r) +
            arcSum G m (fun z => Rcore z ∧ 0 < outOf G m z) (fun z => Ri 0 z ∨ z = g.u 0) +
            arcSum G m (fun z => Rcore z ∧ 0 < outOf G m z) (fun z => Ri 1 z ∨ z = g.u 1) +
            arcSum G m (fun z => Rcore z ∧ 0 < outOf G m z) (fun z => Ri 2 z ∨ z = g.u 2) ≤
            cutOut G m (fun z => Rcore z ∧ 0 < outOf G m z) := by
          rw [arcSum_disj_right (hdisj_r 0),
              arcSum_disj_right (fun v ⟨h1, h2⟩ => h1.elim (fun q => hdisj_r 1 v ⟨q, h2⟩) (fun q => hdisj_t 0 1 (by decide) v ⟨q, h2⟩)),
              arcSum_disj_right (fun v ⟨h1, h2⟩ => h1.elim (fun q => q.elim (fun q' => hdisj_r 2 v ⟨q', h2⟩) (fun q' => hdisj_t 0 2 (by decide) v ⟨q', h2⟩)) (fun q => hdisj_t 1 2 (by decide) v ⟨q, h2⟩))]
          exact arcSum_mono (fun _ h => h) (fun v hv => by
            rintro ⟨hRc, _⟩
            rcases hv with ((rfl | h0) | h1) | h2
            · exact hRc.2.1 rfl
            · exact hRc.2.2 ⟨0, h0.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)⟩
            · exact hRc.2.2 ⟨1, h1.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)⟩
            · exact hRc.2.2 ⟨2, h2.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)⟩)
        have h0 := ha_w 0; have h1 := ha_w 1; have h2 := ha_w 2; omega
      have hRc_in_le : cutIn G m (fun z => Rcore z ∧ 0 < outOf G m z) ≤
          (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => Ri 0 z ∨ z = g.u 0) (fun z => z = g.w 0) else 0) +
          (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => Ri 1 z ∨ z = g.u 1) (fun z => z = g.w 1) else 0) +
          (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => Ri 2 z ∨ z = g.u 2) (fun z => z = g.w 2) else 0) := by
        have hstep : ∀ t : Fin 3, (if 0 < outOf G m (g.w t) then
            arcSum G m (fun z => Ri t z ∨ z = g.u t) (fun z => z = g.w t) else 0) =
            arcSum G m (fun z => Ri t z ∨ z = g.u t) (fun z => z = g.w t ∧ 0 < outOf G m (g.w t)) := fun t => by
          by_cases hp : 0 < outOf G m (g.w t)
          · simp only [if_pos hp]; unfold arcSum
            exact total_congr fun u _ => by by_cases hu : Ri t u ∨ u = g.u t <;> simp [hu, hp]
          · simp only [if_neg hp]; exact (arcSum_zero fun u v _ hv => (hp hv.2).elim).symm
        rw [hstep 0, hstep 1, hstep 2]
        unfold cutIn arcSum
        rw [← total_add, ← total_add]
        apply total_le_total; intro u _
        by_cases hnR : ¬ (Rcore u ∧ 0 < outOf G m u)
        · simp only [if_pos hnR]
          by_cases h0 : Ri 0 u ∨ u = g.u 0
          · have h1 : ¬ (Ri 1 u ∨ u = g.u 1) := fun q => absurd (g.Q_disj 0 1 u (h0.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)) (q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩))) (by decide)
            have h2 : ¬ (Ri 2 u ∨ u = g.u 2) := fun q => absurd (g.Q_disj 0 2 u (h0.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)) (q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩))) (by decide)
            simp only [if_pos h0, if_neg h1, if_neg h2, Nat.add_zero]
            apply total_le_total; intro v _
            by_cases hv : Rcore v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvw : v = g.w 0
              · subst v; simp [hv.2]
              · simp only [if_neg (fun q : v = g.w 0 ∧ _ => hvw q.1)]
                apply Nat.le_of_not_gt; intro hpos
                have hadj := fm.adj u v hpos
                have huQ : g.Q 0 u := h0.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)
                rcases g.Q_nbr 0 huQ hadj with hvQ | hvv0 | hvw0
                · exact hv.1.2.2 ⟨0, hvQ⟩
                · have h := hv.1.1.2.1; rw [hvv0, hc_v0_a] at h; exact absurd h (by decide)
                · exact hvw hvw0
            · simp [hv]
          by_cases h1 : Ri 1 u ∨ u = g.u 1
          · have h2 : ¬ (Ri 2 u ∨ u = g.u 2) := fun q => absurd (g.Q_disj 1 2 u (h1.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)) (q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩))) (by decide)
            simp only [if_neg h0, if_pos h1, if_neg h2, Nat.zero_add, Nat.add_zero]
            apply total_le_total; intro v _
            by_cases hv : Rcore v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvw : v = g.w 1
              · subst v; simp [hv.2]
              · simp only [if_neg (fun q : v = g.w 1 ∧ _ => hvw q.1)]
                apply Nat.le_of_not_gt; intro hpos
                have hadj := fm.adj u v hpos
                have huQ : g.Q 1 u := h1.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)
                rcases g.Q_nbr 1 huQ hadj with hvQ | hvv0 | hvw1
                · exact hv.1.2.2 ⟨1, hvQ⟩
                · have h := hv.1.1.2.1; rw [hvv0, hc_v0_a] at h; exact absurd h (by decide)
                · exact hvw hvw1
            · simp [hv]
          by_cases h2 : Ri 2 u ∨ u = g.u 2
          · simp only [if_neg h0, if_neg h1, if_pos h2, Nat.zero_add]
            apply total_le_total; intro v _
            by_cases hv : Rcore v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvw : v = g.w 2
              · subst v; simp [hv.2]
              · simp only [if_neg (fun q : v = g.w 2 ∧ _ => hvw q.1)]
                apply Nat.le_of_not_gt; intro hpos
                have hadj := fm.adj u v hpos
                have huQ : g.Q 2 u := h2.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)
                rcases g.Q_nbr 2 huQ hadj with hvQ | hvv0 | hvw2
                · exact hv.1.2.2 ⟨2, hvQ⟩
                · have h := hv.1.1.2.1; rw [hvv0, hc_v0_a] at h; exact absurd h (by decide)
                · exact hvw hvw2
            · simp [hv]
          · simp only [if_neg h0, if_neg h1, if_neg h2, Nat.add_zero]
            have hz : total G.verts (fun v => if Rcore v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
              total_zero_of_all_zero fun v _ => by
                by_cases hv : Rcore v ∧ 0 < outOf G m v
                · simp only [if_pos hv]
                  apply Nat.eq_zero_of_not_pos; intro hpos
                  rcases hRcore_nbr v u hv.1 (G.symm (fm.adj u v hpos)) with huRc | hur | hud | ⟨t, _, huRt⟩
                  · exact hnR ⟨huRc, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · rw [hur] at hpos; have := fm.stop v; omega
                  · rw [hud] at hpos; have := le_out (G := G) m d v; omega
                  · rcases fin3_cases t with rfl | rfl | rfl
                    · exact h0 huRt
                    · exact h1 huRt
                    · exact h2 huRt
                · simp [hv]
            omega
        · simp [hnR]
      have hk0 : (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => Ri 0 z ∨ z = g.u 0) (fun z => z = g.w 0) else 0) ≤
          (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => z = g.w 0) (fun z => Ri 0 z ∨ z = g.u 0) else 0) + outOf G m (g.w 0) := by
        by_cases hp : 0 < outOf G m (g.w 0)
        · simp only [if_pos hp]; have := hki_le (Or.inl (by omega)) 0 hp; omega
        · simp [hp]
      have hk1 : (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => Ri 1 z ∨ z = g.u 1) (fun z => z = g.w 1) else 0) ≤
          (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => z = g.w 1) (fun z => Ri 1 z ∨ z = g.u 1) else 0) + outOf G m (g.w 1) := by
        by_cases hp : 0 < outOf G m (g.w 1)
        · simp only [if_pos hp]; have := hki_le (Or.inl (by omega)) 1 hp; omega
        · simp [hp]
      have hk2 : (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => Ri 2 z ∨ z = g.u 2) (fun z => z = g.w 2) else 0) ≤
          (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => z = g.w 2) (fun z => Ri 2 z ∨ z = g.u 2) else 0) + outOf G m (g.w 2) := by
        by_cases hp : 0 < outOf G m (g.w 2)
        · simp only [if_pos hp]; have := hki_le (Or.inl (by omega)) 2 hp; omega
        · simp [hp]
      omega
    have hv0_ge2 : 2 ≤ outOf G m g.v₀ := by
      apply Nat.le_of_not_gt; intro hv0_le1
      have hfc_Lc := flow_cut_strong (G := G) (C := X2) (m := m) Lcore
        (fun z hz => fm.bal z (fun q => by have h := hz.1.2; rw [q, hc_r_a] at h; exact absurd h (by decide)))
      have hLc_pair0 : total G.verts (fun z => if Lcore z then X2 z / 2 else 0) = 0 :=
        total_zero_of_all_zero fun z _ => by
          by_cases hz : Lcore z
          · have h0 : z ≠ x0 := fun q => hz.2.2 ⟨0, q ▸ g.Q_mem_grp 0 hx0⟩
            have h1 : z ≠ x1 := fun q => hz.2.2 ⟨1, q ▸ g.Q_mem_grp 1 hx1⟩
            have h2 : z ≠ x2 := fun q => hz.2.2 ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩
            by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
          · simp [hz]
      have hLc_out : arcSum G m Lcore (fun z => z = d) ≤ cutOut G m (fun z => Lcore z ∧ 0 < outOf G m z) := by
        rw [← arcSum_filter_act_left Lcore]
        exact arcSum_mono (fun _ h => h) (fun v hv => by rw [hv]; exact fun q => by have h := q.1.1.2; rw [hd_a_false] at h; exact absurd h (by decide))
      have hLc_in : cutIn G m (fun z => Lcore z ∧ 0 < outOf G m z) ≤
          arcSum G m (fun z => z = g.v₀) Lcore + arcSum G m (fun z => z = d) Lcore := by
        rw [arcSum_disj_left (fun u ⟨h1, h2⟩ => hd_S.2.2 (h2.symm.trans h1))]
        unfold cutIn arcSum
        apply total_le_total; intro u _
        by_cases hu : u = g.v₀ ∨ u = d
        · have hnL : ¬ (Lcore u ∧ 0 < outOf G m u) := fun q =>
            hu.elim q.1.2.1 (fun h => by have h' := q.1.1.2; rw [h, hd_a_false] at h'; exact absurd h' (by decide))
          simp only [if_pos hu, if_pos hnL]
          apply total_le_total; intro v _
          by_cases hv : Lcore v ∧ 0 < outOf G m v
          · simp only [if_pos hv, if_pos hv.1]; exact Nat.le_refl _
          · simp [hv]
        · simp only [if_neg hu]
          by_cases hnL : ¬ (Lcore u ∧ 0 < outOf G m u)
          · simp only [if_pos hnL]
            have hz : total G.verts (fun v => if Lcore v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
              total_zero_of_all_zero fun v _ => by
                by_cases hv : Lcore v ∧ 0 < outOf G m v
                · simp only [if_pos hv]
                  apply Nat.eq_zero_of_not_pos; intro hpos
                  rcases hLcore_nbr v u hv.1 (G.symm (fm.adj u v hpos)) with huL | h1 | h2
                  · exact hnL ⟨huL, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · exact hu (Or.inl h1)
                  · exact hu (Or.inr h2)
                · simp [hv]
            omega
          · simp [hnL]
      have hv0_to_Lc_d : arcSum G m (fun z => z = g.v₀) Lcore + arcSum G m (fun z => z = g.v₀) (fun z => z = d) ≤ outOf G m g.v₀ := by
        rw [arcSum_disj_right (fun v ⟨h1, h2⟩ => by have h := h1.1.2; rw [h2, hd_a_false] at h; exact absurd h (by decide))]
        exact arcSum_le_out g.v₀ _
      let Rcd (z : V) : Prop := Rcore z ∨ z = d
      have hfc_Rcd := flow_cut_strong (G := G) (C := X2) (m := m) Rcd
        (fun z hz => fm.bal z (hz.elim (fun q => q.2.1) (fun q => q ▸ hd_S.2.1)))
      have hRcd_pair0 : total G.verts (fun z => if Rcd z then X2 z / 2 else 0) = 0 :=
        total_zero_of_all_zero fun z _ => by
          by_cases hz : Rcd z
          · have h0 : z ≠ x0 := fun q => hz.elim (fun a => a.2.2 ⟨0, q ▸ g.Q_mem_grp 0 hx0⟩) (fun a => hx_notF2 0 x0 hx0 (Or.inr (Or.inr (Or.inl (q.symm.trans a)))))
            have h1 : z ≠ x1 := fun q => hz.elim (fun a => a.2.2 ⟨1, q ▸ g.Q_mem_grp 1 hx1⟩) (fun a => hx_notF2 1 x1 hx1 (Or.inr (Or.inr (Or.inl (q.symm.trans a)))))
            have h2 : z ≠ x2 := fun q => hz.elim (fun a => a.2.2 ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩) (fun a => hx_notF2 2 x2 hx2 (Or.inr (Or.inr (Or.inl (q.symm.trans a)))))
            by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
          · simp [hz]
      have hX2_w : ∀ t, X2 (g.w t) = 0 := fun t => by
        have hFw : F2 (g.w t) := Or.inl (Or.inr (Or.inr ⟨t, rfl⟩)); simp [X2, hFw]
      have hX2_d : X2 d = 0 := by simp [X2, F2]
      have hw01 : g.w 0 ≠ g.w 1 := fun q => absurd (g.w_inj 0 1 q) (by decide)
      have hw02 : g.w 0 ≠ g.w 2 := fun q => absurd (g.w_inj 0 2 q) (by decide)
      have hw12 : g.w 1 ≠ g.w 2 := fun q => absurd (g.w_inj 1 2 q) (by decide)
      have hdw : ∀ t, d ≠ g.w t := fun t q => hd_nb (Or.inr (Or.inr ⟨t, q⟩))
      have hRcd_zero : outOf G m d + outOf G m (g.w 0) + outOf G m (g.w 1) + outOf G m (g.w 2) ≤
          total G.verts (fun z => if Rcd z ∧ X2 z = 0 then outOf G m z else 0) := by
        have hsum : total G.verts (fun x =>
            (if x = d then outOf G m d else 0) + (if x = g.w 0 then outOf G m (g.w 0) else 0) +
            (if x = g.w 1 then outOf G m (g.w 1) else 0) + (if x = g.w 2 then outOf G m (g.w 2) else 0)) ≤
            total G.verts (fun z => if Rcd z ∧ X2 z = 0 then outOf G m z else 0) := by
          apply total_le_total; intro x _
          by_cases h0 : x = d
          · subst x; simp [Rcd, hX2_d, hdw]
          by_cases h1 : x = g.w 0
          · subst x; simp [Rcd, hRcore_w 0, hX2_w 0, h0, hw01, hw02]
          by_cases h2 : x = g.w 1
          · subst x; simp [Rcd, hRcore_w 1, hX2_w 1, h0, h1, hw12]
          by_cases h3 : x = g.w 2
          · subst x; simp [Rcd, hRcore_w 2, hX2_w 2, h0, h1, h2]
          · simp [h0, h1, h2, h3]
        rw [total_add, total_add, total_add, total_ite_eq G.nodup (G.complete d),
            total_ite_eq G.nodup (G.complete (g.w 0)), total_ite_eq G.nodup (G.complete (g.w 1)),
            total_ite_eq G.nodup (G.complete (g.w 2))] at hsum
        exact hsum
      have hRcd_out_ge : into G m r + arcSum G m (fun z => z = d) Lcore +
          (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => z = g.w 0) (fun z => Ri 0 z ∨ z = g.u 0) else 0) +
          (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => z = g.w 1) (fun z => Ri 1 z ∨ z = g.u 1) else 0) +
          (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => z = g.w 2) (fun z => Ri 2 z ∨ z = g.u 2) else 0) ≤
          cutOut G m (fun z => Rcd z ∧ 0 < outOf G m z) := by
        have hcov_r : ∀ u, 0 < m u r → Rcd u ∧ 0 < outOf G m u := fun u hpos => by
          have hadj := fm.adj u r hpos
          have hur : u ≠ r := fun q => G.irrefl r (q ▸ hadj)
          by_cases hud : u = d
          · exact ⟨Or.inr hud, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
          have hunQ : ¬ (∃ t : Fin 3, g.Q t u) := fun ⟨t, ht⟩ => g.Q_no_r t u ht hadj
          have hunDel : ¬ Del_sub u := fun hd => hunQ (hDel_in_Q u hd)
          have huca : c.a u = false := by
            cases ha : c.a u
            · rfl
            · exact (hLR_no_edge u r ⟨hunDel, ha⟩ hR_r hadj).elim
          exact ⟨Or.inl ⟨⟨hunDel, huca, hud⟩, hur, hunQ⟩, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
        have ha_r := arcSum_eq_in_of_cov (G := G) (m := m) (P := fun z => Rcd z ∧ 0 < outOf G m z) r hcov_r
        have ha_d : arcSum G m (fun z => z = d) Lcore ≤ arcSum G m (fun z => Rcd z ∧ 0 < outOf G m z) Lcore :=
          arcSum_mono (fun z hz => by rw [hz]; exact ⟨Or.inr rfl, hd_pos⟩) (fun _ h => h)
        have ha_w : ∀ t : Fin 3, (if 0 < outOf G m (g.w t) then
            arcSum G m (fun z => z = g.w t) (fun z => Ri t z ∨ z = g.u t) else 0) ≤
            arcSum G m (fun z => Rcd z ∧ 0 < outOf G m z) (fun z => Ri t z ∨ z = g.u t) := fun t => by
          by_cases hp : 0 < outOf G m (g.w t)
          · simp only [if_pos hp]; exact arcSum_mono (fun z hz => by rw [hz]; exact ⟨Or.inl (hRcore_w t), hp⟩) (fun _ h => h)
          · simp [hp]
        have hdisj_t : ∀ i j : Fin 3, i ≠ j → ∀ v, ¬ ((Ri i v ∨ v = g.u i) ∧ (Ri j v ∨ v = g.u j)) := by
          intro i j hij v ⟨h1, h2⟩
          exact hij (g.Q_disj i j v (h1.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩))
            (h2.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)))
        have hdisj_rL : ∀ v, ¬ (v = r ∧ Lcore v) := fun v ⟨hvr, hL⟩ => by have h := hL.1.2; rw [hvr, hc_r_a] at h; exact absurd h (by decide)
        have hdisj_r : ∀ t : Fin 3, ∀ v, ¬ (v = r ∧ (Ri t v ∨ v = g.u t)) := by
          intro t v ⟨hvr, h⟩; rcases h with ⟨hQ, _⟩ | h2
          · exact g.Q_notBan t hQ (Or.inl hvr)
          · exact g.u_notBan t (h2 ▸ Or.inl hvr)
        have hdisj_L : ∀ t : Fin 3, ∀ v, ¬ (Lcore v ∧ (Ri t v ∨ v = g.u t)) := by
          intro t v ⟨hL, h⟩; exact hL.2.2 ⟨t, h.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)⟩
        have hsum_le : arcSum G m (fun z => Rcd z ∧ 0 < outOf G m z) (fun v => v = r) +
            arcSum G m (fun z => Rcd z ∧ 0 < outOf G m z) Lcore +
            arcSum G m (fun z => Rcd z ∧ 0 < outOf G m z) (fun z => Ri 0 z ∨ z = g.u 0) +
            arcSum G m (fun z => Rcd z ∧ 0 < outOf G m z) (fun z => Ri 1 z ∨ z = g.u 1) +
            arcSum G m (fun z => Rcd z ∧ 0 < outOf G m z) (fun z => Ri 2 z ∨ z = g.u 2) ≤
            cutOut G m (fun z => Rcd z ∧ 0 < outOf G m z) := by
          rw [arcSum_disj_right hdisj_rL,
              arcSum_disj_right (fun v ⟨h1, h2⟩ => h1.elim (fun q => hdisj_r 0 v ⟨q, h2⟩) (fun q => hdisj_L 0 v ⟨q, h2⟩)),
              arcSum_disj_right (fun v ⟨h1, h2⟩ => h1.elim (fun q => q.elim (fun q' => hdisj_r 1 v ⟨q', h2⟩) (fun q' => hdisj_L 1 v ⟨q', h2⟩)) (fun q => hdisj_t 0 1 (by decide) v ⟨q, h2⟩)),
              arcSum_disj_right (fun v ⟨h1, h2⟩ => h1.elim (fun q => q.elim (fun q' => q'.elim (fun a => hdisj_r 2 v ⟨a, h2⟩) (fun a => hdisj_L 2 v ⟨a, h2⟩)) (fun q' => hdisj_t 0 2 (by decide) v ⟨q', h2⟩)) (fun q => hdisj_t 1 2 (by decide) v ⟨q, h2⟩))]
          exact arcSum_mono (fun _ h => h) (fun v hv => by
            rintro ⟨hRcd, _⟩
            rcases hv with (((hvr | hL) | h0) | h1) | h2
            · exact hRcd.elim (fun q => q.2.1 hvr) (fun q => hd_S.2.1 (q.symm.trans hvr))
            · exact hRcd.elim (fun q => by have h := q.1.2.1; rw [hL.1.2] at h; exact absurd h (by decide)) (fun q => by have h := hL.1.2; rw [q, hd_a_false] at h; exact absurd h (by decide))
            · have hQ0 : g.Q 0 v := h0.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)
              exact hRcd.elim (fun q => q.2.2 ⟨0, hQ0⟩) (fun q => hd_nBM (Or.inr (Or.inr ⟨0, q ▸ hQ0⟩)))
            · have hQ1 : g.Q 1 v := h1.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)
              exact hRcd.elim (fun q => q.2.2 ⟨1, hQ1⟩) (fun q => hd_nBM (Or.inr (Or.inr ⟨1, q ▸ hQ1⟩)))
            · have hQ2 : g.Q 2 v := h2.elim (fun q => q.1) (fun q => q ▸ ⟨0, .refl _⟩)
              exact hRcd.elim (fun q => q.2.2 ⟨2, hQ2⟩) (fun q => hd_nBM (Or.inr (Or.inr ⟨2, q ▸ hQ2⟩))))
        have h0 := ha_w 0; have h1 := ha_w 1; have h2 := ha_w 2; omega
      have hRcd_in_le : cutIn G m (fun z => Rcd z ∧ 0 < outOf G m z) ≤
          arcSum G m Lcore (fun z => z = d) + arcSum G m (fun z => z = g.v₀) (fun z => z = d) +
          (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => Ri 0 z ∨ z = g.u 0) (fun z => z = g.w 0) else 0) +
          (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => Ri 1 z ∨ z = g.u 1) (fun z => z = g.w 1) else 0) +
          (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => Ri 2 z ∨ z = g.u 2) (fun z => z = g.w 2) else 0) := by
        have hstep : ∀ t : Fin 3, (if 0 < outOf G m (g.w t) then
            arcSum G m (fun z => Ri t z ∨ z = g.u t) (fun z => z = g.w t) else 0) =
            arcSum G m (fun z => Ri t z ∨ z = g.u t) (fun z => z = g.w t ∧ 0 < outOf G m (g.w t)) := fun t => by
          by_cases hp : 0 < outOf G m (g.w t)
          · simp only [if_pos hp]; unfold arcSum
            exact total_congr fun u _ => by by_cases hu : Ri t u ∨ u = g.u t <;> simp [hu, hp]
          · simp only [if_neg hp]; exact (arcSum_zero fun u v _ hv => (hp hv.2).elim).symm
        rw [hstep 0, hstep 1, hstep 2]
        unfold cutIn arcSum
        rw [← total_add, ← total_add, ← total_add, ← total_add]
        apply total_le_total; intro u _
        by_cases hnR : ¬ (Rcd u ∧ 0 < outOf G m u)
        · simp only [if_pos hnR]
          by_cases huL : Lcore u
          · have hv0 : u ≠ g.v₀ := huL.2.1
            have h0 : ¬ (Ri 0 u ∨ u = g.u 0) := fun q => huL.2.2 ⟨0, q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)⟩
            have h1 : ¬ (Ri 1 u ∨ u = g.u 1) := fun q => huL.2.2 ⟨1, q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)⟩
            have h2 : ¬ (Ri 2 u ∨ u = g.u 2) := fun q => huL.2.2 ⟨2, q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)⟩
            simp only [if_pos huL, if_neg hv0, if_neg h0, if_neg h1, if_neg h2, Nat.add_zero]
            apply total_le_total; intro v _
            by_cases hv : Rcd v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvd : v = d
              · simp [hvd]
              · simp only [if_neg hvd]
                apply Nat.le_of_not_gt; intro hpos
                exact hLR_no_edge u v huL.1 (hv.1.elim id (fun q => (hvd q).elim)).1 (fm.adj u v hpos)
            · simp [hv]
          by_cases huv0 : u = g.v₀
          · subst u
            have h0 : ¬ (Ri 0 g.v₀ ∨ g.v₀ = g.u 0) := fun q => q.elim (fun a => g.Q_notBan 0 a.1 (Or.inr (Or.inl rfl))) (fun a => by have h1 := g.v0_spec.1; rw [a] at h1; have := (g.u_spec 0).1; omega)
            have h1 : ¬ (Ri 1 g.v₀ ∨ g.v₀ = g.u 1) := fun q => q.elim (fun a => g.Q_notBan 1 a.1 (Or.inr (Or.inl rfl))) (fun a => by have h1 := g.v0_spec.1; rw [a] at h1; have := (g.u_spec 1).1; omega)
            have h2 : ¬ (Ri 2 g.v₀ ∨ g.v₀ = g.u 2) := fun q => q.elim (fun a => g.Q_notBan 2 a.1 (Or.inr (Or.inl rfl))) (fun a => by have h1 := g.v0_spec.1; rw [a] at h1; have := (g.u_spec 2).1; omega)
            simp only [if_neg huL, if_neg h0, if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
            apply total_le_total; intro v _
            by_cases hv : Rcd v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvd : v = d
              · simp [hvd]
              · simp only [if_neg hvd]
                apply Nat.le_of_not_gt; intro hpos
                exact hLR_no_edge g.v₀ v hL_v0 (hv.1.elim id (fun q => (hvd q).elim)).1 (fm.adj g.v₀ v hpos)
            · simp [hv]
          by_cases h0 : Ri 0 u ∨ u = g.u 0
          · have h1 : ¬ (Ri 1 u ∨ u = g.u 1) := fun q => absurd (g.Q_disj 0 1 u (h0.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)) (q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩))) (by decide)
            have h2 : ¬ (Ri 2 u ∨ u = g.u 2) := fun q => absurd (g.Q_disj 0 2 u (h0.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)) (q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩))) (by decide)
            simp only [if_neg huL, if_neg huv0, if_pos h0, if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
            apply total_le_total; intro v _
            by_cases hv : Rcd v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvw : v = g.w 0
              · subst v; simp [hv.2]
              · simp only [if_neg (fun q : v = g.w 0 ∧ _ => hvw q.1)]
                apply Nat.le_of_not_gt; intro hpos
                have huQ : g.Q 0 u := h0.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)
                rcases g.Q_nbr 0 huQ (fm.adj u v hpos) with hvQ | hvv0 | hvw0
                · exact hv.1.elim (fun a => a.2.2 ⟨0, hvQ⟩) (fun a => hd_nBM (Or.inr (Or.inr ⟨0, a ▸ hvQ⟩)))
                · exact hv.1.elim (fun a => by have h := a.1.2.1; rw [hvv0, hc_v0_a] at h; exact absurd h (by decide)) (fun a => hd_S.2.2 (a.symm.trans hvv0))
                · exact hvw hvw0
            · simp [hv]
          by_cases h1 : Ri 1 u ∨ u = g.u 1
          · have h2 : ¬ (Ri 2 u ∨ u = g.u 2) := fun q => absurd (g.Q_disj 1 2 u (h1.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)) (q.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩))) (by decide)
            simp only [if_neg huL, if_neg huv0, if_neg h0, if_pos h1, if_neg h2, Nat.zero_add, Nat.add_zero]
            apply total_le_total; intro v _
            by_cases hv : Rcd v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvw : v = g.w 1
              · subst v; simp [hv.2]
              · simp only [if_neg (fun q : v = g.w 1 ∧ _ => hvw q.1)]
                apply Nat.le_of_not_gt; intro hpos
                have huQ : g.Q 1 u := h1.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)
                rcases g.Q_nbr 1 huQ (fm.adj u v hpos) with hvQ | hvv0 | hvw1
                · exact hv.1.elim (fun a => a.2.2 ⟨1, hvQ⟩) (fun a => hd_nBM (Or.inr (Or.inr ⟨1, a ▸ hvQ⟩)))
                · exact hv.1.elim (fun a => by have h := a.1.2.1; rw [hvv0, hc_v0_a] at h; exact absurd h (by decide)) (fun a => hd_S.2.2 (a.symm.trans hvv0))
                · exact hvw hvw1
            · simp [hv]
          by_cases h2 : Ri 2 u ∨ u = g.u 2
          · simp only [if_neg huL, if_neg huv0, if_neg h0, if_neg h1, if_pos h2, Nat.zero_add]
            apply total_le_total; intro v _
            by_cases hv : Rcd v ∧ 0 < outOf G m v
            · simp only [if_pos hv]
              by_cases hvw : v = g.w 2
              · subst v; simp [hv.2]
              · simp only [if_neg (fun q : v = g.w 2 ∧ _ => hvw q.1)]
                apply Nat.le_of_not_gt; intro hpos
                have huQ : g.Q 2 u := h2.elim (fun a => a.1) (fun a => a ▸ ⟨0, .refl _⟩)
                rcases g.Q_nbr 2 huQ (fm.adj u v hpos) with hvQ | hvv0 | hvw2
                · exact hv.1.elim (fun a => a.2.2 ⟨2, hvQ⟩) (fun a => hd_nBM (Or.inr (Or.inr ⟨2, a ▸ hvQ⟩)))
                · exact hv.1.elim (fun a => by have h := a.1.2.1; rw [hvv0, hc_v0_a] at h; exact absurd h (by decide)) (fun a => hd_S.2.2 (a.symm.trans hvv0))
                · exact hvw hvw2
            · simp [hv]
          · simp only [if_neg huL, if_neg huv0, if_neg h0, if_neg h1, if_neg h2, Nat.add_zero]
            have hz : total G.verts (fun v => if Rcd v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
              total_zero_of_all_zero fun v _ => by
                by_cases hv : Rcd v ∧ 0 < outOf G m v
                · simp only [if_pos hv]
                  apply Nat.eq_zero_of_not_pos; intro hpos
                  have hadj := fm.adj u v hpos
                  rcases hv.1 with hvRc | hvd
                  · rcases hRcore_nbr v u hvRc (G.symm hadj) with huRc | hur | hud | ⟨t, _, huRt⟩
                    · exact hnR ⟨Or.inl huRc, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                    · rw [hur] at hpos; have := fm.stop v; omega
                    · exact hnR ⟨Or.inr hud, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                    · rcases fin3_cases t with rfl | rfl | rfl
                      · exact h0 huRt
                      · exact h1 huRt
                      · exact h2 huRt
                  · subst v
                    by_cases hur : u = r
                    · subst u; have := fm.stop d; omega
                    have hunQ : ¬ (∃ t : Fin 3, g.Q t u) := fun ⟨t, ht⟩ => by
                      rcases g.Q_nbr t ht hadj with hdQ | hdv0 | hdw'
                      · exact hd_nBM (Or.inr (Or.inr ⟨t, hdQ⟩))
                      · exact hd_S.2.2 hdv0
                      · exact hd_nb (Or.inr (Or.inr ⟨t, hdw'⟩))
                    have hunDel : ¬ Del_sub u := fun hd => hunQ (hDel_in_Q u hd)
                    have hud : u ≠ d := fun q => G.irrefl d (q ▸ hadj)
                    cases hca : c.a u
                    · exact hnR ⟨Or.inl ⟨⟨hunDel, hca, hud⟩, hur, hunQ⟩, Nat.lt_of_lt_of_le hpos (le_out m u d)⟩
                    · exact huL ⟨⟨hunDel, hca⟩, huv0, hunQ⟩
                · simp [hv]
            omega
        · simp [hnR]
      have hk0 : (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => Ri 0 z ∨ z = g.u 0) (fun z => z = g.w 0) else 0) ≤
          (if 0 < outOf G m (g.w 0) then arcSum G m (fun z => z = g.w 0) (fun z => Ri 0 z ∨ z = g.u 0) else 0) + outOf G m (g.w 0) := by
        by_cases hp : 0 < outOf G m (g.w 0)
        · simp only [if_pos hp]; have := hki_le (Or.inr (by omega)) 0 hp; omega
        · simp [hp]
      have hk1 : (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => Ri 1 z ∨ z = g.u 1) (fun z => z = g.w 1) else 0) ≤
          (if 0 < outOf G m (g.w 1) then arcSum G m (fun z => z = g.w 1) (fun z => Ri 1 z ∨ z = g.u 1) else 0) + outOf G m (g.w 1) := by
        by_cases hp : 0 < outOf G m (g.w 1)
        · simp only [if_pos hp]; have := hki_le (Or.inr (by omega)) 1 hp; omega
        · simp [hp]
      have hk2 : (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => Ri 2 z ∨ z = g.u 2) (fun z => z = g.w 2) else 0) ≤
          (if 0 < outOf G m (g.w 2) then arcSum G m (fun z => z = g.w 2) (fun z => Ri 2 z ∨ z = g.u 2) else 0) + outOf G m (g.w 2) := by
        by_cases hp : 0 < outOf G m (g.w 2)
        · simp only [if_pos hp]; have := hki_le (Or.inr (by omega)) 2 hp; omega
        · simp [hp]
      omega
    exact ⟨m, fm, by omega, by omega, by omega, by omega, by omega, fun t => by
      have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
        match t with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr (Or.inl rfl) | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
      rcases ht with rfl | rfl | rfl <;> omega⟩
  -- Step 5a: `G'_R` delivers `2` pebbles from `single d 4 + 1_{S_R}` to `r` via `vertexCut_deliver_defeat`!
  let BanR (z : V) : Prop := Del_sub z ∨ c.a z = true ∨ (∃ t : Fin 3, z = g.w t) ∨ (∃ t : Fin 3, g.Q t z)
  let G'_R : Graph V := off G BanR
  let S_R (z : V) : Prop := ¬ BanR z ∧ z ≠ d ∧ z ≠ r
  have hSR_sub_Rcore : ∀ z, S_R z → Rcore z ∧ ∀ t : Fin 3, z ≠ g.w t := fun z hz => by
    have hca : c.a z = false := by
      cases h : c.a z
      · rfl
      · exact (hz.1 (Or.inr (Or.inl h))).elim
    exact ⟨⟨⟨fun h => hz.1 (Or.inl h), hca, hz.2.1⟩, hz.2.2, fun h => hz.1 (Or.inr (Or.inr (Or.inr h)))⟩,
      fun t q => hz.1 (Or.inr (Or.inr (Or.inl ⟨t, q⟩)))⟩
  have hd_notBanR : ¬ BanR d := by
    rintro (h | h | ⟨t, h⟩ | ⟨t, h⟩)
    · exact hd_S.1 h
    · rw [hd_a_false] at h; simp at h
    · exact hd_nb (Or.inr (Or.inr ⟨t, h⟩))
    · exact hd_nBM (Or.inr (Or.inr ⟨t, h⟩))
  have hr_notBanR : ¬ BanR r := by
    rintro (h | h | ⟨t, h⟩ | ⟨t, h⟩)
    · exact hR_r.1 h
    · rw [hc_r_a] at h; simp at h
    · have h1 := (g.w_spec t).1; rw [← h] at h1; have := g.L.zero; omega
    · exact g.Q_notBan t h (Or.inl rfl)
  have hwalk_d_yM0_R : ∃ l, WalkLen G'_R d yM0 l := by
    obtain ⟨l, hw, hlmin⟩ := nat_least (fun n => WalkLen H_M d yM0 n) ⟨ld2, hwd2⟩
    have hnot_a : ∀ {k : Nat} {a : V}, k ≤ l → WalkLen H_M d a k → WalkLen H_M a yM0 (l - k) → c.a a = false := by
      intro k a hkl hda hay
      cases ha : c.a a
      · rfl
      · have hcross : ∀ (n : Nat) (p : V), c.a p = true → WalkLen H_M p yM0 n → ∃ n', n' < n ∧ WalkLen H_M d yM0 n' := by
          intro n; induction n with
          | zero => intro p hp w; cases w; rw [hc_yM0_a] at hp; simp at hp
          | succ m ih =>
            intro p hp w; cases w with
            | @step _ q _ _ e rest =>
              cases hq : c.a q
              · have hcb := c.closed p q hp (Or.inr (hHM_to_G' p q e))
                have hmq : mid G' c q = true := by simp [Prepub.mid, hq, hcb]
                have hq_ne_v0 : q ≠ g.v₀ := fun h => by rw [h] at hq; rw [hc_v0_a] at hq; simp at hq
                have hq_ne_r : q ≠ r := fun h => e.2.2 (Or.inl h)
                have hq_nDel : ¬ Del_sub q := fun hd => by obtain ⟨t, ht⟩ := hDel_in_Q q hd; exact e.2.2 (Or.inr (Or.inr ⟨t, ht⟩))
                have hqd : q = d := hmid_uniq q hmq ⟨hq_nDel, hq_ne_r, hq_ne_v0⟩
                exact ⟨m, by omega, hqd ▸ rest⟩
              · obtain ⟨n', hn', hw'⟩ := ih q hq rest
                exact ⟨n', by omega, hw'⟩
        obtain ⟨n', hn', hw'⟩ := hcross (l - k) a ha hay
        exact (hlmin n' (by omega) hw').elim
    have aux : ∀ (m k : Nat) (a : V), k + m = l → WalkLen H_M d a k → WalkLen H_M a yM0 m → WalkLen G'_R a yM0 m := by
      intro m; induction m with
      | zero => intro k a _ _ w; cases w; exact .refl _
      | succ m ih =>
        intro k a hkm hda hay; cases hay with
        | @step _ b _ _ e rest =>
          have hna : ¬ BanR a := by
            rintro (h | h | ⟨t, h⟩ | ⟨t, h⟩)
            · obtain ⟨t, ht⟩ := hDel_in_Q a h; exact e.2.1 (Or.inr (Or.inr ⟨t, ht⟩))
            · have := hnot_a (k := k) (by omega) hda (by rw [show l - k = m + 1 by omega]; exact .step e rest); rw [this] at h; simp at h
            · exact e.2.1 (Or.inr (Or.inl ⟨t, h⟩))
            · exact e.2.1 (Or.inr (Or.inr ⟨t, h⟩))
          have hdb := walkLen_trans hda (.step e (.refl b))
          have hnb : ¬ BanR b := by
            rintro (h | h | ⟨t, h⟩ | ⟨t, h⟩)
            · obtain ⟨t, ht⟩ := hDel_in_Q b h; exact e.2.2 (Or.inr (Or.inr ⟨t, ht⟩))
            · have := hnot_a (k := k + 1) (by omega) hdb (by rw [show l - (k + 1) = m by omega]; exact rest); rw [this] at h; simp at h
            · exact e.2.2 (Or.inr (Or.inl ⟨t, h⟩))
            · exact e.2.2 (Or.inr (Or.inr ⟨t, h⟩))
          exact .step ⟨e.1, hna, hnb⟩ (ih (k + 1) b (by omega) hdb rest)
    exact ⟨l, aux l 0 d (by omega) (.refl d) hw⟩
  have hdel_R : Delivers G'_R (fun v => if v = d then 4 else if S_R v then 1 else 0) r 2 := by
    apply Classical.byContradiction; intro hfailR
    obtain ⟨cR, hcR_r_in, hcR_d_nin, hcR_d_nmid, hcR_mid_lt2⟩ :=
      vertexCut_deliver_defeat (H := G'_R) (src := d) (tgt := r) 2 S_R (fun h => h.2.1 rfl) hfailR
    have hcR_d_a : cR.a d = true := by
      cases ha : cR.a d
      · cases hb : cR.b d
        · simp [Prepub.VertexCut.inner, hb] at hcR_d_nin
        · simp [Prepub.mid, ha, hb] at hcR_d_nmid
      · rfl
    have hcR_r_b : cR.b r = false := by
      cases hb : cR.b r
      · rfl
      · simp [Prepub.VertexCut.inner, hb] at hcR_r_in
    have hcR_r_a : cR.a r = false := by
      cases ha : cR.a r
      · rfl
      · have := cR.closed r r ha (Or.inl rfl); rw [this] at hcR_r_b; simp at hcR_r_b
    have hyM0_notBanR : ¬ BanR yM0 := by
      rintro (h | h | ⟨t, h⟩ | ⟨t, h⟩)
      · obtain ⟨t, ht⟩ := hDel_in_Q yM0 h; exact hyM0_nBM (Or.inr (Or.inr ⟨t, ht⟩))
      · rw [hc_yM0_a] at h; simp at h
      · exact hyM0_nb (Or.inr (Or.inr ⟨t, h⟩))
      · exact hyM0_nBM (Or.inr (Or.inr ⟨t, h⟩))
    have hcR_yM0_a : cR.a yM0 = false := by
      cases ha : cR.a yM0
      · rfl
      · have := cR.closed yM0 r ha (Or.inr ⟨hyM0r, hyM0_notBanR, hr_notBanR⟩); rw [this] at hcR_r_b; simp at hcR_r_b
    obtain ⟨lR, hwR⟩ := hwalk_d_yM0_R
    have hex_bR : ∃ bR, mid G'_R cR bR = true ∧ S_R bR := by
      have cross : ∀ (n : Nat) (a : V), cR.a a = true → WalkLen G'_R a yM0 n → ∃ bR, mid G'_R cR bR = true ∧ ¬ BanR bR := by
        intro n; induction n with
        | zero => intro a ha w; cases w; rw [hcR_yM0_a] at ha; simp at ha
        | succ m ih =>
          intro a ha w; cases w with
          | @step _ q _ _ e rest =>
            cases hq : cR.a q
            · have hcb := cR.closed a q ha (Or.inr e)
              exact ⟨q, by simp [Prepub.mid, hq, hcb], e.2.2⟩
            · exact ih q hq rest
      obtain ⟨bR, hmb, hnbR⟩ := cross lR d hcR_d_a hwR
      have hb_d : bR ≠ d := fun q => by rw [q] at hmb; rw [hcR_d_nmid] at hmb; simp at hmb
      have hb_r : bR ≠ r := fun q => by rw [q] at hmb; simp [Prepub.mid, hcR_r_b] at hmb
      exact ⟨bR, hmb, hnbR, hb_d, hb_r⟩
    obtain ⟨bR, hbR_mid, hbR_SR⟩ := hex_bR
    have hbR_uniq : ∀ z, mid G'_R cR z = true → S_R z → z = bR := fun z hmz hSz => by
      apply Classical.byContradiction; intro hne
      have hge2 : 2 ≤ total G'_R.verts (fun v => if mid G'_R cR v = true ∧ S_R v then 1 else 0) := by
        have h1 : total G'_R.verts (fun v => (if v = bR then 1 else 0) + (if v = z then 1 else 0)) ≤
            total G'_R.verts (fun v => if mid G'_R cR v = true ∧ S_R v then 1 else 0) := by
          apply total_le_total; intro v _
          by_cases h1 : v = bR
          · subst v; simp [Ne.symm hne, hbR_mid, hbR_SR]
          by_cases h2 : v = z
          · subst v; simp [h1, hmz, hSz]
          · simp [h1, h2]
        rw [total_add, total_ite_eq G'_R.nodup (G'_R.complete bR), total_ite_eq G'_R.nodup (G'_R.complete z)] at h1; exact h1
      omega
    have hbR_Sext : S_ext bR := ⟨fun h => hbR_SR.1 (Or.inl h), hbR_SR.2.2,
      fun q => hbR_SR.1 (Or.inr (Or.inl (q ▸ hc_v0_a)))⟩
    have hbR_nw : ∀ t : Fin 3, bR ≠ g.w t := fun t q => hbR_SR.1 (Or.inr (Or.inr (Or.inl ⟨t, q⟩)))
    obtain ⟨m, fm, hin_r, _, _, hbR0, _, hw0⟩ := hX2_flow bR hbR_Sext hbR_SR.2.1 hbR_nw
    let F2R (z : V) : Prop := g.Ban z ∨ z = g.u 0 ∨ z = d ∨ z = bR
    let X2R : Board V := fun z => if F2R z then 0 else if z = x0 then 5 else if z = x1 ∨ z = x2 then 3 else 1
    let IR (z : V) : Prop := S_R z ∧ cR.a z = false ∧ z ≠ bR
    have hfc_IR := flow_cut_strong (G := G) (C := X2R) (m := m) IR (fun z hz => fm.bal z hz.1.2.2)
    have hIR_pair0 : total G.verts (fun z => if IR z then X2R z / 2 else 0) = 0 :=
      total_zero_of_all_zero fun z _ => by
        by_cases hz : IR z
        · have h0 : z ≠ x0 := fun q => hz.1.1 (Or.inr (Or.inr (Or.inr ⟨0, q ▸ g.Q_mem_grp 0 hx0⟩)))
          have h1 : z ≠ x1 := fun q => hz.1.1 (Or.inr (Or.inr (Or.inr ⟨1, q ▸ g.Q_mem_grp 1 hx1⟩)))
          have h2 : z ≠ x2 := fun q => hz.1.1 (Or.inr (Or.inr (Or.inr ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩)))
          by_cases hF : F2R z <;> simp [X2R, hz, h0, h1, h2, hF]
        · simp [hz]
    have hIR_out : into G m r ≤ cutOut G m (fun z => IR z ∧ 0 < outOf G m z) := by
      have hcov : ∀ u, 0 < m u r → IR u ∧ 0 < outOf G m u := fun u hpos => by
        have hadj := fm.adj u r hpos
        have hur : u ≠ r := fun q => G.irrefl r (q ▸ hadj)
        have hub : u ≠ bR := fun q => by subst u; have := le_out (G := G) m bR r; omega
        have hunw : ∀ t, u ≠ g.w t := fun t q => by subst u; have := le_out (G := G) m (g.w t) r; have := hw0 t; omega
        have hunQ : ¬ (∃ t : Fin 3, g.Q t u) := fun ⟨t, ht⟩ => g.Q_no_r t u ht hadj
        have hunDel : ¬ Del_sub u := fun hd => hunQ (hDel_in_Q u hd)
        have huca : c.a u = false := by
          cases ha : c.a u
          · rfl
          · exact (hLR_no_edge u r ⟨hunDel, ha⟩ hR_r hadj).elim
        have hunBR : ¬ BanR u := by
          rintro (h | h | ⟨t, h⟩ | h)
          · exact hunDel h
          · rw [huca] at h; simp at h
          · exact hunw t h
          · exact hunQ h
        have hucRa : cR.a u = false := by
          cases ha : cR.a u
          · rfl
          · have := cR.closed u r ha (Or.inr ⟨hadj, hunBR, hr_notBanR⟩); rw [this] at hcR_r_b; simp at hcR_r_b
        have hud : u ≠ d := fun q => by rw [q] at hucRa; rw [hcR_d_a] at hucRa; simp at hucRa
        exact ⟨⟨⟨hunBR, hud, hur⟩, hucRa, hub⟩, Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
      rw [← arcSum_eq_in_of_cov (G := G) (m := m) (P := fun z => IR z ∧ 0 < outOf G m z) r hcov]
      exact arcSum_mono (fun _ h => h) (fun v hv => by rw [hv]; exact fun q => q.1.1.2.2 rfl)
    have hIR_in0 : cutIn G m (fun z => IR z ∧ 0 < outOf G m z) = 0 := by
      unfold cutIn
      refine total_zero_of_all_zero fun u _ => ?_
      by_cases hnI : ¬ (IR u ∧ 0 < outOf G m u)
      · simp only [if_pos hnI]
        refine total_zero_of_all_zero fun v _ => ?_
        by_cases hv : IR v ∧ 0 < outOf G m v
        · simp only [if_pos hv]
          apply Nat.eq_zero_of_not_pos; intro hpos
          have hadj := fm.adj u v hpos
          by_cases hur : u = r
          · subst u; have := fm.stop v; omega
          by_cases hub : u = bR
          · subst u; have := le_out (G := G) m bR v; omega
          by_cases huw : ∃ t : Fin 3, u = g.w t
          · obtain ⟨t, rfl⟩ := huw; have := le_out (G := G) m (g.w t) v; have := hw0 t; omega
          have hvRc := (hSR_sub_Rcore v hv.1.1).1
          rcases hRcore_nbr v u hvRc (G.symm hadj) with huRc | h1 | hud | ⟨t, hvw, _⟩
          · have hunBR : ¬ BanR u := by
              rintro (h | h | ⟨t, h⟩ | h)
              · exact huRc.1.1 h
              · rw [huRc.1.2.1] at h; simp at h
              · exact huw ⟨t, h⟩
              · exact huRc.2.2 h
            have hucRa : cR.a u = false := by
              cases ha : cR.a u
              · rfl
              · have hcb := cR.closed u v ha (Or.inr ⟨hadj, hunBR, hv.1.1.1⟩)
                have hmv : mid G'_R cR v = true := by simp [Prepub.mid, hv.1.2.1, hcb]
                exact (hv.1.2.2 (hbR_uniq v hmv hv.1.1)).elim
            exact hnI ⟨⟨⟨hunBR, huRc.1.2.2, hur⟩, hucRa, hub⟩, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
          · exact hur h1
          · subst u
            have hcb := cR.closed d v hcR_d_a (Or.inr ⟨hadj, hd_notBanR, hv.1.1.1⟩)
            have hmv : mid G'_R cR v = true := by simp [Prepub.mid, hv.1.2.1, hcb]
            exact hv.1.2.2 (hbR_uniq v hmv hv.1.1)
          · exact (hSR_sub_Rcore v hv.1.1).2 t hvw
        · simp [hv]
      · simp [hnI]
    omega
  -- Step 5b: `G'_L` delivers `3` pebbles from `single g.v₀ 6 + 1_{S_L}` to `d` via `vertexCut_deliver_defeat`!
  let BanL (z : V) : Prop := Del_sub z ∨ (c.a z = false ∧ z ≠ d) ∨ (∃ t : Fin 3, g.Q t z)
  let G'_L : Graph V := off G BanL
  let S_L (z : V) : Prop := ¬ BanL z ∧ z ≠ g.v₀ ∧ z ≠ d
  have hv0_notBanL : ¬ BanL g.v₀ := by
    rintro (h | ⟨h, _⟩ | ⟨t, h⟩)
    · exact hL_v0.1 h
    · rw [hc_v0_a] at h; simp at h
    · exact g.Q_notBan t h (Or.inr (Or.inl rfl))
  have hd_notBanL : ¬ BanL d := by
    rintro (h | ⟨_, h⟩ | ⟨t, h⟩)
    · exact hd_S.1 h
    · exact h rfl
    · exact hd_nBM (Or.inr (Or.inr ⟨t, h⟩))
  have hSL_sub_Lcore : ∀ z, S_L z → Lcore z := fun z hz => by
    have hca : c.a z = true := by
      cases h : c.a z
      · exact (hz.1 (Or.inr (Or.inl ⟨h, hz.2.2⟩))).elim
      · rfl
    exact ⟨⟨fun h => hz.1 (Or.inl h), hca⟩, hz.2.1, fun h => hz.1 (Or.inr (Or.inr h))⟩
  have hLcore_to_SL : ∀ z, Lcore z → S_L z := fun z hz => by
    have hzd : z ≠ d := fun q => by have h := hz.1.2; rw [q, hd_a_false] at h; exact absurd h (by decide)
    have hnbL : ¬ BanL z := by
      rintro (h | ⟨h, _⟩ | h)
      · exact hz.1.1 h
      · rw [hz.1.2] at h; simp at h
      · exact hz.2.2 h
    exact ⟨hnbL, hz.2.1, hzd⟩
  have hwalk_v0_d_L : ∃ l, WalkLen G'_L g.v₀ d l := by
    obtain ⟨l, hw, hlmin⟩ := nat_least (fun n => WalkLen H_M g.v₀ d n) ⟨ld1, hwd1⟩
    have hca_pre : ∀ {k : Nat} {a : V}, k < l → WalkLen H_M g.v₀ a k → WalkLen H_M a d (l - k) → c.a a = true := by
      intro k a hkl hva had
      cases ha : c.a a
      · have hcross : ∀ (n : Nat) (p : V), c.a p = true → WalkLen H_M p a n → ∃ n', n' ≤ n ∧ WalkLen H_M p d n' := by
          intro n; induction n with
          | zero => intro p hp w; cases w; rw [ha] at hp; simp at hp
          | succ m ih =>
            intro p hp w; cases w with
            | @step _ q _ _ e rest =>
              cases hq : c.a q
              · have hcb := c.closed p q hp (Or.inr (hHM_to_G' p q e))
                have hmq : mid G' c q = true := by simp [Prepub.mid, hq, hcb]
                have hq_ne_v0 : q ≠ g.v₀ := fun h => by rw [h] at hq; rw [hc_v0_a] at hq; simp at hq
                have hq_ne_r : q ≠ r := fun h => e.2.2 (Or.inl h)
                have hq_nDel : ¬ Del_sub q := fun hd => by obtain ⟨t, ht⟩ := hDel_in_Q q hd; exact e.2.2 (Or.inr (Or.inr ⟨t, ht⟩))
                have hqd : q = d := hmid_uniq q hmq ⟨hq_nDel, hq_ne_r, hq_ne_v0⟩
                exact ⟨1, by omega, hqd ▸ .step e (.refl q)⟩
              · obtain ⟨n', hn', hw'⟩ := ih q hq rest
                exact ⟨n' + 1, by omega, .step e hw'⟩
        obtain ⟨n', hn', hw'⟩ := hcross k g.v₀ hc_v0_a hva
        exact (hlmin n' (by omega) hw').elim
      · rfl
    have aux : ∀ (m k : Nat) (a : V), k + m = l → WalkLen H_M g.v₀ a k → WalkLen H_M a d m → WalkLen G'_L a d m := by
      intro m; induction m with
      | zero => intro k a _ _ w; cases w; exact .refl _
      | succ m ih =>
        intro k a hkm hva had; cases had with
        | @step _ b _ _ e rest =>
          have hna : ¬ BanL a := by
            rintro (h | ⟨h, _⟩ | h)
            · obtain ⟨t, ht⟩ := hDel_in_Q a h; exact e.2.1 (Or.inr (Or.inr ⟨t, ht⟩))
            · have := hca_pre (k := k) (by omega) hva (by rw [show l - k = m + 1 by omega]; exact .step e rest); rw [this] at h; simp at h
            · exact e.2.1 (Or.inr (Or.inr h))
          have hvb := walkLen_trans hva (.step e (.refl b))
          have hnb : ¬ BanL b := by
            rintro (h | ⟨h, hbd⟩ | h)
            · obtain ⟨t, ht⟩ := hDel_in_Q b h; exact e.2.2 (Or.inr (Or.inr ⟨t, ht⟩))
            · by_cases hm0 : m = 0
              · subst hm0; cases rest; exact hbd rfl
              · have := hca_pre (k := k + 1) (by omega) hvb (by rw [show l - (k + 1) = m by omega]; exact rest); rw [this] at h; simp at h
            · exact e.2.2 (Or.inr (Or.inr h))
          exact .step ⟨e.1, hna, hnb⟩ (ih (k + 1) b (by omega) hvb rest)
    exact ⟨l, aux l 0 g.v₀ (by omega) (.refl g.v₀) hw⟩
  have hdel_L : Delivers G'_L (fun v => if v = g.v₀ then 6 else if S_L v then 1 else 0) d 3 := by
    apply Classical.byContradiction; intro hfailL
    obtain ⟨cL, hcL_d_in, hcL_v0_nin, hcL_v0_nmid, hcL_mid_lt3⟩ :=
      vertexCut_deliver_defeat (H := G'_L) (src := g.v₀) (tgt := d) 3 S_L (fun h => h.2.1 rfl) hfailL
    have hcL_v0_a : cL.a g.v₀ = true := by
      cases ha : cL.a g.v₀
      · cases hb : cL.b g.v₀
        · simp [Prepub.VertexCut.inner, hb] at hcL_v0_nin
        · simp [Prepub.mid, ha, hb] at hcL_v0_nmid
      · rfl
    have hcL_d_b : cL.b d = false := by
      cases hb : cL.b d
      · rfl
      · simp [Prepub.VertexCut.inner, hb] at hcL_d_in
    have hcL_d_a : cL.a d = false := by
      cases ha : cL.a d
      · rfl
      · have := cL.closed d d ha (Or.inl rfl); rw [this] at hcL_d_b; simp at hcL_d_b
    obtain ⟨lL, hwL⟩ := hwalk_v0_d_L
    have hex_b1 : ∃ b1, mid G'_L cL b1 = true ∧ S_L b1 := by
      have cross : ∀ (n : Nat) (a : V), cL.a a = true → WalkLen G'_L a d n → ∃ b1, mid G'_L cL b1 = true ∧ ¬ BanL b1 := by
        intro n; induction n with
        | zero => intro a ha w; cases w; rw [hcL_d_a] at ha; simp at ha
        | succ m ih =>
          intro a ha w; cases w with
          | @step _ q _ _ e rest =>
            cases hq : cL.a q
            · have hcb := cL.closed a q ha (Or.inr e)
              exact ⟨q, by simp [Prepub.mid, hq, hcb], e.2.2⟩
            · exact ih q hq rest
      obtain ⟨b1, hmb, hnbL⟩ := cross lL g.v₀ hcL_v0_a hwL
      have hb_v0 : b1 ≠ g.v₀ := fun q => by rw [q] at hmb; rw [hcL_v0_nmid] at hmb; simp at hmb
      have hb_d : b1 ≠ d := fun q => by rw [q] at hmb; simp [Prepub.mid, hcL_d_b] at hmb
      exact ⟨b1, hmb, hnbL, hb_v0, hb_d⟩
    obtain ⟨b1, hb1_mid, hb1_SL⟩ := hex_b1
    have hex_b2 : ∃ b2 : V, mid G'_L cL b2 = true ∧ S_L b2 ∧ ∀ z, mid G'_L cL z = true → S_L z → z = b1 ∨ z = b2 := by
      by_cases h2 : ∃ z, z ≠ b1 ∧ mid G'_L cL z = true ∧ S_L z
      · obtain ⟨b2, hb2_ne, hb2_mid, hb2_SL⟩ := h2
        refine ⟨b2, hb2_mid, hb2_SL, fun z hmz hSz => ?_⟩
        apply Classical.byContradiction; intro hnot
        have hzb1 : z ≠ b1 := fun q => hnot (Or.inl q)
        have hzb2 : z ≠ b2 := fun q => hnot (Or.inr q)
        have hge3 : 3 ≤ total G'_L.verts (fun v => if mid G'_L cL v = true ∧ S_L v then 1 else 0) := by
          have h1 : total G'_L.verts (fun v => (if v = b1 then 1 else 0) + (if v = b2 then 1 else 0) + (if v = z then 1 else 0)) ≤
              total G'_L.verts (fun v => if mid G'_L cL v = true ∧ S_L v then 1 else 0) := by
            apply total_le_total; intro v _
            by_cases h1 : v = b1
            · subst v; simp [hb2_ne.symm, hzb1.symm, hb1_mid, hb1_SL]
            by_cases h2 : v = b2
            · subst v; simp [h1, hzb2.symm, hb2_mid, hb2_SL]
            by_cases h3 : v = z
            · subst v; simp [h1, h2, hmz, hSz]
            · simp [h1, h2, h3]
          rw [total_add, total_add, total_ite_eq G'_L.nodup (G'_L.complete b1),
              total_ite_eq G'_L.nodup (G'_L.complete b2), total_ite_eq G'_L.nodup (G'_L.complete z)] at h1; exact h1
        omega
      · exact ⟨b1, hb1_mid, hb1_SL, fun z hmz hSz => Or.inl (Classical.byContradiction fun hne => h2 ⟨z, hne, hmz, hSz⟩)⟩
    obtain ⟨b2, hb2_mid, hb2_SL, hmidL_cov⟩ := hex_b2
    have hb2_cL_false : cL.a b2 = false := by
      cases h : cL.a b2
      · rfl
      · simp [Prepub.mid, h] at hb2_mid
    have hb1_Lcore := hSL_sub_Lcore b1 hb1_SL
    have hb2_Lcore := hSL_sub_Lcore b2 hb2_SL
    have hb1_Sext : S_ext b1 := ⟨hb1_Lcore.1.1, fun q => by have h := hb1_Lcore.1.2; rw [q, hc_r_a] at h; exact absurd h (by decide), hb1_SL.2.1⟩
    have hb1_nw : ∀ t : Fin 3, b1 ≠ g.w t := fun t q => by
      have h := (hR_w t).2.1; rw [← q, hb1_Lcore.1.2] at h; exact absurd h (by decide)
    obtain ⟨m, fm, hin_r, hv0_2, hd_1, hb1_0, _, hw0⟩ := hX2_flow b1 hb1_Sext hb1_SL.2.2 hb1_nw
    let F2 : V → Prop := fun z => g.Ban z ∨ z = g.u 0 ∨ z = d ∨ z = b1
    let X2 : Board V := fun z => if F2 z then 0 else if z = x0 then 5 else if z = x1 ∨ z = x2 then 3 else 1
    let IL (z : V) : Prop := S_L z ∧ cL.a z = false ∧ z ≠ b1 ∧ z ≠ b2
    let Bot (z : V) : Prop := IL z ∨ z = d ∨ Rcore z
    let Ltop (z : V) : Prop := S_L z ∧ cL.a z = true
    have hfc_Bot := flow_cut_strong (G := G) (C := X2) (m := m) Bot (fun z hz => fm.bal z (by
      rcases hz with hI | rfl | hRc
      · exact fun q => by have h := (hSL_sub_Lcore z hI.1).1.2; rw [q, hc_r_a] at h; exact absurd h (by decide)
      · exact hd_S.2.1
      · exact hRc.2.1))
    have hBot_pair0 : total G.verts (fun z => if Bot z then X2 z / 2 else 0) = 0 :=
      total_zero_of_all_zero fun z _ => by
        by_cases hz : Bot z
        · have hnotQ : ¬ (∃ t : Fin 3, g.Q t z) := by
            rcases hz with hI | rfl | hRc
            · exact (hSL_sub_Lcore z hI.1).2.2
            · exact fun h => hd_nBM (Or.inr (Or.inr h))
            · exact hRc.2.2
          have h0 : z ≠ x0 := fun q => hnotQ ⟨0, q ▸ g.Q_mem_grp 0 hx0⟩
          have h1 : z ≠ x1 := fun q => hnotQ ⟨1, q ▸ g.Q_mem_grp 1 hx1⟩
          have h2 : z ≠ x2 := fun q => hnotQ ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩
          by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
        · simp [hz]
    have hBot_zero : outOf G m d ≤ total G.verts (fun z => if Bot z ∧ X2 z = 0 then outOf G m z else 0) := by
      have h1 := le_total_of_mem (f := fun z => if Bot z ∧ X2 z = 0 then outOf G m z else 0) (G.complete d)
      have hX0 : X2 d = 0 := by simp [X2, F2]
      rw [if_pos ⟨Or.inr (Or.inl rfl), hX0⟩] at h1; exact h1
    have hb2_not_Bot : ¬ Bot b2 := by
      rintro (hI | h2 | hRc)
      · exact hI.2.2.2 rfl
      · exact hb2_SL.2.2 h2
      · have h := hRc.1.2.1; rw [hb2_Lcore.1.2] at h; exact absurd h (by decide)
    have hb2_ne_r : b2 ≠ r := fun q => by have h := hb2_Lcore.1.2; rw [q, hc_r_a] at h; exact absurd h (by decide)
    have hBot_out : into G m r + arcSum G m Bot (fun z => z = b2) ≤ cutOut G m (fun z => Bot z ∧ 0 < outOf G m z) := by
      have hcov_r : ∀ u, 0 < m u r → Bot u ∧ 0 < outOf G m u := fun u hpos => by
        have hadj := fm.adj u r hpos
        have hur : u ≠ r := fun q => G.irrefl r (q ▸ hadj)
        by_cases hud : u = d
        · exact ⟨Or.inr (Or.inl hud), Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
        have hunQ : ¬ (∃ t : Fin 3, g.Q t u) := fun ⟨t, ht⟩ => g.Q_no_r t u ht hadj
        have hunDel : ¬ Del_sub u := fun hd => hunQ (hDel_in_Q u hd)
        have huca : c.a u = false := by
          cases ha : c.a u
          · rfl
          · exact (hLR_no_edge u r ⟨hunDel, ha⟩ hR_r hadj).elim
        exact ⟨Or.inr (Or.inr ⟨⟨hunDel, huca, hud⟩, hur, hunQ⟩), Nat.lt_of_lt_of_le hpos (le_out m u r)⟩
      rw [← arcSum_eq_in_of_cov (G := G) (m := m) (P := fun z => Bot z ∧ 0 < outOf G m z) r hcov_r,
          ← arcSum_filter_act_left Bot,
          arcSum_disj_right (fun v ⟨h1, h2⟩ => hb2_ne_r (h2.symm.trans h1))]
      exact arcSum_mono (fun _ h => h) (fun v hv => by
        rcases hv with hvr | hvb2
        · rintro ⟨hB | hB | hB, _⟩
          · have h := (hSL_sub_Lcore v hB.1).1.2; rw [hvr, hc_r_a] at h; exact absurd h (by decide)
          · exact hd_S.2.1 (hB.symm.trans hvr)
          · exact hB.2.1 hvr
        · exact fun q => hb2_not_Bot (hvb2 ▸ q.1))
    have hBot_in : cutIn G m (fun z => Bot z ∧ 0 < outOf G m z) ≤ arcSum G m (fun z => z = b2) Bot := by
      unfold cutIn arcSum
      apply total_le_total; intro u _
      by_cases hu : u = b2
      · subst u; simp only [if_pos (fun q : Bot b2 ∧ _ => hb2_not_Bot q.1)]
        apply total_le_total; intro v _
        by_cases hv : Bot v ∧ 0 < outOf G m v
        · simp only [if_pos hv, if_pos hv.1]; exact Nat.le_refl _
        · simp [hv]
      · simp only [if_neg hu]
        by_cases hnB : ¬ (Bot u ∧ 0 < outOf G m u)
        · simp only [if_pos hnB]
          have hz : total G.verts (fun v => if Bot v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
            total_zero_of_all_zero fun v _ => by
              by_cases hv : Bot v ∧ 0 < outOf G m v
              · simp only [if_pos hv]
                apply Nat.eq_zero_of_not_pos; intro hpos
                have hadj := fm.adj u v hpos
                by_cases hur : u = r
                · subst u; have := fm.stop v; omega
                by_cases hub1 : u = b1
                · subst u; have := le_out (G := G) m b1 v; omega
                rcases hv.1 with hvI | hvd | hvRc
                · rcases hLcore_nbr v u (hSL_sub_Lcore v hvI.1) (G.symm hadj) with huLc | huv0 | hud
                  · have huSL := hLcore_to_SL u huLc
                    cases hucL : cL.a u
                    · exact hnB ⟨Or.inl ⟨huSL, hucL, hub1, hu⟩, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                    · have hcb := cL.closed u v hucL (Or.inr ⟨hadj, huSL.1, hvI.1.1⟩)
                      have hmv : mid G'_L cL v = true := by simp [Prepub.mid, hvI.2.1, hcb]
                      rcases hmidL_cov v hmv hvI.1 with rfl | rfl
                      · exact hvI.2.2.1 rfl
                      · exact hvI.2.2.2 rfl
                  · have hcb := cL.closed g.v₀ v hcL_v0_a (Or.inr ⟨huv0 ▸ hadj, hv0_notBanL, hvI.1.1⟩)
                    have hmv : mid G'_L cL v = true := by simp [Prepub.mid, hvI.2.1, hcb]
                    rcases hmidL_cov v hmv hvI.1 with rfl | rfl
                    · exact hvI.2.2.1 rfl
                    · exact hvI.2.2.2 rfl
                  · exact hnB ⟨Or.inr (Or.inl hud), Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                · subst v
                  have hunQ : ¬ (∃ t : Fin 3, g.Q t u) := fun ⟨t, ht⟩ => by
                    rcases g.Q_nbr t ht hadj with hdQ | hdv0 | hdw'
                    · exact hd_nBM (Or.inr (Or.inr ⟨t, hdQ⟩))
                    · exact hd_S.2.2 hdv0
                    · exact hd_nb (Or.inr (Or.inr ⟨t, hdw'⟩))
                  have hunDel : ¬ Del_sub u := fun hd => hunQ (hDel_in_Q u hd)
                  have hud : u ≠ d := fun q => G.irrefl d (q ▸ hadj)
                  cases hca : c.a u
                  · exact hnB ⟨Or.inr (Or.inr ⟨⟨hunDel, hca, hud⟩, hur, hunQ⟩), Nat.lt_of_lt_of_le hpos (le_out m u d)⟩
                  · by_cases huv0 : u = g.v₀
                    · subst u; have hcb := cL.closed g.v₀ d hcL_v0_a (Or.inr ⟨hadj, hv0_notBanL, hd_notBanL⟩)
                      rw [hcb] at hcL_d_b; simp at hcL_d_b
                    · have huSL := hLcore_to_SL u ⟨⟨hunDel, hca⟩, huv0, hunQ⟩
                      cases hucL : cL.a u
                      · exact hnB ⟨Or.inl ⟨huSL, hucL, hub1, hu⟩, Nat.lt_of_lt_of_le hpos (le_out m u d)⟩
                      · have hcb := cL.closed u d hucL (Or.inr ⟨hadj, huSL.1, hd_notBanL⟩)
                        rw [hcb] at hcL_d_b; simp at hcL_d_b
                · rcases hRcore_nbr v u hvRc (G.symm hadj) with huRc | h1 | h2 | ⟨t, hvw, _⟩
                  · exact hnB ⟨Or.inr (Or.inr huRc), Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · exact hur h1
                  · exact hnB ⟨Or.inr (Or.inl h2), Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                  · rw [hvw] at hv; have := hw0 t; omega
              · simp [hv]
          omega
        · simp [hnB]
    have hfc_Lt := flow_cut_strong (G := G) (C := X2) (m := m) Ltop
      (fun z hz => fm.bal z (fun q => by have h := (hSL_sub_Lcore z hz.1).1.2; rw [q, hc_r_a] at h; exact absurd h (by decide)))
    have hLt_pair0 : total G.verts (fun z => if Ltop z then X2 z / 2 else 0) = 0 :=
      total_zero_of_all_zero fun z _ => by
        by_cases hz : Ltop z
        · have hnotQ := (hSL_sub_Lcore z hz.1).2.2
          have h0 : z ≠ x0 := fun q => hnotQ ⟨0, q ▸ g.Q_mem_grp 0 hx0⟩
          have h1 : z ≠ x1 := fun q => hnotQ ⟨1, q ▸ g.Q_mem_grp 1 hx1⟩
          have h2 : z ≠ x2 := fun q => hnotQ ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩
          by_cases hF : F2 z <;> simp [X2, hz, h0, h1, h2, hF]
        · simp [hz]
    have hLt_out : arcSum G m Ltop (fun z => z = b2) ≤ cutOut G m (fun z => Ltop z ∧ 0 < outOf G m z) := by
      rw [← arcSum_filter_act_left Ltop]
      exact arcSum_mono (fun _ h => h) (fun v hv => by rw [hv]; exact fun q => by have h := q.1.2; rw [hb2_cL_false] at h; exact absurd h (by decide))
    have hLt_in : cutIn G m (fun z => Ltop z ∧ 0 < outOf G m z) ≤
        arcSum G m (fun z => z = g.v₀) Ltop + arcSum G m (fun z => z = b2) Ltop := by
      rw [arcSum_disj_left (fun u ⟨h1, h2⟩ => hb2_SL.2.1 (h2.symm.trans h1))]
      unfold cutIn arcSum
      apply total_le_total; intro u _
      by_cases hu : u = g.v₀ ∨ u = b2
      · have hnL : ¬ (Ltop u ∧ 0 < outOf G m u) := fun q =>
          hu.elim q.1.1.2.1 (fun h => by have h' := q.1.2; rw [h, hb2_cL_false] at h'; exact absurd h' (by decide))
        simp only [if_pos hu, if_pos hnL]
        apply total_le_total; intro v _
        by_cases hv : Ltop v ∧ 0 < outOf G m v
        · simp only [if_pos hv, if_pos hv.1]; exact Nat.le_refl _
        · simp [hv]
      · simp only [if_neg hu]
        by_cases hnL : ¬ (Ltop u ∧ 0 < outOf G m u)
        · simp only [if_pos hnL]
          have hz : total G.verts (fun v => if Ltop v ∧ 0 < outOf G m v then m u v else 0) = 0 :=
            total_zero_of_all_zero fun v _ => by
              by_cases hv : Ltop v ∧ 0 < outOf G m v
              · simp only [if_pos hv]
                apply Nat.eq_zero_of_not_pos; intro hpos
                have hadj := fm.adj u v hpos
                by_cases hub1 : u = b1
                · subst u; have := le_out (G := G) m b1 v; omega
                rcases hLcore_nbr v u (hSL_sub_Lcore v hv.1.1) (G.symm hadj) with huLc | h1 | hud
                · have huSL := hLcore_to_SL u huLc
                  cases hucL : cL.a u
                  · have hcb := cL.closed v u hv.1.2 (Or.inr ⟨G.symm hadj, hv.1.1.1, huSL.1⟩)
                    have hmu : mid G'_L cL u = true := by simp [Prepub.mid, hucL, hcb]
                    rcases hmidL_cov u hmu huSL with rfl | rfl
                    · exact hub1 rfl
                    · exact hu (Or.inr rfl)
                  · exact hnL ⟨⟨huSL, hucL⟩, Nat.lt_of_lt_of_le hpos (le_out m u v)⟩
                · exact hu (Or.inl h1)
                · subst u; have hcb := cL.closed v d hv.1.2 (Or.inr ⟨G.symm hadj, hv.1.1.1, hd_notBanL⟩)
                  rw [hcb] at hcL_d_b; simp at hcL_d_b
              · simp [hv]
          omega
        · simp [hnL]
    have hdisj_BL : ∀ v, ¬ (Bot v ∧ Ltop v) := fun v ⟨hB, hL⟩ => by
      rcases hB with hI | hvd | hRc
      · have h := hI.2.1; rw [hL.2] at h; exact absurd h (by decide)
      · exact hL.1.2.2 hvd
      · have h := hRc.1.2.1; rw [(hSL_sub_Lcore v hL.1).1.2] at h; exact absurd h (by decide)
    have hdisj_BL_v0 : ∀ v, ¬ ((Bot v ∨ Ltop v) ∧ v = g.v₀) := fun v ⟨h1, hv0⟩ => by
      rcases h1 with (hI | h2 | hRc) | hL
      · exact hI.1.2.1 hv0
      · exact hd_S.2.2 (h2.symm.trans hv0)
      · have h := hRc.1.2.1; rw [hv0, hc_v0_a] at h; exact absurd h (by decide)
      · exact hL.1.2.1 hv0
    have hb2_in_le : into G m b2 ≤ arcSum G m Bot (fun z => z = b2) + arcSum G m Ltop (fun z => z = b2) +
        arcSum G m (fun z => z = g.v₀) (fun z => z = b2) := by
      have hcov : ∀ u, 0 < m u b2 → (Bot u ∨ Ltop u) ∨ u = g.v₀ := fun u hpos => by
        have hadj := fm.adj u b2 hpos
        have hub1 : u ≠ b1 := fun q => by subst u; have := le_out (G := G) m b1 b2; omega
        have hub2 : u ≠ b2 := fun q => G.irrefl b2 (q ▸ hadj)
        rcases hLcore_nbr b2 u hb2_Lcore (G.symm hadj) with huLc | rfl | rfl
        · have huSL := hLcore_to_SL u huLc
          cases hucL : cL.a u
          · exact Or.inl (Or.inl (Or.inl ⟨huSL, hucL, hub1, hub2⟩))
          · exact Or.inl (Or.inr ⟨huSL, hucL⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      rw [← arcSum_eq_in_of_cov (G := G) (m := m) b2 hcov,
          ← arcSum_disj_left hdisj_BL_v0, ← arcSum_disj_left hdisj_BL]
      exact Nat.le_refl _
    have hb2_out_ge : arcSum G m (fun z => z = b2) Bot + arcSum G m (fun z => z = b2) Ltop ≤ outOf G m b2 := by
      rw [arcSum_disj_right hdisj_BL]; exact arcSum_le_out b2 _
    have hv0_split : arcSum G m (fun z => z = g.v₀) Ltop + arcSum G m (fun z => z = g.v₀) (fun z => z = b2) ≤ outOf G m g.v₀ := by
      rw [arcSum_disj_right (fun v ⟨h1, h2⟩ => by have h := h1.2; rw [h2, hb2_cL_false] at h; exact absurd h (by decide))]
      exact arcSum_le_out g.v₀ _
    have hX2_b2 : X2 b2 ≤ 1 := by
      have h0 : b2 ≠ x0 := fun q => hb2_Lcore.2.2 ⟨0, q ▸ g.Q_mem_grp 0 hx0⟩
      have h1 : b2 ≠ x1 := fun q => hb2_Lcore.2.2 ⟨1, q ▸ g.Q_mem_grp 1 hx1⟩
      have h2 : b2 ≠ x2 := fun q => hb2_Lcore.2.2 ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩
      by_cases hF : F2 b2 <;> simp [X2, h0, h1, h2, hF]
    have hbal_b2 : 2 * outOf G m b2 ≤ X2 b2 + into G m b2 := fm.bal b2 hb2_ne_r
    omega
  -- Step 6: Combine `5` pairs into `g.v₀` (`1+5=6`) -> `hdel_L` (`3` at `d`, `1+3=4`) -> `hdel_R` (`2` at `r`) -> contradicts `hfail2`!
  obtain ⟨x0', hx0', hsp0⟩ := g.grp_split 0 x0 hx0
  obtain ⟨x1', hx1', hsp1⟩ := g.grp_split 1 x1 hx1
  have h5_to_v0 : Delivers G (addBoard (addBoard (addBoard (addBoard (single x0 2) (single x0' 2))
      (addBoard (single x1 2) (single x1' 2))) (single x2 2)) (single g.v₀ 1)) g.v₀ 6 :=
    plus (plus (plus (plus (parcel (g.grp_spec 0 x0 hx0).2.2.2.2 1) (parcel (g.grp_spec 0 x0' hx0').2.2.2.2 1))
      (plus (parcel (g.grp_spec 1 x1 hx1).2.2.2.2 1) (parcel (g.grp_spec 1 x1' hx1').2.2.2.2 1)))
      (parcel (g.grp_spec 2 x2 hx2).2.2.2.2 1)) (self (H := G) (t := g.v₀) 1)
  let B_SL : Board V := fun v => if S_L v then 1 else 0
  let B_SR : Board V := fun v => if S_R v then 1 else 0
  let B_d : Board V := single d 1
  let B_5v0 : Board V := addBoard (addBoard (addBoard (addBoard (single x0 2) (single x0' 2))
    (addBoard (single x1 2) (single x1' 2))) (single x2 2)) (single g.v₀ 1)
  have hdisj_SL_SR : ∀ v, ¬ (S_L v ∧ S_R v) := fun v ⟨hL, hR⟩ => by
    have h1 := (hSL_sub_Lcore v hL).1.2; have h2 := (hSR_sub_Rcore v hR).1.1.2.1; rw [h1] at h2; simp at h2
  have hAll_le_B : leBoard (addBoard (addBoard (addBoard B_5v0 B_SL) B_d) B_SR) B := fun v => by
    have hs0 := hsp0 v; have hs1 := hsp1 v
    dsimp only [B_5v0, B_SL, B_d, B_SR, addBoard, single] at hs0 hs1 ⊢
    by_cases h0 : g.grp 0 v
    · have h1 : ¬ g.grp 1 v := fun q => absurd (g.grp_disj 0 1 v h0 q) (by decide)
      have hvx1 : v ≠ x1 := fun q => h1 (q ▸ hx1)
      have hvx1' : v ≠ x1' := fun q => h1 (q ▸ hx1')
      have hvx2 : v ≠ x2 := fun q => absurd (g.grp_disj 0 2 v h0 (q ▸ hx2)) (by decide)
      have hv0 : v ≠ g.v₀ := fun q => g.grp_notBan 0 h0 (Or.inr (Or.inl q))
      have hvd : v ≠ d := fun q => hd_nBM (Or.inr (Or.inr ⟨0, q ▸ g.Q_mem_grp 0 h0⟩))
      have hnSL : ¬ S_L v := fun q => q.1 (Or.inr (Or.inr ⟨0, g.Q_mem_grp 0 h0⟩))
      have hnSR : ¬ S_R v := fun q => q.1 (Or.inr (Or.inr (Or.inr ⟨0, g.Q_mem_grp 0 h0⟩)))
      rw [if_pos h0] at hs0
      simp only [if_neg hvx1, if_neg hvx1', if_neg hvx2, if_neg hv0, if_neg hnSL, if_neg hvd, if_neg hnSR]
      by_cases a : v = x0 <;> by_cases b : v = x0' <;> simp [a, b] at hs0 ⊢ <;> omega
    by_cases h1 : g.grp 1 v
    · have hvx0 : v ≠ x0 := fun q => h0 (q ▸ hx0)
      have hvx0' : v ≠ x0' := fun q => h0 (q ▸ hx0')
      have hvx2 : v ≠ x2 := fun q => absurd (g.grp_disj 1 2 v h1 (q ▸ hx2)) (by decide)
      have hv0 : v ≠ g.v₀ := fun q => g.grp_notBan 1 h1 (Or.inr (Or.inl q))
      have hvd : v ≠ d := fun q => hd_nBM (Or.inr (Or.inr ⟨1, q ▸ g.Q_mem_grp 1 h1⟩))
      have hnSL : ¬ S_L v := fun q => q.1 (Or.inr (Or.inr ⟨1, g.Q_mem_grp 1 h1⟩))
      have hnSR : ¬ S_R v := fun q => q.1 (Or.inr (Or.inr (Or.inr ⟨1, g.Q_mem_grp 1 h1⟩)))
      rw [if_pos h1] at hs1
      simp only [if_neg hvx0, if_neg hvx0', if_neg hvx2, if_neg hv0, if_neg hnSL, if_neg hvd, if_neg hnSR]
      by_cases a : v = x1 <;> by_cases b : v = x1' <;> simp [a, b] at hs1 ⊢ <;> omega
    · have hvx0 : v ≠ x0 := fun q => h0 (q ▸ hx0)
      have hvx0' : v ≠ x0' := fun q => h0 (q ▸ hx0')
      have hvx1 : v ≠ x1 := fun q => h1 (q ▸ hx1)
      have hvx1' : v ≠ x1' := fun q => h1 (q ▸ hx1')
      simp only [if_neg hvx0, if_neg hvx0', if_neg hvx1, if_neg hvx1', Nat.zero_add]
      by_cases hvx2 : v = x2
      · subst v
        have hv0 : x2 ≠ g.v₀ := fun q => g.grp_notBan 2 hx2 (Or.inr (Or.inl q))
        have hvd : x2 ≠ d := fun q => hd_nBM (Or.inr (Or.inr ⟨2, q ▸ g.Q_mem_grp 2 hx2⟩))
        have hnSL : ¬ S_L x2 := fun q => q.1 (Or.inr (Or.inr ⟨2, g.Q_mem_grp 2 hx2⟩))
        have hnSR : ¬ S_R x2 := fun q => q.1 (Or.inr (Or.inr (Or.inr ⟨2, g.Q_mem_grp 2 hx2⟩)))
        have := (g.grp_spec 2 x2 hx2).2.1
        simp [hv0, hvd, hnSL, hnSR]; omega
      by_cases hv0 : v = g.v₀
      · subst v
        have hnSL : ¬ S_L g.v₀ := fun q => q.2.1 rfl
        have hnSR : ¬ S_R g.v₀ := fun q => q.1 (Or.inr (Or.inl hc_v0_a))
        have := g.v0_spec.2
        simp [hvx2, hd_S.2.2.symm, hnSL, hnSR]; omega
      by_cases hvd : v = d
      · subst v
        have hnSL : ¬ S_L d := fun q => q.2.2 rfl
        have hnSR : ¬ S_R d := fun q => q.2.1 rfl
        have hodd := g.notBan_odd hd_nb
        simp [hvx2, hv0, hnSL, hnSR]; omega
      simp only [if_neg hvx2, if_neg hv0, if_neg hvd, Nat.zero_add, Nat.add_zero]
      by_cases hSLv : S_L v
      · have hnSR : ¬ S_R v := fun q => hdisj_SL_SR v ⟨hSLv, q⟩
        have hLc := hSL_sub_Lcore v hSLv
        have hnb : ¬ g.Ban v := by
          rintro (hvr | hvv0 | ⟨t, hvw⟩)
          · have h := hLc.1.2; rw [hvr, hc_r_a] at h; exact absurd h (by decide)
          · exact hSLv.2.1 hvv0
          · have hwR := (hR_w t).2.1; rw [← hvw, hLc.1.2] at hwR; exact absurd hwR (by decide)
        have hodd := g.notBan_odd hnb
        simp [hSLv, hnSR]; omega
      by_cases hSRv : S_R v
      · have hnb : ¬ g.Ban v := by
          rintro (rfl | rfl | ⟨t, rfl⟩)
          · exact hSRv.2.2 rfl
          · exact hSRv.1 (Or.inr (Or.inl hc_v0_a))
          · exact (hSR_sub_Rcore (g.w t) hSRv).2 t rfl
        have hodd := g.notBan_odd hnb
        simp [hSLv, hSRv]; omega
      · simp [hSLv, hSRv]
  obtain ⟨E1, hr1, hE1⟩ := h5_to_v0
  have hr_step1 := reach_add_right G B_SR (reach_add_right G B_d (reach_add_right G B_SL hr1))
  have hdel_L_G : Delivers G (fun v => if v = g.v₀ then 6 else if S_L v then 1 else 0) d 3 := by
    obtain ⟨E, hre, hE⟩ := hdel_L; exact ⟨E, reach_sub (H := G'_L) (K := G) (fun _ _ h => h.1) hre, hE⟩
  have hle_L : leBoard (fun v => if v = g.v₀ then 6 else if S_L v then 1 else 0) (addBoard E1 B_SL) := fun v => by
    dsimp only [B_SL, addBoard]
    by_cases hv0 : v = g.v₀
    · subst v; simp; omega
    · by_cases hSLv : S_L v <;> simp [hv0, hSLv]
  obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle_L hdel_L_G
  have hr_step2 := reach_add_right G B_SR (reach_add_right G B_d hr2)
  have hdel_R_G : Delivers G (fun v => if v = d then 4 else if S_R v then 1 else 0) r 2 := by
    obtain ⟨E, hre, hE⟩ := hdel_R; exact ⟨E, reach_sub (H := G'_R) (K := G) (fun _ _ h => h.1) hre, hE⟩
  have hle_R : leBoard (fun v => if v = d then 4 else if S_R v then 1 else 0) (addBoard (addBoard E2 B_d) B_SR) := fun v => by
    dsimp only [B_d, B_SR, addBoard, single]
    by_cases hvd : v = d
    · subst v; simp; omega
    · by_cases hSRv : S_R v <;> simp [hvd, hSRv]
  obtain ⟨E3, hr3, hE3⟩ := delivers_mono G hle_R hdel_R_G
  exact hfail2 (delivers_mono G hAll_le_B ⟨E3, reach_trans (reach_trans hr_step1 hr_step2) hr3, hE3⟩)

end S2F6Geom

/-! ## 4. Universal Fill-Free Prism Closure and `s ≥ 2` Cheap / Small-Fill Closures -/

/-- **Universal fill-free prism closure (`fill_free_prism_wins`):**
    On ANY finite 2-connected graph `G` with `ecc(r) ≤ 3`, EVERY fill-free donor `B`
    (`∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1`) solves `(Cart G K2Graph) (two A B) (r, 0)`
    against EVERY receiver `A` with `2 * π(G, r) ≤ |A| + |B|` (all `n, δ, s, f, j, |Void|`)! -/
theorem fill_free_prism_wins (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (hff : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  classical
  apply Classical.byContradiction; intro bad
  have ⟨hpn, _, _, _⟩ := fill_free_forces_s2_f6 c d k big hff bad
  have up : HasRootedUpper G r 1 G.order := hpn ▸ (piRooted_spec G c r 1).1
  have hfail2 : ¬ Delivers G B r 2 := fun h => bad (by
    obtain ⟨E, hr, hE⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r) (by rwa [two_one])
    exact ⟨E, hr, hE⟩)
  obtain ⟨g⟩ := fill_free_s2_f6_geom c d k big hff bad
  by_cases hM : ∃ z, G.adj z r ∧ ¬ g.Ban z ∧ ∃ l, WalkLen g.H_noE g.v₀ z l
  · exact g.case2 up hfail2 hM
  · exact g.case1 up hfail2 hM

/-- **Universal `s ≥ 2, f + j + s ≤ 8` prism closure (`surplus_two_cheap_wins`):**
    On ANY 2-connected ecc-3 graph `G`, EVERY board `(A, B)` (NOT assumed fill-free!) with
    `2 * p ≤ |A| + |B|`, donor surplus `s = o(B) + f(B) - p ≥ 2`, and `f(B) + j(A) + s ≤ 8`
    solves `(Cart G K2Graph) (two A B) (r, 0)`! -/
theorem surplus_two_cheap_wins (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (hs2 : piRooted G c r 1 + 2 ≤ oddCount G B + pairSum G B)
    (hsmall : pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ≤ 8) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  classical
  apply Classical.byContradiction; intro bad
  let p := piRooted G c r 1
  have hord := piRooted_ge_order G c r
  have hfail2 : ¬ Delivers G B r 2 := fun h => bad (by
    obtain ⟨E, hr, hE⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r) (by rwa [two_one])
    exact ⟨E, hr, hE⟩)
  have hff_B : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1 := by
    intro x y hx2 hadj
    apply Classical.byContradiction; intro hnot_odd
    have hstep : Step G B (hop B x y) := hop_step hadj hx2
    have hne : x ≠ y := fun q => G.irrefl x (q ▸ hadj)
    have hpf_lt : pairSum G (hop B x y) + 1 = pairSum G B := by
      unfold pairSum
      have h1 : total G.verts (fun v => hop B x y v / 2) + 1 =
          total G.verts (fun v => hop B x y v / 2 + if v = x then 1 else 0) := by
        rw [total_add, total_ite_eq G.nodup (G.complete x)]
      rw [h1]; refine total_congr fun v _ => ?_
      by_cases h1 : v = x
      · subst v; simp [hop]; omega
      by_cases h2 : v = y
      · subst v; simp [hop, h1]; omega
      · simp [hop, h1, h2]
    have hodd_inc : oddCount G (hop B x y) = oddCount G B + 1 := by
      unfold oddCount
      rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
      have h1 : total G.verts (fun v => if B v % 2 = 1 then 1 else 0) + 1 =
          total G.verts (fun v => (if B v % 2 = 1 then 1 else 0) + if v = y then 1 else 0) := by
        rw [total_add, total_ite_eq G.nodup (G.complete y)]
      rw [h1]; refine total_congr fun v _ => ?_
      by_cases h1 : v = x
      · subst v
        by_cases ho : B x % 2 = 1
        · have hsub : (B x - 2) % 2 = 1 := by omega
          simp [hop, hne, ho, hsub]
        · have hsub : (B x - 2) % 2 ≠ 1 := by omega
          simp [hop, hne, ho, hsub]
      by_cases h2 : v = y
      · subst v
        have hBy_ev : B y % 2 = 0 := by omega
        have hBy_inc : (B y + 1) % 2 = 1 := by omega
        simp [hop, h1, hBy_ev, hBy_inc]
      · simp [hop, h1, h2]
    obtain ⟨E', k', hre', hpf', hodd', hff'⟩ := fill (G := G) (hop B x y)
    have hfail2_E' : ¬ Delivers G E' r 2 := fun ⟨D, hrD, hD⟩ =>
      hfail2 ⟨D, reach_trans (.tail (.refl _) hstep) (reach_trans hre' hrD), hD⟩
    have hceil_E' : p + 2 ≤ ceilHalfMass G E' := by
      have heq : ceilHalfMass G E' = oddCount G E' + pairSum G E' := by
        unfold ceilHalfMass oddCount pairSum
        rw [filter_len_eq_total_prop, ← total_add]
        exact total_congr fun v _ => by by_cases h : E' v % 2 = 1 <;> simp [h] <;> omega
      omega
    have hno8_E' := no_cheap_surplus_two c d k ⟨hfail2_E', (odd2PP_threshold_iff G p E').mpr (by omega)⟩
      (by unfold halfDeficit; omega)
    have hE'r : E' r = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      exact hno8_E' (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
        (by rw [mass_single]; omega) (self (H := G) (t := r) 1)
    obtain ⟨_, _, _, _, _, _, _, _, hle2e'⟩ := fill_free_structure d k hE'r hff' hno8_E'
    have heo' := evenCount_add_oddCount G E'
    have hE'r_ev : 1 ≤ evenCount G E' := by
      unfold evenCount
      have h := le_total_of_mem (f := fun v => if E' v % 2 = 0 then 1 else 0) (G.complete r)
      rw [if_pos (by omega)] at h; exact h
    omega
  exact bad (fill_free_prism_wins c d k big hff_B)

/-- **Universal `s ≥ 2` small-fill closure (`surplus_two_small_fill_wins`):**
    On ANY 2-connected ecc-3 graph `G`, if a donor `B` with surplus `s ≥ 2` reaches a fill-free
    board `E` via `k = f(B) - f(E) ≤ δ + 1` fill moves (`p - n + 1`) and `E` has no win of cost `≤ 9`
    (which holds AUTOMATICALLY whenever `f(E) + s ≥ 9`, i.e., for ALL `s ≥ 3`, ALL `s = 2 ∧ δ ≥ 1`,
    and ALL `s = 2 ∧ f(E) ≥ 7`), then **`(Cart G K2Graph) (two A B)` solves `(r, 0)`** via
    `Covers.wins` on `E`! -/
theorem surplus_two_small_fill_wins (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B E : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (hreach : Reach G B E)
    (hsum : oddCount G E + pairSum G E = oddCount G B + pairSum G B)
    (hff : ∀ x y, 2 ≤ E x → G.adj x y → E y % 2 = 1)
    (_hs2 : piRooted G c r 1 + 2 ≤ oddCount G B + pairSum G B)
    (hk_small : pairSum G B ≤ pairSum G E + (piRooted G c r 1 - G.order) + 1)
    (hno9 : ∀ W, leBoard W E → mass G W ≤ 9 → ¬ Solves G W r) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  classical
  apply Classical.byContradiction; intro bad
  let p := piRooted G c r 1
  have up := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have hEr : E r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    exact hno9 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
      (by rw [mass_single]; omega) (self (H := G) (t := r) 1)
  have hno8 : ∀ W, leBoard W E → mass G W ≤ 8 → ¬ Solves G W r := fun W hle hm => hno9 W hle (by omega)
  obtain ⟨L, u_of, w_of, _, hgeom, hload_le2, hsame_u, hcount1, _⟩ :=
    fill_free_structure d k hEr hff hno8
  let load1 (w : V) : Nat := total G.verts (fun x => if 2 ≤ E x ∧ w_of x = w then E x / 2 else 0)
  let GoodW (w : V) : Prop := L.d w = 1 ∧ E w = 0 ∧ load1 w = 2 ∧
    G.verts.any (fun x => decide (2 ≤ E x ∧ E x % 2 = 1 ∧ w_of x = w)) = true
  have hGood_ex : ∀ w, GoodW w → ∃ x, 2 ≤ E x ∧ E x % 2 = 1 ∧ w_of x = w := fun w hw => by
    have h := hw.2.2.2; rw [List.any_eq_true] at h
    rcases h with ⟨x, _, hx⟩; exact ⟨x, of_decide_eq_true hx⟩
  let x_of (w : V) : V := if h : GoodW w then Classical.choose (hGood_ex w h) else w
  have hx_spec : ∀ w, GoodW w → 2 ≤ E (x_of w) ∧ E (x_of w) % 2 = 1 ∧ w_of (x_of w) = w := fun w hw => by
    dsimp only [x_of]; rw [dif_pos hw]; exact Classical.choose_spec (hGood_ex w hw)
  have hno_common : ∀ w₁ w₂ v, GoodW w₁ → GoodW w₂ →
      G.adj (x_of w₁) v → G.adj (x_of w₂) v → w₁ = w₂ := by
    intro w₁ w₂ v hw₁ hw₂ ha1 ha2
    apply Classical.byContradiction; intro hne_w
    let x₁ := x_of w₁; let x₂ := x_of w₂
    obtain ⟨hx1_2, hx1_odd, hwx1⟩ := hx_spec w₁ hw₁
    obtain ⟨hx2_2, hx2_odd, hwx2⟩ := hx_spec w₂ hw₂
    change 2 ≤ E x₁ at hx1_2; change E x₁ % 2 = 1 at hx1_odd; change w_of x₁ = w₁ at hwx1
    change 2 ≤ E x₂ at hx2_2; change E x₂ % 2 = 1 at hx2_odd; change w_of x₂ = w₂ at hwx2
    change G.adj x₁ v at ha1; change G.adj x₂ v at ha2
    have hne_x : x₁ ≠ x₂ := fun q => hne_w (by rw [← hwx1, q, hwx2])
    let u₂ := u_of x₂
    obtain ⟨hx2_3, hxu2, hdu2, hEu2, huw2, hdw2, _⟩ := hgeom x₂ hx2_2
    change G.adj x₂ u₂ at hxu2; change L.d u₂ = 2 at hdu2; change E u₂ = 1 at hEu2; change G.adj u₂ (w_of x₂) at huw2
    rw [hwx2] at huw2 hdw2
    have hwr2 := adj_r_of_d1 hdw2
    have hEv_odd := hff x₁ v hx1_2 ha1
    have hvx1 : v ≠ x₁ := fun q => G.irrefl x₁ (q ▸ ha1)
    have hvx2 : v ≠ x₂ := fun q => G.irrefl x₂ (q ▸ ha2)
    have hload2 : load1 w₂ = 2 := hw₂.2.2.1
    have hx2_le5 : E x₂ ≤ 5 := by
      have hle := le_total_of_mem (f := fun x => if 2 ≤ E x ∧ w_of x = w₂ then E x / 2 else 0) (G.complete x₂)
      have hcond : 2 ≤ E x₂ ∧ w_of x₂ = w₂ := ⟨hx2_2, hwx2⟩
      rw [if_pos hcond] at hle; change E x₂ / 2 ≤ load1 w₂ at hle; omega
    by_cases hvu2 : v = u₂
    · subst v
      let P_w : Board V := fun x => if 2 ≤ E x ∧ w_of x = w₂ then E x / 2 else 0
      obtain ⟨F, hF_le, hF_m⟩ := trim_board G P_w 2 (Nat.le_of_eq hload2.symm)
      let W : Board V := addBoard (addBoard (single x₁ 2) (fun x => 2 * F x)) (single u₂ 1)
      have hFx1_0 : F x₁ = 0 := by
        have hf := hF_le x₁; dsimp only [P_w] at hf; rw [if_neg (fun q => hne_w (hwx1.symm.trans q.2))] at hf; omega
      have hFu2_0 : F u₂ = 0 := by
        have hf := hF_le u₂; dsimp only [P_w] at hf; rw [if_neg (fun q => by have := (hgeom u₂ q.1).1; omega)] at hf; omega
      have hx1u2 : x₁ ≠ u₂ := fun q => by have := (hgeom x₁ hx1_2).1; rw [q] at this; omega
      have hW_le : leBoard W E := fun z => by
        dsimp only [W, addBoard, single]
        by_cases h1 : z = x₁
        · subst z; simp [hFx1_0, hx1u2]; omega
        by_cases h2 : z = u₂
        · subst z; simp [h1, hFu2_0]; omega
        · simp only [if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
          have hf := hF_le z; dsimp only [P_w] at hf; split at hf <;> omega
      have hW_m : mass G W ≤ 9 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single]
        have h2F : mass G (fun x => 2 * F x) = 2 * mass G F := total_const_mul G.verts 2 F; omega
      have hdel2 : Delivers G (fun x => 2 * F x) u₂ (mass G F) := by
        have hsum := delivers_sum_list (G := G) G.verts G.nodup (fun x => single x (2 * F x)) F u₂
          (fun x _ => by
            by_cases hFx : 0 < F x
            · have hf := hF_le x; dsimp only [P_w] at hf
              have hcond : 2 ≤ E x ∧ w_of x = w₂ := by
                by_cases h : 2 ≤ E x ∧ w_of x = w₂
                · exact h
                · rw [if_neg h] at hf; omega
              have hu_eq : u_of x = u₂ := hsame_u w₂ x x₂ hcond.1 hcond.2 hx2_2 hwx2
              exact parcel (hu_eq ▸ (hgeom x hcond.1).2.1) (F x)
            · have hz : F x = 0 := by omega
              rw [hz]; exact ⟨single x (2 * 0), .refl _, Nat.zero_le _⟩)
        have heq : (fun z => total G.verts (fun x => single x (2 * F x) z)) = fun x => 2 * F x := by
          funext z
          have hc : total G.verts (fun x => single x (2 * F x) z) =
              total G.verts (fun x => if x = z then 2 * F z else 0) :=
            total_congr fun x _ => by
              by_cases hxz : x = z
              · subst hxz; simp [single]
              · simp [single, Ne.symm hxz, hxz]
          rw [hc, total_ite_eq G.nodup (G.complete z)]
        rw [heq] at hsum; exact hsum
      have hdel_u2 : Delivers G W u₂ 4 := by
        have h := plus (plus (parcel ha1 1) hdel2) (self (H := G) (t := u₂) 1); rw [hF_m] at h; exact h
      exact hno9 W hW_le hW_m (send (send hdel_u2 huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
    by_cases hx2_5 : E x₂ = 5
    · let W := addBoard (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 5)) (single u₂ 1)
      have hx1u2 : x₁ ≠ u₂ := fun q => by have := (hgeom x₁ hx1_2).1; rw [q] at this; omega
      have hx2u2 : x₂ ≠ u₂ := fun q => by rw [q] at hx2_3; omega
      have hW_le : leBoard W E := fun z => by
        dsimp only [W, addBoard, single]
        by_cases h1 : z = x₁
        · subst z; simp [hvx1.symm, hne_x, hx1u2]; omega
        by_cases h2 : z = v
        · subst z; simp [h1, hvx2, hvu2]; omega
        by_cases h3 : z = x₂
        · subst z; simp [h1, h2, hx2u2]; omega
        by_cases h4 : z = u₂
        · subst z; simp [h1, h2, h3]; omega
        · simp [h1, h2, h3, h4]
      have hW_m : mass G W ≤ 9 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
      have hv_del := plus (parcel ha1 1) (self (H := G) (t := v) 1)
      have hx2_del := plus (send hv_del (G.symm ha2) (k := 1) (by omega)) (self (H := G) (t := x₂) 5)
      have hu2_del := plus (send hx2_del hxu2 (k := 3) (by omega)) (self (H := G) (t := u₂) 1)
      exact hno9 W hW_le hW_m (send (send hu2_del huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
    · have hx2_3v : E x₂ = 3 := by omega
      have hex_y2 : ∃ y₂, y₂ ≠ x₂ ∧ 2 ≤ E y₂ ∧ w_of y₂ = w₂ := by
        apply Classical.byContradiction; intro no
        have heq : load1 w₂ = E x₂ / 2 := by
          unfold load1
          have hc : total G.verts (fun x => if 2 ≤ E x ∧ w_of x = w₂ then E x / 2 else 0) =
              total G.verts (fun x => if x = x₂ then E x₂ / 2 else 0) :=
            total_congr fun x _ => by
              by_cases hx : x = x₂
              · subst x; rw [if_pos ⟨hx2_2, hwx2⟩, if_pos rfl]
              · have hnot : ¬ (2 ≤ E x ∧ w_of x = w₂) := fun q => no ⟨x, hx, q.1, q.2⟩
                rw [if_neg hnot, if_neg hx]
          rw [hc, total_ite_eq G.nodup (G.complete x₂)]
        omega
      obtain ⟨y₂, hy2_ne_x2, hy2_2, hwy2⟩ := hex_y2
      have huy2 : u_of y₂ = u₂ := hsame_u w₂ y₂ x₂ hy2_2 hwy2 hx2_2 hwx2
      have hy2_u2 : G.adj y₂ u₂ := huy2 ▸ (hgeom y₂ hy2_2).2.1
      have hy2_3 : L.d y₂ = 3 := (hgeom y₂ hy2_2).1
      have hy2_ne_x1 : y₂ ≠ x₁ := fun q => hne_w (by rw [← hwx1, ← q, hwy2])
      have hy2_ne_u2 : y₂ ≠ u₂ := fun q => by rw [q] at hy2_3; omega
      have hx1u2 : x₁ ≠ u₂ := fun q => by have := (hgeom x₁ hx1_2).1; rw [q] at this; omega
      have hx2u2 : x₂ ≠ u₂ := fun q => by rw [q] at hx2_3; omega
      by_cases hvy2 : v = y₂
      · subst v
        let W := addBoard (addBoard (addBoard (single x₁ 2) (single y₂ 3)) (single x₂ 2)) (single u₂ 1)
        have hW_le : leBoard W E := fun z => by
          dsimp only [W, addBoard, single]
          by_cases h1 : z = x₁
          · subst z; simp [hy2_ne_x1.symm, hne_x, hx1u2]; omega
          by_cases h2 : z = y₂
          · subst z; simp [h1, hy2_ne_x2, hy2_ne_u2]; omega
          by_cases h3 : z = x₂
          · subst z; simp [h1, h2, hx2u2]; omega
          by_cases h4 : z = u₂
          · subst z; simp [h1, h2, h3]; omega
          · simp [h1, h2, h3, h4]
        have hW_m : mass G W ≤ 9 := by
          dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
        have hy2_del := plus (parcel ha1 1) (self (H := G) (t := y₂) 3)
        have hu2_del := plus (plus (send hy2_del hy2_u2 (k := 2) (by omega)) (parcel hxu2 1)) (self (H := G) (t := u₂) 1)
        exact hno9 W hW_le hW_m (send (send hu2_del huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
      · let W := addBoard (addBoard (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 3)) (single y₂ 2)) (single u₂ 1)
        have hW_le : leBoard W E := fun z => by
          dsimp only [W, addBoard, single]
          by_cases h1 : z = x₁
          · subst z; simp [hvx1.symm, hne_x, hy2_ne_x1.symm, hx1u2]; omega
          by_cases h2 : z = v
          · subst z; simp [h1, hvx2, hvy2, hvu2]; omega
          by_cases h3 : z = x₂
          · subst z; simp [h1, h2, hy2_ne_x2.symm, hx2u2]; omega
          by_cases h4 : z = y₂
          · subst z; simp [h1, h2, h3, hy2_ne_u2]; omega
          by_cases h5 : z = u₂
          · subst z; simp [h1, h2, h3, h4]; omega
          · simp [h1, h2, h3, h4, h5]
        have hW_m : mass G W ≤ 9 := by
          dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single, mass_single]; omega
        have hv_del := plus (parcel ha1 1) (self (H := G) (t := v) 1)
        have hx2_del := plus (send hv_del (G.symm ha2) (k := 1) (by omega)) (self (H := G) (t := x₂) 3)
        have hu2_del := plus (plus (send hx2_del hxu2 (k := 2) (by omega)) (parcel hy2_u2 1)) (self (H := G) (t := u₂) 1)
        exact hno9 W hW_le hW_m (send (send hu2_del huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
  let Q : Board V := fun x => if ∃ w, GoodW w ∧ x_of w = x then 1 else 0
  have hQ_mass : total G.verts (fun w => if GoodW w then 1 else 0) ≤ mass G Q := by
    have h1 : mass G Q = total G.verts (fun x => if ∃ w, GoodW w ∧ x_of w = x then 1 else 0) := rfl
    rw [h1]
    refine count_le_of_inj GoodW (fun x => ∃ w, GoodW w ∧ x_of w = x) x_of (fun w hw => ⟨w, hw, rfl⟩) ?_
    intro w₁ w₂ h1 h2 heq
    have hs1 := hx_spec w₁ h1; have hs2 := hx_spec w₂ h2
    rw [← hs1.2.2, heq, hs2.2.2]
  have hSaves : Saves G (fun _ => 0) E Q := by
    refine ⟨fun x => by dsimp only [Q]; split <;> omega, ?_, ?_, ?_⟩
    · intro x hx
      have ⟨w, hw, hwx⟩ : ∃ w, GoodW w ∧ x_of w = x := by
        dsimp only [Q] at hx; by_cases h : ∃ w, GoodW w ∧ x_of w = x
        · exact h
        · rw [if_neg h] at hx; omega
      have := (hx_spec w hw).1; rw [← hwx]; omega
    · intro x v hx hadj
      have ⟨w, hw, hwx⟩ : ∃ w, GoodW w ∧ x_of w = x := by
        dsimp only [Q] at hx; by_cases h : ∃ w, GoodW w ∧ x_of w = x
        · exact h
        · rw [if_neg h] at hx; omega
      exact hff x v (by have := (hx_spec w hw).1; rw [← hwx]; exact this) hadj
    · intro x y v hx hy hax hay
      have ⟨w₁, hw₁, hwx₁⟩ : ∃ w, GoodW w ∧ x_of w = x := by
        dsimp only [Q] at hx; by_cases h : ∃ w, GoodW w ∧ x_of w = x
        · exact h
        · rw [if_neg h] at hx; omega
      have ⟨w₂, hw₂, hwx₂⟩ : ∃ w, GoodW w ∧ x_of w = y := by
        dsimp only [Q] at hy; by_cases h : ∃ w, GoodW w ∧ x_of w = y
        · exact h
        · rw [if_neg h] at hy; omega
      have heqw : w₁ = w₂ := hno_common w₁ w₂ v hw₁ hw₂ (hwx₁.symm ▸ hax) (hwx₂.symm ▸ hay)
      rw [← hwx₁, ← hwx₂, heqw]
  have heo := evenCount_add_oddCount G E
  have hmassB := mass_eq_two_pairSum_add_odd G B
  have hEr_ev : 1 ≤ evenCount G E := by
    unfold evenCount
    have h := le_total_of_mem (f := fun v => if E v % 2 = 0 then 1 else 0) (G.complete r)
    rw [if_pos (by omega)] at h; exact h
  have hGood_eq : total G.verts (fun w => if GoodW w then 1 else 0) =
      total G.verts (fun w => if L.d w = 1 ∧ E w = 0 ∧
        total G.verts (fun x => if 2 ≤ E x ∧ w_of x = w then E x / 2 else 0) = 2 ∧
        G.verts.any (fun x => decide (2 ≤ E x ∧ E x % 2 = 1 ∧ w_of x = w)) = true then 1 else 0) := rfl
  rw [← hGood_eq] at hcount1
  have hcov : Covers G r p B := Or.inr (Or.inl ⟨E, Q, hreach, hSaves, by omega⟩)
  exact bad (Covers.wins up hcov big)

end Seven
