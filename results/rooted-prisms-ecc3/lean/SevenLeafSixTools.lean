import SevenLeafSixCore

/-! # Universal high-abstraction toolkit for `LeafSix` (`m = 5, 6, 7`)

    1. **Escape lemmas from `UpN G r` (`π(G, r) = n`) via `SevenGuard.guard`:**
       - `escape_of_three_pairs`: `|Z| ≤ 5`, `N(W) ⊆ Z` → some `z ∈ Z ∩ N(W)` reaches `r` via `O_Z`.
       - `escape_of_two_pairs`: `|Z| ≤ 3`, `N(W) ⊆ {c} ∪ Z` → `c` or some `z ∈ Z ∩ N(W)` reaches `r` via `O_Z`.
       - `three_hubs_escape`: `N(R) ⊆ {h 0, h 1, h 2}`, 3 distinct doors `{d 0, d 1, d 2}` → some `h i` reaches
         `r` outside `R ∪ {d 0, d 1, d 2}`, OR some `h j` (`j ≠ i`) reaches `d i` outside `R ∪ {d, h}`.
       - `two_exit_paths_or_doors`: `N(X) ⊆ {u₁, u₂}`, `u₁, u₂ ∉ {r, d₁, d₂}` → value-2 vertex-disjoint flow
         from `{u₁ (2), u₂ (2)}` to `r` avoiding `X ∪ {d₁, d₂}`.
       - `two_exit_dichotomy`: `N(X) ⊆ {h, s}` → `ReachR G r O h`, OR `G.adj s r`, OR `Can G (onSet O ⊞ single s 4) (single r 2)`.
    2. **Unified `menger_cap` → `Delivers G B r 2` bridges (all with `r ∈ Sink` cap 2 so `r ∉ R` always):**
       - `menger_doors`: arbitrary empty door set `D` (`k = |D| + 2`) — simultaneously covers `d = 2, 3, 4, 5`!
       - `menger_hub_door_r`: `{r (2), d₁ (2), h₂ (3), N_O(r) (1)}`, `k = 5`.
       - `menger_two_hubs_r`: `{r (2), h₁ (3), h₂ (3), N_O(r) (1)}`, `k = 6`.
       - `menger_empty_hub`: `{r (2), h₁ (2), d₁ (1), d₂ (2), N_O(r) (1)}`, `k = 5`.
       - `menger_hub_door_four`: `{r (2), h₂ (3), d₂ (4), N_O(r) (1)}`, `k = 5`.
       - `menger_hub_root`: `{r (2), h₂ (3), N_O(r) (1)}`, `k = 4`.
       - `menger_odd_root_three`: `{r (2)} ∪ N_O(r) (3)`, `k = 3`.
    3. **2-connectedness & region reachability helpers:**
       - `cut_two_reach`: in a 2-connected graph, if `N(W) ⊆ {u, v}` (`r ∉ W`), every `x ∈ W` reaches `u`
         inside `W` and reaches `v` inside `W`.
       - `reach_two_or_cut`: inside `R`, either `a, b ∈ R` deliver `2` to `t ∉ R` (`Can G (onSet R ⊞ single a 2 ⊞ single b 2) (single t 2)`),
         OR there is `X ⊆ R` with `a, b ∈ X`, `t ∉ N(X)`, and `sites G (Shell G R X) ≤ 1`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-! ## 1. `ReachR`, `Join.suffix_out`, and `guard` escape lemmas -/

/-- A site `v ∈ O` can reach `r` through `O`: `∃ u, Join G O v u ∧ G.adj u r`. -/
def ReachR (G : Graph V) (r : V) (O : V → Prop) (v : V) : Prop :=
  ∃ u, Join G O v u ∧ G.adj u r

theorem ReachR.step {O : V → Prop} {a b : V} (oa : O a) (ab : G.adj a b) (h : ReachR G r O b) :
    ReachR G r O a := by
  obtain ⟨u, j, ur⟩ := h
  exact ⟨u, ((Join.refl oa).tail ab j.first).trans j, ur⟩

/-- Last-visit lemma: if `Join G O a b` with `¬ P b`, then either `¬ P a` and the whole walk avoids `P`,
    or there is a last exit `p ∈ P` with `p ~ c` and a suffix `Join G (O ∧ ¬ P) c b`. -/
theorem Join.suffix_out {O P : V → Prop} {a b : V} (j : Join G O a b) (nb : ¬ P b) :
    (¬ P a ∧ Join G (fun v => O v ∧ ¬ P v) a b) ∨
    ∃ p c, Join G O a p ∧ P p ∧ G.adj p c ∧ Join G (fun v => O v ∧ ¬ P v) c b := by
  induction j with
  | refl ha => exact .inl ⟨nb, .refl ⟨ha, nb⟩⟩
  | @tail x y j xy hy ih =>
    by_cases px : P x
    · exact .inr ⟨x, y, j, px, xy, .refl ⟨hy, nb⟩⟩
    · rcases ih px with ⟨na, j'⟩ | ⟨p, c, jp, hp, pc, jc⟩
      · exact .inl ⟨na, j'.tail xy ⟨hy, nb⟩⟩
      · exact .inr ⟨p, c, jp, hp, pc, jc.tail xy ⟨hy, nb⟩⟩

/-- Convert a `ReachR G r O v` into `Can G (onSet O ⊞ single v 1) (single r 1)`. -/
theorem ReachR.can {O : V → Prop} {v : V} (h : ReachR G r O v) (nr : ¬ O r) :
    Can G (onSet O ⊞ single v 1) (single r 1) := by
  obtain ⟨u, j, ur⟩ := h
  exact go j ur nr

open Classical in
/-- **Three-pair escape (`|Z| ≤ 5`, `N(W) ⊆ Z`).** -/
theorem escape_of_three_pairs (up : UpN G r) {Z W : V → Prop} {x : V}
    (zr : ¬ Z r) (few : sites G Z ≤ 5)
    (sub : ∀ v, W v → v ≠ r ∧ ¬ Z v) (hx : W x)
    (ex : ∀ u v, W u → G.adj u v → ¬ W v → Z v) :
    ∃ z, Z z ∧ (∃ u, W u ∧ G.adj u z) ∧
      (G.adj z r ∨ ∃ v, (v ≠ r ∧ ¬ Z v) ∧ G.adj z v ∧ ReachR G r (fun t => t ≠ r ∧ ¬ Z t) v) := by
  apply Classical.byContradiction
  intro no
  let O : V → Prop := fun v => v ≠ r ∧ ¬ Z v
  let B : V → Prop := fun z => Z z ∧ ∃ u, W u ∧ G.adj u z
  let K : V → Prop := fun v => O v ∧ ¬ ReachR G r O v
  have hWK : ∀ v, W v → K v := fun v hv => ⟨sub v hv, fun ⟨u, j, ur⟩ => by
    have hWu : W u := j.stay hv fun a b ha ab ob =>
      Classical.byContradiction fun nb => ob.2 (ex a b ha ab nb)
    exact zr (ex u r hWu ur fun hr => (sub r hr).1 rfl)⟩
  let G_W : V → Prop := fun v => K v ∨ B v
  let k : V → Nat := fun v =>
    if W v then 1 else if B v then 2 else if K v then 3 else if v = r ∨ Z v then 4 else 0
  let L : Board V := fun v => (if v = r ∨ Z v then 0 else 1) + if v = x then 6 else 0
  have hL_win : Solves G L r := upN_three_pairs up zr few x
  have hB_no_r : ∀ z, B z → ¬ G.adj z r := fun z hz hzr => no ⟨z, hz.1, hz.2, .inl hzr⟩
  have hB_no_R : ∀ z v, B z → G.adj z v → O v → ¬ ReachR G r O v := fun z v hz zv ov hr =>
    no ⟨z, hz.1, hz.2, .inr ⟨v, ov, zv, hr⟩⟩
  have hno_GW_r : ¬ G_W r := fun h => h.elim (fun hk => hk.1.1 rfl) (fun hb => zr hb.1)
  have h_edge : ∀ (_ : Unit) u v, G_W u → G.adj u v → gain (k v) ≤ loss (k u) := by
    intro _ u v hu uv
    by_cases wu : W u
    · have ku : k u = 1 := by simp only [k, if_pos wu]
      rw [ku]
      by_cases wv : W v
      · simp only [k, if_pos wv]; decide
      · have bv : B v := ⟨ex u v wu uv wv, u, wu, uv⟩
        simp only [k, if_neg wv, if_pos bv]; decide
    · have l2 : 2 ≤ loss (k u) := by
        rcases hu with ku | bu
        · by_cases bu : B u
          · exact absurd bu.1 ku.1.2
          · simp only [k, if_neg wu, if_neg bu, if_pos ku]; decide
        · simp only [k, if_neg wu, if_pos bu]; decide
      have g2 : gain (k v) ≤ 2 := by
        simp only [k]; split; decide; split; decide; split; decide; split <;> decide
      exact Nat.le_trans g2 l2
  have h_exit : ∀ u v, G_W u → G.adj u v → ¬ G_W v → v ≠ r ∧ ∃ _ : Unit, 3 < wo (k v) 2 := by
    intro u v hu uv hv
    have nKv : ¬ K v := fun h => hv (.inl h)
    have nBv : ¬ B v := fun h => hv (.inr h)
    have nWv : ¬ W v := fun h => nKv (hWK v h)
    have vrZ : v = r ∨ Z v := by
      apply Classical.byContradiction; intro h
      have ov : O v := ⟨fun e => h (.inl e), fun e => h (.inr e)⟩
      have hrv : ReachR G r O v := Classical.byContradiction fun n => nKv ⟨ov, n⟩
      rcases hu with ku | bu
      · exact ku.2 (hrv.step ku.1 uv)
      · exact hB_no_R u v bu uv ov hrv
    have vr : v ≠ r := by
      intro e; subst e
      rcases hu with ku | bu
      · exact ku.2 ⟨u, .refl ku.1, uv⟩
      · exact hB_no_r u bu uv
    refine ⟨vr, (), ?_⟩
    simp only [k, if_neg nWv, if_neg nBv, if_neg nKv, if_pos vrZ]; decide
  have h_start : ∀ _ : Unit, total G.verts (fun v => wo (k v) (L v)) ≤ 3 := fun _ => by
    refine start_le (a := x) (b := x) (c := x) (n := 3) (m := 0) (l := 0) (fun v => ?_) (by omega)
    by_cases vx : v = x
    · subst v
      have nrZ : ¬ (x = r ∨ Z x) := fun h => h.elim (sub x hx).1 (sub x hx).2
      simp only [k, L, if_pos hx, if_neg nrZ, if_true, wo]; omega
    · simp only [L, if_neg vx, Nat.add_zero]
      by_cases wv : W v
      · simp only [k, if_pos wv, wo]; split <;> omega
      · by_cases bv : B v
        · have vrZ : v = r ∨ Z v := .inr bv.1
          simp only [k, if_neg wv, if_pos bv, if_pos vrZ, wo]; omega
        · by_cases kv : K v
          · simp only [k, if_neg wv, if_neg bv, if_pos kv, wo]; split <;> omega
          · by_cases vrZ : v = r ∨ Z v
            · simp only [k, if_neg wv, if_neg bv, if_neg kv, if_pos vrZ, wo]; omega
            · simp only [k, if_neg wv, if_neg bv, if_neg kv, if_neg vrZ, wo]; omega
  have h_out : ∀ v, ¬ G_W v → L v ≤ 1 := fun v hv => by
    have vx : v ≠ x := fun e => hv (.inl (e ▸ hWK x hx))
    simp only [L, if_neg vx]; split <;> omega
  have h_r0 : L r = 0 := by
    have rx : r ≠ x := fun e => (sub x hx).1 e.symm
    simp [L, rx]
  exact guard (ι := Unit) (W := G_W) (k := fun _ => k) (N := fun _ => 3) h_edge h_exit h_start h_out hno_GW_r h_r0 hL_win

open Classical in
/-- **Two-pair escape (`|Z| ≤ 3`, `N(W) ⊆ {c} ∪ Z`).** -/
theorem escape_of_two_pairs (up : UpN G r) {Z W : V → Prop} {x c : V}
    (zr : ¬ Z r) (few : sites G Z ≤ 3)
    (sub : ∀ v, W v → v ≠ r ∧ ¬ Z v) (hx : W x)
    (oc : c ≠ r ∧ ¬ Z c) (ncW : ¬ W c)
    (ex : ∀ u v, W u → G.adj u v → ¬ W v → v = c ∨ Z v) :
    ReachR G r (fun t => t ≠ r ∧ ¬ Z t) c ∨
    ∃ z, Z z ∧ (∃ u, W u ∧ G.adj u z) ∧
      (G.adj z r ∨ ∃ v, (v ≠ r ∧ ¬ Z v) ∧ G.adj z v ∧ ReachR G r (fun t => t ≠ r ∧ ¬ Z t) v) := by
  apply Classical.byContradiction
  intro no
  let O : V → Prop := fun v => v ≠ r ∧ ¬ Z v
  have ncR : ¬ ReachR G r O c := fun h => no (.inl h)
  let B : V → Prop := fun z => Z z ∧ ∃ u, W u ∧ G.adj u z
  let K : V → Prop := fun v => O v ∧ ¬ ReachR G r O v
  have hKc : K c := ⟨oc, ncR⟩
  have hWK : ∀ v, W v → K v := fun v hv => ⟨sub v hv, fun ⟨u, j, ur⟩ => by
    by_cases hWu : W u
    · rcases ex u r hWu ur (fun hr => (sub r hr).1 rfl) with rfl | hzr
      · exact oc.1 rfl
      · exact zr hzr
    · rcases j.suffix_out hWu with ⟨nWv, _⟩ | ⟨p, w, _, hp, pw, jw⟩
      · exact nWv hv
      · have ow : O w := jw.first.1
        have nWw : ¬ W w := jw.first.2
        rcases ex p w hp pw nWw with rfl | hzw
        · exact ncR ⟨u, jw.mono fun _ h => h.1, ur⟩
        · exact ow.2 hzw⟩
  let G_W : V → Prop := fun v => K v ∨ B v
  let k : V → Nat := fun v =>
    if W v then 1 else if v = c ∨ B v then 2 else if K v then 3 else if v = r ∨ Z v then 4 else 0
  let L : Board V := fun v => (if v = r ∨ Z v then 0 else 1) + if v = x then 4 else 0
  have hL_win : Solves G L r := upN_two_pairs up zr few x
  have hB_no_r : ∀ z, B z → ¬ G.adj z r := fun z hz hzr => no (.inr ⟨z, hz.1, hz.2, .inl hzr⟩)
  have hB_no_R : ∀ z v, B z → G.adj z v → O v → ¬ ReachR G r O v := fun z v hz zv ov hr =>
    no (.inr ⟨z, hz.1, hz.2, .inr ⟨v, ov, zv, hr⟩⟩)
  have hno_GW_r : ¬ G_W r := fun h => h.elim (fun hk => hk.1.1 rfl) (fun hb => zr hb.1)
  have h_edge : ∀ (_ : Unit) u v, G_W u → G.adj u v → gain (k v) ≤ loss (k u) := by
    intro _ u v hu uv
    by_cases wu : W u
    · have ku : k u = 1 := by simp only [k, if_pos wu]
      rw [ku]
      by_cases wv : W v
      · simp only [k, if_pos wv]; decide
      · have cv : v = c ∨ B v := (ex u v wu uv wv).imp id fun hz => ⟨hz, u, wu, uv⟩
        simp only [k, if_neg wv, if_pos cv]; decide
    · have l2 : 2 ≤ loss (k u) := by
        rcases hu with ku | bu
        · by_cases cb : u = c ∨ B u
          · simp only [k, if_neg wu, if_pos cb]; decide
          · simp only [k, if_neg wu, if_neg cb, if_pos ku]; decide
        · simp only [k, if_neg wu, if_pos (Or.inr bu : u = c ∨ B u)]; decide
      have g2 : gain (k v) ≤ 2 := by
        simp only [k]; split; decide; split; decide; split; decide; split <;> decide
      exact Nat.le_trans g2 l2
  have h_exit : ∀ u v, G_W u → G.adj u v → ¬ G_W v → v ≠ r ∧ ∃ _ : Unit, 3 < wo (k v) 2 := by
    intro u v hu uv hv
    have nKv : ¬ K v := fun h => hv (.inl h)
    have nBv : ¬ B v := fun h => hv (.inr h)
    have nWv : ¬ W v := fun h => nKv (hWK v h)
    have ncv : v ≠ c := fun e => nKv (e ▸ hKc)
    have vrZ : v = r ∨ Z v := by
      apply Classical.byContradiction; intro h
      have ov : O v := ⟨fun e => h (.inl e), fun e => h (.inr e)⟩
      have hrv : ReachR G r O v := Classical.byContradiction fun n => nKv ⟨ov, n⟩
      rcases hu with ku | bu
      · exact ku.2 (hrv.step ku.1 uv)
      · exact hB_no_R u v bu uv ov hrv
    have vr : v ≠ r := by
      intro e; subst e
      rcases hu with ku | bu
      · exact ku.2 ⟨u, .refl ku.1, uv⟩
      · exact hB_no_r u bu uv
    refine ⟨vr, (), ?_⟩
    simp only [k, if_neg nWv, if_neg (not_or.2 ⟨ncv, nBv⟩), if_neg nKv, if_pos vrZ]; decide
  have h_start : ∀ _ : Unit, total G.verts (fun v => wo (k v) (L v)) ≤ 3 := fun _ => by
    refine start_le (a := x) (b := c) (c := x) (n := 2) (m := 1) (l := 0) (fun v => ?_) (by omega)
    by_cases vx : v = x
    · subst v
      have nrZ : ¬ (x = r ∨ Z x) := fun h => h.elim (sub x hx).1 (sub x hx).2
      have xc : x ≠ c := fun e => ncW (e ▸ hx)
      simp only [k, L, if_pos hx, if_neg nrZ, if_true, if_neg xc, wo]; omega
    · by_cases vc : v = c
      · subst v
        have nrZ : ¬ (c = r ∨ Z c) := fun h => h.elim oc.1 oc.2
        have hcb : c = c ∨ B c := .inl rfl
        have hkc : k c = 2 := by simp [k, ncW]
        have hLc : L c = 1 := by simp only [L, if_neg nrZ, if_neg vx]
        rw [hkc, hLc]; simp only [if_neg vx, if_true, wo]; omega
      · simp only [L, if_neg vx, if_neg vc, Nat.add_zero]
        by_cases wv : W v
        · simp only [k, if_pos wv, wo]; split <;> omega
        · by_cases bv : B v
          · have vrZ : v = r ∨ Z v := .inr bv.1
            simp only [k, if_neg wv, if_pos (Or.inr bv : v = c ∨ B v), if_pos vrZ, wo]; omega
          · by_cases kv : K v
            · simp only [k, if_neg wv, if_neg (not_or.2 ⟨vc, bv⟩), if_pos kv, wo]; split <;> omega
            · by_cases vrZ : v = r ∨ Z v
              · simp only [k, if_neg wv, if_neg (not_or.2 ⟨vc, bv⟩), if_neg kv, if_pos vrZ, wo]; omega
              · simp only [k, if_neg wv, if_neg (not_or.2 ⟨vc, bv⟩), if_neg kv, if_neg vrZ, wo]; omega
  have h_out : ∀ v, ¬ G_W v → L v ≤ 1 := fun v hv => by
    have vx : v ≠ x := fun e => hv (.inl (e ▸ hWK x hx))
    simp only [L, if_neg vx]; split <;> omega
  have h_r0 : L r = 0 := by
    have rx : r ≠ x := fun e => (sub x hx).1 e.symm
    simp [L, rx]
  exact guard (ι := Unit) (W := G_W) (k := fun _ => k) (N := fun _ => 3) h_edge h_exit h_start h_out hno_GW_r h_r0 hL_win

open Classical in
/-- **Three-hub `UpN` escape theorem (`three_hubs_escape`).** -/
theorem three_hubs_escape (up : UpN G r) {R : V → Prop} {x₀ : V} (hx₀ : R x₀) (nr : ¬ R r)
    (h d : Fin 3 → V)
    (hR : ∀ i, ¬ R (h i)) (hr : ∀ i, h i ≠ r) (dr : ∀ i, d i ≠ r) (dR : ∀ i, ¬ R (d i))
    (hd_ne : ∀ i j, h i ≠ d j) (h_inj : ∀ i j, h i = h j → i = j)
    (ex : ∀ u v, R u → G.adj u v → ¬ R v → ∃ i, v = h i) :
    (∃ i : Fin 3, ReachR G r (fun v => v ≠ r ∧ ¬ R v ∧ ∀ j, v ≠ d j) (h i)) ∨
    (∃ i j : Fin 3, j ≠ i ∧
      (G.adj (h j) (d i) ∨
       ∃ u w, G.adj (h j) u ∧
         Join G (fun v => (v ≠ r ∧ ¬ R v ∧ ∀ l, v ≠ d l) ∧ ∀ l, v ≠ h l) u w ∧
         G.adj w (d i))) := by
  apply Classical.byContradiction
  intro no
  let Od : V → Prop := fun v => v ≠ r ∧ ¬ R v ∧ ∀ j, v ≠ d j
  let Mid : V → Prop := fun v => Od v ∧ ∀ l, v ≠ h l
  let U : Fin 3 → V → Prop := fun i v => Mid v ∧ ∃ w, Join G Mid v w ∧ G.adj w (d i)
  have noR : ∀ i, ¬ ReachR G r Od (h i) := fun i hr => no (.inl ⟨i, hr⟩)
  have noCross : ∀ i j, j ≠ i → ¬ G.adj (h j) (d i) ∧ ∀ v, U i v → ¬ G.adj (h j) v := by
    intro i j ji
    refine ⟨fun a => no (.inr ⟨i, j, ji, .inl a⟩), fun v ⟨_, w, jw, wd⟩ a =>
      no (.inr ⟨i, j, ji, .inr ⟨v, w, a, jw, wd⟩⟩)⟩
  have hOd : ∀ i, Od (h i) := fun i => ⟨hr i, hR i, fun j => hd_ne i j⟩
  let W : V → Prop := fun v => R v ∨ ∃ i : Fin 3, Join G Od (h i) v
  have hWr : ¬ W r := by
    rintro (hr' | ⟨i, j⟩)
    · exact nr hr'
    · exact j.last.1 rfl
  have hWd : ∀ i, ¬ W (d i) := by
    rintro i (hd' | ⟨j, jj⟩)
    · exact dR i hd'
    · exact jj.last.2.2 i rfl
  let Z : V → Prop := fun v => v = d 0 ∨ v = d 1 ∨ v = d 2
  have hZr : ¬ Z r := by rintro (e | e | e) <;> exact dr _ e.symm
  have hZ3 : sites G Z ≤ 3 := by
    change sites G (fun v => v = d 0 ∨ v = d 1 ∨ v = d 2) ≤ 3
    have a := sites_or (G := G) (fun v => v = d 0) (fun v => v = d 1 ∨ v = d 2)
    have b := sites_or (G := G) (fun v => v = d 1) (fun v => v = d 2)
    simp only [sites_eq] at a b; omega
  let L : Board V := fun v => (if v = r ∨ Z v then 0 else 1) + if v = x₀ then 4 else 0
  have hL_win : Solves G L r := by
    have h0 := upN_two_pairs up hZr hZ3 x₀
    refine Eq.mp (congrArg (fun B => Solves G B r) ?_) h0
    funext v; simp only [L]; by_cases h : v = r ∨ Z v <;> simp [h]
  let k : Fin 3 → V → Nat := fun i v =>
    if v = d i then 4 else if v = h i then 2 else if U i v then 3 else if W v then 1 else 0
  have h_edge : ∀ i x y, W x → G.adj x y → gain (k i y) ≤ loss (k i x) := by
    intro i x y hx xy
    have xdi : x ≠ d i := fun e => hWd i (e ▸ hx)
    have g2 : gain (k i y) ≤ 2 := by
      simp only [k]; split; decide; split; decide; split; decide; split <;> decide
    by_cases xhi : x = h i
    · have : k i x = 2 := by simp only [k, if_neg xdi, if_pos xhi]
      rw [this]; exact Nat.le_trans g2 (by decide)
    · by_cases xui : U i x
      · have : k i x = 3 := by simp only [k, if_neg xdi, if_neg xhi, if_pos xui]
        rw [this]; exact Nat.le_trans g2 (by decide)
      · have : k i x = 1 := by simp only [k, if_neg xdi, if_neg xhi, if_neg xui, if_pos hx]
        rw [this]
        have ydi : y ≠ d i := by
          intro e; subst e
          rcases hx with rx | ⟨j, jj⟩
          · obtain ⟨l, el⟩ := ex x (d i) rx xy (dR i)
            exact hd_ne l i el.symm
          · by_cases hlj : ∃ l, x = h l
            · obtain ⟨l, rfl⟩ := hlj
              have li : l ≠ i := fun e => xhi (congrArg h e)
              exact (noCross i l li).1 xy
            · have mx : Mid x := ⟨jj.last, fun l e => hlj ⟨l, e⟩⟩
              exact xui ⟨mx, x, .refl mx, xy⟩
        have yui : ¬ U i y := by
          intro uy
          rcases hx with rx | ⟨j, jj⟩
          · obtain ⟨l, el⟩ := ex x y rx xy uy.1.1.2.1
            exact uy.1.2 l el
          · by_cases hlj : ∃ l, x = h l
            · obtain ⟨l, rfl⟩ := hlj
              have li : l ≠ i := fun e => xhi (congrArg h e)
              exact (noCross i l li).2 y uy xy
            · have mx : Mid x := ⟨jj.last, fun l e => hlj ⟨l, e⟩⟩
              obtain ⟨my, w, jw, wd⟩ := uy
              exact xui ⟨mx, w, ((Join.refl mx).tail xy my).trans jw, wd⟩
        simp only [k, if_neg ydi, if_neg yui]; split; decide; split <;> decide
  have h_exit : ∀ x y, W x → G.adj x y → ¬ W y → y ≠ r ∧ ∃ i : Fin 3, 3 < wo (k i y) 2 := by
    intro x y hx xy hy
    rcases hx with rx | ⟨j, jj⟩
    · obtain ⟨i, rfl⟩ := ex x y rx xy fun ry => hy (.inl ry)
      exact absurd (.inr ⟨i, .refl (hOd i)⟩) hy
    · have nOdy : ¬ Od y := fun oy => hy (.inr ⟨j, jj.tail xy oy⟩)
      have yr : y ≠ r := fun e => noR j ⟨x, jj, e ▸ xy⟩
      have nRy : ¬ R y := fun ry => hy (.inl ry)
      have exi : ∃ i : Fin 3, y = d i := Classical.byContradiction fun no_d =>
        nOdy ⟨yr, nRy, fun i e => no_d ⟨i, e⟩⟩
      obtain ⟨i, rfl⟩ := exi
      exact ⟨dr i, i, by simp only [k, if_true]; decide⟩
  have h_start : ∀ i : Fin 3, total G.verts (fun v => wo (k i v) (L v)) ≤ 3 := fun i => by
    refine start_le (a := x₀) (b := h i) (c := x₀) (n := 2) (m := 1) (l := 0) (fun v => ?_) (by omega)
    have xhi : x₀ ≠ h i := fun e => hR i (e ▸ hx₀)
    have xdi : x₀ ≠ d i := fun e => dR i (e ▸ hx₀)
    have xnrZ : ¬ (x₀ = r ∨ Z x₀) := by
      rintro (e | e | e | e)
      · exact nr (e ▸ hx₀)
      · exact dR 0 (e ▸ hx₀)
      · exact dR 1 (e ▸ hx₀)
      · exact dR 2 (e ▸ hx₀)
    have hnrZ : ¬ (h i = r ∨ Z (h i)) := by
      rintro (e | e | e | e)
      · exact hr i e
      · exact hd_ne i 0 e
      · exact hd_ne i 1 e
      · exact hd_ne i 2 e
    by_cases vx : v = x₀
    · subst v
      have nux : ¬ U i x₀ := fun u => u.1.1.2.1 hx₀
      have hWx₀ : W x₀ := .inl hx₀
      have hkx : k i x₀ = 1 := by simp only [k, if_neg xdi, if_neg xhi, if_neg nux, if_pos hWx₀]
      have hLx : L x₀ = 5 := by simp only [L, if_neg xnrZ, if_true]
      rw [hkx, hLx]; simp only [if_true, if_neg xhi, wo]; omega
    · by_cases vh : v = h i
      · subst v
        have hkh : k i (h i) = 2 := by simp only [k, if_neg (hd_ne i i), if_true]
        have hLh : L (h i) = 1 := by simp only [L, if_neg hnrZ, if_neg vx]
        rw [hkh, hLh]; simp only [if_neg vx, if_true, wo]; omega
      · simp only [L, if_neg vx, if_neg vh, Nat.add_zero]
        by_cases vd : v = d i
        · subst v
          have zdi : Z (d i) := match i with
            | ⟨0, _⟩ => Or.inl rfl
            | ⟨1, _⟩ => Or.inr (Or.inl rfl)
            | ⟨2, _⟩ => Or.inr (Or.inr rfl)
          have hkd : k i (d i) = 4 := by simp only [k, if_true]
          rw [hkd, if_pos (Or.inr zdi : d i = r ∨ Z (d i))]; simp only [wo]; omega
        · simp only [k, if_neg vd, if_neg vh]
          by_cases hu : U i v
          · rw [if_pos hu]; simp only [wo]; split <;> omega
          · rw [if_neg hu]
            by_cases hw : W v
            · rw [if_pos hw]; simp only [wo]; split <;> omega
            · rw [if_neg hw]; simp only [wo]; omega
  have h_out : ∀ v, ¬ W v → L v ≤ 1 := fun v hv => by
    have vx : v ≠ x₀ := fun e => hv (.inl (e ▸ hx₀))
    simp only [L, if_neg vx]; split <;> omega
  have h_r0 : L r = 0 := by
    have rx : r ≠ x₀ := fun e => nr (e ▸ hx₀)
    simp [L, rx]
  exact guard (ι := Fin 3) (W := W) (k := k) (N := fun _ => 3) h_edge h_exit h_start h_out hWr h_r0 hL_win

open Classical in
/-- **Two-exit `UpN` flow theorem (`two_exit_paths_or_doors`).**
    If `X` is nonempty (`r, d₁, d₂, u₁, u₂ ∉ X`) with `N(X) ⊆ {u₁, u₂}` and `u₁, u₂ ∉ {r, d₁, d₂}`,
    then there is a value-2 `menger_cap` flow from `sup(u₁) = 2, sup(u₂) = 2` to `r` in `V \ (X ∪ {r, d₁, d₂})`. -/
theorem two_exit_paths_or_doors (up : UpN G r) {X : V → Prop} {x₀ u₁ u₂ d₁ d₂ : V}
    (hx₀ : X x₀) (nr : ¬ X r) (nd₁ : ¬ X d₁) (nd₂ : ¬ X d₂) (nu₁ : ¬ X u₁) (nu₂ : ¬ X u₂)
    (u₁r : u₁ ≠ r) (u₂r : u₂ ≠ r) (d₁r : d₁ ≠ r) (d₂r : d₂ ≠ r)
    (u₁d₁ : u₁ ≠ d₁) (u₁d₂ : u₁ ≠ d₂) (u₂d₁ : u₂ ≠ d₁) (u₂d₂ : u₂ ≠ d₂)
    (ex : ∀ a b, X a → G.adj a b → ¬ X b → b = u₁ ∨ b = u₂) :
    ∃ m : Arcs V,
      (∀ a b, 0 < m a b → G.adj a b) ∧
      (∀ w, m r w = 0) ∧
      into G m r = 2 ∧
      (∀ v, v ≠ r →
        outOf G m v ≤ ((if v = u₁ then 2 else 0) + (if v = u₂ then 2 else 0)) + into G m v ∧
        ((v ≠ r ∧ ¬ X v ∧ v ≠ d₁ ∧ v ≠ d₂) → into G m v ≤ 1) ∧
        (¬ (v ≠ r ∧ ¬ X v ∧ v ≠ d₁ ∧ v ≠ d₂) → into G m v = 0)) := by
  let sup : V → Nat := fun v => (if v = u₁ then 2 else 0) + (if v = u₂ then 2 else 0)
  let Pass : V → Prop := fun v => v ≠ r ∧ ¬ X v ∧ v ≠ d₁ ∧ v ≠ d₂
  let Sink : V → Prop := fun v => v = r
  let cs : V → Nat := fun _ => 2
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hv => by
    dsimp only [Sink] at hv; rw [hv]; simp [sup, u₁r.symm, u₂r.symm]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨K, nK, small⟩
  · have hr : into G m r = 2 := by
      have eq := total_ite_eq G.nodup (G.complete r) (into G m r)
      have h1 : total G.verts (fun v => if Sink v then into G m v else 0) = into G m r := by
        rw [← eq]; exact total_congr fun v _ => by by_cases e : v = r <;> simp [Sink, e]
      have h2 : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
        (total_congr fun v _ => by by_cases e : Sink v <;> simp [e]).trans hit
      omega
    exact ⟨m, adj, stop r rfl, hr, bal⟩
  · exfalso
    have nKr : ¬ K r := fun kr => nK r kr rfl
    have Ku₁ : K u₁ := Classical.byContradiction fun n => by
      have h1 := le_total_of_mem (f := fun v => if ¬ K v then sup v else 0) (G.complete u₁)
      have h2 : (if ¬ K u₁ then sup u₁ else 0) ≥ 2 := by simp [n, sup]
      omega
    have Ku₂ : K u₂ := Classical.byContradiction fun n => by
      have h1 := le_total_of_mem (f := fun v => if ¬ K v then sup v else 0) (G.complete u₂)
      have h2 : (if ¬ K u₂ then sup u₂ else 0) ≥ 2 := by simp [n, sup]
      omega
    have hsmall_bd : total G.verts (fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
        (if Sink w then cs w else if Pass w then 1 else 0) else 0) ≤ 1 := by
      have h1 : total G.verts (fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
          (if Sink w then cs w else if Pass w then 1 else 0) else 0) =
        total G.verts (fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
          (if Sink w then cs w else if Pass w then 1 else 0) else 0) := rfl
      refine Nat.le_trans ?_ (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small))
      exact Nat.le_of_eq (total_congr fun w _ => by
        by_cases h1 : ¬ K w ∧ ∃ u, K u ∧ G.adj u w <;> by_cases h2 : Sink w <;> by_cases h3 : Pass w <;> simp [h1, h2, h3])
    have KnoR : ∀ u, K u → ¬ G.adj u r := fun u hu ur => by
      have h1 := le_total_of_mem (f := fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
        (if Sink w then cs w else if Pass w then 1 else 0) else 0) (G.complete r)
      have hrcond : ¬ K r ∧ ∃ a, K a ∧ G.adj a r := ⟨nKr, u, hu, ur⟩
      have h2 : (if ¬ K r ∧ ∃ u, K u ∧ G.adj u r then
          (if Sink r then cs r else if Pass r then 1 else 0) else 0) = 2 := by
        rw [if_pos hrcond, if_pos (rfl : Sink r)]
      omega
    let B : V → Prop := fun w => ¬ K w ∧ (∃ a, K a ∧ G.adj a w) ∧ Pass w
    have hB1 : sites G B ≤ 1 := by
      have le : sites G B ≤ total G.verts (fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
          (if Sink w then cs w else if Pass w then 1 else 0) else 0) :=
        total_le_total fun w _ => by
          by_cases bw : B w
          · have nSw : ¬ Sink w := bw.2.2.1
            simp only [if_pos bw, if_pos (And.intro bw.1 bw.2.1), if_neg nSw, if_pos bw.2.2]; omega
          · simp only [if_neg bw]; omega
      omega
    let Z : V → Prop := fun v => v = u₁ ∨ v = u₂ ∨ v = d₁ ∨ v = d₂ ∨ B v
    have hZr : ¬ Z r := by
      rintro (e | e | e | e | b)
      · exact u₁r e.symm
      · exact u₂r e.symm
      · exact d₁r e.symm
      · exact d₂r e.symm
      · exact b.2.2.1 rfl
    have hZ5 : sites G Z ≤ 5 := by
      change sites G (fun v => v = u₁ ∨ v = u₂ ∨ v = d₁ ∨ v = d₂ ∨ B v) ≤ 5
      have s1 := sites_or (G := G) (fun v => v = u₁) (fun v => v = u₂ ∨ v = d₁ ∨ v = d₂ ∨ B v)
      have s2 := sites_or (G := G) (fun v => v = u₂) (fun v => v = d₁ ∨ v = d₂ ∨ B v)
      have s3 := sites_or (G := G) (fun v => v = d₁) (fun v => v = d₂ ∨ B v)
      have s4 := sites_or (G := G) (fun v => v = d₂) B
      simp only [sites_eq] at s1 s2 s3 s4; omega
    have hXsub : ∀ v, X v → v ≠ r ∧ ¬ Z v := fun v hv => by
      refine ⟨fun e => nr (e ▸ hv), ?_⟩
      rintro (rfl | rfl | rfl | rfl | hb)
      · exact nu₁ hv
      · exact nu₂ hv
      · exact nd₁ hv
      · exact nd₂ hv
      · exact hb.2.2.2.1 hv
    obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
      escape_of_three_pairs up hZr hZ5 hXsub hx₀ fun a b ha ab nb => by
        rcases ex a b ha ab nb with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
    · have Kz : K z := by
        rcases ex u z hu uz fun hzX => (hXsub z hzX).2 hz with rfl | rfl <;> assumption
      exact KnoR z Kz hzr
    · have Kz : K z := by
        rcases ex u z hu uz fun hzX => (hXsub z hzX).2 hz with rfl | rfl <;> assumption
      have Kv_or_Xv : K v ∨ X v := by
        by_cases kv : K v
        · exact .inl kv
        · by_cases xv : X v
          · exact .inr xv
          · exfalso
            have pv : Pass v := ⟨ov.1, xv, fun e => ov.2 (.inr (.inr (.inl e))),
              fun e => ov.2 (.inr (.inr (.inr (.inl e))))⟩
            exact ov.2 (.inr (.inr (.inr (.inr ⟨kv, ⟨z, Kz, zv⟩, pv⟩))))
      have hKw : K w ∨ X w := jw.stay (X := fun t => K t ∨ X t) Kv_or_Xv fun a b ha ab ob => by
        rcases ha with ka | xa
        · by_cases kb : K b
          · exact .inl kb
          · by_cases xb : X b
            · exact .inr xb
            · exfalso
              have pb : Pass b := ⟨ob.1, xb, fun e => ob.2 (.inr (.inr (.inl e))),
                fun e => ob.2 (.inr (.inr (.inr (.inl e))))⟩
              exact ob.2 (.inr (.inr (.inr (.inr ⟨kb, ⟨a, ka, ab⟩, pb⟩))))
        · by_cases xb : X b
          · exact .inr xb
          · exfalso
            rcases ex a b xa ab xb with rfl | rfl
            · exact ob.2 (.inl rfl)
            · exact ob.2 (.inr (.inl rfl))
      rcases hKw with kw | xw
      · exact KnoR w kw wr
      · rcases ex w r xw wr nr with e | e
        · exact u₁r e.symm
        · exact u₂r e.symm

open Classical in
/-- **Two-exit `{h, s}` dichotomy (`two_exit_dichotomy`).**
    If `X` is nonempty (`r, d₁, d₂, h, s ∉ X`), `N(X) ⊆ {h, s}`, `h, s ∉ {r, d₁, d₂}`, `h ≠ s`,
    let `O := fun v => v ≠ r ∧ ¬ X v ∧ v ≠ d₁ ∧ v ≠ d₂ ∧ v ≠ s`.
    Then EITHER `ReachR G r O h`, OR `G.adj s r`, OR `Can G (onSet O ⊞ single s 4) (single r 2)`! -/
theorem two_exit_dichotomy (up : UpN G r) {X : V → Prop} {x₀ h s d₁ d₂ : V}
    (hx₀ : X x₀) (nr : ¬ X r) (nd₁ : ¬ X d₁) (nd₂ : ¬ X d₂) (nh : ¬ X h) (ns : ¬ X s)
    (hr : h ≠ r) (sr : s ≠ r) (d₁r : d₁ ≠ r) (d₂r : d₂ ≠ r) (hs : h ≠ s)
    (hd₁ : h ≠ d₁) (hd₂ : h ≠ d₂) (sd₁ : s ≠ d₁) (sd₂ : s ≠ d₂)
    (ex : ∀ a b, X a → G.adj a b → ¬ X b → b = h ∨ b = s) :
    ReachR G r (fun v => v ≠ r ∧ ¬ X v ∧ v ≠ d₁ ∧ v ≠ d₂ ∧ v ≠ s) h ∨
    G.adj s r ∨
    Can G (onSet (fun v => v ≠ r ∧ ¬ X v ∧ v ≠ d₁ ∧ v ≠ d₂ ∧ v ≠ s) ⊞ single s 4) (single r 2) := by
  let O : V → Prop := fun v => v ≠ r ∧ ¬ X v ∧ v ≠ d₁ ∧ v ≠ d₂ ∧ v ≠ s
  by_cases hR : ReachR G r O h
  · exact .inl hR
  by_cases hsr : G.adj s r
  · exact .inr (.inl hsr)
  right; right
  let sup : V → Nat := fun v => if v = s then 2 else 0
  let Sink : V → Prop := fun v => v = r
  let cs : V → Nat := fun _ => 2
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hv => by
    dsimp only [Sink] at hv; rw [hv]; simp [sup, sr.symm]
  rcases menger_cap (G := G) sup cs O Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨K, nK, small⟩
  · have hcan := can_of_menger_cap (B := onSet O ⊞ single s 4) adj stop bal fun v hv => by
      by_cases vs : v = s
      · subst v
        have nOs : ¬ O s := fun o => o.2.2.2.2 rfl
        simp only [if_neg nOs, sup, if_true, addBoard, onSet, single]; omega
      · simp only [sup, if_neg vs, addBoard, onSet, single]; split <;> omega
    have hr2 : into G m r = 2 := by
      have eq := total_ite_eq G.nodup (G.complete r) (into G m r)
      have h1 : total G.verts (fun v => if Sink v then into G m v else 0) = into G m r := by
        rw [← eq]; exact total_congr fun v _ => by by_cases e : v = r <;> simp [Sink, e]
      have h2 : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
        (total_congr fun v _ => by by_cases e : Sink v <;> simp [e]).trans hit
      omega
    exact hcan.less fun v => by
      by_cases e : v = r
      · subst v; simp only [Sink, if_true, single, hr2]; omega
      · simp only [Sink, if_neg e, single]; omega
  · exfalso
    have nKr : ¬ K r := fun kr => nK r kr rfl
    have Ks : K s := Classical.byContradiction fun n => by
      have h1 := le_total_of_mem (f := fun v => if ¬ K v then sup v else 0) (G.complete s)
      have h2 : (if ¬ K s then sup s else 0) = 2 := by simp [n, sup]
      omega
    have hsmall_bd : total G.verts (fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
        (if Sink w then cs w else if O w then 1 else 0) else 0) ≤ 1 := by
      refine Nat.le_trans ?_ (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small))
      exact Nat.le_of_eq (total_congr fun w _ => by
        by_cases h1 : ¬ K w ∧ ∃ u, K u ∧ G.adj u w <;> by_cases h2 : Sink w <;> by_cases h3 : O w <;> simp [h1, h2, h3])
    have KnoR : ∀ u, K u → ¬ G.adj u r := fun u hu ur => by
      have h1 := le_total_of_mem (f := fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
        (if Sink w then cs w else if O w then 1 else 0) else 0) (G.complete r)
      have hrcond : ¬ K r ∧ ∃ a, K a ∧ G.adj a r := ⟨nKr, u, hu, ur⟩
      have h2 : (if ¬ K r ∧ ∃ u, K u ∧ G.adj u r then
          (if Sink r then cs r else if O r then 1 else 0) else 0) = 2 := by
        rw [if_pos hrcond, if_pos (rfl : Sink r)]
      omega
    let B : V → Prop := fun w => ¬ K w ∧ (∃ a, K a ∧ G.adj a w) ∧ O w
    have hB1 : sites G B ≤ 1 := by
      have le : sites G B ≤ total G.verts (fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
          (if Sink w then cs w else if O w then 1 else 0) else 0) :=
        total_le_total fun w _ => by
          by_cases bw : B w
          · have nSw : ¬ Sink w := bw.2.2.1
            simp only [if_pos bw, if_pos (And.intro bw.1 bw.2.1), if_neg nSw, if_pos bw.2.2]; omega
          · simp only [if_neg bw]; omega
      omega
    let Z : V → Prop := fun v => v = h ∨ v = s ∨ v = d₁ ∨ v = d₂ ∨ B v
    have hZr : ¬ Z r := by
      rintro (e | e | e | e | b)
      · exact hr e.symm
      · exact sr e.symm
      · exact d₁r e.symm
      · exact d₂r e.symm
      · exact b.2.2.1 rfl
    have hZ5 : sites G Z ≤ 5 := by
      change sites G (fun v => v = h ∨ v = s ∨ v = d₁ ∨ v = d₂ ∨ B v) ≤ 5
      have s1 := sites_or (G := G) (fun v => v = h) (fun v => v = s ∨ v = d₁ ∨ v = d₂ ∨ B v)
      have s2 := sites_or (G := G) (fun v => v = s) (fun v => v = d₁ ∨ v = d₂ ∨ B v)
      have s3 := sites_or (G := G) (fun v => v = d₁) (fun v => v = d₂ ∨ B v)
      have s4 := sites_or (G := G) (fun v => v = d₂) B
      simp only [sites_eq] at s1 s2 s3 s4; omega
    have hXsub : ∀ v, X v → v ≠ r ∧ ¬ Z v := fun v hv => by
      refine ⟨fun e => nr (e ▸ hv), ?_⟩
      rintro (rfl | rfl | rfl | rfl | hb)
      · exact nh hv
      · exact ns hv
      · exact nd₁ hv
      · exact nd₂ hv
      · exact hb.2.2.2.1 hv
    obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
      escape_of_three_pairs up hZr hZ5 hXsub hx₀ fun a b ha ab nb => by
        rcases ex a b ha ab nb with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
    · rcases ex u z hu uz fun hzX => (hXsub z hzX).2 hz with ez | ez
      · rw [ez] at hzr; exact hR ⟨h, .refl ⟨hr, nh, hd₁, hd₂, hs⟩, hzr⟩
      · rw [ez] at hzr; exact hsr hzr
    · have nXv : ¬ X v := fun xv => by
        have hXw : X w := jw.stay xv fun a b ha ab ob => Classical.byContradiction fun nb => by
          rcases ex a b ha ab nb with rfl | rfl
          · exact ob.2 (.inl rfl)
          · exact ob.2 (.inr (.inl rfl))
        rcases ex w r hXw wr nr with e | e
        · exact hr e.symm
        · exact sr e.symm
      have Ov : O v := ⟨ov.1, nXv, fun e => ov.2 (.inr (.inr (.inl e))),
        fun e => ov.2 (.inr (.inr (.inr (.inl e)))), fun e => ov.2 (.inr (.inl e))⟩
      rcases ex u z hu uz fun hzX => (hXsub z hzX).2 hz with ez | ez
      · rw [ez] at zv
        have jO : Join G O v w := by
          have stay_nX : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v t → O t := fun t jt => by
            have nXt : ¬ X t := fun xt => by
              have hXw : X w := (jt.symm.trans jw).stay xt fun a b ha ab ob =>
                Classical.byContradiction fun nb => by
                  rcases ex a b ha ab nb with rfl | rfl
                  · exact ob.2 (.inl rfl)
                  · exact ob.2 (.inr (.inl rfl))
              rcases ex w r hXw wr nr with e | e
              · exact hr e.symm
              · exact sr e.symm
            exact ⟨jt.last.1, nXt, fun e => jt.last.2 (.inr (.inr (.inl e))),
              fun e => jt.last.2 (.inr (.inr (.inr (.inl e)))), fun e => jt.last.2 (.inr (.inl e))⟩
          have lift : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v t) → Join G O v t := by
            intro t jt
            induction jt with
            | refl _ => exact .refl (stay_nX v (.refl ov))
            | @tail a b j' ab ob ih => exact ih.tail ab (stay_nX b (j'.tail ab ob))
          exact lift jw
        exact hR ⟨w, ((Join.refl ⟨hr, nh, hd₁, hd₂, hs⟩).tail zv Ov).trans jO, wr⟩
      · rw [ez] at zv
        have Kv : K v := Classical.byContradiction fun nKv =>
          ov.2 (.inr (.inr (.inr (.inr ⟨nKv, ⟨s, Ks, zv⟩, Ov⟩))))
        have hKw : K w ∨ X w := jw.stay (X := fun t => K t ∨ X t) (Or.inl Kv) fun a b ha ab ob => by
          rcases ha with ka | xa
          · by_cases kb : K b
            · exact .inl kb
            · by_cases xb : X b
              · exact .inr xb
              · exfalso
                have pb : O b := ⟨ob.1, xb, fun e => ob.2 (.inr (.inr (.inl e))),
                  fun e => ob.2 (.inr (.inr (.inr (.inl e)))), fun e => ob.2 (.inr (.inl e))⟩
                exact ob.2 (.inr (.inr (.inr (.inr ⟨kb, ⟨a, ka, ab⟩, pb⟩))))
          · by_cases xb : X b
            · exact .inr xb
            · exfalso
              rcases ex a b xa ab xb with rfl | rfl
              · exact ob.2 (.inl rfl)
              · exact ob.2 (.inr (.inl rfl))
        rcases hKw with kw | xw
        · exact KnoR w kw wr
        · rcases ex w r xw wr nr with e | e
          · exact hr e.symm
          · exact sr e.symm

/-! ## 2. Unified `menger_cap` → `Delivers G B r 2` bridges (all with `r ∈ Sink` cap 2) -/

open Classical in
/-- **Universal `menger_doors` theorem for ANY set `D` of empty doors (`k = |D| + 2`).**
    Includes `r` in `Sink` (`cap 2`), every `d ∈ D` (`cap 2`), and odd `N(r)` (`cap 1`).
    Simultaneously covers `d = 2, 3, 4, 5` with ONE proof! -/
theorem menger_doors {B : Board V} {sup : V → Nat} {Pass D : V → Prop}
    (hDr : ∀ v, D v → G.adj v r) (hD0 : ∀ v, D v → B v = 0)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = r ∨ D v ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = r ∨ D w then 2 else 1) else if Pass w then 1 else 0) else 0) < sites G D + 2 := by
  let cs : V → Nat := fun w => if w = r ∨ D w then 2 else 1
  rcases menger_cap (G := G) sup cs Pass Sink (sites G D + 2) sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if D v then (into G m v) / 2 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases vr : v = r
      · subst v; rw [if_pos rfl]
        exact dmono (fun x => by by_cases e : x = r <;> simp [single, e] <;> omega) (lone r (into G m r))
      · rw [if_neg vr]
        by_cases dv : D v
        · rw [if_pos dv]
          exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega)
            (odd_door_delivers (hDr v dv) (into G m v))
        · rw [if_neg dv]
          have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left vr |>.resolve_left dv
          have hle1 : into G m v ≤ 1 := by
            have := cap v hv; dsimp only [cs] at this; rw [if_neg (not_or.2 ⟨vr, dv⟩)] at this; exact this
          rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
          · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
          · rw [h1]
            exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if D v then (into G m v) / 2 else into G m v) else 0) := by
      -- For every vertex `v`, `(if Sink v then into m v else 0) ≤ (if D v then 1 else 0) + (wins at v)`!
      have hle : total G.verts (fun v => if Sink v then into G m v else 0) ≤
          total G.verts (fun v => (if D v then 1 else 0) +
            if Sink v then (if v = r then into G m v else if D v then (into G m v) / 2 else into G m v) else 0) :=
        total_le_total fun v _ => by
          by_cases hv : Sink v
          · rw [if_pos hv, if_pos hv]
            by_cases vr : v = r
            · rw [if_pos vr]; omega
            · rw [if_neg vr]
              by_cases dv : D v
              · rw [if_pos dv, if_pos dv]
                have := cap v hv; dsimp only [cs] at this; rw [if_pos (.inr dv)] at this; omega
              · rw [if_neg dv, if_neg dv]; omega
          · rw [if_neg hv, if_neg hv]; omega
      rw [hit, total_add] at hle
      change sites G D + 2 ≤ sites G D + _ at hle
      omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_hub_door_r`:** `{r (2), d₁ (2), h₂ (3), N_O(r) (1)}`, `k = 5`. -/
theorem menger_hub_door_r {B : Board V} {sup : V → Nat} {Pass : V → Prop} {d₁ h₂ d₂ : V}
    (dr₁ : G.adj d₁ r) (hd₂ : G.adj h₂ d₂) (dr₂ : G.adj d₂ r) (bh₂ : 1 ≤ B h₂)
    (d₁r : d₁ ≠ r) (h₂r : h₂ ≠ r) (ne : d₁ ≠ h₂)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = r ∨ v = d₁ ∨ v = h₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = r ∨ w = d₁ then 2 else if w = h₂ then 3 else 1) else if Pass w then 1 else 0) else 0) < 5 := by
  let cs : V → Nat := fun w => if w = r ∨ w = d₁ then 2 else if w = h₂ then 3 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 5 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if v = d₁ then (into G m v) / 2 else if v = h₂ then (into G m v) / 3 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases vr : v = r
      · subst v; rw [if_pos rfl]
        exact dmono (fun x => by by_cases e : x = r <;> simp [single, e] <;> omega) (lone r (into G m r))
      · rw [if_neg vr]
        by_cases e1 : v = d₁
        · subst e1; rw [if_pos rfl]
          exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (odd_door_delivers dr₁ (into G m v))
        · rw [if_neg e1]
          by_cases e2 : v = h₂
          · subst e2; rw [if_pos rfl]
            have hle3 : into G m v ≤ 3 := by
              have := cap v hv; dsimp only [cs] at this; rw [if_neg (not_or.2 ⟨vr, e1⟩), if_pos rfl] at this; exact this
            by_cases h3 : into G m v = 3
            · rw [h3]
              exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (hub_four_delivers hd₂ dr₂)
            · have : into G m v / 3 = 0 := by omega
              rw [this]; exact ⟨_, .refl _, Nat.zero_le _⟩
          · rw [if_neg e2]
            have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left vr |>.resolve_left e1 |>.resolve_left e2
            have hle1 : into G m v ≤ 1 := by
              have := cap v hv; dsimp only [cs] at this; rw [if_neg (not_or.2 ⟨vr, e1⟩), if_neg e2] at this; exact this
            rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
            · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
            · rw [h1]
              exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if v = d₁ then (into G m v) / 2 else if v = h₂ then (into G m v) / 3 else into G m v) else 0) := by
      have hle : total G.verts (fun v => if Sink v then into G m v else 0) ≤
          total G.verts (fun v => (if v = d₁ then 1 else 0) + (if v = h₂ then 2 else 0) +
            if Sink v then (if v = r then into G m v else if v = d₁ then (into G m v) / 2 else
              if v = h₂ then (into G m v) / 3 else into G m v) else 0) :=
        total_le_total fun v _ => by
          by_cases hv : Sink v
          · rw [if_pos hv, if_pos hv]
            by_cases vr : v = r
            · rw [if_pos vr]; omega
            · rw [if_neg vr]
              by_cases e1 : v = d₁
              · subst e1; rw [if_pos rfl, if_pos rfl, if_neg ne]
                have := cap v hv; dsimp only [cs] at this; rw [if_pos (.inr rfl)] at this; omega
              · rw [if_neg e1, if_neg e1]
                by_cases e2 : v = h₂
                · subst e2; rw [if_pos rfl, if_pos rfl]
                  have := cap v hv; dsimp only [cs] at this; rw [if_neg (not_or.2 ⟨vr, e1⟩), if_pos rfl] at this; omega
                · rw [if_neg e2, if_neg e2]; omega
          · rw [if_neg hv, if_neg hv]; omega
      rw [hit, total_add, total_add, total_ite_eq G.nodup (G.complete d₁), total_ite_eq G.nodup (G.complete h₂)] at hle
      omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_two_hubs_r`:** `{r (2), h₁ (3), h₂ (3), N_O(r) (1)}`, `k = 6`. -/
theorem menger_two_hubs_r {B : Board V} {sup : V → Nat} {Pass : V → Prop} {h₁ d₁ h₂ d₂ : V}
    (hd₁ : G.adj h₁ d₁) (dr₁ : G.adj d₁ r) (bh₁ : 1 ≤ B h₁)
    (hd₂ : G.adj h₂ d₂) (dr₂ : G.adj d₂ r) (bh₂ : 1 ≤ B h₂)
    (h₁r : h₁ ≠ r) (h₂r : h₂ ≠ r) (h₁₂ : h₁ ≠ h₂)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = r ∨ v = h₁ ∨ v = h₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = r then 2 else if w = h₁ ∨ w = h₂ then 3 else 1) else if Pass w then 1 else 0) else 0) < 6 := by
  let cs : V → Nat := fun w => if w = r then 2 else if w = h₁ ∨ w = h₂ then 3 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 6 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if v = h₁ ∨ v = h₂ then (into G m v) / 3 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases vr : v = r
      · subst v; rw [if_pos rfl]
        exact dmono (fun x => by by_cases e : x = r <;> simp [single, e] <;> omega) (lone r (into G m r))
      · rw [if_neg vr]
        by_cases hh : v = h₁ ∨ v = h₂
        · rw [if_pos hh]
          have hle3 : into G m v ≤ 3 := by
            have := cap v hv; dsimp only [cs] at this; rw [if_neg vr, if_pos hh] at this; exact this
          by_cases h3 : into G m v = 3
          · rw [h3]
            rcases hh with rfl | rfl
            · exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (hub_four_delivers hd₁ dr₁)
            · exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (hub_four_delivers hd₂ dr₂)
          · have : into G m v / 3 = 0 := by omega
            rw [this]; exact ⟨_, .refl _, Nat.zero_le _⟩
        · rw [if_neg hh]
          have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left vr |>.resolve_left (fun e => hh (.inl e)) |>.resolve_left (fun e => hh (.inr e))
          have hle1 : into G m v ≤ 1 := by
            have := cap v hv; dsimp only [cs] at this; rw [if_neg vr, if_neg hh] at this; exact this
          rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
          · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
          · rw [h1]
            exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if v = h₁ ∨ v = h₂ then (into G m v) / 3 else into G m v) else 0) := by
      have hle : total G.verts (fun v => if Sink v then into G m v else 0) ≤
          total G.verts (fun v => (if v = h₁ then 2 else 0) + (if v = h₂ then 2 else 0) +
            if Sink v then (if v = r then into G m v else if v = h₁ ∨ v = h₂ then (into G m v) / 3 else into G m v) else 0) :=
        total_le_total fun v _ => by
          by_cases hv : Sink v
          · rw [if_pos hv, if_pos hv]
            by_cases vr : v = r
            · rw [if_pos vr]; omega
            · rw [if_neg vr]
              by_cases e1 : v = h₁
              · subst e1; rw [if_pos rfl, if_neg h₁₂, if_pos (.inl rfl)]
                have := cap v hv; dsimp only [cs] at this; rw [if_neg vr, if_pos (.inl rfl)] at this; omega
              · rw [if_neg e1]
                by_cases e2 : v = h₂
                · subst e2; rw [if_pos rfl, if_pos (.inr rfl)]
                  have := cap v hv; dsimp only [cs] at this; rw [if_neg vr, if_pos (.inr rfl)] at this; omega
                · rw [if_neg e2, if_neg (not_or.2 ⟨e1, e2⟩)]; omega
          · rw [if_neg hv, if_neg hv]; omega
      rw [hit, total_add, total_add, total_ite_eq G.nodup (G.complete h₁), total_ite_eq G.nodup (G.complete h₂)] at hle
      omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_empty_hub`:** `{r (2), h₁ (2), d₁ (1), d₂ (2), N_O(r) (1)}`, `k = 5` (for Case B3). -/
theorem menger_empty_hub {B : Board V} {sup : V → Nat} {Pass : V → Prop} {h₁ d₁ d₂ : V}
    (hd₁ : G.adj h₁ d₁) (dr₁ : G.adj d₁ r) (dr₂ : G.adj d₂ r)
    (h₁r : h₁ ≠ r) (d₁r : d₁ ≠ r) (d₂r : d₂ ≠ r) (hd_ne : h₁ ≠ d₁) (h₁d₂ : h₁ ≠ d₂) (d₁₂ : d₁ ≠ d₂)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = r ∨ v = h₁ ∨ v = d₁ ∨ v = d₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = r ∨ w = h₁ ∨ w = d₂ then 2 else 1) else if Pass w then 1 else 0) else 0) < 5 := by
  let cs : V → Nat := fun w => if w = r ∨ w = h₁ ∨ w = d₂ then 2 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 5 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    -- Pair `{h₁, d₁}` delivers `(into h₁ / 2 + into d₁) / 2` to `r` via `h₁ → d₁ → r`!
    have h_pair : Delivers G (single h₁ (E h₁) ⊞ single d₁ (E d₁)) r ((into G m h₁ / 2 + into G m d₁) / 2) := by
      have s1 : Sink h₁ := (hSink h₁).2 (.inr (.inl rfl))
      have s2 : Sink d₁ := (hSink d₁).2 (.inr (.inr (.inl rfl)))
      have eh : E h₁ = B h₁ + into G m h₁ := by simp only [E, if_pos s1]
      have ed : E d₁ = B d₁ + into G m d₁ := by simp only [E, if_pos s2]
      have p1 : Delivers G (single h₁ (E h₁)) d₁ (into G m h₁ / 2) := by
        rw [eh]
        exact move_one (k := into G m h₁ / 2) hd₁
          (dmono (fun v => by by_cases e : v = h₁ <;> simp [single, e] <;> omega) (lone h₁ (2 * (into G m h₁ / 2))))
      have p2 : Delivers G (single d₁ (E d₁)) d₁ (into G m d₁) := by
        rw [ed]; exact dmono (fun v => by by_cases e : v = d₁ <;> simp [single, e] <;> omega) (lone d₁ (into G m d₁))
      exact move_one (k := (into G m h₁ / 2 + into G m d₁) / 2) dr₁
        (delivers_of_ge (delivers_plus p1 p2) (by omega))
    let S' : V → Prop := fun v => Sink v ∧ v ≠ h₁ ∧ v ≠ d₁
    have h_rest : Delivers G (fun v => if S' v then E v else 0) r
        (total G.verts (fun v => if S' v then (if v = r then into G m v else if v = d₂ then into G m v / 2 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := fun v => if S' v then E v else 0) (S := S') inferInstance fun v hv => ?_
      have hEv : (if S' v then E v else 0) = B v + into G m v := by simp only [if_pos hv, E, if_pos hv.1]
      rw [hEv]
      by_cases vr : v = r
      · subst v; rw [if_pos rfl]
        exact dmono (fun x => by by_cases e : x = r <;> simp [single, e] <;> omega) (lone r (into G m r))
      · rw [if_neg vr]
        by_cases e2 : v = d₂
        · subst e2; rw [if_pos rfl]
          exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (odd_door_delivers dr₂ (into G m v))
        · rw [if_neg e2]
          have hvr : G.adj v r ∧ 1 ≤ B v :=
            ((hSink v).1 hv.1).resolve_left vr |>.resolve_left hv.2.1 |>.resolve_left hv.2.2 |>.resolve_left e2
          have hle1 : into G m v ≤ 1 := by
            have := cap v hv.1; dsimp only [cs] at this; rw [if_neg (not_or.2 ⟨vr, not_or.2 ⟨hv.2.1, e2⟩⟩)] at this; exact this
          rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
          · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
          · rw [h1]
            exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hcomb : Delivers G E r ((into G m h₁ / 2 + into G m d₁) / 2 +
        total G.verts (fun v => if S' v then (if v = r then into G m v else if v = d₂ then into G m v / 2 else into G m v) else 0)) := by
      refine dmono (fun v => ?_) (delivers_plus h_pair h_rest)
      by_cases e1 : v = h₁
      · subst v; have ns : ¬ S' h₁ := fun h => h.2.1 rfl
        simp only [addBoard, single, if_true, if_neg hd_ne, if_neg ns]; omega
      · by_cases e2 : v = d₁
        · subst v; have ns : ¬ S' d₁ := fun h => h.2.2 rfl
          simp only [addBoard, single, if_neg e1, if_true, if_neg ns]; omega
        · by_cases hs : S' v
          · simp only [addBoard, single, if_neg e1, if_neg e2, if_pos hs]; omega
          · simp only [addBoard, single, if_neg e1, if_neg e2, if_neg hs]; omega
    have hge2 : 2 ≤ (into G m h₁ / 2 + into G m d₁) / 2 +
        total G.verts (fun v => if S' v then (if v = r then into G m v else if v = d₂ then into G m v / 2 else into G m v) else 0) := by
      have c_h : into G m h₁ ≤ 2 := by
        have := cap h₁ ((hSink h₁).2 (.inr (.inl rfl))); dsimp only [cs] at this; rw [if_pos (.inr (.inl rfl))] at this; exact this
      have c_d1 : into G m d₁ ≤ 1 := by
        have := cap d₁ ((hSink d₁).2 (.inr (.inr (.inl rfl)))); dsimp only [cs] at this
        rw [if_neg (not_or.2 ⟨d₁r, not_or.2 ⟨hd_ne.symm, d₁₂⟩⟩)] at this; exact this
      have hsplit : total G.verts (fun v => if Sink v then into G m v else 0) =
          into G m h₁ + into G m d₁ + total G.verts (fun v => if S' v then into G m v else 0) := by
        rw [← total_ite_eq G.nodup (G.complete h₁) (into G m h₁),
          ← total_ite_eq G.nodup (G.complete d₁) (into G m d₁), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = h₁
        · subst v; have ns : ¬ S' h₁ := fun h => h.2.1 rfl
          simp only [if_pos ((hSink h₁).2 (.inr (.inl rfl))), if_true, if_neg hd_ne, if_neg ns]; omega
        · by_cases e2 : v = d₁
          · subst v; have ns : ¬ S' d₁ := fun h => h.2.2 rfl
            simp only [if_pos ((hSink d₁).2 (.inr (.inr (.inl rfl)))), if_neg e1, if_true, if_neg ns]; omega
          · by_cases hs : Sink v <;> simp [S', hs, e1, e2]
      have hrest_le : total G.verts (fun v => if S' v then into G m v else 0) ≤
          1 + total G.verts (fun v => if S' v then (if v = r then into G m v else if v = d₂ then into G m v / 2 else into G m v) else 0) := by
        have := total_le_total (xs := G.verts) (f := fun v => if S' v then into G m v else 0)
          (g := fun v => (if v = d₂ then 1 else 0) +
            if S' v then (if v = r then into G m v else if v = d₂ then into G m v / 2 else into G m v) else 0)
          fun v _ => by
            by_cases hs : S' v
            · rw [if_pos hs, if_pos hs]
              by_cases vr : v = r
              · rw [if_pos vr]; omega
              · rw [if_neg vr]
                by_cases e2 : v = d₂
                · subst e2; rw [if_pos rfl, if_pos rfl]
                  have := cap v hs.1; dsimp only [cs] at this; rw [if_pos (.inr (.inr rfl))] at this; omega
                · rw [if_neg e2, if_neg e2]; omega
            · rw [if_neg hs, if_neg hs]; omega
        rw [total_add, total_ite_eq G.nodup (G.complete d₂)] at this
        exact this
      rw [hit] at hsplit
      omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hcomb hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_hub_door_four`:** `{r (2), h₂ (3), d₂ (4), N_O(r) (1)}`, `k = 5`. -/
theorem menger_hub_door_four {B : Board V} {sup : V → Nat} {Pass : V → Prop} {h₂ d₂ : V}
    (hd₂ : G.adj h₂ d₂) (dr₂ : G.adj d₂ r) (bh₂ : 1 ≤ B h₂)
    (h₂r : h₂ ≠ r) (d₂r : d₂ ≠ r) (hd_ne : h₂ ≠ d₂)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = r ∨ v = h₂ ∨ v = d₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = r then 2 else if w = h₂ then 3 else if w = d₂ then 4 else 1) else if Pass w then 1 else 0) else 0) < 5 := by
  let cs : V → Nat := fun w => if w = r then 2 else if w = h₂ then 3 else if w = d₂ then 4 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 5 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have h_pair : Delivers G (single h₂ (E h₂) ⊞ single d₂ (E d₂)) r (((1 + into G m h₂) / 2 + into G m d₂) / 2) := by
      have s1 : Sink h₂ := (hSink h₂).2 (.inr (.inl rfl))
      have s2 : Sink d₂ := (hSink d₂).2 (.inr (.inr (.inl rfl)))
      have eh : E h₂ = B h₂ + into G m h₂ := by simp only [E, if_pos s1]
      have ed : E d₂ = B d₂ + into G m d₂ := by simp only [E, if_pos s2]
      have p1 : Delivers G (single h₂ (E h₂)) d₂ ((1 + into G m h₂) / 2) := by
        rw [eh]
        exact move_one (k := (1 + into G m h₂) / 2) hd₂
          (dmono (fun v => by by_cases e : v = h₂ <;> simp [single, e] <;> omega) (lone h₂ (2 * ((1 + into G m h₂) / 2))))
      have p2 : Delivers G (single d₂ (E d₂)) d₂ (into G m d₂) := by
        rw [ed]; exact dmono (fun v => by by_cases e : v = d₂ <;> simp [single, e] <;> omega) (lone d₂ (into G m d₂))
      exact move_one (k := ((1 + into G m h₂) / 2 + into G m d₂) / 2) dr₂
        (delivers_of_ge (delivers_plus p1 p2) (by omega))
    let S' : V → Prop := fun v => Sink v ∧ v ≠ h₂ ∧ v ≠ d₂
    have h_rest : Delivers G (fun v => if S' v then E v else 0) r
        (total G.verts (fun v => if S' v then into G m v else 0)) := by
      refine delivers_of_sink_sum (B := fun v => if S' v then E v else 0) (S := S') inferInstance fun v hv => ?_
      have hEv : (if S' v then E v else 0) = B v + into G m v := by simp only [if_pos hv, E, if_pos hv.1]
      rw [hEv]
      by_cases vr : v = r
      · subst v
        exact dmono (fun x => by by_cases e : x = r <;> simp [single, e] <;> omega) (lone r (into G m r))
      · have hvr : G.adj v r ∧ 1 ≤ B v :=
          ((hSink v).1 hv.1).resolve_left vr |>.resolve_left hv.2.1 |>.resolve_left hv.2.2
        have hle1 : into G m v ≤ 1 := by
          have := cap v hv.1; dsimp only [cs] at this; rw [if_neg vr, if_neg hv.2.1, if_neg hv.2.2] at this; exact this
        rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
        · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
        · rw [h1]
          exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hcomb : Delivers G E r (((1 + into G m h₂) / 2 + into G m d₂) / 2 +
        total G.verts (fun v => if S' v then into G m v else 0)) := by
      refine dmono (fun v => ?_) (delivers_plus h_pair h_rest)
      by_cases e1 : v = h₂
      · subst v; have ns : ¬ S' h₂ := fun h => h.2.1 rfl
        simp only [addBoard, single, if_true, if_neg hd_ne, if_neg ns]; omega
      · by_cases e2 : v = d₂
        · subst v; have ns : ¬ S' d₂ := fun h => h.2.2 rfl
          simp only [addBoard, single, if_neg e1, if_true, if_neg ns]; omega
        · by_cases hs : S' v
          · simp only [addBoard, single, if_neg e1, if_neg e2, if_pos hs]; omega
          · simp only [addBoard, single, if_neg e1, if_neg e2, if_neg hs]; omega
    have hge2 : 2 ≤ ((1 + into G m h₂) / 2 + into G m d₂) / 2 +
        total G.verts (fun v => if S' v then into G m v else 0) := by
      have c_h : into G m h₂ ≤ 3 := by
        have := cap h₂ ((hSink h₂).2 (.inr (.inl rfl))); dsimp only [cs] at this; rw [if_neg h₂r, if_pos rfl] at this; exact this
      have hsplit : total G.verts (fun v => if Sink v then into G m v else 0) =
          into G m h₂ + into G m d₂ + total G.verts (fun v => if S' v then into G m v else 0) := by
        rw [← total_ite_eq G.nodup (G.complete h₂) (into G m h₂),
          ← total_ite_eq G.nodup (G.complete d₂) (into G m d₂), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = h₂
        · subst v; have ns : ¬ S' h₂ := fun h => h.2.1 rfl
          simp only [if_pos ((hSink h₂).2 (.inr (.inl rfl))), if_true, if_neg hd_ne, if_neg ns]; omega
        · by_cases e2 : v = d₂
          · subst v; have ns : ¬ S' d₂ := fun h => h.2.2 rfl
            simp only [if_pos ((hSink d₂).2 (.inr (.inr (.inl rfl)))), if_neg e1, if_true, if_neg ns]; omega
          · by_cases hs : Sink v <;> simp [S', hs, e1, e2]
      rw [hit] at hsplit
      omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hcomb hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_hub_root`:** `{r (2), h₂ (3), N_O(r) (1)}`, `k = 4`. -/
theorem menger_hub_root {B : Board V} {sup : V → Nat} {Pass : V → Prop} {h₂ d₂ : V}
    (hd₂ : G.adj h₂ d₂) (dr₂ : G.adj d₂ r) (bh₂ : 1 ≤ B h₂) (h₂r : h₂ ≠ r)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = r ∨ v = h₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = r then 2 else if w = h₂ then 3 else 1) else if Pass w then 1 else 0) else 0) < 4 := by
  let cs : V → Nat := fun w => if w = r then 2 else if w = h₂ then 3 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 4 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if v = h₂ then (into G m v) / 3 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases vr : v = r
      · subst v; rw [if_pos rfl]
        exact dmono (fun x => by by_cases e : x = r <;> simp [single, e] <;> omega) (lone r (into G m r))
      · rw [if_neg vr]
        by_cases e2 : v = h₂
        · subst e2; rw [if_pos rfl]
          have hle3 : into G m v ≤ 3 := by
            have := cap v hv; dsimp only [cs] at this; rw [if_neg vr, if_pos rfl] at this; exact this
          by_cases h3 : into G m v = 3
          · rw [h3]
            exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (hub_four_delivers hd₂ dr₂)
          · have : into G m v / 3 = 0 := by omega
            rw [this]; exact ⟨_, .refl _, Nat.zero_le _⟩
        · rw [if_neg e2]
          have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left vr |>.resolve_left e2
          have hle1 : into G m v ≤ 1 := by
            have := cap v hv; dsimp only [cs] at this; rw [if_neg vr, if_neg e2] at this; exact this
          rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
          · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
          · rw [h1]
            exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = r then into G m v else if v = h₂ then (into G m v) / 3 else into G m v) else 0) := by
      have hle : total G.verts (fun v => if Sink v then into G m v else 0) ≤
          total G.verts (fun v => (if v = h₂ then 2 else 0) +
            if Sink v then (if v = r then into G m v else if v = h₂ then (into G m v) / 3 else into G m v) else 0) :=
        total_le_total fun v _ => by
          by_cases hv : Sink v
          · rw [if_pos hv, if_pos hv]
            by_cases vr : v = r
            · rw [if_pos vr]; omega
            · rw [if_neg vr]
              by_cases e2 : v = h₂
              · subst e2; rw [if_pos rfl, if_pos rfl]
                have := cap v hv; dsimp only [cs] at this; rw [if_neg vr, if_pos rfl] at this; omega
              · rw [if_neg e2, if_neg e2]; omega
          · rw [if_neg hv, if_neg hv]; omega
      rw [hit, total_add, total_ite_eq G.nodup (G.complete h₂)] at hle
      omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_odd_root_three`:** `{r (2)} ∪ N_O(r) (3)`, `k = 3`. -/
theorem menger_odd_root_three {B : Board V} {sup : V → Nat} {Pass : V → Prop}
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = r ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = r then 2 else 3) else if Pass w then 1 else 0) else 0) < 3 := by
  let cs : V → Nat := fun w => if w = r then 2 else 3
  rcases menger_cap (G := G) sup cs Pass Sink 3 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = r then into G m v else (1 + into G m v) / 2) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases vr : v = r
      · subst v; rw [if_pos rfl]
        exact dmono (fun x => by by_cases e : x = r <;> simp [single, e] <;> omega) (lone r (into G m r))
      · rw [if_neg vr]
        have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left vr
        exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega)
          (odd_door_delivers hvr.1 (1 + into G m v))
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = r then into G m v else (1 + into G m v) / 2) else 0) := by
      -- Check: `0 → 0 ≤ 0`, `1 → 1 ≤ 2`, `2 → 2 ≤ 2`, `3 → 3 ≤ 4`.
      -- So `3 = ∑ into ≤ 2 * (∑ wins)`, hence `2 ≤ ∑ wins`.
      have hle : total G.verts (fun v => if Sink v then into G m v else 0) ≤
          2 * total G.verts (fun v => if Sink v then (if v = r then into G m v else (1 + into G m v) / 2) else 0) := by
        rw [← total_scale_left]
        refine total_le_total fun v _ => ?_
        by_cases hv : Sink v
        · rw [if_pos hv, if_pos hv]
          by_cases vr : v = r
          · rw [if_pos vr]; omega
          · rw [if_neg vr]; omega
        · rw [if_neg hv, if_neg hv]; omega
      rw [hit] at hle; omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

/-! ## 3. 2-connectedness & region reachability helpers -/

/-- In a 2-connected graph, if `N(W) ⊆ {u, v}` (`r ∉ W`, `u ≠ r`, `v ≠ r`), every `x ∈ W` reaches `u`
    inside `W` (i.e., `∃ t, Join G W x t ∧ G.adj t u`). -/
theorem cut_two_reach (conn : IsKConnected G 2) {W : V → Prop} {x u v : V}
    (hx : W x) (nr : ¬ W r) (vr : v ≠ r)
    (ex : ∀ a b, W a → G.adj a b → ¬ W b → b = u ∨ b = v) :
    ∃ t, Join G W x t ∧ G.adj t u := by
  have two := cutless_of_two (r := r) conn
  obtain ⟨a, b, ha, nb, ab, bv, _⟩ :=
    two (Join G W x) v vr ⟨x, .refl hx⟩ (fun j => nr j.last) (fun _ _ => id)
  have nWb : ¬ W b := fun wb => nb (ha.tail ab wb)
  have bu : b = u := (ex a b ha.last ab nWb).resolve_right bv
  exact ⟨a, ha, bu ▸ ab⟩

open Classical in
/-- Inside a region `R`, either two pairs `a, b ∈ R` deliver `2` pebbles to `t ∉ R`,
    OR there is `X ⊆ R` holding `a, b` with `t ∉ N(X)` and `sites G (Shell G R X) ≤ 1`
    (Note: if `a` or `b` is outside `X`, `X` has `Shell = ∅` so `N_R(X) = ∅`.) -/
theorem reach_two_or_cut {R : V → Prop} {a b t : V} (ha : R a) (hb : R b) (nt : ¬ R t) :
    Can G (onSet R ⊞ single a 2 ⊞ single b 2) (single t 2) ∨
    ∃ X : V → Prop, (∀ v, X v → R v) ∧ (∀ u w, X u → G.adj u w → w ≠ t) ∧
      ((X a ∧ X b ∧ sites G (Shell G R X) ≤ 1) ∨
       ((X a ∨ X b) ∧ sites G (Shell G R X) = 0)) := by
  let U : V → Nat := fun v => (if v = a then 1 else 0) + (if v = b then 1 else 0)
  have onU : ∀ v, 1 ≤ U v → R v := fun v hv => by
    dsimp only [U] at hv
    by_cases ea : v = a
    · exact ea ▸ ha
    · by_cases eb : v = b
      · exact eb ▸ hb
      · simp [ea, eb] at hv
  rcases flow_out (G := G) (R := R) (U := U) (c := t) nt onU with del | ⟨X, not_t, small⟩
  · left
    refine (Can.deliver.2 del).more fun v => ?_
    by_cases rv : R v
    · simp only [loaded, if_pos rv, addBoard, onSet, single, U]
      by_cases ea : v = a
      · subst v; by_cases eb : a = b <;> simp [eb]
      · by_cases eb : v = b
        · subst v; simp [ea]
        · simp [ea, eb]
    · simp only [loaded, if_neg rv]; omega
  · right
    let X' : V → Prop := fun v => X v ∧ R v
    have hsh : sites G (Shell G R X') ≤ sites G (Shell G R X) :=
      sites_mono fun w ⟨nw, rw, u, hu, uw⟩ => ⟨fun hx => nw ⟨hx, rw⟩, rw, u, hu.1, uw⟩
    have hUa : (if X a then 0 else U a) + (if X b then 0 else U b) ≤
        if a = b then 2 * (if X a then 0 else U a) else total G.verts (fun v => if X v then 0 else U v) := by
      by_cases ab : a = b
      · subst ab; simp only [if_true]; omega
      · rw [if_neg ab]
        have h1 : total G.verts (fun v => (if v = a then (if X a then 0 else U a) else 0) +
            (if v = b then (if X b then 0 else U b) else 0)) ≤
            total G.verts (fun v => if X v then 0 else U v) :=
          total_le_total fun v _ => by
            by_cases ea : v = a
            · subst ea; simp [ab]
            · by_cases eb : v = b
              · subst eb; simp [ea]
              · simp [ea, eb]
        rw [total_add, total_ite_eq G.nodup (G.complete a), total_ite_eq G.nodup (G.complete b)] at h1
        exact h1
    have htot_a : (if X a then 0 else U a) ≤ total G.verts (fun v => if X v then 0 else U v) :=
      le_total_of_mem (f := fun v => if X v then 0 else U v) (G.complete a)
    have htot_b : (if X b then 0 else U b) ≤ total G.verts (fun v => if X v then 0 else U v) :=
      le_total_of_mem (f := fun v => if X v then 0 else U v) (G.complete b)
    refine ⟨X', fun _ h => h.2, fun u w hu uw => not_t u w hu.1 uw, ?_⟩
    by_cases xa : X a
    · by_cases xb : X b
      · exact .inl ⟨⟨xa, ha⟩, ⟨xb, hb⟩, by omega⟩
      · have hUb : 1 ≤ U b := by simp [U]
        rw [if_neg xb] at htot_b
        exact .inr ⟨.inl ⟨xa, ha⟩, by omega⟩
    · by_cases xb : X b
      · have hUa' : 1 ≤ U a := by simp [U]
        rw [if_neg xa] at htot_a
        exact .inr ⟨.inr ⟨xb, hb⟩, by omega⟩
      · exfalso
        by_cases ab : a = b
        · subst ab; have : U a = 2 := by simp [U]
          rw [if_neg xa, this] at htot_a; omega
        · rw [if_neg ab, if_neg xa, if_neg xb] at hUa
          have : 1 ≤ U a := by simp [U]
          have : 1 ≤ U b := by simp [U]
          omega

end Seven
#print axioms Seven.escape_of_three_pairs
#print axioms Seven.escape_of_two_pairs
#print axioms Seven.three_hubs_escape
#print axioms Seven.two_exit_paths_or_doors
#print axioms Seven.two_exit_dichotomy
#print axioms Seven.menger_doors
#print axioms Seven.menger_hub_door_r
#print axioms Seven.menger_two_hubs_r
#print axioms Seven.menger_empty_hub
#print axioms Seven.menger_hub_door_four
#print axioms Seven.menger_hub_root
#print axioms Seven.menger_odd_root_three
#print axioms Seven.cut_two_reach
#print axioms Seven.reach_two_or_cut
