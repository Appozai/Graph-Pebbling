import SevenContract

/-! # Universal Fill-Free `e ≥ 2` and Bounded-Defect Section 4 Reduction

Proves universally for all finite 2-connected ecc-3 graphs (ZERO Menger theorem, ZERO brute force):
1. `vertexCut_pair_defeat`: Multi-source vertex-cut defeat via `Prepub.VertexCut.defeat` (`X = ⌈B/2⌉`).
2. `fill_free_evenCount_ne_1`: No fill-free failing donor has `e = 0` (`evenCount ≤ 1`).
3. `fill_free_e1_f4_impossible`: No fill-free failing donor has `e = 1, f ≥ 4`.
4. `fill_free_e1_f3_impossible`: No fill-free failing donor has `e = 1, f = 3, s = 1, δ = 0`.
5. `fill_free_evenCount_ge_3`: Every fill-free board `E` failing 2-delivery with `s ≥ 1` has
   `3 ≤ evenCount G E` (at least 2 non-root even sites, hence `pairSum G E ≥ 3 + δ + s ≥ 4`).
6. `cheap_win_forces_s1_bounded`: Any losing prism board `(A, B)` of mass `≥ 2p` whose
   `B + ⌊A/2⌋` contains a win of cost `≤ 8` satisfies `s = 1`, `k ≥ 1`, `5 ≤ f ≤ 6`,
   `f + j ≤ 6`, `δ ≤ 1`, and at most `10` non-root sites failing to be odd in both `A` and `B`.
-/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Multi-Source Vertex-Cut Defeat & Connectivity Helpers -/

/-- Ceiling-half board `⌈B/2⌉`. -/
def ceilHalf (B : Board V) : Board V := fun v => B v / 2 + B v % 2

/-- **Multi-Source Vertex-Cut Defeat Lemma:**
    If `B` fails to cover target `D` in `H`, then `Prepub.VertexCut.defeat` with `X = ⌈B/2⌉`
    produces a cut `c : Cut H` satisfying
    `part H (inner c) (halfFloor B) + part H (mid H c) (ceilHalf B) + 1 ≤ part H (inner c) D`. -/
theorem vertexCut_pair_defeat {H : Graph V} {B D : Board V}
    (hfail : ¬ CoversDist H B D) :
    ∃ c : Prepub.Cut H,
      Prepub.part H (Prepub.VertexCut.inner c) (halfFloor B) +
        Prepub.part H (Prepub.mid H c) (ceilHalf B) + 1 ≤
      Prepub.part H (Prepub.VertexCut.inner c) D := by
  obtain ⟨c, hdef⟩ := Prepub.VertexCut.defeat hfail (ceilHalf B)
  have hsplit : Prepub.part H (Prepub.VertexCut.inner c) B =
      Prepub.part H (Prepub.VertexCut.inner c) (ceilHalf B) +
      Prepub.part H (Prepub.VertexCut.inner c) (halfFloor B) := by
    unfold Prepub.part mass ceilHalf halfFloor
    rw [← total_add]
    apply total_congr; intro v _
    cases Prepub.VertexCut.inner c v <;> simp <;> omega
  refine ⟨c, by omega⟩

theorem walkAvoid_hits_mid {H : Graph V} (c : Prepub.Cut H) {S : List V} {u v : V}
    (hu : c.a u = true) (hv : Prepub.VertexCut.inner c v = true)
    (hw : WalkAvoid H S u v) :
    ∃ z, z ∉ S ∧ Prepub.mid H c z = true := by
  induction hw with
  | @refl x hx =>
    have hbx : c.b x = true := c.closed x x hu (.inl rfl)
    simp [Prepub.VertexCut.inner, hbx] at hv
  | @step x y w hx hadj hrest ih =>
    by_cases hay : c.a y = true
    · exact ih hay hv
    · have hby : c.b y = true := c.closed x y hu (.inr hadj)
      have hy_not : y ∉ S := by
        cases hrest with | refl h => exact h | step h _ _ => exact h
      have hay_f : c.a y = false := by cases h : c.a y <;> simp_all
      exact ⟨y, hy_not, by simp [Prepub.mid, hay_f, hby]⟩

theorem mid_b {H : Graph V} {c : Prepub.Cut H} {z : V} (h : Prepub.mid H c z = true) : c.b z = true := by
  simp [Prepub.mid] at h; exact h.1

theorem mid_a {H : Graph V} {c : Prepub.Cut H} {z : V} (h : Prepub.mid H c z = true) : c.a z = false := by
  simp [Prepub.mid] at h; exact h.2

theorem mid_not_inner {H : Graph V} {c : Prepub.Cut H} {z : V}
    (hm : Prepub.mid H c z = true) (hi : Prepub.VertexCut.inner c z = true) : False := by
  have hb := mid_b hm; simp [Prepub.VertexCut.inner, hb] at hi

theorem part_add_board (H : Graph V) (P : V → Bool) (A B : Board V) :
    Prepub.part H P (addBoard A B) = Prepub.part H P A + Prepub.part H P B := by
  unfold Prepub.part mass addBoard
  rw [← total_add]
  apply total_congr; intro v _; cases P v <;> simp

theorem cut_mid_ge_two (hk : IsKConnected G 2) (c : Prepub.Cut G) {u v : V}
    (hu : c.a u = true) (hv : Prepub.VertexCut.inner c v = true) :
    ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ Prepub.mid G c z₁ = true ∧ Prepub.mid G c z₂ = true := by
  have hw0 := hk.2 [] (by simp) u v (by simp) (by simp)
  obtain ⟨z₁, _, hz1⟩ := walkAvoid_hits_mid c hu hv hw0
  have huz1 : u ≠ z₁ := fun h => by have := mid_a (h ▸ hz1); simp [hu] at this
  have hvz1 : v ≠ z₁ := fun h => mid_not_inner (h ▸ hz1) hv
  have hw1 := hk.2 [z₁] (by simp) u v (by simp [huz1]) (by simp [hvz1])
  obtain ⟨z₂, hz2_not, hz2⟩ := walkAvoid_hits_mid c hu hv hw1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2_not
  exact ⟨z₁, z₂, Ne.symm hz2_not, hz1, hz2⟩

theorem walkAvoid_to_off_walkLen (Ban : V → Prop) [DecidablePred Ban]
    {S : List V} (hsub : ∀ x, Ban x → x ∈ S) {u v : V} (hw : WalkAvoid G S u v) :
    ∃ k, WalkLen (off G Ban) u v k := by
  induction hw with
  | refl _ => exact ⟨0, .refl _⟩
  | @step x y z hx hadj hrest ih =>
    obtain ⟨k, hwk⟩ := ih
    have hnx : ¬ Ban x := fun h => hx (hsub x h)
    have hy : y ∉ S := by cases hrest with | refl h => exact h | step h _ _ => exact h
    have hny : ¬ Ban y := fun h => hy (hsub y h)
    exact ⟨k + 1, .step ⟨hadj, hnx, hny⟩ hwk⟩

/-- Helper: `part G P (single z k) = if P z = true then k else 0`. -/
theorem part_single (H : Graph V) (P : V → Bool) (z : V) (k : Nat) :
    Prepub.part H P (single z k) = if P z = true then k else 0 := by
  unfold Prepub.part mass single
  have h1 : total H.verts (fun v => if P v = true then (if v = z then k else 0) else 0) =
      total H.verts (fun v => if v = z then (if P z = true then k else 0) else 0) :=
    total_congr fun v _ => by
      by_cases h : v = z
      · subst v; by_cases hp : P z = true <;> simp [hp]
      · by_cases hp : P v = true <;> simp [h, hp]
  rw [h1, total_ite_eq H.nodup (H.complete z)]

/-- Helper: extract a simple vertex list from any `WalkLen (off G Ban) a tgt m` along with
    delivery from `2_z + 1_{vs \ {z}}` to `tgt` and both prefix/suffix walk-length bounds! -/
theorem walk_off_to_list (Ban : V → Prop) [DecidablePred Ban] (tgt : V) :
    ∀ {m : Nat} {a : V}, WalkLen (off G Ban) a tgt m →
      ∃ vs : List V,
        (∀ z ∈ vs, z ≠ tgt ∧ ¬ Ban z ∧
          ∃ m₁ m₂, m₁ + m₂ ≤ m ∧ WalkLen (off G Ban) a z m₁ ∧ WalkLen (off G Ban) z tgt m₂) ∧
        (a ≠ tgt → a ∈ vs) ∧
        (∀ z ∈ vs, z ≠ a →
          ∃ m₁ m₂, 0 < m₁ ∧ m₁ + m₂ ≤ m ∧ WalkLen (off G Ban) a z m₁ ∧ WalkLen (off G Ban) z tgt m₂) ∧
        (∀ z ∈ vs, Delivers G (fun x => if x = z then 2 else if x ∈ vs ∧ (z ≠ a → x ≠ a) then 1 else 0) tgt 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro a hwa
    cases hwa with
    | refl =>
      exact ⟨[], by simp, fun h => (h rfl).elim, by simp, by simp⟩
    | @step _ b _ m' hab hbr =>
      by_cases hat : a = tgt
      · subst a; exact ⟨[], by simp, fun h => (h rfl).elim, by simp, by simp⟩
      have hab_G : G.adj a b := hab.1
      have hna : ¬ Ban a := hab.2.1
      have hnb : ¬ Ban b := hab.2.2
      have hab_ne : a ≠ b := fun h => G.irrefl a (h ▸ hab_G)
      obtain ⟨vs, hvs_prop, hb_mem, hvs_lt, hvs_del⟩ := ihm m' (by omega) hbr
      by_cases ha_vs : a ∈ vs
      · obtain ⟨_, _, _, m₂, hm12, _, hwa''⟩ := hvs_prop a ha_vs
        obtain ⟨vs', h1, h2, h3, h4⟩ := ihm m₂ (by omega) hwa''
        refine ⟨vs',
          fun z hz => let ⟨h1a, h1b, p, q, hpq, hp, hq⟩ := h1 z hz; ⟨h1a, h1b, p, q, by omega, hp, hq⟩,
          h2,
          fun z hz hza => let ⟨p, q, hp0, hpq, hp, hq⟩ := h3 z hz hza; ⟨p, q, hp0, by omega, hp, hq⟩,
          h4⟩
      · refine ⟨a :: vs, ?_, fun _ => List.mem_cons_self, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with hza | hz'
          · subst z
            exact ⟨hat, hna, 0, m' + 1, by omega, .refl _, .step hab hbr⟩
          · obtain ⟨h1, h2, p, q, hpq, hp, hq⟩ := hvs_prop z hz'
            exact ⟨h1, h2, p + 1, q, by omega, .step hab hp, hq⟩
        · intro z hz hza
          rcases List.mem_cons.mp hz with hza' | hz'
          · exact (hza hza').elim
          · obtain ⟨_, _, p, q, hpq, hp, hq⟩ := hvs_prop z hz'
            exact ⟨p + 1, q, by omega, by omega, .step hab hp, hq⟩
        · intro z hz
          rcases List.mem_cons.mp hz with hza | hz'
          · subst z
            by_cases hbt : b = tgt
            · subst b
              refine delivers_mono G ?_ (parcel hab_G 1)
              intro x; by_cases hxa : x = a
              · subst x; simp [single]
              · simp [single, hxa]
            · have hb_in : b ∈ vs := hb_mem hbt
              let B0 : Board V := fun x => if x = a then 2 else if x ∈ a :: vs ∧ (a ≠ a → x ≠ a) then 1 else 0
              have hs : Step G B0 (hop B0 a b) := hop_step hab_G (by simp [B0])
              have hle : leBoard (fun x => if x = b then 2 else if x ∈ vs ∧ (b ≠ b → x ≠ b) then 1 else 0) (hop B0 a b) := by
                intro x
                by_cases hxb : x = b
                · subst x; simp [hop, hab_ne.symm, B0, hb_in]
                by_cases hxa : x = a
                · subst x; simp [hxb, ha_vs]
                · by_cases hxv : x ∈ vs <;> simp [hop, hxa, hxb, B0, hxv]
              obtain ⟨F, hrF, hFt⟩ := delivers_mono G hle (hvs_del b hb_in)
              exact ⟨F, reach_head hs hrF, hFt⟩
          · refine delivers_mono G ?_ (hvs_del z hz')
            intro x
            by_cases hxz : x = z
            · simp [hxz]
            · by_cases hxv : x ∈ vs
              · have hxa : x ≠ a := fun h => ha_vs (h ▸ hxv)
                by_cases hcond : z ≠ b → x ≠ b <;> simp [hxz, hxv, hxa, hcond] <;> split <;> omega
              · simp [hxz, hxv]

/-- Helper: shortest walk in `off G Ban` from `S` to `T` delivers `1` to some `t ∈ T` from
    some `s ∈ S` using `2_s + 1` on strictly internal vertices avoiding `S ∪ T ∪ Ban`! -/
theorem shortest_walk_off_ST (Ban S T : V → Prop) [DecidablePred Ban] [DecidablePred S] [DecidablePred T]
    (hdisj : ∀ x, S x → ¬ T x)
    (hex : ∃ k s t, S s ∧ T t ∧ WalkLen (off G Ban) s t k) :
    ∃ s t : V, ∃ mid : List V, S s ∧ T t ∧
      (∀ z ∈ mid, ¬ S z ∧ ¬ T z ∧ ¬ Ban z) ∧
      Delivers G (fun x => if x = s then 2 else if x ∈ mid then 1 else 0) t 1 := by
  obtain ⟨k, ⟨s, t, hSs, hTt, hwk⟩, hmin⟩ :=
    nat_least (fun k => ∃ s t, S s ∧ T t ∧ WalkLen (off G Ban) s t k) hex
  have hst : s ≠ t := fun h => hdisj s hSs (h ▸ hTt)
  obtain ⟨vs, hvs_prop, hs_mem, hvs_lt, hvs_del⟩ := walk_off_to_list Ban t hwk
  let mid : List V := vs.filter (fun z => decide (z ≠ s))
  refine ⟨s, t, mid, hSs, hTt, ?_, ?_⟩
  · intro z hz
    have hz' := List.mem_filter.mp hz
    have hzs : z ≠ s := by simpa using hz'.2
    obtain ⟨hzt, hnb, _⟩ := hvs_prop z hz'.1
    obtain ⟨m₁, m₂, hm1_pos, hm12, hw1, hw2⟩ := hvs_lt z hz'.1 hzs
    have hm2_pos : 0 < m₂ := by
      cases hw2 with
      | refl => exact (hzt rfl).elim
      | step _ _ => omega
    refine ⟨fun hSz => hmin m₂ (by omega) ⟨z, t, hSz, hTt, hw2⟩,
            fun hTz => hmin m₁ (by omega) ⟨s, z, hSs, hTz, hw1⟩,
            hnb⟩
  · refine delivers_mono G ?_ (hvs_del s (hs_mem hst))
    intro x
    by_cases hxs : x = s
    · simp [hxs]
    · by_cases hxv : x ∈ vs
      · have hxm : x ∈ mid := List.mem_filter.mpr ⟨hxv, by simp [hxs]⟩
        simp [hxs, hxv, hxm]
      · simp [hxs, hxv]

/-- `e_E = 0` (`evenCount G E ≤ 1`) is IMPOSSIBLE for any 2-connected graph `G` and any board `E`
    with `2 ≤ pairSum G E` failing 2-delivery. -/
theorem fill_free_evenCount_ne_1 (hk : IsKConnected G 2) {E : Board V}
    (hEr : E r = 0) (he1 : evenCount G E ≤ 1) (hf2 : 2 ≤ pairSum G E)
    (hfail : ¬ Delivers G E r 2) : False := by
  have hodd_nonr : ∀ v, v ≠ r → E v % 2 = 1 := by
    intro v hvr
    apply Classical.byContradiction; intro hev
    have hev0 : E v % 2 = 0 := by omega
    have h2 : 2 ≤ evenCount G E := by
      unfold evenCount
      have hle : total G.verts (fun x => (if x = r then 1 else 0) + (if x = v then 1 else 0)) ≤
          total G.verts (fun x => if E x % 2 = 0 then 1 else 0) := by
        apply total_le_total; intro x _
        by_cases h1 : x = r
        · subst x; simp [hvr.symm, hEr]
        by_cases h2 : x = v
        · subst x; simp [h1, hev0]
        · simp [h1, h2]
      rw [total_add, total_ite_eq G.nodup (G.complete r) 1,
        total_ite_eq G.nodup (G.complete v) 1] at hle
      omega
    omega
  have hnc : ¬ CoversDist G E (single r 2) := fun hc =>
    hfail (delivers_iff_coversDist_single.mpr hc)
  obtain ⟨c, hdef⟩ := vertexCut_pair_defeat hnc
  rw [part_single] at hdef
  have hrin : Prepub.VertexCut.inner c r = true := by
    cases h : Prepub.VertexCut.inner c r <;> simp [h] at hdef ⊢ <;> omega
  rw [if_pos hrin] at hdef
  have hex_x : ∃ x, c.a x = true := by
    apply Classical.byContradiction; intro hno
    have hca_f : ∀ v, c.a v = false := fun v => by
      cases h : c.a v
      · rfl
      · exact (hno ⟨v, h⟩).elim
    have hsum : pairSum G E ≤
        Prepub.part G (Prepub.VertexCut.inner c) (halfFloor E) +
        Prepub.part G (Prepub.mid G c) (ceilHalf E) := by
      unfold pairSum Prepub.part mass halfFloor ceilHalf
      rw [← total_add]
      apply total_le_total; intro v _
      have ha := hca_f v
      cases hb : c.b v <;> simp [Prepub.VertexCut.inner, Prepub.mid, ha, hb] <;> omega
    omega
  obtain ⟨x, hxa⟩ := hex_x
  obtain ⟨z₁, z₂, hz12, hz1, hz2⟩ := cut_mid_ge_two hk c hxa hrin
  have hz1r : z₁ ≠ r := fun h => mid_not_inner (h ▸ hz1) hrin
  have hz2r : z₂ ≠ r := fun h => mid_not_inner (h ▸ hz2) hrin
  have h2mid : 2 ≤ Prepub.part G (Prepub.mid G c) (ceilHalf E) := by
    unfold Prepub.part mass ceilHalf
    have hle : total G.verts (fun v => (if v = z₁ then 1 else 0) + (if v = z₂ then 1 else 0)) ≤
        total G.verts (fun v => if Prepub.mid G c v = true then E v / 2 + E v % 2 else 0) := by
      apply total_le_total; intro v _
      by_cases h1 : v = z₁
      · subst v; have := hodd_nonr z₁ hz1r; simp [hz1, hz12]; omega
      by_cases h2 : v = z₂
      · subst v; have := hodd_nonr z₂ hz2r; simp [hz2, h1]; omega
      · simp [h1, h2]
    rw [total_add, total_ite_eq G.nodup (G.complete z₁) 1,
      total_ite_eq G.nodup (G.complete z₂) 1] at hle
    omega
  omega

/-! ## 2. Universal Two-Layer Zero-Barrier Lemma (`two_layer_zero_barrier_loses`) -/

/-- **Universal Two-Layer Zero-Barrier Lemma (all finite graphs):**
    If `T` has `T r = 0`, `T x = 7` (`3` pairs on one site `x ≠ r`), `T v ≤ 1` for all `v ≠ x`,
    and two disjoint zero barriers `Z₁, Z₂` (`T = 0` on `Z₁ ∪ Z₂`) separate `A₁ ∋ x` from
    `A₂ ∋ r` (with `N(A₁) ⊆ A₁ ∪ Z₁` and `N(A₂) ⊆ A₂ ∪ Z₂`), then `¬ Solves G T r`! -/
theorem two_layer_zero_barrier_loses {T : Board V} {x : V}
    (hTr : T r = 0) (hTx : T x = 7) (hTle1 : ∀ v, v ≠ x → T v ≤ 1)
    (A₁ Z₁ A₂ Z₂ : V → Prop) [DecidablePred A₁] [DecidablePred Z₁]
    [DecidablePred A₂] [DecidablePred Z₂]
    (hA1x : A₁ x) (hA2r : A₂ r)
    (hZ1_0 : ∀ v, Z₁ v → T v = 0) (hZ2_0 : ∀ v, Z₂ v → T v = 0)
    (hA1_disj : ∀ v, A₁ v → ¬ Z₁ v ∧ ¬ Z₂ v ∧ v ≠ r)
    (hZ1_disj : ∀ v, Z₁ v → ¬ Z₂ v ∧ v ≠ r)
    (hA2_disj : ∀ v, A₂ v → ¬ A₁ v ∧ ¬ Z₁ v ∧ ¬ Z₂ v)
    (hN1 : ∀ u v, A₁ u → G.adj u v → A₁ v ∨ Z₁ v)
    (hN2 : ∀ u v, A₂ v → G.adj u v → A₂ u ∨ Z₂ u) :
    ¬ Solves G T r := by
  intro hwin
  obtain ⟨m, fm, _⟩ := sourced_flow hwin
  have hedge := fm.adj
  have hstop := fm.stop
  have hbal := fm.bal
  have hhit : 1 ≤ into G m r := by have := fm.hit; omega
  let S1 : V → Prop := fun v => A₁ v ∨ Z₁ v
  let S2 : V → Prop := fun v => ¬ S1 v
  have hx_S1 : S1 x := Or.inl hA1x
  have hr_S2 : S2 r := fun h => by
    rcases h with h1 | h1
    · exact (hA1_disj r h1).2.2 rfl
    · exact (hZ1_disj r h1).2 rfl
  -- Step 1: `flow_cut_strong` on `S1` (`A₁ ∪ Z₁`):
  -- `cutOut m S1 + ∑_{v ∈ S1, T v = 0} out m v ≤ cutIn m S1 + ∑_{v ∈ S1} T v / 2`!
  have hS1_nr : ∀ v, S1 v → v ≠ r := fun v hv => by
    rcases hv with h1 | h1
    · exact (hA1_disj v h1).2.2
    · exact (hZ1_disj v h1).2
  have hfc1 : cutOut G m S1 + total G.verts (fun v => if S1 v ∧ T v = 0 then outOf G m v else 0) ≤
      cutIn G m S1 + total G.verts (fun v => if S1 v then T v / 2 else 0) := by
    have hcons := sum_out_add_cutIn (G := G) m S1
    have hpt : total G.verts (fun v => if S1 v then outOf G m v else 0) +
        total G.verts (fun v => if S1 v ∧ T v = 0 then outOf G m v else 0) ≤
        total G.verts (fun v => if S1 v then into G m v else 0) +
        total G.verts (fun v => if S1 v then T v / 2 else 0) := by
      rw [← total_add, ← total_add]
      apply total_le_total; intro v _
      by_cases hS1v : S1 v
      · have hb := hbal v (hS1_nr v hS1v)
        by_cases hT0 : T v = 0
        · simp [hS1v, hT0]; omega
        · simp [hS1v, hT0]; omega
      · simp [hS1v]
    omega
  have hS1_half : total G.verts (fun v => if S1 v then T v / 2 else 0) = 3 := by
    have hcon : total G.verts (fun v => if S1 v then T v / 2 else 0) =
        total G.verts (fun v => if v = x then 3 else 0) :=
      total_congr fun v _ => by
        by_cases hvx : v = x
        · subst v; simp [hx_S1, hTx]
        · have := hTle1 v hvx
          by_cases h : S1 v <;> simp [h, hvx] <;> omega
    rw [hcon, total_ite_eq G.nodup (G.complete x) 3]
  have hZ1_le_zero : total G.verts (fun v => if Z₁ v then outOf G m v else 0) ≤
      total G.verts (fun v => if S1 v ∧ T v = 0 then outOf G m v else 0) := by
    apply total_le_total; intro v _
    by_cases h : Z₁ v
    · simp [h, S1, hZ1_0 v h]
    · simp [h]
  -- Step 2: Sum `out(v) + [Z₂ v]*out(v) + [v = r]*into(r) ≤ into(v)` over `v ∈ S2`:
  -- yields `cutOut m S2 + ∑_{Z₂} out + into(r) ≤ cutIn m S2`!
  have hS2_sum :
      total G.verts (fun v => if S2 v then outOf G m v else 0) +
      total G.verts (fun v => if Z₂ v then outOf G m v else 0) +
      into G m r ≤
      total G.verts (fun v => if S2 v then into G m v else 0) := by
    have hr_term : into G m r = total G.verts (fun v => if v = r then into G m r else 0) :=
      (total_ite_eq G.nodup (G.complete r) (into G m r)).symm
    rw [hr_term, ← total_add, ← total_add]
    apply total_le_total; intro v _
    by_cases hS2v : S2 v
    · by_cases hvr : v = r
      · subst v
        have hnrZ2 : ¬ Z₂ r := by
          intro hz; exact (hA2_disj r hA2r).2.2 hz
        have hor0 : outOf G m r = 0 := total_zero_of_all_zero fun b _ => hstop b
        simp [hS2v, hnrZ2, hor0]
      · have hbv := hbal v hvr
        have hvx : v ≠ x := fun h => hS2v (h ▸ hx_S1)
        have hTv1 := hTle1 v hvx
        by_cases hZ2v : Z₂ v
        · have hTv0 := hZ2_0 v hZ2v
          simp [hS2v, hZ2v, hvr]; omega
        · simp [hS2v, hZ2v, hvr]; omega
    · have hnZ2 : ¬ Z₂ v := fun hz => hS2v (fun hs => by
        rcases hs with h1 | h1
        · exact (hA1_disj v h1).2.1 hz
        · exact (hZ1_disj v h1).1 hz)
      have hvr : v ≠ r := fun h => hS2v (h ▸ hr_S2)
      simp [hS2v, hnZ2, hvr]
  have hS2_io := sum_out_add_cutIn (G := G) m S2
  have hS2_cut : cutOut G m S2 + total G.verts (fun v => if Z₂ v then outOf G m v else 0) +
      into G m r ≤ cutIn G m S2 := by omega
  -- Step 3: Complement duality `cutOut m S1 = cutIn m S2` and `cutIn m S1 = cutOut m S2`!
  have hco1 : cutOut G m S1 = cutIn G m S2 := by
    unfold cutOut cutIn
    apply total_congr; intro u _
    by_cases h1 : S1 u <;> simp [S2, h1]
  have hci1 : cutIn G m S1 = cutOut G m S2 := by
    unfold cutOut cutIn
    apply total_congr; intro u _
    by_cases h1 : S1 u
    · simp [S2, h1]
    · simp only [S2, h1, not_false_eq_true, ↓reduceIte]
      apply total_congr; intro v _
      by_cases h2 : S1 v <;> simp [h2]
  -- Step 4: Every arc leaving `S1` starts in `Z₁` (since `N(A₁) ⊆ S1`), so `cutOut m S1 ≤ ∑_{Z₁} out`!
  have hcut1_le_Z1 : cutOut G m S1 ≤ total G.verts (fun v => if Z₁ v then outOf G m v else 0) := by
    unfold cutOut outOf
    apply total_le_total; intro u _
    by_cases hZ1u : Z₁ u
    · simp only [if_pos hZ1u]
      by_cases hS1u : S1 u
      · simp only [if_pos hS1u]
        apply total_le_total; intro v _; split <;> omega
      · simp [hS1u]
    · simp only [if_neg hZ1u]
      by_cases hS1u : S1 u
      · simp only [if_pos hS1u]
        have hA1u : A₁ u := hS1u.resolve_right hZ1u
        apply Nat.le_of_eq
        apply total_zero_of_all_zero; intro v _
        by_cases h2 : ¬ S1 v
        · simp only [if_pos h2]
          by_cases hpos : 0 < m u v
          · exact (h2 (hN1 u v hA1u (hedge u v hpos))).elim
          · omega
        · simp [h2]
      · simp [hS1u]
  -- Step 5: `A₂` flow balance gives `into(r) ≤ cutIn m A₂ ≤ ∑_{Z₂} out`!
  have hA2_sum :
      total G.verts (fun v => if A₂ v then outOf G m v else 0) + into G m r ≤
      total G.verts (fun v => if A₂ v then into G m v else 0) := by
    have hr_term : into G m r = total G.verts (fun v => if v = r then into G m r else 0) :=
      (total_ite_eq G.nodup (G.complete r) (into G m r)).symm
    rw [hr_term, ← total_add]
    apply total_le_total; intro v _
    by_cases hA2v : A₂ v
    · by_cases hvr : v = r
      · subst v
        have hor0 : outOf G m r = 0 := total_zero_of_all_zero fun b _ => hstop b
        simp [hA2v, hor0]
      · have hbv := hbal v hvr
        have hvx : v ≠ x := fun h => (hA2_disj v hA2v).1 (h ▸ hA1x)
        have hTv1 := hTle1 v hvx
        simp [hA2v, hvr]; omega
    · have hvr : v ≠ r := fun h => hA2v (h ▸ hA2r)
      simp [hA2v, hvr]
  have hA2_io := sum_out_add_cutIn (G := G) m A₂
  have hcutA2_le_Z2 : cutIn G m A₂ ≤ total G.verts (fun v => if Z₂ v then outOf G m v else 0) := by
    unfold cutIn outOf
    apply total_le_total; intro u _
    by_cases hZ2u : Z₂ u
    · simp only [if_pos hZ2u]
      by_cases hnA2u : ¬ A₂ u
      · simp only [if_pos hnA2u]
        apply total_le_total; intro v _; split <;> omega
      · simp [hnA2u]
    · simp only [if_neg hZ2u]
      by_cases hnA2u : ¬ A₂ u
      · simp only [if_pos hnA2u]
        apply Nat.le_of_eq
        apply total_zero_of_all_zero; intro v _
        by_cases hA2v : A₂ v
        · simp only [if_pos hA2v]
          by_cases hpos : 0 < m u v
          · rcases hN2 u v hA2v (hedge u v hpos) with hA2u | hZ2u'
            · exact (hnA2u hA2u).elim
            · exact (hZ2u hZ2u').elim
          · omega
        · simp [hA2v]
      · simp [hnA2u]
  -- Combine all 5 steps: `2 + 1 + 1 ≤ 3`!
  rw [hS1_half] at hfc1
  omega

/-! ## 3. Universal Exclusion of `e_E = 1` (`f_E = 3` and `f_E ≥ 4`) -/

/-- Helper: in `e_E = 1`, `E` fill-free, `f_E = 3`, `s = 1`, `δ = 0` (`p = n`), `E` cannot fail
    2-delivery! Uses three calls to `vertexCut_pair_defeat`/`vertexCut_deliver_defeat` plus
    `two_layer_zero_barrier_loses` (ZERO Menger theorem!). -/
theorem fill_free_e1_f3_impossible (d : Within G r) (hk : IsKConnected G 2)
    {E : Board V} (up : HasRootedUpper G r 1 G.order)
    (hEr : E r = 0)
    (hff : ∀ x y, 2 ≤ E x → G.adj x y → E y % 2 = 1)
    {w : V} (hwr : w ≠ r) (hEw0 : E w = 0)
    (hodd : ∀ v, v ≠ r → v ≠ w → E v % 2 = 1)
    (hf3 : pairSum G E = 3)
    (hno4 : ∀ W, leBoard W E → mass G W ≤ 4 → ¬ Solves G W r)
    (hfail : ¬ Delivers G E r 2) : False := by
  classical
  obtain ⟨L, _, _⟩ := Prepub.Prism.build r d hk
  -- First show `G.adj w r` (every pair site is in `D_3`, its `D_2`-neighbor's `D_1`-neighbor is `w`)!
  have hwr_adj : G.adj w r := by
    have hex_x : ∃ x, 2 ≤ E x := by
      apply Classical.byContradiction; intro hno
      have h0 : pairSum G E = 0 := total_zero_of_all_zero fun v _ => by
        have : ¬ (2 ≤ E v) := fun h => hno ⟨v, h⟩; omega
      omega
    obtain ⟨x, hx2⟩ := hex_x
    have hd3 : L.d x = 3 := by
      have hbd := L.bound x
      by_cases h0 : L.d x = 0
      · rw [d0_iff.mp h0] at hx2; omega
      by_cases h1 : L.d x = 1
      · have := hff x r hx2 (adj_r_of_d1 h1); omega
      by_cases h2 : L.d x = 2
      · obtain ⟨v, hxv, hdv⟩ := L.down x (by omega)
        have hv_odd := hff x v hx2 hxv
        have hvr := adj_r_of_d1 (L := L) (w := v) (by omega)
        have hleW : leBoard (addBoard (single x 2) (single v 1)) E := fun z => by
          have hne : x ≠ v := fun h => G.irrefl x (h ▸ hxv)
          by_cases h1 : z = x
          · subst z; simp [addBoard, single, hne]; omega
          by_cases h2 : z = v
          · subst z; simp [addBoard, single, h1]; omega
          · simp [addBoard, single, h1, h2]
        have hmW : mass G (addBoard (single x 2) (single v 1)) ≤ 4 := by
          rw [mass_add, mass_single, mass_single]; omega
        exact (hno4 _ hleW hmW (win_cost3 hxv hvr)).elim
      · omega
    obtain ⟨u, hxu, hdu⟩ := L.down x (by omega)
    have hu_odd := hff x u hx2 hxu
    obtain ⟨w', huw', hdw'⟩ := L.down u (by omega)
    have hw'r := adj_r_of_d1 (L := L) (w := w') (by omega)
    have hw'r_ne : w' ≠ r := fun h => G.irrefl r (h ▸ hw'r)
    have hw'_eq : w' = w := by
      apply Classical.byContradiction; intro hne
      have hw'_odd := hodd w' hw'r_ne hne
      have hxw' : x ≠ w' := fun h => by subst h; omega
      have hxu_ne : x ≠ u := fun h => G.irrefl x (h ▸ hxu)
      have huw'_ne : u ≠ w' := fun h => G.irrefl u (h ▸ huw')
      have hleW : leBoard (addBoard (addBoard (single x 2) (single u 1)) (single w' 1)) E := fun z => by
        by_cases h1 : z = x
        · subst z; simp [addBoard, single, hxu_ne, hxw']; omega
        by_cases h2 : z = u
        · subst z; simp [addBoard, single, h1, huw'_ne]; omega
        by_cases h3 : z = w'
        · subst z; simp [addBoard, single, h1, h2]; omega
        · simp [addBoard, single, h1, h2, h3]
      have hmW : mass G (addBoard (addBoard (single x 2) (single u 1)) (single w' 1)) ≤ 4 := by
        rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega
      exact (hno4 _ hleW hmW (win_cost4 hxu huw' hw'r)).elim
    rw [← hw'_eq]; exact hw'r
  -- Step 1: Apply `vertexCut_pair_defeat` to `(E, single r 2)` -> `mid c₁ = {w, h}`, ALL pairs in `c₁.a`!
  have hnc1 : ¬ CoversDist G E (single r 2) := fun hc => hfail (delivers_iff_coversDist_single.mpr hc)
  obtain ⟨c₁, hdef1⟩ := vertexCut_pair_defeat hnc1
  rw [part_single] at hdef1
  have hr_in1 : Prepub.VertexCut.inner c₁ r = true := by
    cases h : Prepub.VertexCut.inner c₁ r <;> simp [h] at hdef1 ⊢ <;> omega
  rw [if_pos hr_in1] at hdef1
  -- Some pair site `x0` lies in `c₁.a` (since `part (inner c₁) + part (mid c₁) ≤ 1 < 3`)
  have hex_a1 : ∃ x, c₁.a x = true := by
    apply Classical.byContradiction; intro hno
    have hca_f : ∀ v, c₁.a v = false := fun v => by
      cases h : c₁.a v; rfl; exact (hno ⟨v, h⟩).elim
    have hsum : pairSum G E ≤
        Prepub.part G (Prepub.VertexCut.inner c₁) (halfFloor E) +
        Prepub.part G (Prepub.mid G c₁) (ceilHalf E) := by
      unfold pairSum Prepub.part mass halfFloor ceilHalf
      rw [← total_add]
      apply total_le_total; intro v _
      have ha := hca_f v
      cases hb : c₁.b v <;> simp [Prepub.VertexCut.inner, Prepub.mid, ha, hb] <;> omega
    omega
  obtain ⟨xa1, hxa1⟩ := hex_a1
  obtain ⟨z₁, z₂, hz12, hz1_m, hz2_m⟩ := cut_mid_ge_two hk c₁ hxa1 hr_in1
  -- Extract `h ∈ mid c₁` (`h ≠ w, h ≠ r`), `w ∈ mid c₁`, `mid c₁ ⊆ {w, h}`, `E h = 1`, `∀ x, 2 ≤ E x → c₁.a x = true`!
  have hm_ne_r : ∀ v, Prepub.mid G c₁ v = true → v ≠ r :=
    fun v hv hvr => mid_not_inner (hvr ▸ hv) hr_in1
  have hmid1_ge : ∀ v, Prepub.mid G c₁ v = true → v ≠ w → ceilHalf E v ≤ Prepub.part G (Prepub.mid G c₁) (ceilHalf E) := by
    intro v hv _
    unfold Prepub.part mass
    have hle := le_total_of_mem (f := fun z => if Prepub.mid G c₁ z = true then ceilHalf E z else 0) (G.complete v)
    simpa [hv] using hle
  -- One of `z₁, z₂` must be `w` (else `part (mid c₁) ceilHalf ≥ 2`)!
  have hmid1_wh : ∃ h : V, h ≠ w ∧ h ≠ r ∧ E h = 1 ∧
      Prepub.mid G c₁ w = true ∧ Prepub.mid G c₁ h = true ∧
      (∀ v, Prepub.mid G c₁ v = true → v = w ∨ v = h) ∧
      Prepub.part G (Prepub.VertexCut.inner c₁) (halfFloor E) = 0 := by
    have hone_w : z₁ = w ∨ z₂ = w := by
      apply Classical.byContradiction; intro hno
      have h1w : z₁ ≠ w := fun h => hno (Or.inl h)
      have h2w : z₂ ≠ w := fun h => hno (Or.inr h)
      have h2m : 2 ≤ Prepub.part G (Prepub.mid G c₁) (ceilHalf E) := by
        unfold Prepub.part mass ceilHalf
        have hle : total G.verts (fun v => (if v = z₁ then 1 else 0) + (if v = z₂ then 1 else 0)) ≤
            total G.verts (fun v => if Prepub.mid G c₁ v = true then E v / 2 + E v % 2 else 0) := by
          apply total_le_total; intro v _
          by_cases h1 : v = z₁
          · subst v; have := hodd z₁ (hm_ne_r z₁ hz1_m) h1w; simp [hz1_m, hz12]; omega
          by_cases h2 : v = z₂
          · subst v; have := hodd z₂ (hm_ne_r z₂ hz2_m) h2w; simp [hz2_m, h1]; omega
          · simp [h1, h2]
        rw [total_add, total_ite_eq G.nodup (G.complete z₁) 1,
          total_ite_eq G.nodup (G.complete z₂) 1] at hle
        omega
      omega
    have pick : ∃ h : V, h ≠ w ∧ Prepub.mid G c₁ w = true ∧ Prepub.mid G c₁ h = true := by
      rcases hone_w with rfl | rfl
      · exact ⟨z₂, Ne.symm hz12, hz1_m, hz2_m⟩
      · exact ⟨z₁, hz12, hz2_m, hz1_m⟩
    obtain ⟨h, hhw, hwm, hhm⟩ := pick
    have hhr : h ≠ r := hm_ne_r h hhm
    have hEh_odd : E h % 2 = 1 := hodd h hhr hhw
    have hch_le1 : ceilHalf E h ≤ 1 := Nat.le_trans (hmid1_ge h hhm hhw) (by omega)
    have hEh1 : E h = 1 := by unfold ceilHalf at hch_le1; omega
    have hin1_0 : Prepub.part G (Prepub.VertexCut.inner c₁) (halfFloor E) = 0 := by
      have h1 : 1 ≤ Prepub.part G (Prepub.mid G c₁) (ceilHalf E) := by
        have h2 := hmid1_ge h hhm hhw
        have h3 : ceilHalf E h = 1 := by unfold ceilHalf; omega
        omega
      omega
    refine ⟨h, hhw, hhr, hEh1, hwm, hhm, ?_, hin1_0⟩
    intro v hvm
    apply Classical.byContradiction; intro hne
    have hvw : v ≠ w := fun q => hne (Or.inl q)
    have hvh : v ≠ h := fun q => hne (Or.inr q)
    have h2m : 2 ≤ Prepub.part G (Prepub.mid G c₁) (ceilHalf E) := by
      unfold Prepub.part mass ceilHalf
      have hle : total G.verts (fun z => (if z = h then 1 else 0) + (if z = v then 1 else 0)) ≤
          total G.verts (fun z => if Prepub.mid G c₁ z = true then E z / 2 + E z % 2 else 0) := by
        apply total_le_total; intro z _
        by_cases h1 : z = h
        · subst z; simp [hhm, hvh.symm, hEh1]
        by_cases h2 : z = v
        · subst z; have := hodd v (hm_ne_r v hvm) hvw; simp [hvm, h1]; omega
        · simp [h1, h2]
      rw [total_add, total_ite_eq G.nodup (G.complete h) 1,
        total_ite_eq G.nodup (G.complete v) 1] at hle
      omega
    omega
  obtain ⟨h, hhw, hhr, hEh1, hwm, hhm, hmid1_sub, hin1_0⟩ := hmid1_wh
  -- Every pair site of `E` lies in `c₁.a`!
  have hall_pairs_a1 : ∀ v, 2 ≤ E v → c₁.a v = true := by
    intro v hv2
    cases ha : c₁.a v
    · cases hb : c₁.b v
      · have hle : E v / 2 ≤ Prepub.part G (Prepub.VertexCut.inner c₁) (halfFloor E) := by
          unfold Prepub.part mass halfFloor
          have := le_total_of_mem (f := fun z => if Prepub.VertexCut.inner c₁ z = true then E z / 2 else 0) (G.complete v)
          simpa [Prepub.VertexCut.inner, hb] using this
        omega
      · have hm : Prepub.mid G c₁ v = true := by simp [Prepub.mid, ha, hb]
        rcases hmid1_sub v hm with rfl | rfl <;> omega
    · rfl
  -- Restrict `E` to `c₁.a`: `E_in` holds all `3` pairs and is disjoint from `inner c₁ ∪ {w, h}`!
  let E_in : Board V := fun v => if c₁.a v = true then E v else 0
  have hEin_pairs : pairSum G E_in = 3 := by
    rw [← hf3]; unfold pairSum E_in
    apply total_congr; intro v _
    by_cases h2 : 2 ≤ E v
    · simp [hall_pairs_a1 v h2]
    · by_cases h : c₁.a v = true <;> simp [h] <;> omega
  -- Also `2_h + 1_{inner c₁ \ {r}}` delivers `1` to `r`!
  have hh_del_r : Delivers G (fun v => if v = h then 2 else if Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r then 1 else 0) r 1 := by
    -- Shortest walk from `{h}` to `{r}` in `off G (· = w)` stays in `inner c₁` after `h`!
    -- Check that a walk from `h` to `r` in `G - w` has a suffix from `h` to `r` avoiding `c₁.a`!
    have hex_walk : ∃ k, WalkLen (off G (fun v => v = w ∨ c₁.a v = true)) h r k := by
      have hwa := hk.2 [w] (by simp) h r (by simp [hhw]) (by simp [hwr.symm])
      have aux_clean : ∀ {u z : V}, WalkAvoid G [w] u z → z = r →
          ∃ k, WalkLen (off G (fun v => v = w ∨ c₁.a v = true)) h r k ∨
               (Prepub.VertexCut.inner c₁ u = true ∧ WalkLen (off G (fun v => v = w ∨ c₁.a v = true)) u r k) := by
        intro u z hw
        induction hw with
        | @refl x hx =>
          intro hxr; subst x
          exact ⟨0, Or.inr ⟨hr_in1, .refl _⟩⟩
        | @step x y z hx hadj hrest ih =>
          intro hzr
          obtain ⟨k, hres⟩ := ih hzr
          rcases hres with hh_ok | ⟨hy_in, hy_w⟩
          · exact ⟨k, Or.inl hh_ok⟩
          · have hxw : x ≠ w := by simpa using hx
            have hyw : y ≠ w := by
              cases hrest with | refl h => simpa using h | step h _ _ => simpa using h
            have hy_na : c₁.a y = false := by
              cases ha : c₁.a y
              · rfl
              · have := c₁.closed y y ha (.inl rfl); simp [Prepub.VertexCut.inner, this] at hy_in
            have hx_na : c₁.a x = false := by
              cases ha : c₁.a x
              · rfl
              · have := c₁.closed x y ha (.inr hadj); simp [Prepub.VertexCut.inner, this] at hy_in
            have hstep_off : (off G (fun v => v = w ∨ c₁.a v = true)).adj x y :=
              ⟨hadj,
               fun q => by rcases q with q | q; exact hxw q; exact absurd q (by simp [hx_na]),
               fun q => by rcases q with q | q; exact hyw q; exact absurd q (by simp [hy_na])⟩
            cases hb : c₁.b x
            · exact ⟨k + 1, Or.inr ⟨by simp [Prepub.VertexCut.inner, hb], .step hstep_off hy_w⟩⟩
            · have hmx : Prepub.mid G c₁ x = true := by simp [Prepub.mid, hx_na, hb]
              have hxh : x = h := (hmid1_sub x hmx).resolve_left hxw
              subst x
              exact ⟨k + 1, Or.inl (.step hstep_off hy_w)⟩
      obtain ⟨k, hres⟩ := aux_clean hwa rfl
      rcases hres with hh_ok | ⟨_, hh_w⟩
      · exact ⟨k, hh_ok⟩
      · exact ⟨k, hh_w⟩
    obtain ⟨k, hwk⟩ := hex_walk
    obtain ⟨vs, hvs_prop, hh_mem, _, hvs_del⟩ :=
      walk_off_to_list (fun v => v = w ∨ c₁.a v = true) r hwk
    refine delivers_mono G ?_ (hvs_del h (hh_mem hhr))
    intro v
    by_cases hvh : v = h
    · simp [hvh]
    · by_cases hvv : v ∈ vs
      · obtain ⟨hvr, hnb, _⟩ := hvs_prop v hvv
        have hvw : v ≠ w := fun q => hnb (Or.inl q)
        have hva : c₁.a v = false := by cases q : c₁.a v; rfl; exact (hnb (Or.inr q)).elim
        have hvin : Prepub.VertexCut.inner c₁ v = true := by
          cases hb : c₁.b v
          · simp [Prepub.VertexCut.inner, hb]
          · have hm : Prepub.mid G c₁ v = true := by simp [Prepub.mid, hva, hb]
            rcases hmid1_sub v hm with q | q
            · exact (hvw q).elim
            · exact (hvh q).elim
        simp [hvh, hvv, hvin, hvr]
      · simp [hvh, hvv]
  -- Step 2: `E_in` cannot cover `single w 2 + single h 1`!
  have hnc2 : ¬ CoversDist G E_in (addBoard (single w 2) (single h 1)) := by
    intro hcov
    obtain ⟨F, hrF, hleF⟩ := hcov
    let B_ext : Board V := fun v =>
      if v = h then 1 else if Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r then 1 else 0
    have hE_ge : leBoard (addBoard E_in B_ext) E := by
      intro v
      by_cases hva : c₁.a v = true
      · have hvh : v ≠ h := fun q => by subst q; simp [Prepub.mid, hva] at hhm
        have hnin : Prepub.VertexCut.inner c₁ v = false := by
          have := c₁.closed v v hva (.inl rfl); simp [Prepub.VertexCut.inner, this]
        simp [addBoard, E_in, B_ext, hva, hvh, hnin]
      · by_cases hvh : v = h
        · subst v; simp [addBoard, E_in, B_ext, hva, hEh1]
        · by_cases hin : Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r
          · have hvw : v ≠ w := fun q => mid_not_inner (q ▸ hwm) hin.1
            have := hodd v hin.2 hvw
            simp [addBoard, E_in, B_ext, hva, hvh, hin]; omega
          · simp [addBoard, E_in, B_ext, hva, hvh, hin]
    have hr1 : Reach G (addBoard E_in B_ext) (addBoard F B_ext) := reach_add_right G B_ext hrF
    have hdel2 : Delivers G (addBoard F B_ext) r 2 := by
      have hle_sum : leBoard (addBoard (single w 2)
          (fun v => if v = h then 2 else if Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r then 1 else 0))
          (addBoard F B_ext) := by
        intro v
        have hFv := hleF v
        by_cases hvw : v = w
        · subst v
          have hnin : Prepub.VertexCut.inner c₁ w = false := by
            simp [Prepub.VertexCut.inner, mid_b hwm]
          simp [addBoard, single, hhw.symm, hnin] at hFv ⊢; omega
        by_cases hvh : v = h
        · subst v; simp [addBoard, single, B_ext, hvw] at hFv ⊢; omega
        · by_cases hin : Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r
          · simp [addBoard, single, B_ext, hvw, hvh, hin]
          · simp [addBoard, single, B_ext, hvw, hvh, hin]
      exact delivers_mono G hle_sum (plus (parcel hwr_adj 1) hh_del_r)
    obtain ⟨F2, hrF2, hF2r⟩ := hdel2
    exact hfail (delivers_mono G hE_ge ⟨F2, reach_trans hr1 hrF2, hF2r⟩)
  obtain ⟨c₂, hdef2⟩ := vertexCut_pair_defeat hnc2
  rw [part_add_board, part_single, part_single] at hdef2
  -- Show there exists a pair site `x₀` of `E_in` with `c₁.a x₀ = true ∧ c₂.a x₀ = true`!
  have hex_x0 : ∃ x₀, 2 ≤ E x₀ ∧ c₁.a x₀ = true ∧ c₂.a x₀ = true := by
    apply Classical.byContradiction; intro hno
    have hsum : pairSum G E_in ≤
        Prepub.part G (Prepub.VertexCut.inner c₂) (halfFloor E_in) +
        Prepub.part G (Prepub.mid G c₂) (ceilHalf E_in) := by
      unfold pairSum Prepub.part mass halfFloor ceilHalf
      rw [← total_add]
      apply total_le_total; intro v _
      by_cases h2 : 2 ≤ E v
      · have ha1 := hall_pairs_a1 v h2
        have ha2 : c₂.a v = false := by cases h : c₂.a v; rfl; exact (hno ⟨v, h2, ha1, h⟩).elim
        cases hb2 : c₂.b v <;> simp [Prepub.VertexCut.inner, Prepub.mid, ha2, hb2, E_in, ha1] <;> omega
      · by_cases ha1 : c₁.a v = true <;> simp [E_in, ha1] <;> omega
    have hrhs : (if Prepub.VertexCut.inner c₂ w = true then 2 else 0) +
        (if Prepub.VertexCut.inner c₂ h = true then 1 else 0) ≤ 3 := by split <;> split <;> omega
    omega
  obtain ⟨x₀, hx0_2, hx0_a1, hx0_a2⟩ := hex_x0
  -- Check `inner c₂ w = true`!
  have hw_in2 : Prepub.VertexCut.inner c₂ w = true := by
    cases hw2 : Prepub.VertexCut.inner c₂ w
    · simp only [hw2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdef2
      have hh_in2 : Prepub.VertexCut.inner c₂ h = true := by
        cases hh : Prepub.VertexCut.inner c₂ h <;> simp [hh] at hdef2 ⊢ <;> omega
      rw [if_pos hh_in2] at hdef2
      -- Then `part (mid c₂) (ceilHalf E_in) = 0`, so NO vertex of `c₁.a` lies in `mid c₂`!
      -- Yet `G - w` has a walk from `x₀` to `h`! First hit of `c₁.a = false` along that walk is `h`,
      have hx0w : x₀ ≠ w := fun q => by subst q; omega
      have hwalk := hk.2 [w] (by simp) x₀ h (by simp [hx0w]) (by simp [hhw])
      -- Induct on `hwalk` while staying in `c₁.a`: it cannot reach `h` without hitting `mid c₂ ∩ c₁.a`!
      have hits_both : ∀ {u z : V}, WalkAvoid G [w] u z → z = h →
          c₁.a u = true → c₂.a u = true →
          ∃ m, c₁.a m = true ∧ Prepub.mid G c₂ m = true := by
        intro u z hw
        induction hw with
        | @refl u hu =>
          intro huh hu1 hu2
          subst huh; simp [Prepub.mid, hu1] at hhm
        | @step u v z hu hadj hrest ih =>
          intro hzh hu1 hu2
          have hvw : v ≠ w := by cases hrest with | refl q => simpa using q | step q _ _ => simpa using q
          have hv_b1 : c₁.b v = true := c₁.closed u v hu1 (.inr hadj)
          have hv_b2 : c₂.b v = true := c₂.closed u v hu2 (.inr hadj)
          by_cases hv1 : c₁.a v = true
          · by_cases hv2 : c₂.a v = true
            · exact ih hzh hv1 hv2
            · have hv2f : c₂.a v = false := by cases q : c₂.a v <;> simp_all
              exact ⟨v, hv1, by simp [Prepub.mid, hv2f, hv_b2]⟩
          · have hv1f : c₁.a v = false := by cases q : c₁.a v <;> simp_all
            have hmv : Prepub.mid G c₁ v = true := by simp [Prepub.mid, hv1f, hv_b1]
            have hvh : v = h := (hmid1_sub v hmv).resolve_left hvw
            subst hvh
            simp [Prepub.VertexCut.inner, hv_b2] at hh_in2
      obtain ⟨m, hm1, hm2⟩ := hits_both hwalk rfl hx0_a1 hx0_a2
      have hmw : m ≠ w := fun q => by subst q; simp [Prepub.mid, hm1] at hwm
      have hmr : m ≠ r := fun q => by
        subst m; have := c₁.closed r r hm1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1
      have hm_odd := hodd m hmr hmw
      have hle : 1 ≤ Prepub.part G (Prepub.mid G c₂) (ceilHalf E_in) := by
        unfold Prepub.part mass ceilHalf E_in
        have := le_total_of_mem (f := fun v => if Prepub.mid G c₂ v = true then (if c₁.a v = true then E v else 0) / 2 + (if c₁.a v = true then E v else 0) % 2 else 0) (G.complete m)
        simp only [hm2, hm1, if_true] at this; omega
      omega
    · rfl
  -- Helper: count vertices of `mid c` inside `c₁.a` bounded by `part (mid c) (ceilHalf E_in)`!
  have mid_a1_count_le : ∀ c : Prepub.Cut G,
      total G.verts (fun v => if Prepub.mid G c v = true ∧ c₁.a v = true then 1 else 0) ≤
      Prepub.part G (Prepub.mid G c) (ceilHalf E_in) := by
    intro c
    unfold Prepub.part mass ceilHalf E_in
    apply total_le_total; intro v _
    by_cases hm : Prepub.mid G c v = true ∧ c₁.a v = true
    · have hvw : v ≠ w := fun q => by subst q; simp [Prepub.mid, hm.2] at hwm
      have hvr : v ≠ r := fun q => by
        rw [q] at hm; have := c₁.closed r r hm.2 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1
      have := hodd v hvr hvw
      simp [hm.1, hm.2]; omega
    · by_cases h1 : Prepub.mid G c v = true <;> by_cases h2 : c₁.a v = true <;> simp_all
  -- Helper: build a mass `≥ G.order` test board `T` with `T x = 7`, `0` on `Z₁ ∪ Z₂ ∪ {r}`, `1` elsewhere,
  -- and refute via `two_layer_zero_barrier_loses` whenever `|Z₁| + |Z₂| ≤ 5`!
  have refute_barriers : ∀ (x : V) (A₁ Z₁ A₂ Z₂ : V → Prop) [DecidablePred A₁] [DecidablePred Z₁]
      [DecidablePred A₂] [DecidablePred Z₂],
      A₁ x → A₂ r →
      (∀ v, A₁ v → ¬ Z₁ v ∧ ¬ Z₂ v ∧ v ≠ r) →
      (∀ v, Z₁ v → ¬ Z₂ v ∧ v ≠ r) →
      (∀ v, A₂ v → ¬ A₁ v ∧ ¬ Z₁ v ∧ ¬ Z₂ v) →
      (∀ u v, A₁ u → G.adj u v → A₁ v ∨ Z₁ v) →
      (∀ u v, A₂ v → G.adj u v → A₂ u ∨ Z₂ u) →
      total G.verts (fun v => if Z₁ v then 1 else 0) +
        total G.verts (fun v => if Z₂ v then 1 else 0) ≤ 5 → False := by
    intro x A₁ Z₁ A₂ Z₂ _ _ _ _ hA1x hA2r hA1d hZ1d hA2d hN1 hN2 hcnt5
    let T : Board V := fun v =>
      if v = x then 7 else if v = r ∨ Z₁ v ∨ Z₂ v then 0 else 1
    have hxr : x ≠ r := (hA1d x hA1x).2.2
    have hnxZ1 : ¬ Z₁ x := (hA1d x hA1x).1
    have hnxZ2 : ¬ Z₂ x := (hA1d x hA1x).2.1
    have hnrZ1 : ¬ Z₁ r := fun q => (hZ1d r q).2 rfl
    have hnrZ2 : ¬ Z₂ r := (hA2d r hA2r).2.2
    have hmassT : G.order ≤ mass G T := by
      have h1 : G.order = total G.verts (fun _ => 1) := by
        rw [total_const]; unfold Graph.order; omega
      have hle : total G.verts (fun v => 1) + total G.verts (fun v => if v = x then 6 else 0) ≤
          mass G T + total G.verts (fun v => if v = r then 1 else 0) +
          total G.verts (fun v => if Z₁ v then 1 else 0) +
          total G.verts (fun v => if Z₂ v then 1 else 0) := by
        unfold mass
        rw [← total_add, ← total_add, ← total_add, ← total_add]
        apply total_le_total; intro v _
        by_cases hvx : v = x
        · subst v; simp [T, hxr, hnxZ1, hnxZ2]
        by_cases hvr : v = r
        · subst v; simp [T, hvx, hnrZ1, hnrZ2]
        by_cases h1v : Z₁ v
        · simp [T, hvx, hvr, h1v, (hZ1d v h1v).1]
        by_cases h2v : Z₂ v
        · simp [T, hvx, hvr, h1v, h2v]
        · simp [T, hvx, hvr, h1v, h2v]
      rw [total_ite_eq G.nodup (G.complete x) 6, total_ite_eq G.nodup (G.complete r) 1] at hle
      omega
    exact two_layer_zero_barrier_loses (T := T) (x := x)
      (by simp [T, hxr.symm]) (by simp [T])
      (fun v hvx => by simp only [T, if_neg hvx]; split <;> omega)
      A₁ Z₁ A₂ Z₂ hA1x hA2r
      (fun v h1v => by
        have hvx : v ≠ x := fun q => hnxZ1 (q ▸ h1v)
        simp [T, hvx, h1v])
      (fun v h2v => by
        have hvx : v ≠ x := fun q => hnxZ2 (q ▸ h2v)
        simp [T, hvx, h2v])
      hA1d hZ1d hA2d hN1 hN2 (up T hmassT)
  -- Step 2 Case 4: `inner c₂ h = true` -> immediate contradiction via `refute_barriers`!
  by_cases hh_in2 : Prepub.VertexCut.inner c₂ h = true
  · rw [if_pos hw_in2, if_pos hh_in2] at hdef2
    let A₁ : V → Prop := fun v => c₁.a v = true ∧ c₂.a v = true
    let Z₁ : V → Prop := fun v => Prepub.mid G c₂ v = true ∧ c₁.a v = true
    let A₂ : V → Prop := fun v => Prepub.VertexCut.inner c₁ v = true
    let Z₂ : V → Prop := fun v => v = w ∨ v = h
    have hZ1_le2 : total G.verts (fun v => if Z₁ v then 1 else 0) ≤ 2 :=
      Nat.le_trans (mid_a1_count_le c₂) (by omega)
    have hZ2_le2 : total G.verts (fun v => if Z₂ v then 1 else 0) ≤ 2 := by
      have hle : total G.verts (fun v => if Z₂ v then 1 else 0) ≤
          total G.verts (fun v => (if v = w then 1 else 0) + (if v = h then 1 else 0)) :=
        total_le_total fun v _ => by by_cases h1 : v = w <;> by_cases h2 : v = h <;> simp [Z₂, h1, h2]
      rw [total_add, total_ite_eq G.nodup (G.complete w) 1, total_ite_eq G.nodup (G.complete h) 1] at hle
      omega
    refine refute_barriers x₀ A₁ Z₁ A₂ Z₂ ⟨hx0_a1, hx0_a2⟩ hr_in1 ?_ ?_ ?_ ?_ ?_ (by omega)
    · intro v ⟨ha1, ha2⟩
      refine ⟨fun ⟨hm2, _⟩ => by simp [Prepub.mid, ha2] at hm2,
              fun hz => by rcases hz with rfl | rfl; simp [Prepub.mid, ha1] at hwm; simp [Prepub.mid, ha1] at hhm,
              fun hvr => by rw [hvr] at ha1; have := c₁.closed r r ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1⟩
    · intro v ⟨_, ha1⟩
      refine ⟨fun hz => by rcases hz with rfl | rfl; simp [Prepub.mid, ha1] at hwm; simp [Prepub.mid, ha1] at hhm,
              fun hvr => by rw [hvr] at ha1; have := c₁.closed r r ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1⟩
    · intro v hin
      dsimp only [A₂] at hin
      refine ⟨fun ⟨ha1, _⟩ => by have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin,
              fun ⟨_, ha1⟩ => by have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin,
              fun hz => by
                rcases hz with rfl | rfl
                · exact mid_not_inner hwm hin
                · exact mid_not_inner hhm hin⟩
    · intro u v ⟨hu1, hu2⟩ hadj
      have hvb1 := c₁.closed u v hu1 (.inr hadj)
      have hvb2 := c₂.closed u v hu2 (.inr hadj)
      have hv_ne_w : v ≠ w := fun q => by rw [q] at hvb2; simp [Prepub.VertexCut.inner, hvb2] at hw_in2
      have hv_ne_h : v ≠ h := fun q => by rw [q] at hvb2; simp [Prepub.VertexCut.inner, hvb2] at hh_in2
      have hva1 : c₁.a v = true := by
        cases q : c₁.a v
        · have hm : Prepub.mid G c₁ v = true := by simp [Prepub.mid, q, hvb1]
          rcases hmid1_sub v hm with rfl | rfl
          · exact (hv_ne_w rfl).elim
          · exact (hv_ne_h rfl).elim
        · rfl
      cases q2 : c₂.a v
      · exact Or.inr ⟨by simp [Prepub.mid, q2, hvb2], hva1⟩
      · exact Or.inl ⟨hva1, q2⟩
    · intro u v hvin hadj
      dsimp only [A₂] at hvin
      cases hb1 : c₁.b u
      · exact Or.inl (by dsimp only [A₂]; simp [Prepub.VertexCut.inner, hb1])
      · have hua1 : c₁.a u = false := by
          cases q : c₁.a u
          · rfl
          · have := c₁.closed u v q (.inr hadj); simp [Prepub.VertexCut.inner, this] at hvin
        exact Or.inr (hmid1_sub u (by simp [Prepub.mid, hua1, hb1]))
  -- Step 3: `inner c₂ h = false`, so `part (inner c₂) (halfFloor E_in) + part (mid c₂) (ceilHalf E_in) ≤ 1`!
  have hh_in2_f : Prepub.VertexCut.inner c₂ h = false := by cases q : Prepub.VertexCut.inner c₂ h <;> simp_all
  rw [if_pos hw_in2, if_neg hh_in2] at hdef2
  have hmid2_le1 : total G.verts (fun v => if Prepub.mid G c₂ v = true ∧ c₁.a v = true then 1 else 0) ≤ 1 :=
    Nat.le_trans (mid_a1_count_le c₂) (by omega)
  -- ALL pair sites of `E` lie in `c₁.a ∩ c₂.a`!
  -- Check: in `G - h`, `x₀` reaches `w` (`inner c₂ w = true`), so it hits `mid c₂` at some `z ≠ h`;
  -- its first hit of `c₁.a = false` is `w` (so before `w` it stays in `c₁.a`), hence `z ∈ mid c₂ ∩ c₁.a`!
  have hex_z : ∃ z, Prepub.mid G c₂ z = true ∧ c₁.a z = true := by
    have hx0h : x₀ ≠ h := fun q => by subst q; omega
    have hwh : w ≠ h := hhw.symm
    have hwalk := hk.2 [h] (by simp) x₀ w (by simp [hx0h]) (by simp [hwh])
    have aux : ∀ {u v : V}, WalkAvoid G [h] u v → v = w → c₁.a u = true → c₂.a u = true →
        ∃ z, Prepub.mid G c₂ z = true ∧ c₁.a z = true := by
      intro u v hw
      induction hw with
      | @refl u _ =>
        intro huw hu1 _
        subst huw; simp [Prepub.mid, hu1] at hwm
      | @step u y z hu hadj hrest ih =>
        intro hzw hu1 hu2
        have hyh : y ≠ h := by cases hrest with | refl q => simpa using q | step q _ _ => simpa using q
        have hyb1 := c₁.closed u y hu1 (.inr hadj)
        have hyb2 := c₂.closed u y hu2 (.inr hadj)
        by_cases hy1 : c₁.a y = true
        · by_cases hy2 : c₂.a y = true
          · exact ih hzw hy1 hy2
          · have hy2f : c₂.a y = false := by cases q : c₂.a y <;> simp_all
            exact ⟨y, by simp [Prepub.mid, hy2f, hyb2], hy1⟩
        · have hy1f : c₁.a y = false := by cases q : c₁.a y <;> simp_all
          have hmy : Prepub.mid G c₁ y = true := by simp [Prepub.mid, hy1f, hyb1]
          have hyw : y = w := (hmid1_sub y hmy).resolve_right hyh
          subst hyw; simp [Prepub.VertexCut.inner, hyb2] at hw_in2
    exact aux hwalk rfl hx0_a1 hx0_a2
  obtain ⟨z₀, hz0_m2, hz0_a1⟩ := hex_z
  have hz0_w : z₀ ≠ w := fun q => by subst q; simp [Prepub.mid, hz0_a1] at hwm
  have hz0_r : z₀ ≠ r := fun q => by
    rw [q] at hz0_a1; have := c₁.closed r r hz0_a1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1
  have hz0_odd := hodd z₀ hz0_r hz0_w
  have hz0_ch : ceilHalf E_in z₀ ≤ Prepub.part G (Prepub.mid G c₂) (ceilHalf E_in) := by
    unfold Prepub.part mass
    have := le_total_of_mem (f := fun v => if Prepub.mid G c₂ v = true then ceilHalf E_in v else 0) (G.complete z₀)
    simpa [hz0_m2] using this
  have hz0_ch_val : ceilHalf E_in z₀ = E z₀ / 2 + 1 := by
    unfold ceilHalf E_in; simp only [hz0_a1, if_true]; omega
  have hEz0_1 : E z₀ = 1 := by omega
  have hin2_0 : Prepub.part G (Prepub.VertexCut.inner c₂) (halfFloor E_in) = 0 := by omega
  -- So EVERY pair site `v` of `E` satisfies `c₁.a v = true ∧ c₂.a v = true`!
  have hall_pairs_a2 : ∀ v, 2 ≤ E v → c₂.a v = true := by
    intro v hv2
    have hva1 := hall_pairs_a1 v hv2
    cases ha2 : c₂.a v
    · cases hb2 : c₂.b v
      · have hle : E v / 2 ≤ Prepub.part G (Prepub.VertexCut.inner c₂) (halfFloor E_in) := by
          unfold Prepub.part mass halfFloor E_in
          have := le_total_of_mem (f := fun u => if Prepub.VertexCut.inner c₂ u = true then (if c₁.a u = true then E u else 0) / 2 else 0) (G.complete v)
          simpa [Prepub.VertexCut.inner, hb2, hva1] using this
        omega
      · have hm2 : Prepub.mid G c₂ v = true := by simp [Prepub.mid, ha2, hb2]
        have hle : ceilHalf E_in v ≤ Prepub.part G (Prepub.mid G c₂) (ceilHalf E_in) := by
          unfold Prepub.part mass
          have := le_total_of_mem (f := fun u => if Prepub.mid G c₂ u = true then ceilHalf E_in u else 0) (G.complete v)
          simpa [hm2] using this
        have hvw : v ≠ w := fun q => by rw [q] at hv2; omega
        have hvr : v ≠ r := fun q => by rw [q] at hv2; omega
        have hv_odd := hodd v hvr hvw
        have hv_val : ceilHalf E_in v = E v / 2 + 1 := by
          unfold ceilHalf E_in; simp only [hva1, if_true]; omega
        omega
    · rfl
  -- Step 3: Prove `h` delivers `2` to `r` inside `H_in := off G (fun v => ¬ (inner c₁ v ∨ v = h))` from `4_h + 1_{inner c₁ \ {r}}`!
  let BanIn : V → Prop := fun v => ¬ (Prepub.VertexCut.inner c₁ v = true ∨ v = h)
  let H_in := off G BanIn
  have hh_del2 : Delivers H_in (fun v => if v = h then 4 else if Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r then 1 else 0) r 2 := by
    apply Classical.byContradiction; intro hfail_h2
    have hS_nh : ¬ (Prepub.VertexCut.inner c₁ h = true ∧ h ≠ r) :=
      fun ⟨hin, _⟩ => mid_not_inner hhm hin
    obtain ⟨c₃, hr_in3, hh_nin3, hh_nmid3, hmid3_lt2⟩ :=
      vertexCut_deliver_defeat (H := H_in) (src := h) (tgt := r) 2
        (fun v => Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r) hS_nh hfail_h2
    -- Apply `refute_barriers` with `Z₁ = (mid c₂ ∩ c₁.a) ∪ {h}` (`≤ 2`) and `Z₂ = {w} ∪ (mid c₃ ∩ inner c₁)` (`≤ 2`)!
    let A₁ : V → Prop := fun v => c₁.a v = true ∧ c₂.a v = true
    let Z₁ : V → Prop := fun v => (Prepub.mid G c₂ v = true ∧ c₁.a v = true) ∨ v = h
    let A₂ : V → Prop := fun v => Prepub.VertexCut.inner c₁ v = true ∧ Prepub.VertexCut.inner c₃ v = true
    let Z₂ : V → Prop := fun v => v = w ∨ (Prepub.mid H_in c₃ v = true ∧ Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r)
    have hZ1_le2 : total G.verts (fun v => if Z₁ v then 1 else 0) ≤ 2 := by
      have hle : total G.verts (fun v => if Z₁ v then 1 else 0) ≤
          total G.verts (fun v => if Prepub.mid G c₂ v = true ∧ c₁.a v = true then 1 else 0) +
          total G.verts (fun v => if v = h then 1 else 0) := by
        rw [← total_add]; apply total_le_total; intro v _
        by_cases h1 : Prepub.mid G c₂ v = true ∧ c₁.a v = true <;> by_cases h2 : v = h <;> simp [Z₁, h1, h2]
      rw [total_ite_eq G.nodup (G.complete h) 1] at hle; omega
    have hZ2_le2 : total G.verts (fun v => if Z₂ v then 1 else 0) ≤ 2 := by
      have hle : total G.verts (fun v => if Z₂ v then 1 else 0) ≤
          total G.verts (fun v => if v = w then 1 else 0) +
          total H_in.verts (fun v => if Prepub.mid H_in c₃ v = true ∧ (Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r) then 1 else 0) := by
        change _ ≤ _ + total G.verts _
        rw [← total_add]; apply total_le_total; intro v _
        by_cases h1 : v = w <;> by_cases h2 : Prepub.mid H_in c₃ v = true ∧ Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r <;> simp [Z₂, h1, h2]
      rw [total_ite_eq G.nodup (G.complete w) 1] at hle; omega
    refine refute_barriers x₀ A₁ Z₁ A₂ Z₂ ⟨hx0_a1, hx0_a2⟩ ⟨hr_in1, hr_in3⟩ ?_ ?_ ?_ ?_ ?_ (by omega)
    · intro v ⟨ha1, ha2⟩
      refine ⟨fun hz => by rcases hz with ⟨hm2, _⟩ | rfl; simp [Prepub.mid, ha2] at hm2; simp [Prepub.mid, ha1] at hhm,
              fun hz => by
                rcases hz with rfl | ⟨_, hin1, _⟩
                · simp [Prepub.mid, ha1] at hwm
                · have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin1,
              fun hvr => by rw [hvr] at ha1; have := c₁.closed r r ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1⟩
    · intro v hz1
      refine ⟨fun hz2 => by
                rcases hz1 with ⟨_, ha1⟩ | rfl
                · rcases hz2 with rfl | ⟨_, hin1, _⟩
                  · simp [Prepub.mid, ha1] at hwm
                  · have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin1
                · rcases hz2 with h1 | ⟨_, hin1, _⟩
                  · exact hhw h1
                  · exact mid_not_inner hhm hin1,
              fun hvr => by
                rcases hz1 with ⟨_, ha1⟩ | h1
                · rw [hvr] at ha1; have := c₁.closed r r ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1
                · exact hhr (h1.symm.trans hvr)⟩
    · intro v ⟨hin1, hin3⟩
      refine ⟨fun ⟨ha1, _⟩ => by have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin1,
              fun hz1 => by
                rcases hz1 with ⟨_, ha1⟩ | rfl
                · have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin1
                · exact mid_not_inner hhm hin1,
              fun hz2 => by
                rcases hz2 with rfl | ⟨hm3, _, _⟩
                · exact mid_not_inner hwm hin1
                · exact mid_not_inner hm3 hin3⟩
    · intro u v ⟨hu1, hu2⟩ hadj
      have hvb1 := c₁.closed u v hu1 (.inr hadj)
      have hvb2 := c₂.closed u v hu2 (.inr hadj)
      have hv_ne_w : v ≠ w := fun q => by rw [q] at hvb2; simp [Prepub.VertexCut.inner, hvb2] at hw_in2
      by_cases hvh : v = h
      · exact Or.inr (Or.inr hvh)
      · have hva1 : c₁.a v = true := by
          cases q : c₁.a v
          · rcases hmid1_sub v (by simp [Prepub.mid, q, hvb1]) with rfl | rfl
            · exact (hv_ne_w rfl).elim
            · exact (hvh rfl).elim
          · rfl
        cases q2 : c₂.a v
        · exact Or.inr (Or.inl ⟨by simp [Prepub.mid, q2, hvb2], hva1⟩)
        · exact Or.inl ⟨hva1, q2⟩
    · intro u v ⟨hv1, hv3⟩ hadj
      cases hb1 : c₁.b u
      · -- `inner c₁ u = true`, so `H_in.adj u v`!
        have hu1 : Prepub.VertexCut.inner c₁ u = true := by simp [Prepub.VertexCut.inner, hb1]
        have hadjH : H_in.adj u v := ⟨hadj, fun q => q (Or.inl hu1), fun q => q (Or.inl hv1)⟩
        cases hb3 : c₃.b u
        · exact Or.inl ⟨hu1, by simp [Prepub.VertexCut.inner, hb3]⟩
        · have hua3 : c₃.a u = false := by
            cases q : c₃.a u
            · rfl
            · have := c₃.closed u v q (.inr hadjH); simp [Prepub.VertexCut.inner, this] at hv3
          have hur : u ≠ r := fun q => by rw [q] at hb3; simp [Prepub.VertexCut.inner, hb3] at hr_in3
          exact Or.inr (Or.inr ⟨by simp [Prepub.mid, hua3, hb3], hu1, hur⟩)
      · have hua1 : c₁.a u = false := by
          cases q : c₁.a u
          · rfl
          · have := c₁.closed u v q (.inr hadj); simp [Prepub.VertexCut.inner, this] at hv1
        rcases hmid1_sub u (by simp [Prepub.mid, hua1, hb1]) with huw | huh
        · exact Or.inr (Or.inl huw)
        · -- `u = h` and `v ∈ inner c₁`, so `H_in.adj h v`! Impossible since `c₃.a h = true` and `inner c₃ v = true`!
          subst u
          have hh_a3 : c₃.a h = true := by
            cases q : c₃.a h
            · cases qb : c₃.b h
              · simp [Prepub.VertexCut.inner, qb] at hh_nin3
              · simp [Prepub.mid, q, qb] at hh_nmid3
            · rfl
          have hadjH : H_in.adj h v := ⟨hadj, fun q => q (Or.inr rfl), fun q => q (Or.inl hv1)⟩
          have := c₃.closed h v hh_a3 (.inr hadjH)
          simp [Prepub.VertexCut.inner, this] at hv3
  -- Step 4: Since `h` delivers `2` to `r` inside `H_in`, `E_in` CANNOT cover `single h 3`!
  have hnc4 : ¬ CoversDist G E_in (single h 3) := by
    intro hcov
    obtain ⟨F, hrF, hleF⟩ := hcov
    let B_ext : Board V := fun v =>
      if v = h then 1 else if Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r then 1 else 0
    have hE_ge : leBoard (addBoard E_in B_ext) E := by
      intro v
      by_cases hva : c₁.a v = true
      · have hvh : v ≠ h := fun q => by subst q; simp [Prepub.mid, hva] at hhm
        have hnin : Prepub.VertexCut.inner c₁ v = false := by
          have := c₁.closed v v hva (.inl rfl); simp [Prepub.VertexCut.inner, this]
        simp [addBoard, E_in, B_ext, hva, hvh, hnin]
      · by_cases hvh : v = h
        · subst v; simp [addBoard, E_in, B_ext, hva, hEh1]
        · by_cases hin : Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r
          · have hvw : v ≠ w := fun q => mid_not_inner (q ▸ hwm) hin.1
            have := hodd v hin.2 hvw
            simp [addBoard, E_in, B_ext, hva, hvh, hin]; omega
          · simp [addBoard, E_in, B_ext, hva, hvh, hin]
    have hr1 : Reach G (addBoard E_in B_ext) (addBoard F B_ext) := reach_add_right G B_ext hrF
    -- Lift `hh_del2` from `H_in = off G BanIn` to `G`!
    have hh_del2_G : Delivers G (fun v => if v = h then 4 else if Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r then 1 else 0) r 2 := by
      obtain ⟨F2, hrF2, hF2r⟩ := hh_del2
      have hlift : ∀ {X Y : Board V}, Reach H_in X Y → Reach G X Y := by
        intro X Y hr; induction hr with
        | refl => exact .refl _
        | tail _ hs ih =>
          rcases hs with ⟨u, v, hadj, h2, hu, hv, hoth⟩
          exact .tail ih ⟨u, v, hadj.1, h2, hu, hv, hoth⟩
      exact ⟨F2, hlift hrF2, hF2r⟩
    have hle_h4 : leBoard (fun v => if v = h then 4 else if Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r then 1 else 0)
        (addBoard F B_ext) := by
      intro v; have hFv := hleF v
      by_cases hvh : v = h
      · subst v; simp [addBoard, single, B_ext] at hFv ⊢; omega
      · by_cases hin : Prepub.VertexCut.inner c₁ v = true ∧ v ≠ r
        · simp [addBoard, B_ext, hvh, hin]
        · simp [addBoard, B_ext, hvh, hin]
    obtain ⟨F2, hrF2, hF2r⟩ := delivers_mono G hle_h4 hh_del2_G
    exact hfail (delivers_mono G hE_ge ⟨F2, reach_trans hr1 hrF2, hF2r⟩)
  obtain ⟨c₄, hdef4⟩ := vertexCut_pair_defeat hnc4
  rw [part_single] at hdef4
  have hh_in4 : Prepub.VertexCut.inner c₄ h = true := by
    cases q : Prepub.VertexCut.inner c₄ h <;> simp [q] at hdef4 ⊢ <;> omega
  rw [if_pos hh_in4] at hdef4
  -- Some pair site `x'` of `E` satisfies `c₁.a x' = true ∧ c₂.a x' = true ∧ c₄.a x' = true`!
  have hex_x' : ∃ x', 2 ≤ E x' ∧ c₁.a x' = true ∧ c₂.a x' = true ∧ c₄.a x' = true := by
    apply Classical.byContradiction; intro hno
    have hsum : pairSum G E_in ≤
        Prepub.part G (Prepub.VertexCut.inner c₄) (halfFloor E_in) +
        Prepub.part G (Prepub.mid G c₄) (ceilHalf E_in) := by
      unfold pairSum Prepub.part mass halfFloor ceilHalf
      rw [← total_add]
      apply total_le_total; intro v _
      by_cases h2 : 2 ≤ E v
      · have ha1 := hall_pairs_a1 v h2
        have ha2 := hall_pairs_a2 v h2
        have ha4 : c₄.a v = false := by cases q : c₄.a v; rfl; exact (hno ⟨v, h2, ha1, ha2, q⟩).elim
        cases hb4 : c₄.b v <;> simp [Prepub.VertexCut.inner, Prepub.mid, ha4, hb4, E_in, ha1] <;> omega
      · by_cases ha1 : c₁.a v = true <;> simp [E_in, ha1] <;> omega
    omega
  obtain ⟨x', _, hx'_a1, hx'_a2, hx'_a4⟩ := hex_x'
  -- Final `refute_barriers` with `Z₁ = (mid c₂ ∩ c₁.a) ∪ (mid c₄ ∩ c₁.a)` (`≤ 1 + 2 = 3`) and `Z₂ = {w, h}` (`≤ 2`)!
  let A₁ : V → Prop := fun v => c₁.a v = true ∧ c₂.a v = true ∧ c₄.a v = true
  let Z₁ : V → Prop := fun v => (Prepub.mid G c₂ v = true ∧ c₁.a v = true) ∨ (Prepub.mid G c₄ v = true ∧ c₁.a v = true)
  let A₂ : V → Prop := fun v => Prepub.VertexCut.inner c₁ v = true
  let Z₂ : V → Prop := fun v => v = w ∨ v = h
  have hZ1_le3 : total G.verts (fun v => if Z₁ v then 1 else 0) ≤ 3 := by
    have hle : total G.verts (fun v => if Z₁ v then 1 else 0) ≤
        total G.verts (fun v => if Prepub.mid G c₂ v = true ∧ c₁.a v = true then 1 else 0) +
        total G.verts (fun v => if Prepub.mid G c₄ v = true ∧ c₁.a v = true then 1 else 0) := by
      rw [← total_add]; apply total_le_total; intro v _
      by_cases h1 : Prepub.mid G c₂ v = true ∧ c₁.a v = true <;>
        by_cases h2 : Prepub.mid G c₄ v = true ∧ c₁.a v = true <;> simp [Z₁, h1, h2]
    have hm4 := mid_a1_count_le c₄
    omega
  have hZ2_le2 : total G.verts (fun v => if Z₂ v then 1 else 0) ≤ 2 := by
    have hle : total G.verts (fun v => if Z₂ v then 1 else 0) ≤
        total G.verts (fun v => (if v = w then 1 else 0) + (if v = h then 1 else 0)) :=
      total_le_total fun v _ => by by_cases h1 : v = w <;> by_cases h2 : v = h <;> simp [Z₂, h1, h2]
    rw [total_add, total_ite_eq G.nodup (G.complete w) 1, total_ite_eq G.nodup (G.complete h) 1] at hle
    omega
  refine refute_barriers x' A₁ Z₁ A₂ Z₂ ⟨hx'_a1, hx'_a2, hx'_a4⟩ hr_in1 ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro v ⟨ha1, ha2, ha4⟩
    refine ⟨fun hz => by rcases hz with ⟨hm2, _⟩ | ⟨hm4, _⟩; simp [Prepub.mid, ha2] at hm2; simp [Prepub.mid, ha4] at hm4,
            fun hz => by rcases hz with rfl | rfl; simp [Prepub.mid, ha1] at hwm; simp [Prepub.mid, ha1] at hhm,
            fun hvr => by rw [hvr] at ha1; have := c₁.closed r r ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1⟩
  · intro v hz
    have ha1 : c₁.a v = true := by rcases hz with ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact h1
    refine ⟨fun hz2 => by rcases hz2 with rfl | rfl; simp [Prepub.mid, ha1] at hwm; simp [Prepub.mid, ha1] at hhm,
            fun hvr => by rw [hvr] at ha1; have := c₁.closed r r ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hr_in1⟩
  · intro v hin
    dsimp only [A₂] at hin
    refine ⟨fun ⟨ha1, _, _⟩ => by have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin,
            fun hz => by
              have ha1 : c₁.a v = true := by rcases hz with ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact h1
              have := c₁.closed v v ha1 (.inl rfl); simp [Prepub.VertexCut.inner, this] at hin,
            fun hz => by
              rcases hz with rfl | rfl
              · exact mid_not_inner hwm hin
              · exact mid_not_inner hhm hin⟩
  · intro u v ⟨hu1, hu2, hu4⟩ hadj
    have hvb1 := c₁.closed u v hu1 (.inr hadj)
    have hvb2 := c₂.closed u v hu2 (.inr hadj)
    have hvb4 := c₄.closed u v hu4 (.inr hadj)
    have hv_ne_w : v ≠ w := fun q => by rw [q] at hvb2; simp [Prepub.VertexCut.inner, hvb2] at hw_in2
    have hv_ne_h : v ≠ h := fun q => by rw [q] at hvb4; simp [Prepub.VertexCut.inner, hvb4] at hh_in4
    have hva1 : c₁.a v = true := by
      cases q : c₁.a v
      · rcases hmid1_sub v (by simp [Prepub.mid, q, hvb1]) with rfl | rfl
        · exact (hv_ne_w rfl).elim
        · exact (hv_ne_h rfl).elim
      · rfl
    cases q2 : c₂.a v
    · exact Or.inr (Or.inl ⟨by simp [Prepub.mid, q2, hvb2], hva1⟩)
    · cases q4 : c₄.a v
      · exact Or.inr (Or.inr ⟨by simp [Prepub.mid, q4, hvb4], hva1⟩)
      · exact Or.inl ⟨hva1, q2, q4⟩
  · intro u v hvin hadj
    dsimp only [A₂] at hvin
    cases hb1 : c₁.b u
    · exact Or.inl (by dsimp only [A₂]; simp [Prepub.VertexCut.inner, hb1])
    · have hua1 : c₁.a u = false := by
        cases q : c₁.a u
        · rfl
        · have := c₁.closed u v q (.inr hadj); simp [Prepub.VertexCut.inner, this] at hvin
      exact Or.inr (hmid1_sub u (by simp [Prepub.mid, hua1, hb1]))

/-- Helper: `e_E = 1` (`evenCount G E = 2`, unique non-root even site `w`) with `f_E ≥ 4` is
    IMPOSSIBLE on any 2-connected ecc-3 graph (no price rule needed, ZERO Menger!). -/
theorem fill_free_e1_f4_impossible (d : Within G r) (hk : IsKConnected G 2) {E : Board V}
    (hEr : E r = 0)
    (hff : ∀ x y, 2 ≤ E x → G.adj x y → E y % 2 = 1)
    {w : V} (hwr : w ≠ r) (hEw0 : E w = 0)
    (hodd : ∀ v, v ≠ r → v ≠ w → E v % 2 = 1)
    (hf4 : 4 ≤ pairSum G E)
    (hno4 : ∀ W, leBoard W E → mass G W ≤ 4 → ¬ Solves G W r)
    (hfail : ¬ Delivers G E r 2) : False := by
  classical
  obtain ⟨L, _, _⟩ := Prepub.Prism.build r d hk
  have hd3 : ∀ x, 2 ≤ E x → L.d x = 3 := by
    intro x hx2
    have hbd := L.bound x
    by_cases h0 : L.d x = 0
    · rw [d0_iff.mp h0] at hx2; omega
    by_cases h1 : L.d x = 1
    · have := hff x r hx2 (adj_r_of_d1 (L := L) (w := x) h1); omega
    by_cases h2 : L.d x = 2
    · obtain ⟨v, hxv, hdv⟩ := L.down x (by omega)
      have hv_odd := hff x v hx2 hxv
      have hvr := adj_r_of_d1 (L := L) (w := v) (by omega)
      have hleW : leBoard (addBoard (single x 2) (single v 1)) E := fun z => by
        have hne : x ≠ v := fun h => G.irrefl x (h ▸ hxv)
        by_cases h1 : z = x
        · subst z; simp [addBoard, single, hne]; omega
        by_cases h2 : z = v
        · subst z; simp [addBoard, single, h1]; omega
        · simp [addBoard, single, h1, h2]
      have hmW : mass G (addBoard (single x 2) (single v 1)) ≤ 4 := by
        rw [mass_add, mass_single, mass_single]; omega
      exact (hno4 _ hleW hmW (win_cost3 hxv hvr)).elim
    · omega
  have hD2_w : ∀ x u, 2 ≤ E x → G.adj x u → L.d u = 2 →
      u ≠ r ∧ u ≠ w ∧ E u % 2 = 1 ∧ G.adj u w ∧ L.d w = 1 := by
    intro x u hx2 hxu hdu
    have hu_odd := hff x u hx2 hxu
    have hur : u ≠ r := fun h => by subst h; omega
    have huw : u ≠ w := fun h => by subst h; omega
    obtain ⟨w', huw', hdw'⟩ := L.down u (by omega)
    have hw'r := adj_r_of_d1 (L := L) (w := w') (by omega)
    have hw'r_ne : w' ≠ r := fun h => G.irrefl r (h ▸ hw'r)
    have hw'_eq : w' = w := by
      apply Classical.byContradiction; intro hne
      have hw'_odd := hodd w' hw'r_ne hne
      have hxw' : x ≠ w' := fun h => by have := hd3 x hx2; subst h; omega
      have hxu_ne : x ≠ u := fun h => G.irrefl x (h ▸ hxu)
      have huw'_ne : u ≠ w' := fun h => G.irrefl u (h ▸ huw')
      have hleW : leBoard (addBoard (addBoard (single x 2) (single u 1)) (single w' 1)) E := fun z => by
        by_cases h1 : z = x
        · subst z; simp [addBoard, single, hxu_ne, hxw']; omega
        by_cases h2 : z = u
        · subst z; simp [addBoard, single, h1, huw'_ne]; omega
        by_cases h3 : z = w'
        · subst z; simp [addBoard, single, h1, h2]; omega
        · simp [addBoard, single, h1, h2, h3]
      have hmW : mass G (addBoard (addBoard (single x 2) (single u 1)) (single w' 1)) ≤ 4 := by
        rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega
      exact (hno4 _ hleW hmW (win_cost4 hxu huw' hw'r)).elim
    subst hw'_eq
    exact ⟨hur, huw, hu_odd, huw', by omega⟩
  have hwr_adj : G.adj w r := by
    have hex_x : ∃ x, 2 ≤ E x := by
      apply Classical.byContradiction; intro hno
      have h0 : pairSum G E = 0 := total_zero_of_all_zero fun v _ => by
        have : ¬ (2 ≤ E v) := fun h => hno ⟨v, h⟩; omega
      omega
    obtain ⟨x, hx2⟩ := hex_x
    obtain ⟨u, hxu, hdu⟩ := L.down x (by have := hd3 x hx2; omega)
    exact adj_r_of_d1 (L := L) (w := w) (hD2_w x u hx2 hxu (by have := hd3 x hx2; omega)).2.2.2.2
  -- Take a shortest walk `R₁` in `H := off G (· = w)` from `{x : 2 ≤ E x}` to `r`!
  let H := off G (fun v => v = w)
  have hH_conn : ∀ a b, a ≠ w → b ≠ w → ∃ k, WalkLen H a b k := fun a b haw hbw =>
    walkAvoid_to_off_walkLen (fun v => v = w) (fun x hx => by simp [hx])
      (hk.2 [w] (by simp) a b (by simp [haw]) (by simp [hbw]))
  have hex_R1 : ∃ k x, 2 ≤ E x ∧ WalkLen H x r k := by
    have hex_x : ∃ x, 2 ≤ E x := by
      apply Classical.byContradiction; intro hno
      have h0 : pairSum G E = 0 := total_zero_of_all_zero fun v _ => by
        have : ¬ (2 ≤ E v) := fun h => hno ⟨v, h⟩; omega
      omega
    obtain ⟨x, hx2⟩ := hex_x
    have hxw : x ≠ w := fun h => by subst h; omega
    obtain ⟨k, hwk⟩ := hH_conn x r hxw hwr.symm
    exact ⟨k, x, hx2, hwk⟩
  obtain ⟨k₁, ⟨x₁, hx1_2, hR1⟩, hmin_R1⟩ := nat_least (fun k => ∃ x, 2 ≤ E x ∧ WalkLen H x r k) hex_R1
  cases hR1 with
  | refl => have := hd3 _ hx1_2; rw [L.zero] at this; omega
  | @step _ u₁ _ k1' hstep1 hR1_tail =>
    have hx1u1 : G.adj x₁ u₁ := hstep1.1
    have hu1w : u₁ ≠ w := hstep1.2.2
    have hu1r : u₁ ≠ r := fun h => by subst u₁; have := hff x₁ r hx1_2 hx1u1; omega
    obtain ⟨R1v, hR1v_prop, hu1_mem, hR1v_lt, hR1_del⟩ := walk_off_to_list (G := G) (fun v => v = w) r hR1_tail
    have hu1_in : u₁ ∈ R1v := hu1_mem hu1r
    have hno_pair_R1v : ∀ z ∈ R1v, E z ≤ 1 := by
      intro z hz
      apply Nat.le_of_not_gt; intro hz2
      obtain ⟨_, _, _, m₂, hm12, _, hwm2⟩ := hR1v_prop z hz
      exact hmin_R1 m₂ (by omega) ⟨z, hz2, hwm2⟩
    have hno_adj_R1v : ∀ y z, 2 ≤ E y → z ∈ R1v → G.adj y z → z = u₁ := by
      intro y z hy2 hz hyz
      apply Classical.byContradiction; intro hzu1
      obtain ⟨m₁, m₂, hm1_pos, hm12, _, hwm2⟩ := hR1v_lt z hz hzu1
      have hyw : y ≠ w := fun h => by subst h; omega
      have hzw : z ≠ w := (hR1v_prop z hz).2.1
      exact hmin_R1 (m₂ + 1) (by omega) ⟨y, hy2, .step ⟨hyz, hyw, hzw⟩ hwm2⟩
    -- Key universal observation for `e_E = 1`: ANY board `P4` with `∀ v, P4 v % 2 = 0 ∧ P4 v ≤ E v`
    -- satisfies `addBoard P4 B_all1 ≤ E` where `B_all1 v = if v ≠ r ∧ v ≠ w then 1 else 0`!
    let B_all1 : Board V := fun v => if v ≠ r ∧ v ≠ w then 1 else 0
    have hP4_plus_all1 : ∀ P4 : Board V,
        (∀ v, P4 v % 2 = 0) → leBoard P4 E → leBoard (addBoard P4 B_all1) E := by
      intro P4 hev hle v
      dsimp only [addBoard, B_all1]
      by_cases h1 : v ≠ r ∧ v ≠ w
      · have hv_odd := hodd v h1.1 h1.2
        have hpe := hev v; have hpl := hle v
        simp [h1]; omega
      · have hpl := hle v; simp [h1]; omega
    -- Choose a canonical `D_2`-neighbor `u_of y` for every pair site `y`!
    have hex_u : ∀ y, ∃ u, 2 ≤ E y → G.adj y u ∧ L.d u = 2 := fun y => by
      by_cases h : 2 ≤ E y
      · obtain ⟨u, hyu, hdu⟩ := L.down y (by have := hd3 y h; omega)
        exact ⟨u, fun _ => ⟨hyu, by have := hd3 y h; omega⟩⟩
      · exact ⟨y, fun q => (h q).elim⟩
    let u_of : V → V := fun y => Classical.choose (hex_u y)
    have hu_of : ∀ y, 2 ≤ E y → G.adj y (u_of y) ∧ L.d (u_of y) = 2 ∧
        u_of y ≠ r ∧ u_of y ≠ w ∧ E (u_of y) = 1 ∧ G.adj (u_of y) w := by
      intro y hy2
      have h1 := Classical.choose_spec (hex_u y) hy2
      have h2 := hD2_w y (u_of y) hy2 h1.1 h1.2
      have hd_eq : L.d (u_of y) = 2 := h1.2
      have hEu_le1 : E (u_of y) ≤ 1 := Nat.le_of_not_gt fun hu2 => by
        have := hd3 (u_of y) hu2; omega
      exact ⟨h1.1, h1.2, h2.1, h2.2.1, by have := h2.2.2.1; omega, h2.2.2.2.1⟩
    -- Helper: extract `2` pairs from any board `B0` with `2 ≤ pairSum G B0` (same or distinct sites)
    have pick_one_pair : ∀ (B0 : Board V), 1 ≤ pairSum G B0 → ∃ y, 2 ≤ B0 y := by
      intro B0 h1
      apply Classical.byContradiction; intro hno
      have h0 : pairSum G B0 = 0 := total_zero_of_all_zero fun v _ => by
        have : ¬ (2 ≤ B0 v) := fun h => hno ⟨v, h⟩; omega
      omega
    have less_pairSum : ∀ (B0 : Board V) (a : V), 2 ≤ B0 a → pairSum G (less B0 a 2) + 1 = pairSum G B0 := by
      intro B0 a ha2
      unfold pairSum less
      have hc : total G.verts (fun v => B0 v / 2) =
          total G.verts (fun v => (if v = a then B0 v - 2 else B0 v) / 2 + if v = a then 1 else 0) :=
        total_congr fun v _ => by by_cases h : v = a <;> simp [h] <;> omega
      rw [hc, total_add, total_ite_eq G.nodup (G.complete a) 1]
    have less_le_add : ∀ (B0 : Board V) (a : V), 2 ≤ B0 a →
        ∀ (X : Board V), leBoard X (less B0 a 2) → leBoard (addBoard (single a 2) X) B0 := by
      intro B0 a ha2 X hX v
      have hXv := hX v; simp only [addBoard, single, less] at hXv ⊢
      by_cases h : v = a
      · subst v; simp at hXv ⊢; omega
      · simp [h] at hXv ⊢; omega
    have single2_le : ∀ (B0 : Board V) (a : V), 2 ≤ B0 a → leBoard (single a 2) B0 := fun B0 a ha2 v => by
      by_cases h : v = a
      · subst v; simp [single]; omega
      · simp [single, h]
    -- Helper: `2_y + 1_{R1v}` delivers `1` to `r` whenever `G.adj y u₁`!
    have hR1_from : ∀ y, G.adj y u₁ →
        Delivers G (addBoard (single y 2) (fun z => if z ∈ R1v then 1 else 0)) r 1 := by
      intro y hyu1
      have hyu1_ne : y ≠ u₁ := fun h => G.irrefl y (h ▸ hyu1)
      let B0 := addBoard (single y 2) (fun z => if z ∈ R1v then 1 else 0)
      have hs : Step G B0 (hop B0 y u₁) := hop_step hyu1 (by simp [B0, addBoard, single])
      have hle : leBoard (fun z => if z = u₁ then 2 else if z ∈ R1v ∧ (u₁ ≠ u₁ → z ≠ u₁) then 1 else 0)
          (hop B0 y u₁) := by
        intro z
        by_cases hzu : z = u₁
        · subst z; simp [hop, hyu1_ne.symm, B0, addBoard, single, hu1_in]
        by_cases hzy : z = y
        · subst z; simp [hop, hzu, B0, addBoard, single]
        · by_cases hzr : z ∈ R1v <;> simp [hop, hzu, hzy, B0, addBoard, single, hzr]
      obtain ⟨F, hrF, hFr⟩ := delivers_mono G hle (hR1_del u₁ hu1_in)
      exact ⟨F, reach_head hs hrF, hFr⟩
    -- Helper: `2_a + 1_{qv}` (hitting `t ∈ R1v \ {u₁}` or `t = r`) + `1_{R1v \ {u₁}}` delivers `1` to `r`!
    have hQ_to_R1_delivers : ∀ (a t : V) (qv : List V),
        (t = r ∨ (t ∈ R1v ∧ t ≠ u₁)) →
        (∀ z ∈ qv, z ≠ r ∧ z ≠ u₁ ∧ z ∉ R1v) →
        Delivers G (fun z => if z = a then 2 else if z ∈ qv then 1 else 0) t 1 →
        Delivers G (addBoard (single a 2) (fun z => if z ∈ qv ∨ (z ∈ R1v ∧ z ≠ u₁) then 1 else 0)) r 1 := by
      intro a t qv ht hqv_disj hQdel
      rcases ht with rfl | ⟨ht_in, htu1⟩
      · refine delivers_mono G ?_ hQdel
        intro z
        by_cases hza : z = a
        · subst z; simp [addBoard, single]
        · by_cases hzq : z ∈ qv <;> simp [addBoard, single, hza, hzq]
      · -- First deliver `1` to `t` using `2_a + 1_{qv}`, keeping `1_{R1v \ {u₁}}` intact!
        have hdisj : leBoard
            (addBoard (fun z => if z = a then 2 else if z ∈ qv then 1 else 0)
              (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0))
            (addBoard (single a 2) (fun z => if z ∈ qv ∨ (z ∈ R1v ∧ z ≠ u₁) then 1 else 0)) := by
          intro z
          by_cases hza : z = a
          · subst z; simp only [addBoard, single, if_true]
            by_cases h1 : a ∈ R1v ∧ a ≠ u₁ <;> by_cases h2 : a ∈ qv <;> simp [h1, h2]
          · by_cases hzq : z ∈ qv
            · have hnotR : ¬ (z ∈ R1v ∧ z ≠ u₁) := fun q => (hqv_disj z hzq).2.2 q.1
              simp [addBoard, single, hza, hzq, hnotR]
            · by_cases hzR : z ∈ R1v ∧ z ≠ u₁ <;> simp [addBoard, single, hza, hzq, hzR]
        obtain ⟨F1, hrF1, hF1t⟩ := hQdel
        have hr1 := reach_add_right G (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0) hrF1
        have hle2 : leBoard (fun z => if z = t then 2 else if z ∈ R1v ∧ (t ≠ u₁ → z ≠ u₁) then 1 else 0)
            (addBoard F1 (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0)) := by
          intro z
          by_cases hzt : z = t
          · subst z; simp [addBoard, ht_in, htu1]; omega
          · by_cases hzR : z ∈ R1v ∧ z ≠ u₁ <;> simp [addBoard, hzt, htu1, hzR]
        obtain ⟨F2, hrF2, hF2r⟩ := delivers_mono G hle2 (hR1_del t ht_in)
        exact delivers_mono G hdisj ⟨F2, reach_trans hr1 hrF2, hF2r⟩
    let E' : Board V := less E x₁ 2
    have hfE' : 3 ≤ pairSum G E' := by have h := less_pairSum E x₁ hx1_2; change pairSum G E' + 1 = pairSum G E at h; omega
    -- Helper for `win_R1_plus_w2`: if `C` is disjoint from `R1v`, `C ≤ E'`, and `C` delivers `2` to `w`, False!
    have win_R1_plus_w2 : ∀ C : Board V,
        (∀ z ∈ R1v, C z = 0) → leBoard C E' → Delivers G C w 2 → False := by
      intro C hC_disj hC_le hCw2
      have hC_r : Delivers G C r 1 := send hCw2 hwr_adj (k := 1) (by omega)
      have hR1_win := hR1_from x₁ hx1u1
      have hsum_le : leBoard (addBoard C (addBoard (single x₁ 2) (fun z => if z ∈ R1v then 1 else 0))) E := by
        intro z
        by_cases hzx : z = x₁
        · subst z
          have hx1_notR : x₁ ∉ R1v := fun h => by have := hno_pair_R1v x₁ h; omega
          have hcl := hC_le x₁; simp only [E', less, if_true] at hcl
          simp [addBoard, single, hx1_notR]; omega
        by_cases hzr : z ∈ R1v
        · have hz0 := hC_disj z hzr
          have hz_odd := hodd z (hR1v_prop z hzr).1 (hR1v_prop z hzr).2.1
          simp [addBoard, single, hzx, hzr, hz0]; omega
        · have hcl := hC_le z; simp only [E', less, if_neg hzx] at hcl
          simp [addBoard, single, hzx, hzr]; omega
      exact hfail (delivers_mono G hsum_le (plus hC_r hR1_win))
    -- Main split: does `E'` have a pair site `x₂` with a `D_2`-neighbor `u₂ ≠ u₁`?
    by_cases hex2 : ∃ x₂ u₂, 2 ≤ E' x₂ ∧ G.adj x₂ u₂ ∧ L.d u₂ = 2 ∧ u₂ ≠ u₁
    · obtain ⟨x₂, u₂, hx2_2, hx2u2, hdu2, hu2_ne_u1⟩ := hex2
      have hx2_E : 2 ≤ E x₂ := by simp only [E', less] at hx2_2; split at hx2_2 <;> omega
      have hD2_u2 := hD2_w x₂ u₂ hx2_E hx2u2 hdu2
      have hu2_not_R1v : u₂ ∉ R1v := fun h => hu2_ne_u1 (hno_adj_R1v x₂ u₂ hx2_E h hx2u2)
      have hu2_E1 : E u₂ = 1 := by
        have hle : E u₂ ≤ 1 := Nat.le_of_not_gt fun h2 => by have := hd3 u₂ h2; omega
        omega
      let E'' : Board V := less E' x₂ 2
      have hfE'' : 2 ≤ pairSum G E'' := by have h := less_pairSum E' x₂ hx2_2; change pairSum G E'' + 1 = pairSum G E' at h; omega
      have hE''_le_E : leBoard E'' E := fun v => by
        simp only [E'', E', less]; split <;> split <;> omega
      -- Step 1a: Every pair site `z` of `E''` has `u_of z ∈ {u₁, u₂}`!
      have hE''_only : ∀ z, 2 ≤ E'' z → u_of z = u₁ ∨ u_of z = u₂ := by
        intro z hz2
        apply Classical.byContradiction; intro hne
        have hu_ne1 : u_of z ≠ u₁ := fun h => hne (Or.inl h)
        have hu_ne2 : u_of z ≠ u₂ := fun h => hne (Or.inr h)
        have hzE : 2 ≤ E z := Nat.le_trans hz2 (hE''_le_E z)
        have hu := hu_of z hzE
        have hu_not_R1v : u_of z ∉ R1v := fun h => hu_ne1 (hno_adj_R1v z (u_of z) hzE h hu.1)
        let C : Board V := addBoard (addBoard (single x₂ 2) (single u₂ 1))
          (addBoard (single z 2) (single (u_of z) 1))
        have hCw2 : Delivers G C w 2 :=
          plus (send (plus (parcel hx2u2 1) (self 1)) hD2_u2.2.2.2.1 (k := 1) (by omega))
               (send (plus (parcel hu.1 1) (self 1)) hu.2.2.2.2.2 (k := 1) (by omega))
        refine win_R1_plus_w2 C ?_ ?_ hCw2
        · intro v hv
          have hvx2 : v ≠ x₂ := fun h => by subst v; have := hno_pair_R1v x₂ hv; omega
          have hvu2 : v ≠ u₂ := fun h => hu2_not_R1v (h ▸ hv)
          have hvz : v ≠ z := fun h => by subst v; have := hno_pair_R1v z hv; omega
          have hvu : v ≠ u_of z := fun h => hu_not_R1v (h ▸ hv)
          simp [C, addBoard, single, hvx2, hvu2, hvz, hvu]
        · intro v
          have hx2_u2 : x₂ ≠ u₂ := fun h => G.irrefl x₂ (h ▸ hx2u2)
          have hz_u : z ≠ u_of z := fun h => G.irrefl (u_of z) (h ▸ hu.1)
          have hu2_z : u₂ ≠ z := fun h => by subst z; have := hd3 u₂ hzE; omega
          have hu_x2 : u_of z ≠ x₂ := fun h => by rw [h] at hu; have := hd3 x₂ hx2_E; omega
          have hu2_x1 : u₂ ≠ x₁ := fun h => by rw [h] at hdu2; have := hd3 x₁ hx1_2; omega
          have hu_x1 : u_of z ≠ x₁ := fun h => by rw [h] at hu; have := hd3 x₁ hx1_2; omega
          have h2le : leBoard (addBoard (single x₂ 2) (single z 2)) E' :=
            less_le_add E' x₂ hx2_2 (single z 2) (single2_le E'' z hz2)
          have hv2 := h2le v
          simp only [C, addBoard, single] at hv2 ⊢
          by_cases hv3 : v = u₂
          · subst v
            simp only [if_neg hx2_u2.symm, if_true, if_neg hu2_z, if_neg hu_ne2.symm]
            simp only [E', less, if_neg hu2_x1]; omega
          by_cases hv4 : v = u_of z
          · subst v
            simp only [if_neg hu_x2, if_neg hu_ne2, if_neg hz_u.symm, if_true]
            simp only [E', less, if_neg hu_x1]; omega
          · simp only [if_neg hv3, if_neg hv4]; omega
      -- Step 1b: `∑_{u_of z = u₂} E'' z / 2 ≤ 1` (else `u₂` gets `4` -> `2` at `w`, disjoint from `R1v`!)
      have hu2_cap : total G.verts (fun z => if u_of z = u₂ then E'' z / 2 else 0) ≤ 1 := by
        apply Nat.le_of_not_gt; intro h2
        -- Pick two pairs (`z₁`, `z₂`, possibly equal!) from `E''` with `u_of = u₂`!
        have hex1 : ∃ z₁, u_of z₁ = u₂ ∧ 2 ≤ E'' z₁ := by
          apply Classical.byContradiction; intro hno
          have h0 : total G.verts (fun z => if u_of z = u₂ then E'' z / 2 else 0) = 0 :=
            total_zero_of_all_zero fun z _ => by
              by_cases h : u_of z = u₂
              · have : ¬ (2 ≤ E'' z) := fun q => hno ⟨z, h, q⟩; simp [h]; omega
              · simp [h]
          omega
        obtain ⟨z₁, hz1u, hz1_2⟩ := hex1
        let E3 := less E'' z₁ 2
        have hex2' : ∃ z₂, u_of z₂ = u₂ ∧ 2 ≤ E3 z₂ := by
          apply Classical.byContradiction; intro hno
          have hle : total G.verts (fun z => if u_of z = u₂ then E'' z / 2 else 0) ≤ 1 := by
            have h1 : total G.verts (fun z => if u_of z = u₂ then E'' z / 2 else 0) =
                total G.verts (fun z => (if u_of z = u₂ then E3 z / 2 else 0) + if z = z₁ then 1 else 0) :=
              total_congr fun z _ => by
                by_cases h : z = z₁
                · subst z; simp [hz1u, E3, less]; omega
                · by_cases hu : u_of z = u₂ <;> simp [h, hu, E3, less]
            rw [h1, total_add, total_ite_eq G.nodup (G.complete z₁) 1]
            have h0 : total G.verts (fun z => if u_of z = u₂ then E3 z / 2 else 0) = 0 :=
              total_zero_of_all_zero fun z _ => by
                by_cases hu : u_of z = u₂
                · have : ¬ (2 ≤ E3 z) := fun q => hno ⟨z, hu, q⟩; simp [hu]; omega
                · simp [hu]
            omega
          omega
        obtain ⟨z₂, hz2u, hz2_2⟩ := hex2'
        have hz1_E : 2 ≤ E z₁ := Nat.le_trans hz1_2 (hE''_le_E z₁)
        have hz2_E : 2 ≤ E z₂ := Nat.le_trans (by simp only [E3, less] at hz2_2; split at hz2_2 <;> omega) (hE''_le_E z₂)
        have hz1a : G.adj z₁ u₂ := hz1u ▸ (hu_of z₁ hz1_E).1
        have hz2a : G.adj z₂ u₂ := hz2u ▸ (hu_of z₂ hz2_E).1
        let C : Board V := addBoard (addBoard (single x₂ 2) (addBoard (single z₁ 2) (single z₂ 2))) (single u₂ 1)
        have hCw2 : Delivers G C w 2 :=
          send (plus (plus (parcel hx2u2 1) (plus (parcel hz1a 1) (parcel hz2a 1))) (self 1))
            hD2_u2.2.2.2.1 (k := 2) (by omega)
        refine win_R1_plus_w2 C ?_ ?_ hCw2
        · intro v hv
          have hvx2 : v ≠ x₂ := fun h => by subst v; have := hno_pair_R1v x₂ hv; omega
          have hvz1 : v ≠ z₁ := fun h => by subst v; have := hno_pair_R1v z₁ hv; omega
          have hvz2 : v ≠ z₂ := fun h => by subst v; have := hno_pair_R1v z₂ hv; omega
          have hvu2 : v ≠ u₂ := fun h => hu2_not_R1v (h ▸ hv)
          simp [C, addBoard, single, hvx2, hvz1, hvz2, hvu2]
        · intro v
          have hx2_u2 : x₂ ≠ u₂ := fun h => G.irrefl x₂ (h ▸ hx2u2)
          have hz1_u2 : z₁ ≠ u₂ := fun h => G.irrefl z₁ (h ▸ hz1a)
          have hz2_u2 : z₂ ≠ u₂ := fun h => G.irrefl z₂ (h ▸ hz2a)
          have hu2_x1 : u₂ ≠ x₁ := fun h => by rw [h] at hdu2; have := hd3 x₁ hx1_2; omega
          have h3le : leBoard (addBoard (single x₂ 2) (addBoard (single z₁ 2) (single z₂ 2))) E' :=
            less_le_add E' x₂ hx2_2 _ (less_le_add E'' z₁ hz1_2 _ (single2_le E3 z₂ hz2_2))
          have hv3 := h3le v
          simp only [C, addBoard, single] at hv3 ⊢
          by_cases hv4 : v = u₂
          · subst v
            simp only [if_neg hx2_u2.symm, if_neg hz1_u2.symm, if_neg hz2_u2.symm, if_true]
            simp only [E', less, if_neg hu2_x1]; omega
          · simp only [if_neg hv4]; omega
      -- Step 1c: `∑_{u_of z = u₁} E'' z / 2 ≤ 1` (else `u₁` gets `4` -> `1` to `R1` + `1` to `w` + `x₂→u₂→w` -> `2` at `r`!)
      have hu1_cap : total G.verts (fun z => if u_of z = u₁ then E'' z / 2 else 0) ≤ 1 := by
        apply Nat.le_of_not_gt; intro h2
        have hex1 : ∃ z₁, u_of z₁ = u₁ ∧ 2 ≤ E'' z₁ := by
          apply Classical.byContradiction; intro hno
          have h0 : total G.verts (fun z => if u_of z = u₁ then E'' z / 2 else 0) = 0 :=
            total_zero_of_all_zero fun z _ => by
              by_cases h : u_of z = u₁
              · have : ¬ (2 ≤ E'' z) := fun q => hno ⟨z, h, q⟩; simp [h]; omega
              · simp [h]
          omega
        obtain ⟨z₁, hz1u, hz1_2⟩ := hex1
        let E3 := less E'' z₁ 2
        have hex2' : ∃ z₂, u_of z₂ = u₁ ∧ 2 ≤ E3 z₂ := by
          apply Classical.byContradiction; intro hno
          have hle : total G.verts (fun z => if u_of z = u₁ then E'' z / 2 else 0) ≤ 1 := by
            have h1 : total G.verts (fun z => if u_of z = u₁ then E'' z / 2 else 0) =
                total G.verts (fun z => (if u_of z = u₁ then E3 z / 2 else 0) + if z = z₁ then 1 else 0) :=
              total_congr fun z _ => by
                by_cases h : z = z₁
                · subst z; simp [hz1u, E3, less]; omega
                · by_cases hu : u_of z = u₁ <;> simp [h, hu, E3, less]
            rw [h1, total_add, total_ite_eq G.nodup (G.complete z₁) 1]
            have h0 : total G.verts (fun z => if u_of z = u₁ then E3 z / 2 else 0) = 0 :=
              total_zero_of_all_zero fun z _ => by
                by_cases hu : u_of z = u₁
                · have : ¬ (2 ≤ E3 z) := fun q => hno ⟨z, hu, q⟩; simp [hu]; omega
                · simp [hu]
            omega
          omega
        obtain ⟨z₂, hz2u, hz2_2⟩ := hex2'
        have hz1_E : 2 ≤ E z₁ := Nat.le_trans hz1_2 (hE''_le_E z₁)
        have hz2_E : 2 ≤ E z₂ := Nat.le_trans (by simp only [E3, less] at hz2_2; split at hz2_2 <;> omega) (hE''_le_E z₂)
        have hz1a : G.adj z₁ u₁ := hz1u ▸ (hu_of z₁ hz1_E).1
        have hz2a : G.adj z₂ u₁ := hz2u ▸ (hu_of z₂ hz2_E).1
        have hu1_w : G.adj u₁ w := hz1u ▸ (hu_of z₁ hz1_E).2.2.2.2.2
        -- `P4 := 2_{x₁} + 2_{x₂} + 2_{z₁} + 2_{z₂}` has `P4 + B_all1 ≤ E`!
        let P4 : Board V := addBoard (single x₁ 2) (addBoard (single x₂ 2) (addBoard (single z₁ 2) (single z₂ 2)))
        have hP4_le : leBoard (addBoard P4 B_all1) E := hP4_plus_all1 P4
          (fun v => by simp [P4, addBoard, single]; split <;> split <;> split <;> split <;> omega)
          (less_le_add E x₁ hx1_2 _ (less_le_add E' x₂ hx2_2 _ (less_le_add E'' z₁ hz1_2 _ (single2_le E3 z₂ hz2_2))))
        -- Direct clean composition:
        let D_u1 := addBoard (addBoard (single x₁ 2) (addBoard (single z₁ 2) (single z₂ 2))) (single u₁ 1)
        have h4u1 : Delivers G D_u1 u₁ 4 :=
          plus (plus (parcel hx1u1 1) (plus (parcel hz1a 1) (parcel hz2a 1))) (self 1)
        obtain ⟨Fu1, hrFu1, hFu1⟩ := h4u1
        let B_rest : Board V := addBoard (addBoard (single x₂ 2) (single u₂ 1))
          (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0)
        have hle_tot : leBoard (addBoard D_u1 B_rest) (addBoard P4 B_all1) := by
          intro v
          simp only [D_u1, B_rest, P4, B_all1, addBoard, single]
          by_cases hv_u1 : v = u₁
          · subst v; simp [hu1r, hu1w, hu2_ne_u1.symm]; omega
          by_cases hv_u2 : v = u₂
          · subst v; simp [hv_u1, hu2_not_R1v, hD2_u2.1, hD2_u2.2.1]; omega
          by_cases hv_R : v ∈ R1v
          · have hvr := (hR1v_prop v hv_R).1; have hvw := (hR1v_prop v hv_R).2.1
            simp [hv_u1, hv_u2, hv_R, hvr, hvw]; omega
          · simp [hv_u1, hv_u2, hv_R]; omega
        have hstep1 := reach_add_right G B_rest hrFu1
        -- From `4_{u₁} + B_rest`, split into `(2_{u₁} + 1_{R1v \ {u₁}}) + (2_{u₁} + 2_{x₂} + 1_{u₂})`!
        have hdelA : Delivers G (addBoard (single u₁ 2) (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0)) r 1 :=
          delivers_mono G (fun z => by
            by_cases hzu : z = u₁
            · subst z; simp [addBoard, single]
            · by_cases hzR : z ∈ R1v <;> simp [addBoard, single, hzu, hzR]) (hR1_del u₁ hu1_in)
        have hdelB : Delivers G (addBoard (single u₁ 2) (addBoard (single x₂ 2) (single u₂ 1))) r 1 :=
          send (plus (parcel hu1_w 1) (send (plus (parcel hx2u2 1) (self 1)) hD2_u2.2.2.2.1 (k := 1) (by omega)))
            hwr_adj (k := 1) (by omega)
        have hle_split : leBoard
            (addBoard (addBoard (single u₁ 2) (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0))
                      (addBoard (single u₁ 2) (addBoard (single x₂ 2) (single u₂ 1))))
            (addBoard Fu1 B_rest) := by
          intro v
          simp only [B_rest, addBoard, single]
          by_cases hv : v = u₁
          · subst v; simp; omega
          · simp [hv]; omega
        obtain ⟨F2, hrF2, hF2r⟩ := delivers_mono G hle_split (plus hdelA hdelB)
        exact hfail (delivers_mono G (leBoard_trans hle_tot hP4_le) ⟨F2, reach_trans hstep1 hrF2, hF2r⟩)
      -- Step 1d: Both counts `= 1`, so we have `z₁` (`u_of z₁ = u₁`) AND `z₂` (`u_of z₂ = u₂`), `z₁ ≠ z₂`!
      have hsum_u : pairSum G E'' ≤
          total G.verts (fun z => if u_of z = u₁ then E'' z / 2 else 0) +
          total G.verts (fun z => if u_of z = u₂ then E'' z / 2 else 0) := by
        unfold pairSum; rw [← total_add]
        apply total_le_total; intro z _
        by_cases h2 : 2 ≤ E'' z
        · rcases hE''_only z h2 with h | h <;> simp [h, hu2_ne_u1, hu2_ne_u1.symm]
        · have : E'' z / 2 = 0 := by omega
          simp [this]
      have hex_z1 : ∃ z₁, u_of z₁ = u₁ ∧ 2 ≤ E'' z₁ := by
        apply Classical.byContradiction; intro hno
        have h0 : total G.verts (fun z => if u_of z = u₁ then E'' z / 2 else 0) = 0 :=
          total_zero_of_all_zero fun z _ => by
            by_cases h : u_of z = u₁
            · have : ¬ (2 ≤ E'' z) := fun q => hno ⟨z, h, q⟩; simp [h]; omega
            · simp [h]
        omega
      have hex_z2 : ∃ z₂, u_of z₂ = u₂ ∧ 2 ≤ E'' z₂ := by
        apply Classical.byContradiction; intro hno
        have h0 : total G.verts (fun z => if u_of z = u₂ then E'' z / 2 else 0) = 0 :=
          total_zero_of_all_zero fun z _ => by
            by_cases h : u_of z = u₂
            · have : ¬ (2 ≤ E'' z) := fun q => hno ⟨z, h, q⟩; simp [h]; omega
            · simp [h]
        omega
      obtain ⟨z₁, hz1u, hz1_2⟩ := hex_z1
      obtain ⟨z₂, hz2u, hz2_2⟩ := hex_z2
      have hz12 : z₁ ≠ z₂ := fun h => hu2_ne_u1 (by rw [← hz2u, ← h, hz1u])
      have hz1_E : 2 ≤ E z₁ := Nat.le_trans hz1_2 (hE''_le_E z₁)
      have hz2_E : 2 ≤ E z₂ := Nat.le_trans hz2_2 (hE''_le_E z₂)
      have hz1a : G.adj z₁ u₁ := hz1u ▸ (hu_of z₁ hz1_E).1
      have hz2a : G.adj z₂ u₂ := hz2u ▸ (hu_of z₂ hz2_E).1
      have hu1_w : G.adj u₁ w := hz1u ▸ (hu_of z₁ hz1_E).2.2.2.2.2
      let P4 : Board V := addBoard (single x₁ 2) (addBoard (single x₂ 2) (addBoard (single z₁ 2) (single z₂ 2)))
      have hP4_le : leBoard (addBoard P4 B_all1) E := hP4_plus_all1 P4
        (fun v => by simp [P4, addBoard, single]; split <;> split <;> split <;> split <;> omega)
        (less_le_add E x₁ hx1_2 _ (less_le_add E' x₂ hx2_2 _ (less_le_add E'' z₁ hz1_2 _
          (single2_le (less E'' z₁ 2) z₂ (by simp only [less, if_neg hz12.symm]; exact hz2_2)))))
      -- Step 1e: Take shortest walk `Q` in `G - u₁` from `{x₁}` to `T := (R1v \ {u₁}) ∪ {w, u₂, r}`!
      let T1 : V → Prop := fun v => v = w ∨ v = u₂ ∨ v = r ∨ (v ∈ R1v ∧ v ≠ u₁)
      have hx1_ne_u1 : x₁ ≠ u₁ := fun h => G.irrefl x₁ (h ▸ hx1u1)
      have hx1_notT : ¬ T1 x₁ := by
        intro h; rcases h with h1 | h1 | h1 | ⟨hm, _⟩
        · rw [h1] at hx1_2; omega
        · have h3 := hd3 x₁ hx1_2; rw [h1] at h3; omega
        · rw [h1] at hx1_2; omega
        · have := hno_pair_R1v x₁ hm; omega
      have hex_Q1 : ∃ k s t, s = x₁ ∧ T1 t ∧ WalkLen (off G (fun v => v = u₁)) s t k := by
        obtain ⟨k, hwk⟩ := walkAvoid_to_off_walkLen (fun v => v = u₁) (fun x hx => by simp [hx])
          (hk.2 [u₁] (by simp) x₁ r (by simp [hx1_ne_u1]) (by simp [hu1r.symm]))
        exact ⟨k, x₁, r, rfl, Or.inr (Or.inr (Or.inl rfl)), hwk⟩
      obtain ⟨s, t, qv, hs_eq, htT, hqv_spec, hQdel⟩ :=
        shortest_walk_off_ST (G := G) (fun v => v = u₁) (fun v => v = x₁) T1
          (fun x hx => hx ▸ hx1_notT) hex_Q1
      subst s
      have hqv_clean : ∀ z ∈ qv, z ≠ r ∧ z ≠ w ∧ z ≠ u₁ ∧ z ≠ u₂ ∧ z ∉ R1v := by
        intro z hz
        obtain ⟨_, hnt, hnu1⟩ := hqv_spec z hz
        refine ⟨fun q => hnt (Or.inr (Or.inr (Or.inl q))),
                fun q => hnt (Or.inl q), hnu1,
                fun q => hnt (Or.inr (Or.inl q)),
                fun q => hnt (Or.inr (Or.inr (Or.inr ⟨q, hnu1⟩)))⟩
      rcases htT with htw | htu2 | htr_or_R1
      · -- `t = w`: `x₁ → Q → w` + `x₂ → u₂ → w` → `2_w → 1_r` AND `z₁ → u₁ → R1v → r` → `1_r`!
        subst t
        let B1 := addBoard (fun z => if z = x₁ then 2 else if z ∈ qv then 1 else 0)
                           (addBoard (single x₂ 2) (single u₂ 1))
        let B2 := addBoard (single z₁ 2) (fun z => if z ∈ R1v then 1 else 0)
        have hdel1 : Delivers G B1 r 1 :=
          send (plus hQdel (send (plus (parcel hx2u2 1) (self 1)) hD2_u2.2.2.2.1 (k := 1) (by omega)))
            hwr_adj (k := 1) (by omega)
        have hdel2 : Delivers G B2 r 1 := hR1_from z₁ hz1a
        have hle : leBoard (addBoard B1 B2) (addBoard P4 B_all1) := by
          intro v; simp only [B1, B2, P4, B_all1, addBoard, single]
          by_cases hx1v : v = x₁
          · subst v
            have hx1_notR : x₁ ∉ R1v := fun h => by have := hno_pair_R1v x₁ h; omega
            have hx1_ne_u2 : x₁ ≠ u₂ := fun h => by have h3 := hd3 x₁ hx1_2; rw [h] at h3; omega
            simp [hx1_notR, hx1_ne_u2]; omega
          by_cases hq : v ∈ qv
          · have hc := hqv_clean v hq
            simp [hx1v, hq, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2]; omega
          by_cases hu2 : v = u₂
          · subst v; simp [hx1v, hq, hu2_not_R1v, hD2_u2.1, hD2_u2.2.1]; omega
          by_cases hR : v ∈ R1v
          · have hr1 := (hR1v_prop v hR).1; have hw1 := (hR1v_prop v hR).2.1
            simp [hx1v, hq, hu2, hR, hr1, hw1]; omega
          · simp [hx1v, hq, hu2, hR]; omega
        exact hfail (delivers_mono G (leBoard_trans hle hP4_le) (plus hdel1 hdel2))
      · -- `t = u₂`: `(x₁ → Q → u₂) + (x₂ → u₂) + (z₂ → u₂) + 1_{u₂} = 4_{u₂} → 2_w → 1_r` AND `z₁ → u₁ → R1v → r`!
        subst t
        let B1 := addBoard (fun z => if z = x₁ then 2 else if z ∈ qv then 1 else 0)
                           (addBoard (addBoard (single x₂ 2) (single z₂ 2)) (single u₂ 1))
        let B2 := addBoard (single z₁ 2) (fun z => if z ∈ R1v then 1 else 0)
        have hdel1 : Delivers G B1 r 1 :=
          send (send (plus hQdel (plus (plus (parcel hx2u2 1) (parcel hz2a 1)) (self 1)))
            hD2_u2.2.2.2.1 (k := 2) (by omega)) hwr_adj (k := 1) (by omega)
        have hdel2 : Delivers G B2 r 1 := hR1_from z₁ hz1a
        have hle : leBoard (addBoard B1 B2) (addBoard P4 B_all1) := by
          intro v; simp only [B1, B2, P4, B_all1, addBoard, single]
          by_cases hx1v : v = x₁
          · subst v
            have hx1_notR : x₁ ∉ R1v := fun h => by have := hno_pair_R1v x₁ h; omega
            have hx1_ne_u2 : x₁ ≠ u₂ := fun h => by have h3 := hd3 x₁ hx1_2; rw [h] at h3; omega
            simp [hx1_notR, hx1_ne_u2]; omega
          by_cases hq : v ∈ qv
          · have hc := hqv_clean v hq
            simp [hx1v, hq, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2]; omega
          by_cases hu2 : v = u₂
          · subst v; simp [hx1v, hq, hu2_not_R1v, hD2_u2.1, hD2_u2.2.1]; omega
          by_cases hR : v ∈ R1v
          · have hr1 := (hR1v_prop v hR).1; have hw1 := (hR1v_prop v hR).2.1
            simp [hx1v, hq, hu2, hR, hr1, hw1]; omega
          · simp [hx1v, hq, hu2, hR]; omega
        exact hfail (delivers_mono G (leBoard_trans hle hP4_le) (plus hdel1 hdel2))
      · -- `t = r` or `t ∈ R1v \ {u₁}`: `x₁ → Q → t → R1v\u₁ → r` (`1_r`) AND `z₁→u₁→w` + `x₂→u₂→w` (`2_w→1_r`)!
        let B1 := addBoard (single x₁ 2) (fun z => if z ∈ qv ∨ (z ∈ R1v ∧ z ≠ u₁) then 1 else 0)
        let B2 := addBoard (addBoard (single z₁ 2) (single u₁ 1)) (addBoard (single x₂ 2) (single u₂ 1))
        have hdel1 : Delivers G B1 r 1 := hQ_to_R1_delivers x₁ t qv htr_or_R1
          (fun z hz => let hc := hqv_clean z hz; ⟨hc.1, hc.2.2.1, hc.2.2.2.2⟩) hQdel
        have hdel2 : Delivers G B2 r 1 :=
          send (plus (send (plus (parcel hz1a 1) (self 1)) hu1_w (k := 1) (by omega))
                     (send (plus (parcel hx2u2 1) (self 1)) hD2_u2.2.2.2.1 (k := 1) (by omega)))
            hwr_adj (k := 1) (by omega)
        have hle : leBoard (addBoard B1 B2) (addBoard P4 B_all1) := by
          intro v; simp only [B1, B2, P4, B_all1, addBoard, single]
          by_cases hv_u1 : v = u₁
          · subst v
            have hnq : u₁ ∉ qv := fun h => (hqv_clean u₁ h).2.2.1 rfl
            simp [hnq, hu2_ne_u1.symm, hu1r, hu1w]; omega
          by_cases hv_u2 : v = u₂
          · subst v
            have hnq : u₂ ∉ qv := fun h => (hqv_clean u₂ h).2.2.2.1 rfl
            simp [hv_u1, hnq, hu2_not_R1v, hD2_u2.1, hD2_u2.2.1]; omega
          by_cases hq : v ∈ qv
          · have hc := hqv_clean v hq
            simp [hv_u1, hv_u2, hq, hc.1, hc.2.1]; omega
          by_cases hR : v ∈ R1v
          · have hr1 := (hR1v_prop v hR).1; have hw1 := (hR1v_prop v hR).2.1
            simp [hv_u1, hv_u2, hq, hR, hr1, hw1]; omega
          · simp [hv_u1, hv_u2, hq, hR]; omega
        exact hfail (delivers_mono G (leBoard_trans hle hP4_le) (plus hdel1 hdel2))
    · -- Case 2: EVERY pair site of `E'` has ONLY `u₁` as `D_2`-neighbor!
      have hall_u1 : ∀ y, 2 ≤ E' y → u_of y = u₁ := by
        intro y hy2
        have hyE : 2 ≤ E y := by simp only [E', less] at hy2; split at hy2 <;> omega
        have hu := hu_of y hyE
        apply Classical.byContradiction; intro hne
        exact hex2 ⟨y, u_of y, hy2, hu.1, hu.2.1, hne⟩
      -- Pick `3` pairs `y₁, y₂, y₃` from `E'` (`pairSum G E' ≥ 3`), ALL adjacent to `u₁`, with `u₁ ∼ w`!
      obtain ⟨y₁, hy1_2⟩ := pick_one_pair E' (by omega)
      let E2 := less E' y₁ 2
      have hfE2 : 2 ≤ pairSum G E2 := by have h := less_pairSum E' y₁ hy1_2; change pairSum G E2 + 1 = pairSum G E' at h; omega
      obtain ⟨y₂, hy2_2⟩ := pick_one_pair E2 (by omega)
      let E3 := less E2 y₂ 2
      have hfE3 : 1 ≤ pairSum G E3 := by have h := less_pairSum E2 y₂ hy2_2; change pairSum G E3 + 1 = pairSum G E2 at h; omega
      obtain ⟨y₃, hy3_2⟩ := pick_one_pair E3 (by omega)
      have hy2_E' : 2 ≤ E' y₂ := by simp only [E2, less] at hy2_2; split at hy2_2 <;> omega
      have hy3_E' : 2 ≤ E' y₃ := by
        simp only [E3, E2, less] at hy3_2; split at hy3_2 <;> split at hy3_2 <;> omega
      have hy1_E : 2 ≤ E y₁ := by simp only [E', less] at hy1_2; split at hy1_2 <;> omega
      have hy2_E : 2 ≤ E y₂ := by simp only [E', less] at hy2_E'; split at hy2_E' <;> omega
      have hy3_E : 2 ≤ E y₃ := by simp only [E', less] at hy3_E'; split at hy3_E' <;> omega
      have hy1u : u_of y₁ = u₁ := hall_u1 y₁ hy1_2
      have hy2u : u_of y₂ = u₁ := hall_u1 y₂ hy2_E'
      have hy3u : u_of y₃ = u₁ := hall_u1 y₃ hy3_E'
      have hy1a : G.adj y₁ u₁ := hy1u ▸ (hu_of y₁ hy1_E).1
      have hy2a : G.adj y₂ u₁ := hy2u ▸ (hu_of y₂ hy2_E).1
      have hy3a : G.adj y₃ u₁ := hy3u ▸ (hu_of y₃ hy3_E).1
      have hu1_w : G.adj u₁ w := hy1u ▸ (hu_of y₁ hy1_E).2.2.2.2.2
      let P4 : Board V := addBoard (single x₁ 2) (addBoard (single y₁ 2) (addBoard (single y₂ 2) (single y₃ 2)))
      have hP4_le : leBoard (addBoard P4 B_all1) E := hP4_plus_all1 P4
        (fun v => by simp [P4, addBoard, single]; split <;> split <;> split <;> split <;> omega)
        (less_le_add E x₁ hx1_2 _ (less_le_add E' y₁ hy1_2 _ (less_le_add E2 y₂ hy2_2 _ (single2_le E3 y₃ hy3_2))))
      -- Take shortest walk `Q` in `G - u₁` from `{x₁}` to `T2 := (R1v \ {u₁}) ∪ {w, r}`!
      let T2 : V → Prop := fun v => v = w ∨ v = r ∨ (v ∈ R1v ∧ v ≠ u₁)
      have hx1_ne_u1 : x₁ ≠ u₁ := fun h => G.irrefl x₁ (h ▸ hx1u1)
      have hx1_notT : ¬ T2 x₁ := by
        intro h; rcases h with h1 | h1 | ⟨hm, _⟩
        · rw [h1] at hx1_2; omega
        · rw [h1] at hx1_2; omega
        · have := hno_pair_R1v x₁ hm; omega
      have hex_Q2 : ∃ k s t, s = x₁ ∧ T2 t ∧ WalkLen (off G (fun v => v = u₁)) s t k := by
        obtain ⟨k, hwk⟩ := walkAvoid_to_off_walkLen (fun v => v = u₁) (fun x hx => by simp [hx])
          (hk.2 [u₁] (by simp) x₁ r (by simp [hx1_ne_u1]) (by simp [hu1r.symm]))
        exact ⟨k, x₁, r, rfl, Or.inr (Or.inl rfl), hwk⟩
      obtain ⟨s, t, qv, hs_eq, htT, hqv_spec, hQdel⟩ :=
        shortest_walk_off_ST (G := G) (fun v => v = u₁) (fun v => v = x₁) T2
          (fun x hx => hx ▸ hx1_notT) hex_Q2
      subst s
      have hqv_clean : ∀ z ∈ qv, z ≠ r ∧ z ≠ w ∧ z ≠ u₁ ∧ z ∉ R1v := by
        intro z hz
        obtain ⟨_, hnt, hnu1⟩ := hqv_spec z hz
        refine ⟨fun q => hnt (Or.inr (Or.inl q)),
                fun q => hnt (Or.inl q), hnu1,
                fun q => hnt (Or.inr (Or.inr ⟨q, hnu1⟩))⟩
      -- In BOTH outcomes, `y₁, y₂, y₃` + `1_{u₁}` deliver `4` to `u₁`!
      let D_u1 := addBoard (addBoard (single y₁ 2) (addBoard (single y₂ 2) (single y₃ 2))) (single u₁ 1)
      have h4u1 : Delivers G D_u1 u₁ 4 :=
        plus (plus (parcel hy1a 1) (plus (parcel hy2a 1) (parcel hy3a 1))) (self 1)
      rcases htT with htw | htr_or_R1
      · -- `t = w`: `4_{u₁}` splits into `(2_{u₁} + 1_{R1v \ {u₁}} → 1_r)` AND `(2_{u₁} → 1_w)` + `(x₁ → Q → w)` → `2_w → 1_r`!
        subst t
        obtain ⟨Fu1, hrFu1, hFu1⟩ := h4u1
        let B_rest : Board V := addBoard (fun z => if z = x₁ then 2 else if z ∈ qv then 1 else 0)
          (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0)
        have hle_tot : leBoard (addBoard D_u1 B_rest) (addBoard P4 B_all1) := by
          intro v; simp only [D_u1, B_rest, P4, B_all1, addBoard, single]
          by_cases hx1v : v = x₁
          · subst v
            have hx1_notR : x₁ ∉ R1v := fun h => by have := hno_pair_R1v x₁ h; omega
            simp [hx1_notR, hx1_ne_u1]; omega
          by_cases hv_u1 : v = u₁
          · subst v
            have hnq : u₁ ∉ qv := fun h => (hqv_clean u₁ h).2.2.1 rfl
            simp [hx1v, hnq, hu1r, hu1w]
          by_cases hq : v ∈ qv
          · have hc := hqv_clean v hq
            simp [hx1v, hv_u1, hq, hc.1, hc.2.1, hc.2.2.2]
          by_cases hR : v ∈ R1v
          · have hr1 := (hR1v_prop v hR).1; have hw1 := (hR1v_prop v hR).2.1
            simp [hx1v, hv_u1, hq, hR, hr1, hw1]
          · simp [hx1v, hv_u1, hq, hR]
        have hstep1 := reach_add_right G B_rest hrFu1
        have hdelA : Delivers G (addBoard (single u₁ 2) (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0)) r 1 :=
          delivers_mono G (fun z => by
            by_cases hzu : z = u₁
            · subst z; simp [addBoard, single]
            · by_cases hzR : z ∈ R1v <;> simp [addBoard, single, hzu, hzR]) (hR1_del u₁ hu1_in)
        have hdelB : Delivers G (addBoard (single u₁ 2) (fun z => if z = x₁ then 2 else if z ∈ qv then 1 else 0)) r 1 :=
          send (plus (parcel hu1_w 1) hQdel) hwr_adj (k := 1) (by omega)
        have hle_split : leBoard
            (addBoard (addBoard (single u₁ 2) (fun z => if z ∈ R1v ∧ z ≠ u₁ then 1 else 0))
                      (addBoard (single u₁ 2) (fun z => if z = x₁ then 2 else if z ∈ qv then 1 else 0)))
            (addBoard Fu1 B_rest) := by
          intro v; simp only [B_rest, addBoard, single]
          by_cases hv : v = u₁
          · subst v; simp; omega
          · simp [hv]; omega
        obtain ⟨F2, hrF2, hF2r⟩ := delivers_mono G hle_split (plus hdelA hdelB)
        exact hfail (delivers_mono G (leBoard_trans hle_tot hP4_le) ⟨F2, reach_trans hstep1 hrF2, hF2r⟩)
      · -- `t = r` or `t ∈ R1v \ {u₁}`: `x₁ → Q → t → R1v \ {u₁} → r` (`1_r`) AND `4_{u₁} → 2_w → 1_r`!
        let B1 := addBoard (single x₁ 2) (fun z => if z ∈ qv ∨ (z ∈ R1v ∧ z ≠ u₁) then 1 else 0)
        have hdel1 : Delivers G B1 r 1 := hQ_to_R1_delivers x₁ t qv htr_or_R1
          (fun z hz => let hc := hqv_clean z hz; ⟨hc.1, hc.2.2.1, hc.2.2.2⟩) hQdel
        have hdel2 : Delivers G D_u1 r 1 :=
          send (send h4u1 hu1_w (k := 2) (by omega)) hwr_adj (k := 1) (by omega)
        have hle : leBoard (addBoard B1 D_u1) (addBoard P4 B_all1) := by
          intro v; simp only [B1, D_u1, P4, B_all1, addBoard, single]
          by_cases hv_u1 : v = u₁
          · subst v
            have hnq : u₁ ∉ qv := fun h => (hqv_clean u₁ h).2.2.1 rfl
            simp [hnq, hu1r, hu1w]; omega
          by_cases hq : v ∈ qv
          · have hc := hqv_clean v hq
            simp [hv_u1, hq, hc.1, hc.2.1]; omega
          by_cases hR : v ∈ R1v
          · have hr1 := (hR1v_prop v hR).1; have hw1 := (hR1v_prop v hR).2.1
            simp [hv_u1, hq, hR, hr1, hw1]; omega
          · simp [hv_u1, hq, hR]
        exact hfail (delivers_mono G (leBoard_trans hle hP4_le) (plus hdel1 hdel2))

/-- **UNIVERSAL FILL-FREE `e ≥ 2` THEOREM (`fill_free_evenCount_ge_3`):**
    On ANY 2-connected ecc-3 graph `G`, EVERY fill-free board `E` failing 2-delivery with
    `p + 1 ≤ oddCount G E + pairSum G E` (`s ≥ 1`) has at least `2` non-root even sites
    (`3 ≤ evenCount G E`, hence `4 + (p - n) ≤ pairSum G E`)! -/
theorem fill_free_evenCount_ge_3 (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {E : Board V}
    (hff : ∀ x y, 2 ≤ E x → G.adj x y → E y % 2 = 1)
    (hs1 : piRooted G c r 1 + 1 ≤ oddCount G E + pairSum G E)
    (hfail : ¬ Delivers G E r 2) :
    3 ≤ evenCount G E := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have heo := evenCount_add_oddCount G E
  have hmass := mass_eq_two_pairSum_add_odd G E
  -- First, `E r = 0` (else `mass E ≥ p + 2`, so `E - 1_r` solves `r`, giving `2` at `r`!)
  have hEr : E r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    have hW := light up (W := single r 1)
      (fun v => by by_cases h : v = r <;> simp [single, h]; omega) (self 1) hfail
    rw [mass_single] at hW
    have hE_ev : evenCount G E ≤ G.order := by omega
    have hpair1 : 1 ≤ pairSum G E := by omega
    omega
  -- Hence `1 ≤ evenCount G E` (`r` is even) and `pairSum G E ≥ evenCount G E + (p - n) + 1`!
  have hEr_ev : 1 ≤ evenCount G E := by
    unfold evenCount
    have h := le_total_of_mem (f := fun v => if E v % 2 = 0 then 1 else 0) (G.complete r)
    rw [if_pos (by omega)] at h; exact h
  apply Classical.byContradiction; intro hlt3
  by_cases he1 : evenCount G E ≤ 1
  · exact fill_free_evenCount_ne_1 hk hEr he1 (by omega) hfail
  · have he2 : evenCount G E = 2 := by omega
    -- Extract the unique non-root even vertex `w`!
    have hex_w : ∃ w, w ≠ r ∧ E w % 2 = 0 := by
      apply Classical.byContradiction; intro hno
      have hle : evenCount G E ≤ 1 := by
        unfold evenCount
        have h1 : total G.verts (fun v => if E v % 2 = 0 then 1 else 0) ≤
            total G.verts (fun v => if v = r then 1 else 0) :=
          total_le_total fun v _ => by
            by_cases h : v = r
            · subst v; simp [hEr]
            · have : E v % 2 ≠ 0 := fun q => hno ⟨v, h, q⟩
              simp [h, this]
        rw [total_ite_eq G.nodup (G.complete r) 1] at h1; exact h1
      omega
    obtain ⟨w, hwr, hEw_ev⟩ := hex_w
    have hodd : ∀ v, v ≠ r → v ≠ w → E v % 2 = 1 := by
      intro v hvr hvw
      apply Classical.byContradiction; intro hne
      have hEv0 : E v % 2 = 0 := by omega
      have h3 : 3 ≤ evenCount G E := by
        unfold evenCount
        have hle : total G.verts (fun x => (if x = r then 1 else 0) +
            ((if x = w then 1 else 0) + (if x = v then 1 else 0))) ≤
            total G.verts (fun x => if E x % 2 = 0 then 1 else 0) :=
          total_le_total fun x _ => by
            by_cases h1 : x = r
            · subst x; simp [hwr.symm, hvr.symm, hEr]
            by_cases h2 : x = w
            · subst x; simp [h1, hvw.symm, hEw_ev]
            by_cases h3 : x = v
            · subst x; simp [h1, h2, hEv0]
            · simp [h1, h2, h3]
        rw [total_add, total_add, total_ite_eq G.nodup (G.complete r) 1,
          total_ite_eq G.nodup (G.complete w) 1, total_ite_eq G.nodup (G.complete v) 1] at hle
        omega
      omega
    -- Show `E w = 0`: if `2 ≤ E w`, then `pairSum G E ≥ 3` and `ceilHalf E v ≥ 1` for every `v ≠ r`,
    -- which is ruled out by `vertexCut_pair_defeat` (analogously to `fill_free_evenCount_ne_1`).
    have hEw0 : E w = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hEw2 : 2 ≤ E w := by omega
      have hnc : ¬ CoversDist G E (single r 2) := fun hc =>
        hfail (delivers_iff_coversDist_single.mpr hc)
      obtain ⟨c₁, hdef⟩ := vertexCut_pair_defeat hnc
      rw [part_single] at hdef
      have hrin : Prepub.VertexCut.inner c₁ r = true := by
        cases h : Prepub.VertexCut.inner c₁ r <;> simp [h] at hdef ⊢ <;> omega
      rw [if_pos hrin] at hdef
      have hex_x : ∃ x, c₁.a x = true := by
        apply Classical.byContradiction; intro hno
        have hca_f : ∀ v, c₁.a v = false := fun v => by
          cases h : c₁.a v; rfl; exact (hno ⟨v, h⟩).elim
        have hsum : pairSum G E ≤
            Prepub.part G (Prepub.VertexCut.inner c₁) (halfFloor E) +
            Prepub.part G (Prepub.mid G c₁) (ceilHalf E) := by
          unfold pairSum Prepub.part mass halfFloor ceilHalf
          rw [← total_add]; apply total_le_total; intro v _
          have ha := hca_f v
          cases hb : c₁.b v <;> simp [Prepub.VertexCut.inner, Prepub.mid, ha, hb] <;> omega
        omega
      obtain ⟨x, hxa⟩ := hex_x
      obtain ⟨z₁, z₂, hz12, hz1, hz2⟩ := cut_mid_ge_two hk c₁ hxa hrin
      have hz1r : z₁ ≠ r := fun h => mid_not_inner (h ▸ hz1) hrin
      have hz2r : z₂ ≠ r := fun h => mid_not_inner (h ▸ hz2) hrin
      have hch_ge1 : ∀ v, v ≠ r → 1 ≤ ceilHalf E v := fun v hvr => by
        unfold ceilHalf
        by_cases hvw : v = w
        · subst v; omega
        · have := hodd v hvr hvw; omega
      have h2mid : 2 ≤ Prepub.part G (Prepub.mid G c₁) (ceilHalf E) := by
        unfold Prepub.part mass
        have hle : total G.verts (fun v => (if v = z₁ then 1 else 0) + (if v = z₂ then 1 else 0)) ≤
            total G.verts (fun v => if Prepub.mid G c₁ v = true then ceilHalf E v else 0) :=
          total_le_total fun v _ => by
            by_cases h1 : v = z₁
            · subst v; have := hch_ge1 z₁ hz1r; simp [hz1, hz12]; omega
            by_cases h2 : v = z₂
            · subst v; have := hch_ge1 z₂ hz2r; simp [hz2, h1]; omega
            · simp [h1, h2]
        rw [total_add, total_ite_eq G.nodup (G.complete z₁) 1,
          total_ite_eq G.nodup (G.complete z₂) 1] at hle
        omega
      omega
    -- Now `E w = 0` and `pairSum G E ≥ 3`!
    by_cases hf3 : pairSum G E = 3
    · have hpn : p = G.order := by omega
      have up_n : HasRootedUpper G r 1 G.order := hpn ▸ up
      have hno4 : ∀ W, leBoard W E → mass G W ≤ 4 → ¬ Solves G W r := fun W hle hm hwin => by
        have hW := light up hle hwin hfail; omega
      exact fill_free_e1_f3_impossible d hk up_n hEr hff hwr hEw0 hodd hf3 hno4 hfail
    · have hf4 : 4 ≤ pairSum G E := by omega
      have hno4 : ∀ W, leBoard W E → mass G W ≤ 4 → ¬ Solves G W r := fun W hle hm hwin => by
        have hW := light up hle hwin hfail; omega
      exact fill_free_e1_f4_impossible d hk hEr hff hwr hEw0 hodd hf4 hno4 hfail

/-- **Universal cheap-win reduction (`cheap_win_forces_s1_bounded`):**
    On ANY 2-connected ecc-3 graph `G`, if a losing prism board `(A, B)` at mass `≥ 2p` has ANY
    winning sub-board `W ≤ B + ⌊A/2⌋` of cost `≤ 8` (or more generally `f + j + s ≤ 7`), then:
    - donor surplus `s = 1`,
    - donor fill count `1 ≤ k ≤ 2` (`B` is NOT fill-free),
    - `5 ≤ pairSum G B ≤ 6`, `pairSum G B + pairSum G A ≤ 6`, `pairSum G A ≤ 1`,
    - `piRooted G c r 1 ≤ G.order + 1` (`δ ≤ 1`),
    - and at most `10` non-root vertices fail to be odd in both `A` and `B`
      (`G.order ≤ bothOdd G A B + 11`, in fact `G.order + 2 * (p - G.order) + 1 ≤ bothOdd G A B + 2 * (f + j)`). -/
theorem cheap_win_forces_s1_bounded (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hcheap : ∃ W, leBoard W (addBoard B (halfFloor A)) ∧ mass G W ≤ 8 ∧ Solves G W r) :
    oddCount G B + pairSum G B = piRooted G c r 1 + 1 ∧
    5 ≤ pairSum G B ∧ pairSum G B ≤ 6 ∧
    pairSum G B + pairSum G A ≤ 6 ∧
    piRooted G c r 1 ≤ G.order + 1 ∧
    G.order + 2 * (piRooted G c r 1 - G.order) + 1 ≤
      bothOdd G A B + 2 * (pairSum G B + pairSum G A) := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have hs1 : p + 1 ≤ oddCount G B + pairSum G B := gap_pos up bad big
  let s := oddCount G B + pairSum G B - p
  obtain ⟨W, hWle, hWm, hWwin⟩ := hcheap
  have hpb : pairSum G B + pairSum G A + s < mass G W :=
    pairs_bound up bad (by omega) hWle hWwin
  have hsmall : pairSum G B + pairSum G A + s ≤ 7 := by omega
  have hs_eq1 : oddCount G B + pairSum G B = p + 1 := by
    apply Classical.byContradiction; intro hne
    have hs2 : p + 2 ≤ oddCount G B + pairSum G B := by omega
    exact bad (surplus_two_cheap_wins c d hk big hs2 (by omega))
  -- Fill reduction `B ⇝ E1`: `B` cannot be fill-free (`k ≥ 1`), and `evenCount G E1 ≥ 3`!
  have hpair_ge : (p - G.order) + 5 ≤ pairSum G B := by
    by_cases hffB : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1
    · exact (bad (fill_free_prism_wins c d hk big hffB)).elim
    · have hex_fill : ∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0 := by
        apply Classical.byContradiction; intro hno
        exact hffB fun x y hx2 hadj => by
          apply Classical.byContradiction; intro hne
          exact hno ⟨x, y, hx2, hadj, by omega⟩
      obtain ⟨x, y, hx2, hadj, hevy⟩ := hex_fill
      obtain ⟨B1, hr1, hf1, ho1⟩ := fill_one hadj hx2 hevy
      obtain ⟨E1, fk1, hr2, hf2, ho2, hff1⟩ := fill (G := G) B1
      have hfailB : ¬ Delivers G B r 2 := fun h => bad (by
        obtain ⟨D, hrD, hD⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r) (by rwa [two_one])
        exact ⟨D, hrD, hD⟩)
      have hfailE1 : ¬ Delivers G E1 r 2 := fails_after (reach_trans hr1 hr2) hfailB
      have he3 : 3 ≤ evenCount G E1 := fill_free_evenCount_ge_3 c d hk hff1 (by omega) hfailE1
      have heo1 := evenCount_add_oddCount G E1
      omega
  have hAr0 : A r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    exact bad ⟨two A B, .refl _, by simp [two]; omega⟩
  have hBr0 : B r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    have hfailB : ¬ Delivers G B r 2 := fun h => bad (by
      obtain ⟨D, hrD, hD⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r) (by rwa [two_one])
      exact ⟨D, hrD, hD⟩)
    have hW := light up (W := single r 1)
      (fun v => by by_cases h : v = r <;> simp [single, h]; omega) (self 1) hfailB
    rw [mass_single] at hW
    have hmB := mass_eq_two_pairSum_add_odd G B
    omega
  have hbo := both_odd (G := G) hAr0 hBr0
  have hmA := mass_eq_two_pairSum_add_odd G A
  have hmB := mass_eq_two_pairSum_add_odd G B
  exact ⟨hs_eq1, by omega, by omega, by omega, by omega, by omega⟩

end Seven
