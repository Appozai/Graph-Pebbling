import CompleteBipartiteExact

/-! Exact guarded-root response on complete bipartite graphs, sharp positive
`K_{2,m}` guarded fan capacities, and the saturated radius-two guarded response
(allowing arbitrary edges inside the middle and far layers). -/

namespace PaperY2.GuardedBiclique

open PaperY2
open PaperY2.CompleteBipartiteExact

/-- Odd-credit carry available from `K` far/extra pairs and `O` odd middle residues. -/
def carry (K O : ℕ) : ℕ := min K ((K + O) / 2)

theorem carry_profile (K O : ℕ) :
    carry K O ≤ K ∧ 2 * carry K O ≤ K + O ∧
      carry K O + (carry K O - O) ≤ K := by
  unfold carry; omega

theorem carry_mono_left {K₁ K₂ O : ℕ} (h : K₁ ≤ K₂) :
    carry K₁ O ≤ carry K₂ O := by
  unfold carry; omega

theorem carry_lipschitz_left (K d O : ℕ) :
    carry (K + d) O ≤ carry K O + d := by
  unfold carry; omega

theorem carry_le_iff (K O R : ℕ) :
    carry K O ≤ R ↔ K ≤ R ∨ K + O ≤ 2 * R + 1 := by
  unfold carry; omega

/-! ### Saturated radius-two guarded response (arbitrary same-layer edges) -/

/-- A graph `G` is saturated radius-two around root `r` with middle layer `M`
and far layer `F` if `M` and `F` are disjoint, cover `V \ {r}`, `M` is nonempty,
every vertex of `M` is adjacent to `r` and to every vertex of `F`, and `r` has
no edge to `F`. Arbitrary edges inside `M` and inside `F` are permitted. -/
structure IsSaturatedRad2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (M F : Finset V) : Prop where
  middle_nonempty : M.Nonempty
  r_not_mem_M : r ∉ M
  r_not_mem_F : r ∉ F
  disjoint_MF : Disjoint M F
  cover : ∀ v, v = r ∨ v ∈ M ∨ v ∈ F
  adj_r_M : ∀ m ∈ M, G.Adj r m
  adj_M_F : ∀ m ∈ M, ∀ f ∈ F, G.Adj m f
  not_adj_r_F : ∀ f ∈ F, ¬ G.Adj r f

def layerPairs {V : Type*} (S : Finset V) (C g : Config V) : ℕ :=
  ∑ v ∈ S, (C v - g v) / 2

def layerOdd {V : Type*} (S : Finset V) (C g : Config V) : ℕ :=
  ∑ v ∈ S, (C v - g v) % 2

def satResponse {V : Type*} (r : V) (M F : Finset V) (C g : Config V) : ℕ :=
  C r + layerPairs M C g + carry (layerPairs F C g) (layerOdd M C g)

/-- Helper: `∑ v ∈ S, (r_v + inc_v) / 2 ≤ carry (∑ v ∈ S, inc_v) (∑ v ∈ S, r_v)`
whenever every `r_v ≤ 1`. -/
private theorem sum_half_add_le_carry {V : Type*} (S : Finset V)
    (r inc : V → ℕ) (hr : ∀ v ∈ S, r v ≤ 1) :
    (∑ v ∈ S, (r v + inc v) / 2) ≤ carry (∑ v ∈ S, inc v) (∑ v ∈ S, r v) := by
  unfold carry
  apply Nat.le_min.mpr
  constructor
  · apply Finset.sum_le_sum
    intro v hv
    have := hr v hv
    omega
  · have h2 : 2 * ∑ v ∈ S, (r v + inc v) / 2 ≤ (∑ v ∈ S, inc v) + ∑ v ∈ S, r v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      omega
    omega

/-- Upper bound for saturated radius-two guarded response against arbitrary
legal schedules (including guard loans, root firings, and same-layer edges). -/
theorem satRad2_guardedReach_upper {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {M F : Finset V}
    (hsat : IsSaturatedRad2 G r M F)
    (C g : Config V) (hguard : ∀ v, g v ≤ C v) {q : ℕ}
    (hreach : GuardedReach G C g r q) :
    q ≤ satResponse r M F C g := by
  rcases hreach with ⟨E, hsteps, hq, hfinal⟩
  let D : Config V := fun v => if v = r then max q (g r) else g v
  have hcov : Covers G C D := ⟨E, hsteps, fun v => by
    by_cases hv : v = r
    · subst hv; simp [D]; exact ⟨hq, hfinal v⟩
    · simp [D, hv]; exact hfinal v⟩
  obtain ⟨f, hfadj, hfbal⟩ := (steps_iff_edgeSupported_integerBalance G C D).mp hcov
  -- Define aggregated crossing flows.
  let Y := ∑ m ∈ M, f m r
  let Rout := ∑ m ∈ M, f r m
  let X := ∑ j ∈ F, ∑ m ∈ M, f j m
  let Z := ∑ m ∈ M, ∑ j ∈ F, f m j
  let U := ∑ m ∈ M, ∑ m' ∈ M, f m m'
  let Vflow := ∑ j ∈ F, ∑ j' ∈ F, f j j'
  -- No edges between r and F.
  have hf_rF : ∀ j ∈ F, f r j = 0 := fun j hj => by
    by_contra hn
    exact hsat.not_adj_r_F j hj (hfadj r j (Nat.pos_of_ne_zero hn))
  have hf_Fr : ∀ j ∈ F, f j r = 0 := fun j hj => by
    by_contra hn
    exact hsat.not_adj_r_F j hj ((G.adj_comm _ _).mp (hfadj j r (Nat.pos_of_ne_zero hn)))
  -- Split a sum over univ into {r}, M, F.
  have sum_split : ∀ (φ : V → ℕ), (∑ v, φ v) = φ r + (∑ m ∈ M, φ m) + ∑ j ∈ F, φ j := by
    intro φ
    have hdisj_r : r ∉ M ∪ F := fun h =>
      (Finset.mem_union.mp h).elim hsat.r_not_mem_M hsat.r_not_mem_F
    have huniv : Finset.univ = insert r (M ∪ F) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
      exact hsat.cover v
    rw [huniv, Finset.sum_insert hdisj_r, Finset.sum_union hsat.disjoint_MF]
    omega
  -- Root balance: q + 2 * Rout ≤ C r + Y.
  have hroot_bal : q + 2 * Rout ≤ C r + Y := by
    have hb := hfbal r
    have hDr : q ≤ D r := by simp [D]
    have hfrr : f r r = 0 := by
      by_contra hn; exact G.loopless.irrefl r (hfadj r r (Nat.pos_of_ne_zero hn))
    have hin_r : incoming f r = Y := by
      unfold incoming; rw [sum_split]; simp [hfrr, Finset.sum_eq_zero hf_Fr, Y]
    have hout_r : outgoing f r = Rout := by
      unfold outgoing; rw [sum_split]; simp [hfrr, Finset.sum_eq_zero hf_rF, Rout]
    rw [hin_r, hout_r] at hb; omega
  -- Far-layer balance: X ≤ K + Z.
  have hfar_bal : X ≤ layerPairs F C g + Z := by
    have hloc : ∀ j ∈ F, outgoing f j ≤ (C j - g j) / 2 + incoming f j := by
      intro j hj
      have hb := hfbal j
      have hjne : j ≠ r := fun h => hsat.r_not_mem_F (h ▸ hj)
      have hDj : D j = g j := by simp [D, hjne]
      have hg := hguard j
      rw [hDj] at hb; omega
    have hsum_out : (∑ j ∈ F, outgoing f j) = X + Vflow := by
      have : ∀ j ∈ F, outgoing f j = (∑ m ∈ M, f j m) + ∑ j' ∈ F, f j j' := by
        intro j hj; unfold outgoing; rw [sum_split]; simp [hf_Fr j hj]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    have hsum_in : (∑ j ∈ F, incoming f j) = Z + Vflow := by
      have : ∀ j ∈ F, incoming f j = (∑ m ∈ M, f m j) + ∑ j' ∈ F, f j' j := by
        intro j hj; unfold incoming; rw [sum_split]; simp [hf_rF j hj]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_comm
    have hsum_le : (∑ j ∈ F, outgoing f j) ≤ layerPairs F C g + ∑ j ∈ F, incoming f j := by
      unfold layerPairs; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hloc
    rw [hsum_out, hsum_in] at hsum_le; omega
  -- Middle-layer balance: Y + Z + U ≤ S + carry (X + U + Rout) O.
  have hmid_bal : Y + Z + U ≤ layerPairs M C g + carry (X + U + Rout) (layerOdd M C g) := by
    have hloc : ∀ m ∈ M, outgoing f m ≤ (C m - g m) / 2 + ((C m - g m) % 2 + incoming f m) / 2 := by
      intro m hm
      have hb := hfbal m
      have hmne : m ≠ r := fun h => hsat.r_not_mem_M (h ▸ hm)
      have hDm : D m = g m := by simp [D, hmne]
      have hg := hguard m
      rw [hDm] at hb; omega
    have hsum_out : (∑ m ∈ M, outgoing f m) = Y + Z + U := by
      have : ∀ m ∈ M, outgoing f m = f m r + (∑ m' ∈ M, f m m') + ∑ j ∈ F, f m j := fun m _ => by
        unfold outgoing; exact sum_split (fun v => f m v)
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib]
      dsimp [Y, Z, U]; omega
    have hsum_in : (∑ m ∈ M, incoming f m) = X + U + Rout := by
      have : ∀ m ∈ M, incoming f m = f r m + (∑ m' ∈ M, f m' m) + ∑ j ∈ F, f j m := fun m _ => by
        unfold incoming; exact sum_split (fun v => f v m)
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hU : (∑ m ∈ M, ∑ m' ∈ M, f m' m) = U := Finset.sum_comm
      have hX : (∑ m ∈ M, ∑ j ∈ F, f j m) = X := Finset.sum_comm
      dsimp [Rout]; rw [hU, hX]; omega
    have hstep1 : Y + Z + U ≤ layerPairs M C g + ∑ m ∈ M, ((C m - g m) % 2 + incoming f m) / 2 := by
      rw [← hsum_out]
      unfold layerPairs; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hloc
    have hstep2 := sum_half_add_le_carry M (fun m => (C m - g m) % 2) (incoming f) (fun _ _ => by omega)
    rw [hsum_in] at hstep2
    exact hstep1.trans (Nat.add_le_add_left hstep2 _)
  -- Combine using monotonicity and 1-Lipschitzness of `carry`.
  have hc1 : carry (X + U + Rout) (layerOdd M C g) ≤
      carry (layerPairs F C g) (layerOdd M C g) + (Z + U + Rout) := by
    calc
      carry (X + U + Rout) (layerOdd M C g)
          ≤ carry (layerPairs F C g + (Z + U + Rout)) (layerOdd M C g) :=
        carry_mono_left (by omega)
      _ ≤ carry (layerPairs F C g) (layerOdd M C g) + (Z + U + Rout) :=
        carry_lipschitz_left _ _ _
  unfold satResponse; omega

/-- Constructive attainment for saturated radius-two guarded response: uses
only the cross edges `F → M → r` and never fires `r` or same-layer edges. -/
theorem satRad2_guardedReach_attained {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {M F : Finset V}
    (hsat : IsSaturatedRad2 G r M F)
    (C g : Config V) (hguard : ∀ v, g v ≤ C v) :
    ∃ E, Steps G C E ∧ E r = satResponse r M F C g ∧ ∀ v, g v ≤ E v := by
  let S := layerPairs M C g
  let O := layerOdd M C g
  let K := layerPairs F C g
  let c := carry K O
  let m0 : V := hsat.middle_nonempty.choose
  have hm0 : m0 ∈ M := hsat.middle_nonempty.choose_spec
  let Om : Finset V := M.filter fun m => (C m - g m) % 2 = 1
  have hOm_card : Om.card = O := by
    unfold O layerOdd Om
    calc
      (M.filter fun m => (C m - g m) % 2 = 1).card =
          ∑ m ∈ M, if (C m - g m) % 2 = 1 then 1 else 0 := by simp
      _ = ∑ m ∈ M, (C m - g m) % 2 :=
        Finset.sum_congr rfl fun m _ => by
          by_cases h : (C m - g m) % 2 = 1
          · simp [h]
          · simp [h]; omega
  -- Choose arrivals `extra` on M summing to `K` producing at least `c` extra pairs.
  have hex_extra : ∃ extra : V → ℕ,
      (∀ v, v ∉ M → extra v = 0) ∧
      (∑ m ∈ M, extra m) = K ∧
      c ≤ ∑ m ∈ M, ((C m - g m) % 2 + extra m) / 2 := by
    by_cases hKO : K ≤ Om.card
    · obtain ⟨T, hTO, hTcard⟩ := Finset.exists_subset_card_eq hKO
      let extra : V → ℕ := fun v => if v ∈ T then 1 else 0
      refine ⟨extra, fun v hv => by simp [extra]; intro h; exact hv (Finset.mem_filter.mp (hTO h)).1, ?_, ?_⟩
      · have : (∑ m ∈ M, extra m) = T.card := by
          have hsub : T ⊆ M := fun v hv => (Finset.mem_filter.mp (hTO hv)).1
          calc
            ∑ m ∈ M, (if m ∈ T then 1 else 0) = (M.filter (· ∈ T)).card := by
              rw [Finset.sum_boole]; simp
            _ = T.card := by congr 1; ext v; simp; exact fun h => hsub h
        rw [this, hTcard]
      · have hterm : ∀ m ∈ M, (if m ∈ T then (1 : ℕ) else 0) ≤ ((C m - g m) % 2 + extra m) / 2 := by
          intro m _
          by_cases hmT : m ∈ T
          · have hodd := (Finset.mem_filter.mp (hTO hmT)).2
            simp [extra, hmT, hodd]
          · simp [extra, hmT]
        have hsum := Finset.sum_le_sum hterm
        have hsub : T ⊆ M := fun v hv => (Finset.mem_filter.mp (hTO hv)).1
        have hTsum : (∑ m ∈ M, if m ∈ T then (1 : ℕ) else 0) = K := by
          rw [show (∑ m ∈ M, if m ∈ T then (1 : ℕ) else 0) = (M.filter (· ∈ T)).card by
            rw [Finset.sum_boole]; simp]
          have : M.filter (· ∈ T) = T := by ext v; simp; exact fun h => hsub h
          rw [this, hTcard]
        rw [hTsum] at hsum
        exact le_trans (Nat.min_le_left _ _) hsum
    · have hOK : Om.card < K := Nat.lt_of_not_ge hKO
      let rem := K - Om.card
      let extra : V → ℕ := fun v => (if v ∈ Om then 1 else 0) + if v = m0 then rem else 0
      refine ⟨extra, fun v hv => by
        have h1 : v ∉ Om := fun h => hv (Finset.mem_filter.mp h).1
        have h2 : v ≠ m0 := fun h => hv (h ▸ hm0)
        simp [extra, h1, h2], ?_, ?_⟩
      · rw [show (∑ m ∈ M, extra m) = (∑ m ∈ M, if m ∈ Om then 1 else 0) +
            ∑ m ∈ M, if m = m0 then rem else 0 from Finset.sum_add_distrib]
        have h1 : (∑ m ∈ M, if m ∈ Om then (1 : ℕ) else 0) = Om.card := by
          rw [show (∑ m ∈ M, if m ∈ Om then (1 : ℕ) else 0) = (M.filter (· ∈ Om)).card by
            rw [Finset.sum_boole]; simp]
          congr 1; ext v; simp [Om]
        have h2 : (∑ m ∈ M, if m = m0 then rem else 0) = rem := by simp [hm0]
        rw [h1, h2]; dsimp [rem]; omega
      · have hterm : ∀ m ∈ M, (if m ∈ Om then (1 : ℕ) else 0) + (if m = m0 then rem / 2 else 0) ≤
            ((C m - g m) % 2 + extra m) / 2 := by
          intro m hm
          by_cases hOm : m ∈ Om
          · have hodd := (Finset.mem_filter.mp hOm).2
            by_cases hmeq : m = m0
            · subst hmeq; simp only [extra, hOm, ite_true]; omega
            · simp only [extra, hOm, hmeq, ite_true, ite_false]; omega
          · by_cases hmeq : m = m0
            · subst hmeq; simp only [extra, hOm, ite_true, ite_false]; omega
            · simp only [extra, hOm, hmeq, ite_false]; omega
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib] at hsum
        have h1 : (∑ m ∈ M, if m ∈ Om then (1 : ℕ) else 0) = Om.card := by
          rw [show (∑ m ∈ M, if m ∈ Om then (1 : ℕ) else 0) = (M.filter (· ∈ Om)).card by
            rw [Finset.sum_boole]; simp]
          congr 1; ext v; simp [Om]
        have h2 : (∑ m ∈ M, if m = m0 then rem / 2 else 0) = rem / 2 := by simp [hm0]
        rw [h1, h2] at hsum
        have hc_le : c ≤ Om.card + rem / 2 := by
          dsimp [c, rem]; rw [hOm_card]; unfold carry; omega
        exact le_trans hc_le hsum
  obtain ⟨extra, _, hextra_sum, hgain⟩ := hex_extra
  -- Build a full transport from F (supplies `(C j - g j) / 2`) to M (demands `extra m`).
  let rows : {j : V // j ∈ F} → ℕ := fun j => (C j.val - g j.val) / 2
  let cols : {m : V // m ∈ M} → ℕ := fun m => extra m.val
  have htot_eq : (∑ j, rows j) = ∑ m, cols m := by
    have h1 : (∑ j : {j : V // j ∈ F}, (C j.val - g j.val) / 2) = K := by
      simp only [Finset.univ_eq_attach]; exact Finset.sum_attach F (fun j => (C j - g j) / 2)
    have h2 : (∑ m : {m : V // m ∈ M}, extra m.val) = K := by
      rw [show (∑ m : {m : V // m ∈ M}, extra m.val) = ∑ m ∈ M, extra m by
        simp only [Finset.univ_eq_attach]; exact Finset.sum_attach M extra]
      exact hextra_sum
    exact h1.trans h2.symm
  obtain ⟨tmat, hrow, hcol⟩ := exists_full_transport rows cols htot_eq
  let sendM : V → ℕ := fun m => (C m - g m) / 2 + ((C m - g m) % 2 + extra m) / 2
  let f : V → V → ℕ := fun u v =>
    if hu : u ∈ F then
      if hv : v ∈ M then tmat ⟨u, hu⟩ ⟨v, hv⟩ else 0
    else if u ∈ M ∧ v = r then sendM u else 0
  let q := satResponse r M F C g
  let D : Config V := fun v => if v = r then max q (g r) else g v
  have hcov : Covers G C D := by
    apply (steps_iff_edgeSupported_integerBalance G C D).mpr
    refine ⟨f, ?_, ?_⟩
    · intro u v hp
      by_cases hu : u ∈ F
      · by_cases hv : v ∈ M
        · exact (G.adj_comm _ _).mp (hsat.adj_M_F v hv u hu)
        · simp [f, hu, hv] at hp
      · by_cases hmr : u ∈ M ∧ v = r
        · rcases hmr with ⟨hm, rfl⟩; exact (G.adj_comm _ _).mp (hsat.adj_r_M u hm)
        · simp [f, hu, hmr] at hp
    · intro v
      rcases hsat.cover v with hv_eq | hvM | hvF
      · rw [hv_eq]
        have hnotF : r ∉ F := hsat.r_not_mem_F
        have hnotM : r ∉ M := hsat.r_not_mem_M
        have hout : outgoing f r = 0 := by
          unfold outgoing; apply Finset.sum_eq_zero; intro w _; simp [f, hnotF, hnotM]
        have hin : incoming f r = ∑ m ∈ M, sendM m := by
          unfold incoming
          have : ∀ u, f u r = if u ∈ M then sendM u else 0 := fun u => by
            by_cases huF : u ∈ F
            · have huM : u ∉ M := Finset.disjoint_right.mp hsat.disjoint_MF huF
              simp [f, huF, huM, hnotM]
            · by_cases huM : u ∈ M <;> simp [f, huF, huM]
          rw [Finset.sum_congr rfl fun u _ => this u]; simp
        have hsum_send : S + c ≤ ∑ m ∈ M, sendM m := by
          dsimp [sendM]; rw [Finset.sum_add_distrib]
          exact Nat.add_le_add_left hgain _
        have hDr : D r = max q (g r) := by simp [D]
        have hnat : D r + 2 * outgoing f r ≤ C r + incoming f r := by
          rw [hDr, hout, hin, mul_zero, add_zero]
          have hg := hguard r
          apply max_le
          · show C r + S + c ≤ C r + ∑ m ∈ M, sendM m
            rw [Nat.add_assoc]; exact Nat.add_le_add_left hsum_send _
          · exact le_trans hg (Nat.le_add_right _ _)
        exact_mod_cast hnat
      · have hvne : v ≠ r := fun h => hsat.r_not_mem_M (h ▸ hvM)
        have hnotF : v ∉ F := Finset.disjoint_left.mp hsat.disjoint_MF hvM
        have hout : outgoing f v = sendM v := by
          unfold outgoing
          have : ∀ w, f v w = if w = r then sendM v else 0 := fun w => by
            simp [f, hnotF, hvM]
          rw [Finset.sum_congr rfl fun w _ => this w]; simp
        have hin : incoming f v = extra v := by
          unfold incoming
          have : ∀ u, f u v = if hu : u ∈ F then tmat ⟨u, hu⟩ ⟨v, hvM⟩ else 0 := fun u => by
            by_cases hu : u ∈ F
            · simp [f, hu, hvM]
            · simp [f, hu, hvne]
          rw [Finset.sum_congr rfl fun u _ => this u]
          have hsum_eq : (∑ u : V, if hu : u ∈ F then tmat ⟨u, hu⟩ ⟨v, hvM⟩ else 0) =
              ∑ j : {j : V // j ∈ F}, tmat j ⟨v, hvM⟩ := by
            have hfilt : (∑ u : V, if hu : u ∈ F then tmat ⟨u, hu⟩ ⟨v, hvM⟩ else 0) =
                ∑ u ∈ F.attach, tmat u ⟨v, hvM⟩ := by
              symm
              calc
                ∑ u ∈ F.attach, tmat u ⟨v, hvM⟩
                    = ∑ u ∈ F, if hu : u ∈ F then tmat ⟨u, hu⟩ ⟨v, hvM⟩ else 0 := by
                  rw [← Finset.sum_attach F (fun u => if hu : u ∈ F then tmat ⟨u, hu⟩ ⟨v, hvM⟩ else 0)]
                  exact Finset.sum_congr rfl fun j _ => by simp [j.property]
                _ = ∑ u : V, if hu : u ∈ F then tmat ⟨u, hu⟩ ⟨v, hvM⟩ else 0 := by
                  apply Finset.sum_subset (Finset.subset_univ _)
                  intro u _ hu; simp [hu]
            rw [hfilt]; rfl
          rw [hsum_eq, hcol ⟨v, hvM⟩]
        rw [hout, hin]; simp [D, hvne, sendM]; have := hguard v; omega
      · have hvne : v ≠ r := fun h => hsat.r_not_mem_F (h ▸ hvF)
        have hnotM : v ∉ M := Finset.disjoint_right.mp hsat.disjoint_MF hvF
        have hin : incoming f v = 0 := by
          unfold incoming; apply Finset.sum_eq_zero; intro u _
          by_cases hu : u ∈ F <;> simp [f, hu, hnotM, hvne]
        have hout : outgoing f v = (C v - g v) / 2 := by
          unfold outgoing
          have : ∀ w, f v w = if hw : w ∈ M then tmat ⟨v, hvF⟩ ⟨w, hw⟩ else 0 := fun w => by
            simp [f, hvF]
          rw [Finset.sum_congr rfl fun w _ => this w]
          have hsum_eq : (∑ w : V, if hw : w ∈ M then tmat ⟨v, hvF⟩ ⟨w, hw⟩ else 0) =
              ∑ m : {m : V // m ∈ M}, tmat ⟨v, hvF⟩ m := by
            have hfilt : (∑ w : V, if hw : w ∈ M then tmat ⟨v, hvF⟩ ⟨w, hw⟩ else 0) =
                ∑ w ∈ M.attach, tmat ⟨v, hvF⟩ w := by
              symm
              calc
                ∑ w ∈ M.attach, tmat ⟨v, hvF⟩ w
                    = ∑ w ∈ M, if hw : w ∈ M then tmat ⟨v, hvF⟩ ⟨w, hw⟩ else 0 := by
                  rw [← Finset.sum_attach M (fun w => if hw : w ∈ M then tmat ⟨v, hvF⟩ ⟨w, hw⟩ else 0)]
                  exact Finset.sum_congr rfl fun m _ => by simp [m.property]
                _ = ∑ w : V, if hw : w ∈ M then tmat ⟨v, hvF⟩ ⟨w, hw⟩ else 0 := by
                  apply Finset.sum_subset (Finset.subset_univ _)
                  intro w _ hw; simp [hw]
            rw [hfilt]; rfl
          rw [hsum_eq, hrow ⟨v, hvF⟩]
        rw [hin, hout]; simp [D, hvne]; have := hguard v; omega
  rcases hcov with ⟨E, hsteps, hdom⟩
  have hguardE : ∀ v, g v ≤ E v := fun v => by
    have := hdom v
    by_cases hv : v = r
    · subst hv; simp [D] at this; exact this.2
    · simpa [D, hv] using this
  have hlow : q ≤ E r := by
    have := hdom r; simp [D] at this; exact this.1
  have hup : E r ≤ q :=
    satRad2_guardedReach_upper hsat C g hguard ⟨E, hsteps, le_rfl, hguardE⟩
  exact ⟨E, hsteps, Nat.le_antisymm hup hlow, hguardE⟩

/-- Exact characterization of guarded reachability on any saturated radius-two
graph. -/
theorem satRad2_guardedReach_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {M F : Finset V}
    (hsat : IsSaturatedRad2 G r M F)
    (C g : Config V) (hguard : ∀ v, g v ≤ C v) (q : ℕ) :
    GuardedReach G C g r q ↔ q ≤ satResponse r M F C g := by
  constructor
  · exact satRad2_guardedReach_upper hsat C g hguard
  · intro hq
    obtain ⟨E, hs, hEq, hg⟩ := satRad2_guardedReach_attained hsat C g hguard
    exact ⟨E, hs, hEq ▸ hq, hg⟩

/-! ### Exact guarded response on `K_{a,b}` -/

def guardedTarget {a b : ℕ} (g : Config (V a b)) (r : Fin a) (q : ℕ) : Config (V a b) :=
  fun v => if v = Sum.inl r then q else g v

def middlePairs {a b : ℕ} (C g : Config (V a b)) : ℕ :=
  ∑ j : Fin b, (C (Sum.inr j) - g (Sum.inr j)) / 2

def middleOdd {a b : ℕ} (C g : Config (V a b)) : ℕ :=
  ∑ j : Fin b, (C (Sum.inr j) - g (Sum.inr j)) % 2

def farPairs {a b : ℕ} (C g : Config (V a b)) (r : Fin a) : ℕ :=
  ∑ i ∈ Finset.univ.erase r, (C (Sum.inl i) - g (Sum.inl i)) / 2

def response {a b : ℕ} (C g : Config (V a b)) (r : Fin a) : ℕ :=
  C (Sum.inl r) + middlePairs C g + carry (farPairs C g r) (middleOdd C g)

private theorem K_isSaturatedRad2 {a b : ℕ} (r : Fin a) (hb : 0 < b) :
    IsSaturatedRad2 (K a b) (Sum.inl r)
      (Finset.univ.image Sum.inr)
      ((Finset.univ.erase r).image Sum.inl) where
  middle_nonempty := ⟨Sum.inr ⟨0, hb⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  r_not_mem_M := by simp
  r_not_mem_F := by simp
  disjoint_MF := Finset.disjoint_left.mpr fun x hM hF => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hF
    cases heq
  cover := fun v => by
    cases v with
    | inl i =>
      by_cases h : i = r
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)))
    | inr j => exact Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  adj_r_M := fun m hm => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm; simp [K, completeBipartiteGraph]
  adj_M_F := fun m hm f hf => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    simp [K, completeBipartiteGraph]
  not_adj_r_F := fun f hf => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; simp [K, completeBipartiteGraph]

private theorem satResponse_eq_response {a b : ℕ} (C g : Config (V a b)) (r : Fin a) :
    satResponse (Sum.inl r) (Finset.univ.image Sum.inr)
      ((Finset.univ.erase r).image Sum.inl) C g = response C g r := by
  unfold satResponse response layerPairs layerOdd middlePairs middleOdd farPairs
  rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]

theorem guardedReach_upper {a b : ℕ} (C g : Config (V a b)) (r : Fin a)
    (hb : 0 < b) (hguard : ∀ v, g v ≤ C v) {q : ℕ}
    (hreach : GuardedReach (K a b) C g (Sum.inl r) q) :
    q ≤ response C g r := by
  rw [← satResponse_eq_response]
  exact satRad2_guardedReach_upper (K_isSaturatedRad2 r hb) C g hguard hreach

theorem guardedReach_attained {a b : ℕ} (C g : Config (V a b)) (r : Fin a)
    (hb : 0 < b) (hguard : ∀ v, g v ≤ C v) :
    ∃ E, Steps (K a b) C E ∧ E (Sum.inl r) = response C g r ∧ ∀ v, g v ≤ E v := by
  rw [← satResponse_eq_response]
  exact satRad2_guardedReach_attained (K_isSaturatedRad2 r hb) C g hguard

theorem guardedReach_iff {a b : ℕ} (C g : Config (V a b)) (r : Fin a)
    (hb : 0 < b) (hguard : ∀ v, g v ≤ C v) (q : ℕ) :
    GuardedReach (K a b) C g (Sum.inl r) q ↔ q ≤ response C g r := by
  rw [← satResponse_eq_response]
  exact satRad2_guardedReach_iff (K_isSaturatedRad2 r hb) C g hguard q

/-- Exact unguarded one-root reachability on `K_{a,b}` (with `b > 0`). -/
theorem canReachK_iff {a b : ℕ} (C : Config (V a b)) (r : Fin a)
    (hb : 0 < b) (q : ℕ) :
    CanReachK (K a b) C (Sum.inl r) q ↔
      q ≤ C (Sum.inl r) + (∑ i ∈ Finset.univ.erase r, C (Sum.inl i) / 2) +
            (∑ j : Fin b, C (Sum.inr j) / 2) ∧
      2 * q ≤ 2 * C (Sum.inl r) + 2 * (∑ j : Fin b, C (Sum.inr j) / 2) +
            (∑ j : Fin b, C (Sum.inr j) % 2) +
            (∑ i ∈ Finset.univ.erase r, C (Sum.inl i) / 2) := by
  have hiff : CanReachK (K a b) C (Sum.inl r) q ↔
      GuardedReach (K a b) C (fun _ => 0) (Sum.inl r) q := by
    constructor
    · rintro ⟨E, hs, hq⟩; exact ⟨E, hs, hq, fun _ => Nat.zero_le _⟩
    · rintro ⟨E, hs, hq, _⟩; exact ⟨E, hs, hq⟩
  rw [hiff, guardedReach_iff C (fun _ => 0) r hb (fun _ => Nat.zero_le _) q]
  unfold response carry middlePairs middleOdd farPairs
  simp only [Nat.sub_zero]
  omega

/-! ### Sharp positive `K_{2,m}` guarded fan capacities -/

/-- Exact maximum total losing mass on `K_{2,m}` (`m ≥ 1`) with root baseline
`L ∈ {0, 1}`, target `T > L`, all branches and the far hub initially at least `1`,
final guard `1` on `a` chosen branches (`0 ≤ a ≤ m`), and optional final guard
`g ∈ {0, 1}` on the far hub. -/
def fanTotalMax (T L m a g : ℕ) : ℕ :=
  max (2 * T - 1 - L + m + a + g) (4 * T - 1 - 3 * L + 2 * a + g - m)

/-- Exact maximum losing excess above the initial baseline `m + 1 + L`. -/
def fanCap (T L m a g : ℕ) : ℕ :=
  max (2 * T - 2 - 2 * L + a + g) (4 * T - 2 - 4 * L + 2 * a + g - 2 * m)

private def fanGuard {m : ℕ} (S : Finset (Fin m)) (g : ℕ) : Config (V 2 m) := fun v =>
  match v with
  | Sum.inl 0 => 0
  | Sum.inl 1 => g
  | Sum.inr j => if j ∈ S then 1 else 0

/-- Admissibility for the positive `K_{2,m}` guarded fan problem. -/
def FanAdmissible {m : ℕ} (L : ℕ) (C : Config (V 2 m)) : Prop :=
  (if L = 0 then C (Sum.inl 0) = 0 else 1 ≤ C (Sum.inl 0)) ∧
  1 ≤ C (Sum.inl 1) ∧
  ∀ j : Fin m, 1 ≤ C (Sum.inr j)

private theorem sum_fin2 (φ : Fin 2 → ℕ) : (∑ i : Fin 2, φ i) = φ 0 + φ 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Upper bound: every losing admissible configuration on `K_{2,m}` has total
mass at most `fanTotalMax` (and excess at most `fanCap`). -/
theorem fan_guarded_losing_upper {m : ℕ} (hm : 0 < m)
    (T L : ℕ) (hL : L ≤ 1) (hT : L < T)
    (S : Finset (Fin m)) (g : ℕ) (hg : g ≤ 1)
    (C : Config (V 2 m)) (hadm : FanAdmissible L C)
    (hlose : ¬ GuardedReach (K 2 m) C (fanGuard S g) (Sum.inl 0) T) :
    mass C ≤ fanTotalMax T L m S.card g ∧
    mass C - (m + 1 + L) ≤ fanCap T L m S.card g := by
  have hguard : ∀ v, fanGuard S g v ≤ C v := fun v => by
    cases v with
    | inl i =>
      match i with
      | ⟨0, _⟩ => simp [fanGuard]
      | ⟨1, _⟩ => simp [fanGuard]; have := hadm.2.1; omega
    | inr j =>
      simp [fanGuard]; split_ifs
      · exact hadm.2.2 j
      · exact Nat.zero_le _
  have hresp_lt : response C (fanGuard S g) 0 < T := by
    by_contra hge
    exact hlose ((guardedReach_iff C (fanGuard S g) 0 hm hguard T).mpr (by omega))
  let H := C (Sum.inl 0)
  let M := middlePairs C (fanGuard S g)
  let O := middleOdd C (fanGuard S g)
  let Kval := farPairs C (fanGuard S g) 0
  have hHL : L ≤ H := by
    have := hadm.1
    by_cases h0 : L = 0 <;> simp [h0] at this <;> dsimp [H] <;> omega
  have hM_def : M = ∑ j : Fin m, (C (Sum.inr j) - (if j ∈ S then 1 else 0)) / 2 := rfl
  have hO_def : O = ∑ j : Fin m, (C (Sum.inr j) - (if j ∈ S then 1 else 0)) % 2 := rfl
  have hK_def : Kval = (C (Sum.inl 1) - g) / 2 := by
    unfold Kval farPairs
    have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [this]; simp [fanGuard]
  have hbranch_mass : (∑ j : Fin m, C (Sum.inr j)) = 2 * M + O + S.card := by
    have hsplit : ∀ j : Fin m,
        C (Sum.inr j) =
          2 * ((C (Sum.inr j) - (if j ∈ S then 1 else 0)) / 2) +
          (C (Sum.inr j) - (if j ∈ S then 1 else 0)) % 2 +
          (if j ∈ S then 1 else 0) := by
      intro j
      have hpos := hadm.2.2 j
      by_cases hj : j ∈ S <;> simp [hj] <;> omega
    calc
      ∑ j : Fin m, C (Sum.inr j)
          = ∑ j : Fin m, (2 * ((C (Sum.inr j) - (if j ∈ S then 1 else 0)) / 2) +
              (C (Sum.inr j) - (if j ∈ S then 1 else 0)) % 2 +
              (if j ∈ S then 1 else 0)) := Finset.sum_congr rfl fun j _ => hsplit j
      _ = 2 * M + O + S.card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [hM_def, hO_def]
  have hmass_le : mass C ≤ H + 2 * M + O + S.card + 2 * Kval + g + 1 := by
    have hsum : mass C = H + C (Sum.inl 1) + ∑ j : Fin m, C (Sum.inr j) := by
      unfold mass; rw [Fintype.sum_sum_type, sum_fin2]
    have hfar : C (Sum.inl 1) ≤ 2 * Kval + g + 1 := by
      rw [hK_def]; have := hadm.2.1; omega
    rw [hsum, hbranch_mass]; omega
  -- Lower bound on unguarded branches: 2*M + O ≥ m - S.card.
  have h2MO_low : m - S.card ≤ 2 * M + O := by
    have hge : ∀ j : Fin m, (if j ∈ S then 0 else 1) ≤ C (Sum.inr j) - (if j ∈ S then 1 else 0) := by
      intro j; have := hadm.2.2 j; by_cases hj : j ∈ S <;> simp [hj] <;> omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hge j
    have hleft : (∑ j : Fin m, if j ∈ S then 0 else (1 : ℕ)) = m - S.card := by
      have htot : (∑ j : Fin m, ((if j ∈ S then (1 : ℕ) else 0) + (if j ∈ S then 0 else 1))) = m := by
        calc
          ∑ j : Fin m, ((if j ∈ S then (1 : ℕ) else 0) + (if j ∈ S then 0 else 1))
              = ∑ _ : Fin m, (1 : ℕ) := Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ S <;> simp [hk]
          _ = m := by simp
      rw [Finset.sum_add_distrib] at htot
      have hS : (∑ j : Fin m, if j ∈ S then (1 : ℕ) else 0) = S.card := by simp
      omega
    have hright : (∑ j : Fin m, (C (Sum.inr j) - if j ∈ S then 1 else 0)) = 2 * M + O := by
      rw [hM_def, hO_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by omega
    rw [hleft, hright] at hsum; exact hsum
  have hO_le : O ≤ m := by
    rw [hO_def]
    calc
      ∑ j : Fin m, (C (Sum.inr j) - if j ∈ S then 1 else 0) % 2
          ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = m := by simp
  have hresp_eq : response C (fanGuard S g) 0 = H + M + carry Kval O := rfl
  let R := T - 1 - H - M
  have hc_le : carry Kval O ≤ R := by rw [hresp_eq] at hresp_lt; omega
  have hScard_le : S.card ≤ m := by
    simpa using Finset.card_le_univ S
  have hcases := (carry_le_iff Kval O R).mp hc_le
  have hbound : mass C ≤ fanTotalMax T L m S.card g := by
    unfold fanTotalMax
    rcases hcases with h1 | h2
    · exact le_trans (by omega : mass C ≤ 2 * T - 1 - L + m + S.card + g) (le_max_left _ _)
    · exact le_trans (by omega : mass C ≤ 4 * T - 1 - 3 * L + 2 * S.card + g - m) (le_max_right _ _)
  refine ⟨hbound, ?_⟩
  have hsub : fanTotalMax T L m S.card g - (m + 1 + L) ≤ fanCap T L m S.card g := by
    unfold fanTotalMax fanCap
    rcases le_total (2 * T - 1 - L + m + S.card + g) (4 * T - 1 - 3 * L + 2 * S.card + g - m) with hle | hle
    · rw [max_eq_right hle]
      exact le_trans (by omega : (4 * T - 1 - 3 * L + 2 * S.card + g - m) - (m + 1 + L) ≤
        4 * T - 2 - 4 * L + 2 * S.card + g - 2 * m) (le_max_right _ _)
    · rw [max_eq_left hle]
      exact le_trans (by omega : (2 * T - 1 - L + m + S.card + g) - (m + 1 + L) ≤
        2 * T - 2 - 2 * L + S.card + g) (le_max_left _ _)
  exact le_trans (Nat.sub_le_sub_right hbound (m + 1 + L)) hsub

/-- Sharpness: `fanTotalMax` is attained by an explicit admissible losing
configuration on `K_{2,m}` with exact guarded response `T - 1`. -/
theorem fan_guarded_losing_sharp {m : ℕ} (hm : 0 < m)
    (T L : ℕ) (hL : L ≤ 1) (hT : L < T)
    (S : Finset (Fin m)) (g : ℕ) (hg : g ≤ 1) :
    ∃ C : Config (V 2 m),
      FanAdmissible L C ∧
      response C (fanGuard S g) 0 = T - 1 ∧
      ¬ GuardedReach (K 2 m) C (fanGuard S g) (Sum.inl 0) T ∧
      mass C = fanTotalMax T L m S.card g ∧
      mass C - (m + 1 + L) = fanCap T L m S.card g := by
  let R0 := T - 1 - L
  let a := S.card
  let u := m - a
  have ha_le : a ≤ m := by simpa [a] using Finset.card_le_univ S
  by_cases hbranch : 2 * R0 + 2 ≤ m + u
  · -- First branch attains: h=L, guarded branches=2, unguarded=1, far hub=2*R0+g+1.
    let C : Config (V 2 m) := fun v =>
      match v with
      | Sum.inl 0 => L
      | Sum.inl 1 => 2 * R0 + g + 1
      | Sum.inr j => if j ∈ S then 2 else 1
    have hadm : FanAdmissible L C := by
      refine ⟨?_, by simp [C], fun j => by simp [C]; split_ifs <;> omega⟩
      by_cases h0 : L = 0 <;> simp [C, h0]; omega
    have hguard : ∀ v, fanGuard S g v ≤ C v := fun v => by
      cases v with
      | inl i =>
        match i with
        | ⟨0, _⟩ => simp [C, fanGuard]
        | ⟨1, _⟩ => simp [C, fanGuard]; omega
      | inr j => simp [C, fanGuard]; split_ifs <;> omega
    have hM : middlePairs C (fanGuard S g) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C, fanGuard]; split_ifs <;> omega
    have hO : middleOdd C (fanGuard S g) = m := by
      unfold middleOdd
      calc
        ∑ j : Fin m, (C (Sum.inr j) - fanGuard S g (Sum.inr j)) % 2
            = ∑ _ : Fin m, 1 := Finset.sum_congr rfl fun j _ => by simp [C, fanGuard]; split_ifs <;> omega
        _ = m := by simp
    have hK : farPairs C (fanGuard S g) 0 = R0 := by
      unfold farPairs
      have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      rw [this]; simp [C, fanGuard]; omega
    have hresp : response C (fanGuard S g) 0 = T - 1 := by
      unfold response; rw [hM, hO, hK]; unfold carry; simp [C]; dsimp [R0]; omega
    have hmass : mass C = 2 * T - 1 - L + m + a + g := by
      have hbr : (∑ j : Fin m, C (Sum.inr j)) = m + a := by
        have : ∀ j : Fin m, C (Sum.inr j) = 1 + if j ∈ S then 1 else 0 := fun j => by
          simp [C]; split_ifs <;> omega
        rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]; simp [a]
      unfold mass; rw [Fintype.sum_sum_type, sum_fin2, hbr]
      simp [C]; dsimp [R0]; omega
    have hmax : fanTotalMax T L m a g = 2 * T - 1 - L + m + a + g := by
      unfold fanTotalMax
      apply max_eq_left
      dsimp [R0, u] at hbranch; omega
    have hcap_eq : (2 * T - 1 - L + m + a + g) - (m + 1 + L) = fanCap T L m a g := by
      have h1 : (2 * T - 1 - L + m + a + g) - (m + 1 + L) = 2 * T - 2 - 2 * L + a + g := by omega
      rw [h1]; unfold fanCap; symm; apply max_eq_left
      dsimp [R0, u] at hbranch; omega
    refine ⟨C, hadm, hresp, ?_, hmass.trans hmax.symm, by rw [hmass]; exact hcap_eq⟩
    intro hr; have := (guardedReach_iff C (fanGuard S g) 0 hm hguard T).mp hr; omega
  · -- Second branch strictly wins: h=L, all branches=1, far hub=2*(2*R0+1-u)+g+1.
    have hu_le : u ≤ R0 := by omega
    let C : Config (V 2 m) := fun v =>
      match v with
      | Sum.inl 0 => L
      | Sum.inl 1 => 2 * (2 * R0 + 1 - u) + g + 1
      | Sum.inr _ => 1
    have hadm : FanAdmissible L C := by
      refine ⟨?_, by simp [C], fun _ => by simp [C]⟩
      by_cases h0 : L = 0 <;> simp [C, h0]; omega
    have hguard : ∀ v, fanGuard S g v ≤ C v := fun v => by
      cases v with
      | inl i =>
        match i with
        | ⟨0, _⟩ => simp [C, fanGuard]
        | ⟨1, _⟩ => simp [C, fanGuard]; omega
      | inr j => simp [C, fanGuard]; split_ifs <;> omega
    have hM : middlePairs C (fanGuard S g) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C, fanGuard]
    have hO : middleOdd C (fanGuard S g) = u := by
      unfold middleOdd
      calc
        ∑ j : Fin m, (C (Sum.inr j) - fanGuard S g (Sum.inr j)) % 2
            = ∑ j : Fin m, (if j ∈ S then 0 else 1) :=
          Finset.sum_congr rfl fun j _ => by simp [C, fanGuard]; split_ifs <;> rfl
        _ = m - S.card := by
          have htot : (∑ j : Fin m, ((if j ∈ S then (1 : ℕ) else 0) + (if j ∈ S then 0 else 1))) = m := by
            calc
              _ = ∑ _ : Fin m, (1 : ℕ) := Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
              _ = m := by simp
          rw [Finset.sum_add_distrib] at htot
          have hS : (∑ j : Fin m, if j ∈ S then (1 : ℕ) else 0) = S.card := by simp
          omega
    have hK : farPairs C (fanGuard S g) 0 = 2 * R0 + 1 - u := by
      unfold farPairs
      have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      rw [this]; simp [C, fanGuard]; omega
    have hresp : response C (fanGuard S g) 0 = T - 1 := by
      unfold response; rw [hM, hO, hK]; unfold carry; simp [C]; dsimp [R0]; omega
    have hmass : mass C = 4 * T - 1 - 3 * L + 2 * a + g - m := by
      unfold mass; rw [Fintype.sum_sum_type, sum_fin2]
      simp [C]; dsimp [R0, u]; omega
    have hmax : fanTotalMax T L m a g = 4 * T - 1 - 3 * L + 2 * a + g - m := by
      unfold fanTotalMax
      apply max_eq_right
      dsimp [R0, u] at hbranch; omega
    have hcap_eq : (4 * T - 1 - 3 * L + 2 * a + g - m) - (m + 1 + L) = fanCap T L m a g := by
      have h1 : (4 * T - 1 - 3 * L + 2 * a + g - m) - (m + 1 + L) =
          4 * T - 2 - 4 * L + 2 * a + g - 2 * m := by omega
      rw [h1]; unfold fanCap; symm; apply max_eq_right
      dsimp [R0, u] at hbranch; omega
    refine ⟨C, hadm, hresp, ?_, hmass.trans hmax.symm, by rw [hmass]; exact hcap_eq⟩
    intro hr; have := (guardedReach_iff C (fanGuard S g) 0 hm hguard T).mp hr; omega

end PaperY2.GuardedBiclique
