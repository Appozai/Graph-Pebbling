import PaperC2.Basic
import PaperC2.Orthants
import PaperC2.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Certificate theorems supporting exact coverage verification:
1. General `SimpleGraph` source-band lifting (`source_band_lifting`).
2. Budget-clipped clique continuation automaton (`budget_clip_sound`, `q = 0` cap).
3. One-hot exclusion clause soundness (`one_hot_exclusion_sound`).
4. Exact rational cofactor tree soundness over `ℚ` (`checkCofactorTree_sound`).
5. Helper-mass interval bounds and the scalar-threshold obstruction.
-/
namespace PaperC2.Certificates

open PaperC2 PaperC2.Demands

universe u
variable {V : Type u}

/-! ### 1. Geodesic delivery and source-band lifting on any connected `SimpleGraph` -/

/-- Routing `k * 2^p.length` pebbles along a walk `p` delivers at least `k` pebbles
to its endpoint. -/
theorem walk_delivery [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (C : Config V) (k : ℕ)
    (hstock : k * 2 ^ p.length ≤ C u) :
    ∃ D, Steps G C D ∧ k ≤ D v := by
  induction p generalizing C k with
  | nil =>
    exact ⟨C, Steps.refl C, by simpa using hstock⟩
  | @cons a b c hadj rest ih =>
    have hpow : 2 ^ (SimpleGraph.Walk.cons hadj rest).length = 2 * 2 ^ rest.length := by
      simp [pow_succ, Nat.mul_comm]
    rw [hpow] at hstock
    let m := k * 2 ^ rest.length
    have hm_stock : 2 * m ≤ C a := by
      dsimp [m]
      calc 2 * (k * 2 ^ rest.length) = k * (2 * 2 ^ rest.length) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 k, Nat.mul_assoc]
        _ ≤ C a := hstock
    -- Helper: perform `m` consecutive legal moves along `(a, b)`.
    have batch : ∀ (n : ℕ) (X : Config V), 2 * n ≤ X a →
        ∃ Y, Steps G X Y ∧ X b + n ≤ Y b := by
      intro n
      induction n with
      | zero => intro X _; exact ⟨X, Steps.refl X, by omega⟩
      | succ n ihn =>
        intro X hX
        let X' := stepUpdate X a b
        have hstep : PebblingStep G X X' := stepUpdate_legal G X hadj (by omega)
        have hX'a : 2 * n ≤ X' a := by
          have : X' a = X a - 2 := stepUpdate_source X a b
          omega
        have hX'b : X' b = X b + 1 := stepUpdate_target X (adj_ne G hadj)
        obtain ⟨Y, hrest, hYb⟩ := ihn X' hX'a
        exact ⟨Y, Steps.step hstep hrest, by omega⟩
    obtain ⟨B, hAB, hBb⟩ := batch m C hm_stock
    have hBstock : k * 2 ^ rest.length ≤ B b := by dsimp [m] at hBb; omega
    obtain ⟨D, hBD, hDc⟩ := ih B k hBstock
    exact ⟨D, Steps.trans hAB hBD, hDc⟩

/-- Geodesic delivery along a shortest path of length `G.dist u v`. -/
theorem geodesic_delivery [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (u v : V) (hreach : G.Reachable u v) (k : ℕ)
    (hstock : k * 2 ^ G.dist u v ≤ C u) :
    CanReachK G C v k := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  exact walk_delivery G p C k (hp ▸ hstock)

def sourcePile [DecidableEq V] (a : V) (t : ℕ) : Config V :=
  fun v => if v = a then t else 0

def sourceRemainder [DecidableEq V] (C : Config V) (a : V) (t : ℕ) : Config V :=
  fun v => if v = a then C a - t else C v

theorem source_decomposition [DecidableEq V] (C : Config V) (a : V) (t : ℕ)
    (stock : t ≤ C a) :
    configAdd (sourcePile a t) (sourceRemainder C a t) = C := by
  funext v
  by_cases h : v = a
  · subst v; simp [configAdd, sourcePile, sourceRemainder]; omega
  · simp [configAdd, sourcePile, sourceRemainder, h]

theorem nonwinner_direct_cap [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (v r : V) (hreach : G.Reachable v r) (nonwinner : ¬ Reachable G C r) :
    C v ≤ 2 ^ G.dist v r - 1 := by
  by_contra hnot
  have hstock : 1 * 2 ^ G.dist v r ≤ C v := by omega
  exact nonwinner (geodesic_delivery G C v r hreach 1 hstock)

theorem source_reserve_delivery [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (a v : V) (t : ℕ) (hav : a ≠ v)
    (sourceStock : t ≤ C a) (av : G.Reachable a v) :
    ∃ D, Steps G C D ∧ C v + t / 2 ^ G.dist a v ≤ D v := by
  let A := sourcePile a t
  let B := sourceRemainder C a t
  let k := t / 2 ^ G.dist a v
  obtain ⟨p, hp⟩ := av.exists_walk_length_eq_dist
  have pileStock : k * 2 ^ p.length ≤ A a := by
    simp only [A, sourcePile, ↓reduceIte, hp]
    exact Nat.div_mul_le_self t (2 ^ G.dist a v)
  obtain ⟨A', runA, deliveredA⟩ := walk_delivery G p A k pileStock
  have runC : Steps G C (configAdd A' B) := by
    rw [← source_decomposition C a t sourceStock]
    exact steps_add_reserve G runA
  have bv : B v = C v := by simp [B, sourceRemainder, hav.symm]
  refine ⟨configAdd A' B, runC, ?_⟩
  rw [configAdd_apply, bv]; omega

theorem source_band_additive_cap [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (r a v : V) (t : ℕ)
    (nonwinner : ¬ Reachable G C r) (sourceStock : t ≤ C a)
    (hav : a ≠ v) (av : G.Reachable a v) (vr : G.Reachable v r) :
    C v + t / 2 ^ G.dist a v < 2 ^ G.dist v r := by
  by_contra hnot
  obtain ⟨D, steps, stock⟩ := source_reserve_delivery G C a v t hav sourceStock av
  have tail : CanReachK G D r 1 := geodesic_delivery G D v r vr 1 (by omega)
  obtain ⟨E, tsteps, atRoot⟩ := tail
  exact nonwinner ⟨E, Steps.trans steps tsteps, atRoot⟩

/-- Conservative coordinate box for a source band `C a ≥ t` with root `r` empty. -/
def SourceBandBox (G : SimpleGraph V) (r a : V) (t : ℕ) (C : Config V) : Prop :=
  0 < G.dist a r ∧ t < 2 ^ G.dist a r ∧ C r = 0 ∧ t ≤ C a ∧
    (∀ v, C v ≤ 2 ^ G.dist v r - 1) ∧
    (∀ v, v ≠ a → v ≠ r → C v + t / 2 ^ G.dist a v ≤ 2 ^ G.dist v r - 1)

theorem nonwinner_mem_sourceBandBox [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (r a : V) (t : ℕ) (connected : G.Connected) (ar : a ≠ r)
    (threshold : t < 2 ^ G.dist a r) (nonwinner : ¬ Reachable G C r)
    (sourceStock : t ≤ C a) :
    SourceBandBox G r a t C := by
  refine ⟨connected.pos_dist_of_ne ar, threshold, ?_, sourceStock, ?_, ?_⟩
  · have := nonwinner_direct_cap G C r r (connected r r) nonwinner; simpa using this
  · intro v; exact nonwinner_direct_cap G C v r (connected v r) nonwinner
  · intro v hav hvr
    have := source_band_additive_cap G C r a v t nonwinner sourceStock hav.symm
      (connected a v) (connected v r)
    omega

/-- General source-band lifting theorem: excluding a mass-support slice `(M, s)`
on the conservative box proves that every stock of mass `M` and support `s`
with `C r = 0` and `C a ≥ t` wins `r` in `G` (including stocks outside the box). -/
theorem source_band_lifting [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (r a : V) (t M s : ℕ) (connected : G.Connected)
    (sourceNeRoot : a ≠ r) (threshold : t < 2 ^ G.dist a r)
    (massEq : mass C = M) (supportEq : (support C).card = s)
    (sourceStock : t ≤ C a)
    (boxWins : ∀ D, D r = 0 → mass D = M → (support D).card = s →
      SourceBandBox G r a t D → Reachable G D r) :
    Reachable G C r := by
  by_cases win : Reachable G C r
  · exact win
  · have inside := nonwinner_mem_sourceBandBox G C r a t connected sourceNeRoot
      threshold win sourceStock
    exact boxWins C inside.2.2.1 massEq supportEq inside

/-! ### 2. Budget-clipped clique continuation automaton -/

/-- Exact restricted clique winning predicate for source baseline `Bs`, source
residual token `Fs ∈ {0, 1}`, packet budget `q`, required packets `R`, and
accumulated near baseline/token counts `(B, F)`. -/
def cliqueWin (Bs Fs q R B F : ℕ) : Prop :=
  R ≤ Bs + B ∨ (R ≤ Bs + B + q ∧ 2 * R ≤ 2 * (Bs + B) + Fs + F)

/-- Saturating addition at cap `L`. -/
def satAdd (L x y : ℕ) : ℕ := min L (x + y)

theorem satAdd_assoc (L x y z : ℕ) :
    satAdd L (satAdd L x y) z = satAdd L x (satAdd L y z) := by
  unfold satAdd; omega

/-- Budget-clipping soundness: saturating `F` at `L = 2*q - Fs` (natural
subtraction, so `L = 0` when `q = 0` even if `Fs = 1`) preserves `cliqueWin`
under every nonnegative additive continuation `(dB, dF)`. -/
theorem budget_clip_sound (Bs Fs q R B F dB dF : ℕ) (hFs : Fs ≤ 1) :
    let L := 2 * q - Fs
    cliqueWin Bs Fs q R (B + dB) (satAdd L F dF) ↔
      cliqueWin Bs Fs q R (B + dB) (F + dF) := by
  intro L
  unfold cliqueWin satAdd
  constructor
  · rintro (hdir | ⟨haff, htok⟩)
    · exact Or.inl hdir
    · exact Or.inr ⟨haff, by omega⟩
  · rintro (hdir | ⟨haff, htok⟩)
    · exact Or.inl hdir
    · by_cases hcap : L ≤ F + dF
      · exact Or.inr ⟨haff, by dsimp [L] at hcap; omega⟩
      · exact Or.inr ⟨haff, by omega⟩

/-- Guardrail at `q = 0`: clipping cap equals `0` even when `Fs = 1`, because
positive deficits are unaffordable and direct baseline pooling is the sole win. -/
theorem budget_clip_q_zero (Bs Fs R B F dB dF : ℕ) (hFs : Fs ≤ 1) :
    (2 * 0 - Fs = 0) ∧
    (cliqueWin Bs Fs 0 R (B + dB) (F + dF) ↔ R ≤ Bs + (B + dB)) := by
  constructor
  · omega
  · unfold cliqueWin; omega

/-! ### 3. One-hot exclusion clause soundness -/

/-- For any stock `C` failing to reach `r` and any verified winning demand `D`
reaching `r`, at least one coordinate in `support D` must fall strictly below
its demand, so the sum of threshold indicators is at most `|support D| - 1`. -/
theorem one_hot_exclusion_sound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : V) (C D : Config V) (hwin : Reachable G D r)
    (hlose : ¬ Reachable G C r) :
    (∑ v ∈ support D, if D v ≤ C v then 1 else 0) + 1 ≤ (support D).card := by
  classical
  have hnotdom : ¬ Dominates C D := fun hdom => hlose (reachable_monotone G r hwin hdom)
  unfold Dominates at hnotdom
  push Not at hnotdom
  obtain ⟨w, hwlt⟩ := hnotdom
  have hwpos : 0 < D w := by omega
  have hwmem : w ∈ support D := (mem_support_iff D w).mpr hwpos
  have hsplit := Finset.sum_erase_add (support D) (fun v => if D v ≤ C v then 1 else 0) hwmem
  have hzero : (if D w ≤ C w then 1 else 0) = 0 := by
    have : ¬ (D w ≤ C w) := by omega
    simp [this]
  have hrest : (∑ v ∈ (support D).erase w, if D v ≤ C v then 1 else 0) ≤
      ((support D).erase w).card := by
    calc
      (∑ v ∈ (support D).erase w, if D v ≤ C v then 1 else 0) ≤
          ∑ _v ∈ (support D).erase w, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = ((support D).erase w).card := by simp
  have hcard : ((support D).erase w).card + 1 = (support D).card := by
    rw [Finset.card_erase_of_mem hwmem]
    have hpos : 0 < (support D).card := Finset.card_pos.mpr ⟨w, hwmem⟩
    omega
  omega

/-! ### 4. Exact rational cofactor tree soundness over `ℚ` -/

/-- A linear inequality `∑ i, coeffs i * x i ≤ rhs` over `ℚ`. -/
structure LinIneq (n : ℕ) where
  coeffs : Fin n → ℚ
  rhs : ℚ

/-- Satisfaction of a linear inequality by a vector `x : Fin n → ℚ`. -/
def LinIneq.holds {n : ℕ} (row : LinIneq n) (x : Fin n → ℚ) : Prop :=
  (∑ i : Fin n, row.coeffs i * x i) ≤ row.rhs

/-- Nonnegative linear combination of a list of `(multiplier, row)` pairs. -/
def combineRows {n : ℕ} (rows : List (ℚ × LinIneq n)) : LinIneq n where
  coeffs := fun i => (rows.map fun p => p.1 * p.2.coeffs i).sum
  rhs := (rows.map fun p => p.1 * p.2.rhs).sum

theorem combineRows_holds {n : ℕ} (rows : List (ℚ × LinIneq n)) (x : Fin n → ℚ)
    (hnonneg : ∀ p ∈ rows, 0 ≤ p.1)
    (hrows : ∀ p ∈ rows, p.2.holds x) :
    (combineRows rows).holds x := by
  induction rows with
  | nil =>
    simp [combineRows, LinIneq.holds]
  | cons p rest ih =>
    have hp_nn : 0 ≤ p.1 := hnonneg p (List.mem_cons_self ..)
    have hp_h : p.2.holds x := hrows p (List.mem_cons_self ..)
    have hrest := ih (fun q hq => hnonneg q (List.mem_cons_of_mem _ hq))
                     (fun q hq => hrows q (List.mem_cons_of_mem _ hq))
    unfold LinIneq.holds combineRows at *
    simp only [List.map_cons, List.sum_cons]
    have hsum_add :
        (∑ i : Fin n, (p.1 * p.2.coeffs i + (rest.map fun q => q.1 * q.2.coeffs i).sum) * x i) =
        p.1 * (∑ i : Fin n, p.2.coeffs i * x i) +
          ∑ i : Fin n, (rest.map fun q => q.1 * q.2.coeffs i).sum * x i := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsum_add]
    have hmul : p.1 * (∑ i : Fin n, p.2.coeffs i * x i) ≤ p.1 * p.2.rhs :=
      mul_le_mul_of_nonneg_left hp_h hp_nn
    linarith

/-- Binary rational cofactor refutation tree over `n` Boolean indicators. -/
inductive CofactorTree (n : ℕ) where
  | farkas (combo : List (ℚ × LinIneq n))
  | massBound (target : ℚ) (weight : Fin n → ℚ) (combo : List (ℚ × LinIneq n))
  | branch (var : Fin n) (whenZero whenOne : CofactorTree n)

/-- Soundness predicate checking a `CofactorTree` against valid base rows `base`,
a target mass equality `∑ weight i * x i = target`, and the path-fixed indicator
equalities `fixed`. -/
def CofactorTree.valid {n : ℕ} (base : List (LinIneq n)) (target : ℚ)
    (weight : Fin n → ℚ) (fixed : List (Fin n × Bool)) : CofactorTree n → Prop
  | .farkas combo =>
      let comb := combineRows combo
      (∀ p ∈ combo, 0 ≤ p.1 ∧
        (p.2 ∈ base ∨
          ∃ vb ∈ fixed,
            p.2 = { coeffs := fun i => if i = vb.1 then (if vb.2 then -1 else 1) else 0,
                    rhs := if vb.2 then -1 else 0 })) ∧
      (∀ i : Fin n, 0 ≤ comb.coeffs i) ∧
      comb.rhs < 0
  | .massBound t w combo =>
      let comb := combineRows combo
      t = target ∧ w = weight ∧
      (∀ p ∈ combo, 0 ≤ p.1 ∧
        (p.2 ∈ base ∨
          ∃ vb ∈ fixed,
            p.2 = { coeffs := fun i => if i = vb.1 then (if vb.2 then -1 else 1) else 0,
                    rhs := if vb.2 then -1 else 0 })) ∧
      (∀ i : Fin n, weight i ≤ comb.coeffs i) ∧
      comb.rhs < target
  | .branch var z o =>
      z.valid base target weight ((var, false) :: fixed) ∧
      o.valid base target weight ((var, true) :: fixed)

/-- Master soundness theorem for rational cofactor refutation trees: no Boolean
vector `x ∈ {0, 1}^n` satisfying all base rows and the target mass equality can
admit a valid refutation tree. -/
theorem CofactorTree.valid_sound {n : ℕ} (tree : CofactorTree n)
    (base : List (LinIneq n)) (target : ℚ) (weight : Fin n → ℚ)
    (fixed : List (Fin n × Bool)) (x : Fin n → ℚ)
    (hbool : ∀ i : Fin n, x i = 0 ∨ x i = 1)
    (hbase : ∀ r ∈ base, r.holds x)
    (hmass : (∑ i : Fin n, weight i * x i) = target)
    (hfixed : ∀ vb ∈ fixed, x vb.1 = if vb.2 then 1 else 0)
    (hvalid : tree.valid base target weight fixed) :
    False := by
  induction tree generalizing fixed with
  | farkas combo =>
    obtain ⟨hmem, hnn, hrhs⟩ := hvalid
    have hcomb : (combineRows combo).holds x :=
      combineRows_holds combo x (fun p hp => (hmem p hp).1) (fun p hp => by
        rcases (hmem p hp).2 with hb | ⟨vb, hvb, heq_row⟩
        · exact hbase p.2 hb
        · have hx := hfixed vb hvb
          rw [heq_row]
          unfold LinIneq.holds
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
          cases hb : vb.2 <;> simp [hb] at hx ⊢ <;> linarith)
    have hnonneg_lhs : 0 ≤ ∑ i : Fin n, (combineRows combo).coeffs i * x i :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hnn i) (by rcases hbool i with h | h <;> linarith)
    unfold LinIneq.holds at hcomb
    linarith
  | massBound t w combo =>
    obtain ⟨_, _, hmem, hdom, hrhs⟩ := hvalid
    have hcomb : (combineRows combo).holds x :=
      combineRows_holds combo x (fun p hp => (hmem p hp).1) (fun p hp => by
        rcases (hmem p hp).2 with hb | ⟨vb, hvb, heq_row⟩
        · exact hbase p.2 hb
        · have hx := hfixed vb hvb
          rw [heq_row]
          unfold LinIneq.holds
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
          cases hb : vb.2 <;> simp [hb] at hx ⊢ <;> linarith)
    have hle_lhs : (∑ i : Fin n, weight i * x i) ≤
        ∑ i : Fin n, (combineRows combo).coeffs i * x i :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hdom i) (by rcases hbool i with h | h <;> linarith)
    unfold LinIneq.holds at hcomb
    linarith
  | branch var z o ihz iho =>
    obtain ⟨hz, ho⟩ := hvalid
    rcases hbool var with h0 | h1
    · exact ihz ((var, false) :: fixed) (fun vb hvb => by
        rcases List.mem_cons.mp hvb with rfl | hrest
        · simpa using h0
        · exact hfixed vb hrest) hz
    · exact iho ((var, true) :: fixed) (fun vb hvb => by
        rcases List.mem_cons.mp hvb with rfl | hrest
        · simpa using h1
        · exact hfixed vb hrest) ho

/-! ### 5. Helper-mass interval bounds and scalar-threshold obstruction -/

/-- For a configuration of total mass `M`, positive source pile `C a = c`,
support size `s`, and a nonempty subset `T` of occupied helpers (with `a ∉ T`)
leaving `k = s - 1 - |T|` occupied outside vertices whose sum is bounded
between `k` and `H_k`, the total helper mass on `T` lies in the exact interval
`[max |T| (M - c - H_k), min (∑_{v ∈ T} U v) (M - c - k)]`. -/
theorem helper_mass_interval_sound [Fintype V] [DecidableEq V]
    (C U : Config V) (T : Finset V) (a : V) (M c Hk : ℕ)
    (hM : mass C = M) (hc : C a = c) (ha_not : a ∉ T)
    (hT_pos : ∀ v ∈ T, 0 < C v) (hT_cap : ∀ v ∈ T, C v ≤ U v)
    (hHk : (∑ v ∈ ((support C).erase a) \ T, C v) ≤ Hk)
    (hk_def : ((support C).erase a).card - T.card = ((support C).erase a \ T).card) :
    let mT := ∑ v ∈ T, C v
    let k := ((support C).erase a \ T).card
    max T.card (M - c - Hk) ≤ mT ∧ mT ≤ min (∑ v ∈ T, U v) (M - c - k) := by
  intro mT k
  have hT_sub : T ⊆ (support C).erase a := fun v hv =>
    Finset.mem_erase.mpr ⟨fun h => ha_not (h ▸ hv), (mem_support_iff C v).mpr (hT_pos v hv)⟩
  have hsplit : (∑ v ∈ (support C).erase a, C v) = mT + ∑ v ∈ (support C).erase a \ T, C v := by
    rw [← Finset.sum_sdiff hT_sub, Nat.add_comm]
  have htotal : c + mT + ∑ v ∈ (support C).erase a \ T, C v = M := by
    have := mass_eq_coord_add_rest C a
    omega
  have hmT_lo_card : T.card ≤ mT := by
    calc
      T.card = ∑ _v ∈ T, 1 := by simp
      _ ≤ ∑ v ∈ T, C v := Finset.sum_le_sum fun v hv => Nat.succ_le_iff.mpr (hT_pos v hv)
  have hmT_hi_cap : mT ≤ ∑ v ∈ T, U v := Finset.sum_le_sum hT_cap
  have hk_lo : k ≤ ∑ v ∈ (support C).erase a \ T, C v := by
    calc
      k = ∑ _v ∈ (support C).erase a \ T, 1 := by simp [k]
      _ ≤ ∑ v ∈ (support C).erase a \ T, C v :=
        Finset.sum_le_sum fun v hv =>
          Nat.succ_le_iff.mpr ((mem_support_iff C v).mp
            (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1))
  omega

/-- Scalar-threshold obstruction: whenever the global helper-only losing mass
threshold satisfies `R(T) ≥ |T| + (2q - 2)` (for `q ≥ 1`), the feasible helper
interval begins at `|T|`, and the source export satisfies `export_c ≤ 2q - 2`,
the scalar threshold `export_c + |T| > R(T)` fails to certify the class. -/
theorem scalar_threshold_obstruction (tCard q R_T export_c : ℕ)
    (hq : 1 ≤ q) (hR : tCard + (2 * q - 2) ≤ R_T) (hexp : export_c ≤ 2 * q - 2) :
    ¬ (R_T < export_c + tCard) := by
  omega

end PaperC2.Certificates
