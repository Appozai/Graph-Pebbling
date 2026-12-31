import PebblingBase

open scoped BigOperators

namespace PaperR3

/-- Twin-class substitution graph `F[n]`: replace each template vertex `i : Fin t` by `n i` copies
forming a clique if `isClique i = true` and an independent set if `isClique i = false`,
completely joining copies across edges of `F`. -/
def templateGraph {t : ℕ} (F : SimpleGraph (Fin t)) (isClique : Fin t → Bool) (n : Fin t → ℕ) :
    SimpleGraph (Σ i : Fin t, Fin (n i)) where
  Adj p q :=
    (p.1 = q.1 ∧ isClique p.1 = true ∧ p.2.val ≠ q.2.val) ∨
    F.Adj p.1 q.1
  symm := ⟨fun p q h => by
    rcases h with ⟨heq, hcl, hne⟩ | hadj
    · left
      refine ⟨heq.symm, ?_, hne.symm⟩
      rwa [← heq]
    · exact Or.inr hadj.symm⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, _, hne⟩ | hadj
    · exact hne rfl
    · exact F.loopless.irrefl p.1 hadj⟩

/-- Order of the twin-class substitution graph `F[n]`. -/
lemma card_templateGraph {t : ℕ} (n : Fin t → ℕ) :
    Fintype.card (Σ i : Fin t, Fin (n i)) = ∑ i : Fin t, n i := by
  simp [Fintype.card_sigma]

/-- Short-play move-count bound `m(s, ℓ) = s + ℓ * s * (s + 1) / 2`. -/
def shortPlayBound (s ℓ : ℕ) : ℕ :=
  s + ℓ * (s * (s + 1) / 2)

/-- Uniform bound `S(t, h, K) = t * h * (K - 1)` on pairs in an avoiding stock. -/
def uniformPairBound (t h K : ℕ) : ℕ :=
  t * h * (K - 1)

/-- Uniform bound `E(S) = 3 * S + 1` on exceptional rows (rows differing from all-ones). -/
def exceptionalRowBound (S : ℕ) : ℕ :=
  3 * S + 1

/-- Uniform induced-path length bound `ℓ = h * (1 + h * (2 * eF + c)) - 1`. -/
def inducedPathBound (h eF c : ℕ) : ℕ :=
  h * (1 + h * (2 * eF + c)) - 1

/-- Explicit finite twin-class cutoff `L(F, H) = E + 2 * m(S, ℓ) + 1`. -/
def twinCutoff (t h K eF c : ℕ) : ℕ :=
  let S := uniformPairBound t h K
  let E := exceptionalRowBound S
  let ℓ := inducedPathBound h eF c
  E + 2 * shortPlayBound S ℓ + 1

/-- Truncated multiplicity vector `n̄_i = min(n_i, L)`. -/
def clipMult {t : ℕ} (n : Fin t → ℕ) (L : ℕ) : Fin t → ℕ :=
  fun i => min (n i) L

/-- Short-play bound recurrence: `m(0, ℓ) = 0` and `m(s + 1, ℓ) = m(s, ℓ) + 1 + ℓ * (s + 1)`. -/
lemma shortPlayBound_succ (s ℓ : ℕ) :
    shortPlayBound (s + 1) ℓ = shortPlayBound s ℓ + 1 + ℓ * (s + 1) := by
  unfold shortPlayBound
  have htri : (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := by
    have heven : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
    have hmul : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  rw [show s + 1 + 1 = s + 2 from rfl, htri]
  ring

/-- Every avoiding stock `C` on `V` with `mass C ≥ |V| - 1` satisfies
`emptyCount C ≤ 2 * pairCount C + 1`. -/
theorem emptyCount_le_two_pair_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (C : Stock V) (hmass : Fintype.card V ≤ mass C + 1) :
    emptyCount C ≤ 2 * pairCount C + 1 := by
  have h1 := mass_eq_two_pair_add_odd C
  have hocc : oddCount C + emptyCount C ≤ Fintype.card V := by
    unfold oddCount emptyCount
    have hcard : (Finset.univ.filter (fun v => C v = 0)).card =
        ∑ v : V, if C v = 0 then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcard, ← Finset.sum_add_distrib]
    calc ∑ v : V, (C v % 2 + if C v = 0 then 1 else 0)
        ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by
          by_cases h0 : C v = 0
          · simp [h0]
          · simp [h0]; omega
      _ = Fintype.card V := by simp
  omega

/-- The number of non-all-ones vertices in `C` is at most `3 * pairCount C + 1`
whenever `mass C ≥ |V| - 1`. -/
theorem non_one_count_le_three_pair_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (C : Stock V) (hmass : Fintype.card V ≤ mass C + 1) :
    (Finset.univ.filter (fun v => C v ≠ 1)).card ≤ 3 * pairCount C + 1 := by
  have hemp := emptyCount_le_two_pair_add_one C hmass
  have hpile : (Finset.univ.filter (fun v => 2 ≤ C v)).card ≤ pairCount C := by
    unfold pairCount
    have hcard : (Finset.univ.filter (fun v => 2 ≤ C v)).card =
        ∑ v : V, if 2 ≤ C v then 1 else 0 := by rw [Finset.card_filter]
    rw [hcard]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> omega
  have hsub : Finset.univ.filter (fun v => C v ≠ 1) ⊆
      Finset.univ.filter (fun v => C v = 0) ∪ Finset.univ.filter (fun v => 2 ≤ C v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
    omega
  calc (Finset.univ.filter (fun v => C v ≠ 1)).card
      ≤ (Finset.univ.filter (fun v => C v = 0) ∪ Finset.univ.filter (fun v => 2 ≤ C v)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun v => C v = 0)).card +
        (Finset.univ.filter (fun v => 2 ≤ C v)).card :=
        Finset.card_union_le _ _
    _ = emptyCount C + (Finset.univ.filter (fun v => 2 ≤ C v)).card := rfl
    _ ≤ (2 * pairCount C + 1) + pairCount C := Nat.add_le_add hemp hpile
    _ = 3 * pairCount C + 1 := by ring

/-- Graph-level row-deletion upper bound for template products:
if `C` is a stock on `F[n] □ H` avoiding target `(r, y₀)`, and `T` is a subset of rows
(one selected subset `T i ⊆ Fin (n i)` of size `m i ≤ n i` per type, containing the target row)
such that every omitted row outside `T` holds all ones, then restricting `C` to `F[m] □ H`
gives an avoider of mass `mass C - h * ∑ i, (n i - m i)`. -/
theorem template_row_deletion_avoids {t : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W]
    (F : SimpleGraph (Fin t)) (isClique : Fin t → Bool) (H : SimpleGraph W)
    (n m : Fin t → ℕ) (_hmn : ∀ i, m i ≤ n i)
    (C : Stock ((Σ i : Fin t, Fin (n i)) × W))
    (emb : ∀ i : Fin t, Fin (m i) ↪ Fin (n i))
    (r : Σ i : Fin t, Fin (m i)) (y₀ : W)
    (havoid : Avoids (boxProd (templateGraph F isClique n) H) C
      (⟨r.1, emb r.1 r.2⟩, y₀))
    (hones : ∀ (i : Fin t) (j : Fin (n i)) (y : W),
      j ∉ Finset.image (emb i) Finset.univ → C (⟨i, j⟩, y) = 1) :
    let Cres : Stock ((Σ i : Fin t, Fin (m i)) × W) :=
      fun p => C (⟨p.1.1, emb p.1.1 p.1.2⟩, p.2)
    Avoids (boxProd (templateGraph F isClique m) H) Cres (r, y₀) ∧
    mass Cres + Fintype.card W * ∑ i : Fin t, (n i - m i) = mass C := by
  intro Cres
  -- Map vertices of `F[m] □ H` into `F[n] □ H`.
  let ι : (Σ i : Fin t, Fin (m i)) × W → (Σ i : Fin t, Fin (n i)) × W :=
    fun p => (⟨p.1.1, emb p.1.1 p.1.2⟩, p.2)
  have hι_inj : Function.Injective ι := by
    rintro ⟨⟨i1, j1⟩, y1⟩ ⟨⟨i2, j2⟩, y2⟩ h
    have h1 : i1 = i2 := by
      have := congrArg (fun p => p.1.1) h; exact this
    subst h1
    have h2 : j1 = j2 := by
      have hfst : (⟨i1, emb i1 j1⟩ : Σ i, Fin (n i)) = ⟨i1, emb i1 j2⟩ := congrArg Prod.fst h
      have h' : emb i1 j1 = emb i1 j2 := eq_of_heq (Sigma.mk.inj hfst).2
      exact (emb i1).injective h'
    have h3 : y1 = y2 := congrArg Prod.snd h
    subst h2; subst h3; rfl
  have hι_adj : ∀ {p q},
      (boxProd (templateGraph F isClique m) H).Adj p q →
      (boxProd (templateGraph F isClique n) H).Adj (ι p) (ι q) := by
    intro p q hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, h2⟩
      rcases h1 with ⟨heq, hcl, hne⟩ | hf
      · left
        refine ⟨heq, hcl, ?_⟩
        cases p with | mk p1 p2 =>
        cases q with | mk q1 q2 =>
        cases p1 with | mk i1 j1 =>
        cases q1 with | mk i2 j2 =>
        dsimp at heq hne ⊢
        subst heq
        intro hval
        exact hne (congrArg Fin.val ((emb i1).injective (Fin.ext hval)))
      · exact Or.inr hf
    · right
      exact ⟨congrArg (fun x => (⟨x.1, emb x.1 x.2⟩ : Σ i, Fin (n i))) h1, h2⟩
  refine ⟨?_, ?_⟩
  · -- Avoidance persists under embedding `F[m] □ H ↪ F[n] □ H`.
    intro hwin
    have hlift : ∀ {A B : Stock ((Σ i : Fin t, Fin (m i)) × W)},
        Reach (boxProd (templateGraph F isClique m) H) A B →
        ∀ E : Stock ((Σ i : Fin t, Fin (n i)) × W),
        (∀ p, A p ≤ E (ι p)) →
        ∃ E', Reach (boxProd (templateGraph F isClique n) H) E E' ∧ ∀ p, B p ≤ E' (ι p) := by
      intro A B hr
      induction hr with
      | refl => intro E hle; exact ⟨E, Relation.ReflTransGen.refl, hle⟩
      | tail _ hstep ih =>
        intro E hle
        obtain ⟨E1, hR1, hle1⟩ := ih E hle
        cases hstep with
        | @step u v hadj hge =>
          have hge' : 2 ≤ E1 (ι u) := le_trans hge (hle1 u)
          refine ⟨_, hR1.tail (Move.step (hι_adj hadj) hge'), ?_⟩
          intro w
          by_cases hwu : w = u
          · subst hwu; simp; have := hle1 w; omega
          · by_cases hwv : w = v
            · subst hwv
              have hne : ι w ≠ ι u := fun h => hwu (hι_inj h)
              simp [hne, hwu]; have := hle1 w; omega
            · have hne1 : ι w ≠ ι u := fun h => hwu (hι_inj h)
              have hne2 : ι w ≠ ι v := fun h => hwv (hι_inj h)
              simp [hne1, hne2, hwu, hwv]; exact hle1 w
    obtain ⟨B, hRB, hB⟩ := hwin
    obtain ⟨E', hRE', hE'⟩ := hlift hRB C (fun _ => le_rfl)
    exact havoid ⟨E', hRE', le_trans hB (hE' (r, y₀))⟩
  · -- Exact mass difference equals `|W| * ∑ i, (n i - m i)`.
    unfold mass
    have hsplit : ∑ p : (Σ i : Fin t, Fin (n i)) × W, C p =
        ∑ i : Fin t, ∑ j : Fin (n i), ∑ y : W, C (⟨i, j⟩, y) := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    have hsplit_res : ∑ p : (Σ i : Fin t, Fin (m i)) × W, Cres p =
        ∑ i : Fin t, ∑ j : Fin (m i), ∑ y : W, C (⟨i, emb i j⟩, y) := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    rw [hsplit, hsplit_res, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let img := Finset.image (emb i) Finset.univ
    have himg_card : img.card = m i := by
      rw [Finset.card_image_of_injective _ (emb i).injective, Finset.card_univ, Fintype.card_fin]
    have hcomp_card : (Finset.univ \ img).card = n i - m i := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card]
    have hsum_img : ∑ j ∈ img, ∑ y : W, C (⟨i, j⟩, y) =
        ∑ j : Fin (m i), ∑ y : W, C (⟨i, emb i j⟩, y) := by
      exact Finset.sum_image (f := fun j => ∑ y : W, C (⟨i, j⟩, y))
        (fun a _ b _ h => (emb i).injective h)
    have hsum_comp : ∑ j ∈ Finset.univ \ img, ∑ y : W, C (⟨i, j⟩, y) =
        Fintype.card W * (n i - m i) := by
      have hconst : ∀ j ∈ Finset.univ \ img, ∑ y : W, C (⟨i, j⟩, y) = Fintype.card W := by
        intro j hj
        have hnot : j ∉ img := (Finset.mem_sdiff.mp hj).2
        calc ∑ y : W, C (⟨i, j⟩, y) = ∑ _y : W, 1 :=
              Finset.sum_congr rfl fun y _ => hones i j y hnot
          _ = Fintype.card W := by simp
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcomp_card, smul_eq_mul, mul_comm]
    rw [← hsum_img, ← hsum_comp, add_comm, Finset.sum_sdiff (Finset.subset_univ img)]

/-- Exact shift arithmetic for ordinary Graham excess under twin-class truncation:
if `P(F[n] □ H) = P(F[n̄] □ H) + h * ∑ (n_i - n̄_i)` and `P(F[n]) = P(F[n̄]) + ∑ (n_i - n̄_i)`,
then `P(F[n] □ H) - Q * P(F[n]) = (P(F[n̄] □ H) - Q * P(F[n̄])) - (Q - h) * ∑ (n_i - n̄_i)`. -/
theorem ordinary_excess_cutoff_shift
    (Pprod PprodBar PF PFBar Q h Δ : ℤ)
    (hprod : Pprod = PprodBar + h * Δ)
    (hfac : PF = PFBar + Δ) :
    Pprod - Q * PF = (PprodBar - Q * PFBar) - (Q - h) * Δ := by
  rw [hprod, hfac]
  ring

/-- Concentration forces holes (Lemma 8):
Given `b` pairs in a block of row/column type `(i, j)` with row/column bound `A ≥ 1`,
if there are at least `c` occupied columns with `b ≤ A * c` and each row `x ∈ T_i` has at most
`A` occupied cells in those columns, then the number of empty cells `e` satisfies
`e * A ≥ |T_i| * (b - A^2)` (in `ℤ`, `|T_i| * (b - A^2) ≤ e * A`). -/
theorem concentration_forces_holes_bound
    (e Ti b A : ℤ) (hA : 0 < A) (hTi : 0 ≤ Ti)
    (hcol : ∀ c : ℤ, b ≤ A * c → Ti * (c - A) ≤ e) :
    Ti * (b - A * A) ≤ e * A := by
  have h1 : ∀ c : ℤ, b ≤ A * c → Ti * (c - A) * A ≤ e * A := fun c hc =>
    mul_le_mul_of_nonneg_right (hcol c hc) (le_of_lt hA)
  -- Pick `c = ⌈b / A⌉` so `b ≤ A * c`.
  let c := (b + A - 1) / A
  have hbc : b ≤ A * c := by
    have hdiv := Int.emod_add_mul_ediv (b + A - 1) A
    have hmod_lt : (b + A - 1) % A < A := Int.emod_lt_of_pos _ hA
    have hmod_ge : 0 ≤ (b + A - 1) % A := Int.emod_nonneg _ (ne_of_gt hA)
    dsimp [c]
    linarith
  have hstep := h1 c hbc
  have hlow : b - A * A ≤ (c - A) * A := by
    have hdiv := Int.emod_add_mul_ediv (b + A - 1) A
    have hmod_lt : (b + A - 1) % A < A := Int.emod_lt_of_pos _ hA
    dsimp [c]
    linarith
  calc Ti * (b - A * A)
      ≤ Ti * ((c - A) * A) := mul_le_mul_of_nonneg_left hlow hTi
    _ = Ti * (c - A) * A := by ring
    _ ≤ e * A := hstep

/-- Uniform pair bound `S_* = 6 * U^2 * A^2` for simultaneous two-factor stabilization
when at least one template consists entirely of clique types (Theorem 10 / Lemma 8). -/
theorem simultaneous_pair_bound (s e U A : ℕ)
    (hU : 1 ≤ U) (hA : 1 ≤ A)
    (hhole : e ≤ 2 * s + 1)
    (hconc : 2 * U * A * A ≤ s → s * s ≤ 2 * e * U * U * A * A) :
    s ≤ 6 * U * U * A * A := by
  by_cases hsmall : s < 2 * U * A * A
  · have h1 : 2 * U * A * A ≤ 6 * U * U * A * A := by
      have : 1 ≤ U := hU
      nlinarith
    omega
  · have hs_ge : 2 * U * A * A ≤ s := by omega
    have hsq := hconc hs_ge
    have hpos_UAA : 1 ≤ U * A * A := by
      exact Nat.mul_pos (Nat.mul_pos hU hA) hA
    have hs_pos : 0 < s := by
      calc 0 < 2 * (U * A * A) := by omega
        _ = 2 * U * A * A := by ring
        _ ≤ s := hs_ge
    have he3 : e ≤ 3 * s := by omega
    have hle : s * s ≤ s * (6 * U * U * A * A) := by
      calc s * s
          ≤ 2 * e * U * U * A * A := hsq
        _ ≤ 2 * (3 * s) * U * U * A * A := by
            have := Nat.mul_le_mul_right (U * U * A * A) (Nat.mul_le_mul_left 2 he3)
            linarith
        _ = s * (6 * U * U * A * A) := by ring
    exact Nat.le_of_mul_le_mul_left hle hs_pos

/-- Residual shortest-path orbit recurrence bounding relay support (Lemma 9). -/
def relaySupportBound (t u : ℕ) : ℕ → ℕ → ℕ
  | w, 0 => w
  | w, j + 1 =>
    let k := relaySupportBound t u w j
    k + 2 * (k + t) * (k + u) + 2

/-- Monotonicity of the relay support recurrence in the initial marked count `w`. -/
lemma relaySupportBound_mono (t u : ℕ) {w1 w2 : ℕ} (hw : w1 ≤ w2) (j : ℕ) :
    relaySupportBound t u w1 j ≤ relaySupportBound t u w2 j := by
  induction j with
  | zero => exact hw
  | succ j ih =>
    dsimp [relaySupportBound]
    nlinarith

/-- Exact simultaneous two-factor stabilization identity (Theorem 10) from
matching upper/lower shift inequalities. -/
theorem simultaneous_cutoff_identity
    (Pprod PprodBar G H Gbar Hbar : ℕ)
    (hupper : Pprod ≤ PprodBar + (G * H - Gbar * Hbar))
    (hlower : PprodBar + (G * H - Gbar * Hbar) ≤ Pprod)
    (hle : Gbar * Hbar ≤ G * H) :
    (Pprod : ℤ) - G * H = (PprodBar : ℤ) - Gbar * Hbar := by
  omega

/-- Exact finite-box reduction for Graham alone (Corollary 11):
if deleting an oversized all-ones row reduces `P_G` by `1` while removing `h ≤ P_H` pebbles
from a losing stock of mass `P_G * P_H`, the smaller product also has a losing stock at its
Graham budget. -/
theorem finite_box_row_deletion_step
    (PG PH h : ℕ) (hPG : 1 ≤ PG) (hh : h ≤ PH) :
    (PG - 1) * PH ≤ PG * PH - h := by
  have : PG * PH = (PG - 1) * PH + PH := by
    cases PG with
    | zero => omega
    | succ k => simp; ring
  omega

end PaperR3
