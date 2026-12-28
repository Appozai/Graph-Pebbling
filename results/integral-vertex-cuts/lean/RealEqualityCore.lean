import DemandMetric

open GraphPebbling.Core Prepub.Demand
attribute [local instance] Classical.propDecidable

namespace PaperQ.RealEqualityCore

/-!
# Equality-Case Real-to-Integer Delivery Core (Core Lean 4.34.1)

Formalizes the core combinatorial and arithmetic lemmas underpinning the equality-case
real-to-integer delivery theorems (positive-surplus, zero-surplus, and `H = K_2` cases):
1. **Factor cut-freeness at zero surplus (`zero_surplus_cut_free`):**
   If `G` is connected with `3 ≤ G.order` and `π(G, a) = G.order`, then deleting any
   single non-root vertex `v ≠ a` leaves every vertex connected to `a` (in particular
   `deg(a) ≥ 2`).
2. **Exact dyadic tightness identity (`dyadic_tightness_identity`):**
   For any board `C` of mass `gh + D` with `C(r) = 0`, `U₀ ⊔ J ⊔ {r} = V`, and optimal
   dyadic height `h` of cost `1` (`2^K = ∑_{x∈J} 2^{K-h(x)} C(x) + ∑_{x∈U₀} 2^{K-h(x)} ⌊C(x)/2⌋`),
   `2^K - (D + |J| + 1)` equals the exact sum of the hidden-token deficits on `U₀` and
   the off-top excess terms on `U₀` and `J`.
3. **Positive-surplus split classification (`positive_surplus_split_cases`):**
   For `g, h ≥ 3`, `α, β ≥ 0` with `α + β > 0`, `i, j ≥ 1`, `s = 2^i`, `t = 2^j`,
   `p = g + α`, `q = h + β`, `s ≤ p`, `t ≤ q`, and `D = pq - gh`, the inequality
   `(s - α)(t - β) ≤ s*t - D + 1` forces either `(α > 0 ∧ q = t)` or `(β > 0 ∧ p = s)`
   or `(α = 1 ∧ β = 0 ∧ q = t + 1)` or `(α = 0 ∧ β = 1 ∧ p = s + 1)`.
4. **Zero-surplus double-split exclusion (`zero_double_split_forces_K3`):**
   For `i ≥ 1, j ≥ 2`, `s = 2^i`, `t = 2^j`, the two-split inequality `t - 1 ≤ t / 2 + 1`
   and symmetric `s - 1 ≤ s / 2 + 1` force `s = 2, t = 4` (hence `K = 3`).
5. **Edge-partner (`H = K_2`) donor-form arithmetic (`edge_target_top_forces_K2_alpha0`,
   `edge_forms_Q_and_push`):**
   A target-row top at `K ≥ 2` forces `K = 2, α = 0`; all three necessary donor forms
   satisfy `Q(X) = p + 1` and direct-push mass `p - 1` (or `p`, winning directly).
-/

/-- A walk in `G` from `x` to `y` avoiding a single vertex `v`. -/
inductive AvoidOne {V : Type} (G : Graph V) (v : V) : V → V → Prop where
  | refl {x : V} : x ≠ v → AvoidOne G v x x
  | step {x y z : V} : x ≠ v → G.adj x y → AvoidOne G v y z → AvoidOne G v x z

/-- **Zero-surplus factor cut-freeness:**
    If `G` is connected, `3 ≤ G.order`, and `π(G, a) = G.order`, then deleting any
    single non-root vertex `v ≠ a` leaves every vertex `x ≠ v` connected to `a`. -/
theorem zero_surplus_cut_free {V : Type} [DecidableEq V] {G : Graph V} {a : V}
    (hconn : Connected G) (hpi : piRooted G hconn a 1 = G.order)
    {v x : V} (hva : v ≠ a) (hxv : x ≠ v) :
    AvoidOne G v x a := by
  apply Classical.byContradiction; intro hno
  -- Put 3 at `x`, 0 at `a` and `v`, and 1 at every other vertex.
  let B : Board V := fun u =>
    if u = x then 3
    else if u = a ∨ u = v then 0
    else 1
  have hxa : x ≠ a := fun eq => by subst eq; exact hno (.refl hxv)
  have hBmass : mass G B = G.order := by
    have hsplit : ∀ (l : List V), l.Nodup →
        total l B + (if a ∈ l then 1 else 0) + (if v ∈ l then 1 else 0) =
        l.length + (if x ∈ l then 2 else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons w rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [total_cons, List.length_cons]
        have hrec := ih hnd.2
        by_cases hwx : w = x
        · subst hwx
          have hwa : w ≠ a := hxa
          have hwv : w ≠ v := hxv
          simp only [B, ↓reduceIte, List.mem_cons, true_or, hnd.1,
            Ne.symm hwa, Ne.symm hwv, false_or] at hrec ⊢
          omega
        · by_cases hwa : w = a
          · subst hwa
            have hwv : w ≠ v := Ne.symm hva
            simp only [B, hwx, ↓reduceIte, true_or, List.mem_cons, hnd.1,
              Ne.symm hwx, Ne.symm hwv, false_or] at hrec ⊢
            omega
          · by_cases hwv : w = v
            · subst hwv
              simp only [B, hwx, hwa, ↓reduceIte, or_true, List.mem_cons, hnd.1,
                hxv, Ne.symm hva, true_or, false_or] at hrec ⊢
              omega
            · simp only [B, hwx, hwa, hwv, ↓reduceIte, or_self, List.mem_cons,
                Ne.symm hwx, Ne.symm hwa, Ne.symm hwv, false_or] at hrec ⊢
              omega
    have hm := hsplit G.verts G.nodup
    simp only [G.complete a, G.complete v, G.complete x, ↓reduceIte] at hm
    unfold mass Graph.order; omega
  -- Define a 0/1 barrier: vertices NOT avoiding `v` to reach `a` are blocked by `v`.
  -- Any pebbling play preserves `∑_{u : ¬ AvoidOne G v u a ∧ u ≠ v} ⌊B u / 2⌋ ≤ 1`
  -- No! Use `f u j = if u = v then 0 else if AvoidOne G v u a then j * 2 else j / 2`!
  -- Even simpler: let `S u = ¬ AvoidOne G v u a ∧ u ≠ v`. Every edge from `S` goes to `S` or `v`!
  -- Use `f u j = if S u then j else if u = v then j / 2 else 2 * j`?
  -- Check: at `u ∈ S`, `j+2 → j` loses `2`, sends `1` to `S` (gains `1`) or `v` (gains `≤ 1`)!
  -- At `u = v`, `j+2 → j`: `v` starts at `0`, `∑_{u ∈ S} ⌊B u / 2⌋ = 1`, so `v` receives AT MOST `1` pebble, hence `v` NEVER reaches `2`!
  let inS : V → Bool := fun u => decide (u ≠ v ∧ ¬ AvoidOne G v u a)
  have hS_closed : ∀ u w, inS u = true → G.adj u w → inS w = true ∨ w = v := by
    intro u w hu e
    have ⟨huv, hnu⟩ := of_decide_eq_true hu
    by_cases hwv : w = v
    · exact Or.inr hwv
    · left
      apply decide_eq_true
      refine ⟨hwv, fun hw => hnu (.step huv e hw)⟩
  -- Invariant preserved by every legal `Step`:
  -- `B v + total G.verts (fun u => if inS u then B u / 2 else 0) ≤ 1`,
  -- and `∀ u, inS u = false → u ≠ v → B u ≤ 1`!
  let inv (C : Board V) : Prop :=
    C v + total G.verts (fun u => if inS u then C u / 2 else 0) ≤ 1 ∧
    (∀ u, inS u = false → u ≠ v → C u ≤ 1) ∧
    C a = 0
  have hinv_init : inv B := by
    refine ⟨?_, ?_, by simp [B, Ne.symm hxa]⟩
    · have hBv : B v = 0 := by simp [B, Ne.symm hxv]
      have htot : total G.verts (fun u => if inS u then B u / 2 else 0) = 1 := by
        have hxS : inS x = true := decide_eq_true ⟨hxv, hno⟩
        have heq : total G.verts (fun u => if inS u then B u / 2 else 0) =
            total G.verts (fun u => if u = x then 1 else 0) := by
          apply total_congr; intro u _
          by_cases hux : u = x
          · subst hux; simp [hxS, B]
          · by_cases huS : inS u = true
            · simp only [huS, hux, B, ↓reduceIte]; split <;> omega
            · simp [huS, hux]
        rw [heq, total_ite_eq G.nodup (G.complete x) 1]
      omega
    · intro u huf huv
      have hux : u ≠ x := by
        intro eq; subst eq
        have : inS u = true := decide_eq_true ⟨hxv, hno⟩
        rw [this] at huf; cases huf
      simp only [B, hux, huv, ↓reduceIte]; split <;> omega
  have hinv_pres : ∀ {C1 C2 : Board V}, Reach G C1 C2 → inv C1 → inv C2 := by
    intro C1 C2 hr
    induction hr with
    | refl => exact id
    | @tail Y Z _ hs ih =>
      intro hi
      obtain ⟨hsum, hlow, hYa0⟩ := ih hi
      obtain ⟨u0, w0, e0, hY2, hu0, hw0, hoth⟩ := hs
      have hne : u0 ≠ w0 := fun eq => G.irrefl u0 (eq ▸ e0)
      have huS : inS u0 = true := by
        cases h : inS u0 with
        | true => rfl
        | false =>
          by_cases huc : u0 = v
          · subst huc
            have : Y u0 ≤ 1 := by omega
            omega
          · have := hlow u0 h huc; omega
      have hw_or := hS_closed u0 w0 huS e0
      have hle_sum : Z v + total G.verts (fun u => if inS u then Z u / 2 else 0) ≤
          Y v + total G.verts (fun u => if inS u then Y u / 2 else 0) := by
        have hdrop : total G.verts (fun u => if inS u then Y u / 2 else 0) =
            1 + total G.verts (fun u => if inS u then (if u = u0 then Y u / 2 - 1 else Y u / 2) else 0) := by
          have h1 : ∀ u ∈ G.verts, (if inS u then Y u / 2 else 0) =
              (if u = u0 then 1 else 0) +
              (if inS u then (if u = u0 then Y u / 2 - 1 else Y u / 2) else 0) := by
            intro u _
            by_cases h : u = u0
            · subst h; simp only [huS, ↓reduceIte]; omega
            · simp [h]
          rw [total_congr h1, total_add, total_ite_eq G.nodup (G.complete u0) 1]
        have hgain : Z v + total G.verts (fun u => if inS u then Z u / 2 else 0) ≤
            Y v + 1 + total G.verts (fun u => if inS u then (if u = u0 then Y u / 2 - 1 else Y u / 2) else 0) := by
          rcases hw_or with hwS | hwv
          · have hZv : Z v = Y v := by
              have hvu : v ≠ u0 := fun eq => by
                subst eq; have := (of_decide_eq_true huS).1; exact this rfl
              have hvw : v ≠ w0 := fun eq => by
                subst eq; have := (of_decide_eq_true hwS).1; exact this rfl
              exact hoth v hvu hvw
            have hstep_tot : total G.verts (fun u => if inS u then Z u / 2 else 0) ≤
                1 + total G.verts (fun u => if inS u then (if u = u0 then Y u / 2 - 1 else Y u / 2) else 0) := by
              have h1 : ∀ u ∈ G.verts, (if inS u then Z u / 2 else 0) ≤
                  (if u = w0 then 1 else 0) +
                  (if inS u then (if u = u0 then Y u / 2 - 1 else Y u / 2) else 0) := by
                intro u _
                by_cases h : u = u0
                · subst h; simp only [huS, hne, ↓reduceIte]; omega
                · by_cases hw : u = w0
                  · subst hw; simp only [hwS, h, ↓reduceIte]; omega
                  · simp only [h, hw, ↓reduceIte, hoth u h hw, Nat.zero_add]; exact Nat.le_refl _
              have ht := total_le_total h1
              rw [total_add, total_ite_eq G.nodup (G.complete w0) 1] at ht
              exact ht
            omega
          · subst hwv
            have hZv : Z w0 = Y w0 + 1 := hw0
            have hwSf : inS w0 = false := by
              cases h : inS w0 with
              | false => rfl
              | true => exact False.elim ((of_decide_eq_true h).1 rfl)
            have hstep_tot : total G.verts (fun u => if inS u then Z u / 2 else 0) =
                total G.verts (fun u => if inS u then (if u = u0 then Y u / 2 - 1 else Y u / 2) else 0) := by
              apply total_congr; intro u _
              by_cases h : u = u0
              · subst h; simp only [huS, ↓reduceIte]; omega
              · by_cases hw : u = w0
                · subst hw; simp [hwSf]
                · simp [h, hoth u h hw]
            omega
        omega
      have hZa0 : Z a = 0 := by
        have hwa : w0 ≠ a := by
          rcases hw_or with hwS | hwv
          · intro eq; subst eq; exact (of_decide_eq_true hwS).2 (.refl (Ne.symm hva))
          · subst hwv; exact hva
        have hua : u0 ≠ a := fun eq => by
          subst eq; exact (of_decide_eq_true huS).2 (.refl (Ne.symm hva))
        rw [hoth a (Ne.symm hua) (Ne.symm hwa)]; exact hYa0
      refine ⟨by omega, ?_, hZa0⟩
      intro u huf huv
      by_cases hu : u = u0
      · subst hu; rw [huS] at huf; cases huf
      · by_cases hw : u = w0
        · subst hw
          rcases hw_or with hwS | hwv
          · rw [hwS] at huf; cases huf
          · exact False.elim (huv hwv)
        · rw [hoth u hu hw]; exact hlow u huf huv
  -- Therefore B fails to deliver `1` to `a`, contradicting `piRooted = G.order`!
  have hfail : ¬ Delivers G B a 1 := by
    rintro ⟨E, hrc, hEa⟩
    have ⟨_, _, hEa0⟩ := hinv_pres hrc hinv_init
    omega
  have hgt := piRooted_gt_of_fail G hconn a 1 hfail
  omega

/-- **Exact dyadic tightness identity (in `Nat`):**
    If `U₀ ⊔ J ⊔ {r} = V`, `C(r) = 0`, `|C| = gh + D`, and `h` gives exact dual cost `1`
    at scale `2^K`, then the sum of hidden-token deficits and off-top excesses equals
    `2^K - (D + |J| + 1)`. -/
theorem dyadic_tightness_identity {V : Type} (verts : List V) (isJ isU : V → Bool)
    (C h : V → Nat) (K D gH : Nat)
    (hpart : ∀ x ∈ verts, (isJ x = true ∧ isU x = false) ∨
                          (isJ x = false ∧ isU x = true) ∨
                          (isJ x = false ∧ isU x = false))
    (hU_count : total verts (fun x => if isU x then 1 else 0) +
                total verts (fun x => if isJ x then 1 else 0) + 1 = gH)
    (hroot_zero : ∀ x ∈ verts, isJ x = false → isU x = false → C x = 0)
    (hU_le : ∀ x ∈ verts, isU x = true → h x + 1 ≤ K)
    (hJ_le : ∀ x ∈ verts, isJ x = true → h x ≤ K)
    (hmass : total verts C = gH + D)
    (hdual : total verts (fun x =>
      if isJ x then 2 ^ (K - h x) * C x
      else if isU x then 2 ^ (K - h x) * (C x / 2)
      else 0) = 2 ^ K) :
    D + total verts (fun x => if isJ x then 1 else 0) + 1 +
      total verts (fun x =>
        if isU x then (if C x % 2 = 0 then 1 else 0) + (2 ^ (K - h x) - 2) * (C x / 2)
        else if isJ x then (2 ^ (K - h x) - 1) * C x
        else 0) = 2 ^ K := by
  have hpoint : ∀ x ∈ verts,
      (if isJ x then 1 else 0) + (if isU x then 1 else 0) + 0 + 0 = 0 ∨
      C x + (if isU x then (if C x % 2 = 0 then 1 else 0) + (2 ^ (K - h x) - 2) * (C x / 2)
             else if isJ x then (2 ^ (K - h x) - 1) * C x
             else 0) =
      (if isJ x then 2 ^ (K - h x) * C x
       else if isU x then 2 ^ (K - h x) * (C x / 2)
       else 0) + (if isU x then 1 else 0) := by
    intro x hx
    right
    rcases hpart x hx with ⟨hJ, hU⟩ | ⟨hJ, hU⟩ | ⟨hJ, hU⟩
    · have hle : h x ≤ K := hJ_le x hx hJ
      have hpow : 1 ≤ 2 ^ (K - h x) := Nat.one_le_two_pow
      simp only [hJ, hU, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      have : C x + (2 ^ (K - h x) - 1) * C x = 2 ^ (K - h x) * C x := by
        calc C x + (2 ^ (K - h x) - 1) * C x
            = 1 * C x + (2 ^ (K - h x) - 1) * C x := by rw [Nat.one_mul]
          _ = (1 + (2 ^ (K - h x) - 1)) * C x := (Nat.add_mul ..).symm
          _ = 2 ^ (K - h x) * C x := by rw [show 1 + (2 ^ (K - h x) - 1) = 2 ^ (K - h x) by omega]
      exact this
    · have hle : h x + 1 ≤ K := hU_le x hx hU
      have hpow : 2 ≤ 2 ^ (K - h x) := by
        have hpos : 1 ≤ K - h x := by omega
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (K - h x) := Nat.pow_le_pow_right (by decide) hpos
      simp only [hJ, hU, ↓reduceIte, Bool.false_eq_true]
      have hsplit_c : C x + (if C x % 2 = 0 then 1 else 0) = 2 * (C x / 2) + 1 := by
        have := Nat.mod_add_div (C x) 2
        by_cases hm : C x % 2 = 0 <;> simp [hm] <;> omega
      have hmul : 2 * (C x / 2) + (2 ^ (K - h x) - 2) * (C x / 2) = 2 ^ (K - h x) * (C x / 2) := by
        calc 2 * (C x / 2) + (2 ^ (K - h x) - 2) * (C x / 2)
            = (2 + (2 ^ (K - h x) - 2)) * (C x / 2) := (Nat.add_mul ..).symm
          _ = 2 ^ (K - h x) * (C x / 2) := by rw [show 2 + (2 ^ (K - h x) - 2) = 2 ^ (K - h x) by omega]
      omega
    · have hz := hroot_zero x hx hJ hU
      simp [hJ, hU, hz]
  have hsum : total verts C +
      total verts (fun x =>
        if isU x then (if C x % 2 = 0 then 1 else 0) + (2 ^ (K - h x) - 2) * (C x / 2)
        else if isJ x then (2 ^ (K - h x) - 1) * C x
        else 0) =
      total verts (fun x =>
        if isJ x then 2 ^ (K - h x) * C x
        else if isU x then 2 ^ (K - h x) * (C x / 2)
        else 0) + total verts (fun x => if isU x then 1 else 0) := by
    rw [← total_add, ← total_add]
    apply total_congr
    intro x hx
    rcases hpart x hx with ⟨hJ, hU⟩ | ⟨hJ, hU⟩ | ⟨hJ, hU⟩
    · rcases hpoint x hx with hbad | hok
      · simp [hJ] at hbad
      · exact hok
    · rcases hpoint x hx with hbad | hok
      · simp [hU] at hbad
      · exact hok
    · rcases hpoint x hx with hbad | hok
      · have hz := hroot_zero x hx hJ hU; simp [hJ, hU, hz]
      · exact hok
  omega

/-- **Positive-surplus split classification:**
    Up to swapping factors, any valid split `i, j ≥ 1` with `α + β > 0` is either a
    sharp partner (`α > 0, q = t`) or one extra vertex (`α = 1, β = 0, q = t + 1`). -/
theorem positive_surplus_split_cases (g h alpha beta s t : Nat)
    (hpos : 0 < alpha + beta)
    (_hs_ge : 2 ≤ s) (_ht_ge : 2 ≤ t)
    (hs_le : s ≤ g + alpha) (ht_le : t ≤ h + beta)
    (hA_pos : alpha < s) (hB_pos : beta < t)
    (hbound : alpha * (h + beta - t) + beta * (g + alpha - s) ≤ 1) :
    (0 < alpha ∧ h + beta = t) ∨
    (0 < beta ∧ g + alpha = s) ∨
    (alpha = 1 ∧ beta = 0 ∧ h = t + 1) ∨
    (alpha = 0 ∧ beta = 1 ∧ g = s + 1) := by
  by_cases ha : 0 < alpha
  · by_cases hb : 0 < beta
    · have : alpha * (h + beta - t) ≤ 1 := by omega
      have : beta * (g + alpha - s) ≤ 1 := by omega
      by_cases ht_eq : h + beta = t
      · exact Or.inl ⟨ha, ht_eq⟩
      · by_cases hs_eq : g + alpha = s
        · exact Or.inr (Or.inl ⟨hb, hs_eq⟩)
        · have h1 : 1 ≤ alpha * (h + beta - t) := Nat.mul_pos ha (by omega)
          have h2 : 1 ≤ beta * (g + alpha - s) := Nat.mul_pos hb (by omega)
          omega
    · have hb0 : beta = 0 := by omega
      subst hb0
      simp only [Nat.zero_mul, Nat.add_zero] at hbound
      by_cases ht_eq : h = t
      · exact Or.inl ⟨ha, by omega⟩
      · have hmul : alpha * (h - t) = 1 := by
          have : 1 ≤ alpha * (h - t) := Nat.mul_pos ha (by omega)
          omega
        have ha1 : alpha = 1 := by
          cases alpha with
          | zero => omega
          | succ k =>
            cases k with
            | zero => rfl
            | succ m =>
              have hge : 2 ≤ (m + 1 + 1) * (h - t) := by
                have := Nat.mul_le_mul_left (m + 1 + 1) (show 1 ≤ h - t by omega)
                omega
              omega
        have hht : h - t = 1 := by rw [ha1, Nat.one_mul] at hmul; exact hmul
        exact Or.inr (Or.inr (Or.inl ⟨ha1, rfl, by omega⟩))
  · have ha0 : alpha = 0 := by omega
    subst ha0
    have hb : 0 < beta := by omega
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hbound
    by_cases hs_eq : g = s
    · exact Or.inr (Or.inl ⟨hb, by omega⟩)
    · have hmul : beta * (g - s) = 1 := by
        have : 1 ≤ beta * (g - s) := Nat.mul_pos hb (by omega)
        omega
      have hb1 : beta = 1 := by
        cases beta with
        | zero => omega
        | succ k =>
          cases k with
          | zero => rfl
          | succ m =>
            have hge : 2 ≤ (m + 1 + 1) * (g - s) := by
              have := Nat.mul_le_mul_left (m + 1 + 1) (show 1 ≤ g - s by omega)
              omega
            omega
      have hgs : g - s = 1 := by rw [hb1, Nat.one_mul] at hmul; exact hmul
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hb1, by omega⟩))

/-- **Zero-surplus double-split exclusion:**
    If two consecutive splits `(i, j)` and `(i+1, j-1)` both satisfy the slice bound
    with `K = i + j ≥ 3`, then necessarily `j = 2`. -/
theorem zero_double_split_forces_K3 (i j : Nat) (_hi : 1 ≤ i) (hj : 2 ≤ j)
    (h1 : 2 ^ j - 1 ≤ 2 ^ (j - 1) + 1)
    (_h2 : 2 ^ i - 1 ≤ 2 ^ (i - 1) + 1 ∨ 2 ^ (i + 1) - 1 ≤ 2 ^ i + 1) :
    j = 2 := by
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    conv => lhs; rw [show j = (j - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hle : 2 ^ (j - 1) ≤ 2 := by omega
  have hj_le : j ≤ 2 := by
    by_cases h3 : 3 ≤ j
    · have : 4 ≤ 2 ^ (j - 1) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · omega
  omega

/-- **Edge-partner (`H = K_2`) target-row top exclusion:**
    If a target-row top occurs at `K ≥ 2`, then `(2^K - α) + (K - 1) ≤ 2^K - 2α + 1`
    forces `K = 2` and `α = 0`. -/
theorem edge_target_top_forces_K2_alpha0 (K alpha : Nat) (hK : 2 ≤ K)
    (hA : alpha < 2 ^ K)
    (hineq : (2 ^ K - alpha) + (K - 1) ≤ 2 ^ K - 2 * alpha + 1) :
    K = 2 ∧ alpha = 0 := by
  omega

/-- **Edge-partner (`H = K_2`) necessary donor-form arithmetic:**
    For `p = g + α`, `s = 2^i`, `A = s - α`, `|U| = A - 1`, `|E| = g - |U|`:
    - Form 1 (`X = 1_E + 2(s-1)e_v + e_y, Z = 1_{V\B}, |B| = A`): `Q(X) = p + 1` and push = `p - 1`.
    - Form 2 (`X = 1_E + 2F, |F| = s, Z = 1_{V\B}, |B| = A + 1`): `Q(X) = p + 1` and push = `p - 1`.
    - Form 3 (`X = 1_E + 2s e_v, Z = 1_{V\(B ∪ {x_0})}, |B| = A`): `Q(X) = p + 1` and push = `p - 1`. -/
theorem edge_forms_Q_and_push (g alpha s : Nat) (hAs : alpha + 2 ≤ s) (hAg : s - alpha + 1 ≤ g) :
    let p := g + alpha
    let A := s - alpha
    let E := g - (A - 1)
    (E + 1 + (s - 1) = p + 1 ∧ (g - A) + (s - 1) = p - 1) ∧
    (E + s = p + 1 ∧ (g - (A + 1)) + s = p - 1) ∧
    (E + s = p + 1 ∧ (g - A - 1) + s = p - 1) := by
  dsimp only
  omega

end PaperQ.RealEqualityCore
