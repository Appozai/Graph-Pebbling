import PebblingBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators Classical

namespace PaperJ2.OddBarriers

/-! ### Unconditional binomial and orbit inequalities for odd graphs `K(2k+1, k)` (`k ≥ 128`) -/

theorem choose_central_step (i : ℕ) :
    Nat.choose (2 * (i + 1)) (i + 1) * (i + 1) = 2 * (Nat.choose (2 * i) i * (2 * i + 1)) := by
  have h1 : Nat.choose (2 * i + 2) (i + 1) * (i + 1) = Nat.choose (2 * i + 1) i * (2 * i + 2) := by
    have := Nat.add_one_mul_choose_eq (2 * i + 1) i
    linarith
  have h2 : Nat.choose (2 * i + 1) i = Nat.choose (2 * i + 1) (i + 1) := by
    have := Nat.choose_symm (n := 2 * i + 1) (k := i) (by omega)
    have hsub : 2 * i + 1 - i = i + 1 := by omega
    rw [hsub] at this; exact this.symm
  have h3 : Nat.choose (2 * i + 1) (i + 1) * (i + 1) = Nat.choose (2 * i) i * (2 * i + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * i) i
    linarith
  have h4 : 2 * (i + 1) = 2 * i + 2 := by ring
  rw [h4]
  have h5 : Nat.choose (2 * i + 2) (i + 1) = 2 * Nat.choose (2 * i + 1) i := by
    have he := Nat.choose_succ_succ (2 * i + 1) i
    change Nat.choose (2 * i + 2) (i + 1) = Nat.choose (2 * i + 1) i + Nat.choose (2 * i + 1) (i + 1) at he
    rw [he, h2]; ring
  rw [h5, h2]; nlinarith

theorem choose_half (i : ℕ) :
    Nat.choose (2 * (i + 1)) (i + 1) = 2 * Nat.choose (2 * i + 1) (i + 1) := by
  have he := Nat.choose_succ_succ (2 * i + 1) i
  have h2 : Nat.choose (2 * i + 1) i = Nat.choose (2 * i + 1) (i + 1) := by
    have := Nat.choose_symm (n := 2 * i + 1) (k := i) (by omega)
    have hsub : 2 * i + 1 - i = i + 1 := by omega
    rw [hsub] at this; exact this.symm
  rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, he, h2]; ring

theorem central_binom_sq (t : ℕ) : (4 ^ t) ^ 2 ≤ 4 * max 1 t * (Nat.choose (2 * t) t) ^ 2 := by
  induction t with
  | zero => decide
  | succ i ih =>
    by_cases h0 : i = 0
    · subst h0; decide
    · rw [max_eq_right (by omega : 1 ≤ i)] at ih
      rw [max_eq_right (by omega : 1 ≤ i + 1)]
      have hp : 4 * i * (i + 1) ≤ (2 * i + 1) ^ 2 := by nlinarith
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (i + 1) ^ 2 by positivity)
      calc (4 ^ (i + 1)) ^ 2 * (i + 1) ^ 2
          = 16 * (i + 1) ^ 2 * (4 ^ i) ^ 2 := by ring
        _ ≤ 16 * (i + 1) ^ 2 * (4 * i * (Nat.choose (2 * i) i) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 16 * (i + 1) * (4 * i * (i + 1)) * (Nat.choose (2 * i) i) ^ 2 := by ring
        _ ≤ 16 * (i + 1) * (2 * i + 1) ^ 2 * (Nat.choose (2 * i) i) ^ 2 := by
            have := Nat.mul_le_mul_left (16 * (i + 1)) hp
            exact Nat.mul_le_mul_right _ this
        _ = 4 * (i + 1) * (2 * (Nat.choose (2 * i) i * (2 * i + 1))) ^ 2 := by ring
        _ = 4 * (i + 1) * (Nat.choose (2 * (i + 1)) (i + 1) * (i + 1)) ^ 2 := by
            rw [← choose_central_step i]
        _ = 4 * (i + 1) * (Nat.choose (2 * (i + 1)) (i + 1)) ^ 2 * (i + 1) ^ 2 := by ring

theorem near_middle {a m : ℕ} (h : 2 * m ≤ a + 1) :
    Nat.choose (2 * m) m ≤ 2 * Nat.choose a m := by
  cases m with
  | zero => simp
  | succ i =>
    rw [choose_half i]
    exact Nat.mul_le_mul_left 2 (Nat.choose_le_choose _ (by omega))

theorem pair_bin {a b m n k : ℕ} (ma : 2 * m ≤ a) (nb : 2 * n ≤ b + 1)
    (km : 4 * max 1 m ≤ k + 4) (kn : 4 * max 1 n ≤ k + 4) :
    4 ^ (m + n) ≤ (2 * k + 8) * (Nat.choose a m * Nat.choose b n) := by
  have h1 : (4 ^ m) ^ 2 ≤ (k + 4) * (Nat.choose a m) ^ 2 :=
    le_trans (central_binom_sq m)
      (Nat.mul_le_mul km (Nat.pow_le_pow_left (Nat.choose_le_choose m ma) 2))
  have h2 : (4 ^ n) ^ 2 ≤ 4 * (k + 4) * (Nat.choose b n) ^ 2 := by
    calc (4 ^ n) ^ 2
        ≤ (4 * max 1 n) * (Nat.choose (2 * n) n) ^ 2 := central_binom_sq n
      _ ≤ (k + 4) * (2 * Nat.choose b n) ^ 2 :=
          Nat.mul_le_mul kn (Nat.pow_le_pow_left (near_middle nb) 2)
      _ = 4 * (k + 4) * (Nat.choose b n) ^ 2 := by ring
  have hsq : (4 ^ (m + n)) ^ 2 ≤ ((2 * k + 8) * (Nat.choose a m * Nat.choose b n)) ^ 2 := by
    calc (4 ^ (m + n)) ^ 2
        = (4 ^ m) ^ 2 * (4 ^ n) ^ 2 := by rw [pow_add]; ring
      _ ≤ ((k + 4) * (Nat.choose a m) ^ 2) * (4 * (k + 4) * (Nat.choose b n) ^ 2) :=
          Nat.mul_le_mul h1 h2
      _ = ((2 * k + 8) * (Nat.choose a m * Nat.choose b n)) ^ 2 := by ring
  by_contra hlt
  push Not at hlt
  have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  omega

theorem both_bin {a b m n k : ℕ} (ma : 2 * m ≤ a + 1) (nb : 2 * n ≤ b + 1)
    (sum : 2 * (m + n) ≤ a + b) (km : 4 * m ≤ k + 4) (kn : 4 * n ≤ k + 4) :
    4 ^ (m + n) ≤ (2 * k + 8) * (Nat.choose a m * Nat.choose b n) := by
  by_cases h : 2 * m ≤ a
  · exact pair_bin h nb (by omega) (by omega)
  · rw [Nat.mul_comm (Nat.choose a m), Nat.add_comm m n]
    exact pair_bin (by omega) ma (by omega) (by omega)

theorem spare_bin {a k : ℕ} (lo : 128 ≤ k) (h : k ≤ 2 * a) :
    k * k ≤ 9 * Nat.choose a 2 := by
  have h2 : 2 * Nat.choose a 2 = a * (a - 1) := by
    rw [Nat.choose_two_right]
    have hev : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
    exact Nat.mul_div_cancel' hev
  have ha : 1 ≤ a := by omega
  have hsub : 8 * a ≤ 9 * (a - 1) := by omega
  have h1 : 2 * (k * k) ≤ 9 * (a * (a - 1)) := by
    calc 2 * (k * k)
        ≤ 2 * ((2 * a) * (2 * a)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)
      _ = (8 * a) * a := by ring
      _ ≤ (9 * (a - 1)) * a := Nat.mul_le_mul_right a hsub
      _ = 9 * (a * (a - 1)) := by ring
  rw [← h2] at h1
  omega

theorem central_fee {a b m n k z t : ℕ} (lo : 128 ≤ k) (hz : k ≤ 2 * z) (ht : k ≤ 2 * t)
    (ma : 2 * m ≤ a + 1) (nb : 2 * n ≤ b + 1) (sum : 2 * (m + n) ≤ a + b)
    (km : 4 * m ≤ k + 4) (kn : 4 * n ≤ k + 4) :
    k * (2 * 4 ^ (4 + (m + n))) ≤
      8 * ((Nat.choose z 2 * Nat.choose t 2) * (Nat.choose a m * Nat.choose b n)) := by
  set B := Nat.choose a m * Nat.choose b n
  set S := Nat.choose z 2 * Nat.choose t 2
  have hc : 4 ^ (m + n) ≤ (2 * k + 8) * B := both_bin ma nb sum km kn
  have hd : k * k * (k * k) ≤ 81 * S := by
    have hmul := Nat.mul_le_mul (spare_bin lo hz) (spare_bin lo ht)
    dsimp only [S]
    linarith
  have he : 81 * (512 * (2 * k + 8)) ≤ 8 * (k * (k * k)) := by
    nlinarith
  have h512 : 2 * 4 ^ (4 + (m + n)) = 512 * 4 ^ (m + n) := by
    rw [pow_add]; ring
  rw [h512]
  have hmul : 81 * (k * (512 * 4 ^ (m + n))) ≤ 81 * (8 * (S * B)) := by
    calc 81 * (k * (512 * 4 ^ (m + n)))
        ≤ 81 * (k * (512 * ((2 * k + 8) * B))) :=
          Nat.mul_le_mul_left 81 (Nat.mul_le_mul_left k (Nat.mul_le_mul_left 512 hc))
      _ = (81 * (512 * (2 * k + 8))) * (k * B) := by ring
      _ ≤ (8 * (k * (k * k))) * (k * B) := Nat.mul_le_mul_right _ he
      _ = 8 * (k * k * (k * k)) * B := by ring
      _ ≤ 8 * (81 * S) * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 8 hd)
      _ = 81 * (8 * (S * B)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 81)

/-- Possible orbit sizes and upper numerators in the odd-graph relay argument. -/
inductive Orbit (k : ℕ) : ℕ → ℕ → Prop
  | first {a : ℕ} (i : k ≤ 2 * a) : Orbit k a 4
  | second {a b : ℕ} (i : k ≤ 2 * a) (j : k ≤ 2 * b) : Orbit k (a * b) 32
  | third {a b : ℕ} (i : k ≤ 2 * a) (j : k ≤ 2 * b) : Orbit k (Nat.choose a 2 * b) 128
  | inner {a b m n z t : ℕ} (hz : k ≤ 2 * z) (ht : k ≤ 2 * t)
      (ma : 2 * m ≤ a + 1) (nb : 2 * n ≤ b + 1) (sum : 2 * (m + n) ≤ a + b)
      (km : 4 * m ≤ k + 4) (kn : 4 * n ≤ k + 4) :
      Orbit k ((Nat.choose z 2 * Nat.choose t 2) * (Nat.choose a m * Nat.choose b n))
        (2 * 4 ^ (4 + (m + n)))

theorem orbit_fee {k N f : ℕ} (lo : 128 ≤ k) (o : Orbit k N f) : k * f ≤ 8 * N := by
  cases o with
  | first i => omega
  | second i j => nlinarith
  | third i j =>
    have hs := spare_bin lo i
    nlinarith
  | inner hz ht ma nb sum km kn => exact central_fee lo hz ht ma nb sum km kn

/-! ### Unconditional odd-graph thinness and degree properties -/

/-- Any two distinct vertices share at most one common neighbor. -/
def Thin {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b : V, a ≠ b → ∀ i j : V, G.Adj a i → G.Adj b i → G.Adj a j → G.Adj b j → i = j

/-- Every odd graph `K(2k+1, k)` (`k ≥ 1`) is thin: two distinct vertices have at most one
common neighbor. -/
theorem odd_graph_thin {k : ℕ} (hk : 1 ≤ k) :
    Thin (kneserGraph (2 * k + 1) k hk) := by
  intro a b hab i j hai hbi haj hbj
  have hne : ∃ x ∈ a.val, x ∉ b.val := by
    by_contra h
    push Not at h
    exact hab (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [a.property, b.property])))
  obtain ⟨x, hxa, hxb⟩ := hne
  have huniq : ∀ z : KneserV (2 * k + 1) k,
      Disjoint a.val z.val → Disjoint b.val z.val → z.val = (insert x b.val)ᶜ := by
    intro z haz hbz
    have hcard_ins : (insert x b.val).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hxb, b.property]
    have hsub : z.val ⊆ (insert x b.val)ᶜ := by
      intro w hw
      rw [Finset.mem_compl, Finset.mem_insert]
      rintro (rfl | hwb)
      · exact Finset.disjoint_left.mp haz hxa hw
      · exact Finset.disjoint_left.mp hbz hwb hw
    have hc : (insert x b.val)ᶜ.card = k := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_ins]; omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [z.property, hc])
  exact Subtype.ext ((huniq i hai hbi).trans (huniq j haj hbj).symm)

/-- Every vertex of `K(2k+1, k)` has degree `k + 1`. -/
theorem odd_graph_degree {k : ℕ} (hk : 1 ≤ k) (r : KneserV (2 * k + 1) k) :
    (Finset.univ.filter (fun v : KneserV (2 * k + 1) k =>
      (kneserGraph (2 * k + 1) k hk).Adj v r)).card = k + 1 := by
  have heq : (Finset.univ.filter (fun v : KneserV (2 * k + 1) k =>
      (kneserGraph (2 * k + 1) k hk).Adj v r)).card =
      ((r.valᶜ).powersetCard k).card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      have hadj : Disjoint v.val r.val := (Finset.mem_filter.mp hv).2
      refine Finset.mem_powersetCard.mpr ⟨?_, v.property⟩
      intro a ha
      exact Finset.mem_compl.mpr (Finset.disjoint_left.mp hadj ha)
    · intro v1 _ v2 _ h; exact Subtype.ext h
    · intro S hS
      obtain ⟨hSc, hcard⟩ := Finset.mem_powersetCard.mp hS
      refine ⟨⟨S, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change Disjoint S r.val
      rw [Finset.disjoint_left]
      intro a ha hr
      exact Finset.mem_compl.mp (hSc ha) hr
  rw [heq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, r.property]
  have : 2 * k + 1 - k = k + 1 := by omega
  rw [this, Nat.choose_succ_self_right]

/-! ### Conditional odd-graph obstructions over `SimpleGraph`

These theorems prove the exact arithmetic and incidence deductions in Lean 4.37.1,
keeping the geometric path-family and per-hole orbit hypotheses (`Spread` and `hbound`) explicit. -/

/-- A walk in `G` with interior vertex list `route` between `x` and `g`.
    (Stronger simple-path hypotheses, excluding `g` from `route`, truncate at the first visit to `g`.) -/
inductive Road {V : Type*} (G : SimpleGraph V) : V → V → List V → Prop
  | edge {x y : V} (e : G.Adj x y) : Road G x y []
  | step {x y z : V} {l : List V} (e : G.Adj x y) (r : Road G y z l) : Road G x z (y :: l)

/-- A channel with length `≤ k + 7` and at most `10` neighbors of any vertex on `x :: route`. -/
structure Channel {V : Type*} (G : SimpleGraph V) (x g : V) (k : ℕ) where
  route : List V
  road : Road G x g route
  nodup : route.Nodup
  away : x ∉ route
  small : route.length ≤ k + 7
  touch : ∀ v : V, ((x :: route).filter (fun u => decide (G.Adj v u))).length ≤ 10

/-- Spreading hypothesis for a family of channels between any distinct vertices. -/
def Spread {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ x g : V, x ≠ g →
    ∃ F : List (Channel G x g k), 0 < F.length ∧
      ∀ v : V, k * k * (F.filter (fun c => decide (v ∈ c.route))).length ≤
        F.length * (2 * k * ((if G.Adj x v then 1 else 0) + (if G.Adj g v then 1 else 0)) + 4)

/-- Conditional single-source surplus bound: given a losing board of mass `≥ |V|`
and balanced orbit invoices at every pair-bearing site `x`, there must be strictly more
than `k / 8` vertices holding at least two pebbles. -/
theorem odd_many_pairs_of_orbit {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : V) (C : Board V) (k : ℕ) (lo : 128 ≤ k) (hmass : Fintype.card V ≤ mass C)
    (hmiss : Miss G C r)
    (hbound : ∀ x : V, 2 ≤ C x →
      k * (C x - 1) ≤ 8 * (Finset.univ.filter (fun v => v ≠ r ∧ C v = 0)).card) :
    k < 8 * (Finset.univ.filter (fun v => 2 ≤ C v)).card := by
  have hcr : C r = 0 := miss_root_zero hmiss
  let H := (Finset.univ.filter (fun v => v ≠ r ∧ C v = 0)).card
  let A := Finset.univ.filter (fun v => 2 ≤ C v)
  have hsurp : H < ∑ x ∈ A, (C x - 1) := by
    have hpt : ∀ v : V, C v + (if v ≠ r ∧ C v = 0 then 1 else 0) + single r 1 v =
        (C v - 1) + 1 := by
      intro v
      by_cases hvr : v = r
      · subst hvr; simp [single, hcr]
      · simp [single, hvr]; split_ifs <;> omega
    have hs := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => hpt v)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hs
    have hsr : ∑ v : V, single r 1 v = 1 := mass_single r 1
    rw [hsr] at hs
    have hH : ∑ v : V, (if v ≠ r ∧ C v = 0 then 1 else 0) = H := (Finset.card_filter _ _).symm
    rw [hH] at hs
    have hS : ∑ v : V, (C v - 1) = ∑ x ∈ A, (C x - 1) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : 2 ≤ C v
      · simp [hv]
      · simp [hv]; omega
    rw [hS] at hs
    change mass C + H + 1 = (∑ x ∈ A, (C x - 1)) + Fintype.card V at hs
    omega
  have hmul : k * H < k * ∑ x ∈ A, (C x - 1) := Nat.mul_lt_mul_of_pos_left hsurp (by omega)
  have hup : k * ∑ x ∈ A, (C x - 1) ≤ (8 * H) * A.card := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ A, k * (C x - 1)
        ≤ ∑ _x ∈ A, 8 * H := Finset.sum_le_sum (fun x hx => hbound x (Finset.mem_filter.mp hx).2)
      _ = (8 * H) * A.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hlt : k * H < H * (8 * A.card) := by nlinarith
  have hHpos : 0 < H := by
    by_contra h0
    have hz : H = 0 := by omega
    rw [hz, mul_zero, zero_mul] at hlt
    exact Nat.lt_irrefl 0 hlt
  have hfinal : H * k < H * (8 * A.card) := by
    calc H * k = k * H := by ring
      _ < H * (8 * A.card) := hlt
  exact Nat.lt_of_mul_lt_mul_left hfinal

/-- Conditional two-pair incidence deduction: in any thin graph where `r` has degree `≥ k`,
if `H ≤ k^2 / 48` holes and `> k / 8` pair-bearing sites exist, then some gate `g ~ r` has
`32 * |N(g) ∩ D| ≤ k` and two distinct pair-bearing sites `x, y` satisfy `4 * |N(x) ∩ D| ≤ k`
and `4 * |N(y) ∩ D| ≤ k`. -/
theorem odd_select_gate_and_two_pairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hthin : Thin G) (r : V) (D : Finset V) (P : Finset V)
    (k : ℕ) (lo : 128 ≤ k) (hD : 48 * D.card ≤ k * k)
    (hdeg : k ≤ (Finset.univ.filter (fun g => G.Adj g r)).card)
    (hP : k < 8 * P.card) :
    (∃ g : V, G.Adj g r ∧ 32 * (D.filter (fun v => G.Adj g v)).card ≤ k) ∧
    (∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      4 * (D.filter (fun v => G.Adj x v)).card ≤ k ∧
      4 * (D.filter (fun v => G.Adj y v)).card ≤ k) := by
  let b (v : V) : ℕ := (D.filter (fun u => G.Adj v u)).card
  constructor
  · -- Choose gate g ~ r with 32 * b(g) ≤ k
    let gates := Finset.univ.filter (fun g => G.Adj g r)
    have hsum : ∑ g ∈ gates, b g ≤ D.card + gates.card := by
      have hswap : ∑ g ∈ gates, b g = ∑ u ∈ D, (gates.filter (fun g => G.Adj g u)).card := by
        unfold b
        calc ∑ g ∈ gates, (D.filter (fun u => G.Adj g u)).card
            = ∑ g ∈ gates, ∑ u ∈ D, if G.Adj g u then 1 else 0 := by
              apply Finset.sum_congr rfl; intro g _; rw [Finset.card_filter]
          _ = ∑ u ∈ D, ∑ g ∈ gates, if G.Adj g u then 1 else 0 := Finset.sum_comm
          _ = ∑ u ∈ D, (gates.filter (fun g => G.Adj g u)).card := by
              apply Finset.sum_congr rfl; intro u _; rw [Finset.card_filter]
      rw [hswap]
      have hpt : ∀ u ∈ D, (gates.filter (fun g => G.Adj g u)).card ≤
          1 + if u = r then gates.card else 0 := by
        intro u _
        by_cases hur : u = r
        · simp only [hur, ↓reduceIte]
          have := Finset.card_filter_le gates (fun g => G.Adj g r)
          omega
        · simp only [hur, ↓reduceIte, add_zero]
          refine Finset.card_le_one.mpr ?_
          intro g1 hg1 g2 hg2
          by_contra hne
          exact hur (hthin g1 g2 hne u r
            (Finset.mem_filter.mp hg1).2 (Finset.mem_filter.mp hg2).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp hg1).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp hg2).1).2)
      calc ∑ u ∈ D, (gates.filter (fun g => G.Adj g u)).card
          ≤ ∑ u ∈ D, (1 + if u = r then gates.card else 0) := Finset.sum_le_sum hpt
        _ = D.card + ∑ u ∈ D, if u = r then gates.card else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ D.card + gates.card := by
            apply Nat.add_le_add_left
            by_cases hr : r ∈ D
            · simp [hr]
            · simp [hr]
    by_contra hno
    push Not at hno
    have hlow : gates.card * (k + 1) ≤ 32 * ∑ g ∈ gates, b g := by
      rw [Finset.mul_sum]
      calc gates.card * (k + 1)
          = ∑ _g ∈ gates, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ g ∈ gates, 32 * b g :=
            Finset.sum_le_sum (fun g hg => by
              have := hno g (Finset.mem_filter.mp hg).2; dsimp only [b]; omega)
    nlinarith
  · -- Take q = k / 8 + 1 vertices from P and apply the pair-charging bound
    let q := k / 8 + 1
    have hq_le : q ≤ P.card := by omega
    obtain ⟨S, hSP, hSc⟩ := Finset.exists_subset_card_eq hq_le
    -- Double count pairs (x, y) ∈ S × S, x ≠ y, sharing a neighbor u ∈ D
    have hcard_offDiag : ∀ (T : Finset V), T.offDiag.card = T.card * (T.card - 1) := by
      intro T
      rw [Finset.offDiag_card]
      cases T.card with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one]; zify [show n + 1 ≤ (n + 1) * (n + 1) by nlinarith]; ring
    have hsum : 2 * ∑ x ∈ S, b x ≤ 2 * D.card + q * (q - 1) := by
      have hswap : ∑ x ∈ S, b x = ∑ u ∈ D, (S.filter (fun x => G.Adj x u)).card := by
        unfold b
        calc ∑ x ∈ S, (D.filter (fun u => G.Adj x u)).card
            = ∑ x ∈ S, ∑ u ∈ D, if G.Adj x u then 1 else 0 := by
              apply Finset.sum_congr rfl; intro x _; rw [Finset.card_filter]
          _ = ∑ u ∈ D, ∑ x ∈ S, if G.Adj x u then 1 else 0 := Finset.sum_comm
          _ = ∑ u ∈ D, (S.filter (fun x => G.Adj x u)).card := by
              apply Finset.sum_congr rfl; intro u _; rw [Finset.card_filter]
      rw [hswap, Finset.mul_sum]
      have hpt : ∀ u ∈ D, 2 * (S.filter (fun x => G.Adj x u)).card ≤
          2 + ((S.offDiag.filter (fun p => G.Adj p.1 u ∧ G.Adj p.2 u)).card) := by
        intro u _
        set t := (S.filter (fun x => G.Adj x u)).card
        have hpair : (S.offDiag.filter (fun p => G.Adj p.1 u ∧ G.Adj p.2 u)).card = t * (t - 1) := by
          have heq : S.offDiag.filter (fun p => G.Adj p.1 u ∧ G.Adj p.2 u) =
              (S.filter (fun x => G.Adj x u)).offDiag := by
            ext ⟨x, y⟩; simp [Finset.mem_offDiag]; tauto
          rw [heq, hcard_offDiag]
        rw [hpair]
        cases t with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ m =>
            rw [Nat.succ_sub_one]
            nlinarith
      have htot := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm D.card 2] at htot
      have hoff : ∑ u ∈ D, (S.offDiag.filter (fun p => G.Adj p.1 u ∧ G.Adj p.2 u)).card ≤
          S.offDiag.card := by
        calc ∑ u ∈ D, (S.offDiag.filter (fun p => G.Adj p.1 u ∧ G.Adj p.2 u)).card
            = ∑ u ∈ D, ∑ p ∈ S.offDiag, if (G.Adj p.1 u ∧ G.Adj p.2 u) then 1 else 0 := by
              apply Finset.sum_congr rfl; intro u _; rw [Finset.card_filter]
          _ = ∑ p ∈ S.offDiag, ∑ u ∈ D, if (G.Adj p.1 u ∧ G.Adj p.2 u) then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ p ∈ S.offDiag, (D.filter (fun u => G.Adj p.1 u ∧ G.Adj p.2 u)).card := by
              apply Finset.sum_congr rfl; intro p _; rw [Finset.card_filter]
          _ ≤ ∑ _p ∈ S.offDiag, 1 := by
              apply Finset.sum_le_sum; intro p hp
              have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
              exact Finset.card_le_one.mpr (fun u1 hu1 u2 hu2 =>
                hthin p.1 p.2 hne u1 u2
                  (Finset.mem_filter.mp hu1).2.1 (Finset.mem_filter.mp hu1).2.2
                  (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu2).2.2)
          _ = S.offDiag.card := by simp
      have hcard_off : S.offDiag.card = q * (q - 1) := by
        rw [hcard_offDiag, hSc]
      omega
    by_contra hno
    push Not at hno
    have hlow : (q - 1) * (k + 1) ≤ 4 * ∑ x ∈ S, b x := by
      by_cases hex : ∃ x ∈ S, 4 * b x ≤ k
      · obtain ⟨x, hx, hbx⟩ := hex
        have hrest : ∀ y ∈ S.erase x, k + 1 ≤ 4 * b y := by
          intro y hy
          have := hno x (hSP hx) y (hSP (Finset.mem_of_mem_erase hy))
            (Finset.ne_of_mem_erase hy).symm hbx
          dsimp only [b]
          omega
        calc (q - 1) * (k + 1)
            = (S.erase x).card * (k + 1) := by rw [Finset.card_erase_of_mem hx, hSc]
          _ = ∑ _y ∈ S.erase x, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ S.erase x, 4 * b y := Finset.sum_le_sum hrest
          _ ≤ ∑ y ∈ S, 4 * b y :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
          _ = 4 * ∑ y ∈ S, b y := by rw [Finset.mul_sum]
      · push Not at hex
        calc (q - 1) * (k + 1)
            ≤ q * (k + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = ∑ _y ∈ S, (k + 1) := by rw [← hSc, Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ S, 4 * b y := Finset.sum_le_sum (fun y hy => by have := hex y hy; omega)
          _ = 4 * ∑ y ∈ S, b y := by rw [Finset.mul_sum]
    have hq_lo : k < 8 * q := by dsimp [q]; omega
    have hq_hi : 8 * q ≤ k + 8 := by dsimp [q]; omega
    have hq_ge : 16 ≤ q := by dsimp [q]; omega
    have h2 : 8 * q * (8 * (q - 1)) ≤ (k + 8) * k := Nat.mul_le_mul hq_hi (by omega)
    have h3 : 64 * (q * (q - 1)) = 8 * q * (8 * (q - 1)) := by ring
    have hlow_scaled : 48 * ((q - 1) * (k + 1)) ≤ 48 * (4 * ∑ x ∈ S, b x) :=
      Nat.mul_le_mul_left 48 hlow
    have hsum_scaled : 96 * (2 * ∑ x ∈ S, b x) ≤ 96 * (2 * D.card + q * (q - 1)) :=
      Nat.mul_le_mul_left 96 hsum
    have hcomb : 48 * (q - 1) * (k + 1) ≤ 4 * (k * k) + 96 * (q * (q - 1)) := by
      nlinarith
    have hcomb2 : 96 * (q - 1) * (k + 1) ≤ 8 * (k * k) + 3 * (64 * (q * (q - 1))) := by
      nlinarith
    have hcomb3 : 96 * (q - 1) * (k + 1) ≤ 8 * (k * k) + 3 * ((k + 8) * k) := by
      nlinarith
    have hq_lo2 : k - 7 ≤ 8 * (q - 1) := by dsimp [q]; omega
    have hq_lhs : 12 * (k - 7) * (k + 1) ≤ 96 * (q - 1) * (k + 1) := by
      calc 12 * (k - 7) * (k + 1) = 12 * (k - 7) * (k + 1) := rfl
        _ ≤ 12 * (8 * (q - 1)) * (k + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hq_lo2)
        _ = 96 * (q - 1) * (k + 1) := by ring
    have hnat : 12 * (k - 7) * (k + 1) ≤ 11 * k * k + 24 * k := by nlinarith
    zify [show 7 ≤ k by omega] at hnat
    nlinarith

/-- Conditional two-pair avoidance bound: given `Spread G k` (`k ≥ 128`), a list `A` of holes
with `48 * |A| ≤ k^2`, a list `B` of `≤ k + 8` extra forbidden vertices with `≤ 10` neighbors
of each endpoint, the expected number of forbidden hits is strictly below `1`, so a clean
channel exists. -/
theorem odd_clean_channel_exists {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (hspread : Spread G k) {x g : V} (hxg : x ≠ g)
    (A B : List V) (lo : 128 ≤ k) (hA : 48 * A.length ≤ k * k)
    (hxA : 4 * (A.filter (fun u => decide (G.Adj x u))).length ≤ k)
    (hgA : 32 * (A.filter (fun u => decide (G.Adj g u))).length ≤ k)
    (hB : B.length ≤ k + 8)
    (hxB : (B.filter (fun u => decide (G.Adj x u))).length ≤ 10)
    (hgB : (B.filter (fun u => decide (G.Adj g u))).length ≤ 10) :
    ∃ c : Channel G x g k, ∀ v ∈ c.route, v ∉ A ++ B := by
  obtain ⟨F, hpos, hcap⟩ := hspread x g hxg
  let D := A ++ B
  have hcost : 2 * k * ((D.filter (fun u => decide (G.Adj x u))).length +
      (D.filter (fun u => decide (G.Adj g u))).length) + 4 * D.length < k * k := by
    have hxD : (D.filter (fun u => decide (G.Adj x u))).length =
        (A.filter (fun u => decide (G.Adj x u))).length +
        (B.filter (fun u => decide (G.Adj x u))).length := by
      simp [D, List.filter_append]
    have hgD : (D.filter (fun u => decide (G.Adj g u))).length =
        (A.filter (fun u => decide (G.Adj g u))).length +
        (B.filter (fun u => decide (G.Adj g u))).length := by
      simp [D, List.filter_append]
    have hlenD : D.length = A.length + B.length := List.length_append
    rw [hxD, hgD, hlenD]
    nlinarith
  by_contra hno
  push Not at hno
  -- Every channel in F hits at least one vertex in D
  have hsum_lo : F.length ≤ (D.map (fun v => (F.filter (fun c => decide (v ∈ c.route))).length)).sum := by
    have hswap : ∀ (xs : List (Channel G x g k)) (ys : List V),
        (xs.map (fun c => (ys.filter (fun v => decide (v ∈ c.route))).length)).sum =
        (ys.map (fun v => (xs.filter (fun c => decide (v ∈ c.route))).length)).sum := by
      intro xs ys
      induction xs with
      | nil =>
        induction ys with
        | nil => simp
        | cons y ys ih => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction ys with
        | nil => simp
        | cons y ys ih =>
          have h1 : (List.map (fun v => (List.filter (fun c' => decide (v ∈ c'.route)) (c :: cs)).length) (y :: ys)).sum =
              (List.filter (fun c' => decide (y ∈ c'.route)) (c :: cs)).length +
              (List.map (fun v => (List.filter (fun c' => decide (v ∈ c'.route)) (c :: cs)).length) ys).sum := rfl
          have h2 : (List.map (fun v => (List.filter (fun c' => decide (v ∈ c'.route)) cs).length) (y :: ys)).sum =
              (List.filter (fun c' => decide (y ∈ c'.route)) cs).length +
              (List.map (fun v => (List.filter (fun c' => decide (v ∈ c'.route)) cs).length) ys).sum := rfl
          have h3 : (List.filter (fun v => decide (v ∈ c.route)) (y :: ys)).length =
              (if y ∈ c.route then 1 else 0) + (List.filter (fun v => decide (v ∈ c.route)) ys).length := by
            by_cases hy : y ∈ c.route <;> simp [hy] <;> omega
          have h4 : (List.filter (fun c' => decide (y ∈ c'.route)) (c :: cs)).length =
              (if y ∈ c.route then 1 else 0) + (List.filter (fun c' => decide (y ∈ c'.route)) cs).length := by
            by_cases hy : y ∈ c.route <;> simp [hy] <;> omega
          rw [h1, h2, h3, h4, ← ih]
          omega
    rw [← hswap]
    have hge1 : ∀ c ∈ F, 1 ≤ (D.filter (fun v => decide (v ∈ c.route))).length := by
      intro c _
      obtain ⟨v, hvc, hvD⟩ := hno c
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hvD, decide_eq_true hvc⟩)
    clear hswap hpos hcap
    induction F with
    | nil => simp
    | cons c cs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hge1 c (List.mem_cons_self ..)
      have h2 := ih (fun c' hc' => hge1 c' (List.mem_cons_of_mem _ hc'))
      omega
  have hsum_hi :
      k * k * (D.map (fun v => (F.filter (fun c => decide (v ∈ c.route))).length)).sum ≤
      F.length * (2 * k * ((D.filter (fun u => decide (G.Adj x u))).length +
        (D.filter (fun u => decide (G.Adj g u))).length) + 4 * D.length) := by
    have hpt : ∀ (ys : List V),
        k * k * (ys.map (fun v => (F.filter (fun c => decide (v ∈ c.route))).length)).sum ≤
        F.length * (2 * k * ((ys.filter (fun u => decide (G.Adj x u))).length +
          (ys.filter (fun u => decide (G.Adj g u))).length) + 4 * ys.length) := by
      intro ys
      induction ys with
      | nil => simp
      | cons v vs ih =>
        have hv := hcap v
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        by_cases hx : G.Adj x v <;> by_cases hg : G.Adj g v <;>
          simp [hx, hg] at hv ⊢ <;> nlinarith
    exact hpt D
  have := Nat.mul_le_mul_left (k * k) hsum_lo
  have := Nat.mul_lt_mul_of_pos_left hcost hpos
  nlinarith

end PaperJ2.OddBarriers
