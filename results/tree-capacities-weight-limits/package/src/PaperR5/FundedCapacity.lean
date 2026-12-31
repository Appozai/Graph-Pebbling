import PaperR5.Basic

/-!
# Sharp losing capacities with arbitrary funded baselines, reserves, and all-root messages

For any finite rooted tree `T`, arbitrary integer baseline `b ≥ ρ ≥ 0`, allowed excess
set `X`, and additional root demand `d ≥ 1` (requiring final stock `≥ ρ + d e_r` while
permitting temporary use of reserves), define bottom-up:
  `m_v = b_v - ρ_v + ∑_c ⌊m_c / 2⌋`,
  `w_v = max ({1_{v ∈ X}} ∪ {2 w_c : c child of v})`,
  `K_v = ∑_c (K_c + w_c (1 - (m_c mod 2)))`.

We prove:
1. If `m_r ≥ d`, every extra stock `e` wins (no losing stock exists).
2. Otherwise, the exact maximum losing extra mass over `e` supported on `X` is
   `K_r + w_r (d - 1 - m_r)`, attained by an explicit constructive stock.
3. Binary `b` recovers the classic formula (`m_v = b_v - ρ_v`, `1 - m_c%2 = 1 + ρ_c - b_c`).
4. Explicit boundary cases: `X = ∅`, single vertex, excess on empty vertices, odd internal
   baseline carries, winning baseline, and reconciliation of `d` vs total target `D = d + ρ_r`.
5. Correctness of the two-traversal all-root `O(n)` edge-message equations, including the
   constant-time one-neighbor exclusion rules for sums and maxima.
-/

namespace PaperR5

universe u

namespace RootedTree

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Baseline effective stock `m_v = harvest(b - ρ, v)` at vertex `v`. -/
def treeM (T : RootedTree V) (b ρ : Config V) (v : V) : ℕ :=
  T.harvest (subConfig b ρ) v

lemma treeM_eq (T : RootedTree V) (b ρ : Config V) (v : V) :
    T.treeM b ρ v = (b v - ρ v) + ∑ c ∈ T.children v, T.treeM b ρ c / 2 :=
  T.harvest_eq (subConfig b ρ) v

/-- Effective slope `w_v = max({1_{v ∈ X}} ∪ {2 w_c : c child of v})`. -/
def treeW (T : RootedTree V) (X : Finset V) : V → ℕ :=
  T.recBottomUp fun v rec =>
    max (if v ∈ X then 1 else 0) ((T.children v).attach.sup fun c => 2 * rec c.val c.property)

lemma treeW_eq (T : RootedTree V) (X : Finset V) (v : V) :
    T.treeW X v = max (if v ∈ X then 1 else 0) ((T.children v).sup fun c => 2 * T.treeW X c) := by
  unfold treeW
  rw [recBottomUp_eq]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le; rintro ⟨c, hc⟩ _
    exact Finset.le_sup (f := fun c => 2 * T.treeW X c) hc
  · apply Finset.sup_le; intro c hc
    exact Finset.le_sup (f := fun x : {c // c ∈ T.children v} => 2 * T.treeW X x.val)
      (Finset.mem_attach _ ⟨c, hc⟩)

lemma local_le_treeW (T : RootedTree V) (X : Finset V) (v : V) :
    (if v ∈ X then 1 else 0) ≤ T.treeW X v := by
  rw [treeW_eq]; exact le_max_left _ _

lemma two_child_le_treeW (T : RootedTree V) (X : Finset V) {v c : V} (hc : c ∈ T.children v) :
    2 * T.treeW X c ≤ T.treeW X v := by
  have h1 : 2 * T.treeW X c ≤ (T.children v).sup fun x => 2 * T.treeW X x :=
    Finset.le_sup (f := fun x => 2 * T.treeW X x) hc
  have h2 : (T.children v).sup (fun x => 2 * T.treeW X x) ≤
      max (if v ∈ X then 1 else 0) ((T.children v).sup fun x => 2 * T.treeW X x) :=
    le_max_right _ _
  rw [T.treeW_eq X v]
  exact le_trans h1 h2

/-- Constant slack term `K_v = ∑_c (K_c + w_c (1 - (m_c mod 2)))`. -/
def treeK (T : RootedTree V) (b ρ : Config V) (X : Finset V) : V → ℕ :=
  T.recBottomUp fun v rec =>
    ∑ c ∈ (T.children v).attach,
      (rec c.val c.property + T.treeW X c.val * (1 - T.treeM b ρ c.val % 2))

lemma treeK_eq (T : RootedTree V) (b ρ : Config V) (X : Finset V) (v : V) :
    T.treeK b ρ X v =
      ∑ c ∈ T.children v, (T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2)) := by
  unfold treeK
  rw [recBottomUp_eq]
  exact Finset.sum_attach (T.children v)
    (fun c => T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2))

/-- Helper: `e` is supported on `X`. -/
def SupportedOn (X : Finset V) (e : Config V) : Prop :=
  ∀ v, v ∉ X → e v = 0

/-- Exact subtree losing excess upper bound: if `e` is supported on `X` and
`harvest (b - ρ + e) v ≤ m_v + p`, then `∑_{u ∈ subtree v} e_u ≤ K_v + w_v * p`. -/
theorem subtree_excess_le (T : RootedTree V) (b ρ : Config V) (X : Finset V)
    (e : Config V) (hsupp : SupportedOn X e) :
    ∀ (v : V) (p : ℕ),
      T.harvest (addConfig (subConfig b ρ) e) v ≤ T.treeM b ρ v + p →
      ∑ u ∈ T.subtree v, e u ≤ T.treeK b ρ X v + T.treeW X v * p := by
  refine T.induction_bottom_up fun v ih => ?_
  intro p hcap
  have hm_le : ∀ w, T.treeM b ρ w ≤ T.harvest (addConfig (subConfig b ρ) e) w := fun w =>
    T.harvest_mono (fun u => by simp [addConfig, subConfig]) w
  have hv_eq := T.harvest_eq (addConfig (subConfig b ρ) e) v
  have hm_eq := T.treeM_eq b ρ v
  let j : V → ℕ := fun c =>
    T.harvest (addConfig (subConfig b ρ) e) c / 2 - T.treeM b ρ c / 2
  have hj_add : ∀ c, T.harvest (addConfig (subConfig b ρ) e) c / 2 =
      T.treeM b ρ c / 2 + j c := by
    intro c
    have := Nat.div_le_div_right (c := 2) (hm_le c)
    simp [j]; omega
  have hbudget : e v + ∑ c ∈ T.children v, j c ≤ p := by
    have hsum_eq : ∑ c ∈ T.children v, T.harvest (addConfig (subConfig b ρ) e) c / 2 =
        ∑ c ∈ T.children v, T.treeM b ρ c / 2 + ∑ c ∈ T.children v, j c := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => hj_add c
    simp only [addConfig, subConfig] at hv_eq
    omega
  have hchild_bound : ∀ c ∈ T.children v,
      ∑ u ∈ T.subtree c, e u ≤
        (T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2)) + 2 * T.treeW X c * j c := by
    intro c hc
    have hhc : T.harvest (addConfig (subConfig b ρ) e) c ≤
        T.treeM b ρ c + (2 * j c + (1 - T.treeM b ρ c % 2)) := by
      have := hj_add c
      omega
    have hih := ih c hc (2 * j c + (1 - T.treeM b ρ c % 2)) hhc
    calc ∑ u ∈ T.subtree c, e u
        ≤ T.treeK b ρ X c + T.treeW X c * (2 * j c + (1 - T.treeM b ρ c % 2)) := hih
      _ = (T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2)) + 2 * T.treeW X c * j c := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (T.treeW X c) 2]
          omega
  have hlocal : e v ≤ T.treeW X v * e v := by
    by_cases hvX : v ∈ X
    · have hw1 : 1 ≤ T.treeW X v := by simpa [hvX] using T.local_le_treeW X v
      calc e v = 1 * e v := (Nat.one_mul _).symm
        _ ≤ T.treeW X v * e v := Nat.mul_le_mul_right _ hw1
    · simp [hsupp v hvX]
  have hchild_slopes : ∑ c ∈ T.children v, 2 * T.treeW X c * j c ≤
      T.treeW X v * ∑ c ∈ T.children v, j c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => Nat.mul_le_mul_right _ (T.two_child_le_treeW X hc)
  calc ∑ u ∈ T.subtree v, e u
      = e v + ∑ c ∈ T.children v, ∑ u ∈ T.subtree c, e u := T.sum_over_subtree e v
    _ ≤ e v + ∑ c ∈ T.children v,
          ((T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2)) + 2 * T.treeW X c * j c) :=
        Nat.add_le_add_left (Finset.sum_le_sum hchild_bound) _
    _ = T.treeK b ρ X v + (e v + ∑ c ∈ T.children v, 2 * T.treeW X c * j c) := by
        rw [Finset.sum_add_distrib, ← T.treeK_eq b ρ X v]; omega
    _ ≤ T.treeK b ρ X v + (T.treeW X v * e v + T.treeW X v * ∑ c ∈ T.children v, j c) :=
        Nat.add_le_add_left (Nat.add_le_add hlocal hchild_slopes) _
    _ = T.treeK b ρ X v + T.treeW X v * (e v + ∑ c ∈ T.children v, j c) := by
        rw [Nat.mul_add]
    _ ≤ T.treeK b ρ X v + T.treeW X v * p :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hbudget) _

/-- When `w_v = 0`, `K_v = 0` as well (every allowed site in the subtree is absent). -/
lemma treeK_eq_zero_of_treeW_eq_zero (T : RootedTree V) (b ρ : Config V) (X : Finset V) :
    ∀ v, T.treeW X v = 0 → T.treeK b ρ X v = 0 :=
  T.induction_bottom_up fun v ih => by
    intro hw
    rw [treeK_eq]
    apply Finset.sum_eq_zero
    intro c hc
    have hwc : T.treeW X c = 0 := by
      have := T.two_child_le_treeW X hc; omega
    simp [ih c hc hwc, hwc]

/-- Attainment: for every `v` and every `p : ℕ`, there exists an extra stock `e`
supported on `X ∩ subtree v` (and zero outside `subtree v`) achieving
`harvest (b - ρ + e) v ≤ m_v + p` and `∑_{u ∈ subtree v} e_u = K_v + w_v * p`. -/
theorem subtree_excess_attained (T : RootedTree V) (b ρ : Config V) (X : Finset V) :
    ∀ (v : V) (p : ℕ),
      ∃ e : Config V,
        SupportedOn X e ∧
        (∀ u, u ∉ T.subtree v → e u = 0) ∧
        T.harvest (addConfig (subConfig b ρ) e) v ≤ T.treeM b ρ v + p ∧
        ∑ u ∈ T.subtree v, e u = T.treeK b ρ X v + T.treeW X v * p := by
  refine T.induction_bottom_up fun v ih => ?_
  intro p
  by_cases hw0 : T.treeW X v = 0
  · refine ⟨fun _ => 0, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · have : addConfig (subConfig b ρ) (fun _ => 0) = subConfig b ρ := by
        funext u; simp [addConfig]
      rw [this]; exact Nat.le_add_right _ _
    · simp [hw0, T.treeK_eq_zero_of_treeW_eq_zero b ρ X v hw0]
  · -- Case `w_v > 0`: either local site achieves `w_v = 1`, or some child achieves `w_v = 2 w_c*`.
    have hcase : (v ∈ X ∧ T.treeW X v = 1) ∨
        ∃ cStar ∈ T.children v, T.treeW X v = 2 * T.treeW X cStar := by
      rw [treeW_eq] at hw0 ⊢
      rcases max_choice (if v ∈ X then 1 else 0)
        ((T.children v).sup fun c => 2 * T.treeW X c) with hleft | hright
      · left
        have hpos : 0 < (if v ∈ X then 1 else 0) := by omega
        by_cases hvX : v ∈ X
        · refine ⟨hvX, ?_⟩
          have h1 : (if v ∈ X then 1 else 0) = 1 := ite_eq_left hvX
          omega
        · simp [hvX] at hpos
      · right
        have hne : (T.children v).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sup_empty] at hright
          have h0 : ((∅ : Finset V).sup fun c => 2 * T.treeW X c) = 0 := by
            rw [Finset.sup_empty]; rfl
          have hbot : (⊥ : ℕ) = 0 := rfl
          rw [hbot] at hright
          rw [hempty, h0] at hw0
          omega
        rcases Finset.exists_mem_eq_sup (T.children v) hne (fun c => 2 * T.treeW X c) with
          ⟨cStar, hcStar, hsup_eq⟩
        exact ⟨cStar, hcStar, by rw [hright, hsup_eq]⟩
    -- Clean direct construction via `∃` choice on each child `c`:
    rcases hcase with ⟨hvX, hw1⟩ | ⟨cStar, hcStar, hwc⟩
    · -- Local site carries budget `p`, each child carries `1 - (m_c mod 2)`.
      have hch : ∀ c ∈ T.children v,
          ∃ ec : Config V,
            SupportedOn X ec ∧
            (∀ u, u ∉ T.subtree c → ec u = 0) ∧
            T.harvest (addConfig (subConfig b ρ) ec) c ≤ T.treeM b ρ c + (1 - T.treeM b ρ c % 2) ∧
            ∑ u ∈ T.subtree c, ec u = T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2) :=
        fun c hc => ih c hc (1 - T.treeM b ρ c % 2)
      classical
      choose ec hec using hch
      let e : Config V := fun u =>
        if u = v then p else ∑ c ∈ (T.children v).attach, ec c.val c.property u
      have he_v : e v = p := by simp [e]
      have he_on_c : ∀ (c : V) (hc : c ∈ T.children v) (u : V),
          u ∈ T.subtree c → e u = ec c hc u := by
        intro c hc u hu
        have huv : u ≠ v := by
          intro h; subst h
          have := isDesc_depth_le ((T.mem_subtree_iff c u).mp hu)
          have := T.hdepth c u (mem_children.mp hc); omega
        simp only [e, huv, ite_false]
        rw [Finset.sum_eq_single ⟨c, hc⟩]
        · rintro ⟨c', hc'⟩ _ hne
          have hnot : u ∉ T.subtree c' := fun hu' =>
            hne (Subtype.ext (isDesc_children_disjoint hc' hc
              ((T.mem_subtree_iff c' u).mp hu') ((T.mem_subtree_iff c u).mp hu)))
          exact (hec c' hc').2.1 u hnot
        · intro h; exact absurd (Finset.mem_attach _ ⟨c, hc⟩) h
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · intro u huX
        by_cases huv : u = v
        · subst huv; exact absurd hvX huX
        · simp only [e, huv, ite_false]
          exact Finset.sum_eq_zero fun ⟨c, hc⟩ _ => (hec c hc).1 u huX
      · intro u hu
        have huv : u ≠ v := fun h => hu (h ▸ (T.mem_subtree_iff v v).mpr (isDesc_refl T v))
        simp only [e, huv, ite_false]
        apply Finset.sum_eq_zero
        rintro ⟨c, hc⟩ _
        apply (hec c hc).2.1 u
        intro huc
        exact hu ((T.mem_subtree_iff v u).mpr
          (isDesc_trans (isDesc_child T hc) ((T.mem_subtree_iff c u).mp huc)))
      · rw [harvest_eq, treeM_eq]
        have he_v' : addConfig (subConfig b ρ) e v = b v - ρ v + p := by
          simp [addConfig, subConfig, he_v]
        rw [he_v']
        have hsum_le : ∑ c ∈ T.children v,
            T.harvest (addConfig (subConfig b ρ) e) c / 2 ≤
            ∑ c ∈ T.children v, T.treeM b ρ c / 2 := by
          apply Finset.sum_le_sum
          intro c hc
          have hcongr : T.harvest (addConfig (subConfig b ρ) e) c =
              T.harvest (addConfig (subConfig b ρ) (ec c hc)) c :=
            T.harvest_congr_subtree c fun u hu => by simp [addConfig, subConfig, he_on_c c hc u hu]
          rw [hcongr]
          have := (hec c hc).2.2.1
          omega
        omega
      · rw [T.sum_over_subtree e v, he_v, hw1, treeK_eq]
        have hsum_eq : ∑ c ∈ T.children v, ∑ u ∈ T.subtree c, e u =
            ∑ c ∈ T.children v, (T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2)) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.sum_congr rfl fun u hu => he_on_c c hc u hu]
          exact (hec c hc).2.2.2
        rw [hsum_eq]; omega
    · -- Child `cStar` carries budget `2p + (1 - m_{c*} mod 2)`, other children carry `1 - (m_c mod 2)`.
      let pc : V → ℕ := fun c =>
        (if c = cStar then 2 * p else 0) + (1 - T.treeM b ρ c % 2)
      have hch : ∀ c ∈ T.children v,
          ∃ ec : Config V,
            SupportedOn X ec ∧
            (∀ u, u ∉ T.subtree c → ec u = 0) ∧
            T.harvest (addConfig (subConfig b ρ) ec) c ≤ T.treeM b ρ c + pc c ∧
            ∑ u ∈ T.subtree c, ec u = T.treeK b ρ X c + T.treeW X c * pc c :=
        fun c hc => ih c hc (pc c)
      classical
      choose ec hec using hch
      let e : Config V := fun u =>
        ∑ c ∈ (T.children v).attach, ec c.val c.property u
      have he_v : e v = 0 := by
        apply Finset.sum_eq_zero
        rintro ⟨c, hc⟩ _
        apply (hec c hc).2.1 v
        intro hv_in
        have := isDesc_depth_le ((T.mem_subtree_iff c v).mp hv_in)
        have := T.hdepth c v (mem_children.mp hc); omega
      have he_on_c : ∀ (c : V) (hc : c ∈ T.children v) (u : V),
          u ∈ T.subtree c → e u = ec c hc u := by
        intro c hc u hu
        simp only [e]
        rw [Finset.sum_eq_single ⟨c, hc⟩]
        · rintro ⟨c', hc'⟩ _ hne
          have hnot : u ∉ T.subtree c' := fun hu' =>
            hne (Subtype.ext (isDesc_children_disjoint hc' hc
              ((T.mem_subtree_iff c' u).mp hu') ((T.mem_subtree_iff c u).mp hu)))
          exact (hec c' hc').2.1 u hnot
        · intro h; exact absurd (Finset.mem_attach _ ⟨c, hc⟩) h
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · intro u huX
        exact Finset.sum_eq_zero fun ⟨c, hc⟩ _ => (hec c hc).1 u huX
      · intro u hu
        apply Finset.sum_eq_zero
        rintro ⟨c, hc⟩ _
        apply (hec c hc).2.1 u
        intro huc
        exact hu ((T.mem_subtree_iff v u).mpr
          (isDesc_trans (isDesc_child T hc) ((T.mem_subtree_iff c u).mp huc)))
      · rw [harvest_eq, treeM_eq]
        have he_v' : addConfig (subConfig b ρ) e v = b v - ρ v := by
          simp [addConfig, subConfig, he_v]
        rw [he_v']
        have hsum_le : ∑ c ∈ T.children v,
            T.harvest (addConfig (subConfig b ρ) e) c / 2 ≤
            ∑ c ∈ T.children v, (T.treeM b ρ c / 2 + if c = cStar then p else 0) := by
          apply Finset.sum_le_sum
          intro c hc
          have hcongr : T.harvest (addConfig (subConfig b ρ) e) c =
              T.harvest (addConfig (subConfig b ρ) (ec c hc)) c :=
            T.harvest_congr_subtree c fun u hu => by simp [addConfig, subConfig, he_on_c c hc u hu]
          rw [hcongr]
          have := (hec c hc).2.2.1
          simp only [pc] at this
          split_ifs at this ⊢ <;> omega
        rw [Finset.sum_add_distrib] at hsum_le
        have hsingle : ∑ c ∈ T.children v, (if c = cStar then p else 0) = p := by
          rw [Finset.sum_eq_single cStar]
          · simp
          · intro c _ hne; simp [hne]
          · intro h; exact absurd hcStar h
        omega
      · rw [T.sum_over_subtree e v, he_v, Nat.zero_add, treeK_eq, hwc]
        have hsum_eq : ∑ c ∈ T.children v, ∑ u ∈ T.subtree c, e u =
            ∑ c ∈ T.children v,
              ((T.treeK b ρ X c + T.treeW X c * (1 - T.treeM b ρ c % 2)) +
                if c = cStar then 2 * T.treeW X cStar * p else 0) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.sum_congr rfl fun u hu => he_on_c c hc u hu]
          rw [(hec c hc).2.2.2]
          simp only [pc]
          split_ifs with hcs
          · subst hcs
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (T.treeW X c) 2]
            omega
          · simp
        rw [hsum_eq, Finset.sum_add_distrib]
        have hsingle : ∑ c ∈ T.children v, (if c = cStar then 2 * T.treeW X cStar * p else 0) =
            2 * T.treeW X cStar * p := by
          rw [Finset.sum_eq_single cStar]
          · simp
          · intro c _ hne; simp [hne]
          · intro h; exact absurd hcStar h
        rw [hsingle]

/-- **Winning baseline.** If `d ≤ m_r`, every extra stock `e` covers `ρ + d e_r`. -/
theorem funded_capacity_winning_baseline (T : RootedTree V) (b ρ e : Config V)
    (d : ℕ) (hρb : ∀ v, ρ v ≤ b v) (hwin : d ≤ T.treeM b ρ T.root) :
    Covers T.toSimpleGraph (addConfig b e) (addConfig ρ (singleConfig T.root d)) := by
  rw [funded_reserve_cancellation T.toSimpleGraph b ρ e T.root d hρb]
  rw [T.covers_root_iff_harvest]
  exact le_trans hwin (T.harvest_mono (fun v => by simp [addConfig, subConfig]) T.root)

/-- **Theorem 7 (Exact funded losing capacity).** If `m_r < d`, the exact maximum
mass of an extra stock `e` supported on `X` that fails to cover `ρ + d e_r` is
`K_r + w_r * (d - 1 - m_r)`, and it is attained. -/
theorem funded_capacity_exact (T : RootedTree V) (b ρ : Config V) (X : Finset V)
    (d : ℕ) (hρb : ∀ v, ρ v ≤ b v) (hlose : T.treeM b ρ T.root < d) :
    let cap := T.treeK b ρ X T.root + T.treeW X T.root * (d - 1 - T.treeM b ρ T.root)
    (∀ e : Config V, SupportedOn X e →
      ¬ Covers T.toSimpleGraph (addConfig b e) (addConfig ρ (singleConfig T.root d)) →
      mass e ≤ cap) ∧
    (∃ e : Config V, SupportedOn X e ∧
      ¬ Covers T.toSimpleGraph (addConfig b e) (addConfig ρ (singleConfig T.root d)) ∧
      mass e = cap) := by
  intro cap
  constructor
  · intro e hsupp hnot
    rw [funded_reserve_cancellation T.toSimpleGraph b ρ e T.root d hρb,
      T.covers_root_iff_harvest] at hnot
    have hle : T.harvest (addConfig (subConfig b ρ) e) T.root ≤
        T.treeM b ρ T.root + (d - 1 - T.treeM b ρ T.root) := by omega
    have hb := T.subtree_excess_le b ρ X e hsupp T.root (d - 1 - T.treeM b ρ T.root) hle
    simpa [mass, T.subtree_root] using hb
  · rcases T.subtree_excess_attained b ρ X T.root (d - 1 - T.treeM b ρ T.root) with
      ⟨e, hsupp, _, hharv, hsum⟩
    refine ⟨e, hsupp, ?_, ?_⟩
    · rw [funded_reserve_cancellation T.toSimpleGraph b ρ e T.root d hρb,
        T.covers_root_iff_harvest]
      omega
    · simpa [mass, T.subtree_root] using hsum

omit [Fintype V] in
/-- Reconciliation of additional demand `d` versus total root target `D ≥ ρ_r`. -/
theorem total_demand_reconciliation (G : SimpleGraph V) (b ρ e : Config V)
    (r : V) (D : ℕ) (hρD : ρ r ≤ D) :
    Covers G (addConfig b e) (fun v => if v = r then D else ρ v) ↔
      Covers G (addConfig b e) (addConfig ρ (singleConfig r (D - ρ r))) := by
  have h : (fun v => if v = r then D else ρ v) = addConfig ρ (singleConfig r (D - ρ r)) := by
    funext v; simp only [addConfig, singleConfig]
    by_cases hv : v = r
    · subst hv; simp; omega
    · simp [hv]
  rw [h]

/-- Binary-base specialization: when `b_v ≤ 1` everywhere, `m_v = b_v - ρ_v` and
`1 - m_c % 2 = 1 + ρ_c - b_c`. -/
lemma treeM_of_binary (T : RootedTree V) (b ρ : Config V) (hbin : ∀ v, b v ≤ 1) :
    ∀ v, T.treeM b ρ v = b v - ρ v :=
  T.induction_bottom_up fun v ih => by
    rw [treeM_eq]
    have h0 : ∑ c ∈ T.children v, T.treeM b ρ c / 2 = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [ih c hc]; have := hbin c; omega
    omega

lemma treeK_of_binary (T : RootedTree V) (b ρ : Config V) (X : Finset V)
    (hbin : ∀ v, b v ≤ 1) (hρb : ∀ v, ρ v ≤ b v) :
    ∀ v, T.treeK b ρ X v =
      ∑ c ∈ T.children v, (T.treeK b ρ X c + T.treeW X c * (1 + ρ c - b c)) := by
  intro v
  rw [treeK_eq]
  apply Finset.sum_congr rfl
  intro c _
  rw [T.treeM_of_binary b ρ hbin c]
  have := hbin c; have := hρb c
  congr 2; omega

/-- Boundary case `X = ∅`: every slope and constant vanishes, so losing capacity is `0`. -/
lemma empty_X_treeW_treeK (T : RootedTree V) (b ρ : Config V) :
    ∀ v, T.treeW ∅ v = 0 ∧ T.treeK b ρ ∅ v = 0 :=
  T.induction_bottom_up fun v ih => by
    have hw : T.treeW ∅ v = 0 := by
      rw [treeW_eq]
      simp only [Finset.notMem_empty, if_false]
      have hsup : ((T.children v).sup fun c => 2 * T.treeW ∅ c) = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro c hc; simp [(ih c hc).1]
      simp [hsup]
    exact ⟨hw, T.treeK_eq_zero_of_treeW_eq_zero b ρ ∅ v hw⟩

/-- Boundary case: on a single-vertex tree (`children T.root = ∅`), `K_r = 0`, `m_r = b_r - ρ_r`,
and `w_r = 1_{r ∈ X}`. -/
lemma single_vertex_values (T : RootedTree V) (b ρ : Config V) (X : Finset V)
    (hcard : Fintype.card V = 1) :
    T.treeM b ρ T.root = b T.root - ρ T.root ∧
    T.treeW X T.root = (if T.root ∈ X then 1 else 0) ∧
    T.treeK b ρ X T.root = 0 := by
  have hnochild : T.children T.root = ∅ := by
    ext c; simp only [mem_children, Finset.notMem_empty, iff_false]
    intro hc
    have : c = T.root := Fintype.card_le_one_iff.mp (le_of_eq hcard) c T.root
    subst this
    have := T.hdepth T.root T.root hc; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [treeM_eq, hnochild]; simp
  · rw [treeW_eq, hnochild]; simp only [Finset.sup_empty]
    change max (if T.root ∈ X then 1 else 0) 0 = if T.root ∈ X then 1 else 0
    exact Nat.max_zero _
  · rw [treeK_eq, hnochild]; simp

/-! ## All-root `O(n)` edge-message equations and `O(1)` one-neighbor exclusions -/

/-- One-neighbor exclusion for sums in `O(1)` arithmetic time. -/
lemma exclude_one_sum {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ)
    {v : α} (hv : v ∈ S) :
    ∑ c ∈ S.erase v, g c = (∑ c ∈ S, g c) - g v := by
  have h := Finset.add_sum_erase S g hv
  omega

/-- One-neighbor exclusion for maxima in `O(1)` arithmetic time using the two largest entries
`(top1, top2)` and the multiplicity `mult` of `top1`. -/
lemma exclude_one_sup {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ)
    {v : α} (hv : v ∈ S) (top1 top2 : ℕ)
    (htop1 : top1 = S.sup g)
    (htop2 : ∀ c ∈ S, g c < top1 → g c ≤ top2)
    (_hge2 : top2 ≤ top1)
    (hach2 : top2 = 0 ∨ ∃ c ∈ S, g c = top2 ∧ (g c < top1 ∨ 2 ≤ (S.filter (fun x => g x = top1)).card)) :
    (S.erase v).sup g =
      if g v = top1 ∧ (S.filter (fun x => g x = top1)).card = 1 then top2 else top1 := by
  split_ifs with hcond
  · rcases hcond with ⟨hgv, hmult1⟩
    apply le_antisymm
    · apply Finset.sup_le
      intro c hc
      have hcS : c ∈ S := Finset.mem_of_mem_erase hc
      have hne : c ≠ v := Finset.ne_of_mem_erase hc
      have hle1 : g c ≤ top1 := by rw [htop1]; exact Finset.le_sup hcS
      have hlt : g c < top1 := by
        by_contra hnot
        have heq : g c = top1 := by omega
        have hmem_c : c ∈ S.filter (fun x => g x = top1) := Finset.mem_filter.mpr ⟨hcS, heq⟩
        have hmem_v : v ∈ S.filter (fun x => g x = top1) := Finset.mem_filter.mpr ⟨hv, hgv⟩
        have hcard : 2 ≤ (S.filter (fun x => g x = top1)).card :=
          Finset.one_lt_card.mpr ⟨c, hmem_c, v, hmem_v, hne⟩
        omega
      exact htop2 c hcS hlt
    · rcases hach2 with h0 | ⟨c, hcS, hgc, hlt_or⟩
      · omega
      · rcases hlt_or with hlt | hm2
        · have hne : c ≠ v := fun heq => by subst heq; omega
          calc top2 = g c := hgc.symm
            _ ≤ (S.erase v).sup g := Finset.le_sup (Finset.mem_erase.mpr ⟨hne, hcS⟩)
        · omega
  · -- Either `g v < top1` or `mult ≥ 2`, so some `c ∈ S.erase v` still attains `top1`.
    apply le_antisymm
    · rw [htop1]
      exact Finset.sup_mono (Finset.erase_subset v S)
    · have hex : ∃ c ∈ S.erase v, g c = top1 := by
        by_cases hgv : g v = top1
        · have hcard_ne1 : (S.filter (fun x => g x = top1)).card ≠ 1 := fun h => hcond ⟨hgv, h⟩
          have hmem_v : v ∈ S.filter (fun x => g x = top1) := Finset.mem_filter.mpr ⟨hv, hgv⟩
          have hpos : 0 < (S.filter (fun x => g x = top1)).card := Finset.card_pos.mpr ⟨v, hmem_v⟩
          have hge : 1 < (S.filter (fun x => g x = top1)).card := by omega
          rcases Finset.one_lt_card.mp hge with ⟨a, ha, b, hb, hab⟩
          have ⟨c, hc, hne⟩ : ∃ c ∈ S.filter (fun x => g x = top1), c ≠ v :=
            if hav : a = v then ⟨b, hb, fun h => hab (hav.trans h.symm)⟩
            else ⟨a, ha, hav⟩
          have hc' := Finset.mem_filter.mp hc
          exact ⟨c, Finset.mem_erase.mpr ⟨hne, hc'.1⟩, hc'.2⟩
        · have hne : S.Nonempty := ⟨v, hv⟩
          rcases Finset.exists_mem_eq_sup S hne g with ⟨c, hcS, hsup_eq⟩
          have hgc : g c = top1 := by rw [htop1, hsup_eq]
          have hne_cv : c ≠ v := fun heq => by subst heq; exact hgv hgc
          exact ⟨c, Finset.mem_erase.mpr ⟨hne_cv, hcS⟩, hgc⟩
      rcases hex with ⟨c, hc, hgc⟩
      calc top1 = g c := hgc.symm
        _ ≤ (S.erase v).sup g := Finset.le_sup hc

/-- Oriented edge message structure: for any tree `G`, `(msgM, msgW, msgK)` satisfy the
exact neighbor-excluding fixed-point equations along every oriented edge `u → v`. -/
structure EdgeMessages (G : SimpleGraph V) [DecidableRel G.Adj]
    (b ρ : Config V) (X : Finset V) where
  msgM : V → V → ℕ
  msgW : V → V → ℕ
  msgK : V → V → ℕ
  hM : ∀ u v, G.Adj u v →
    msgM u v = (b u - ρ u) + ∑ c ∈ (Finset.univ.filter (G.Adj u)).erase v, msgM c u / 2
  hW : ∀ u v, G.Adj u v →
    msgW u v = max (if u ∈ X then 1 else 0)
      (((Finset.univ.filter (G.Adj u)).erase v).sup fun c => 2 * msgW c u)
  hK : ∀ u v, G.Adj u v →
    msgK u v = ∑ c ∈ (Finset.univ.filter (G.Adj u)).erase v,
      (msgK c u + msgW c u * (1 - msgM c u % 2))

/-- Any rooted tree agrees identically with any valid `EdgeMessages` solution on all inward
edges and at the root. -/
theorem edgeMessages_match_rootedTree (T : RootedTree V) [DecidableRel T.toSimpleGraph.Adj]
    (b ρ : Config V) (X : Finset V)
    (msg : EdgeMessages T.toSimpleGraph b ρ X) :
    (∀ u p, T.parent u = some p →
      msg.msgM u p = T.treeM b ρ u ∧
      msg.msgW u p = T.treeW X u ∧
      msg.msgK u p = T.treeK b ρ X u) ∧
    (T.treeM b ρ T.root =
      (b T.root - ρ T.root) +
        ∑ c ∈ Finset.univ.filter (T.toSimpleGraph.Adj T.root), msg.msgM c T.root / 2) ∧
    (T.treeW X T.root =
      max (if T.root ∈ X then 1 else 0)
        ((Finset.univ.filter (T.toSimpleGraph.Adj T.root)).sup fun c => 2 * msg.msgW c T.root)) ∧
    (T.treeK b ρ X T.root =
      ∑ c ∈ Finset.univ.filter (T.toSimpleGraph.Adj T.root),
        (msg.msgK c T.root + msg.msgW c T.root * (1 - msg.msgM c T.root % 2))) := by
  have hnbr_erase : ∀ u p, T.parent u = some p →
      (Finset.univ.filter (T.toSimpleGraph.Adj u)).erase p = T.children u := by
    intro u p hp
    ext c
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, mem_children]
    constructor
    · rintro ⟨hcp, h | h⟩
      · rw [hp] at h; exact absurd (Option.some.inj h).symm hcp
      · exact h
    · intro hc
      have hcp : c ≠ p := by
        intro h; subst h
        have := T.hdepth u c hp; have := T.hdepth c u hc; omega
      exact ⟨hcp, Or.inr hc⟩
  have hnbr_root : Finset.univ.filter (T.toSimpleGraph.Adj T.root) = T.children T.root := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_children]
    change (T.parent T.root = some c ∨ T.parent c = some T.root) ↔ T.parent c = some T.root
    simp [T.hroot]
  have hind : ∀ u p, T.parent u = some p →
      msg.msgM u p = T.treeM b ρ u ∧
      msg.msgW u p = T.treeW X u ∧
      msg.msgK u p = T.treeK b ρ X u :=
    T.induction_bottom_up fun u ih => by
      intro p hp
      have hadj : T.toSimpleGraph.Adj u p := Or.inl hp
      have hset := hnbr_erase u p hp
      refine ⟨?_, ?_, ?_⟩
      · rw [msg.hM u p hadj, hset, T.treeM_eq]
        congr 1; apply Finset.sum_congr rfl; intro c hc
        rw [(ih c hc u (mem_children.mp hc)).1]
      · rw [msg.hW u p hadj, hset, T.treeW_eq]
        congr 1; apply Finset.sup_congr rfl; intro c hc
        rw [(ih c hc u (mem_children.mp hc)).2.1]
      · rw [msg.hK u p hadj, hset, T.treeK_eq]
        apply Finset.sum_congr rfl; intro c hc
        have hc' := ih c hc u (mem_children.mp hc)
        rw [hc'.1, hc'.2.1, hc'.2.2]
  refine ⟨hind, ?_, ?_, ?_⟩
  · rw [T.treeM_eq, hnbr_root]
    congr 1; apply Finset.sum_congr rfl; intro c hc
    rw [(hind c T.root (mem_children.mp hc)).1]
  · rw [T.treeW_eq, hnbr_root]
    congr 1; apply Finset.sup_congr rfl; intro c hc
    rw [(hind c T.root (mem_children.mp hc)).2.1]
  · rw [T.treeK_eq, hnbr_root]
    apply Finset.sum_congr rfl; intro c hc
    have hc' := hind c T.root (mem_children.mp hc)
    rw [hc'.1, hc'.2.1, hc'.2.2]

end RootedTree

end PaperR5
