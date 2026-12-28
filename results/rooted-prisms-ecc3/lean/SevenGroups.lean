import SevenBiFlow

/-! **Universal Flow-Cut Machinery, Vertex-Cut k-Delivery, Expensive-Donor Group Counting,
    and Universal Fill-Free Prism Closure (`fill_free_prism_wins`).**

    1. `flow_cut_bound`: For any flow `m` of `C` and any nonroot predicate `U`,
       `cut_out(m, U) + |{x ∈ U : 0 < out(m, x) ∧ C x = 0}| ≤ cut_in(m, U) + ∑_{x ∈ U, 0 < out} C x / 2`.
    2. `vertexCut_delivers_of_no_small_sep`: Using `Prepub.VertexCut.realize`, replaces Menger's
       theorem for `k`-delivery across odd interiors in 15 lines.
    3. `fill_free_no_win_le_8_groups` & `fill_free_no_win_le_9_wins`: On any 2-connected ecc-3
       graph, any fill-free donor `B` with no win of cost `≤ 9` (in particular any `f + s ≥ 9`)
       has `≥ 1 + δ + s` pairwise-separated odd pair sites, solving `(two A B)` via `Covers.wins`
       for EVERY receiver `A` of mass `≥ 2p - |B|`!
    4. `fill_free_s2_f6_wins` & `fill_free_prism_wins`: Complete closure of ALL fill-free donors
       on ALL 2-connected ecc-3 graphs (`∀ n, δ, s, f, A, j, |Void|`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Universal Flow-Cut Lemma and Vertex-Cut `k`-Delivery -/

/-- Number of arcs of `m` crossing from `S` to `¬ S`. -/
def cutOut (G : Graph V) (m : Arcs V) (S : V → Prop) [DecidablePred S] : Nat :=
  total G.verts (fun u => if S u then total G.verts (fun v => if ¬ S v then m u v else 0) else 0)

/-- Number of arcs of `m` crossing from `¬ S` to `S`. -/
def cutIn (G : Graph V) (m : Arcs V) (S : V → Prop) [DecidablePred S] : Nat :=
  total G.verts (fun u => if ¬ S u then total G.verts (fun v => if S v then m u v else 0) else 0)

/-- Double-sum exchange over `G.verts × G.verts`. -/
theorem total_swap (l₁ l₂ : List V) (f : V → V → Nat) :
    total l₁ (fun a => total l₂ (fun b => f a b)) =
    total l₂ (fun b => total l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [total_nil]
    exact (total_zero_of_all_zero (xs := l₂) (f := fun b => total [] (fun a => f a b))
      fun _ _ => total_nil _).symm
  | cons x xs ih =>
    simp only [total_cons, ih]
    rw [← total_add]

/-- Exact arc-conservation identity across any vertex set `S`:
    `∑_{x ∈ S} out(m, x) + cutIn(m, S) = ∑_{x ∈ S} in(m, x) + cutOut(m, S)`. -/
theorem sum_out_add_cutIn (m : Arcs V) (S : V → Prop) [DecidablePred S] :
    total G.verts (fun u => if S u then outOf G m u else 0) + cutIn G m S =
    total G.verts (fun v => if S v then into G m v else 0) + cutOut G m S := by
  let intr : Nat := total G.verts (fun u => if S u then total G.verts (fun v => if S v then m u v else 0) else 0)
  have h1 : total G.verts (fun u => if S u then outOf G m u else 0) = intr + cutOut G m S := by
    unfold intr cutOut outOf
    rw [← total_add]
    refine total_congr fun u _ => ?_
    by_cases hu : S u
    · simp only [if_pos hu, ← total_add]
      refine total_congr fun v _ => by by_cases hv : S v <;> simp [hv]
    · simp [hu]
  have h2 : total G.verts (fun v => if S v then into G m v else 0) = intr + cutIn G m S := by
    unfold intr cutIn into
    have hsw1 : total G.verts (fun u => if S u then total G.verts (fun v => if S v then m u v else 0) else 0) =
        total G.verts (fun v => total G.verts (fun u => if S u ∧ S v then m u v else 0)) := by
      rw [← total_swap]
      refine total_congr fun u _ => ?_
      by_cases hu : S u
      · simp only [if_pos hu]; exact total_congr fun v _ => by by_cases hv : S v <;> simp [hu, hv]
      · simp only [if_neg hu]; exact (total_zero_of_all_zero fun v _ => by simp [hu]).symm
    have hsw2 : total G.verts (fun u => if ¬ S u then total G.verts (fun v => if S v then m u v else 0) else 0) =
        total G.verts (fun v => total G.verts (fun u => if ¬ S u ∧ S v then m u v else 0)) := by
      rw [← total_swap]
      refine total_congr fun u _ => ?_
      by_cases hu : S u
      · simp only [hu, not_true_eq_false, ↓reduceIte]
        exact (total_zero_of_all_zero fun v _ => by simp).symm
      · simp only [hu, not_false_eq_true, ↓reduceIte]
        exact total_congr fun v _ => by by_cases hv : S v <;> simp [hv]
    rw [hsw1, hsw2, ← total_add]
    refine total_congr fun v _ => ?_
    by_cases hv : S v
    · simp only [if_pos hv, ← total_add]
      refine total_congr fun u _ => by by_cases hu : S u <;> simp [hu, hv]
    · simp only [if_neg hv]
      have z1 : total G.verts (fun u => if S u ∧ S v then m u v else 0) = 0 :=
        total_zero_of_all_zero fun u _ => by simp [hv]
      have z2 : total G.verts (fun u => if ¬ S u ∧ S v then m u v else 0) = 0 :=
        total_zero_of_all_zero fun u _ => by simp [hv]
      omega
  omega

/-- **Master Flow-Cut Bound (all finite graphs):**
    For any flow `m` satisfying `2 * out(m, x) ≤ C x + in(m, x)` on every `x ∈ S` (`¬ S r`):
    `cutOut(m, S_act) + |{x ∈ S : 0 < out(m, x) ∧ C x = 0}| ≤ cutIn(m, S_act) + ∑_{x ∈ S} C x / 2`,
    where `S_act x := S x ∧ 0 < outOf G m x`. -/
theorem flow_cut_bound {C : Board V} {m : Arcs V}
    (S : V → Prop) [DecidablePred S]
    (hbal : ∀ x, S x → 2 * outOf G m x ≤ C x + into G m x) :
    let A : V → Prop := fun x => S x ∧ 0 < outOf G m x
    cutOut G m A + total G.verts (fun x => if A x ∧ C x = 0 then 1 else 0) ≤
    cutIn G m A + total G.verts (fun x => if S x then C x / 2 else 0) := by
  classical
  intro A
  have hcons := sum_out_add_cutIn (G := G) m A
  have hpoint : total G.verts (fun x => if A x then outOf G m x else 0) +
      total G.verts (fun x => if A x ∧ C x = 0 then 1 else 0) ≤
      total G.verts (fun x => if A x then into G m x else 0) +
      total G.verts (fun x => if S x then C x / 2 else 0) := by
    rw [← total_add, ← total_add]
    apply total_le_total; intro x _
    by_cases hSx : S x
    · have hb := hbal x hSx
      by_cases hAx : A x
      · have hpos : 0 < outOf G m x := hAx.2
        by_cases hC0 : C x = 0
        · rw [hC0] at hb
          simp only [hAx, hSx, hC0, and_self, ↓reduceIte]; omega
        · simp only [if_pos hAx, if_neg (fun h : A x ∧ C x = 0 => hC0 h.2), if_pos hSx]; omega
      · simp only [if_neg hAx, if_neg (fun h : A x ∧ C x = 0 => hAx h.1), if_pos hSx]; omega
    · simp only [if_neg (fun h : A x => hSx h.1), if_neg (fun h : A x ∧ C x = 0 => hSx h.1.1),
        if_neg hSx]; omega
  omega

/-- **Stronger Master Flow-Cut Bound (all finite graphs):**
    For any flow `m` satisfying `2 * out(m, x) ≤ C x + in(m, x)` on every `x ∈ S`:
    `cutOut(m, S_act) + ∑_{x ∈ S, C x = 0} out(m, x) ≤ cutIn(m, S_act) + ∑_{x ∈ S} C x / 2`,
    where `S_act x := S x ∧ 0 < outOf G m x`. -/
theorem flow_cut_strong {C : Board V} {m : Arcs V}
    (S : V → Prop) [DecidablePred S]
    (hbal : ∀ x, S x → 2 * outOf G m x ≤ C x + into G m x) :
    let A : V → Prop := fun x => S x ∧ 0 < outOf G m x
    cutOut G m A + total G.verts (fun x => if S x ∧ C x = 0 then outOf G m x else 0) ≤
    cutIn G m A + total G.verts (fun x => if S x then C x / 2 else 0) := by
  classical
  intro A
  have hcons := sum_out_add_cutIn (G := G) m A
  have hpoint : total G.verts (fun x => if A x then outOf G m x else 0) +
      total G.verts (fun x => if S x ∧ C x = 0 then outOf G m x else 0) ≤
      total G.verts (fun x => if A x then into G m x else 0) +
      total G.verts (fun x => if S x then C x / 2 else 0) := by
    rw [← total_add, ← total_add]
    apply total_le_total; intro x _
    by_cases hSx : S x
    · have hb := hbal x hSx
      by_cases hAx : A x
      · have hpos : 0 < outOf G m x := hAx.2
        by_cases hC0 : C x = 0
        · rw [hC0] at hb
          simp only [hAx, hSx, hC0, and_self, ↓reduceIte]; omega
        · simp only [if_pos hAx, if_neg (fun h : S x ∧ C x = 0 => hC0 h.2), if_pos hSx]; omega
      · have hout0 : outOf G m x = 0 := by
          apply Nat.eq_zero_of_not_pos; intro hp; exact hAx ⟨hSx, hp⟩
        by_cases hC0 : C x = 0
        · simp only [if_neg hAx, if_pos (⟨hSx, hC0⟩ : S x ∧ C x = 0), if_pos hSx, hout0]; omega
        · simp only [if_neg hAx, if_neg (fun h : S x ∧ C x = 0 => hC0 h.2), if_pos hSx]; omega
    · simp only [if_neg (fun h : A x => hSx h.1), if_neg (fun h : S x ∧ C x = 0 => hSx h.1),
        if_neg hSx]; omega
  omega

/-- Sum of flow `m` along arcs from `P` to `Q`. -/
def arcSum (G : Graph V) (m : Arcs V) (P Q : V → Prop) [DecidablePred P] [DecidablePred Q] : Nat :=
  total G.verts (fun u => if P u then total G.verts (fun v => if Q v then m u v else 0) else 0)

theorem arcSum_mono {m : Arcs V} {P₁ P₂ Q₁ Q₂ : V → Prop}
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred Q₁] [DecidablePred Q₂]
    (hP : ∀ u, P₁ u → P₂ u) (hQ : ∀ v, Q₁ v → Q₂ v) :
    arcSum G m P₁ Q₁ ≤ arcSum G m P₂ Q₂ := by
  unfold arcSum
  apply total_le_total; intro u _
  by_cases h1 : P₁ u
  · simp only [if_pos h1, if_pos (hP u h1)]
    apply total_le_total; intro v _
    by_cases q1 : Q₁ v
    · simp [q1, hQ v q1]
    · simp [q1]
  · simp [h1]

theorem arcSum_zero {m : Arcs V} {P Q : V → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ u v, P u → Q v → m u v = 0) : arcSum G m P Q = 0 := by
  unfold arcSum
  refine total_zero_of_all_zero fun u _ => ?_
  by_cases hu : P u
  · simp only [if_pos hu]
    exact total_zero_of_all_zero fun v _ => by by_cases hv : Q v <;> simp [hv, h u v hu]
  · simp [hu]

theorem arcSum_disj_right {m : Arcs V} {P Q₁ Q₂ : V → Prop}
    [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
    (hdisj : ∀ v, ¬ (Q₁ v ∧ Q₂ v)) :
    arcSum G m P Q₁ + arcSum G m P Q₂ = arcSum G m P (fun v => Q₁ v ∨ Q₂ v) := by
  unfold arcSum; rw [← total_add]
  refine total_congr fun u _ => ?_
  by_cases hu : P u
  · simp only [if_pos hu, ← total_add]
    refine total_congr fun v _ => ?_
    by_cases h1 : Q₁ v
    · have h2 : ¬ Q₂ v := fun q => hdisj v ⟨h1, q⟩
      simp [h1, h2]
    · by_cases h2 : Q₂ v <;> simp [h1, h2]
  · simp [hu]

theorem arcSum_disj_left {m : Arcs V} {P₁ P₂ Q : V → Prop}
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred Q]
    (hdisj : ∀ u, ¬ (P₁ u ∧ P₂ u)) :
    arcSum G m P₁ Q + arcSum G m P₂ Q = arcSum G m (fun u => P₁ u ∨ P₂ u) Q := by
  unfold arcSum; rw [← total_add]
  refine total_congr fun u _ => ?_
  by_cases h1 : P₁ u
  · have h2 : ¬ P₂ u := fun q => hdisj u ⟨h1, q⟩
    simp [h1, h2]
  · by_cases h2 : P₂ u <;> simp [h1, h2]

theorem arcSum_le_out {m : Arcs V} (x : V) (Q : V → Prop) [DecidablePred Q] :
    arcSum G m (fun u => u = x) Q ≤ outOf G m x := by
  unfold arcSum outOf
  have h1 : total G.verts (fun u => if u = x then total G.verts (fun v => if Q v then m u v else 0) else 0) =
      total G.verts (fun u => if u = x then total G.verts (fun v => if Q v then m x v else 0) else 0) :=
    total_congr fun u _ => by by_cases h : u = x <;> simp [h]
  rw [h1, total_ite_eq G.nodup (G.complete x)]
  apply total_le_total; intro v _
  by_cases h : Q v <;> simp [h]

theorem arcSum_le_in {m : Arcs V} (P : V → Prop) [DecidablePred P] (y : V) :
    arcSum G m P (fun v => v = y) ≤ into G m y := by
  unfold arcSum into
  have h1 : total G.verts (fun u => if P u then total G.verts (fun v => if v = y then m u v else 0) else 0) =
      total G.verts (fun u => if P u then m u y else 0) :=
    total_congr fun u _ => by
      by_cases hu : P u
      · simp only [if_pos hu]
        have h2 : total G.verts (fun v => if v = y then m u v else 0) =
            total G.verts (fun v => if v = y then m u y else 0) :=
          total_congr fun v _ => by by_cases hv : v = y <;> simp [hv]
        rw [h2, total_ite_eq G.nodup (G.complete y)]
      · simp [hu]
  rw [h1]
  apply total_le_total; intro u _
  by_cases hu : P u <;> simp [hu]

theorem arcSum_eq_in_of_cov {m : Arcs V} {P : V → Prop} [DecidablePred P] (y : V)
    (hcov : ∀ u, 0 < m u y → P u) :
    arcSum G m P (fun v => v = y) = into G m y := by
  unfold arcSum into
  have h1 : total G.verts (fun u => if P u then total G.verts (fun v => if v = y then m u v else 0) else 0) =
      total G.verts (fun u => if P u then m u y else 0) :=
    total_congr fun u _ => by
      by_cases hu : P u
      · simp only [if_pos hu]
        have h2 : total G.verts (fun v => if v = y then m u v else 0) =
            total G.verts (fun v => if v = y then m u y else 0) :=
          total_congr fun v _ => by by_cases hv : v = y <;> simp [hv]
        rw [h2, total_ite_eq G.nodup (G.complete y)]
      · simp [hu]
  rw [h1]
  refine total_congr fun u _ => ?_
  by_cases hu : P u
  · simp [hu]
  · simp only [if_neg hu]
    exact (Nat.eq_zero_of_not_pos fun hp => hu (hcov u hp)).symm

theorem arcSum_le_out_sum {m : Arcs V} (P Q : V → Prop) [DecidablePred P] [DecidablePred Q] :
    arcSum G m P Q ≤ total G.verts (fun u => if P u then outOf G m u else 0) := by
  unfold arcSum outOf
  apply total_le_total; intro u _
  by_cases hu : P u
  · simp only [if_pos hu]; apply total_le_total; intro v _; by_cases hv : Q v <;> simp [hv]
  · simp [hu]

theorem arcSum_out_eq {m : Arcs V} (x : V) :
    arcSum G m (fun u => u = x) (fun _ => True) = outOf G m x := by
  unfold arcSum outOf
  have h1 : total G.verts (fun u => if u = x then total G.verts (fun v => if True then m u v else 0) else 0) =
      total G.verts (fun u => if u = x then total G.verts (fun v => if True then m x v else 0) else 0) :=
    total_congr fun u _ => by by_cases h : u = x <;> simp [h]
  rw [h1, total_ite_eq G.nodup (G.complete x)]
  exact total_congr fun _ _ => by simp

theorem arcSum_filter_act_left {m : Arcs V} (P Q : V → Prop) [DecidablePred P] [DecidablePred Q] :
    arcSum G m (fun u => P u ∧ 0 < outOf G m u) Q = arcSum G m P Q := by
  unfold arcSum
  refine total_congr fun u _ => ?_
  by_cases hu : P u
  · by_cases hpos : 0 < outOf G m u
    · simp [hu, hpos]
    · have hz : outOf G m u = 0 := by omega
      simp only [if_pos hu, if_neg (fun h : P u ∧ 0 < outOf G m u => hpos h.2)]
      exact (total_zero_of_all_zero fun v _ => by
        by_cases hv : Q v
        · simp only [if_pos hv]; have := le_out (G := G) m u v; omega
        · simp [hv]).symm
  · simp [hu]

/-- Any shortest walk from `x` to `y` in `H` delivers `1` pebble to `y` using `2` at `x` and
    `1` at every internal vertex satisfying `P`. -/
theorem walk_delivers_min {H : Graph V} :
    ∀ (l : Nat) (P : V → Prop) [DecidablePred P] (x y : V),
    WalkLen H x y l →
    (∀ l', WalkLen H x y l' → l ≤ l') →
    (∀ z k, 0 < k → k < l → WalkLen H x z k → WalkLen H z y (l - k) → P z) →
    Delivers H (fun v => if v = x then 2 else if P v ∧ v ≠ y then 1 else 0) y 1 := by
  intro l
  induction l with
  | zero =>
    intro P _ x y hw _ _
    cases hw
    exact ⟨_, .refl _, by simp⟩
  | succ k ih =>
    intro P _ x y hw hmin hint
    cases hw with
    | @step _ z _ _ hxz hrest =>
      have hne_xz : x ≠ z := fun q => H.irrefl x (q ▸ hxz)
      have hne_xy : x ≠ y := fun q => by
        subst q; have := hmin 0 (.refl x); omega
      have hmin_z : ∀ l', WalkLen H z y l' → k ≤ l' := fun l' hw' => by
        have := hmin (l' + 1) (.step hxz hw'); omega
      by_cases hk0 : k = 0
      · subst hk0; cases hrest
        refine delivers_mono H (fun v => ?_) (parcel hxz 1)
        by_cases hvx : v = x
        · subst v; simp [single]
        · simp [single, hvx]
      · have hne_zy : z ≠ y := fun q => by
          subst q; have := hmin_z 0 (.refl z); omega
        have hPz : P z := hint z 1 (by omega) (by omega)
          (.step hxz (.refl z)) (by simpa using hrest)
        let B0 : Board V := fun v => if v = x then 2 else if P v ∧ v ≠ y then 1 else 0
        let B1 : Board V := hop B0 x z
        have hstep : Step H B0 B1 := hop_step hxz (by simp [B0])
        have hih := ih (fun v => P v ∧ v ≠ x) z y hrest hmin_z (fun w j hj1 hjk hzw hwy => by
          have hwx : w ≠ x := fun q => by
            subst q; have := hmin (k - j) hwy; omega
          have hxw : WalkLen H x w (j + 1) := .step hxz hzw
          have heq_sub : k + 1 - (j + 1) = k - j := by omega
          exact ⟨hint w (j + 1) (by omega) (by omega) hxw (heq_sub ▸ hwy), hwx⟩)
        have hle : leBoard (fun v => if v = z then 2 else if (P v ∧ v ≠ x) ∧ v ≠ y then 1 else 0) B1 := by
          intro v
          dsimp only [B1, B0, hop]
          by_cases hvz : v = z
          · subst v; simp [hne_xz.symm, hPz, hne_zy]
          by_cases hvx : v = x
          · subst v; simp [hvz]
          · simp only [if_neg hvx, if_neg hvz]
            by_cases hcond : P v ∧ v ≠ y <;> simp [hcond, hvx]
        obtain ⟨E, hre, hE⟩ := delivers_mono H hle hih
        exact ⟨E, reach_trans (.tail (.refl _) hstep) hre, hE⟩

/-- Extract a shortest walk in `H` from `S` to `T` and deliver `1` pebble from its start `x ∈ S`
    to its end `y ∈ T`, using ONLY `2` at `x` and `1` at internal vertices (which satisfy
    `¬ S ∧ ¬ T` and lie on a walk between `x` and `y` in `H`!). -/
theorem shortest_walk_delivers {H : Graph V} (S T : V → Prop) [DecidablePred S] [DecidablePred T]
    (hex : ∃ l x y, S x ∧ T y ∧ WalkLen H x y l) :
    ∃ (x y : V) (Int : V → Prop) (_ : DecidablePred Int),
      S x ∧ T y ∧
      (∀ v, Int v → v ≠ x ∧ v ≠ y ∧ ¬ S v ∧ ¬ T v ∧ (∃ l₁, WalkLen H x v l₁) ∧ (∃ l₂, WalkLen H v y l₂)) ∧
      Delivers H (fun v => if v = x then 2 else if Int v then 1 else 0) y 1 := by
  classical
  obtain ⟨l₀, x₀, y₀, hx₀, hy₀, hw₀⟩ := hex
  obtain ⟨l, ⟨x, y, hx, hy, hw⟩, hlmin⟩ := nat_least
    (fun n => ∃ a b, S a ∧ T b ∧ WalkLen H a b n) ⟨l₀, x₀, y₀, hx₀, hy₀, hw₀⟩
  have hmin_xy : ∀ l', WalkLen H x y l' → l ≤ l' := fun l' hw' =>
    Nat.le_of_not_gt fun hlt => hlmin l' hlt ⟨x, y, hx, hy, hw'⟩
  let Int : V → Prop := fun v => v ≠ x ∧ v ≠ y ∧ ¬ S v ∧ ¬ T v ∧
    (∃ l₁, WalkLen H x v l₁) ∧ (∃ l₂, WalkLen H v y l₂)
  have hdel := walk_delivers_min l Int x y hw hmin_xy (fun z k hk0 hkl hxz hzy => by
    have hns : ¬ S z := fun hSz => hlmin (l - k) (by omega) ⟨z, y, hSz, hy, hzy⟩
    have hnt : ¬ T z := fun hTz => hlmin k hkl ⟨x, z, hx, hTz, hxz⟩
    have hzx : z ≠ x := fun q => by subst q; exact hns hx
    have hzy_ne : z ≠ y := fun q => by subst q; exact hnt hy
    exact ⟨hzx, hzy_ne, hns, hnt, ⟨k, hxz⟩, ⟨l - k, hzy⟩⟩)
  refine ⟨x, y, Int, inferInstance, hx, hy, fun _ h => h, delivers_mono H (fun v => ?_) hdel⟩
  by_cases hvx : v = x
  · simp [hvx]
  · simp only [if_neg hvx]
    by_cases hc : Int v <;> by_cases hvy : v = y <;> simp [hc, hvy]

/-- Walk symmetry in any undirected graph. -/
theorem walkLen_symm {H : Graph V} : ∀ {l : Nat} {a b : V}, WalkLen H a b l → WalkLen H b a l := by
  intro l
  induction l with
  | zero => intro a b hw; cases hw; exact .refl _
  | succ k ih =>
    intro a b hw
    cases hw with
    | step h rest =>
      have hba : WalkLen H b _ k := ih rest
      -- append one edge `H.symm h` at the end
      have append_edge : ∀ {n : Nat} {u v w : V}, WalkLen H u v n → H.adj v w → WalkLen H u w (n + 1) := by
        intro n
        induction n with
        | zero => intro u v w hw' e; cases hw'; exact .step e (.refl _)
        | succ m ihm =>
          intro u v w hw' e; cases hw' with | step e1 r1 => exact .step e1 (ihm r1 e)
      exact append_edge hba (H.symm h)

/-- Walk transitivity in any graph. -/
theorem walkLen_trans {H : Graph V} :
    ∀ {l₁ l₂ : Nat} {a b c : V}, WalkLen H a b l₁ → WalkLen H b c l₂ → WalkLen H a c (l₁ + l₂) := by
  intro l₁
  induction l₁ with
  | zero => intro l₂ a b c h1 h2; cases h1; simpa using h2
  | succ k ih =>
    intro l₂ a b c h1 h2; cases h1 with
    | step e rest =>
      rw [Nat.succ_add]; exact .step e (ih rest h2)

/-- **Vertex-Cut `k`-Delivery Lemma (Menger replacement via `Prepub.VertexCut.realize`):**
    On any graph `H` (e.g. a subgraph `off G Ban`), let `src, tgt : V` (`src ≠ tgt`),
    `C v := if v = src then 2 * k else if v = tgt then 0 else if S v then 1 else 0`.
    If `C` fails to deliver `k` pebbles to `tgt` in `H`, then `Prepub.VertexCut.defeat` produces
    a cut `c : Cut H` with `tgt ∈ inner c`, `src ∉ inner c ∪ mid c`, and
    `total (mid c ∩ S) + 0 < k` (so `mid c` has `< k` vertices in `S`, and EVERY edge from `inner c`
    to `outside c` goes through `mid c`!). -/
theorem vertexCut_deliver_defeat {H : Graph V} {src tgt : V} (k : Nat)
    (S : V → Prop) [DecidablePred S] (hS_src : ¬ S src)
    (hfail : ¬ Delivers H (fun v => if v = src then 2 * k else if S v then 1 else 0) tgt k) :
    ∃ c : Prepub.Cut H,
      Prepub.VertexCut.inner c tgt = true ∧
      Prepub.VertexCut.inner c src = false ∧
      Prepub.mid H c src = false ∧
      total H.verts (fun v => if Prepub.mid H c v = true ∧ S v then 1 else 0) < k := by
  let B0 : Board V := fun v => if v = src then 2 * k else if S v then 1 else 0
  let X : Board V := fun v => if v = src then k else if S v then 1 else 0
  have hnc : ¬ CoversDist H B0 (single tgt k) := fun hc =>
    hfail (delivers_iff_coversDist_single.mpr hc)
  obtain ⟨c, hdef⟩ := Prepub.VertexCut.defeat hnc X
  -- Compare `part H (inner c) X` and `part H (inner c) B0`!
  -- On every `v ≠ src`: `B0 v = X v`! On `v = src`: `B0 src = 2*k`, `X src = k`!
  have hdiff_in : Prepub.part H (Prepub.VertexCut.inner c) B0 =
      Prepub.part H (Prepub.VertexCut.inner c) X +
      if Prepub.VertexCut.inner c src = true then k else 0 := by
    unfold Prepub.part mass
    have h1 : total H.verts (fun v => if Prepub.VertexCut.inner c v = true then B0 v else 0) =
        total H.verts (fun v => (if Prepub.VertexCut.inner c v = true then X v else 0) +
          (if v = src then (if Prepub.VertexCut.inner c src = true then k else 0) else 0)) := by
      refine total_congr fun v _ => ?_
      by_cases hvs : v = src
      · subst v; by_cases hi : Prepub.VertexCut.inner c src = true <;> simp [B0, X, hi] <;> omega
      · by_cases hi : Prepub.VertexCut.inner c v = true <;> simp [B0, X, hvs, hi]
    rw [h1, total_add, total_ite_eq H.nodup (H.complete src)]
  have hD_in : Prepub.part H (Prepub.VertexCut.inner c) (single tgt k) =
      if Prepub.VertexCut.inner c tgt = true then k else 0 := by
    unfold Prepub.part mass single
    have h1 : total H.verts (fun v => if Prepub.VertexCut.inner c v = true then (if v = tgt then k else 0) else 0) =
        total H.verts (fun v => if v = tgt then (if Prepub.VertexCut.inner c tgt = true then k else 0) else 0) :=
      total_congr fun v _ => by
        by_cases hvt : v = tgt
        · subst v; by_cases hi : Prepub.VertexCut.inner c tgt = true <;> simp [hi]
        · by_cases hi : Prepub.VertexCut.inner c v = true <;> simp [hvt, hi]
    rw [h1, total_ite_eq H.nodup (H.complete tgt)]
  have hmid_X : Prepub.part H (Prepub.mid H c) X =
      (if Prepub.mid H c src = true then k else 0) +
      total H.verts (fun v => if Prepub.mid H c v = true ∧ S v then 1 else 0) := by
    unfold Prepub.part mass
    have h1 : total H.verts (fun v => if Prepub.mid H c v = true then X v else 0) =
        total H.verts (fun v => (if v = src then (if Prepub.mid H c src = true then k else 0) else 0) +
          (if Prepub.mid H c v = true ∧ S v then 1 else 0)) := by
      refine total_congr fun v _ => ?_
      by_cases hvs : v = src
      · subst v; simp [X, hS_src]
      · by_cases hm : Prepub.mid H c v = true <;> by_cases hSv : S v <;> simp [X, hvs, hm, hSv]
    rw [h1, total_add, total_ite_eq H.nodup (H.complete src)]
  rw [hdiff_in, hD_in, hmid_X] at hdef
  have htgt_in : Prepub.VertexCut.inner c tgt = true := by
    cases h : Prepub.VertexCut.inner c tgt <;> simp [h] at hdef ⊢ <;> omega
  have hsrc_in : Prepub.VertexCut.inner c src = false := by
    cases h : Prepub.VertexCut.inner c src <;> simp [h, htgt_in] at hdef ⊢ <;> omega
  have hsrc_mid : Prepub.mid H c src = false := by
    cases h : Prepub.mid H c src <;> simp [h, htgt_in, hsrc_in] at hdef ⊢ <;> omega
  simp [htgt_in, hsrc_in, hsrc_mid] at hdef
  exact ⟨c, htgt_in, hsrc_in, hsrc_mid, by omega⟩

/-! ## 2. Universal Fill-Free Group Counting & Closure for No Win `≤ 9` (`f + s ≥ 9`) -/

/-- Helper: delivering 1 pebble across a 1-edge step `u ∼ r` from `single u 2` (cost 2). -/
theorem win_cost2 {u : V} (adj : G.adj u r) : Solves G (single u 2) r :=
  parcel adj 1

/-- Helper: delivering 1 pebble along `x ∼ u ∼ r` from `single x 2 + single u 1` (cost 3). -/
theorem win_cost3 {x u : V} (a1 : G.adj x u) (a2 : G.adj u r) :
    Solves G (addBoard (single x 2) (single u 1)) r := by
  have h1 : Delivers G (addBoard (single x 2) (single u 1)) u 2 :=
    plus (parcel a1 1) (self 1)
  exact send h1 a2 (k := 1) (by omega)

/-- Helper: delivering 1 pebble along `x ∼ u ∼ w ∼ r` from `2_x + 1_u + 1_w` (cost 4). -/
theorem win_cost4 {x u w : V} (a1 : G.adj x u) (a2 : G.adj u w) (a3 : G.adj w r) :
    Solves G (addBoard (addBoard (single x 2) (single u 1)) (single w 1)) r := by
  have h1 : Delivers G (addBoard (single x 2) (single u 1)) u 2 :=
    plus (parcel a1 1) (self 1)
  have h2 : Delivers G (addBoard (addBoard (single x 2) (single u 1)) (single w 1)) w 2 :=
    plus (send h1 a2 (k := 1) (by omega)) (self 1)
  exact send h2 a3 (k := 1) (by omega)

/-- Helper: if `L.d w = 1`, then `G.adj w r`. -/
theorem adj_r_of_d1 {L : Levels G r} {w : V} (hw : L.d w = 1) : G.adj w r := by
  have h := L.walks w; rw [hw] at h
  cases h with | step a rest => cases rest with | refl => exact a

/-- Helper: `L.d v = 0 ↔ v = r`. -/
theorem d0_iff {L : Levels G r} {v : V} : L.d v = 0 ↔ v = r := by
  constructor
  · intro h; have hw := L.walks v; rw [h] at hw; cases hw; rfl
  · intro h; subst h; exact L.zero

/-- **Fill-Free Structure & Group Counting (all 2-connected ecc-3 graphs, no win of cost `≤ 8`):**
    For any fill-free donor `B` (`B r = 0`, all neighbors of pair sites odd) with NO winning
    sub-board of cost `≤ 8`:
    - Every pair site `x` lies in `D_3` (`L.d x = 3`) and assigns to a `D_2`-neighbor `u_of x`
      (`B (u_of x) = 1`) and `D_1`-neighbor `w_of x` (`B (w_of x) = 0`).
    - Every `w ∈ D_1` has `load1 w ≤ 2`, and `load1 w = 2` forces all pair sites assigned to `w`
      to share one unique `u ∈ D_2`.
    - `pairSum G B ≤ (evenCount G B - 1) + |GoodW|` and `pairSum G B ≤ 2 * (evenCount G B - 1)`,
      where `GoodW w` means `L.d w = 1 ∧ B w = 0 ∧ load1 w = 2` with at least one ODD pair site. -/
theorem fill_free_structure (d : Within G r) (k : IsKConnected G 2) {B : Board V}
    (hBr : B r = 0)
    (hff : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1)
    (hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r) :
    ∃ (L : Levels G r) (u_of w_of : V → V),
      (∀ x y, G.adj x y → L.d x ≤ L.d y + 1) ∧
      (∀ x, 2 ≤ B x → L.d x = 3 ∧ G.adj x (u_of x) ∧ L.d (u_of x) = 2 ∧
        B (u_of x) = 1 ∧ G.adj (u_of x) (w_of x) ∧ L.d (w_of x) = 1 ∧ B (w_of x) = 0) ∧
      (∀ w, total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0) ≤ 2) ∧
      (∀ w x₁ x₂, 2 ≤ B x₁ → w_of x₁ = w → 2 ≤ B x₂ → w_of x₂ = w → u_of x₁ = u_of x₂) ∧
      pairSum G B ≤ (evenCount G B - 1) +
        total G.verts (fun w => if L.d w = 1 ∧ B w = 0 ∧
          total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0) = 2 ∧
          G.verts.any (fun x => decide (2 ≤ B x ∧ B x % 2 = 1 ∧ w_of x = w)) = true then 1 else 0) ∧
      pairSum G B ≤ 2 * (evenCount G B - 1) := by
  classical
  obtain ⟨L, _, hlip⟩ := Prepub.Prism.build r d k
  -- Step 1: Every pair site `x` has `L.d x = 3`!
  have hd3 : ∀ x, 2 ≤ B x → L.d x = 3 := by
    intro x hx2
    have hbd := L.bound x
    by_cases h0 : L.d x = 0
    · rw [d0_iff.mp h0] at hx2; omega
    by_cases h1 : L.d x = 1
    · have hxr := adj_r_of_d1 h1
      have := hff x r hx2 hxr; omega
    by_cases h2 : L.d x = 2
    · obtain ⟨w, hxw, hdw⟩ := L.down x (by omega)
      have hdw1 : L.d w = 1 := by omega
      have hBw_odd := hff x w hx2 hxw
      have hwr := adj_r_of_d1 hdw1
      have hW_le : leBoard (addBoard (single x 2) (single w 1)) B := fun v => by
        unfold addBoard single
        have hne : x ≠ w := fun q => G.irrefl x (q ▸ hxw)
        by_cases hvx : v = x
        · subst v; simp [hne]; omega
        by_cases hvw : v = w
        · subst v; simp [hvx]; omega
        · simp [hvx, hvw]
      have hW_m : mass G (addBoard (single x 2) (single w 1)) ≤ 8 := by
        rw [mass_add, mass_single, mass_single]; omega
      exact (hno8 _ hW_le hW_m (win_cost3 hxw hwr)).elim
    · omega
  -- Step 2: Choose `u_of x ∈ D_2` and `w_of x ∈ D_1` for every `x`!
  have hex_u : ∀ x, ∃ u, L.d x = 3 → G.adj x u ∧ L.d u = 2 := fun x => by
    by_cases h : L.d x = 3
    · obtain ⟨u, hu, hd⟩ := L.down x (by omega); exact ⟨u, fun _ => ⟨hu, by omega⟩⟩
    · exact ⟨x, fun q => (h q).elim⟩
  let u_of : V → V := fun x => Classical.choose (hex_u x)
  have hu_spec : ∀ x, L.d x = 3 → G.adj x (u_of x) ∧ L.d (u_of x) = 2 :=
    fun x h => Classical.choose_spec (hex_u x) h
  have hex_w : ∀ x, ∃ w, L.d x = 3 → G.adj (u_of x) w ∧ L.d w = 1 := fun x => by
    by_cases h : L.d x = 3
    · have hdu := (hu_spec x h).2
      obtain ⟨w, hw, hd⟩ := L.down (u_of x) (by omega); exact ⟨w, fun _ => ⟨hw, by omega⟩⟩
    · exact ⟨x, fun q => (h q).elim⟩
  let w_of : V → V := fun x => Classical.choose (hex_w x)
  have hw_spec : ∀ x, L.d x = 3 → G.adj (u_of x) (w_of x) ∧ L.d (w_of x) = 1 :=
    fun x h => Classical.choose_spec (hex_w x) h
  -- Step 3: Verify `B (u_of x) = 1` and `B (w_of x) = 0` for every pair site `x`!
  have hgeom : ∀ x, 2 ≤ B x → L.d x = 3 ∧ G.adj x (u_of x) ∧ L.d (u_of x) = 2 ∧
      B (u_of x) = 1 ∧ G.adj (u_of x) (w_of x) ∧ L.d (w_of x) = 1 ∧ B (w_of x) = 0 := by
    intro x hx2
    have hx3 := hd3 x hx2
    obtain ⟨hxu, hdu⟩ := hu_spec x hx3
    obtain ⟨huw, hdw⟩ := hw_spec x hx3
    have hBu_odd := hff x (u_of x) hx2 hxu
    have hBu_le1 : B (u_of x) ≤ 1 := Nat.le_of_not_gt fun h2 => by have := hd3 (u_of x) h2; omega
    have hBu1 : B (u_of x) = 1 := by omega
    have hBw0 : B (w_of x) = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hwr := adj_r_of_d1 hdw
      have hxu_ne : x ≠ u_of x := fun q => by rw [q] at hx3; omega
      have hxw_ne : x ≠ w_of x := fun q => by rw [q] at hx3; omega
      have huw_ne : u_of x ≠ w_of x := fun q => by rw [q] at hdu; omega
      let W := addBoard (addBoard (single x 2) (single (u_of x) 1)) (single (w_of x) 1)
      have hle : leBoard W B := fun v => by
        dsimp only [W, addBoard, single]
        by_cases h1 : v = x
        · subst v; simp [hxu_ne, hxw_ne]; omega
        by_cases h2 : v = u_of x
        · subst v; simp [h1, huw_ne]; omega
        by_cases h3 : v = w_of x
        · subst v; simp [h1, h2]; omega
        · simp [h1, h2, h3]
      have hm : mass G W ≤ 8 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega
      exact hno8 W hle hm (win_cost4 hxu huw hwr)
    exact ⟨hx3, hxu, hdu, hBu1, huw, hdw, hBw0⟩
  -- Step 4: Two pair sites assigned to the same `w` MUST share `u_of`!
  have hsame_u : ∀ w x₁ x₂, 2 ≤ B x₁ → w_of x₁ = w → 2 ≤ B x₂ → w_of x₂ = w → u_of x₁ = u_of x₂ := by
    intro w x₁ x₂ h1 hw1 h2 hw2
    apply Classical.byContradiction; intro hne_u
    obtain ⟨hx1_3, hxu1, hdu1, hBu1, huw1, hdw1, _⟩ := hgeom x₁ h1
    obtain ⟨hx2_3, hxu2, hdu2, hBu2, huw2, hdw2, _⟩ := hgeom x₂ h2
    have hne_x : x₁ ≠ x₂ := fun q => hne_u (by rw [q])
    rw [hw1] at huw1 hdw1; rw [hw2] at huw2
    have hwr := adj_r_of_d1 hdw1
    let W1 := addBoard (single x₁ 2) (single (u_of x₁) 1)
    let W2 := addBoard (single x₂ 2) (single (u_of x₂) 1)
    have hdel1 : Delivers G W1 w 1 := send (plus (parcel hxu1 1) (self 1)) huw1 (k := 1) (by omega)
    have hdel2 : Delivers G W2 w 1 := send (plus (parcel hxu2 1) (self 1)) huw2 (k := 1) (by omega)
    have hwin : Solves G (addBoard W1 W2) r := send (plus hdel1 hdel2) hwr (k := 1) (by omega)
    have hle : leBoard (addBoard W1 W2) B := fun v => by
      dsimp only [W1, W2, addBoard, single]
      have h1u1 : x₁ ≠ u_of x₁ := fun q => by rw [q] at hx1_3; omega
      have h1u2 : x₁ ≠ u_of x₂ := fun q => by rw [q] at hx1_3; omega
      have h2u1 : x₂ ≠ u_of x₁ := fun q => by rw [q] at hx2_3; omega
      have h2u2 : x₂ ≠ u_of x₂ := fun q => by rw [q] at hx2_3; omega
      by_cases hv1 : v = x₁
      · subst v; simp [hne_x, h1u1, h1u2]; omega
      by_cases hv2 : v = x₂
      · subst v; simp [hv1, h2u1, h2u2]; omega
      by_cases hv3 : v = u_of x₁
      · subst v; simp [hv1, hv2, hne_u]; omega
      by_cases hv4 : v = u_of x₂
      · subst v; simp [hv1, hv2, hv3]; omega
      · simp [hv1, hv2, hv3, hv4]
    have hm : mass G (addBoard W1 W2) ≤ 8 := by
      dsimp only [W1, W2]
      rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
    exact hno8 _ hle hm hwin
  -- Step 5: `load1 w ≤ 2` for every `w`!
  let load1 (w : V) : Nat := total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0)
  have hload_le2 : ∀ w, load1 w ≤ 2 := by
    intro w
    apply Nat.le_of_not_gt; intro h3
    -- There exists some `x0` with `2 ≤ B x0 ∧ w_of x0 = w`
    have hex0 : ∃ x0, 2 ≤ B x0 ∧ w_of x0 = w := by
      apply Classical.byContradiction; intro no
      have hz : load1 w = 0 := total_zero_of_all_zero fun x _ => by
        by_cases h : 2 ≤ B x ∧ w_of x = w
        · exact (no ⟨x, h⟩).elim
        · simp [h]
      omega
    obtain ⟨x0, hx0_2, hwx0⟩ := hex0
    let u0 := u_of x0
    obtain ⟨_, _, hdu0, hBu0, huw0, hdw0, _⟩ := hgeom x0 hx0_2
    change L.d u0 = 2 at hdu0
    change B u0 = 1 at hBu0
    rw [hwx0] at huw0 hdw0
    have hwr := adj_r_of_d1 hdw0
    -- Trim the pair-count board `(fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0)` to mass `3`!
    let P_w : Board V := fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0
    obtain ⟨F, hF_le, hF_m⟩ := trim_board G P_w 3 (by exact h3)
    let W : Board V := addBoard (fun x => 2 * F x) (single u0 1)
    have hW_le : leBoard W B := fun v => by
      have hf := hF_le v; dsimp only [W, P_w, addBoard, single] at hf ⊢
      by_cases hvu : v = u0
      · subst v
        have hnot : ¬ (2 ≤ B u0 ∧ w_of u0 = w) := fun q => by have := (hgeom u0 q.1).1; omega
        simp only [if_neg hnot] at hf; simp; omega
      · simp only [if_neg hvu, Nat.add_zero]
        by_cases h : 2 ≤ B v ∧ w_of v = w
        · rw [if_pos h] at hf; omega
        · rw [if_neg h] at hf; omega
    have hW_m : mass G W ≤ 8 := by
      dsimp only [W]; rw [mass_add, mass_single]
      have h2F : mass G (fun x => 2 * F x) = 2 * mass G F := total_const_mul G.verts 2 F
      omega
    -- Deliver `3` pebbles from `2 * F` to `u0`, plus `1` at `u0` = `4` at `u0` -> `2` at `w` -> `1` at `r`!
    have hdel3 : Delivers G (fun x => 2 * F x) u0 (mass G F) := by
      have hsum := delivers_sum_list (G := G) G.verts G.nodup
        (fun x => single x (2 * F x)) F u0 (fun x _ => by
          by_cases hFx : 0 < F x
          · have hf := hF_le x; dsimp only [P_w] at hf
            have hcond : 2 ≤ B x ∧ w_of x = w := by
              by_cases h : 2 ≤ B x ∧ w_of x = w
              · exact h
              · rw [if_neg h] at hf; omega
            have hu_eq : u_of x = u0 := hsame_u w x x0 hcond.1 hcond.2 hx0_2 hwx0
            have hadj : G.adj x u0 := hu_eq ▸ (hgeom x hcond.1).2.1
            exact parcel hadj (F x)
          · have hz : F x = 0 := by omega
            rw [hz]; exact ⟨single x (2 * 0), .refl _, Nat.zero_le _⟩)
      have heq : (fun v => total G.verts (fun x => single x (2 * F x) v)) = fun x => 2 * F x := by
        funext v
        have hc : total G.verts (fun x => single x (2 * F x) v) =
            total G.verts (fun x => if x = v then 2 * F v else 0) :=
          total_congr fun x _ => by
            by_cases hxv : x = v
            · subst hxv; simp [single]
            · simp [single, Ne.symm hxv, hxv]
        rw [hc, total_ite_eq G.nodup (G.complete v)]
      rw [heq] at hsum; exact hsum
    have hdel_u0 : Delivers G W u0 4 := by
      have h := plus hdel3 (self (H := G) (t := u0) 1)
      rw [hF_m] at h; exact h
    have hwin : Solves G W r := send (send hdel_u0 huw0 (k := 2) (by omega)) hwr (k := 1) (by omega)
    exact hno8 W hW_le hW_m hwin
  -- Step 6: Exact Group Counting inequalities!
  have hpair_eq : pairSum G B = total G.verts (fun w => if L.d w = 1 ∧ B w = 0 then load1 w else 0) := by
    have h1 : pairSum G B = total G.verts (fun x => if 2 ≤ B x then B x / 2 else 0) := by
      unfold pairSum; refine total_congr fun x _ => by by_cases h : 2 ≤ B x <;> simp [h] <;> omega
    rw [h1, ← total_sum_fiber G.verts G.verts G.nodup w_of (fun x => B x / 2) (fun x => 2 ≤ B x)
      (fun x _ _ => G.complete (w_of x))]
    refine total_congr fun w _ => ?_
    by_cases hw : L.d w = 1 ∧ B w = 0
    · rw [if_pos hw]
    · rw [if_neg hw]
      exact total_zero_of_all_zero fun x _ => by
        by_cases hx : 2 ≤ B x ∧ w_of x = w
        · exact (hw (hx.2 ▸ ⟨(hgeom x hx.1).2.2.2.2.2.1, (hgeom x hx.1).2.2.2.2.2.2⟩)).elim
        · simp [hx]
  -- Count `evenCount G B - 1`: `r` is even (`L.d r = 0`), every `w ∈ D_1` with `B w = 0` is even,
  -- and every `x ∈ D_3` with `B x % 2 = 0` is even (disjoint from `{r}` and `D_1`!).
  have hD1_D3_even : total G.verts (fun w => if L.d w = 1 ∧ B w = 0 then 1 else 0) +
      total G.verts (fun x => if L.d x = 3 ∧ B x % 2 = 0 then 1 else 0) + 1 ≤ evenCount G B := by
    have hle : total G.verts (fun v =>
        (if L.d v = 1 ∧ B v = 0 then 1 else 0) +
        (if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0) +
        (if v = r then 1 else 0)) ≤ evenCount G B := by
      unfold evenCount
      apply total_le_total; intro v _
      by_cases hvr : v = r
      · subst v; simp [L.zero, hBr]
      by_cases h1 : L.d v = 1 ∧ B v = 0
      · simp [h1.1, h1.2, hvr]
      by_cases h3 : L.d v = 3 ∧ B v % 2 = 0
      · simp [h3.1, h3.2, hvr]
      · simp [hvr, h1, h3]
    rw [total_add, total_add, total_ite_eq G.nodup (G.complete r)] at hle
    exact hle
  -- Every `w` with `load1 w = 2` and NO odd pair site has an EVEN pair site `x ∈ D_3` assigned to `w`!
  let hasOdd (w : V) : Prop :=
    G.verts.any (fun x => decide (2 ≤ B x ∧ B x % 2 = 1 ∧ w_of x = w)) = true
  have hasOdd_iff : ∀ w, hasOdd w ↔ ∃ x, 2 ≤ B x ∧ B x % 2 = 1 ∧ w_of x = w := fun w => by
    dsimp only [hasOdd]; rw [List.any_eq_true]
    constructor
    · rintro ⟨x, _, h⟩; exact ⟨x, of_decide_eq_true h⟩
    · rintro ⟨x, h⟩; exact ⟨x, G.complete x, decide_eq_true h⟩
  let GoodW (w : V) : Prop := L.d w = 1 ∧ B w = 0 ∧ load1 w = 2 ∧ hasOdd w
  let Bad2W (w : V) : Prop := L.d w = 1 ∧ B w = 0 ∧ load1 w = 2 ∧ ¬ hasOdd w
  have hex_ev_bad : ∀ w, Bad2W w → ∃ x, L.d x = 3 ∧ B x % 2 = 0 ∧ w_of x = w := by
    intro w ⟨_, _, hld2, hno_odd⟩
    have hex : ∃ x, 2 ≤ B x ∧ w_of x = w := by
      apply Classical.byContradiction; intro no
      have hz : load1 w = 0 := total_zero_of_all_zero fun x _ => by
        by_cases h : 2 ≤ B x ∧ w_of x = w
        · exact (no ⟨x, h⟩).elim
        · simp [h]
      omega
    obtain ⟨x, hx2, hwx⟩ := hex
    have hxev : B x % 2 = 0 := by
      by_cases ho : B x % 2 = 1
      · exact (hno_odd ((hasOdd_iff w).mpr ⟨x, hx2, ho, hwx⟩)).elim
      · omega
    exact ⟨x, (hgeom x hx2).1, hxev, hwx⟩
  let pickEv (w : V) : V := if h : Bad2W w then Classical.choose (hex_ev_bad w h) else w
  have hBad_le_D3 : total G.verts (fun w => if Bad2W w then 1 else 0) ≤
      total G.verts (fun x => if L.d x = 3 ∧ B x % 2 = 0 then 1 else 0) := by
    refine count_le_of_inj Bad2W (fun x => L.d x = 3 ∧ B x % 2 = 0) pickEv ?_ ?_
    · intro w hw
      have hs := Classical.choose_spec (hex_ev_bad w hw)
      dsimp only [pickEv]; rw [dif_pos hw]; exact ⟨hs.1, hs.2.1⟩
    · intro w₁ w₂ h1 h2 heq
      have hs1 := Classical.choose_spec (hex_ev_bad w₁ h1)
      have hs2 := Classical.choose_spec (hex_ev_bad w₂ h2)
      dsimp only [pickEv] at heq; rw [dif_pos h1, dif_pos h2] at heq
      rw [← hs1.2.2, heq, hs2.2.2]
  have hcount1 : pairSum G B ≤ total G.verts (fun w => if L.d w = 1 ∧ B w = 0 then 1 else 0) +
      total G.verts (fun w => if Bad2W w then 1 else 0) +
      total G.verts (fun w => if GoodW w then 1 else 0) := by
    rw [hpair_eq, ← total_add, ← total_add]
    apply total_le_total; intro w _
    have hl := hload_le2 w
    by_cases hw : L.d w = 1 ∧ B w = 0
    · by_cases hl2 : load1 w = 2
      · by_cases ho : hasOdd w
        · have hG : GoodW w := ⟨hw.1, hw.2, hl2, ho⟩
          have hB : ¬ Bad2W w := fun q => q.2.2.2 ho
          simp only [if_pos hw, if_neg hB, if_pos hG, hl2]; omega
        · have hB : Bad2W w := ⟨hw.1, hw.2, hl2, ho⟩
          have hG : ¬ GoodW w := fun q => ho q.2.2.2
          simp only [if_pos hw, if_pos hB, if_neg hG, hl2]; omega
      · have hB : ¬ Bad2W w := fun q => hl2 q.2.2.1
        have hG : ¬ GoodW w := fun q => hl2 q.2.2.1
        simp only [if_pos hw, if_neg hB, if_neg hG]; omega
    · have hB : ¬ Bad2W w := fun q => hw ⟨q.1, q.2.1⟩
      have hG : ¬ GoodW w := fun q => hw ⟨q.1, q.2.1⟩
      simp only [if_neg hw, if_neg hB, if_neg hG]; omega
  have hcount2 : pairSum G B ≤ 2 * total G.verts (fun w => if L.d w = 1 ∧ B w = 0 then 1 else 0) := by
    rw [hpair_eq, ← total_const_mul]
    apply total_le_total; intro w _
    have hl := hload_le2 w
    by_cases hw : L.d w = 1 ∧ B w = 0 <;> simp [hw] <;> omega
  have hGood_eq : total G.verts (fun w => if GoodW w then 1 else 0) =
      total G.verts (fun w => if L.d w = 1 ∧ B w = 0 ∧
        total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0) = 2 ∧
        G.verts.any (fun x => decide (2 ≤ B x ∧ B x % 2 = 1 ∧ w_of x = w)) = true then 1 else 0) := rfl
  exact ⟨L, u_of, w_of, hlip, hgeom, hload_le2, hsame_u, by rw [← hGood_eq]; omega, by omega⟩

/-- **Universal Fill-Free Expensive-Donor Closure (`fill_free_no_win_le_9_wins`):**
    On ANY 2-connected ecc-3 graph `G`, if a fill-free donor `B` has NO winning sub-board of cost `≤ 9`
    (in particular whenever `pairSum G B + s ≥ 9`, e.g., ALL `s ≥ 3`, ALL `s = 2 ∧ δ ≥ 1`, and
    ALL `s = 2 ∧ f ≥ 7`!), then **`(Cart G K2Graph) (two A B)` ALWAYS solves `(r, 0)`** for
    EVERY receiver `A` with `2 * p ≤ mass G A + mass G B`! -/
theorem fill_free_no_win_le_9_wins (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (hff : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1)
    (hno9 : ∀ W, leBoard W B → mass G W ≤ 9 → ¬ Solves G W r) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  classical
  apply Classical.byContradiction; intro bad
  let p := piRooted G c r 1
  have up := (piRooted_spec G c r 1).1
  have hBr := B_root_zero up big bad
  have hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r :=
    fun W hle hm => hno9 W hle (by omega)
  obtain ⟨L, u_of, w_of, _, hgeom, hload_le2, hsame_u, hcount1, _⟩ :=
    fill_free_structure d k hBr hff hno8
  let load1 (w : V) : Nat := total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0)
  let GoodW (w : V) : Prop := L.d w = 1 ∧ B w = 0 ∧ load1 w = 2 ∧
    G.verts.any (fun x => decide (2 ≤ B x ∧ B x % 2 = 1 ∧ w_of x = w)) = true
  have hGood_ex : ∀ w, GoodW w → ∃ x, 2 ≤ B x ∧ B x % 2 = 1 ∧ w_of x = w := by
    intro w hw
    have h := hw.2.2.2
    rw [List.any_eq_true] at h
    rcases h with ⟨x, _, hx⟩; exact ⟨x, of_decide_eq_true hx⟩
  -- Choose one odd pair site `x_of w` for each `w` with `GoodW w`!
  let x_of (w : V) : V :=
    if h : GoodW w then Classical.choose (hGood_ex w h) else w
  have hx_spec : ∀ w, GoodW w → 2 ≤ B (x_of w) ∧ B (x_of w) % 2 = 1 ∧ w_of (x_of w) = w := by
    intro w hw; dsimp only [x_of]; rw [dif_pos hw]; exact Classical.choose_spec (hGood_ex w hw)
  -- Key separation lemma: for `w₁ ≠ w₂` both `GoodW`, `x_of w₁` and `x_of w₂` share NO neighbor!
  have hno_common : ∀ w₁ w₂ v, GoodW w₁ → GoodW w₂ →
      G.adj (x_of w₁) v → G.adj (x_of w₂) v → w₁ = w₂ := by
    intro w₁ w₂ v hw₁ hw₂ ha1 ha2
    apply Classical.byContradiction; intro hne_w
    let x₁ := x_of w₁
    let x₂ := x_of w₂
    obtain ⟨hx1_2, hx1_odd, hwx1⟩ := hx_spec w₁ hw₁
    obtain ⟨hx2_2, hx2_odd, hwx2⟩ := hx_spec w₂ hw₂
    change 2 ≤ B x₁ at hx1_2; change B x₁ % 2 = 1 at hx1_odd; change w_of x₁ = w₁ at hwx1
    change 2 ≤ B x₂ at hx2_2; change B x₂ % 2 = 1 at hx2_odd; change w_of x₂ = w₂ at hwx2
    change G.adj x₁ v at ha1; change G.adj x₂ v at ha2
    have hne_x : x₁ ≠ x₂ := fun q => hne_w (by rw [← hwx1, q, hwx2])
    let u₂ := u_of x₂
    obtain ⟨hx2_3, hxu2, hdu2, hBu2, huw2, hdw2, _⟩ := hgeom x₂ hx2_2
    change G.adj x₂ u₂ at hxu2; change L.d u₂ = 2 at hdu2; change B u₂ = 1 at hBu2
    change G.adj u₂ (w_of x₂) at huw2
    rw [hwx2] at huw2 hdw2
    have hwr2 := adj_r_of_d1 hdw2
    have hBv_odd := hff x₁ v hx1_2 ha1
    have hvx1 : v ≠ x₁ := fun q => G.irrefl x₁ (q ▸ ha1)
    have hvx2 : v ≠ x₂ := fun q => G.irrefl x₂ (q ▸ ha2)
    -- `load1 w₂ = 2`, so EITHER `B x₂ ≥ 5` (sole site) OR `B x₂ = 3` and there is another site `y₂ ≠ x₂`
    -- assigned to `w₂` with `2 ≤ B y₂`!
    have hload2 : load1 w₂ = 2 := hw₂.2.2.1
    have hx2_le5 : B x₂ ≤ 5 := by
      have hle := le_total_of_mem (f := fun x => if 2 ≤ B x ∧ w_of x = w₂ then B x / 2 else 0)
        (G.complete x₂)
      have hcond : 2 ≤ B x₂ ∧ w_of x₂ = w₂ := ⟨hx2_2, hwx2⟩
      rw [if_pos hcond] at hle
      change B x₂ / 2 ≤ load1 w₂ at hle
      omega
    -- Subcase 1: `v = u₂` -> send 1 pair from `x₁` to `u₂` + 2 pairs from `w₂`'s group to `u₂` + `1` at `u₂` = cost 7!
    by_cases hvu2 : v = u₂
    · subst v
      let P_w : Board V := fun x => if 2 ≤ B x ∧ w_of x = w₂ then B x / 2 else 0
      obtain ⟨F, hF_le, hF_m⟩ := trim_board G P_w 2 (by exact Nat.le_of_eq hload2.symm)
      let W : Board V := addBoard (addBoard (single x₁ 2) (fun x => 2 * F x)) (single u₂ 1)
      have hFx1_0 : F x₁ = 0 := by
        have hf := hF_le x₁; dsimp only [P_w] at hf; rw [if_neg (fun q => hne_w (hwx1.symm.trans q.2))] at hf; omega
      have hFu2_0 : F u₂ = 0 := by
        have hf := hF_le u₂; dsimp only [P_w] at hf
        rw [if_neg (fun q => by have := (hgeom u₂ q.1).1; omega)] at hf; omega
      have hx1u2 : x₁ ≠ u₂ := fun q => by have := (hgeom x₁ hx1_2).1; rw [q] at this; omega
      have hW_le : leBoard W B := fun z => by
        dsimp only [W, addBoard, single]
        by_cases h1 : z = x₁
        · subst z; simp [hFx1_0, hx1u2]; omega
        by_cases h2 : z = u₂
        · subst z; simp [h1, hFu2_0]; omega
        · simp only [if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
          have hf := hF_le z; dsimp only [P_w] at hf; split at hf <;> omega
      have hW_m : mass G W ≤ 9 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single]
        have h2F : mass G (fun x => 2 * F x) = 2 * mass G F := total_const_mul G.verts 2 F
        omega
      have hdel2 : Delivers G (fun x => 2 * F x) u₂ (mass G F) := by
        have hsum := delivers_sum_list (G := G) G.verts G.nodup (fun x => single x (2 * F x)) F u₂
          (fun x _ => by
            by_cases hFx : 0 < F x
            · have hf := hF_le x; dsimp only [P_w] at hf
              have hcond : 2 ≤ B x ∧ w_of x = w₂ := by
                by_cases h : 2 ≤ B x ∧ w_of x = w₂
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
        have h := plus (plus (parcel ha1 1) hdel2) (self (H := G) (t := u₂) 1)
        rw [hF_m] at h; exact h
      exact hno9 W hW_le hW_m (send (send hdel_u2 huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
    -- Now `v ≠ u₂`! Split on `B x₂ = 5` vs `B x₂ = 3`!
    by_cases hx2_5 : B x₂ = 5
    · -- `x₁(2) → v(1) → x₂(5)` gives `6` at `x₂` → `3` at `u₂(1)` = `4` at `u₂` → `2` at `w₂` → `1` at `r` (cost 9)!
      let W := addBoard (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 5)) (single u₂ 1)
      have hx1u2 : x₁ ≠ u₂ := fun q => by have := (hgeom x₁ hx1_2).1; rw [q] at this; omega
      have hx2u2 : x₂ ≠ u₂ := fun q => by rw [q] at hx2_3; omega
      have hW_le : leBoard W B := fun z => by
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
        dsimp only [W]
        rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
      have hv_del : Delivers G (addBoard (single x₁ 2) (single v 1)) v 2 :=
        plus (parcel ha1 1) (self 1)
      have hx2_del : Delivers G (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 5)) x₂ 6 :=
        plus (send hv_del (G.symm ha2) (k := 1) (by omega)) (self 5)
      have hu2_del : Delivers G W u₂ 4 :=
        plus (send hx2_del hxu2 (k := 3) (by omega)) (self 1)
      exact hno9 W hW_le hW_m (send (send hu2_del huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
    · -- `B x₂ = 3` (since `2 ≤ B x₂`, odd, `≤ 5`, `≠ 5`), so there exists a partner `y₂ ≠ x₂` with `2 ≤ B y₂ ∧ w_of y₂ = w₂`!
      have hx2_3v : B x₂ = 3 := by omega
      have hex_y2 : ∃ y₂, y₂ ≠ x₂ ∧ 2 ≤ B y₂ ∧ w_of y₂ = w₂ := by
        apply Classical.byContradiction; intro no
        have heq : load1 w₂ = B x₂ / 2 := by
          unfold load1
          have hc : total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w₂ then B x / 2 else 0) =
              total G.verts (fun x => if x = x₂ then B x₂ / 2 else 0) :=
            total_congr fun x _ => by
              by_cases hx : x = x₂
              · subst x; rw [if_pos ⟨hx2_2, hwx2⟩, if_pos rfl]
              · have hnot : ¬ (2 ≤ B x ∧ w_of x = w₂) := fun q => no ⟨x, hx, q.1, q.2⟩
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
      · -- `v = y₂`: `x₁(2) → y₂(3)` gives `4` at `y₂` → `2` at `u₂`, plus `x₂(2)` → `1` at `u₂`, plus `u₂(1)` = `4` (cost 8 ≤ 9)!
        subst v
        let W := addBoard (addBoard (addBoard (single x₁ 2) (single y₂ 3)) (single x₂ 2)) (single u₂ 1)
        have hW_le : leBoard W B := fun z => by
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
          dsimp only [W]
          rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
        have hy2_del : Delivers G (addBoard (single x₁ 2) (single y₂ 3)) y₂ 4 :=
          plus (parcel ha1 1) (self 3)
        have hu2_del : Delivers G W u₂ 4 :=
          plus (plus (send hy2_del hy2_u2 (k := 2) (by omega)) (parcel hxu2 1)) (self 1)
        exact hno9 W hW_le hW_m (send (send hu2_del huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
      · -- `v ≠ y₂`: `x₁(2) → v(1) → x₂(3)` gives `4` at `x₂` → `2` at `u₂`, plus `y₂(2)` → `1` at `u₂`, plus `u₂(1)` = `4` (cost 9)!
        let W := addBoard (addBoard (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 3))
          (single y₂ 2)) (single u₂ 1)
        have hW_le : leBoard W B := fun z => by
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
          dsimp only [W]
          rw [mass_add, mass_add, mass_add, mass_add, mass_single, mass_single, mass_single,
              mass_single, mass_single]; omega
        have hv_del : Delivers G (addBoard (single x₁ 2) (single v 1)) v 2 :=
          plus (parcel ha1 1) (self 1)
        have hx2_del : Delivers G (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 3)) x₂ 4 :=
          plus (send hv_del (G.symm ha2) (k := 1) (by omega)) (self 3)
        have hu2_del : Delivers G W u₂ 4 :=
          plus (plus (send hx2_del hxu2 (k := 2) (by omega)) (parcel hy2_u2 1)) (self 1)
        exact hno9 W hW_le hW_m (send (send hu2_del huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
  -- Build `Q := 1_{{x_of w : GoodW w}}`, prove `Saves G 0 B Q` and `mass G Q = |GoodW|`, apply `Covers.wins`!
  let Q : Board V := fun x => if ∃ w, GoodW w ∧ x_of w = x then 1 else 0
  have hQ_mass : total G.verts (fun w => if GoodW w then 1 else 0) ≤ mass G Q := by
    have h1 : mass G Q = total G.verts (fun x => if ∃ w, GoodW w ∧ x_of w = x then 1 else 0) := rfl
    rw [h1]
    refine count_le_of_inj GoodW (fun x => ∃ w, GoodW w ∧ x_of w = x) x_of
      (fun w hw => ⟨w, hw, rfl⟩) ?_
    intro w₁ w₂ h1 h2 heq
    have hs1 := hx_spec w₁ h1; have hs2 := hx_spec w₂ h2
    rw [← hs1.2.2, heq, hs2.2.2]
  have hSaves : Saves G (fun _ => 0) B Q := by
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
  have heo := evenCount_add_oddCount G B
  have hmassB := mass_eq_two_pairSum_add_odd G B
  have hord := piRooted_ge_order G c r
  have hBr_even : 1 ≤ evenCount G B := by
    unfold evenCount
    have h := le_total_of_mem (f := fun v => if B v % 2 = 0 then 1 else 0) (G.complete r)
    rw [if_pos (by omega)] at h; exact h
  have hGood_eq : total G.verts (fun w => if GoodW w then 1 else 0) =
      total G.verts (fun w => if L.d w = 1 ∧ B w = 0 ∧
        total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0) = 2 ∧
        G.verts.any (fun x => decide (2 ≤ B x ∧ B x % 2 = 1 ∧ w_of x = w)) = true then 1 else 0) := rfl
  rw [← hGood_eq] at hcount1
  have hcov : Covers G r p B := Or.inr (Or.inl ⟨B, Q, .refl _, hSaves, by omega⟩)
  exact bad (Covers.wins up hcov big)

/-- **Immediate Fill-Free Corollary for All `s ≠ 2` or `δ ≥ 1` or `f ≥ 7`:**
    On ANY 2-connected ecc-3 graph `G`, if a fill-free donor `B` loses against `A` at mass `≥ 2p`,
    then NECESSARILY `p = G.order` (`δ = 0`), `evenCount G B = 4` (`e = 3`), `pairSum G B = 6`,
    and `oddCount G B + pairSum G B = p + 2` (`s = 2`)! -/
theorem fill_free_forces_s2_f6 (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (hff : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) :
    piRooted G c r 1 = G.order ∧ evenCount G B = 4 ∧ pairSum G B = 6 ∧
    oddCount G B + pairSum G B = piRooted G c r 1 + 2 := by
  let p := piRooted G c r 1
  have up := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have hBr := B_root_zero up big bad
  have hgap := gap_pos up bad big
  have hmassB := mass_eq_two_pairSum_add_odd G B
  have heo := evenCount_add_oddCount G B
  have hBr_even : 1 ≤ evenCount G B := by
    unfold evenCount
    have h := le_total_of_mem (f := fun v => if B v % 2 = 0 then 1 else 0) (G.complete r)
    rw [if_pos (by omega)] at h; exact h
  -- First rule out `s = 1` via `SevenBound.fill_needed`!
  have hs2 : p + 2 ≤ oddCount G B + pairSum G B := by
    apply Nat.le_of_not_gt; intro hlt
    have hs1 : p ≤ mass G A + pairSum G B + 1 := by omega
    have hf_pos : 1 ≤ pairSum G B := by omega
    have hex_pair : ∃ x, 2 ≤ B x := by
      apply Classical.byContradiction; intro no
      have hz : pairSum G B = 0 := total_zero_of_all_zero fun x _ => by
        have : B x < 2 := Nat.lt_of_not_ge fun h => no ⟨x, h⟩; omega
      omega
    obtain ⟨x, hx2⟩ := hex_pair
    obtain ⟨y, hadj, hev⟩ := fill_needed up bad hs1 hx2
    have := hff x y hx2 hadj; omega
  -- So `s ≥ 2`! By `no_cheap_surplus_two`, `B` has NO win of cost `≤ 8`!
  have hfail2 : ¬ Delivers G B r 2 := fun h => bad (by
    obtain ⟨E, hr, hE⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r)
      (by rwa [two_one])
    exact ⟨E, hr, hE⟩)
  have hceil : p + 2 ≤ ceilHalfMass G B := by
    have heq : ceilHalfMass G B = oddCount G B + pairSum G B := by
      unfold ceilHalfMass oddCount pairSum
      rw [filter_len_eq_total_prop, ← total_add]
      exact total_congr fun v _ => by by_cases h : B v % 2 = 1 <;> simp [h] <;> omega
    omega
  have hodd2pp : IsOdd2PPFailure G r p B := ⟨hfail2, (odd2PP_threshold_iff G p B).mpr (by omega)⟩
  have hhd2 : 2 ≤ halfDeficit G p B := by unfold halfDeficit; omega
  have hno8 := no_cheap_surplus_two c d k hodd2pp hhd2
  obtain ⟨_, _, _, _, _, _, _, _, hle2e⟩ := fill_free_structure d k hBr hff hno8
  -- If `pairSum G B + s ≥ 9`, every win costs `≥ 10`, so `fill_free_no_win_le_9_wins` wins!
  have hfs_le8 : pairSum G B + (oddCount G B + pairSum G B - p) ≤ 8 := by
    apply Nat.le_of_not_gt; intro h9
    apply bad
    refine fill_free_no_win_le_9_wins c d k big hff fun W hle hm hwin => ?_
    have hwg := win_ge_pairs_add_surplus up hfail2 (s := oddCount G B + pairSum G B - p)
      (by omega) hle hwin
    omega
  omega

/-! ## 3. Universal Closure of the Unique Remaining Fill-Free Tuple (`s = 2, f = 6, e = 3, p = n`) -/

/-- Exact 3-group geometry of a losing fill-free board at `(p = n, e = 3, f = 6, s = 2)`. -/
structure S2F6Geom (G : Graph V) (r : V) (B : Board V) where
  L : Levels G r
  w : Fin 3 → V
  u : Fin 3 → V
  v₀ : V
  grp : Fin 3 → V → Prop
  [grp_dec : ∀ i, DecidablePred (grp i)]
  w_inj : ∀ i j, w i = w j → i = j
  u_inj : ∀ i j, u i = u j → i = j
  w_spec : ∀ i, L.d (w i) = 1 ∧ B (w i) = 0 ∧ G.adj (w i) r
  u_spec : ∀ i, L.d (u i) = 2 ∧ B (u i) = 1 ∧ G.adj (u i) (w i)
  v0_spec : L.d v₀ = 3 ∧ B v₀ = 1
  even_iff : ∀ v, B v % 2 = 0 ↔ v = r ∨ ∃ i : Fin 3, v = w i
  grp_spec : ∀ i x, grp i x → L.d x = 3 ∧ 2 ≤ B x ∧ B x % 2 = 1 ∧ G.adj x (u i) ∧ G.adj x v₀
  grp_cover : ∀ x, 2 ≤ B x → ∃ i : Fin 3, grp i x
  grp_disj : ∀ i j x, grp i x → grp j x → i = j
  grp_nonempty : ∀ i, ∃ x, grp i x
  grp_split : ∀ i x, grp i x → ∃ x', grp i x' ∧
    leBoard (addBoard (single x 2) (single x' 2)) (fun v => if grp i v then B v else 0)
  grp_win_extra : ∀ i x, grp i x →
    Solves G (addBoard (fun v => if grp i v then B v else if v = u i then 1 else 0) (single x 1)) r
  grp_win_extra_u : ∀ i,
    Solves G (addBoard (fun v => if grp i v then B v else if v = u i then 1 else 0) (single (u i) 1)) r
  Q_disj : ∀ i j z,
    (∃ l, WalkLen (off G (fun a => a = r ∨ a = v₀ ∨ ∃ k : Fin 3, a = w k)) (u i) z l) →
    (∃ l, WalkLen (off G (fun a => a = r ∨ a = v₀ ∨ ∃ k : Fin 3, a = w k)) (u j) z l) → i = j
  Q_no_r : ∀ i z,
    (∃ l, WalkLen (off G (fun a => a = r ∨ a = v₀ ∨ ∃ k : Fin 3, a = w k)) (u i) z l) → ¬ G.adj z r
  Q_no_other_w : ∀ i j z, i ≠ j →
    (∃ l, WalkLen (off G (fun a => a = r ∨ a = v₀ ∨ ∃ k : Fin 3, a = w k)) (u i) z l) → ¬ G.adj z (w j)

/-- Helper: given a `Fin 3` pair `i ≠ j`, extract the third index `k ∈ Fin 3` distinct from both. -/
theorem fin3_third (i j : Fin 3) (hne : i ≠ j) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact (hne rfl).elim
  | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨⟨2, by decide⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨⟨1, by decide⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨⟨2, by decide⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  | ⟨1, _⟩, ⟨1, _⟩ => exact (hne rfl).elim
  | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨⟨0, by decide⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨⟨1, by decide⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  | ⟨2, _⟩, ⟨2, _⟩ => exact (hne rfl).elim

/-- Helper: extract 3 distinct elements from a predicate of `total = 3` on `G.verts`. -/
theorem exists_fin3_of_total_eq_three (P : V → Prop) [DecidablePred P]
    (h3 : total G.verts (fun v => if P v then 1 else 0) = 3) :
    ∃ f : Fin 3 → V, (∀ i j, f i = f j → i = j) ∧ (∀ v, P v ↔ ∃ i : Fin 3, v = f i) := by
  have hlen : (G.verts.filter (fun v => decide (P v))).length = 3 := by
    rw [filter_len_eq_total_prop]; simpa using h3
  have hnd : (G.verts.filter (fun v => decide (P v))).Nodup := G.nodup.filter _
  match hfil : G.verts.filter (fun v => decide (P v)) with
  | [a, b, c] =>
    rw [hfil] at hnd
    have hab : a ≠ b := by
      have := (List.nodup_cons.mp hnd).1; intro q; exact this (by simp [q])
    have hac : a ≠ c := by
      have := (List.nodup_cons.mp hnd).1; intro q; exact this (by simp [q])
    have hbc : b ≠ c := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1; intro q; exact this (by simp [q])
    let f : Fin 3 → V := fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
    refine ⟨f, ?_, ?_⟩
    · intro i j heq
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact (hab heq).elim
      | ⟨0, _⟩, ⟨2, _⟩ => exact (hac heq).elim
      | ⟨1, _⟩, ⟨0, _⟩ => exact (hab heq.symm).elim
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨2, _⟩ => exact (hbc heq).elim
      | ⟨2, _⟩, ⟨0, _⟩ => exact (hac heq.symm).elim
      | ⟨2, _⟩, ⟨1, _⟩ => exact (hbc heq.symm).elim
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
    · intro v
      have hmem : v ∈ G.verts.filter (fun v => decide (P v)) ↔ P v := by
        rw [List.mem_filter]; simp [G.complete v]
      rw [← hmem, hfil]
      constructor
      · intro hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        match i with
        | ⟨0, _⟩ => simp [f]
        | ⟨1, _⟩ => simp [f]
        | ⟨2, _⟩ => simp [f]
  | [] => rw [hfil] at hlen; simp at hlen
  | [_] => rw [hfil] at hlen; simp at hlen
  | [_, _] => rw [hfil] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ => rw [hfil] at hlen; simp at hlen

/-- Build the complete 3-group geometry `S2F6Geom` for ANY losing fill-free board `(A, B)` at mass `2p`. -/
theorem fill_free_s2_f6_geom (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (hff : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) :
    Nonempty (S2F6Geom G r B) := by
  classical
  have ⟨hpn, hev4, hf6, hs2⟩ := fill_free_forces_s2_f6 c d k big hff bad
  let p := piRooted G c r 1
  have up := (piRooted_spec G c r 1).1
  have hBr := B_root_zero up big bad
  have hfail2 : ¬ Delivers G B r 2 := fun h => bad (by
    obtain ⟨E, hr, hE⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r) (by rwa [two_one])
    exact ⟨E, hr, hE⟩)
  have hceil : p + 2 ≤ ceilHalfMass G B := by
    have heq : ceilHalfMass G B = oddCount G B + pairSum G B := by
      unfold ceilHalfMass oddCount pairSum
      rw [filter_len_eq_total_prop, ← total_add]
      exact total_congr fun v _ => by by_cases h : B v % 2 = 1 <;> simp [h] <;> omega
    omega
  have hodd2pp : IsOdd2PPFailure G r p B := ⟨hfail2, (odd2PP_threshold_iff G p B).mpr (by omega)⟩
  have hno8 := no_cheap_surplus_two c d k hodd2pp (by unfold halfDeficit; omega)
  obtain ⟨L, u_of, w_of, hlip, hgeom, hload_le2, hsame_u, _, _⟩ :=
    fill_free_structure d k hBr hff hno8
  let load1 (w : V) : Nat := total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0)
  let E1 (w : V) : Prop := L.d w = 1 ∧ B w = 0
  have hpair_eq : pairSum G B = total G.verts (fun w => if E1 w then load1 w else 0) := by
    have h1 : pairSum G B = total G.verts (fun x => if 2 ≤ B x then B x / 2 else 0) := by
      unfold pairSum; exact total_congr fun x _ => by by_cases h : 2 ≤ B x <;> simp [h] <;> omega
    rw [h1, ← total_sum_fiber G.verts G.verts G.nodup w_of (fun x => B x / 2) (fun x => 2 ≤ B x)
      (fun x _ _ => G.complete (w_of x))]
    refine total_congr fun w _ => ?_
    by_cases hw : E1 w
    · rw [if_pos hw]
    · rw [if_neg hw]
      exact total_zero_of_all_zero fun x _ => by
        by_cases hx : 2 ≤ B x ∧ w_of x = w
        · exact (hw (hx.2 ▸ ⟨(hgeom x hx.1).2.2.2.2.2.1, (hgeom x hx.1).2.2.2.2.2.2⟩)).elim
        · simp [hx]
  have hE1_le_ev : total G.verts (fun w => if E1 w then 1 else 0) + 1 ≤ evenCount G B := by
    have hle : total G.verts (fun v => (if E1 v then 1 else 0) + (if v = r then 1 else 0)) ≤ evenCount G B := by
      unfold evenCount; apply total_le_total; intro v _
      by_cases hvr : v = r
      · subst v; simp [E1, L.zero, hBr]
      · by_cases h1 : E1 v <;> simp [hvr, h1, E1] at * <;> omega
    rw [total_add, total_ite_eq G.nodup (G.complete r)] at hle; exact hle
  have h2E1 : pairSum G B ≤ 2 * total G.verts (fun w => if E1 w then 1 else 0) := by
    rw [hpair_eq, ← total_const_mul]
    apply total_le_total; intro w _
    have hl := hload_le2 w; by_cases hw : E1 w <;> simp [hw] <;> omega
  have hE1_eq3 : total G.verts (fun w => if E1 w then 1 else 0) = 3 := by omega
  obtain ⟨w, hw_inj, hw_iff⟩ := exists_fin3_of_total_eq_three E1 hE1_eq3
  -- Every even site of `B` is `r` or some `w i`!
  have heven_iff : ∀ v, B v % 2 = 0 ↔ v = r ∨ ∃ i : Fin 3, v = w i := by
    intro v
    constructor
    · intro hev
      apply Classical.byContradiction; intro hnot
      have hvr : v ≠ r := fun q => hnot (Or.inl q)
      have hnE1 : ¬ E1 v := fun h => hnot (Or.inr ((hw_iff v).mp h))
      have hgt : total G.verts (fun z => (if E1 z then 1 else 0) + (if z = r then 1 else 0)) < evenCount G B := by
        unfold evenCount
        refine total_lt (fun z _ => ?_) (G.complete v) ?_
        · by_cases hzr : z = r
          · subst z; simp [E1, L.zero, hBr]
          · by_cases h1 : E1 z <;> simp [hzr, h1, E1] at * <;> omega
        · simp [hvr, hnE1, hev]
      rw [total_add, total_ite_eq G.nodup (G.complete r)] at hgt; omega
    · rintro (rfl | ⟨i, rfl⟩)
      · omega
      · have := (hw_iff (w i)).mpr ⟨i, rfl⟩; omega
  -- Every `w i` has `load1 (w i) = 2`!
  have hload_wi : ∀ i : Fin 3, load1 (w i) = 2 := by
    intro i
    have hle := hload_le2 (w i)
    apply Nat.le_antisymm hle
    apply Nat.le_of_not_gt; intro hlt
    have hlt_tot : total G.verts (fun z => if E1 z then load1 z else 0) <
        total G.verts (fun z => if E1 z then 2 else 0) := by
      refine total_lt (fun z _ => ?_) (G.complete (w i)) ?_
      · have := hload_le2 z; by_cases hz : E1 z <;> simp [hz] <;> omega
      · have hE : E1 (w i) := (hw_iff (w i)).mpr ⟨i, rfl⟩
        simp [hE]; omega
    have htwo : total G.verts (fun z => if E1 z then 2 else 0) =
        2 * total G.verts (fun z => if E1 z then 1 else 0) := by
      rw [← total_const_mul]; exact total_congr fun z _ => by by_cases hz : E1 z <;> simp [hz]
    omega
  have hw_spec : ∀ i, L.d (w i) = 1 ∧ B (w i) = 0 ∧ G.adj (w i) r := fun i => by
    have hE := (hw_iff (w i)).mpr ⟨i, rfl⟩
    exact ⟨hE.1, hE.2, adj_r_of_d1 hE.1⟩
  let grp (i : Fin 3) (x : V) : Prop := 2 ≤ B x ∧ w_of x = w i
  have hgrp_ne : ∀ i, ∃ x, grp i x := fun i => by
    apply Classical.byContradiction; intro no
    have hz : load1 (w i) = 0 := total_zero_of_all_zero fun x _ => by
      by_cases h : 2 ≤ B x ∧ w_of x = w i
      · exact (no ⟨x, h⟩).elim
      · simp [h]
    have := hload_wi i; omega
  let x0 (i : Fin 3) : V := Classical.choose (hgrp_ne i)
  have hx0 : ∀ i, grp i (x0 i) := fun i => Classical.choose_spec (hgrp_ne i)
  let u (i : Fin 3) : V := u_of (x0 i)
  have hu_eq_grp : ∀ i x, grp i x → u_of x = u i := fun i x hx =>
    hsame_u (w i) x (x0 i) hx.1 hx.2 (hx0 i).1 (hx0 i).2
  have hu_spec : ∀ i, L.d (u i) = 2 ∧ B (u i) = 1 ∧ G.adj (u i) (w i) := fun i => by
    have hg := hgeom (x0 i) (hx0 i).1
    have hw0 := (hx0 i).2
    exact ⟨hg.2.2.1, hg.2.2.2.1, hw0 ▸ hg.2.2.2.2.1⟩
  have hgrp_cover : ∀ x, 2 ≤ B x → ∃ i : Fin 3, grp i x := fun x hx2 => by
    have hg := hgeom x hx2
    obtain ⟨i, hi⟩ := (hw_iff (w_of x)).mp ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩
    exact ⟨i, hx2, hi⟩
  have hgrp_disj : ∀ i j x, grp i x → grp j x → i = j := fun i j x hi hj =>
    hw_inj i j (hi.2.symm.trans hj.2)
  have hgrp_odd : ∀ i x, grp i x → B x % 2 = 1 := fun i x hx => by
    have hd3 := (hgeom x hx.1).1
    by_cases hev : B x % 2 = 0
    · rcases (heven_iff x).mp hev with rfl | ⟨j, rfl⟩
      · have := L.zero; omega
      · have := (hw_spec j).1; omega
    · omega
  -- Helper: `grpBoard i` delivers `2` to `u i`, and with `+1` at `x ∈ grp i` (or `u i`) solves `r`!
  let grpB (i : Fin 3) : Board V := fun v => if grp i v then B v else if v = u i then 1 else 0
  have hgrp_split : ∀ i x, grp i x → ∃ x', grp i x' ∧
      leBoard (addBoard (single x 2) (single x' 2)) (fun v => if grp i v then B v else 0) := by
    intro i x hx
    by_cases h4 : 4 ≤ B x
    · refine ⟨x, hx, fun v => ?_⟩
      by_cases hv : v = x
      · subst v; simp [addBoard, single, hx]; omega
      · simp [addBoard, single, hv]
    · have hex : ∃ x', x' ≠ x ∧ grp i x' := by
        apply Classical.byContradiction; intro no
        have heq : load1 (w i) = B x / 2 := by
          unfold load1
          have hc : total G.verts (fun z => if 2 ≤ B z ∧ w_of z = w i then B z / 2 else 0) =
              total G.verts (fun z => if z = x then B x / 2 else 0) :=
            total_congr fun z _ => by
              by_cases hz : z = x
              · subst z; rw [if_pos ⟨hx.1, hx.2⟩, if_pos rfl]
              · have hn : ¬ (2 ≤ B z ∧ w_of z = w i) := fun q => no ⟨z, hz, q⟩
                rw [if_neg hn, if_neg hz]
          rw [hc, total_ite_eq G.nodup (G.complete x)]
        have := hload_wi i; omega
      obtain ⟨x', hne, hx'⟩ := hex
      refine ⟨x', hx', fun v => ?_⟩
      by_cases h1 : v = x
      · subst v; simp [addBoard, single, hne.symm, hx]; omega
      by_cases h2 : v = x'
      · subst v; simp [addBoard, single, h1, hx']; omega
      · simp [addBoard, single, h1, h2]
  have hgrp_win_extra_u : ∀ i, Solves G (addBoard (grpB i) (single (u i) 1)) r := by
    intro i
    obtain ⟨x, hx⟩ := hgrp_ne i
    obtain ⟨x', hx', hsp⟩ := hgrp_split i x hx
    have hax : G.adj x (u i) := hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1
    have hax' : G.adj x' (u i) := hu_eq_grp i x' hx' ▸ (hgeom x' hx'.1).2.1
    have hd2 : Delivers G (addBoard (single x 2) (single x' 2)) (u i) 2 :=
      plus (parcel hax 1) (parcel hax' 1)
    have hle : leBoard (addBoard (addBoard (single x 2) (single x' 2)) (single (u i) 2))
        (addBoard (grpB i) (single (u i) 1)) := fun v => by
      have hsv := hsp v
      dsimp only [grpB, addBoard, single] at hsv ⊢
      by_cases hvu : v = u i
      · subst v
        have hnu : ¬ grp i (u i) := fun q => by have := (hgeom (u i) q.1).1; have := (hu_spec i).1; omega
        have hux : u i ≠ x := fun q => by have := (hgeom x hx.1).1; have := (hu_spec i).1; rw [← q] at *; omega
        have hux' : u i ≠ x' := fun q => by have := (hgeom x' hx'.1).1; have := (hu_spec i).1; rw [← q] at *; omega
        simp [hnu, hux, hux']
      · simp only [if_neg hvu, Nat.add_zero] at ⊢
        by_cases hg : grp i v
        · rw [if_pos hg] at hsv ⊢; exact hsv
        · rw [if_neg hg] at hsv ⊢; omega
    have hdel4 : Delivers G (addBoard (grpB i) (single (u i) 1)) (u i) 4 :=
      delivers_mono G hle (plus hd2 (self (H := G) (t := u i) 2))
    exact send (send hdel4 (hu_spec i).2.2 (k := 2) (by omega)) (hw_spec i).2.2 (k := 1) (by omega)
  have hgrp_win_extra_cost6 : ∀ i x, grp i x →
      ∃ W : Board V, leBoard W (grpB i) ∧ mass G W ≤ 6 ∧
        Solves G (addBoard W (single x 1)) r := by
    intro i x hx
    have hax : G.adj x (u i) := hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1
    have hxu : x ≠ u i := fun q => by have := (hgeom x hx.1).1; have := (hu_spec i).1; rw [q] at *; omega
    have hodd := hgrp_odd i x hx
    by_cases h5 : 5 ≤ B x
    · let W := addBoard (single x 5) (single (u i) 1)
      have hW_le : leBoard W (grpB i) := fun v => by
        dsimp only [W, grpB, addBoard, single]
        by_cases h1 : v = x
        · subst v; simp [hx, hxu]; omega
        by_cases h2 : v = u i
        · subst v; simp [h1]; split <;> omega
        · simp [h1, h2]
      have hW_m : mass G W ≤ 6 := by dsimp only [W]; rw [mass_add, mass_single, mass_single]; omega
      have hW_win : Solves G (addBoard W (single x 1)) r := by
        have hle4 : leBoard (addBoard (single x 6) (single (u i) 1)) (addBoard W (single x 1)) := fun v => by
          dsimp only [W, addBoard, single]
          by_cases h1 : v = x
          · subst v; simp [hxu]
          by_cases h2 : v = u i
          · subst v; simp [h1]
          · simp [h1, h2]
        have hdel4 : Delivers G (addBoard W (single x 1)) (u i) 4 :=
          delivers_mono G hle4 (plus (parcel hax 3) (self (H := G) (t := u i) 1))
        exact send (send hdel4 (hu_spec i).2.2 (k := 2) (by omega)) (hw_spec i).2.2 (k := 1) (by omega)
      exact ⟨W, hW_le, hW_m, hW_win⟩
    · have hBx3 : B x = 3 := by omega
      obtain ⟨x', hx', hsp⟩ := hgrp_split i x hx
      have hne' : x' ≠ x := fun q => by
        have hv := hsp x; rw [q] at hv; simp [addBoard, single, hx] at hv; omega
      have hax' : G.adj x' (u i) := hu_eq_grp i x' hx' ▸ (hgeom x' hx'.1).2.1
      have hx'u : x' ≠ u i := fun q => by have := (hgeom x' hx'.1).1; have := (hu_spec i).1; rw [q] at *; omega
      let W := addBoard (addBoard (single x 3) (single x' 2)) (single (u i) 1)
      have hW_le : leBoard W (grpB i) := fun v => by
        dsimp only [W, grpB, addBoard, single]
        by_cases h1 : v = x
        · subst v; simp [hx, hne'.symm, hxu]; omega
        by_cases h2 : v = x'
        · subst v; simp [h1, hx', hx'u]; omega
        by_cases h3 : v = u i
        · subst v; simp [h1, h2]; split <;> omega
        · simp [h1, h2, h3]
      have hW_m : mass G W ≤ 6 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega
      have hW_win : Solves G (addBoard W (single x 1)) r := by
        have hle4 : leBoard (addBoard (addBoard (single x 4) (single x' 2)) (single (u i) 1))
            (addBoard W (single x 1)) := fun v => by
          dsimp only [W, addBoard, single]
          by_cases h1 : v = x
          · subst v; simp [hne'.symm, hxu]
          by_cases h2 : v = x'
          · subst v; simp [h1, hx'u]
          by_cases h3 : v = u i
          · subst v; simp [h1, h2]
          · simp [h1, h2, h3]
        have hdel4 : Delivers G (addBoard W (single x 1)) (u i) 4 :=
          delivers_mono G hle4 (plus (plus (parcel hax 2) (parcel hax' 1)) (self (H := G) (t := u i) 1))
        exact send (send hdel4 (hu_spec i).2.2 (k := 2) (by omega)) (hw_spec i).2.2 (k := 1) (by omega)
      exact ⟨W, hW_le, hW_m, hW_win⟩
  have hgrp_win_extra : ∀ i x, grp i x → Solves G (addBoard (grpB i) (single x 1)) r := fun i x hx => by
    obtain ⟨W, hle, _, hwin⟩ := hgrp_win_extra_cost6 i x hx
    exact delivers_mono G (fun v => by dsimp only [addBoard]; have := hle v; omega) hwin
  have hgrpB_le : ∀ i, leBoard (grpB i) B := fun i v => by
    dsimp only [grpB]
    by_cases h1 : grp i v
    · simp [h1]
    by_cases h2 : v = u i
    · subst v; have := (hu_spec i).2.1; simp [h1]; omega
    · simp [h1, h2]
  -- Local structure: `u_inj`, no cross-`D_2` edge from `P_i`, no edge between `P_i` and `P_j`!
  have hno_cross_D2 : ∀ i x z, grp i x → L.d z = 2 → G.adj x z → z = u i := by
    intro i x z hx hdz hxz
    apply Classical.byContradiction; intro hne_u
    have hBz_odd := hff x z hx.1 hxz
    have hBz1 : B z = 1 := by
      have : B z < 2 := Nat.lt_of_not_ge fun h2 => by have := (hgeom z h2).1; omega
      omega
    obtain ⟨w', hzw', hdw'⟩ := L.down z (by omega)
    have hdw'1 : L.d w' = 1 := by omega
    have hw'r := adj_r_of_d1 hdw'1
    by_cases hBw' : 1 ≤ B w'
    · -- `x(2) → z(1) → w'(1) → r` costs 4 ≤ 8!
      have hxz_ne : x ≠ z := fun q => G.irrefl x (q ▸ hxz)
      have hxw'_ne : x ≠ w' := fun q => by have := (hgeom x hx.1).1; rw [q] at this; omega
      have hzw'_ne : z ≠ w' := fun q => G.irrefl z (q ▸ hzw')
      let W := addBoard (addBoard (single x 2) (single z 1)) (single w' 1)
      have hle : leBoard W B := fun v => by
        dsimp only [W, addBoard, single]
        by_cases h1 : v = x
        · subst v; simp [hxz_ne, hxw'_ne]; omega
        by_cases h2 : v = z
        · subst v; simp [h1, hzw'_ne]; omega
        by_cases h3 : v = w'
        · subst v; simp [h1, h2]; omega
        · simp [h1, h2, h3]
      have hm : mass G W ≤ 8 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega
      exact hno8 W hle hm (win_cost4 hxz hzw' hw'r)
    · have hBw'0 : B w' = 0 := by omega
      obtain ⟨j, hj⟩ := (hw_iff w').mp ⟨hdw'1, hBw'0⟩
      subst hj
      by_cases hij : j = i
      · subst j
        -- `x(2) → z(1) → w i` + `x'(2) → u i(1) → w i` costs 6 ≤ 8!
        obtain ⟨x', hx', hsp⟩ := hgrp_split i x hx
        have hax' : G.adj x' (u i) := hu_eq_grp i x' hx' ▸ (hgeom x' hx'.1).2.1
        have hdel1 : Delivers G (addBoard (single x 2) (single z 1)) (w i) 1 :=
          send (plus (parcel hxz 1) (self (H := G) (t := z) 1)) hzw' (k := 1) (by omega)
        have hdel2 : Delivers G (addBoard (single x' 2) (single (u i) 1)) (w i) 1 :=
          send (plus (parcel hax' 1) (self (H := G) (t := u i) 1)) (hu_spec i).2.2 (k := 1) (by omega)
        let W := addBoard (addBoard (single x 2) (single z 1)) (addBoard (single x' 2) (single (u i) 1))
        have hle : leBoard W B := fun v => by
          have hsv := hsp v
          dsimp only [W, addBoard, single] at hsv ⊢
          by_cases hvz : v = z
          · subst v
            have hnz : ¬ grp i z := fun q => by have := (hgeom z q.1).1; omega
            rw [if_neg hnz] at hsv; simp [hne_u]; omega
          by_cases hvu : v = u i
          · subst v
            have hnu : ¬ grp i (u i) := fun q => by have := (hgeom (u i) q.1).1; have := (hu_spec i).1; omega
            rw [if_neg hnu] at hsv; have := (hu_spec i).2.1; simp [hvz]; omega
          · simp only [if_neg hvz, if_neg hvu, Nat.add_zero]
            by_cases hg : grp i v
            · rw [if_pos hg] at hsv; exact hsv
            · rw [if_neg hg] at hsv; omega
        have hm : mass G W ≤ 8 := by
          dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
        exact hno8 W hle hm (send (plus hdel1 hdel2) (hw_spec i).2.2 (k := 1) (by omega))
      · by_cases hzu : z = u j
        · -- `x(2) → u j` + `grpB j` costs `2 + 5 = 7 ≤ 8`!
          subst hzu
          obtain ⟨y, hy⟩ := hgrp_ne j
          obtain ⟨y', hy', hsp⟩ := hgrp_split j y hy
          have hay : G.adj y (u j) := hu_eq_grp j y hy ▸ (hgeom y hy.1).2.1
          have hay' : G.adj y' (u j) := hu_eq_grp j y' hy' ▸ (hgeom y' hy'.1).2.1
          let W := addBoard (addBoard (single x 2) (addBoard (single y 2) (single y' 2))) (single (u j) 1)
          have hle : leBoard W B := fun v => by
            have hsv := hsp v; dsimp only [W, addBoard, single] at hsv ⊢
            by_cases h1 : v = x
            · subst v
              have hnx : ¬ grp j x := fun q => hij (hgrp_disj j i x q hx)
              have hxu : x ≠ u j := fun q => G.irrefl x (q ▸ hxz)
              rw [if_neg hnx] at hsv; simp [hxu]; omega
            by_cases h2 : v = u j
            · subst v
              have hnu : ¬ grp j (u j) := fun q => by have := (hgeom (u j) q.1).1; have := (hu_spec j).1; omega
              rw [if_neg hnu] at hsv; have := (hu_spec j).2.1; simp [h1]; omega
            · simp only [if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
              by_cases hg : grp j v
              · rw [if_pos hg] at hsv; exact hsv
              · rw [if_neg hg] at hsv; omega
          have hm : mass G W ≤ 8 := by
            dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
          have hdel4 : Delivers G W (u j) 4 :=
            plus (plus (parcel hxz 1) (plus (parcel hay 1) (parcel hay' 1))) (self (H := G) (t := u j) 1)
          exact hno8 W hle hm (send (send hdel4 (hu_spec j).2.2 (k := 2) (by omega)) (hw_spec j).2.2 (k := 1) (by omega))
        · -- `x(2) → z(1) → w j` + `y(2) → u j(1) → w j` costs 6 ≤ 8!
          obtain ⟨y, hy⟩ := hgrp_ne j
          have hay : G.adj y (u j) := hu_eq_grp j y hy ▸ (hgeom y hy.1).2.1
          have hxy : x ≠ y := fun q => hij (hgrp_disj j i x (q ▸ hy) hx)
          have hxz_ne : x ≠ z := fun q => G.irrefl x (q ▸ hxz)
          have hxu : x ≠ u j := fun q => by have := (hgeom x hx.1).1; have := (hu_spec j).1; rw [q] at *; omega
          have hyz : y ≠ z := fun q => by have := (hgeom y hy.1).1; rw [q] at *; omega
          have hyu : y ≠ u j := fun q => by have := (hgeom y hy.1).1; have := (hu_spec j).1; rw [q] at *; omega
          let W := addBoard (addBoard (single x 2) (single z 1)) (addBoard (single y 2) (single (u j) 1))
          have hle : leBoard W B := fun v => by
            dsimp only [W, addBoard, single]
            by_cases h1 : v = x
            · subst v; simp [hxz_ne, hxy, hxu]; omega
            by_cases h2 : v = z
            · subst v; simp [h1, hyz.symm, hzu]; omega
            by_cases h3 : v = y
            · subst v; simp [h1, h2, hyu]; omega
            by_cases h4 : v = u j
            · subst v; have := (hu_spec j).2.1; simp [h1, h2, h3]; omega
            · simp [h1, h2, h3, h4]
          have hm : mass G W ≤ 8 := by
            dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
          have hd1 := send (plus (parcel hxz 1) (self (H := G) (t := z) 1)) hzw' (k := 1) (by omega)
          have hd2 := send (plus (parcel hay 1) (self (H := G) (t := u j) 1)) (hu_spec j).2.2 (k := 1) (by omega)
          exact hno8 W hle hm (send (plus hd1 hd2) (hw_spec j).2.2 (k := 1) (by omega))
  have hu_inj : ∀ i j, u i = u j → i = j := fun i j heq => by
    obtain ⟨x, hx⟩ := hgrp_ne i
    have hax : G.adj x (u j) := heq ▸ (hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1)
    have h1 : u j = u i := hno_cross_D2 i x (u j) hx (hu_spec j).1 hax
    apply Classical.byContradiction; intro hne
    obtain ⟨y, hy⟩ := hgrp_ne j
    obtain ⟨y', hy', hsp⟩ := hgrp_split j y hy
    have hay : G.adj y (u j) := hu_eq_grp j y hy ▸ (hgeom y hy.1).2.1
    have hay' : G.adj y' (u j) := hu_eq_grp j y' hy' ▸ (hgeom y' hy'.1).2.1
    let W := addBoard (addBoard (single x 2) (addBoard (single y 2) (single y' 2))) (single (u j) 1)
    have hle : leBoard W B := fun v => by
      have hsv := hsp v; dsimp only [W, addBoard, single] at hsv ⊢
      by_cases h1 : v = x
      · subst v
        have hnx : ¬ grp j x := fun q => hne (hgrp_disj i j x hx q)
        have hxu : x ≠ u j := fun q => G.irrefl x (q ▸ hax)
        rw [if_neg hnx] at hsv; simp [hxu]; omega
      by_cases h2 : v = u j
      · subst v
        have hnu : ¬ grp j (u j) := fun q => by have := (hgeom (u j) q.1).1; have := (hu_spec j).1; omega
        rw [if_neg hnu] at hsv; have := (hu_spec j).2.1; simp [h1]; omega
      · simp only [if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
        by_cases hg : grp j v
        · rw [if_pos hg] at hsv; exact hsv
        · rw [if_neg hg] at hsv; omega
    have hm : mass G W ≤ 8 := by
      dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
    have hd4 : Delivers G W (u j) 4 :=
      plus (plus (parcel hax 1) (plus (parcel hay 1) (parcel hay' 1))) (self (H := G) (t := u j) 1)
    exact hno8 W hle hm (send (send hd4 (hu_spec j).2.2 (k := 2) (by omega)) (hw_spec j).2.2 (k := 1) (by omega))
  -- No edge between `P_i` and `P_j` (`i ≠ j`)!
  have hno_grp_edge : ∀ i j x y, i ≠ j → grp i x → grp j y → ¬ G.adj x y := by
    intro i j x y hij hx hy hadj
    obtain ⟨W, hW_le, hW_m, hW_win⟩ := hgrp_win_extra_cost6 j y hy
    let W' := addBoard (single x 2) W
    have hle : leBoard W' B := fun v => by
      have hwv := hW_le v; have hbv := hgrpB_le j v
      dsimp only [W', addBoard, single, grpB] at hwv ⊢
      by_cases hvx : v = x
      · subst v
        have hnx : ¬ grp j x := fun q => hij (hgrp_disj i j x hx q)
        have hxu : x ≠ u j := fun q => by have := (hgeom x hx.1).1; have := (hu_spec j).1; rw [q] at *; omega
        simp only [if_neg hnx, if_neg hxu] at hwv; simp; omega
      · simp only [if_neg hvx, Nat.zero_add]; exact Nat.le_trans hwv hbv
    have hm : mass G W' ≤ 8 := by dsimp only [W']; rw [mass_add, mass_single]; omega
    have hwin : Solves G W' r := by
      obtain ⟨E1, hr1, hE1⟩ := parcel hadj 1
      have hr : Reach G W' (addBoard E1 W) := reach_add_right G W hr1
      have hle2 : leBoard (addBoard W (single y 1)) (addBoard E1 W) := fun v => by
        dsimp only [addBoard, single]; by_cases h : v = y
        · subst v; simp; omega
        · simp [h]
      obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle2 hW_win
      exact ⟨E2, reach_trans hr hr2, hE2⟩
    exact hno8 W' hle hm hwin
  -- Common neighbor via `Saves` (`Covers.wins`) for ANY `x ∈ P_i`, `y ∈ P_j` (`i ≠ j`)!
  have hcommon : ∀ i j x y, i ≠ j → grp i x → grp j y →
      ∃ v, G.adj x v ∧ G.adj y v ∧ L.d v = 3 ∧ B v = 1 := by
    intro i j x y hij hx hy
    have hxy : x ≠ y := fun q => hij (hgrp_disj i j x hx (q ▸ hy))
    have hex : ∃ v, G.adj x v ∧ G.adj y v := by
      apply Classical.byContradiction; intro no
      let Q : Board V := addBoard (single x 1) (single y 1)
      have hQm : mass G Q = 2 := by dsimp only [Q]; rw [mass_add, mass_single, mass_single]
      have hSaves : Saves G (fun _ => 0) B Q := by
        refine ⟨fun v => by
            dsimp only [Q, addBoard, single]
            by_cases h1 : v = x
            · subst v; simp [hxy]
            by_cases h2 : v = y
            · subst v; simp [h1]
            · simp [h1, h2],
          ?_, ?_, ?_⟩
        · intro v hv
          have hmem : v = x ∨ v = y := by
            dsimp only [Q, addBoard, single] at hv
            by_cases h1 : v = x
            · exact Or.inl h1
            by_cases h2 : v = y
            · exact Or.inr h2
            · simp [h1, h2] at hv
          rcases hmem with rfl | rfl
          · exact hx.1
          · exact hy.1
        · intro v z hv hadj
          have hmem : v = x ∨ v = y := by
            dsimp only [Q, addBoard, single] at hv
            by_cases h1 : v = x
            · exact Or.inl h1
            by_cases h2 : v = y
            · exact Or.inr h2
            · simp [h1, h2] at hv
          rcases hmem with rfl | rfl
          · exact hff v z hx.1 hadj
          · exact hff v z hy.1 hadj
        · intro a b v ha hb hav hbv
          have hma : a = x ∨ a = y := by
            dsimp only [Q, addBoard, single] at ha
            by_cases h1 : a = x
            · exact Or.inl h1
            by_cases h2 : a = y
            · exact Or.inr h2
            · simp [h1, h2] at ha
          have hmb : b = x ∨ b = y := by
            dsimp only [Q, addBoard, single] at hb
            by_cases h1 : b = x
            · exact Or.inl h1
            by_cases h2 : b = y
            · exact Or.inr h2
            · simp [h1, h2] at hb
          rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl
          · rfl
          · exact (no ⟨v, hav, hbv⟩).elim
          · exact (no ⟨v, hbv, hav⟩).elim
          · rfl
      have hmassB := mass_eq_two_pairSum_add_odd G B
      have hcov : Covers G r p B := Or.inr (Or.inl ⟨B, Q, .refl _, hSaves, by omega⟩)
      exact bad (Covers.wins up hcov big)
    obtain ⟨v, hxv, hyv⟩ := hex
    have hdv3 : L.d v = 3 := by
      have hbd := L.bound v
      have hge2 : 2 ≤ L.d v := by have := hlip x v hxv; have := (hgeom x hx.1).1; omega
      by_cases h2 : L.d v = 2
      · have h1 := hno_cross_D2 i x v hx h2 hxv
        have h2' := hno_cross_D2 j y v hy h2 hyv
        exact (hij (hu_inj i j (h1.symm.trans h2'))).elim
      · omega
    have hBv_odd := hff x v hx.1 hxv
    have hBv1 : B v = 1 := by
      apply Nat.le_antisymm _ (by omega)
      apply Nat.le_of_not_gt; intro h2
      obtain ⟨m, hm⟩ := hgrp_cover v h2
      by_cases hmi : m = i
      · subst m; exact hno_grp_edge j i y v hij.symm hy hm hyv
      · exact hno_grp_edge i m x v (Ne.symm hmi) hx hm hxv
    exact ⟨v, hxv, hyv, hdv3, hBv1⟩
  -- Helper: given `x` with `G.adj x v` (`B v = 1, L.d v = 3`), `y ∈ grp j` with `G.adj y v`,
  -- `single x 2 + single v 1 + grpB j` solves `r`!
  have hwin_via : ∀ (j : Fin 3) (x y v : V), grp j y → G.adj x v → G.adj y v →
      Solves G (addBoard (addBoard (single x 2) (single v 1)) (grpB j)) r := by
    intro j x y v hy hxv hyv
    have hdel : Delivers G (addBoard (single x 2) (single v 1)) y 1 :=
      send (plus (parcel hxv 1) (self (H := G) (t := v) 1)) (G.symm hyv) (k := 1) (by omega)
    obtain ⟨E1, hr1, hE1⟩ := hdel
    have hr : Reach G (addBoard (addBoard (single x 2) (single v 1)) (grpB j)) (addBoard E1 (grpB j)) :=
      reach_add_right G (grpB j) hr1
    have hle : leBoard (addBoard (grpB j) (single y 1)) (addBoard E1 (grpB j)) := fun z => by
      dsimp only [addBoard, single]; by_cases h : z = y
      · subst z; simp; omega
      · simp [h]
    obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle (hgrp_win_extra j y hy)
    exact ⟨E2, reach_trans hr hr2, hE2⟩
  -- Single vertex `v₀` adjacent to EVERY `x` in `P_0 ∪ P_1 ∪ P_2`!
  have hcommon_all_third : ∀ (i j m : Fin 3) (a b v : V),
      i ≠ j → m ≠ i → m ≠ j → grp i a → grp j b → G.adj a v → G.adj b v → L.d v = 3 → B v = 1 →
      ∀ z, grp m z → G.adj z v := by
    intro i j m a b v hij hmi hmj ha hb hav hbv hdv hBv z hz
    apply Classical.byContradiction; intro hnot_adj
    obtain ⟨a', ha', hsp⟩ := hgrp_split i a ha
    obtain ⟨v', ha'v', hzv', hdv', hBv'⟩ := hcommon i m a' z hmi.symm ha' hz
    have hvne : v ≠ v' := fun q => hnot_adj (q ▸ hzv')
    let W1 := addBoard (addBoard (single a 2) (single v 1)) (grpB j)
    let W2 := addBoard (addBoard (single a' 2) (single v' 1)) (grpB m)
    have hw1 := hwin_via j a b v hb hav hbv
    have hw2 := hwin_via m a' z v' hz ha'v' hzv'
    have hle : leBoard (addBoard W1 W2) B := fun q => by
      have hsq := hsp q; dsimp only [W1, W2, grpB, addBoard, single] at hsq ⊢
      have hnv : ∀ t, ¬ grp t v := fun t ht => by have := ht.1; omega
      have hnv' : ∀ t, ¬ grp t v' := fun t ht => by have := ht.1; omega
      have hv_ne_u : ∀ t, v ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      have hv'_ne_u : ∀ t, v' ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      by_cases h1 : grp i q
      · have hnj : ¬ grp j q := fun h => hij (hgrp_disj i j q h1 h)
        have hnm : ¬ grp m q := fun h => hmi (hgrp_disj m i q h h1)
        have hqv : q ≠ v := fun h => hnv i (h ▸ h1)
        have hqv' : q ≠ v' := fun h => hnv' i (h ▸ h1)
        have hquj : q ≠ u j := fun h => by have := (hgeom q h1.1).1; have := (hu_spec j).1; rw [h] at *; omega
        have hqum : q ≠ u m := fun h => by have := (hgeom q h1.1).1; have := (hu_spec m).1; rw [h] at *; omega
        rw [if_pos h1] at hsq
        simp only [if_neg hqv, if_neg hqv', if_neg hnj, if_neg hnm, if_neg hquj, if_neg hqum]; omega
      · rw [if_neg h1] at hsq
        have hqa : q ≠ a := fun h => h1 (h ▸ ha)
        have hqa' : q ≠ a' := fun h => h1 (h ▸ ha')
        simp only [if_neg hqa, if_neg hqa', Nat.zero_add]
        by_cases hqv : q = v
        · subst q; simp [hvne, hnv, hv_ne_u]; omega
        by_cases hqv' : q = v'
        · subst q; simp [hqv, hnv', hv'_ne_u]; omega
        simp only [if_neg hqv, if_neg hqv', Nat.zero_add]
        by_cases hgj : grp j q
        · have hnm : ¬ grp m q := fun h => hmj (hgrp_disj m j q h hgj)
          have hqum : q ≠ u m := fun h => by have := (hgeom q hgj.1).1; have := (hu_spec m).1; rw [h] at *; omega
          simp [hgj, hnm, hqum]
        by_cases hgm : grp m q
        · have hquj : q ≠ u j := fun h => by have := (hgeom q hgm.1).1; have := (hu_spec j).1; rw [h] at *; omega
          simp [hgj, hgm, hquj]
        by_cases hquj : q = u j
        · subst q; have hne_u : u j ≠ u m := fun h => hmj (hu_inj m j h.symm)
          have := (hu_spec j).2.1; simp [hgj, hgm, hne_u]; omega
        by_cases hqum : q = u m
        · subst q; have := (hu_spec m).2.1; simp [hgj, hgm, hquj]; omega
        · simp [hgj, hgm, hquj, hqum]
    exact hfail2 (delivers_mono G hle (plus hw1 hw2))
  obtain ⟨a0, ha0⟩ := hgrp_ne 0
  obtain ⟨b0, hb0⟩ := hgrp_ne 1
  obtain ⟨c0, hc0⟩ := hgrp_ne 2
  obtain ⟨v₀, ha0v, hb0v, hdv0, hBv0⟩ := hcommon 0 1 a0 b0 (by decide) ha0 hb0
  have hv0_p2 : ∀ z, grp 2 z → G.adj z v₀ :=
    hcommon_all_third 0 1 2 a0 b0 v₀ (by decide) (by decide) (by decide) ha0 hb0 ha0v hb0v hdv0 hBv0
  have hc0v : G.adj c0 v₀ := hv0_p2 c0 hc0
  have hv0_p0 : ∀ z, grp 0 z → G.adj z v₀ :=
    hcommon_all_third 1 2 0 b0 c0 v₀ (by decide) (by decide) (by decide) hb0 hc0 hb0v hc0v hdv0 hBv0
  have hv0_p1 : ∀ z, grp 1 z → G.adj z v₀ :=
    hcommon_all_third 0 2 1 a0 c0 v₀ (by decide) (by decide) (by decide) ha0 hc0 ha0v hc0v hdv0 hBv0
  have hv0_all : ∀ i x, grp i x → G.adj x v₀ := fun i x hx => by
    match i with
    | ⟨0, _⟩ => exact hv0_p0 x hx
    | ⟨1, _⟩ => exact hv0_p1 x hx
    | ⟨2, _⟩ => exact hv0_p2 x hx
  -- Components `Q i` in `H := off G Ban`!
  let Ban (a : V) : Prop := a = r ∨ a = v₀ ∨ ∃ t : Fin 3, a = w t
  let H := off G Ban
  have hnotBan_odd : ∀ z, ¬ Ban z → B z % 2 = 1 := fun z hnb => by
    by_cases hev : B z % 2 = 0
    · rcases (heven_iff z).mp hev with rfl | ⟨t, rfl⟩
      · exact (hnb (Or.inl rfl)).elim
      · exact (hnb (Or.inr (Or.inr ⟨t, rfl⟩))).elim
    · omega
  have hu_notBan : ∀ i, ¬ Ban (u i) := fun i hb => by
    have h2 := (hu_spec i).1
    rcases hb with h | h | ⟨t, h⟩
    · rw [h] at h2; have := L.zero; omega
    · rw [h] at h2; omega
    · rw [h] at h2; have := (hw_spec t).1; omega
  have hgrp_notBan : ∀ i x, grp i x → ¬ Ban x := fun i x hx hb => by
    have h3 := (hgeom x hx.1).1
    rcases hb with rfl | rfl | ⟨t, rfl⟩
    · have := L.zero; omega
    · have := hx.1; omega
    · have := (hw_spec t).1; omega
  have hgrp_in_Q : ∀ i x, grp i x → ∃ l, WalkLen H (u i) x l := fun i x hx =>
    ⟨1, .step ⟨G.symm (hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1), hu_notBan i, hgrp_notBan i x hx⟩ (.refl x)⟩
  -- Fact 4.1: `Q i` and `Q j` (`i ≠ j`) are disjoint!
  have hQ_disj : ∀ i j z, (∃ l, WalkLen H (u i) z l) → (∃ l, WalkLen H (u j) z l) → i = j := by
    intro i j z ⟨l1, hw1⟩ ⟨l2, hw2⟩
    apply Classical.byContradiction; intro hij
    let S (a : V) : Prop := grp i a
    let T (a : V) : Prop := ∃ t : Fin 3, t ≠ i ∧ (grp t a ∨ a = u t)
    have hex_w : ∃ l a b, S a ∧ T b ∧ WalkLen H a b l := by
      obtain ⟨xi, hxi⟩ := hgrp_ne i
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      exact ⟨l0 + l1 + l2, xi, u j, hxi, ⟨j, Ne.symm hij, Or.inr rfl⟩,
        walkLen_trans (walkLen_trans (walkLen_symm hwi) hw1) (walkLen_symm hw2)⟩
    obtain ⟨xi, y, Int, _, hxi, ⟨j', hj'i, hy⟩, hInt_spec, hdel_H⟩ := shortest_walk_delivers S T hex_w
    have hdel_G : Delivers G (fun v => if v = xi then 2 else if Int v then 1 else 0) y 1 := by
      obtain ⟨E, hre, hE⟩ := hdel_H
      exact ⟨E, reach_sub (H := H) (K := G) (fun _ _ h => h.1) hre, hE⟩
    obtain ⟨m, hmi, hmj'⟩ := fin3_third i j' hj'i.symm
    obtain ⟨xi', hxi', hsp⟩ := hgrp_split i xi hxi
    obtain ⟨zm, hzm⟩ := hgrp_ne m
    -- Win 1: `xi(2) + Int(1) → y` + `grpB j'` wins `r`!
    have hwin1 : Solves G (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (grpB j')) r := by
      obtain ⟨E1, hr1, hE1⟩ := hdel_G
      have hr := reach_add_right G (grpB j') hr1
      have hle : leBoard (addBoard (grpB j') (single y 1)) (addBoard E1 (grpB j')) := fun v => by
        dsimp only [addBoard, single]; by_cases h : v = y
        · subst v; simp; omega
        · simp [h]
      have hwy : Solves G (addBoard (grpB j') (single y 1)) r := by
        rcases hy with hy_grp | rfl
        · exact hgrp_win_extra j' y hy_grp
        · exact hgrp_win_extra_u j'
      obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle hwy
      exact ⟨E2, reach_trans hr hr2, hE2⟩
    -- Win 2: `xi'(2) → v₀(1) → zm` + `grpB m` wins `r`!
    have hwin2 := hwin_via m xi' zm v₀ hzm (hv0_all i xi' hxi') (hv0_all m zm hzm)
    -- Disjointness: `Win 1 + Win 2 ≤ B`!
    have hInt_notBan : ∀ v, Int v → ¬ Ban v := fun v hv => by
      obtain ⟨hvx, _, _, _, ⟨l1, hw1⟩, _⟩ := hInt_spec v hv
      cases hw1 with
      | refl => exact (hvx rfl).elim
      | step e rest =>
        cases rest with
        | refl => exact e.2.2
        | step e2 rest2 =>
          -- last vertex of any nonempty walk in `H` has `¬ Ban`
          have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
            intro n; induction n with
            | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
            | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
          exact hend (.step e2 rest2)
    have hle_all : leBoard (addBoard
        (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (grpB j'))
        (addBoard (addBoard (single xi' 2) (single v₀ 1)) (grpB m))) B := fun v => by
      have hsv := hsp v; dsimp only [grpB, addBoard, single] at hsv ⊢
      have hnv0 : ∀ t, ¬ grp t v₀ := fun t ht => by have := ht.1; omega
      have hv0u : ∀ t, v₀ ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      by_cases hgi : grp i v
      · have hnj' : ¬ grp j' v := fun q => hj'i (hgrp_disj j' i v q hgi)
        have hnm : ¬ grp m v := fun q => hmi (hgrp_disj m i v q hgi)
        have hv_ne_v0 : v ≠ v₀ := fun q => hnv0 i (q ▸ hgi)
        have hvu_j' : v ≠ u j' := fun q => by have := (hgeom v hgi.1).1; have := (hu_spec j').1; rw [q] at *; omega
        have hvu_m : v ≠ u m := fun q => by have := (hgeom v hgi.1).1; have := (hu_spec m).1; rw [q] at *; omega
        have hnInt : ¬ Int v := fun q => (hInt_spec v q).2.2.1 hgi
        rw [if_pos hgi] at hsv
        simp only [if_neg hnInt, if_neg hnj', if_neg hvu_j', if_neg hv_ne_v0, if_neg hnm, if_neg hvu_m]
        by_cases hvx : v = xi <;> by_cases hvx' : v = xi' <;> simp [hvx, hvx'] at hsv ⊢ <;> omega
      · rw [if_neg hgi] at hsv
        have hvx : v ≠ xi := fun q => hgi (q ▸ hxi)
        have hvx' : v ≠ xi' := fun q => hgi (q ▸ hxi')
        simp only [if_neg hvx, if_neg hvx', Nat.zero_add]
        by_cases hv0 : v = v₀
        · subst v; have hnInt : ¬ Int v₀ := fun q => hInt_notBan v₀ q (Or.inr (Or.inl rfl))
          simp [hnInt, hnv0, hv0u]; omega
        simp only [if_neg hv0, Nat.zero_add]
        by_cases hIntv : Int v
        · have hnb := hInt_notBan v hIntv
          have hnt := (hInt_spec v hIntv).2.2.2.1
          have hnj' : ¬ grp j' v := fun q => hnt ⟨j', hj'i, Or.inl q⟩
          have hvuj' : v ≠ u j' := fun q => hnt ⟨j', hj'i, Or.inr q⟩
          have hnm : ¬ grp m v := fun q => hnt ⟨m, hmi, Or.inl q⟩
          have hvum : v ≠ u m := fun q => hnt ⟨m, hmi, Or.inr q⟩
          have hodd := hnotBan_odd v hnb
          simp [hIntv, hnj', hvuj', hnm, hvum]; omega
        · simp only [if_neg hIntv, Nat.zero_add]
          by_cases hgj' : grp j' v
          · have hnm : ¬ grp m v := fun q => hmj' (hgrp_disj m j' v q hgj')
            have hvum : v ≠ u m := fun q => by have := (hgeom v hgj'.1).1; have := (hu_spec m).1; rw [q] at *; omega
            simp [hgj', hnm, hvum]
          by_cases hgm : grp m v
          · have hvuj' : v ≠ u j' := fun q => by have := (hgeom v hgm.1).1; have := (hu_spec j').1; rw [q] at *; omega
            simp [hgj', hgm, hvuj']
          by_cases hvuj' : v = u j'
          · subst v; have hne_u : u j' ≠ u m := fun q => hmj' (hu_inj m j' q.symm)
            have := (hu_spec j').2.1; simp [hgj', hgm, hne_u]; omega
          by_cases hvum : v = u m
          · subst v; have := (hu_spec m).2.1; simp [hgj', hgm, hvuj']; omega
          · simp [hgj', hgm, hvuj', hvum]
    exact hfail2 (delivers_mono G hle_all (plus hwin1 hwin2))
  -- Fact 4.2: No vertex of `Q i` is adjacent to `r`!
  have hQ_no_r : ∀ i z, (∃ l, WalkLen H (u i) z l) → ¬ G.adj z r := by
    intro i z ⟨lz, hwz⟩ hzr
    let S (a : V) : Prop := grp i a
    let T (a : V) : Prop := ¬ Ban a ∧ G.adj a r
    have hz_notBan : ¬ Ban z := by
      cases hwz with
      | refl => exact hu_notBan i
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hex_w : ∃ l a b, S a ∧ T b ∧ WalkLen H a b l := by
      obtain ⟨xi, hxi⟩ := hgrp_ne i
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      exact ⟨l0 + lz, xi, z, hxi, ⟨hz_notBan, hzr⟩, walkLen_trans (walkLen_symm hwi) hwz⟩
    obtain ⟨xi, y, Int, _, hxi, ⟨hy_nb, hyr⟩, hInt_spec, hdel_H⟩ := shortest_walk_delivers S T hex_w
    have hdel_G : Delivers G (fun v => if v = xi then 2 else if Int v then 1 else 0) y 1 := by
      obtain ⟨E, hre, hE⟩ := hdel_H
      exact ⟨E, reach_sub (H := H) (K := G) (fun _ _ h => h.1) hre, hE⟩
    -- `y` is in `Q i` (reachable from `xi`, which is in `Q i`) and `y ≠ xi` (since `L.d xi = 3`, `G.adj y r → L.d y = 1`)!
    have hxy_ne : xi ≠ y := fun q => by
      subst q; have := hlip xi r hyr; have := L.zero; have := (hgeom xi hxi.1).1; omega
    have hdy1 : L.d y = 1 := by
      have := hlip y r hyr; have h0 := L.zero
      have hyr_ne : y ≠ r := fun q => G.irrefl y (q ▸ hyr)
      have h0' : L.d y ≠ 0 := fun q => hyr_ne (d0_iff.mp q)
      omega
    obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i :=
      if h : i = 0 then ⟨1, by rw [h]; decide⟩ else ⟨0, Ne.symm h⟩
    obtain ⟨m, hmi, hmj⟩ := fin3_third i j hji.symm
    obtain ⟨yj, hyj⟩ := hgrp_ne j
    obtain ⟨zm, hzm⟩ := hgrp_ne m
    have hwin1 : Solves G (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1)) r :=
      send (plus hdel_G (self (H := G) (t := y) 1)) hyr (k := 1) (by omega)
    have hwin2 := hwin_via m yj zm v₀ hzm (hv0_all j yj hyj) (hv0_all m zm hzm)
    have hInt_in_Qi : ∀ v, Int v → ∃ l, WalkLen H (u i) v l := fun v hv => by
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      obtain ⟨l1, hw1⟩ := (hInt_spec v hv).2.2.2.2.1
      exact ⟨l0 + l1, walkLen_trans hwi hw1⟩
    have hInt_notBan : ∀ v, Int v → ¬ Ban v := fun v hv => by
      obtain ⟨hvx, _, _, _, ⟨l1, hw1⟩, _⟩ := hInt_spec v hv
      cases hw1 with
      | refl => exact (hvx rfl).elim
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hle_all : leBoard (addBoard
        (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1))
        (addBoard (addBoard (single yj 2) (single v₀ 1)) (grpB m))) B := fun v => by
      dsimp only [grpB, addBoard, single]
      have hnv0 : ∀ t, ¬ grp t v₀ := fun t ht => by have := ht.1; omega
      have hv0u : ∀ t, v₀ ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      have hy_not_grp : ∀ t, ¬ grp t y := fun t ht => by have := (hgeom y ht.1).1; omega
      have hy_ne_u : ∀ t, y ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      have hy_ne_v0 : y ≠ v₀ := fun q => by rw [q] at hdy1; omega
      by_cases hvxi : v = xi
      · subst v
        have hne_yj : xi ≠ yj := fun q => hji (hgrp_disj j i xi (q ▸ hyj) hxi)
        have hnm : ¬ grp m xi := fun q => hmi (hgrp_disj m i xi q hxi)
        have hv_ne_v0 : xi ≠ v₀ := fun q => hnv0 i (q ▸ hxi)
        have hvu_m : xi ≠ u m := fun q => by have := (hgeom xi hxi.1).1; have := (hu_spec m).1; rw [q] at *; omega
        simp [hxy_ne, hne_yj, hv_ne_v0, hnm, hvu_m]; omega
      by_cases hvy : v = y
      · subst v
        have hnInt : ¬ Int y := fun q => (hInt_spec y q).2.1 rfl
        have hne_yj : y ≠ yj := fun q => hy_not_grp j (q ▸ hyj)
        have hodd := hnotBan_odd y hy_nb
        simp [hvxi, hnInt, hne_yj, hy_ne_v0, hy_not_grp, hy_ne_u]; omega
      simp only [if_neg hvxi, if_neg hvy, Nat.add_zero]
      by_cases hIntv : Int v
      · have hqi := hInt_in_Qi v hIntv
        have hnb := hInt_notBan v hIntv
        have hne_yj : v ≠ yj := fun q => hji (hQ_disj j i v (q ▸ hgrp_in_Q j yj hyj) hqi)
        have hnm : ¬ grp m v := fun q => hmi (hQ_disj m i v (hgrp_in_Q m v q) hqi)
        have hvum : v ≠ u m := fun q => hmi (hQ_disj m i v (q ▸ ⟨0, .refl _⟩) hqi)
        have hv0 : v ≠ v₀ := fun q => hnb (Or.inr (Or.inl q))
        have hodd := hnotBan_odd v hnb
        simp [hIntv, hne_yj, hv0, hnm, hvum]; omega
      · simp only [if_neg hIntv, Nat.zero_add]
        by_cases hvyj : v = yj
        · subst v
          have hnm : ¬ grp m yj := fun q => hmj (hgrp_disj m j yj q hyj)
          have hv0 : yj ≠ v₀ := fun q => hnv0 j (q ▸ hyj)
          have hvum : yj ≠ u m := fun q => by have := (hgeom yj hyj.1).1; have := (hu_spec m).1; rw [q] at *; omega
          simp [hv0, hnm, hvum]; omega
        by_cases hv0 : v = v₀
        · subst v; simp [hvyj, hnv0, hv0u]; omega
        simp only [if_neg hvyj, if_neg hv0, Nat.zero_add]
        by_cases hgm : grp m v
        · simp [hgm]
        by_cases hvum : v = u m
        · subst v; have := (hu_spec m).2.1; simp [hgm]; omega
        · simp [hgm, hvum]
    exact hfail2 (delivers_mono G hle_all (plus hwin1 hwin2))
  -- Fact 4.3: For `i ≠ j`, no vertex of `Q i` is adjacent to `w j`!
  have hQ_no_other_w : ∀ i j z, i ≠ j → (∃ l, WalkLen H (u i) z l) → ¬ G.adj z (w j) := by
    intro i j z hij ⟨lz, hwz⟩ hzw
    let S (a : V) : Prop := grp i a
    let T (a : V) : Prop := ¬ Ban a ∧ G.adj a (w j)
    have hz_notBan : ¬ Ban z := by
      cases hwz with
      | refl => exact hu_notBan i
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hex_w : ∃ l a b, S a ∧ T b ∧ WalkLen H a b l := by
      obtain ⟨xi, hxi⟩ := hgrp_ne i
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      exact ⟨l0 + lz, xi, z, hxi, ⟨hz_notBan, hzw⟩, walkLen_trans (walkLen_symm hwi) hwz⟩
    obtain ⟨xi, y, Int, _, hxi, ⟨hy_nb, hyw⟩, hInt_spec, hdel_H⟩ := shortest_walk_delivers S T hex_w
    have hdel_G : Delivers G (fun v => if v = xi then 2 else if Int v then 1 else 0) y 1 := by
      obtain ⟨E, hre, hE⟩ := hdel_H
      exact ⟨E, reach_sub (H := H) (K := G) (fun _ _ h => h.1) hre, hE⟩
    -- Notice `y ≠ xi` (since `L.d xi = 3`, `L.d (w j) = 1`, `G.adj y (w j) → L.d y ≤ 2`)!
    have hdy_le2 : L.d y ≤ 2 := by have := hlip y (w j) hyw; have := (hw_spec j).1; omega
    have hxy_ne : xi ≠ y := fun q => by subst q; have := (hgeom xi hxi.1).1; omega
    -- Since `hdel_H` delivers `1` from `xi` to `y` in `H` on a board supported ONLY on `{xi} ∪ Int`,
    -- and every `v ∈ Int` has `WalkLen H xi v`, if `y ≠ xi` then `y` MUST have a walk from `xi` in `H`!
    -- Actually `hdel_H` starts with mass only on `{xi} ∪ Int` and reaches `y` (`≠ xi, ∉ Int`), so `y` is reachable from `xi` in `H`!
    -- Prove a tiny 5-line helper `walk_of_delivers`? Or even easier: check `G.adj y (w j)` — `y ≠ u j` since if `y = u j`, `Q i` and `Q j` intersect?
    -- Check whether `y = u j` can happen without modifying `shortest_walk_delivers`:
    -- If `y = u j`, `y ∈ Q j` (`⟨0, .refl _⟩`); we still need `y ∈ Q i` to apply `hQ_disj`!
    -- Prove `walk_of_delivers_pos` directly: if `Delivers H B y 1`, `B y = 0`, and `∀ v, 0 < B v → ∃ l, WalkLen H (u i) v l`, then `∃ l, WalkLen H (u i) y l`.
    have hy_in_Qi : ∃ l, WalkLen H (u i) y l := by
      have hreach_prop : ∀ {X Y : Board V}, Reach H X Y →
          (∀ v, 0 < X v → ∃ l, WalkLen H (u i) v l) →
          ∀ v, 0 < Y v → ∃ l, WalkLen H (u i) v l := by
        intro X Y hr
        induction hr with
        | refl => intro h v hv; exact h v hv
        | tail _ hstep ih =>
          intro h v hv
          obtain ⟨a, b, hab, ha2, _, _, hoth⟩ := hstep
          by_cases hvb : v = b
          · subst v
            obtain ⟨l, hwa⟩ := ih h a (by omega)
            exact ⟨l + 1, walkLen_trans hwa (.step hab (.refl _))⟩
          · by_cases hva : v = a
            · subst v; exact ih h a (by omega)
            · rw [hoth v hva hvb] at hv; exact ih h v hv
      obtain ⟨E, hrE, hEy⟩ := hdel_H
      refine hreach_prop hrE (fun v hv => ?_) y (by omega)
      by_cases hvx : v = xi
      · subst v; exact hgrp_in_Q i xi hxi
      · have hIv : Int v := by
          by_cases hc : Int v
          · exact hc
          · simp [hvx, hc] at hv
        obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
        obtain ⟨l1, hw1⟩ := (hInt_spec v hIv).2.2.2.2.1
        exact ⟨l0 + l1, walkLen_trans hwi hw1⟩
    obtain ⟨m, hmi, hmj⟩ := fin3_third i j hij
    obtain ⟨yj, hyj⟩ := hgrp_ne j
    obtain ⟨yj', hyj', hspj⟩ := hgrp_split j yj hyj
    obtain ⟨zm, hzm⟩ := hgrp_ne m
    have hayj : G.adj yj (u j) := hu_eq_grp j yj hyj ▸ (hgeom yj hyj.1).2.1
    -- Win 1: `(xi(2) + Int(1) → y(1) → w j)` + `(yj(2) → u j(1) → w j)` → `2` at `w j` → `1` at `r`!
    have hd_wj1 : Delivers G (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1)) (w j) 1 :=
      send (plus hdel_G (self (H := G) (t := y) 1)) hyw (k := 1) (by omega)
    have hd_wj2 : Delivers G (addBoard (single yj 2) (single (u j) 1)) (w j) 1 :=
      send (plus (parcel hayj 1) (self (H := G) (t := u j) 1)) (hu_spec j).2.2 (k := 1) (by omega)
    have hwin1 : Solves G (addBoard
        (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1))
        (addBoard (single yj 2) (single (u j) 1))) r :=
      send (plus hd_wj1 hd_wj2) (hw_spec j).2.2 (k := 1) (by omega)
    -- Win 2: `yj'(2) → v₀(1) → zm` + `grpB m` → `1` at `r`!
    have hwin2 := hwin_via m yj' zm v₀ hzm (hv0_all j yj' hyj') (hv0_all m zm hzm)
    have hInt_in_Qi : ∀ v, Int v → ∃ l, WalkLen H (u i) v l := fun v hv => by
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      obtain ⟨l1, hw1⟩ := (hInt_spec v hv).2.2.2.2.1
      exact ⟨l0 + l1, walkLen_trans hwi hw1⟩
    have hInt_notBan : ∀ v, Int v → ¬ Ban v := fun v hv => by
      obtain ⟨hvx, _, _, _, ⟨l1, hw1⟩, _⟩ := hInt_spec v hv
      cases hw1 with
      | refl => exact (hvx rfl).elim
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hle_all : leBoard (addBoard
        (addBoard (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1))
          (addBoard (single yj 2) (single (u j) 1)))
        (addBoard (addBoard (single yj' 2) (single v₀ 1)) (grpB m))) B := fun v => by
      have hsv := hspj v; dsimp only [grpB, addBoard, single] at hsv ⊢
      have hnv0 : ∀ t, ¬ grp t v₀ := fun t ht => by have := ht.1; omega
      have hv0u : ∀ t, v₀ ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      have hy_not_grp : ∀ t, ¬ grp t y := fun t ht => by have := (hgeom y ht.1).1; omega
      have hy_ne_uj : y ≠ u j := fun q => hij (hQ_disj i j y hy_in_Qi (q ▸ ⟨0, .refl _⟩))
      have hy_ne_um : y ≠ u m := fun q => hmi (hQ_disj m i y (q ▸ ⟨0, .refl _⟩) hy_in_Qi)
      have hy_ne_v0 : y ≠ v₀ := fun q => hy_nb (Or.inr (Or.inl q))
      by_cases hgj : grp j v
      · have hvxi : v ≠ xi := fun q => hij (hgrp_disj i j v (q ▸ hxi) hgj)
        have hvy : v ≠ y := fun q => hy_not_grp j (q ▸ hgj)
        have hnInt : ¬ Int v := fun q => hij (hQ_disj i j v (hInt_in_Qi v q) (hgrp_in_Q j v hgj))
        have hvuj : v ≠ u j := fun q => by have := (hgeom v hgj.1).1; have := (hu_spec j).1; rw [q] at *; omega
        have hv0 : v ≠ v₀ := fun q => hnv0 j (q ▸ hgj)
        have hnm : ¬ grp m v := fun q => hmj (hgrp_disj m j v q hgj)
        have hvum : v ≠ u m := fun q => by have := (hgeom v hgj.1).1; have := (hu_spec m).1; rw [q] at *; omega
        rw [if_pos hgj] at hsv
        simp only [if_neg hvxi, if_neg hnInt, if_neg hvy, if_neg hvuj, if_neg hv0, if_neg hnm, if_neg hvum]
        by_cases h1 : v = yj <;> by_cases h2 : v = yj' <;> simp [h1, h2] at hsv ⊢ <;> omega
      · rw [if_neg hgj] at hsv
        have hvyj : v ≠ yj := fun q => hgj (q ▸ hyj)
        have hvyj' : v ≠ yj' := fun q => hgj (q ▸ hyj')
        simp only [if_neg hvyj, if_neg hvyj', Nat.zero_add]
        by_cases hvxi : v = xi
        · subst v
          have hvuj : xi ≠ u j := fun q => by have := (hgeom xi hxi.1).1; have := (hu_spec j).1; rw [q] at *; omega
          have hv0 : xi ≠ v₀ := fun q => hnv0 i (q ▸ hxi)
          have hnm : ¬ grp m xi := fun q => hmi (hgrp_disj m i xi q hxi)
          have hvum : xi ≠ u m := fun q => by have := (hgeom xi hxi.1).1; have := (hu_spec m).1; rw [q] at *; omega
          simp [hxy_ne, hvuj, hv0, hnm, hvum]; omega
        by_cases hvy : v = y
        · subst v
          have hnInt : ¬ Int y := fun q => (hInt_spec y q).2.1 rfl
          have hodd := hnotBan_odd y hy_nb
          simp [hvxi, hnInt, hy_ne_uj, hy_ne_v0, hy_not_grp, hy_ne_um]; omega
        simp only [if_neg hvxi, if_neg hvy, Nat.add_zero]
        by_cases hIntv : Int v
        · have hqi := hInt_in_Qi v hIntv
          have hnb := hInt_notBan v hIntv
          have hvuj : v ≠ u j := fun q => hij (hQ_disj i j v hqi (q ▸ ⟨0, .refl _⟩))
          have hv0 : v ≠ v₀ := fun q => hnb (Or.inr (Or.inl q))
          have hnm : ¬ grp m v := fun q => hmi (hQ_disj m i v (hgrp_in_Q m v q) hqi)
          have hvum : v ≠ u m := fun q => hmi (hQ_disj m i v (q ▸ ⟨0, .refl _⟩) hqi)
          have hodd := hnotBan_odd v hnb
          simp [hIntv, hvuj, hv0, hnm, hvum]; omega
        · simp only [if_neg hIntv, Nat.zero_add]
          by_cases hvuj : v = u j
          · subst v
            have hv0 : u j ≠ v₀ := (hv0u j).symm
            have hnm : ¬ grp m (u j) := fun q => by have := (hgeom (u j) q.1).1; have := (hu_spec j).1; omega
            have hvum : u j ≠ u m := fun q => hmj (hu_inj m j q.symm)
            have := (hu_spec j).2.1; simp [hv0, hnm, hvum]; omega
          by_cases hv0 : v = v₀
          · subst v; simp [hvuj, hnv0, hv0u]; omega
          simp only [if_neg hvuj, if_neg hv0, Nat.zero_add]
          by_cases hgm : grp m v
          · simp [hgm]
          by_cases hvum : v = u m
          · subst v; have := (hu_spec m).2.1; simp [hgm]; omega
          · simp [hgm, hvum]
    exact hfail2 (delivers_mono G hle_all (plus hwin1 hwin2))
  exact ⟨{
    L := L
    w := w
    u := u
    v₀ := v₀
    grp := grp
    w_inj := hw_inj
    u_inj := hu_inj
    w_spec := hw_spec
    u_spec := hu_spec
    v0_spec := ⟨hdv0, hBv0⟩
    even_iff := heven_iff
    grp_spec := fun i x hx => ⟨(hgeom x hx.1).1, hx.1, hgrp_odd i x hx,
      hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1, hv0_all i x hx⟩
    grp_cover := hgrp_cover
    grp_disj := hgrp_disj
    grp_nonempty := hgrp_ne
    grp_split := hgrp_split
    grp_win_extra := hgrp_win_extra
    grp_win_extra_u := hgrp_win_extra_u
    Q_disj := hQ_disj
    Q_no_r := hQ_no_r
    Q_no_other_w := hQ_no_other_w
  }⟩

end Seven
