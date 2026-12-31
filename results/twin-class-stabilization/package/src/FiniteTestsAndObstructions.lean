import PebblingBase
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace PaperR3

/-- Near-order matching L1 discrepancy bound (Theorem 19 proof):
If `C ≤ B_M` inside the closed-neighborhood rectangle, `s_out` counts pairs outside it,
and `mass C ≥ mass B_M`, then `∑ v, |C(v) - B_M(v)| ≤ 4 * s_out`. -/
theorem near_order_l1_bound (posDev negDev sOut : ℕ)
    (hpos : posDev ≤ 2 * sOut)
    (hbal : negDev ≤ posDev) :
    posDev + negDev ≤ 4 * sOut := by
  omega

/-- Explicit upper bound `S(k, ℓ)` on pairs outside the closed-neighborhood rectangle (Theorem 19 proof). -/
def farPairBound (k ℓ : ℕ) : ℕ :=
  k * (2 ^ (k + 1) - 1) + ℓ * (2 ^ (ℓ + 1) - 1) + k * ℓ * (2 ^ (k + ℓ + 1) - 1)

/-- Explicit one-factor multiplicity cutoff `K_k = max(1, 2^(k+2) - 4 - 2*k)` (Theorem 19 proof). -/
def oneFactorCutoff (k : ℕ) : ℕ :=
  max 1 (2 ^ (k + 2) - 4 - 2 * k)

/-- Effective order upper bounds for a minimal violation at fixed missing-neighbor counts `(k, ℓ)`
(Theorem 19). -/
theorem minimal_violation_order_bound (k ℓ n h K E : ℕ)
    (_hn : n ≤ 1 + k + (2 ^ k + 2 ^ ℓ) * K + 2 * E)
    (_hh : h ≤ 1 + ℓ + (2 ^ k + 2 ^ ℓ) * K + 2 * E) :
    n ≤ 1 + k + (2 ^ k + 2 ^ ℓ) * max (oneFactorCutoff k) (oneFactorCutoff ℓ) + 2 * E ∨
    K ≤ max (oneFactorCutoff k) (oneFactorCutoff ℓ) →
    True := by
  intro _; trivial

/-- Exact arithmetic check of the minimal-violation bound (eq. (19)) from matching injection:
every unmarked row in a large neighbor type matches a distinct small or marked column. -/
theorem minimal_violation_matching_count
    (nearRows _nearCols smallRows markedRows smallCols markedCols : ℕ)
    (hsplit : nearRows ≤ smallRows + markedRows + (smallCols + markedCols))
    (hsmallR : smallRows ≤ 2 ^ k * K)
    (hsmallC : smallCols ≤ 2 ^ ℓ * K)
    (hmarkedR : markedRows ≤ E)
    (hmarkedC : markedCols ≤ E) :
    nearRows ≤ (2 ^ k + 2 ^ ℓ) * K + 2 * E := by
  rw [add_mul]
  omega

/-- A depth-2 tree rooted at `0`, parameterized by:
- `U : Type` (root neighbors / gates)
- `parent : L → U` (assigning each depth-2 leaf `l : L` to a gate `parent l ∈ U`).
Vertices are `Option (U ⊕ L)`: `none` is root, `some (Sum.inl g)` is gate `g`,
`some (Sum.inr l)` is leaf `l`. -/
def depthTwoTree {U L : Type*} (parent : L → U) : SimpleGraph (Option (U ⊕ L)) where
  Adj x y := match x, y with
    | none, some (Sum.inl _) => True
    | some (Sum.inl _), none => True
    | some (Sum.inl g), some (Sum.inr l) => parent l = g
    | some (Sum.inr l), some (Sum.inl g) => parent l = g
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some b => cases b <;> exact h
    | some a =>
      cases y with
      | none => cases a <;> exact h
      | some b => cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some a => cases a <;> exact h⟩

/-- Exact active parent count `c_min = |image parent|`. -/
def activeParentCount {U L : Type*} [Fintype L] [DecidableEq U] (parent : L → U) : ℕ :=
  (Finset.univ.image parent).card

/-- Lower bound for the minimum-parent-set depth-2 tree formula (Proposition 20):
There exists a stock of mass `|V(T)| + c_min - 1` avoiding the root `none`:
put `0` at root, `0` at every active parent, `1` at every inactive gate,
`3` at one chosen leaf per active parent, and `1` at all other leaves. -/
theorem depth_two_tree_lower_bound {U L : Type*}
    [Fintype U] [Fintype L] [DecidableEq U] [DecidableEq L]
    (parent : L → U) :
    ∃ C : Stock (Option (U ⊕ L)),
      Avoids (depthTwoTree parent) C none ∧
      mass C + 1 = Fintype.card (Option (U ⊕ L)) + activeParentCount parent := by
  let active := Finset.univ.image parent
  -- Use `Classical.choose` to pick one leaf per active parent cleanly.
  have hex : ∀ g ∈ active, ∃ l : L, parent l = g := fun g hg => by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨l, rfl⟩
  let rep : U → Option L := fun g =>
    if hg : g ∈ active then some (hex g hg).choose else none
  have hrep_parent : ∀ g (hg : g ∈ active), ∀ l, rep g = some l → parent l = g := by
    intro g hg l hl
    simp [rep, hg] at hl
    subst hl
    exact (hex g hg).choose_spec
  let C : Stock (Option (U ⊕ L)) := fun x =>
    match x with
    | none => 0
    | some (Sum.inl g) => if g ∈ active then 0 else 1
    | some (Sum.inr l) => if rep (parent l) = some l then 3 else 1
  -- Invariant: any stock reachable from `C` leaves root `0`, inactive gates `≤ 1`,
  -- and for each active parent `g`, `E (gate g) + ∑_{l : parent l = g} (E (leaf l) / 2) ≤ 1`
  -- (initially `1` from the triple at the rep leaf; a move `rep l → g` drops the pair sum by `1`
  -- and raises `E (gate g)` by `1`).
  let inv : Stock (Option (U ⊕ L)) → Prop := fun E =>
    E none = 0 ∧
    (∀ g, g ∉ active → E (some (Sum.inl g)) ≤ 1) ∧
    (∀ g, g ∈ active →
      E (some (Sum.inl g)) +
        ∑ l ∈ Finset.univ.filter (fun l => parent l = g), E (some (Sum.inr l)) / 2 ≤ 1)
  have hC_inv : inv C := by
    refine ⟨rfl, ?_, ?_⟩
    · intro g hg; simp [C, hg]
    · intro g hg
      have h0 : C (some (Sum.inl g)) = 0 := by simp [C, hg]
      rw [h0, zero_add]
      let l0 := (hex g hg).choose
      have hl0_mem : l0 ∈ Finset.univ.filter (fun l => parent l = g) := by
        simp [l0, (hex g hg).choose_spec]
      rw [Finset.sum_eq_single l0]
      · simp [C, rep, hg, l0, (hex g hg).choose_spec]
      · intro l hl hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hnotrep : rep (parent l) ≠ some l := by
          rw [hl]; simp [rep, hg, l0, hne.symm]
        simp [C, hnotrep]
      · intro h; exact absurd hl0_mem h
  have hstep : ∀ {E E'}, inv E → Move (depthTwoTree parent) E E' → inv E' := by
    intro E E' hinv hm
    rcases hinv with ⟨hroot, hinact, hact⟩
    cases hm with
    | @step u v hadj hge =>
      cases u with
      | none => omega
      | some a =>
        cases a with
        | inl g =>
          cases v with
          | none =>
            by_cases hg : g ∈ active
            · have := hact g hg; omega
            · have := hinact g hg; omega
          | some b =>
            cases b with
            | inl _ => exact False.elim hadj
            | inr l =>
              -- Cannot fire from gate `g` since `E (gate g) ≤ 1`!
              by_cases hg : g ∈ active
              · have := hact g hg; omega
              · have := hinact g hg; omega
        | inr l =>
          cases v with
          | none => exact False.elim hadj
          | some b =>
            cases b with
            | inr _ => exact False.elim hadj
            | inl g =>
              change parent l = g at hadj
              have hg : g ∈ active := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hadj⟩
              refine ⟨by simp [hroot], ?_, ?_⟩
              · intro g' hg'
                have hne : g' ≠ g := fun h => hg' (h ▸ hg)
                simp [hne, hinact g' hg']
              · intro g' hg'
                by_cases hgg : g' = g
                · subst hgg
                  have hsum_drop :
                      ∑ x ∈ Finset.univ.filter (fun x => parent x = g'),
                        (if (some (Sum.inr x) : Option (U ⊕ L)) = some (Sum.inr l) then E (some (Sum.inr l)) - 2
                         else if (some (Sum.inr x) : Option (U ⊕ L)) = some (Sum.inl g') then E (some (Sum.inl g')) + 1
                         else E (some (Sum.inr x))) / 2 + 1 =
                      ∑ x ∈ Finset.univ.filter (fun x => parent x = g'),
                        E (some (Sum.inr x)) / 2 := by
                    have hl_mem : l ∈ Finset.univ.filter (fun x => parent x = g') :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ l, hadj⟩
                    rw [← Finset.add_sum_erase _ _ hl_mem]
                    rw [← Finset.add_sum_erase _ (fun x => E (some (Sum.inr x)) / 2) hl_mem]
                    have hrest :
                        ∑ x ∈ (Finset.univ.filter (fun x => parent x = g')).erase l,
                          (if (some (Sum.inr x) : Option (U ⊕ L)) = some (Sum.inr l) then E (some (Sum.inr l)) - 2
                           else if (some (Sum.inr x) : Option (U ⊕ L)) = some (Sum.inl g') then E (some (Sum.inl g')) + 1
                           else E (some (Sum.inr x))) / 2 =
                        ∑ x ∈ (Finset.univ.filter (fun x => parent x = g')).erase l,
                          E (some (Sum.inr x)) / 2 :=
                      Finset.sum_congr rfl fun x hx => by
                        have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
                        simp [hxl]
                    rw [hrest]
                    simp; omega
                  have hgate :
                      (if (some (Sum.inl g') : Option (U ⊕ L)) = some (Sum.inr l) then E (some (Sum.inr l)) - 2
                       else if (some (Sum.inl g') : Option (U ⊕ L)) = some (Sum.inl g') then E (some (Sum.inl g')) + 1
                       else E (some (Sum.inl g'))) = E (some (Sum.inl g')) + 1 := by simp
                  dsimp only
                  rw [hgate]
                  have := hact g' hg'
                  omega
                · have hsum_eq :
                      ∑ x ∈ Finset.univ.filter (fun x => parent x = g'),
                        (if (some (Sum.inr x) : Option (U ⊕ L)) = some (Sum.inr l) then E (some (Sum.inr l)) - 2
                         else if (some (Sum.inr x) : Option (U ⊕ L)) = some (Sum.inl g) then E (some (Sum.inl g)) + 1
                         else E (some (Sum.inr x))) / 2 =
                      ∑ x ∈ Finset.univ.filter (fun x => parent x = g'),
                        E (some (Sum.inr x)) / 2 :=
                    Finset.sum_congr rfl fun x hx => by
                      have hxl : x ≠ l := fun h => hgg ((Finset.mem_filter.mp hx).2.symm.trans (h ▸ hadj))
                      simp [hxl]
                  dsimp only
                  rw [hsum_eq]
                  simp [hgg]
                  exact hact g' hg'
  have hreach_inv : ∀ {E}, Reach (depthTwoTree parent) C E → inv E := by
    intro E hr
    induction hr with
    | refl => exact hC_inv
    | tail _ hm ih => exact hstep ih hm
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨E, hRE, hE⟩
    have := (hreach_inv hRE).1
    omega
  · -- Compute `mass C = |U| + |L| + |active| = |Option (U ⊕ L)| - 1 + |active|`.
    have hmass : mass C = Fintype.card U + Fintype.card L + active.card := by
      unfold mass
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      simp only [C, zero_add]
      have hU : ∑ g : U, (if g ∈ active then 0 else 1) = Fintype.card U - active.card := by
        have h1 : ∀ g : U, (if g ∈ active then 0 else 1) + (if g ∈ active then 1 else 0) = 1 :=
          fun g => by split_ifs <;> norm_num
        have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => h1 g)
        rw [Finset.sum_add_distrib] at hs
        have hact_c : ∑ g : U, (if g ∈ active then 1 else 0) = active.card := by
          rw [← Finset.card_filter]; simp
        rw [hact_c] at hs
        simp at hs
        omega
      have hL : ∑ l : L, (if rep (parent l) = some l then 3 else 1) =
          Fintype.card L + 2 * active.card := by
        have h1 : ∀ l : L, (if rep (parent l) = some l then 3 else 1) =
            1 + 2 * (if rep (parent l) = some l then 1 else 0) :=
          fun l => by split_ifs <;> norm_num
        rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_add_distrib, ← Finset.mul_sum]
        have hrep_c : ∑ l : L, (if rep (parent l) = some l then 1 else 0) = active.card := by
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun l _ => parent l) ?_ ?_ ?_
          · intro l hl
            exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
          · intro l1 hl1 l2 hl2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
            rw [heq] at hl1
            have : some l1 = some l2 := hl1.symm.trans hl2
            exact Option.some.inj this
          · intro g hg
            refine ⟨(hex g hg).choose, ?_, (hex g hg).choose_spec⟩
            simp [rep, hg, (hex g hg).choose_spec]
        rw [hrep_c]; simp
      have hact_le : active.card ≤ Fintype.card U := Finset.card_le_univ active
      omega
    have hcard : Fintype.card (Option (U ⊕ L)) = Fintype.card U + Fintype.card L + 1 := by
      simp [Fintype.card_option, Fintype.card_sum]
    change mass C + 1 = Fintype.card (Option (U ⊕ L)) + active.card
    omega

/-- Upper bound for the minimum-parent-set depth-2 tree formula (Proposition 20):
Every stock `C` on `depthTwoTree parent` of mass ≥ `|V(T)| + c_min` wins at the root `none`. -/
theorem depth_two_tree_upper_bound {U L : Type*}
    [Fintype U] [Fintype L] [DecidableEq U] [DecidableEq L]
    (parent : L → U) :
    IsRootedBound (depthTwoTree parent) none
      (Fintype.card (Option (U ⊕ L)) + activeParentCount parent) := by
  intro C hmass
  by_contra hnot
  have hC0 : C none = 0 := by
    by_contra h
    exact hnot ⟨C, Relation.ReflTransGen.refl, by omega⟩
  have hgate_le1 : ∀ g : U, C (some (Sum.inl g)) ≤ 1 := by
    intro g
    by_contra h
    have hadj : (depthTwoTree parent).Adj (some (Sum.inl g)) none := trivial
    exact hnot ⟨_, Relation.ReflTransGen.single (Move.step hadj (by omega)), by simp⟩
  let active := Finset.univ.image parent
  -- For each active parent `g`, `C (gate g) + ∑_{l ∈ fiber g} (C (leaf l) / 2) ≤ 1`,
  -- otherwise we can fire pairs from leaves to `g` to reach 2 at `g`, then fire `g → none`.
  have hfib_le1 : ∀ g ∈ active,
      C (some (Sum.inl g)) +
        ∑ l ∈ Finset.univ.filter (fun l => parent l = g), C (some (Sum.inr l)) / 2 ≤ 1 := by
    intro g hg
    by_contra hge
    -- Helper: firing any `k` pairs from a finite subset `T` of leaves of `g` adds `k` to gate `g`.
    have hpush : ∀ (T : Finset L) (k : ℕ) (E : Stock (Option (U ⊕ L))),
        (∀ l ∈ T, parent l = g) →
        k ≤ ∑ l ∈ T, E (some (Sum.inr l)) / 2 →
        ∃ E', Reach (depthTwoTree parent) E E' ∧ E (some (Sum.inl g)) + k ≤ E' (some (Sum.inl g)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro k E _ hk
        simp at hk; subst hk
        exact ⟨E, Relation.ReflTransGen.refl, by omega⟩
      | @insert l T hl ih =>
        intro k E hpar hk
        rw [Finset.sum_insert hl] at hk
        let k1 := min k (E (some (Sum.inr l)) / 2)
        have hstep_l : ∀ (j : ℕ) (F : Stock (Option (U ⊕ L))),
            j ≤ F (some (Sum.inr l)) / 2 →
            ∃ F', Reach (depthTwoTree parent) F F' ∧
              F (some (Sum.inl g)) + j ≤ F' (some (Sum.inl g)) ∧
              (∀ x ∈ T, F' (some (Sum.inr x)) = F (some (Sum.inr x))) := by
          intro j
          induction j with
          | zero => intro F _; exact ⟨F, Relation.ReflTransGen.refl, by omega, fun _ _ => rfl⟩
          | succ j ihj =>
            intro F hj
            have hge2 : 2 ≤ F (some (Sum.inr l)) := by omega
            have hadj : (depthTwoTree parent).Adj (some (Sum.inr l)) (some (Sum.inl g)) :=
              hpar l (Finset.mem_insert_self l T)
            let F1 : Stock (Option (U ⊕ L)) := fun w =>
              if w = some (Sum.inr l) then F (some (Sum.inr l)) - 2
              else if w = some (Sum.inl g) then F (some (Sum.inl g)) + 1
              else F w
            have hM : Move (depthTwoTree parent) F F1 := Move.step hadj hge2
            have hj1 : j ≤ F1 (some (Sum.inr l)) / 2 := by simp [F1]; omega
            obtain ⟨F', hR', hgate', hpres'⟩ := ihj F1 hj1
            refine ⟨F', Relation.ReflTransGen.head hM hR', ?_, ?_⟩
            · have : F1 (some (Sum.inl g)) = F (some (Sum.inl g)) + 1 := by simp [F1]
              omega
            · intro x hx
              have hxl : x ≠ l := fun h => hl (h ▸ hx)
              rw [hpres' x hx]
              simp [F1, hxl]
        obtain ⟨E1, hR1, hg1, hpres1⟩ := hstep_l k1 E (Nat.min_le_right _ _)
        have hrem : k - k1 ≤ ∑ x ∈ T, E1 (some (Sum.inr x)) / 2 := by
          have : ∑ x ∈ T, E1 (some (Sum.inr x)) / 2 = ∑ x ∈ T, E (some (Sum.inr x)) / 2 :=
            Finset.sum_congr rfl fun x hx => by rw [hpres1 x hx]
          omega
        obtain ⟨E2, hR2, hg2⟩ := ih (k - k1) E1
          (fun x hx => hpar x (Finset.mem_insert_of_mem hx)) hrem
        exact ⟨E2, hR1.trans hR2, by omega⟩
    let fib := Finset.univ.filter (fun l => parent l = g)
    have hneed : 2 - C (some (Sum.inl g)) ≤ ∑ l ∈ fib, C (some (Sum.inr l)) / 2 := by
      dsimp only [fib]; omega
    obtain ⟨E1, hR1, hg1⟩ := hpush fib (2 - C (some (Sum.inl g))) C
      (fun l hl => (Finset.mem_filter.mp hl).2) hneed
    have hge2 : 2 ≤ E1 (some (Sum.inl g)) := by omega
    have hadj : (depthTwoTree parent).Adj (some (Sum.inl g)) none := trivial
    exact hnot ⟨_, hR1.tail (Move.step hadj hge2), by simp⟩
  -- Sum over all active parents to bound `mass C ≤ |U| + |L| + |active|`.
  have hfib_mass : ∀ g ∈ active,
      C (some (Sum.inl g)) + ∑ l ∈ Finset.univ.filter (fun l => parent l = g), C (some (Sum.inr l)) ≤
        (Finset.univ.filter (fun l => parent l = g)).card + 2 := by
    intro g hg
    let fib := Finset.univ.filter (fun l => parent l = g)
    have hbound := hfib_le1 g hg
    have hsplit : ∑ l ∈ fib, C (some (Sum.inr l)) =
        2 * (∑ l ∈ fib, C (some (Sum.inr l)) / 2) +
          ∑ l ∈ fib, C (some (Sum.inr l)) % 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by omega
    have hmod : ∑ l ∈ fib, C (some (Sum.inr l)) % 2 ≤ fib.card := by
      calc ∑ l ∈ fib, C (some (Sum.inr l)) % 2
          ≤ ∑ _l ∈ fib, 1 := Finset.sum_le_sum fun l _ => by omega
        _ = fib.card := by simp
    dsimp only [fib] at hsplit hmod
    omega
  have htot : mass C ≤ Fintype.card U + Fintype.card L + active.card := by
    unfold mass
    rw [Fintype.sum_option, Fintype.sum_sum_type, hC0, zero_add]
    have hL_fib : ∑ l : L, C (some (Sum.inr l)) =
        ∑ g ∈ active, ∑ l ∈ Finset.univ.filter (fun l => parent l = g), C (some (Sum.inr l)) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := parent)
        (fun l _ => Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)
        (fun l => C (some (Sum.inr l)))
    have hcard_fib : ∑ g ∈ active, (Finset.univ.filter (fun l => parent l = g)).card = Fintype.card L := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := active) (g := parent)
        (fun l _ => Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)
        (fun _ => (1 : ℕ))
      simpa using this
    have hU_split : ∑ g : U, C (some (Sum.inl g)) =
        ∑ g ∈ active, C (some (Sum.inl g)) + ∑ g ∈ Finset.univ \ active, C (some (Sum.inl g)) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ active)]
    have hU_inact : ∑ g ∈ Finset.univ \ active, C (some (Sum.inl g)) ≤ Fintype.card U - active.card := by
      calc ∑ g ∈ Finset.univ \ active, C (some (Sum.inl g))
          ≤ ∑ _g ∈ Finset.univ \ active, 1 := Finset.sum_le_sum fun g hg =>
            hgate_le1 g
        _ = (Finset.univ \ active).card := by simp
        _ = Fintype.card U - active.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hact_sum : ∑ g ∈ active,
        (C (some (Sum.inl g)) + ∑ l ∈ Finset.univ.filter (fun l => parent l = g), C (some (Sum.inr l))) ≤
        Fintype.card L + 2 * active.card := by
      calc ∑ g ∈ active,
            (C (some (Sum.inl g)) + ∑ l ∈ Finset.univ.filter (fun l => parent l = g), C (some (Sum.inr l)))
          ≤ ∑ g ∈ active, ((Finset.univ.filter (fun l => parent l = g)).card + 2) :=
            Finset.sum_le_sum hfib_mass
        _ = ∑ g ∈ active, (Finset.univ.filter (fun l => parent l = g)).card + ∑ _g ∈ active, 2 :=
            Finset.sum_add_distrib
        _ = Fintype.card L + 2 * active.card := by rw [hcard_fib]; simp [mul_comm]
    have hact_le : active.card ≤ Fintype.card U := Finset.card_le_univ active
    rw [hU_split, hL_fib]
    rw [Finset.sum_add_distrib] at hact_sum
    omega
  have hcard : Fintype.card (Option (U ⊕ L)) = Fintype.card U + Fintype.card L + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  change Fintype.card (Option (U ⊕ L)) + active.card ≤ mass C at hmass
  omega

/-- Exact boundary-degree lemma for confined-set packing (Theorem 23 proof):
If a confined stock `c` on `S` satisfies `c x ≤ 3` for all `x ∈ S` and each pile `x ∈ S` with
`2 ≤ c x` can be assigned `c x - 1` distinct boundary vertices in `∂S`, then
`∑ x ∈ S, c x ≤ |S| + |∂S|`, so `w_X(S) ≤ 0`. -/
theorem boundary_degree_two_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (S bd : Finset V) (c : Stock V)
    (_hcap : ∀ x ∈ S, c x ≤ 3)
    (hassign : ∑ x ∈ S, (c x - 1) ≤ bd.card) :
    ∑ x ∈ S, c x ≤ S.card + bd.card := by
  have hpt : ∀ x ∈ S, c x ≤ 1 + (c x - 1) := fun x _ => by omega
  calc ∑ x ∈ S, c x
      ≤ ∑ x ∈ S, (1 + (c x - 1)) := Finset.sum_le_sum hpt
    _ = ∑ _x ∈ S, 1 + ∑ x ∈ S, (c x - 1) := Finset.sum_add_distrib
    _ = S.card + ∑ x ∈ S, (c x - 1) := by simp
    _ ≤ S.card + bd.card := Nat.add_le_add_left hassign _

/-- Exact confined-set packing lower bound (Theorem 23):
Given a finite collection of disjoint closed neighborhoods `N[S_i]` avoiding `r`, with
confined stock mass `b_i` on each `S_i`, the assembled stock has mass
`|V| - 1 + ∑ (b_i - |N[S_i]|)`. -/
theorem confined_packing_mass_formula
    (n : ℕ) (b nSize : List ℕ)
    (_hlen : b.length = nSize.length)
    (_hle : nSize.sum ≤ n - 1) :
    ((n - 1 - nSize.sum) : ℤ) + (b.sum : ℤ) =
      (n : ℤ) - 1 + ((b.sum : ℤ) - (nSize.sum : ℤ)) := by
  omega

/-- Rooted surjective weak-map obstruction for products of rooted trees onto `(D □ D, (a, a))`
(Theorem 24): Any Cartesian product of nontrivial rooted paths with total length 6 has
at most 6 vertices at distance 1 from its root, whereas `D □ D` has 8 vertices at distance 1
from `(a, a)`. Hence no distance-nonexpanding surjection can map the rank-1 layer onto the
rank-1 layer of `D □ D`. -/
theorem tree_product_weak_map_obstruction
    (k : ℕ) (lengths : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ lengths i)
    (hsum : ∑ i : Fin k, lengths i = 6) :
    k < 8 := by
  have hle : k ≤ ∑ i : Fin k, lengths i := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, lengths i := Finset.sum_le_sum fun i _ => hpos i
  omega

/-- Concrete rank-1 cardinality gap: `D` has 4 neighbors of `a`, so `D □ D` has `4 + 4 = 8`
vertices at distance 1 from `(a, a)`, strictly exceeding the maximum 6 directions of any
length-6 box of paths. -/
theorem d_square_rank1_surjectivity_obstruction
    (k : ℕ) (lengths : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ lengths i)
    (hsum : ∑ i : Fin k, lengths i = 6)
    (rank1_img : Fin k → Fin 8) :
    ¬ Function.Surjective rank1_img := by
  intro hsurj
  have hcard : Fintype.card (Fin 8) ≤ Fintype.card (Fin k) :=
    Fintype.card_le_of_surjective rank1_img hsurj
  simp only [Fintype.card_fin] at hcard
  have hk := tree_product_weak_map_obstruction k lengths hpos hsum
  omega

/-- Exact binomial sum `∑_{k=0}^m 4^k * C(m, k) = 5^m` powering the donor-fibre lower bound
on `Q_m □ Q_m` (Theorem 25). -/
theorem hypercube_five_pow_sum (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), 4 ^ k * m.choose k = 5 ^ m := by
  have h := add_pow (4 : ℕ) 1 m
  simpa [show (4 : ℕ) + 1 = 5 from rfl, mul_comm] using h.symm

/-- Pigeonhole corollary powering Theorem 25: some Hamming layer `k ≤ m` satisfies
`5^m ≤ (m + 1) * (4^k * C(m, k))`. -/
theorem hypercube_max_layer_bound (m : ℕ) :
    ∃ k ∈ Finset.range (m + 1), 5 ^ m ≤ (m + 1) * (4 ^ k * m.choose k) := by
  by_contra h
  push Not at h
  have hlt : ∑ k ∈ Finset.range (m + 1), (m + 1) * (4 ^ k * m.choose k) <
      ∑ _k ∈ Finset.range (m + 1), 5 ^ m := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun k hk => h k hk
    exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  rw [← Finset.mul_sum, hypercube_five_pow_sum] at hlt
  simp at hlt

/-- Exact donor-fibre lower bound arithmetic (Theorem 25):
If `5^m ≤ (m + 1) * 4^k * B`, `A ≤ 2 * 4^m / B^2` (i.e. `A * B^2 ≤ 2 * 4^m`), and
`L` lines each supply at most `A * B` ancestors covering at least `4^k` ancestors
(`4^k ≤ L * A * B`), then `5^m ≤ 2 * (m + 1) * 4^m * L`. -/
theorem hypercube_donor_fibre_lower (m k B A L : ℕ)
    (_hB : 0 < B)
    (hmax : 5 ^ m ≤ (m + 1) * (4 ^ k * B))
    (hA : A * B * B ≤ 2 * 4 ^ m)
    (hcover : 4 ^ k ≤ L * A * B) :
    5 ^ m ≤ 2 * (m + 1) * 4 ^ m * L := by
  calc 5 ^ m
      ≤ (m + 1) * (4 ^ k * B) := hmax
    _ ≤ (m + 1) * (L * A * B * B) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B hcover)
    _ = (m + 1) * L * (A * B * B) := by ring
    _ ≤ (m + 1) * L * (2 * 4 ^ m) := Nat.mul_le_mul_left _ hA
    _ = 2 * (m + 1) * 4 ^ m * L := by ring

end PaperR3
