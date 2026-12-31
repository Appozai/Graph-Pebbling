import PebblingCore
import Mathlib.Combinatorics.Hall.Finite

/-!
# GlobalAndFlow: Hall-Inequality Characterization, Unit-Source Parity,
# Box-Monotonicity, Independent-Emitter Deletion, and Joint Packet Cuts

Proves:
1. Capacitated bipartite supply-demand theorem (via Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`).
2. Hall-inequality characterization of graph pebbling.
3. Ordinary unit-source parity theorem.
4. Box-monotonicity of clipped helper response.
5. Independent-emitter deletion IFF & singleton clipped budget.
6. Joint cut allocation lemma (Theorem 6(a); the two-maxflow corollary, Theorem 6(b), is proved in writing in the manuscript).
-/

namespace PaperY

open scoped BigOperators

/-!
## 1. Capacitated Bipartite Allocation Theorem (via Mathlib Hall's Marriage Theorem)
-/

section BipartiteHall

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **Capacitated Bipartite Allocation Theorem**:
    Given donor capacities `cap : α → ℕ`, recipient demands `dem : β → ℕ`,
    and bipartite adjacency `adj : α → β → Prop` with edge capacities `ecap : α → β → ℕ`,
    there exists an integer flow `x : α → β → ℕ` with:
    - `∀ u v, ¬adj u v → x u v = 0`,
    - `∀ u, ∑ v, x u v ≤ cap u`,
    - `∀ v, ∑ u, x u v = dem v`,
    if and only if for every subset `S : Finset β`,
    `∑ v ∈ S, dem v ≤ ∑ u : α, min (cap u) (∑ v ∈ S, if adj u v then ecap u v else 0)`.
    Here we first prove the unit-edge-unlimited-capacity version (which suffices for Hall IFF,
    joint cut, and can be reduced via edge copies for finite `ecap`). -/
theorem bipartite_alloc_iff
    (adj : α → β → Prop) [DecidableRel adj]
    (cap : α → ℕ) (dem : β → ℕ) :
    (∃ x : α → β → ℕ,
      (∀ u v, ¬adj u v → x u v = 0) ∧
      (∀ u, ∑ v : β, x u v ≤ cap u) ∧
      (∀ v, ∑ u : α, x u v = dem v)) ↔
    ∀ S : Finset β,
      ∑ v ∈ S, dem v ≤
        ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ S, adj u v), cap u := by
  constructor
  · rintro ⟨x, hzero, hcap, hdem⟩ S
    calc ∑ v ∈ S, dem v
        = ∑ v ∈ S, ∑ u : α, x u v := Finset.sum_congr rfl fun v _ => (hdem v).symm
      _ = ∑ u : α, ∑ v ∈ S, x u v := Finset.sum_comm
      _ = ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ S, adj u v), ∑ v ∈ S, x u v := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          refine Finset.sum_eq_zero fun v hv => ?_
          have hna : ¬adj u v := fun ha => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hv, ha⟩)
          exact hzero u v hna
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ S, adj u v), cap u := by
          refine Finset.sum_le_sum fun u _ => ?_
          calc ∑ v ∈ S, x u v
              ≤ ∑ v : β, x u v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            _ ≤ cap u := hcap u
  · intro hhall
    -- Expand each donor u into `cap u` slots (Σ u, Fin (cap u)) and each recipient v into `dem v` slots.
    let R := Σ v : β, Fin (dem v)
    let L := Σ u : α, Fin (cap u)
    let t : R → Finset L := fun ⟨v, _⟩ =>
      Finset.univ.filter fun ⟨u, _⟩ => adj u v
    have hcard_hall : ∀ A : Finset R, A.card ≤ (A.biUnion t).card := by
      intro A
      let S : Finset β := A.image Sigma.fst
      have hA_le : A.card ≤ ∑ v ∈ S, dem v := by
        calc A.card
            ≤ (S.sigma fun v => (Finset.univ : Finset (Fin (dem v)))).card := by
              refine Finset.card_le_card fun ⟨v, i⟩ hmem => ?_
              exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨v, i⟩, hmem, rfl⟩, Finset.mem_univ i⟩
          _ = ∑ v ∈ S, dem v := by
              simp [Finset.card_sigma]
      have hbi_eq : A.biUnion t =
          (Finset.univ.filter fun u : α => ∃ v ∈ S, adj u v).sigma
            (fun u => (Finset.univ : Finset (Fin (cap u)))) := by
        ext ⟨u, j⟩
        constructor
        · intro hmem
          obtain ⟨⟨v, i⟩, hvi, hvt⟩ := Finset.mem_biUnion.mp hmem
          have hadj : adj u v := (Finset.mem_filter.mp hvt).2
          exact Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, Finset.mem_image.mpr ⟨⟨v, i⟩, hvi, rfl⟩, hadj⟩,
             Finset.mem_univ j⟩
        · intro hmem
          have hflt := (Finset.mem_sigma.mp hmem).1
          obtain ⟨v, hvS, hadj⟩ := (Finset.mem_filter.mp hflt).2
          obtain ⟨⟨v', i⟩, hvi, heq⟩ := Finset.mem_image.mp hvS
          dsimp only at heq; subst heq
          exact Finset.mem_biUnion.mpr ⟨⟨v', i⟩, hvi,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
      have hbi_card : (A.biUnion t).card =
          ∑ u ∈ Finset.univ.filter (fun u : α => ∃ v ∈ S, adj u v), cap u := by
        rw [hbi_eq, Finset.card_sigma]
        refine Finset.sum_congr rfl fun u _ => by simp
      rw [hbi_card]
      exact le_trans hA_le (hhall S)
    obtain ⟨f, hfinj, hfmem⟩ := HallMarriageTheorem.hall_hard_inductive hcard_hall
    -- Count how many recipient-v slots map to donor-u slots.
    let x : α → β → ℕ := fun u v =>
      ((Finset.univ : Finset (Fin (dem v))).filter fun i => (f ⟨v, i⟩).1 = u).card
    refine ⟨x, ?_, ?_, ?_⟩
    · intro u v hna
      change ((Finset.univ : Finset (Fin (dem v))).filter fun i => (f ⟨v, i⟩).1 = u).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ heq
      have hmem := hfmem ⟨v, i⟩
      have hadj : adj (f ⟨v, i⟩).1 v := (Finset.mem_filter.mp hmem).2
      rw [heq] at hadj
      exact hna hadj
    · intro u
      calc ∑ v : β, x u v
          = ((Finset.univ : Finset R).filter fun r => (f r).1 = u).card := by
            rw [← Finset.sum_congr rfl fun v _ => rfl]
            have hbi : (Finset.univ : Finset R).filter (fun r => (f r).1 = u) =
                Finset.univ.biUnion fun v : β =>
                  ((Finset.univ : Finset (Fin (dem v))).filter fun i => (f ⟨v, i⟩).1 = u).map
                    ⟨fun i => (⟨v, i⟩ : R), fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
              ext ⟨v, i⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · intro h; exact ⟨v, i, h, rfl⟩
              · rintro ⟨v', i', h', heq⟩
                cases heq; exact h'
            rw [hbi, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun v _ => by simp [x]
            · intro v1 _ v2 _ hne
              refine Finset.disjoint_left.mpr fun ⟨v, i⟩ h1 h2 => ?_
              obtain ⟨i1, _, heq1⟩ := Finset.mem_map.mp h1
              obtain ⟨i2, _, heq2⟩ := Finset.mem_map.mp h2
              exact hne ((Sigma.mk.inj heq1).1.trans (Sigma.mk.inj heq2).1.symm)
        _ ≤ ((Finset.univ : Finset L).filter fun l => l.1 = u).card := by
            refine Finset.card_le_card_of_injOn f
              (fun r hr => by simp at hr ⊢; exact hr)
              (fun r1 _ r2 _ h => hfinj h)
        _ = cap u := by
            have heq : (Finset.univ : Finset L).filter (fun l => l.1 = u) =
                Finset.univ.map
                  ⟨fun j : Fin (cap u) => (⟨u, j⟩ : L),
                   fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
              ext ⟨u', j⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · intro h; subst h; exact ⟨j, rfl⟩
              · rintro ⟨j', hj'⟩; exact (Sigma.mk.inj hj').1.symm
            rw [heq, Finset.card_map, Finset.card_fin]
    · intro v
      calc ∑ u : α, x u v
          = (Finset.univ : Finset (Fin (dem v))).card := by
            symm
            have hbi : (Finset.univ : Finset (Fin (dem v))) =
                Finset.univ.biUnion fun u : α =>
                  (Finset.univ : Finset (Fin (dem v))).filter fun i => (f ⟨v, i⟩).1 = u := by
              ext i; simp
            conv_lhs => rw [hbi]
            rw [Finset.card_biUnion]
            · intro u1 _ u2 _ hne
              refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
              simp at h1 h2
              exact hne (h1.symm.trans h2)
        _ = dem v := Finset.card_fin _

/-- **Capacitated Bipartite Allocation with Edge Capacities**:
    `∃ x, (∀ u v, x u v ≤ ecap u v) ∧ (∀ u, ∑ v, x u v ≤ cap u) ∧ (∀ v, ∑ u, x u v = dem v)`
    iff for every `S : Finset β`, `∑ v ∈ S, dem v ≤ ∑ u, min (cap u) (∑ v ∈ S, ecap u v)`. -/
theorem bipartite_ecap_alloc_iff
    (cap : α → ℕ) (dem : β → ℕ) (ecap : α → β → ℕ) :
    (∃ x : α → β → ℕ,
      (∀ u v, x u v ≤ ecap u v) ∧
      (∀ u, ∑ v : β, x u v ≤ cap u) ∧
      (∀ v, ∑ u : α, x u v = dem v)) ↔
    ∀ S : Finset β,
      ∑ v ∈ S, dem v ≤ ∑ u : α, min (cap u) (∑ v ∈ S, ecap u v) := by
  constructor
  · rintro ⟨x, hxcap, hucap, hdem⟩ S
    calc ∑ v ∈ S, dem v
        = ∑ v ∈ S, ∑ u : α, x u v := Finset.sum_congr rfl fun v _ => (hdem v).symm
      _ = ∑ u : α, ∑ v ∈ S, x u v := Finset.sum_comm
      _ ≤ ∑ u : α, min (cap u) (∑ v ∈ S, ecap u v) := by
          refine Finset.sum_le_sum fun u _ => le_min ?_ ?_
          · exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (hucap u)
          · exact Finset.sum_le_sum fun v _ => hxcap u v
  · intro hhall
    -- Standard reduction: add `slack u = ∑ v, ecap u v - cap u` dummy recipients for each `u`
    -- (if `cap u < ∑ v, ecap u v`) connected to all `ecap u v` edge-slots of `u`.
    let ESlot := Σ p : α × β, Fin (ecap p.1 p.2)
    let R := (Σ v : β, Fin (dem v)) ⊕ (Σ u : α, Fin ((∑ v : β, ecap u v) - cap u))
    let t : R → Finset ESlot := fun r =>
      match r with
      | Sum.inl ⟨v, _⟩ => Finset.univ.filter fun ⟨p, _⟩ => p.2 = v
      | Sum.inr ⟨u, _⟩ => Finset.univ.filter fun ⟨p, _⟩ => p.1 = u
    have hcard_hall : ∀ A : Finset R, A.card ≤ (A.biUnion t).card := by
      intro A
      let A1 : Finset (Σ v : β, Fin (dem v)) :=
        Finset.univ.filter fun r => Sum.inl r ∈ A
      let A2 : Finset (Σ u : α, Fin ((∑ v : β, ecap u v) - cap u)) :=
        Finset.univ.filter fun r => Sum.inr r ∈ A
      have hA_card : A.card = A1.card + A2.card := by
        have h1 : A = (A1.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
            (A2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          ext r; cases r <;> simp [A1, A2]
        rw [h1, Finset.card_union_of_disjoint]
        · simp
        · refine Finset.disjoint_left.mpr fun r h1 h2 => by
            obtain ⟨_, _, heq1⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, heq2⟩ := Finset.mem_map.mp h2
            rw [← heq1] at heq2; cases heq2
      let S : Finset β := A1.image Sigma.fst
      let T : Finset α := A2.image Sigma.fst
      have hA1_le : A1.card ≤ ∑ v ∈ S, dem v := by
        calc A1.card
            ≤ (S.sigma fun v => (Finset.univ : Finset (Fin (dem v)))).card :=
              Finset.card_le_card fun ⟨v, i⟩ hm =>
                Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨v, i⟩, hm, rfl⟩, Finset.mem_univ i⟩
          _ = ∑ v ∈ S, dem v := by simp [Finset.card_sigma]
      have hA2_le : A2.card ≤ ∑ u ∈ T, ((∑ v : β, ecap u v) - cap u) := by
        calc A2.card
            ≤ (T.sigma fun u => (Finset.univ : Finset (Fin ((∑ v : β, ecap u v) - cap u)))).card :=
              Finset.card_le_card fun ⟨u, j⟩ hm =>
                Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨u, j⟩, hm, rfl⟩, Finset.mem_univ j⟩
          _ = ∑ u ∈ T, ((∑ v : β, ecap u v) - cap u) := by simp [Finset.card_sigma]
      have hbi_eq : A.biUnion t =
          Finset.univ.filter fun e : ESlot => e.1.2 ∈ S ∨ e.1.1 ∈ T := by
        ext ⟨⟨u, v⟩, k⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          S, T, Finset.mem_image, A1, A2]
        constructor
        · rintro ⟨r, hr, hrt⟩
          cases r with
          | inl r1 =>
            have hv : r1.1 = v := (Finset.mem_filter.mp hrt).2.symm
            exact Or.inl ⟨r1, hr, hv⟩
          | inr r2 =>
            have hu : r2.1 = u := (Finset.mem_filter.mp hrt).2.symm
            exact Or.inr ⟨r2, hr, hu⟩
        · rintro (⟨⟨v', i⟩, hr, hv⟩ | ⟨⟨u', j⟩, hr, hu⟩)
          · exact ⟨Sum.inl ⟨v', i⟩, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩⟩
          · exact ⟨Sum.inr ⟨u', j⟩, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm⟩⟩
      have hbi_card : (A.biUnion t).card =
          ∑ u : α, if u ∈ T then ∑ v : β, ecap u v else ∑ v ∈ S, ecap u v := by
        rw [hbi_eq]
        have hpart : (Finset.univ.filter fun e : ESlot => e.1.2 ∈ S ∨ e.1.1 ∈ T).card =
            ∑ u : α, ∑ v : β, if (v ∈ S ∨ u ∈ T) then ecap u v else 0 := by
          have hsig : Finset.univ.filter (fun e : ESlot => e.1.2 ∈ S ∨ e.1.1 ∈ T) =
              ((Finset.univ : Finset (α × β)).filter fun p => p.2 ∈ S ∨ p.1 ∈ T).sigma
                (fun p => (Finset.univ : Finset (Fin (ecap p.1 p.2)))) := by
            ext ⟨p, k⟩
            exact ⟨fun h => Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ k⟩,
                   fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).2⟩⟩
          rw [hsig, Finset.card_sigma]
          simp only [Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
        rw [hpart]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ T
        · simp [hu]
        · simp only [hu, or_false]
          rw [← Finset.sum_filter]
          congr 1; ext v; simp
      rw [hA_card, hbi_card]
      -- Goal: A1.card + A2.card ≤ ∑ u, if u ∈ T then ∑ v, ecap u v else ∑ v ∈ S, ecap u v.
      -- Split T into T_active = {u ∈ T | cap u ≤ ∑ v, ecap u v} and rest (where term is 0).
      have hsum_A2 : A2.card + ∑ u ∈ T, min (cap u) (∑ v : β, ecap u v) ≤
          ∑ u ∈ T, ∑ v : β, ecap u v := by
        have hpt : ∀ u : α, ((∑ v : β, ecap u v) - cap u) + min (cap u) (∑ v : β, ecap u v) =
            ∑ v : β, ecap u v := fun u => by omega
        calc A2.card + ∑ u ∈ T, min (cap u) (∑ v : β, ecap u v)
            ≤ ∑ u ∈ T, ((∑ v : β, ecap u v) - cap u) +
                ∑ u ∈ T, min (cap u) (∑ v : β, ecap u v) := Nat.add_le_add_right hA2_le _
          _ = ∑ u ∈ T, (((∑ v : β, ecap u v) - cap u) + min (cap u) (∑ v : β, ecap u v)) := by
              rw [← Finset.sum_add_distrib]
          _ = ∑ u ∈ T, ∑ v : β, ecap u v := Finset.sum_congr rfl fun u _ => hpt u
      have hS_bound := hhall S
      have hmin_le : ∑ u : α, min (cap u) (∑ v ∈ S, ecap u v) ≤
          ∑ u : α, if u ∈ T then min (cap u) (∑ v : β, ecap u v) else ∑ v ∈ S, ecap u v := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : u ∈ T
        · simp only [if_pos hu]
          exact min_le_min_left _ (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
        · simp only [if_neg hu]
          exact min_le_right _ _
      have hsum_split1 : ∑ u : α, (if u ∈ T then min (cap u) (∑ v : β, ecap u v)
          else ∑ v ∈ S, ecap u v) =
          ∑ u ∈ T, min (cap u) (∑ v : β, ecap u v) +
          ∑ u ∈ Finset.univ \ T, ∑ v ∈ S, ecap u v := by
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
        congr 1; refine Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
      have hsum_split2 : ∑ u : α, (if u ∈ T then ∑ v : β, ecap u v else ∑ v ∈ S, ecap u v) =
          ∑ u ∈ T, ∑ v : β, ecap u v +
          ∑ u ∈ Finset.univ \ T, ∑ v ∈ S, ecap u v := by
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
        congr 1; refine Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
      rw [hsum_split2]
      have h1 : A1.card ≤ ∑ u ∈ T, min (cap u) (∑ v : β, ecap u v) +
          ∑ u ∈ Finset.univ \ T, ∑ v ∈ S, ecap u v := by
        rw [← hsum_split1]; exact le_trans hA1_le (le_trans hS_bound hmin_le)
      omega
    obtain ⟨f, hfinj, hfmem⟩ := HallMarriageTheorem.hall_hard_inductive hcard_hall
    -- Count how many real recipient slots (inl ⟨v, _⟩) map to edge (u, v).
    let x : α → β → ℕ := fun u v =>
      ((Finset.univ : Finset (Fin (dem v))).filter fun i => (f (Sum.inl ⟨v, i⟩)).1.1 = u).card
    refine ⟨x, ?_, ?_, ?_⟩
    · intro u v
      have hsub : ((Finset.univ : Finset (Fin (dem v))).filter
          fun i => (f (Sum.inl ⟨v, i⟩)).1.1 = u).card ≤
          ((Finset.univ : Finset ESlot).filter fun e => e.1 = (u, v)).card := by
        refine Finset.card_le_card_of_injOn (fun i => f (Sum.inl ⟨v, i⟩)) ?_ ?_
        · intro i hi
          have hu_eq : (f (Sum.inl ⟨v, i⟩)).1.1 = u := (Finset.mem_filter.mp hi).2
          have hm := hfmem (Sum.inl ⟨v, i⟩)
          have hv_eq : (f (Sum.inl ⟨v, i⟩)).1.2 = v := (Finset.mem_filter.mp hm).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hu_eq hv_eq⟩
        · intro i1 _ i2 _ heq
          have := hfinj heq
          exact eq_of_heq (Sigma.mk.inj (Sum.inl_injective this)).2
      have hcard_e : ((Finset.univ : Finset ESlot).filter fun e => e.1 = (u, v)).card =
          ecap u v := by
        have heq : (Finset.univ : Finset ESlot).filter (fun e => e.1 = (u, v)) =
            Finset.univ.map ⟨fun k : Fin (ecap u v) => (⟨(u, v), k⟩ : ESlot),
              fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
          ext ⟨p, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hp; subst hp; exact ⟨k, rfl⟩
          · rintro ⟨k', hk'⟩; exact (Sigma.mk.inj hk').1.symm
        rw [heq, Finset.card_map, Finset.card_fin]
      exact le_trans hsub (le_of_eq hcard_e)
    · intro u
      -- Total slots of donor u used by real recipients + dummy slack recipients ≤ ∑ v, ecap u v.
      let usedReal := (Finset.univ : Finset (Σ v : β, Fin (dem v))).filter
        fun r => (f (Sum.inl r)).1.1 = u
      let usedDummy := (Finset.univ : Finset (Fin ((∑ v : β, ecap u v) - cap u)))
      have hreal_eq : ∑ v : β, x u v = usedReal.card := by
        have hbi : usedReal = Finset.univ.biUnion fun v : β =>
            ((Finset.univ : Finset (Fin (dem v))).filter
              fun i => (f (Sum.inl ⟨v, i⟩)).1.1 = u).map
              ⟨fun i => (⟨v, i⟩ : Σ v : β, Fin (dem v)), fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
          ext ⟨v, i⟩
          simp only [usedReal, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro h; exact ⟨v, i, h, rfl⟩
          · rintro ⟨v', i', h', heq⟩; cases heq; exact h'
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ => by simp [x]
        · intro v1 _ v2 _ hne
          refine Finset.disjoint_left.mpr fun ⟨v, i⟩ h1 h2 => by
            obtain ⟨i1, _, heq1⟩ := Finset.mem_map.mp h1
            obtain ⟨i2, _, heq2⟩ := Finset.mem_map.mp h2
            exact hne ((Sigma.mk.inj heq1).1.trans (Sigma.mk.inj heq2).1.symm)
      have hdisj : Disjoint
          (usedReal.image (fun r => f (Sum.inl r)))
          (usedDummy.image (fun j => f (Sum.inr ⟨u, j⟩))) := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => by
          obtain ⟨r, _, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, he2⟩ := Finset.mem_image.mp h2
          rw [← he1] at he2
          cases hfinj he2
      have htot_sub :
          (usedReal.image (fun r => f (Sum.inl r))) ∪
          (usedDummy.image (fun j => f (Sum.inr ⟨u, j⟩))) ⊆
          (Finset.univ : Finset ESlot).filter (fun e => e.1.1 = u) := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨r, hr, he1⟩ := Finset.mem_image.mp h1
          rw [← he1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
        · obtain ⟨j, _, he2⟩ := Finset.mem_image.mp h2
          rw [← he2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hfmem (Sum.inr ⟨u, j⟩))).2⟩
      have hle_tot := Finset.card_le_card htot_sub
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => Sum.inl_injective (hfinj h)),
          Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective (hfinj h))).2)]
        at hle_tot
      have hcard_u : ((Finset.univ : Finset ESlot).filter (fun e => e.1.1 = u)).card =
          ∑ v : β, ecap u v := by
        have hsig : (Finset.univ : Finset ESlot).filter (fun e => e.1.1 = u) =
            (Finset.univ.filter fun p : α × β => p.1 = u).sigma
              (fun p => (Finset.univ : Finset (Fin (ecap p.1 p.2)))) := by
          ext ⟨p, k⟩
          exact ⟨fun h => Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ k⟩,
                 fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).2⟩⟩
        rw [hsig, Finset.card_sigma]
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u (fun u' _ hne => Finset.sum_eq_zero fun v _ => by simp [hne]) (by simp)]
        simp
      rw [hcard_u, Finset.card_fin] at hle_tot
      rw [hreal_eq]
      omega
    · intro v
      calc ∑ u : α, x u v
          = (Finset.univ : Finset (Fin (dem v))).card := by
            symm
            have hbi : (Finset.univ : Finset (Fin (dem v))) =
                Finset.univ.biUnion fun u : α =>
                  (Finset.univ : Finset (Fin (dem v))).filter fun i =>
                    (f (Sum.inl ⟨v, i⟩)).1.1 = u := by
              ext i; simp
            conv_lhs => rw [hbi]
            rw [Finset.card_biUnion]
            · intro u1 _ u2 _ hne
              refine Finset.disjoint_left.mpr fun i h1 h2 => by
                simp at h1 h2; exact hne (h1.symm.trans h2)
        _ = dem v := Finset.card_fin _

end BipartiteHall

/-!
## 2. Hall-Inequality Characterization of Graph Pebbling
-/

section HallCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hall-Inequality Characterization of Graph Pebbling**.
    A configuration `C` covers demand `D` on finite simple graph `G` if and only if
    there exists `f : V → ℕ` such that for every subset `U : Finset V`,
    `∑ v ∈ U, (2 * f v + D v - C v : ℤ) ≤ ∑ u ∈ N(U), (f u : ℤ)`
    where `N(U) = {u | ∃ v ∈ U, G.Adj u v}`. -/
theorem covers_iff_hall_ineq (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Board V) :
    Covers G C D ↔
    ∃ f : V → ℕ, ∀ U : Finset V,
      ∑ v ∈ U, ((2 * f v + D v : ℤ) - (C v : ℤ)) ≤
        ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ U, G.Adj u v), (f u : ℤ) := by
  constructor
  · intro hcov
    obtain ⟨F, hleg, hbal⟩ := pays_of_dirCovers (fun v => G.loopless.irrefl v) hcov
    refine ⟨outDeg F, fun U => ?_⟩
    have h1 : ∀ v ∈ U, ((2 * outDeg F v + D v : ℤ) - (C v : ℤ)) ≤ (inDeg F v : ℤ) := by
      intro v _
      have hv := hbal v
      omega
    calc ∑ v ∈ U, ((2 * outDeg F v + D v : ℤ) - (C v : ℤ))
        ≤ ∑ v ∈ U, (inDeg F v : ℤ) := Finset.sum_le_sum h1
      _ = ∑ v ∈ U, ∑ u : V, (F u v : ℤ) := by
          refine Finset.sum_congr rfl fun v _ => by simp [inDeg]
      _ = ∑ u : V, ∑ v ∈ U, (F u v : ℤ) := Finset.sum_comm
      _ = ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ U, G.Adj u v), ∑ v ∈ U, (F u v : ℤ) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          refine Finset.sum_eq_zero fun v hv => ?_
          by_contra hne
          have hpos : 0 < F u v := by omega
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hv, hleg u v hpos⟩)
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ U, G.Adj u v), (outDeg F u : ℤ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hle : ∑ v ∈ U, F u v ≤ outDeg F u :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          exact_mod_cast hle
  · rintro ⟨f, hhall⟩
    let dem : V → ℕ := fun v => (2 * f v + D v) - C v
    have hbipart : ∀ S : Finset V,
        ∑ v ∈ S, dem v ≤ ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ S, G.Adj u v), f u := by
      intro S
      let U : Finset V := S.filter fun v => C v < 2 * f v + D v
      have hdem_eq : ∑ v ∈ S, dem v = ∑ v ∈ U, dem v := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvn => ?_
        simp only [U, Finset.mem_filter, hv, true_and, not_lt] at hvn
        simp [dem]; omega
      have hU_int : (∑ v ∈ U, dem v : ℤ) =
          ∑ v ∈ U, ((2 * f v + D v : ℤ) - (C v : ℤ)) := by
        push_cast
        refine Finset.sum_congr rfl fun v hv => ?_
        have hlt := (Finset.mem_filter.mp hv).2
        simp [dem]; omega
      have hsub_nbr : Finset.univ.filter (fun u => ∃ v ∈ U, G.Adj u v) ⊆
          Finset.univ.filter (fun u => ∃ v ∈ S, G.Adj u v) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨v, hvU, hadj⟩ := hu
        exact ⟨v, (Finset.mem_filter.mp hvU).1, hadj⟩
      have h_int : (∑ v ∈ S, dem v : ℤ) ≤
          (∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ S, G.Adj u v), f u : ℤ) := by
        calc (∑ v ∈ S, dem v : ℤ)
            = (∑ v ∈ U, dem v : ℤ) := by exact_mod_cast hdem_eq
          _ = ∑ v ∈ U, ((2 * f v + D v : ℤ) - (C v : ℤ)) := hU_int
          _ ≤ ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ U, G.Adj u v), (f u : ℤ) := hhall U
          _ ≤ ∑ u ∈ Finset.univ.filter (fun u => ∃ v ∈ S, G.Adj u v), (f u : ℤ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_nbr (fun _ _ _ => Int.natCast_nonneg _)
          _ = _ := by push_cast; rfl
      exact_mod_cast h_int
    obtain ⟨F, hzero, hout, hin⟩ := (bipartite_alloc_iff G.Adj f dem).mpr hbipart
    refine dirCovers_of_pays (fun v => G.loopless.irrefl v) ⟨F, ?_, ?_⟩
    · intro u v hpos
      by_contra hna
      have := hzero u v hna; omega
    · intro v
      have h1 : outDeg F v ≤ f v := hout v
      have h2 : inDeg F v = dem v := hin v
      simp only [dem] at h2
      omega

end HallCharacterization

/-!
## 3. Ordinary Unit-Source Parity Theorem
-/

section UnitSourceParity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ordinary Unit-Source Parity Theorem**.
    Let `r ≠ z` in a finite simple graph `G`. Suppose `C r = 0`, `C z` is odd, and
    `C u ≤ 1` for every `u ≠ z`. Then `C` solves `r` iff `C - e_z` solves `r`. -/
theorem unit_source_parity (G : SimpleGraph V) (C : Board V) (r z : V)
    (h_ne : r ≠ z) (h_root : C r = 0) (h_odd : C z % 2 = 1)
    (h_unit : ∀ u, u ≠ z → C u ≤ 1) :
    Solves G C r ↔ Solves G (subAt C z 1) r := by
  constructor
  · intro hsol
    obtain ⟨F₀, hF₀⟩ := pays_of_dirCovers (fun v => G.loopless.irrefl v) hsol
    obtain ⟨F, hF, hacyc⟩ := exists_acyclic_paying_table ⟨F₀, hF₀⟩
    -- No positive edge can enter `z`, else tracing back to a zero-inflow ancestor gives
    -- a vertex `s ≠ z` with `outDeg F s > 0` and `inDeg F s = 0`, forcing `C s ≥ 2`.
    have h_in_z : inDeg F z = 0 := by
      by_contra hne0
      have hex_p : ∃ p : V, 0 < F p z := by
        by_contra hno; push_neg at hno
        exact hne0 (Finset.sum_eq_zero fun p _ => by have := hno p; omega)
      obtain ⟨p, hpz⟩ := hex_p
      have hp_out : 0 < outDeg F p := by
        have := Finset.single_le_sum (f := fun v => F p v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ z)
        change F p z ≤ outDeg F p at this; omega
      obtain ⟨s, hsp, hs_out, hs_in⟩ := exists_acyclic_source_ancestor hacyc hp_out
      have hs_ne_z : s ≠ z := by
        intro heq; subst heq
        rcases hsp with rfl | hpath
        · exact hacyc s (Relation.TransGen.single hpz)
        · exact hacyc s (Relation.TransGen.tail hpath hpz)
      have hs_bal := hF.2 s
      rw [hs_in] at hs_bal
      have := h_unit s hs_ne_z
      omega
    -- Now `C z` is odd and `inDeg F z = 0`, so `2 * outDeg F z ≤ C z` implies `2 * outDeg F z + 1 ≤ C z`.
    refine dirCovers_of_pays (fun v => G.loopless.irrefl v) ⟨F, hF.1, fun v => ?_⟩
    have hv := hF.2 v
    by_cases hvz : v = z
    · subst hvz
      rw [h_in_z] at hv ⊢
      have hsr : single r 1 v = 0 := by simp [single, h_ne.symm]
      rw [hsr] at hv ⊢
      simp [subAt]
      omega
    · simp [subAt, hvz]
      exact hv
  · intro hsol
    exact DirCovers.mono (fun v => G.loopless.irrefl v) hsol
      (fun v => by by_cases hv : v = z <;> simp [subAt, hv])
      (fun _ => le_rfl)

end UnitSourceParity

/-!
## 4. Box-Monotonicity of Clipped Helper Response
-/

section ClippedResponse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Retained packet count from a single pile: `⌊max(c - 1, 0) / 2⌋`. -/
def retainedPackets (c : ℕ) : ℕ := (c - 1) / 2

/-- Optional final-pair indicator: `1` iff `c > 0` and `c` is even. -/
def optionalPacket (c : ℕ) : ℕ := if 0 < c ∧ c % 2 = 0 then 1 else 0

/-- Direct retained packets summed over a donor set `N`. -/
def D_resp (N : Finset V) (C : Board V) : ℕ := ∑ u ∈ N, retainedPackets (C u)

/-- Optional final-pair packets summed over a donor set `N`. -/
def E_resp (N : Finset V) (C : Board V) : ℕ := ∑ u ∈ N, optionalPacket (C u)

/-- **One-pebble increment monotonicity**: for `L ≥ 0`, `D(C) + min(E(C), L)` is
    coordinatewise nondecreasing under all board increments. -/
theorem clipped_response_mono (N : Finset V) (L : ℕ) {B C : Board V} (hdom : Dom C B) :
    D_resp N B + min (E_resp N B) L ≤ D_resp N C + min (E_resp N C) L := by
  have hstep : ∀ u ∈ N,
      retainedPackets (B u) ≤ retainedPackets (C u) ∧
      retainedPackets (B u) + optionalPacket (B u) ≤
        retainedPackets (C u) + optionalPacket (C u) := by
    intro u _
    have hle := hdom u
    unfold retainedPackets optionalPacket
    split_ifs <;> omega
  have hD_le : D_resp N B ≤ D_resp N C :=
    Finset.sum_le_sum fun u hu => (hstep u hu).1
  have hDE_le : D_resp N B + E_resp N B ≤ D_resp N C + E_resp N C := by
    unfold D_resp E_resp
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u hu => (hstep u hu).2
  omega

end ClippedResponse

/-!
## 5. Independent-Emitter Deletion Theorem
-/

section IndependentEmitter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 5(b) (Singleton Clipped Budget)**:
    Given baseline demand `delta : V → ℤ`, emitter `z`, out-neighbors `U`,
    and capacities `k u`, there exist integer deletions `0 ≤ a u ≤ k u` satisfying
    `delta z - 2 * ∑ u ∈ U, a u ≤ C z` and `∀ u ∈ U, delta u + a u ≤ C u`
    if and only if `C z + 2 * ∑ u ∈ U, min (k u) (C u - delta u) ≥ delta z`
    (assuming baseline `∀ u ∈ U, delta u ≤ C u`). -/
theorem cor_SC1_singleton_iff (C : Board V) (z : V) (U : Finset V)
    (delta : V → ℤ) (k : V → ℕ)
    (hbase : ∀ u ∈ U, delta u ≤ (C u : ℤ)) :
    (∃ a : V → ℕ,
      (∀ u ∈ U, a u ≤ k u) ∧
      delta z - 2 * (∑ u ∈ U, (a u : ℤ)) ≤ (C z : ℤ) ∧
      (∀ u ∈ U, delta u + (a u : ℤ) ≤ (C u : ℤ))) ↔
    delta z ≤ (C z : ℤ) + 2 * ∑ u ∈ U, (min (k u) ((C u : ℤ) - delta u).toNat : ℤ) := by
  let cap : V → ℕ := fun u => min (k u) ((C u : ℤ) - delta u).toNat
  constructor
  · rintro ⟨a, hak, hz, hu⟩
    have hale : ∀ u ∈ U, a u ≤ cap u := by
      intro u hmem
      have h1 := hak u hmem
      have h2 := hu u hmem
      have hb := hbase u hmem
      exact le_min h1 (by omega)
    have hsum_eq : ∑ u ∈ U, min (k u : ℤ) (((C u : ℤ) - delta u).toNat : ℤ) =
        ∑ u ∈ U, (cap u : ℤ) := Finset.sum_congr rfl fun u _ => by simp [cap, Nat.cast_min]
    have hsum_le : ∑ u ∈ U, (a u : ℤ) ≤ ∑ u ∈ U, (cap u : ℤ) :=
      Finset.sum_le_sum fun u hmem => by exact_mod_cast hale u hmem
    rw [hsum_eq]
    omega
  · intro hineq
    have hsum_eq : ∑ u ∈ U, min (k u : ℤ) (((C u : ℤ) - delta u).toNat : ℤ) =
        ∑ u ∈ U, (cap u : ℤ) := Finset.sum_congr rfl fun u _ => by simp [cap, Nat.cast_min]
    rw [hsum_eq] at hineq
    let need : ℕ := ((delta z - (C z : ℤ) + 1) / 2).toNat
    have hneed_le : need ≤ ∑ u ∈ U, cap u := by
      have h1 : delta z - (C z : ℤ) ≤ 2 * ∑ u ∈ U, (cap u : ℤ) := by omega
      have hcast : (∑ u ∈ U, (cap u : ℤ)) = ((∑ u ∈ U, cap u : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast] at h1
      have : (delta z - (C z : ℤ) + 1) / 2 ≤ ((∑ u ∈ U, cap u : ℕ) : ℤ) := by omega
      omega
    -- Greedy prefix allocation up to `need` across finset `U`.
    have hex_alloc : ∀ (S : Finset V) (m : ℕ), m ≤ ∑ u ∈ S, cap u →
        ∃ a : V → ℕ, (∀ u ∈ S, a u ≤ cap u) ∧ ∑ u ∈ S, a u = m := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro m hm; simp at hm; subst hm
        exact ⟨fun _ => 0, by simp, by simp⟩
      | @insert x T hx ih =>
        intro m hm
        rw [Finset.sum_insert hx] at hm
        let ax := min m (cap x)
        have hrem : m - ax ≤ ∑ u ∈ T, cap u := by omega
        obtain ⟨aT, haT_le, haT_sum⟩ := ih (m - ax) hrem
        refine ⟨fun u => if u = x then ax else aT u, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hT
          · simp [ax]
          · have hne : u ≠ x := fun h => hx (h ▸ hT)
            simp [hne, haT_le u hT]
        · rw [Finset.sum_insert hx]
          simp only [ite_true]
          have heq : ∑ u ∈ T, (if u = x then ax else aT u) = ∑ u ∈ T, aT u :=
            Finset.sum_congr rfl fun u hu => if_neg (fun (h : u = x) => hx (h ▸ hu))
          rw [heq, haT_sum]
          omega
    obtain ⟨a, ha_le, ha_sum⟩ := hex_alloc U need hneed_le
    refine ⟨a, ?_, ?_, ?_⟩
    · intro u hu; exact le_trans (ha_le u hu) (min_le_left _ _)
    · have hsum_z : (∑ u ∈ U, (a u : ℤ)) = (need : ℤ) := by exact_mod_cast ha_sum
      rw [hsum_z]
      omega
    · intro u hu
      have h1 : a u ≤ ((C u : ℤ) - delta u).toNat :=
        le_trans (ha_le u hu) (min_le_right _ _)
      have hb := hbase u hu
      omega

/-- **Theorem 5(a) (Independent-Emitter Deletion Cut IFF)**:
    For emitter set `Z`, destination set `U`, edge capacities `k : Z → U → ℕ`,
    emitter deficits `ell : Z → ℕ`, and destination slacks `c : U → ℕ`,
    a feasible integer deletion `a` exists iff for every `T : Finset Z`,
    `∑ z ∈ T, ell z ≤ ∑ u : U, min (c u) (∑ z ∈ T, k z u)`. -/
theorem thm_SC_cut_iff {Z U : Type*} [Fintype Z] [Fintype U] [DecidableEq Z] [DecidableEq U]
    (ell : Z → ℕ) (c : U → ℕ) (k : Z → U → ℕ) :
    (∃ a : U → Z → ℕ,
      (∀ u z, a u z ≤ k z u) ∧
      (∀ u, ∑ z : Z, a u z ≤ c u) ∧
      (∀ z, ∑ u : U, a u z = ell z)) ↔
    ∀ T : Finset Z,
      ∑ z ∈ T, ell z ≤ ∑ u : U, min (c u) (∑ z ∈ T, k z u) :=
  bipartite_ecap_alloc_iff c ell (fun u z => k z u)

end IndependentEmitter

/-!
## 6. Joint Cut Theorem & Two-Maxflow Corollary
-/

section JointCut

variable {D T : Type*} [Fintype D] [Fintype T] [DecidableEq D] [DecidableEq T]

/-- **Theorem 6(a) (Joint Cut Theorem)**:
    Given donors `D` with retained capacities `d : D → ℕ` and optional capacities `e : D → ℕ`,
    terminals `T` with demands `b : T → ℕ`, bipartite incidence `adj : D → T → Prop`,
    and helper-loss budget `L : ℕ`, direct delivery meeting all `b z` while charging
    at most `L` optional units is feasible iff for every `S : Finset T`,
    `∑ z ∈ S, b z ≤ D(S) + min (E(S)) L`. -/
theorem joint_cut_iff
    (adj : D → T → Prop) [DecidableRel adj]
    (d e : D → ℕ) (b : T → ℕ) (L : ℕ) :
    (∃ x o : D → T → ℕ,
      (∀ u z, ¬adj u z → x u z = 0 ∧ o u z = 0) ∧
      (∀ u, ∑ z : T, x u z ≤ d u) ∧
      (∀ u, ∑ z : T, o u z ≤ e u) ∧
      (∑ u : D, ∑ z : T, o u z ≤ L) ∧
      (∀ z, ∑ u : D, (x u z + o u z) = b z)) ↔
    ∀ S : Finset T,
      ∑ z ∈ S, b z ≤
        (∑ u ∈ Finset.univ.filter (fun u => ∃ z ∈ S, adj u z), d u) +
        min (∑ u ∈ Finset.univ.filter (fun u => ∃ z ∈ S, adj u z), e u) L := by
  constructor
  · rintro ⟨x, o, hzero, hd, he, hL, hb⟩ S
    let N := Finset.univ.filter fun u : D => ∃ z ∈ S, adj u z
    have hsplit : ∑ z ∈ S, b z =
        (∑ u ∈ N, ∑ z ∈ S, x u z) + (∑ u ∈ N, ∑ z ∈ S, o u z) := by
      calc ∑ z ∈ S, b z
          = ∑ z ∈ S, ∑ u : D, (x u z + o u z) := Finset.sum_congr rfl fun z _ => (hb z).symm
        _ = ∑ u : D, ∑ z ∈ S, (x u z + o u z) := Finset.sum_comm
        _ = ∑ u : D, (∑ z ∈ S, x u z + ∑ z ∈ S, o u z) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
        _ = ∑ u ∈ N, (∑ z ∈ S, x u z + ∑ z ∈ S, o u z) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
            have hx0 : ∑ z ∈ S, x u z = 0 := Finset.sum_eq_zero fun z hz =>
              (hzero u z fun ha => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, z, hz, ha⟩)).1
            have ho0 : ∑ z ∈ S, o u z = 0 := Finset.sum_eq_zero fun z hz =>
              (hzero u z fun ha => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, z, hz, ha⟩)).2
            omega
        _ = _ := Finset.sum_add_distrib
    rw [hsplit]
    have hx_le : ∑ u ∈ N, ∑ z ∈ S, x u z ≤ ∑ u ∈ N, d u :=
      Finset.sum_le_sum fun u _ =>
        le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (hd u)
    have ho_le1 : ∑ u ∈ N, ∑ z ∈ S, o u z ≤ ∑ u ∈ N, e u :=
      Finset.sum_le_sum fun u _ =>
        le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (he u)
    have ho_le2 : ∑ u ∈ N, ∑ z ∈ S, o u z ≤ L := by
      calc ∑ u ∈ N, ∑ z ∈ S, o u z
          ≤ ∑ u : D, ∑ z ∈ S, o u z :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ ≤ ∑ u : D, ∑ z : T, o u z :=
            Finset.sum_le_sum fun u _ =>
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ ≤ L := hL
    have : ∑ u ∈ N, ∑ z ∈ S, o u z ≤ min (∑ u ∈ N, e u) L := le_min ho_le1 ho_le2
    change ∑ u ∈ N, ∑ z ∈ S, x u z + ∑ u ∈ N, ∑ z ∈ S, o u z ≤
      ∑ u ∈ N, d u + min (∑ u ∈ N, e u) L
    omega
  · intro hcut
    classical
    let α' := D ⊕ Unit
    let β' := T ⊕ D
    let adj' : α' → β' → Prop := fun a b' =>
      match a, b' with
      | Sum.inl u, Sum.inl z => adj u z
      | Sum.inl u, Sum.inr u' => u = u'
      | Sum.inr (), Sum.inl _ => False
      | Sum.inr (), Sum.inr _ => True
    let cap' : α' → ℕ := fun a =>
      match a with
      | Sum.inl u => d u + e u
      | Sum.inr () => L
    let dem' : β' → ℕ := fun b' =>
      match b' with
      | Sum.inl z => b z
      | Sum.inr u => e u
    have hhall' : ∀ S' : Finset β',
        ∑ v ∈ S', dem' v ≤
          ∑ a ∈ Finset.univ.filter (fun a => ∃ v ∈ S', adj' a v), cap' a := by
      intro S'
      let ST : Finset T := Finset.univ.filter fun z => Sum.inl z ∈ S'
      let SD : Finset D := Finset.univ.filter fun u => Sum.inr u ∈ S'
      let NST : Finset D := Finset.univ.filter fun u => ∃ z ∈ ST, adj u z
      have hdem_eq : ∑ v ∈ S', dem' v = ∑ z ∈ ST, b z + ∑ u ∈ SD, e u := by
        have hpart : S' = ST.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            SD.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext v; cases v <;> simp [ST, SD]
        rw [hpart, Finset.sum_union]
        · simp [dem']
        · refine Finset.disjoint_left.mpr fun v h1 h2 => by
            simp at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
      rw [hdem_eq]
      by_cases hSD : SD.Nonempty
      · -- `inr ()` is in the neighborhood!
        have hnbr_eq : Finset.univ.filter (fun a : α' => ∃ v ∈ S', adj' a v) =
            (NST ∪ SD).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr ()} := by
          ext a
          cases a with
          | inl u =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_singleton, NST, ST, SD]
            constructor
            · rintro ⟨v, hv, hadj⟩
              cases v with
              | inl z => exact Or.inl ⟨u, Or.inl ⟨z, hv, hadj⟩, rfl⟩
              | inr u' =>
                simp [adj'] at hadj; subst hadj
                exact Or.inl ⟨u, Or.inr hv, rfl⟩
            · rintro (⟨u', ⟨z, hz, hadj⟩ | hu', heq⟩ | h)
              · cases heq; exact ⟨Sum.inl z, hz, hadj⟩
              · cases heq; exact ⟨Sum.inr u, hu', rfl⟩
              · cases h
          | inr u =>
            cases u
            obtain ⟨u0, hu0⟩ := hSD
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_singleton, or_true, iff_true]
            exact ⟨Sum.inr u0, (Finset.mem_filter.mp hu0).2, trivial⟩
        rw [hnbr_eq, Finset.sum_union]
        · simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_singleton, cap']
          have hsub_sum : ∑ u ∈ NST, d u + ∑ u ∈ SD, e u ≤ ∑ u ∈ NST ∪ SD, (d u + e u) := by
            have h1 : ∑ u ∈ NST ∪ SD, (d u + e u) =
                ∑ u ∈ NST ∪ SD, d u + ∑ u ∈ NST ∪ SD, e u := Finset.sum_add_distrib
            rw [h1]
            exact Nat.add_le_add
              (Finset.sum_le_sum_of_subset Finset.subset_union_left)
              (Finset.sum_le_sum_of_subset Finset.subset_union_right)
          have hcut_ST : ∑ z ∈ ST, b z ≤ ∑ u ∈ NST, d u + min (∑ u ∈ NST, e u) L := hcut ST
          have hmin : min (∑ u ∈ NST, e u) L ≤ L := min_le_right _ _
          omega
        · refine Finset.disjoint_left.mpr fun a h1 h2 => by
            simp at h1 h2; obtain ⟨_, _, rfl⟩ := h1; cases h2
      · -- `SD = ∅`, so `inr ()` is NOT in the neighborhood, and `∑ u ∈ SD, e u = 0`.
        rw [Finset.not_nonempty_iff_eq_empty] at hSD
        have hnbr_eq : Finset.univ.filter (fun a : α' => ∃ v ∈ S', adj' a v) =
            NST.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext a
          cases a with
          | inl u =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk, NST, ST]
            constructor
            · rintro ⟨v, hv, hadj⟩
              cases v with
              | inl z => exact ⟨u, ⟨z, hv, hadj⟩, rfl⟩
              | inr u' =>
                have hm : u' ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hv⟩
                rw [hSD] at hm; exact absurd hm (Finset.notMem_empty _)
            · rintro ⟨u', ⟨z, hz, hadj⟩, heq⟩
              cases heq; exact ⟨Sum.inl z, hz, hadj⟩
          | inr u =>
            cases u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨v, hv, hadj⟩
              cases v with
              | inl z => exact hadj.elim
              | inr u' =>
                have hm : u' ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hv⟩
                rw [hSD] at hm; exact absurd hm (Finset.notMem_empty _)
            · rintro ⟨_, _, h⟩; cases h
        rw [hnbr_eq, hSD]
        simp only [Finset.sum_empty, add_zero, Finset.sum_map, Function.Embedding.coeFn_mk, cap']
        rw [Finset.sum_add_distrib]
        exact le_trans (hcut ST) (Nat.add_le_add_left (min_le_left _ _) _)
    obtain ⟨w, hw0, hwcap, hwdem⟩ := (bipartite_alloc_iff adj' cap' dem').mpr hhall'
    -- Extract total sent by donor `u` to real terminals, split into `x` (≤ d u) and `o` (≤ e u).
    let flow : D → T → ℕ := fun u z => w (Sum.inl u) (Sum.inl z)
    let optUsed : D → ℕ := fun u => w (Sum.inr ()) (Sum.inr u)
    have hopt_sum_le : ∑ u : D, optUsed u ≤ L := by
      have h := hwcap (Sum.inr ())
      have hge : ∑ u : D, w (Sum.inr ()) (Sum.inr u) ≤ ∑ v : β', w (Sum.inr ()) v := by
        have hsub : Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ (Finset.univ : Finset β') :=
          Finset.subset_univ _
        simpa using Finset.sum_le_sum_of_subset hsub (f := fun v => w (Sum.inr ()) v)
      exact le_trans hge h
    have hflow_le : ∀ u : D, ∑ z : T, flow u z ≤ d u + optUsed u := by
      intro u
      have hc := hwcap (Sum.inl u)
      have hd_u := hwdem (Sum.inr u)
      have hsplit_d : ∑ a : α', w a (Sum.inr u) =
          w (Sum.inl u) (Sum.inr u) + w (Sum.inr ()) (Sum.inr u) := by
        rw [Fintype.sum_sum_type]
        simp only [Fintype.sum_unique]
        congr 1
        refine Finset.sum_eq_single u (fun u' _ hne => ?_) (by simp)
        exact (hw0 (Sum.inl u') (Sum.inr u) hne).symm ▸ rfl
      rw [hsplit_d] at hd_u
      have hsplit_c : ∑ v : β', w (Sum.inl u) v =
          ∑ z : T, w (Sum.inl u) (Sum.inl z) + ∑ u' : D, w (Sum.inl u) (Sum.inr u') := by
        rw [Fintype.sum_sum_type]
      rw [hsplit_c] at hc
      have hsingle_u : w (Sum.inl u) (Sum.inr u) ≤ ∑ u' : D, w (Sum.inl u) (Sum.inr u') :=
        Finset.single_le_sum (f := fun u' => w (Sum.inl u) (Sum.inr u'))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      dsimp only [flow, optUsed, cap', dem'] at *
      omega
    -- Split each donor row `flow u` into `x u` with sum ≤ `d u` and `o u` with sum ≤ `min (optUsed u) (e u)`.
    have hex_split : ∀ u : D,
        ∃ (xu ou : T → ℕ),
          (∀ z, xu z + ou z = flow u z) ∧
          (∑ z : T, xu z ≤ d u) ∧
          (∑ z : T, ou z ≤ min (optUsed u) (e u)) := by
      intro u
      have htot := hflow_le u
      have hopt_le_e : optUsed u ≤ e u := by
        have hd_u := hwdem (Sum.inr u)
        rw [Fintype.sum_sum_type] at hd_u
        have h1 : w (Sum.inr ()) (Sum.inr u) ≤ ∑ a : Unit, w (Sum.inr a) (Sum.inr u) :=
          by simp [Fintype.sum_unique]
        dsimp only [optUsed, dem'] at *
        omega
      -- Helper: split any row `r : T → ℕ` into `a + b = r` with `∑ a ≤ p` and `∑ b ≤ q` when `∑ r ≤ p + q`.
      have hrow : ∀ (S : Finset T) (p q : ℕ), ∑ z ∈ S, flow u z ≤ p + q →
          ∃ (a b : T → ℕ), (∀ z ∈ S, a z + b z = flow u z) ∧
            ∑ z ∈ S, a z ≤ p ∧ ∑ z ∈ S, b z ≤ q := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro p q _; exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩
        | @insert z0 R hz0 ih =>
          intro p q hsum
          rw [Finset.sum_insert hz0] at hsum
          let az := min (flow u z0) p
          let bz := flow u z0 - az
          obtain ⟨aR, bR, heqR, hpa, hqb⟩ := ih (p - az) (q - bz) (by omega)
          refine ⟨fun z => if z = z0 then az else aR z,
                  fun z => if z = z0 then bz else bR z, ?_, ?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hR
            · simp [az, bz]
            · have hne : z ≠ z0 := fun h => hz0 (h ▸ hR)
              simp [hne, heqR z hR]
          · rw [Finset.sum_insert hz0]; simp only [ite_true]
            have hcongr : ∑ z ∈ R, (if z = z0 then az else aR z) = ∑ z ∈ R, aR z :=
              Finset.sum_congr rfl fun z hz => if_neg (fun (h : z = z0) => hz0 (h ▸ hz))
            rw [hcongr]; omega
          · rw [Finset.sum_insert hz0]; simp only [ite_true]
            have hcongr : ∑ z ∈ R, (if z = z0 then bz else bR z) = ∑ z ∈ R, bR z :=
              Finset.sum_congr rfl fun z hz => if_neg (fun (h : z = z0) => hz0 (h ▸ hz))
            rw [hcongr]; omega
      obtain ⟨xu, ou, heq, hdx, hou⟩ := hrow Finset.univ (d u) (optUsed u) htot
      exact ⟨xu, ou, fun z => heq z (Finset.mem_univ z), hdx, le_min hou (le_trans hou hopt_le_e)⟩
    choose x o hxo hxd hoe using hex_split
    refine ⟨x, o, ?_, hxd, fun u => le_trans (hoe u) (min_le_right _ _), ?_, ?_⟩
    · intro u z hna
      have hz := hw0 (Sum.inl u) (Sum.inl z) hna
      have hsum := hxo u z
      change x u z + o u z = w (Sum.inl u) (Sum.inl z) at hsum
      omega
    · calc ∑ u : D, ∑ z : T, o u z
          ≤ ∑ u : D, optUsed u := Finset.sum_le_sum fun u _ => le_trans (hoe u) (min_le_left _ _)
        _ ≤ L := hopt_sum_le
    · intro z
      calc ∑ u : D, (x u z + o u z)
          = ∑ u : D, flow u z := Finset.sum_congr rfl fun u _ => hxo u z
        _ = ∑ a : α', w a (Sum.inl z) := by
            rw [Fintype.sum_sum_type]
            simp only [Fintype.sum_unique]
            have : w (Sum.inr ()) (Sum.inl z) = 0 := hw0 (Sum.inr ()) (Sum.inl z) (fun h => h)
            simp [flow, this]
        _ = b z := hwdem (Sum.inl z)

end JointCut

end PaperY
