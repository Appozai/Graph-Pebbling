import PebblingBase

open scoped BigOperators

namespace PaperR2

/-! ## Twin graphs, false-twin equivalence, root regions, and LP_reach collapse -/

/-- Adding a true twin `none` to vertex `v : V` (embedded as `some v`). -/
def trueTwinGraph {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b = v ∨ G.Adj v b
    | some a, none => a = v ∨ G.Adj a v
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'.symm
    · rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'.symm
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

/-- Adding a false twin `none` to vertex `v : V` (same open neighborhood as `some v`). -/
def falseTwinGraph {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => G.Adj v b
    | some a, none => G.Adj a v
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

private lemma natCast_sum_int {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℤ) = ∑ x ∈ s, (f x : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Step 1 of exact twin-arc elimination: cancel a 2-cycle `some v ↔ none`,
raising balances at both `some v` and `none` by `+1`. -/
def cancelTwinCycle {V : Type*} [DecidableEq V] (v : V) (y : Flow (Option V)) : Flow (Option V) :=
  fun x w =>
    if (x = some v ∧ w = none) ∨ (x = none ∧ w = some v) then y x w - 1 else y x w

/-- Step 2 of exact twin-arc elimination: transfer one unit `some v → none → some w`
into the direct arc `some v → some w`. -/
def transferTwinArc {V : Type*} [DecidableEq V] (v w : V) (y : Flow (Option V)) : Flow (Option V) :=
  fun x z =>
    if x = some v ∧ z = none then y x z - 1
    else if x = none ∧ z = some w then y x z - 1
    else if x = some v ∧ z = some w then y x z + 1
    else y x z

/-- Step 3a: when `flowOut y none = 0` and `D none = 0`, delete all flow `some v → none`. -/
def dropTwinArc {V : Type*} [DecidableEq V] (v : V) (y : Flow (Option V)) : Flow (Option V) :=
  fun x z => if x = some v ∧ z = none then 0 else y x z

/-- Step 3b: when `flowOut y (some v) = 0` and `D (some v) = 0`, delete all flow `none → some v`. -/
def dropTwinArcRev {V : Type*} [DecidableEq V] (v : V) (y : Flow (Option V)) : Flow (Option V) :=
  fun x z => if x = none ∧ z = some v then 0 else y x z

private lemma sum_sub_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (a : α) (ha : 1 ≤ f a) :
    ∑ x : α, (if x = a then f x - 1 else f x) + 1 = ∑ x : α, f x := by
  have hpt : ∀ x : α, (if x = a then f x - 1 else f x) + (if x = a then 1 else 0) = f x := by
    intro x; by_cases h : x = a
    · subst h; simp; omega
    · simp [h]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hpt x)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hs
  simpa using hs

private lemma cancelTwinCycle_valid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {C D : Stock (Option V)} {y : Flow (Option V)}
    (hvalid : FlowValid (trueTwinGraph G v) C D y)
    (h1 : 1 ≤ y (some v) none) (h2 : 1 ≤ y none (some v)) :
    FlowValid (trueTwinGraph G v) C D (cancelTwinCycle v y) := by
  refine ⟨fun x w hp => hvalid.1 x w (by
      unfold cancelTwinCycle at hp; split_ifs at hp <;> omega), ?_⟩
  intro x
  have hbal := hvalid.2 x
  by_cases hx0 : x = none
  · subst hx0
    have hin : flowIn (cancelTwinCycle v y) none + 1 = flowIn y none := by
      unfold flowIn cancelTwinCycle
      have : ∀ u : Option V, (if (u = some v ∧ (none : Option V) = none) ∨ (u = none ∧ (none : Option V) = some v)
          then y u none - 1 else y u none) = if u = some v then y u none - 1 else y u none := by
        intro u; simp
      rw [Finset.sum_congr rfl fun u _ => this u]; exact sum_sub_add_one (fun u => y u none) (some v) h1
    have hout : flowOut (cancelTwinCycle v y) none + 1 = flowOut y none := by
      unfold flowOut cancelTwinCycle
      have : ∀ w : Option V, (if ((none : Option V) = some v ∧ w = none) ∨ ((none : Option V) = none ∧ w = some v)
          then y none w - 1 else y none w) = if w = some v then y none w - 1 else y none w := by
        intro w; simp
      rw [Finset.sum_congr rfl fun w _ => this w]; exact sum_sub_add_one (fun w => y none w) (some v) h2
    omega
  · by_cases hxv : x = some v
    · subst hxv
      have hin : flowIn (cancelTwinCycle v y) (some v) + 1 = flowIn y (some v) := by
        unfold flowIn cancelTwinCycle
        have : ∀ u : Option V, (if (u = some v ∧ some v = none) ∨ (u = none ∧ some v = some v)
            then y u (some v) - 1 else y u (some v)) = if u = none then y u (some v) - 1 else y u (some v) := by
          intro u; simp
        rw [Finset.sum_congr rfl fun u _ => this u]; exact sum_sub_add_one (fun u => y u (some v)) none h2
      have hout : flowOut (cancelTwinCycle v y) (some v) + 1 = flowOut y (some v) := by
        unfold flowOut cancelTwinCycle
        have : ∀ w : Option V, (if (some v = some v ∧ w = none) ∨ (some v = none ∧ w = some v)
            then y (some v) w - 1 else y (some v) w) = if w = none then y (some v) w - 1 else y (some v) w := by
          intro w; simp
        rw [Finset.sum_congr rfl fun w _ => this w]; exact sum_sub_add_one (fun w => y (some v) w) none h1
      omega
    · have hin : flowIn (cancelTwinCycle v y) x = flowIn y x :=
        Finset.sum_congr rfl fun u _ => by unfold cancelTwinCycle; simp [hx0, hxv]
      have hout : flowOut (cancelTwinCycle v y) x = flowOut y x :=
        Finset.sum_congr rfl fun w _ => by unfold cancelTwinCycle; simp [hx0, hxv]
      rw [hin, hout]; exact hbal

private lemma transferTwinArc_valid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v w : V} {C D : Stock (Option V)} {y : Flow (Option V)}
    (hvalid : FlowValid (trueTwinGraph G v) C D y)
    (h1 : 1 ≤ y (some v) none) (h2 : 1 ≤ y none (some w)) (hne : w ≠ v) :
    FlowValid (trueTwinGraph G v) C D (transferTwinArc v w y) := by
  have hvw : G.Adj v w := by
    have := hvalid.1 none (some w) (by omega)
    exact this.resolve_left hne
  refine ⟨?_, ?_⟩
  · intro x z hp
    unfold transferTwinArc at hp
    split_ifs at hp with ha hb hc
    · exact hvalid.1 x z (by omega)
    · exact hvalid.1 x z (by omega)
    · rcases hc with ⟨rfl, rfl⟩; exact hvw
    · exact hvalid.1 x z hp
  · intro x
    have hbal := hvalid.2 x
    by_cases hx0 : x = none
    · subst hx0
      have hin : flowIn (transferTwinArc v w y) none + 1 = flowIn y none := by
        unfold flowIn transferTwinArc
        have : ∀ u : Option V, (if u = some v ∧ (none : Option V) = none then y u none - 1
            else if u = none ∧ (none : Option V) = some w then y u none - 1
            else if u = some v ∧ (none : Option V) = some w then y u none + 1
            else y u none) = if u = some v then y u none - 1 else y u none := by
          intro u; simp
        rw [Finset.sum_congr rfl fun u _ => this u]; exact sum_sub_add_one (fun u => y u none) (some v) h1
      have hout : flowOut (transferTwinArc v w y) none + 1 = flowOut y none := by
        unfold flowOut transferTwinArc
        have : ∀ z : Option V, (if (none : Option V) = some v ∧ z = none then y none z - 1
            else if (none : Option V) = none ∧ z = some w then y none z - 1
            else if (none : Option V) = some v ∧ z = some w then y none z + 1
            else y none z) = if z = some w then y none z - 1 else y none z := by
          intro z; simp
        rw [Finset.sum_congr rfl fun z _ => this z]; exact sum_sub_add_one (fun z => y none z) (some w) h2
      omega
    · by_cases hxv : x = some v
      · subst hxv
        have hin : flowIn (transferTwinArc v w y) (some v) = flowIn y (some v) :=
          Finset.sum_congr rfl fun u _ => by unfold transferTwinArc; simp [hne.symm]
        have hout : flowOut (transferTwinArc v w y) (some v) = flowOut y (some v) := by
          unfold flowOut transferTwinArc
          have hpt : ∀ z : Option V,
              (if some v = some v ∧ z = none then y (some v) z - 1
               else if some v = none ∧ z = some w then y (some v) z - 1
               else if some v = some v ∧ z = some w then y (some v) z + 1
               else y (some v) z) + (if z = none then 1 else 0) =
              y (some v) z + (if z = some w then 1 else 0) := by
            intro z
            by_cases hz1 : z = none
            · subst hz1; simp; omega
            · by_cases hz2 : z = some w
              · subst hz2; simp [hz1]
              · simp [hz1, hz2]
          have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => hpt z)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
          simp only [Finset.mem_univ, ↓reduceIte, true_and, Option.some_ne_none, false_and] at hs ⊢
          exact Nat.add_right_cancel hs
        rw [hin, hout]; exact hbal
      · by_cases hxw : x = some w
        · subst hxw
          have hin : flowIn (transferTwinArc v w y) (some w) = flowIn y (some w) := by
            unfold flowIn transferTwinArc
            have hpt : ∀ u : Option V,
                (if u = some v ∧ some w = none then y u (some w) - 1
                 else if u = none ∧ some w = some w then y u (some w) - 1
                 else if u = some v ∧ some w = some w then y u (some w) + 1
                 else y u (some w)) + (if u = none then 1 else 0) =
                y u (some w) + (if u = some v then 1 else 0) := by
              intro u
              by_cases hu1 : u = none
              · subst hu1; simp; omega
              · by_cases hu2 : u = some v
                · subst hu2; simp [hu1]
                · simp [hu1, hu2]
            have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => hpt u)
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
            simp only [Finset.mem_univ, ↓reduceIte, and_true, Option.some_ne_none, and_false] at hs ⊢
            exact Nat.add_right_cancel hs
          have hout : flowOut (transferTwinArc v w y) (some w) = flowOut y (some w) :=
            Finset.sum_congr rfl fun z _ => by unfold transferTwinArc; simp [hxv, hx0]
          rw [hin, hout]; exact hbal
        · have hin : flowIn (transferTwinArc v w y) x = flowIn y x :=
            Finset.sum_congr rfl fun u _ => by unfold transferTwinArc; simp [hx0, hxw]
          have hout : flowOut (transferTwinArc v w y) x = flowOut y x :=
            Finset.sum_congr rfl fun z _ => by unfold transferTwinArc; simp [hx0, hxv]
          rw [hin, hout]; exact hbal

/-- Unconditional fixed-root false-twin equivalence on flow reachability (for any target
stock `D` with zero demand at both twins `some v` and `none`). -/
theorem false_twin_flow_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (C D : Stock (Option V))
    (hDv : D (some v) = 0) (hDn : D none = 0) :
    (∃ y : Flow (Option V), FlowValid (trueTwinGraph G v) C D y) ↔
    (∃ y : Flow (Option V), FlowValid (falseTwinGraph G v) C D y) := by
  constructor
  · rintro ⟨y, hy⟩
    suffices h : ∀ k : ℕ, ∀ y : Flow (Option V),
        y (some v) none + y none (some v) = k →
        FlowValid (trueTwinGraph G v) C D y →
        ∃ y', FlowValid (falseTwinGraph G v) C D y' by
      exact h _ y rfl hy
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro y hk hy
      by_cases h0 : y (some v) none = 0 ∧ y none (some v) = 0
      · refine ⟨y, ?_, hy.2⟩
        intro x z hp
        have hadj := hy.1 x z hp
        cases x <;> cases z
        · exact hadj
        · rcases hadj with rfl | h'
          · exfalso; omega
          · exact h'
        · rcases hadj with rfl | h'
          · exfalso; omega
          · exact h'
        · exact hadj
      · by_cases hboth : 1 ≤ y (some v) none ∧ 1 ≤ y none (some v)
        · have hv' := cancelTwinCycle_valid hy hboth.1 hboth.2
          have hlt : cancelTwinCycle v y (some v) none + cancelTwinCycle v y none (some v) < k := by
            unfold cancelTwinCycle; simp; omega
          exact ih _ hlt _ rfl hv'
        · by_cases ha : 1 ≤ y (some v) none
          · have hb0 : y none (some v) = 0 := by omega
            by_cases hout : ∃ w : V, 1 ≤ y none (some w)
            · obtain ⟨w, hw⟩ := hout
              have hne : w ≠ v := fun h => by subst h; omega
              have hv' := transferTwinArc_valid hy ha hw hne
              have hlt : transferTwinArc v w y (some v) none + transferTwinArc v w y none (some v) < k := by
                unfold transferTwinArc; simp [hne.symm, hb0]; omega
              exact ih _ hlt _ rfl hv'
            · push Not at hout
              have hout0 : flowOut y none = 0 := by
                unfold flowOut
                refine Finset.sum_eq_zero fun z _ => ?_
                cases z with
                | none =>
                  by_contra h; exact hy.1 none none (by omega)
                | some w => have := hout w; omega
              have hdrop : FlowValid (trueTwinGraph G v) C D (dropTwinArc v y) := by
                refine ⟨fun x z hp => hy.1 x z (by unfold dropTwinArc at hp; split_ifs at hp <;> omega), ?_⟩
                intro x
                have hbal := hy.2 x
                by_cases hx0 : x = none
                · subst hx0
                  have ho : flowOut (dropTwinArc v y) none = 0 := by
                    have : ∀ z, dropTwinArc v y none z = y none z := fun z => by unfold dropTwinArc; simp
                    unfold flowOut; simp_rw [this]; exact hout0
                  rw [ho, hDn]; omega
                · by_cases hxv : x = some v
                  · subst hxv
                    have hin : flowIn (dropTwinArc v y) (some v) = flowIn y (some v) :=
                      Finset.sum_congr rfl fun u _ => by unfold dropTwinArc; simp
                    have ho_le : flowOut (dropTwinArc v y) (some v) ≤ flowOut y (some v) :=
                      Finset.sum_le_sum fun z _ => by unfold dropTwinArc; split_ifs <;> omega
                    rw [hin]; omega
                  · have hin : flowIn (dropTwinArc v y) x = flowIn y x :=
                      Finset.sum_congr rfl fun u _ => by unfold dropTwinArc; simp [hx0]
                    have ho : flowOut (dropTwinArc v y) x = flowOut y x :=
                      Finset.sum_congr rfl fun z _ => by unfold dropTwinArc; simp [hxv]
                    rw [hin, ho]; exact hbal
              have hlt : dropTwinArc v y (some v) none + dropTwinArc v y none (some v) < k := by
                unfold dropTwinArc; simp [hb0]; omega
              exact ih _ hlt _ rfl hdrop
          · have ha0 : y (some v) none = 0 := by omega
            have hb : 1 ≤ y none (some v) := by omega
            by_cases hout : ∃ w : V, 1 ≤ y (some v) (some w)
            · obtain ⟨w, hw⟩ := hout
              have hvw : G.Adj v w := hy.1 (some v) (some w) (by omega)
              have hne : v ≠ w := G.ne_of_adj hvw
              let y' : Flow (Option V) := fun x z =>
                if x = none ∧ z = some v then y x z - 1
                else if x = some v ∧ z = some w then y x z - 1
                else if x = none ∧ z = some w then y x z + 1
                else y x z
              have hv' : FlowValid (trueTwinGraph G v) C D y' := by
                refine ⟨fun x z hp => ?_, fun x => ?_⟩
                · dsimp [y'] at hp
                  split_ifs at hp with c1 c2 c3
                  · exact hy.1 x z (by omega)
                  · exact hy.1 x z (by omega)
                  · rcases c3 with ⟨rfl, rfl⟩; exact Or.inr hvw
                  · exact hy.1 x z hp
                · have hbal := hy.2 x
                  by_cases hxv : x = some v
                  · subst hxv
                    have hin : flowIn y' (some v) + 1 = flowIn y (some v) := by
                      unfold flowIn; dsimp [y']
                      have : ∀ u : Option V, (if u = none ∧ some v = some v then y u (some v) - 1
                          else if u = some v ∧ some v = some w then y u (some v) - 1
                          else if u = none ∧ some v = some w then y u (some v) + 1
                          else y u (some v)) = if u = none then y u (some v) - 1 else y u (some v) := by
                        intro u; simp [hne]
                      rw [Finset.sum_congr rfl fun u _ => this u]; exact sum_sub_add_one (fun u => y u (some v)) none hb
                    have ho : flowOut y' (some v) + 1 = flowOut y (some v) := by
                      unfold flowOut; dsimp [y']
                      simp only [Option.some_ne_none, false_and, ↓reduceIte, true_and]
                      exact sum_sub_add_one (fun z => y (some v) z) (some w) hw
                    omega
                  · by_cases hx0 : x = none
                    · subst hx0
                      have hin : flowIn y' none = flowIn y none :=
                        Finset.sum_congr rfl fun u _ => by dsimp [y']; simp
                      have ho : flowOut y' none = flowOut y none := by
                        unfold flowOut; dsimp [y']
                        have hpt : ∀ z : Option V,
                            (if (none : Option V) = none ∧ z = some v then y none z - 1
                             else if (none : Option V) = some v ∧ z = some w then y none z - 1
                             else if (none : Option V) = none ∧ z = some w then y none z + 1
                             else y none z) + (if z = some v then 1 else 0) =
                            y none z + (if z = some w then 1 else 0) := by
                          intro z
                          by_cases hz1 : z = some v
                          · subst hz1
                            simp only [true_and, ↓reduceIte, Option.some.injEq, hne]
                            omega
                          · by_cases hz2 : z = some w
                            · subst hz2; simp [hz1]
                            · simp [hz1, hz2]
                        have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => hpt z)
                        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
                        simp only [Finset.mem_univ, ↓reduceIte, true_and, reduceCtorEq, false_and] at hs ⊢
                        exact Nat.add_right_cancel hs
                      rw [hin, ho]; exact hbal
                    · by_cases hxw : x = some w
                      · subst hxw
                        have hin : flowIn y' (some w) = flowIn y (some w) := by
                          unfold flowIn; dsimp [y']
                          have hpt : ∀ u : Option V,
                              (if u = none ∧ some w = some v then y u (some w) - 1
                               else if u = some v ∧ some w = some w then y u (some w) - 1
                               else if u = none ∧ some w = some w then y u (some w) + 1
                               else y u (some w)) + (if u = some v then 1 else 0) =
                              y u (some w) + (if u = none then 1 else 0) := by
                            intro u
                            by_cases hu1 : u = some v
                            · subst hu1; simp [hne.symm]; omega
                            · by_cases hu2 : u = none
                              · subst hu2; simp [hu1, hne.symm]
                              · simp [hu1, hu2, hne.symm]
                          have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => hpt u)
                          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
                          simp only [Finset.mem_univ, ↓reduceIte, and_true, Option.some.injEq, hne.symm, and_false] at hs ⊢
                          exact Nat.add_right_cancel hs
                        have ho : flowOut y' (some w) = flowOut y (some w) :=
                          Finset.sum_congr rfl fun z _ => by dsimp [y']; simp [hxv]
                        rw [hin, ho]; exact hbal
                      · have hin : flowIn y' x = flowIn y x :=
                          Finset.sum_congr rfl fun u _ => by dsimp [y']; simp [hxv, hxw]
                        have ho : flowOut y' x = flowOut y x :=
                          Finset.sum_congr rfl fun z _ => by dsimp [y']; simp [hxv, hx0]
                        rw [hin, ho]; exact hbal
              have hlt : y' (some v) none + y' none (some v) < k := by
                dsimp [y']; simp [ha0]; omega
              exact ih _ hlt _ rfl hv'
            · push Not at hout
              have hout0 : flowOut y (some v) = 0 := by
                unfold flowOut
                refine Finset.sum_eq_zero fun z _ => ?_
                cases z with
                | none => exact ha0
                | some w => have := hout w; omega
              have hdrop : FlowValid (trueTwinGraph G v) C D (dropTwinArcRev v y) := by
                refine ⟨fun x z hp => hy.1 x z (by unfold dropTwinArcRev at hp; split_ifs at hp <;> omega), ?_⟩
                intro x
                have hbal := hy.2 x
                by_cases hxv : x = some v
                · subst hxv
                  have ho : flowOut (dropTwinArcRev v y) (some v) = 0 := by
                    have : ∀ z, dropTwinArcRev v y (some v) z = y (some v) z := fun z => by
                      unfold dropTwinArcRev; simp
                    unfold flowOut; simp_rw [this]; exact hout0
                  rw [ho, hDv]; omega
                · by_cases hx0 : x = none
                  · subst hx0
                    have hin : flowIn (dropTwinArcRev v y) none = flowIn y none :=
                      Finset.sum_congr rfl fun u _ => by unfold dropTwinArcRev; simp
                    have ho_le : flowOut (dropTwinArcRev v y) none ≤ flowOut y none :=
                      Finset.sum_le_sum fun z _ => by unfold dropTwinArcRev; split_ifs <;> omega
                    rw [hin]; omega
                  · have hin : flowIn (dropTwinArcRev v y) x = flowIn y x :=
                      Finset.sum_congr rfl fun u _ => by unfold dropTwinArcRev; simp [hxv]
                    have ho : flowOut (dropTwinArcRev v y) x = flowOut y x :=
                      Finset.sum_congr rfl fun z _ => by unfold dropTwinArcRev; simp [hx0]
                    rw [hin, ho]; exact hbal
              have hlt : dropTwinArcRev v y (some v) none + dropTwinArcRev v y none (some v) < k := by
                unfold dropTwinArcRev; simp [ha0]; omega
              exact ih _ hlt _ rfl hdrop
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_, hy.2⟩
    intro x w hpos
    have hadj := hy.1 x w hpos
    cases x <;> cases w
    · exact hadj
    · exact Or.inr hadj
    · exact Or.inr hadj
    · exact hadj

/-- Root-region structure: a subset `R ⊆ V` containing `a` such that `D = 1` on `R \ {a}`,
`D = 0` on `N_G(R)`, and every vertex in `R` reaches `a` inside `G[R]`. -/
structure RootRegion {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : V) (D : Stock V) where
  region : Finset V
  root_mem : a ∈ region
  root_zero : D a = 0
  one_on_region : ∀ v ∈ region, v ≠ a → D v = 1
  zero_on_boundary : ∀ v, v ∉ region → (∃ u ∈ region, G.Adj u v) → D v = 0

/-- Complement `K(D) = V \ R(D)`. -/
def RootRegion.comp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {D : Stock V} (R : RootRegion G a D) : Finset V :=
  Finset.univ \ R.region

/-- Exact surplus `S_D = |D| - (|V| - 1)` written additively as `|D| + 1 = |V| + S_D`. -/
def surplus {V : Type*} [Fintype V] (D : Stock V) : ℤ :=
  (mass D : ℤ) + 1 - (Fintype.card V : ℤ)

/-- Lifting an avoider `D` to a Class-0 weak cover `φ : (F, s) → (G, a)` using a root region `R`. -/
def liftRegionAvoid {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) (σ : V → U) (D : Stock V) (R : RootRegion G a D) : Stock U :=
  fun x =>
    if φ.toFun x ∈ R.region then
      if x = s then 0 else 1
    else
      if σ (φ.toFun x) = x then D (φ.toFun x) else 0

/-- Every vertex in `R.region` lifted upstairs holds at most 1 pebble (and `s` holds 0),
so no vertex of `φ⁻¹(R.region)` can fire before an external move enters `φ⁻¹(R.region)`. -/
lemma liftRegionAvoid_avoids {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) (σ : V → U) (hσ : ∀ v, φ.toFun (σ v) = v)
    (D : Stock V) (R : RootRegion G a D)
    (hno_enter : ∀ E : Stock V, Reach G D E →
      ∀ u ∈ R.region, ∀ w, w ∉ R.region → G.Adj w u → E w ≤ 1) :
    Avoids F (liftRegionAvoid φ σ D R) s := by
  -- Prove the stronger invariant: every reachable stock `E'` from `liftRegionAvoid`
  -- agrees with the initial values on `φ⁻¹(R.region)` and projects below some reachable `E`
  -- outside `φ⁻¹(R.region)`.
  have hinv : ∀ E' : Stock U, Reach F (liftRegionAvoid φ σ D R) E' →
      (∀ x, φ.toFun x ∈ R.region → E' x = if x = s then 0 else 1) ∧
      (∃ E : Stock V, Reach G D E ∧ ∀ v, v ∉ R.region → pushStock φ.toFun E' v ≤ E v) := by
    intro E' hr
    induction hr with
    | refl =>
      refine ⟨fun x hx => by simp [liftRegionAvoid, hx], D, Relation.ReflTransGen.refl, ?_⟩
      intro v hv
      unfold pushStock liftRegionAvoid
      have hsum : ∑ u ∈ Finset.univ.filter (fun u => φ.toFun u = v),
          (if φ.toFun u ∈ R.region then if u = s then 0 else 1
           else if σ (φ.toFun u) = u then D (φ.toFun u) else 0) =
          ∑ u ∈ Finset.univ.filter (fun u => φ.toFun u = v),
            (if σ v = u then D v else 0) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        simp at hu
        rw [hu]
        simp [hv]
      rw [hsum, Finset.sum_ite_eq]
      simp [hσ v]
    | @tail E1 E2 _ hstep ih =>
      obtain ⟨hR1, E, hRE, hle1⟩ := ih
      cases hstep with
      | @step u w hadj hge =>
        -- `u` cannot lie in `φ⁻¹(R.region)` because every vertex there has ≤ 1 pebble
        have hu_out : φ.toFun u ∉ R.region := by
          intro hu_in
          have := hR1 u hu_in
          split_ifs at this <;> omega
        -- `u` has ≥ 2 pebbles, so `pushStock E1 (φ u) ≥ 2`, hence `E (φ u) ≥ 2`
        have hEu_ge : 2 ≤ E (φ.toFun u) := by
          have h1 : 2 ≤ pushStock φ.toFun E1 (φ.toFun u) := by
            unfold pushStock
            have hu_mem : u ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u) := by simp
            exact le_trans hge (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_mem)
          exact le_trans h1 (hle1 (φ.toFun u) hu_out)
        -- `w` cannot lie in `φ⁻¹(R.region)` either, else `φ u ~ φ w` contradicts `hno_enter`
        have hw_out : φ.toFun w ∉ R.region := by
          intro hw_in
          cases φ.map_adj hadj with
          | inl heq => exact hu_out (heq ▸ hw_in)
          | inr hGadj =>
            have := hno_enter E hRE (φ.toFun w) hw_in (φ.toFun u) hu_out hGadj
            omega
        refine ⟨?_, ?_⟩
        · intro x hx
          have hxu : x ≠ u := fun h => hu_out (h ▸ hx)
          have hxw : x ≠ w := fun h => hw_out (h ▸ hx)
          simp [hxu, hxw, hR1 x hx]
        · -- Advance `E` along `φ u → φ w` (or stay put if collapsed)
          cases φ.map_adj hadj with
          | inl heq =>
            refine ⟨E, hRE, ?_⟩
            intro v hv
            have hne : u ≠ w := F.ne_of_adj hadj
            have hstep_le := pushStock_step_le φ (Move.step hadj hge)
            obtain ⟨Etmp, hopt, hle_tmp⟩ := hstep_le
            cases hopt with
            | inl hEq => exact le_trans (hle_tmp v) (hEq ▸ hle1 v hv)
            | inr hM =>
              cases hM with
              | @step u' w' hG _ =>
                have : pushStock φ.toFun E1 (φ.toFun u) = pushStock φ.toFun E1 (φ.toFun w) := by rw [heq]
                -- Contradicts `pushStock_step_le` only returning `Or.inr` when `G.Adj (φ u) (φ w)`;
                -- handle directly by observing `E2` stays below `E1` on collapsed move.
                have hpt_c : ∀ x,
                    (if x = u then E1 u - 2 else if x = w then E1 w + 1 else E1 x) +
                    (if x = u then 2 else 0) = E1 x + (if x = w then 1 else 0) := by
                  intro x; have hne := F.ne_of_adj hadj
                  by_cases hxu : x = u
                  · subst hxu; simp [hne]; omega
                  · by_cases hxw : x = w
                    · subst hxw; simp [hxu]
                    · simp [hxu, hxw]
                unfold pushStock
                by_cases hvu : v = φ.toFun u
                · have hvw : v = φ.toFun w := hvu.trans heq
                  have hu_m : u ∈ Finset.univ.filter (fun x => φ.toFun x = v) := by simp [hvu]
                  have hw_m : w ∈ Finset.univ.filter (fun x => φ.toFun x = v) := by simp [hvw]
                  have hs := Finset.sum_congr
                    (s₁ := Finset.univ.filter (fun x => φ.toFun x = v)) rfl (fun x _ => hpt_c x)
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
                  simp only [hu_m, hw_m, ↓reduceIte] at hs
                  have hle_v : ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = v), E1 x ≤ E v := hle1 v hv
                  change ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = v),
                      (if x = u then E1 u - 2 else if x = w then E1 w + 1 else E1 x) ≤ E v
                  omega
                · have hvw : v ≠ φ.toFun w := fun h => hvu (h.trans heq.symm)
                  have hs : ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = v),
                      (if x = u then E1 u - 2 else if x = w then E1 w + 1 else E1 x) =
                      ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = v), E1 x := by
                    refine Finset.sum_congr rfl fun x hx => ?_
                    simp at hx
                    have hxu : x ≠ u := fun h => hvu (hx.symm.trans (congrArg φ.toFun h))
                    have hxw : x ≠ w := fun h => hvw (hx.symm.trans (congrArg φ.toFun h))
                    simp [hxu, hxw]
                  rw [hs]; exact hle1 v hv
          | inr hGadj =>
            refine ⟨_, hRE.tail (Move.step hGadj hEu_ge), ?_⟩
            intro v hv
            have hne : u ≠ w := F.ne_of_adj hadj
            have hfne : φ.toFun u ≠ φ.toFun w := G.ne_of_adj hGadj
            by_cases hvu : v = φ.toFun u
            · subst hvu
              have hu_mem : u ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u) := by simp
              have hw_nmem : w ∉ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u) := by
                simp [hfne.symm]
              have hsum : ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u),
                  ((if x = u then E1 u - 2 else if x = w then E1 w + 1 else E1 x) +
                   (if x = u then 2 else 0)) =
                  ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u), E1 x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                by_cases hxu : x = u
                · subst hxu; simp; omega
                · have hxw : x ≠ w := fun h => hw_nmem (h ▸ hx)
                  simp [hxu, hxw]
              rw [Finset.sum_add_distrib] at hsum
              simp [hu_mem] at hsum
              have := hle1 (φ.toFun u) hu_out
              unfold pushStock at this ⊢
              simp only [↓reduceIte]
              omega
            · by_cases hvw : v = φ.toFun w
              · subst hvw
                have hw_mem : w ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun w) := by simp
                have hu_nmem : u ∉ Finset.univ.filter (fun x => φ.toFun x = φ.toFun w) := by
                  simp [hfne]
                have hsum : ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun w),
                    (if x = u then E1 u - 2 else if x = w then E1 w + 1 else E1 x) =
                    ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun w),
                      (E1 x + if x = w then 1 else 0) := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  have hxu : x ≠ u := fun h => hu_nmem (h ▸ hx)
                  by_cases hxw : x = w
                  · subst hxw; simp [hne.symm]
                  · simp [hxu, hxw]
                unfold pushStock
                rw [hsum, Finset.sum_add_distrib]
                simp [hw_mem]
                simp only [hvu, ↓reduceIte]
                have := hle1 (φ.toFun w) hw_out
                unfold pushStock at this
                omega
              · simp only [hvu, hvw, ↓reduceIte]
                have hsum : ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = v),
                    (if x = u then E1 u - 2 else if x = w then E1 w + 1 else E1 x) =
                    ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = v), E1 x := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  simp at hx
                  have hxu : x ≠ u := fun h => hvu (hx.symm.trans (congrArg φ.toFun h))
                  have hxw : x ≠ w := fun h => hvw (hx.symm.trans (congrArg φ.toFun h))
                  simp [hxu, hxw]
                unfold pushStock
                rw [hsum]
                exact hle1 v hv
  rintro ⟨E', hR', hEs⟩
  have h0 := (hinv E' hR').1 s (by rw [φ.map_root]; exact R.root_mem)
  simp at h0
  omega

/-- Mass of the lifted root-region avoiding stock. -/
lemma mass_liftRegionAvoid {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) (σ : V → U) (hσ : ∀ v, φ.toFun (σ v) = v)
    (D : Stock V) (R : RootRegion G a D) :
    (mass (liftRegionAvoid φ σ D R) : ℤ) =
      (mass D : ℤ) + ∑ v ∈ R.region, ((Finset.univ.filter (fun x : U => φ.toFun x = v)).card - 1 : ℤ) := by
  have hpart : ∀ g : U → ℤ, ∑ x : U, g x =
      ∑ v : V, ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v), g x := by
    intro g
    rw [Finset.sum_fiberwise_of_maps_to (g := φ.toFun) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hM_lhs : (mass (liftRegionAvoid φ σ D R) : ℤ) =
      ∑ v : V, ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v),
        (liftRegionAvoid φ σ D R x : ℤ) := by
    unfold mass
    rw [natCast_sum_int]
    exact hpart (fun x => (liftRegionAvoid φ σ D R x : ℤ))
  rw [hM_lhs]
  have hfibre : ∀ v : V,
      ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v),
        (liftRegionAvoid φ σ D R x : ℤ) =
      if v ∈ R.region then
        ((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - (if v = a then 1 else 0)
      else (D v : ℤ) := by
    intro v
    by_cases hv : v ∈ R.region
    · simp only [hv, ↓reduceIte]
      by_cases hva : v = a
      · have hs_mem : s ∈ Finset.univ.filter (fun x : U => φ.toFun x = a) := by simp [φ.map_root]
        have hcongr : ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = a),
            (liftRegionAvoid φ σ D R x : ℤ) =
            ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = a), (1 - if x = s then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp at hx
          have hxr : φ.toFun x ∈ R.region := by rw [hx]; exact R.root_mem
          unfold liftRegionAvoid
          simp only [hxr, ↓reduceIte]
          split_ifs <;> norm_num
        rw [hva]
        simp only [↓reduceIte]
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp [hs_mem]
      · simp only [hva, ↓reduceIte, sub_zero]
        have hcongr : ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v),
            (liftRegionAvoid φ σ D R x : ℤ) =
            ∑ _x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp at hx
          have hxs : x ≠ s := fun h => hva (hx.symm.trans (h ▸ φ.map_root))
          simp [liftRegionAvoid, hx, hv, hxs]
        rw [hcongr]
        simp
    · simp only [hv, ↓reduceIte]
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v),
          (liftRegionAvoid φ σ D R x : ℤ) =
          ∑ x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v), (if σ v = x then (D v : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp at hx
        simp [liftRegionAvoid, hx, hv]
      rw [hcongr, Finset.sum_ite_eq]
      simp [hσ v]
  simp_rw [hfibre]
  have hD_part : (mass D : ℤ) =
      ∑ v : V, if v ∈ R.region then (if v = a then 0 else 1) else (D v : ℤ) := by
    unfold mass
    rw [natCast_sum_int]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ R.region
    · simp only [hv, ↓reduceIte]
      by_cases hva : v = a
      · subst hva; simp [R.root_zero]
      · simp [hva, R.one_on_region v hv hva]
    · simp [hv]
  rw [hD_part]
  have hsub : ∑ v : V,
        (if v ∈ R.region then
          ((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - (if v = a then 1 else 0)
         else (D v : ℤ))
      - ∑ v : V, (if v ∈ R.region then (if v = a then (0 : ℤ) else 1) else (D v : ℤ))
      = ∑ v ∈ R.region, (((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - 1) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v : V,
          ((if v ∈ R.region then
            ((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - (if v = a then 1 else 0)
           else (D v : ℤ))
          - (if v ∈ R.region then (if v = a then (0 : ℤ) else 1) else (D v : ℤ)))
        = if v ∈ R.region then
            (((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - 1) else 0 := by
      intro v
      by_cases hv : v ∈ R.region
      · by_cases hva : v = a
        · rw [hva]; simp [R.root_mem]
        · simp [hv, hva]
      · simp [hv]
    simp_rw [hpt]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  linarith

/-- Universal Hitting-Set Lower Bound for Class-0 Weak Covers:
for every Class-0 weak cover `φ : (F, s) → (G, a)` and every `a`-avoider `D` with root region `R`,
the excess multiplicities `e_v = |φ⁻¹(v)| - 1` on `K(D) = V \ R` sum to at least `surplus D`. -/
theorem hitting_set_lower_bound {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) (hC0 : IsClass0 F s)
    (D : Stock V) (R : RootRegion G a D)
    (hno_enter : ∀ E : Stock V, Reach G D E →
      ∀ u ∈ R.region, ∀ w, w ∉ R.region → G.Adj w u → E w ≤ 1) :
    surplus D ≤ ∑ v ∈ R.comp, ((Finset.univ.filter (fun x : U => φ.toFun x = v)).card - 1 : ℤ) := by
  choose σ hσ using φ.surj
  have havoid := liftRegionAvoid_avoids φ σ hσ D R hno_enter
  have hlt : mass (liftRegionAvoid φ σ D R) < Fintype.card U := by
    by_contra hge
    push Not at hge
    exact havoid (hC0 _ hge)
  have hcard : (Fintype.card U : ℤ) =
      (Fintype.card V : ℤ) + ∑ v : V, (((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - 1) := by
    have hsum_c : (Fintype.card U : ℤ) =
        ∑ v : V, ((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) := by
      have hnat : Fintype.card U = ∑ v : V, (Finset.univ.filter (fun x : U => φ.toFun x = v)).card := by
        calc Fintype.card U = ∑ _x : U, 1 := by simp
          _ = ∑ v : V, ∑ _x ∈ Finset.univ.filter (fun x : U => φ.toFun x = v), 1 := by
              rw [Finset.sum_fiberwise_of_maps_to (g := φ.toFun) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          _ = ∑ v : V, (Finset.univ.filter (fun x : U => φ.toFun x = v)).card :=
              Finset.sum_congr rfl fun v _ => by simp
      rw [hnat, natCast_sum_int]
    rw [hsum_c, Finset.sum_sub_distrib]
    simp
  have hsplit : ∑ v : V, (((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - 1) =
      ∑ v ∈ R.region, (((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - 1) +
      ∑ v ∈ R.comp, (((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - 1) := by
    unfold RootRegion.comp
    have h := Finset.sum_sdiff (s₁ := R.region) (s₂ := Finset.univ)
      (f := fun v : V => ((Finset.univ.filter (fun x : U => φ.toFun x = v)).card : ℤ) - 1)
      (Finset.subset_univ _)
    linarith
  have hm := mass_liftRegionAvoid φ σ hσ D R
  have hlt_z : (mass (liftRegionAvoid φ σ D R) : ℤ) + 1 ≤ (Fintype.card U : ℤ) := by omega
  unfold surplus
  linarith

/-- Root-Region Killing Theorem: if `D` is a mass-`(p-1)` avoider with root region `R`,
then cloning any `v ∈ R \ {a}` (true or false twin) fails at mass `p`. -/
theorem root_region_killing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a v : V} (D : Stock V) (R : RootRegion G a D)
    (hv_in : v ∈ R.region) (hv_ne : v ≠ a)
    (hno_enter : ∀ E : Stock V, Reach G D E →
      ∀ u ∈ R.region, ∀ w, w ∉ R.region → G.Adj w u → E w ≤ 1) :
    let C' : Stock (Option V) := fun x => match x with | none => 1 | some u => D u
    mass C' = mass D + 1 ∧
    Avoids (trueTwinGraph G v) C' (some a) ∧
    Avoids (falseTwinGraph G v) C' (some a) := by
  intro C'
  have hmass : mass C' = mass D + 1 := by
    unfold mass
    rw [Fintype.sum_option]
    dsimp [C']
    omega
  let φ_true : WeakHom (trueTwinGraph G v) G (some a) a := {
    toFun := fun x => match x with | none => v | some u => u
    surj := fun u => ⟨some u, rfl⟩
    map_root := rfl
    map_adj := fun {x y} h => by
      cases x <;> cases y
      · exact h.elim
      · rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr h'
      · rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr h'
      · exact Or.inr h
  }
  let φ_false : WeakHom (falseTwinGraph G v) G (some a) a := {
    toFun := fun x => match x with | none => v | some u => u
    surj := fun u => ⟨some u, rfl⟩
    map_root := rfl
    map_adj := fun {x y} h => by
      cases x <;> cases y
      · exact h.elim
      · exact Or.inr h
      · exact Or.inr h
      · exact Or.inr h
  }
  have hEq : liftRegionAvoid φ_true some D R = C' := by
    funext x
    cases x with
    | none =>
      have hns : (none : Option V) ≠ some a := by simp
      simp [liftRegionAvoid, φ_true, hv_in, hns, C']
    | some u =>
      simp [liftRegionAvoid, φ_true, C']
      by_cases hu : u ∈ R.region
      · simp only [hu]
        by_cases hua : u = a
        · subst hua; simp [R.root_zero]
        · simp [hua, R.one_on_region u hu hua]
      · simp [hu]
  have hEqF : liftRegionAvoid φ_false some D R = C' := by
    funext x
    cases x with
    | none =>
      have hns : (none : Option V) ≠ some a := by simp
      simp [liftRegionAvoid, φ_false, hv_in, hns, C']
    | some u =>
      simp [liftRegionAvoid, φ_false, C']
      by_cases hu : u ∈ R.region
      · simp only [hu]
        by_cases hua : u = a
        · subst hua; simp [R.root_zero]
        · simp [hua, R.one_on_region u hu hua]
      · simp [hu]
  refine ⟨hmass, ?_, ?_⟩
  · rw [← hEq]; exact liftRegionAvoid_avoids φ_true some (fun _ => rfl) D R hno_enter
  · rw [← hEqF]; exact liftRegionAvoid_avoids φ_false some (fun _ => rfl) D R hno_enter

/-- Exact Class-0 `LP_reach` Collapse:
A vector `n : V → ℚ` is feasible for `LP_reach(G, a)` if `n v ≥ 1` for all `v` and
`∑_{v ∈ R} n v ≥ mass c` for every `a`-avoiding stock `c` and reachable set `R ⊆ V \ {a}`
(meaning no legal play from `c` can ever place a pebble on `V \ R` from inside `R`,
equivalently `c` avoids entering `V \ R`).
Whenever `(G, a)` is Class 0, the constant vector `n v = 1` is feasible and achieves
the minimum possible objective `|V|`. -/
def IsReachSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : V) (c : Stock V) (R : Finset V) : Prop :=
  a ∉ R ∧
  (∀ v, v ∉ R → c v = 0) ∧
  (∀ E : Stock V, Reach G c E → ∀ u, u ∉ R → ∀ w ∈ R, G.Adj w u → E w ≤ 1)

def LPReachFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : V) (n : V → ℚ) : Prop :=
  (∀ v : V, 1 ≤ n v) ∧
  ∀ (c : Stock V) (R : Finset V), IsReachSet G a c R →
    (mass c : ℚ) ≤ ∑ v ∈ R, n v

theorem reachable_excess_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {c : Stock V} {R : Finset V}
    (hR : IsReachSet G a c R) {p : ℕ} (hp : IsPebblingBound G a p) :
    mass c + Fintype.card V ≤ p + R.card := by
  let S : Finset V := Finset.univ \ R
  have ha_S : a ∈ S := by simp [S, hR.1]
  let pad : Stock V := fun v => if v ∈ S then (if v = a then 0 else 1) else c v
  -- No legal sequence from `pad` can fire inside `S` or enter `S`
  have hinv : ∀ E' : Stock V, Reach G pad E' →
      (∀ v ∈ S, E' v = if v = a then 0 else 1) ∧
      (∃ E : Stock V, Reach G c E ∧ ∀ v ∈ R, E' v ≤ E v) := by
    intro E' hr
    induction hr with
    | refl =>
      refine ⟨fun v hv => by simp [pad, hv], c, Relation.ReflTransGen.refl, ?_⟩
      intro v hv
      have : v ∉ S := by simp [S, hv]
      simp [pad, this]
    | @tail E1 E2 _ hstep ih =>
      obtain ⟨hS1, E, hRE, hle1⟩ := ih
      cases hstep with
      | @step u w hadj hge =>
        have hu_R : u ∈ R := by
          by_contra hu_nR
          have hu_S : u ∈ S := by simp [S, hu_nR]
          have := hS1 u hu_S
          split_ifs at this <;> omega
        have hEu_ge : 2 ≤ E u := le_trans hge (hle1 u hu_R)
        have hw_R : w ∈ R := by
          by_contra hw_nR
          have := hR.2.2 E hRE w hw_nR u hu_R hadj
          omega
        refine ⟨?_, _, hRE.tail (Move.step hadj hEu_ge), ?_⟩
        · intro v hv
          have hvu : v ≠ u := fun h => by rw [h] at hv; exact (Finset.mem_sdiff.mp hv).2 hu_R
          have hvw : v ≠ w := fun h => by rw [h] at hv; exact (Finset.mem_sdiff.mp hv).2 hw_R
          simp [hvu, hvw, hS1 v hv]
        · intro v hv
          have hne : u ≠ w := G.ne_of_adj hadj
          by_cases hvu : v = u
          · rw [hvu]; simp; have := hle1 u hu_R; omega
          · by_cases hvw : v = w
            · rw [hvw]; simp [hne.symm]; have := hle1 w hw_R; omega
            · simp [hvu, hvw]; exact hle1 v hv
  have havoid : Avoids G pad a := by
    rintro ⟨E', hR', hEa⟩
    have := (hinv E' hR').1 a ha_S
    simp at this
    omega
  have hlt : mass pad < p := by
    by_contra hge
    push Not at hge
    exact havoid (hp pad hge)
  have hmass_pad : mass pad = mass c + (Fintype.card V - R.card - 1) := by
    have hsplit_pad : mass pad = (∑ v ∈ S, pad v) + (∑ v ∈ R, pad v) := by
      unfold mass
      have := Finset.sum_sdiff (s₁ := R) (s₂ := Finset.univ) (f := pad) (Finset.subset_univ _)
      exact this.symm
    have hS_sum : ∑ v ∈ S, pad v = S.card - 1 := by
      have hc : ∑ v ∈ S, pad v = ∑ v ∈ S, (1 - if v = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        simp [pad, hv]
        split_ifs <;> omega
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha_S⟩
      rw [hc]
      have hs := Finset.sum_tsub_distrib (s := S) (f := fun _ => (1 : ℕ))
        (g := fun v => if v = a then (1 : ℕ) else 0) (fun v _ => by split_ifs <;> omega)
      rw [hs, Finset.sum_ite_eq']
      simp [ha_S]
    have hR_sum : ∑ v ∈ R, pad v = mass c := by
      have h1 : ∑ v ∈ R, pad v = ∑ v ∈ R, c v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have : v ∉ S := by simp [S, hv]
        simp [pad, this]
      rw [h1]
      unfold mass
      have hsd := Finset.sum_sdiff (s₁ := R) (s₂ := Finset.univ) (f := c) (Finset.subset_univ _)
      have hzero : ∑ v ∈ Finset.univ \ R, c v = 0 :=
        Finset.sum_eq_zero fun v hv => hR.2.1 v (Finset.mem_sdiff.mp hv).2
      rw [hzero, zero_add] at hsd
      exact hsd
    have hScard : S.card = Fintype.card V - R.card := by
      simp [S, Finset.card_sdiff]
    omega
  have hScard_pos : R.card + 1 ≤ Fintype.card V := by
    have : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha_S⟩
    have : S.card = Fintype.card V - R.card := by simp [S, Finset.card_sdiff]
    have : R.card ≤ Fintype.card V := Finset.card_le_univ R
    omega
  omega

theorem lp_reach_class0_collapse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} (hC0 : IsClass0 G a) :
    LPReachFeasible G a (fun _ => 1) ∧
    (∑ _v : V, (1 : ℚ)) = (Fintype.card V : ℚ) ∧
    ∀ n : V → ℚ, LPReachFeasible G a n → (Fintype.card V : ℚ) ≤ ∑ v : V, n v := by
  refine ⟨⟨fun _ => le_rfl, ?_⟩, by simp, ?_⟩
  · intro c R hR
    have h := reachable_excess_bound hR hC0
    have hle : mass c ≤ R.card := by omega
    calc (mass c : ℚ) ≤ (R.card : ℚ) := by exact_mod_cast hle
      _ = ∑ _v ∈ R, (1 : ℚ) := by simp
  · intro n hn
    calc (Fintype.card V : ℚ) = ∑ _v : V, (1 : ℚ) := by simp
      _ ≤ ∑ v : V, n v := Finset.sum_le_sum fun v _ => hn.1 v

/-- Pairwise Intersection Constraint: if `p(G, a) > |V|`, no two mass-`(p-1)` avoiders
with root regions `R_1, R_2` can have disjoint complements `K_1 ∩ K_2 = ∅`. -/
theorem pairwise_comp_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : ℕ}
    (hp : IsPebblingBound G a p) (hgt : Fintype.card V < p)
    (D₁ D₂ : Stock V) (R₁ : RootRegion G a D₁) (R₂ : RootRegion G a D₂)
    (hm₁ : mass D₁ + 1 = p) (hm₂ : mass D₂ + 1 = p)
    (hno₁ : ∀ E : Stock V, Reach G D₁ E →
      ∀ u ∈ R₁.region, ∀ w, w ∉ R₁.region → G.Adj w u → E w ≤ 1)
    (hno₂ : ∀ E : Stock V, Reach G D₂ E →
      ∀ u ∈ R₂.region, ∀ w, w ∉ R₂.region → G.Adj w u → E w ≤ 1) :
    (R₁.comp ∩ R₂.comp).Nonempty := by
  by_contra hdisj
  rw [Finset.not_nonempty_iff_eq_empty] at hdisj
  have hK1_sub_R2 : ∀ v, v ∈ R₁.comp → v ∈ R₂.region := by
    intro v hv
    by_contra hnr
    have hv2 : v ∈ R₂.comp := by simp [RootRegion.comp, hnr]
    have : v ∈ R₁.comp ∩ R₂.comp := Finset.mem_inter.mpr ⟨hv, hv2⟩
    simp [hdisj] at this
  have hK2_sub_R1 : ∀ v, v ∈ R₂.comp → v ∈ R₁.region := by
    intro v hv
    by_contra hnr
    have hv1 : v ∈ R₁.comp := by simp [RootRegion.comp, hnr]
    have : v ∈ R₁.comp ∩ R₂.comp := Finset.mem_inter.mpr ⟨hv1, hv⟩
    simp [hdisj] at this
  -- Glue `D₁` on `K₁`, `D₂` on `K₂`, `0` at `a`, and `1` on `R₁ ∩ R₂ \ {a}`.
  let D12 : Stock V := fun v =>
    if v ∈ R₁.comp then D₁ v
    else if v ∈ R₂.comp then D₂ v
    else if v = a then 0 else 1
  -- No vertex in `R₁ ∩ R₂` or boundary ever fires; `K₁` and `K₂` evolve independently.
  have hinv : ∀ E' : Stock V, Reach G D12 E' →
      (∀ v, v ∈ R₁.region → v ∈ R₂.region → E' v = if v = a then 0 else 1) ∧
      (∃ E₁, Reach G D₁ E₁ ∧ ∀ v ∈ R₁.comp, E' v ≤ E₁ v) ∧
      (∃ E₂, Reach G D₂ E₂ ∧ ∀ v ∈ R₂.comp, E' v ≤ E₂ v) := by
    intro E' hr
    induction hr with
    | refl =>
      refine ⟨?_, ⟨D₁, Relation.ReflTransGen.refl, ?_⟩, ⟨D₂, Relation.ReflTransGen.refl, ?_⟩⟩
      · intro v h1 h2
        have hn1 : v ∉ R₁.comp := by simp [RootRegion.comp, h1]
        have hn2 : v ∉ R₂.comp := by simp [RootRegion.comp, h2]
        simp [D12, hn1, hn2]
      · intro v hv; simp [D12, hv]
      · intro v hv
        have hn1 : v ∉ R₁.comp := by simp [RootRegion.comp, hK2_sub_R1 v hv]
        simp [D12, hn1, hv]
    | @tail E1 E2 _ hstep ih =>
      obtain ⟨hmid, ⟨F₁, hRF₁, hle₁⟩, ⟨F₂, hRF₂, hle₂⟩⟩ := ih
      cases hstep with
      | @step u w hadj hge =>
        -- `u` cannot be in `R₁ ∩ R₂` since those vertices hold ≤ 1
        have hu_case : u ∈ R₁.comp ∨ u ∈ R₂.comp := by
          by_contra hc
          push Not at hc
          have h1 : u ∈ R₁.region := by simpa [RootRegion.comp] using hc.1
          have h2 : u ∈ R₂.region := by simpa [RootRegion.comp] using hc.2
          have := hmid u h1 h2
          split_ifs at this <;> omega
        cases hu_case with
        | inl hu1 =>
          have hFu : 2 ≤ F₁ u := le_trans hge (hle₁ u hu1)
          have hw1 : w ∈ R₁.comp := by
            by_contra hnw
            have hwr : w ∈ R₁.region := by simpa [RootRegion.comp] using hnw
            have := hno₁ F₁ hRF₁ w hwr u (by simpa [RootRegion.comp] using hu1) hadj
            omega
          have hwu_n2 : u ∉ R₂.comp := by simp [RootRegion.comp, hK1_sub_R2 u hu1]
          have hww_n2 : w ∉ R₂.comp := by simp [RootRegion.comp, hK1_sub_R2 w hw1]
          refine ⟨?_, ⟨_, hRF₁.tail (Move.step hadj hFu), ?_⟩, ⟨F₂, hRF₂, ?_⟩⟩
          · intro v h1 h2
            have hvu : v ≠ u := fun h => by rw [h] at h1; exact (Finset.mem_sdiff.mp hu1).2 h1
            have hvw : v ≠ w := fun h => by rw [h] at h1; exact (Finset.mem_sdiff.mp hw1).2 h1
            simp [hvu, hvw, hmid v h1 h2]
          · intro v hv
            have hne : u ≠ w := G.ne_of_adj hadj
            by_cases hvu : v = u
            · rw [hvu]; simp; have := hle₁ u hu1; omega
            · by_cases hvw : v = w
              · rw [hvw]; simp [hne.symm]; have := hle₁ w hw1; omega
              · simp [hvu, hvw]; exact hle₁ v hv
          · intro v hv
            have hvu : v ≠ u := fun h => hwu_n2 (h ▸ hv)
            have hvw : v ≠ w := fun h => hww_n2 (h ▸ hv)
            simp [hvu, hvw]; exact hle₂ v hv
        | inr hu2 =>
          have hFu : 2 ≤ F₂ u := le_trans hge (hle₂ u hu2)
          have hw2 : w ∈ R₂.comp := by
            by_contra hnw
            have hwr : w ∈ R₂.region := by simpa [RootRegion.comp] using hnw
            have := hno₂ F₂ hRF₂ w hwr u (by simpa [RootRegion.comp] using hu2) hadj
            omega
          have hwu_n1 : u ∉ R₁.comp := by simp [RootRegion.comp, hK2_sub_R1 u hu2]
          have hww_n1 : w ∉ R₁.comp := by simp [RootRegion.comp, hK2_sub_R1 w hw2]
          refine ⟨?_, ⟨F₁, hRF₁, ?_⟩, ⟨_, hRF₂.tail (Move.step hadj hFu), ?_⟩⟩
          · intro v h1 h2
            have hvu : v ≠ u := fun h => by rw [h] at h2; exact (Finset.mem_sdiff.mp hu2).2 h2
            have hvw : v ≠ w := fun h => by rw [h] at h2; exact (Finset.mem_sdiff.mp hw2).2 h2
            simp [hvu, hvw, hmid v h1 h2]
          · intro v hv
            have hvu : v ≠ u := fun h => hwu_n1 (h ▸ hv)
            have hvw : v ≠ w := fun h => hww_n1 (h ▸ hv)
            simp [hvu, hvw]; exact hle₁ v hv
          · intro v hv
            have hne : u ≠ w := G.ne_of_adj hadj
            by_cases hvu : v = u
            · rw [hvu]; simp; have := hle₂ u hu2; omega
            · by_cases hvw : v = w
              · rw [hvw]; simp [hne.symm]; have := hle₂ w hw2; omega
              · simp [hvu, hvw]; exact hle₂ v hv
  have havoid : Avoids G D12 a := by
    rintro ⟨E', hR', hEa⟩
    have := (hinv E' hR').1 a R₁.root_mem R₂.root_mem
    simp at this
    omega
  have hmass_eq : (mass D12 : ℤ) = (mass D₁ : ℤ) + (mass D₂ : ℤ) - ((Fintype.card V : ℤ) - 1) := by
    have hpt : ∀ v : V, (D12 v : ℤ) + (if v = a then 0 else 1) = (D₁ v : ℤ) + (D₂ v : ℤ) := by
      intro v
      by_cases h1 : v ∈ R₁.comp
      · have h2r : v ∈ R₂.region := hK1_sub_R2 v h1
        have hva : v ≠ a := fun h => by subst h; exact (Finset.mem_sdiff.mp h1).2 R₁.root_mem
        simp [D12, h1, hva, R₂.one_on_region v h2r hva]
      · by_cases h2 : v ∈ R₂.comp
        · have h1r : v ∈ R₁.region := hK2_sub_R1 v h2
          have hva : v ≠ a := fun h => by subst h; exact (Finset.mem_sdiff.mp h2).2 R₂.root_mem
          simp [D12, h1, h2, hva, R₁.one_on_region v h1r hva, add_comm]
        · have h1r : v ∈ R₁.region := by simpa [RootRegion.comp] using h1
          have h2r : v ∈ R₂.region := by simpa [RootRegion.comp] using h2
          by_cases hva : v = a
          · subst hva; simp [D12, h1, h2, R₁.root_zero, R₂.root_zero]
          · simp [D12, h1, h2, hva, R₁.one_on_region v h1r hva, R₂.one_on_region v h2r hva]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hpt v)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hone : ∑ v : V, (if v = a then (0 : ℤ) else 1) = (Fintype.card V : ℤ) - 1 := by
      have : ∀ v : V, (if v = a then (0 : ℤ) else 1) = 1 - if v = a then 1 else 0 := by
        intro v; split_ifs <;> norm_num
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    unfold mass
    rw [natCast_sum_int, natCast_sum_int, natCast_sum_int]
    linarith
  have hmass_ge : p ≤ mass D12 := by omega
  exact havoid (hp D12 hmass_ge)

/-- Antipode Singleton-Fibre Obstruction:
given a 1-Lipschitz distance function `dist : V → ℕ` with `dist a = 0`, `dist v ≤ d` for all `v`,
if a weak cover `φ : (F, s) → (G, a)` has `|V(F)| = 2^d` and is Class 0 at `s`, then
every vertex `u` at distance `d` has a singleton fibre `|φ⁻¹(u)| = 1` (assuming `d ≥ 1`). -/
lemma dist_potential_noninc {U V : Type*} [Fintype U] [DecidableEq U]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) (dist : V → ℕ) (d : ℕ)
    (hdist_lip : ∀ {x y : V}, G.Adj x y → dist x ≤ dist y + 1 ∧ dist y ≤ dist x + 1)
    {C E : Stock U} (hr : Reach F C E) :
    ∑ x : U, E x * 2 ^ (d - dist (φ.toFun x)) ≤
    ∑ x : U, C x * 2 ^ (d - dist (φ.toFun x)) := by
  induction hr with
  | refl => exact le_rfl
  | @tail E1 E2 _ hstep ih =>
    refine le_trans ?_ ih
    cases hstep with
    | @step u w hadj hge =>
      have hne : u ≠ w := F.ne_of_adj hadj
      have hwt : 2 ^ (d - dist (φ.toFun w)) ≤ 2 * 2 ^ (d - dist (φ.toFun u)) := by
        have hstep_d : dist (φ.toFun u) ≤ dist (φ.toFun w) + 1 := by
          cases φ.map_adj hadj with
          | inl heq => rw [heq]; omega
          | inr hG => exact (hdist_lip hG).1
        have hexp : d - dist (φ.toFun w) ≤ (d - dist (φ.toFun u)) + 1 := by omega
        calc 2 ^ (d - dist (φ.toFun w))
            ≤ 2 ^ ((d - dist (φ.toFun u)) + 1) := Nat.pow_le_pow_right (by omega) hexp
          _ = 2 * 2 ^ (d - dist (φ.toFun u)) := by rw [pow_succ']
      have hpt : ∀ x : U,
          (if x = u then E1 u - 2 else if x = w then E1 w + 1 else E1 x) *
            2 ^ (d - dist (φ.toFun x)) +
          (if x = u then 2 * 2 ^ (d - dist (φ.toFun u)) else 0) =
          E1 x * 2 ^ (d - dist (φ.toFun x)) +
          (if x = w then 2 ^ (d - dist (φ.toFun w)) else 0) := by
        intro x
        by_cases hxu : x = u
        · subst hxu
          simp only [↓reduceIte, hne]
          have : (E1 x - 2) * 2 ^ (d - dist (φ.toFun x)) + 2 * 2 ^ (d - dist (φ.toFun x)) =
              ((E1 x - 2) + 2) * 2 ^ (d - dist (φ.toFun x)) := by rw [Nat.add_mul]
          rw [this, Nat.sub_add_cancel hge]; simp
        · by_cases hxw : x = w
          · subst hxw; simp [hxu, Nat.add_mul]
          · simp [hxu, hxw]
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hpt x)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
      simp only [Finset.mem_univ, ↓reduceIte] at hs
      dsimp only
      omega

theorem antipode_singleton_fibre {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a u : V}
    (φ : WeakHom F G s a) (dist : V → ℕ) (d : ℕ)
    (hd_pos : 1 ≤ d)
    (hdist_a : dist a = 0)
    (_hdist_pos : ∀ v, v ≠ a → 1 ≤ dist v)
    (_hdist_le : ∀ v, dist v ≤ d)
    (hdist_lip : ∀ {x y : V}, G.Adj x y → dist x ≤ dist y + 1 ∧ dist y ≤ dist x + 1)
    (hC0 : IsClass0 F s) (hcard : Fintype.card U = 2 ^ d)
    (hu_far : dist u = d) :
    (Finset.univ.filter (fun x : U => φ.toFun x = u)).card = 1 := by
  have hge1 : 1 ≤ (Finset.univ.filter (fun x : U => φ.toFun x = u)).card :=
    Finset.card_pos.mpr (by obtain ⟨x, hx⟩ := φ.surj u; exact ⟨x, by simp [hx]⟩)
  by_contra hne1
  have hge2 : 1 < (Finset.univ.filter (fun x : U => φ.toFun x = u)).card := by omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp hge2
  simp at hx₁ hx₂
  -- Stock: `(2^d - 1)` at `x₁` and `1` at `x₂`
  let C : Stock U := fun x =>
    if x = x₁ then 2 ^ d - 1 else if x = x₂ then 1 else 0
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
  have hmass_C : mass C = 2 ^ d := by
    unfold mass
    have hpt : ∀ x : U, C x = (if x = x₁ then 2 ^ d - 1 else 0) + (if x = x₂ then 1 else 0) := by
      intro x
      by_cases h1 : x = x₁
      · subst h1; simp [C, hxne]
      · by_cases h2 : x = x₂
        · subst h2; simp [C, h1]
        · simp [C, h1, h2]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp; omega
  -- Distance weight of `C` is exactly `2^d`, and any move strictly decreases it
  -- unless `d(φ(w)) < d(φ(u))`. Since `d(φ(x)) ≤ d`, no move can land in `φ⁻¹(u)`.
  have hpot_C : ∑ x : U, C x * 2 ^ (d - dist (φ.toFun x)) = 2 ^ d := by
    have hpt : ∀ x : U, C x * 2 ^ (d - dist (φ.toFun x)) =
        (if x = x₁ then 2 ^ d - 1 else 0) + (if x = x₂ then 1 else 0) := by
      intro x
      by_cases h1 : x = x₁
      · subst h1; simp [C, hx₁, hu_far, hxne]
      · by_cases h2 : x = x₂
        · subst h2; simp [C, hx₂, hu_far, h1]
        · simp [C, h1, h2]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp; omega
  -- Invariant: every reachable stock `E` with potential = `2^d` keeps `E x₂ = 1`
  have hwin : Wins F C s := hC0 C (by rw [hmass_C, hcard])
  obtain ⟨E, hR, hEs⟩ := hwin
  have hpot_E_ge : 2 ^ d ≤ ∑ x : U, E x * 2 ^ (d - dist (φ.toFun x)) := by
    calc 2 ^ d = 1 * 2 ^ (d - dist (φ.toFun s)) := by simp [φ.map_root, hdist_a]
      _ ≤ E s * 2 ^ (d - dist (φ.toFun s)) := Nat.mul_le_mul_right _ hEs
      _ ≤ ∑ x : U, E x * 2 ^ (d - dist (φ.toFun x)) :=
          Finset.single_le_sum (f := fun x => E x * 2 ^ (d - dist (φ.toFun x)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  -- Stronger step invariant: any play preserving potential `= 2^d` keeps `E x₂ = 1`
  have hkeep : ∀ E' : Stock U, Reach F C E' →
      ∑ x : U, E' x * 2 ^ (d - dist (φ.toFun x)) = 2 ^ d → E' x₂ = 1 := by
    intro E' hr'
    induction hr' with
    | refl => intro _; simp [C, hxne.symm]
    | @tail E1 E2 hpre hstep ih =>
      intro hpot2
      have hpot1_le := dist_potential_noninc φ dist d hdist_lip hpre
      have hstep_le : ∑ x : U, E2 x * 2 ^ (d - dist (φ.toFun x)) ≤
          ∑ x : U, E1 x * 2 ^ (d - dist (φ.toFun x)) :=
        dist_potential_noninc φ dist d hdist_lip (Relation.ReflTransGen.single hstep)
      have hpot1 : ∑ x : U, E1 x * 2 ^ (d - dist (φ.toFun x)) = 2 ^ d := by omega
      have hx2_1 : E1 x₂ = 1 := ih hpot1
      cases hstep with
      | @step y z hadj hge =>
        have hne : y ≠ z := F.ne_of_adj hadj
        have hy2 : y ≠ x₂ := fun h => by rw [h] at hge; omega
        have hz2 : z ≠ x₂ := by
          intro hz
          have hwy : 2 ≤ 2 * 2 ^ (d - dist (φ.toFun y)) := by
            have := Nat.one_le_pow (d - dist (φ.toFun y)) 2 (by omega)
            omega
          have hpt : ∀ x : U,
              (if x = y then E1 y - 2 else if x = x₂ then E1 x₂ + 1 else E1 x) *
                2 ^ (d - dist (φ.toFun x)) +
              (if x = y then 2 * 2 ^ (d - dist (φ.toFun y)) else 0) =
              E1 x * 2 ^ (d - dist (φ.toFun x)) +
              (if x = x₂ then 1 else 0) := by
            intro x
            by_cases hxy : x = y
            · subst hxy
              simp only [↓reduceIte, hy2]
              have : (E1 x - 2) * 2 ^ (d - dist (φ.toFun x)) + 2 * 2 ^ (d - dist (φ.toFun x)) =
                  ((E1 x - 2) + 2) * 2 ^ (d - dist (φ.toFun x)) := by rw [Nat.add_mul]
              rw [this, Nat.sub_add_cancel hge]; simp
            · by_cases hxz : x = x₂
              · subst hxz; simp [hxy, hx₂, hu_far]
              · simp [hxy, hxz]
          have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hpt x)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
          simp only [Finset.mem_univ, ↓reduceIte] at hs
          have hpot2_eq : ∑ x : U, (if x = y then E1 y - 2 else if x = x₂ then E1 x₂ + 1 else E1 x) *
              2 ^ (d - dist (φ.toFun x)) = 2 ^ d := by
            simpa [hz] using hpot2
          omega
        simp only [hy2.symm, hz2.symm, ↓reduceIte, hx2_1]
  have hpot_E_eq : ∑ x : U, E x * 2 ^ (d - dist (φ.toFun x)) = 2 ^ d := by
    have := dist_potential_noninc φ dist d hdist_lip hR
    omega
  have hx2_final : E x₂ = 1 := hkeep E hR hpot_E_eq
  have hx2_ne_s : x₂ ≠ s := by
    intro h
    have h1 : φ.toFun x₂ = a := by rw [h, φ.map_root]
    have h2 : dist u = 0 := by rw [← hx₂, h1, hdist_a]
    omega
  have hpot_two : 2 ^ d + 1 ≤ ∑ x : U, E x * 2 ^ (d - dist (φ.toFun x)) := by
    have h1 : E s * 2 ^ (d - dist (φ.toFun s)) + E x₂ * 2 ^ (d - dist (φ.toFun x₂)) ≤
        ∑ x : U, E x * 2 ^ (d - dist (φ.toFun x)) := by
      have hpair : ({s, x₂} : Finset U) ⊆ Finset.univ := Finset.subset_univ _
      calc E s * 2 ^ (d - dist (φ.toFun s)) + E x₂ * 2 ^ (d - dist (φ.toFun x₂))
          = ∑ x ∈ ({s, x₂} : Finset U), E x * 2 ^ (d - dist (φ.toFun x)) := by
            rw [Finset.sum_pair hx2_ne_s.symm]
        _ ≤ ∑ x : U, E x * 2 ^ (d - dist (φ.toFun x)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hs_term : 2 ^ d ≤ E s * 2 ^ (d - dist (φ.toFun s)) := by
      simp [φ.map_root, hdist_a]; exact hEs
    have hx2_term : 1 = E x₂ * 2 ^ (d - dist (φ.toFun x₂)) := by
      simp [hx2_final, hx₂, hu_far]
    omega
  omega

end PaperR2

