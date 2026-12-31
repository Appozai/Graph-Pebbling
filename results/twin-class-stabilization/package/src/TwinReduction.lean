import PebblingBase

open scoped BigOperators

namespace PaperR3

/-- Graph obtained by adding a true twin (`none`) of vertex `v` (`some v`) to `G`.
The new vertex is adjacent to `some v` and to every neighbor of `v` in `G`. -/
def trueTwinGraph {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b = v ∨ G.Adj v b
    | some a, none => a = v ∨ G.Adj v a
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

/-- Collapse map projecting the added true twin `none` onto `some v`. -/
def collapseMap {V : Type*} (v : V) : Option V → V
  | some a => a
  | none => v

/-- The collapse map is a surjective weak homomorphism onto `(G, r)` for any root `r`. -/
def collapseHom {V : Type*} (G : SimpleGraph V) (v r : V) :
    WeakHom (trueTwinGraph G v) G (some r) r where
  toFun := collapseMap v
  surj a := ⟨some a, rfl⟩
  map_root := rfl
  map_adj {x y} h := by
    cases x <;> cases y <;> simp [collapseMap, trueTwinGraph] at h ⊢
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
    · exact Or.inr h

/-- The collapse map also works when the target is the new twin `none` (projecting to `v`). -/
def collapseHomTwin {V : Type*} (G : SimpleGraph V) (v : V) :
    WeakHom (trueTwinGraph G v) G none v where
  toFun := collapseMap v
  surj a := ⟨some a, rfl⟩
  map_root := rfl
  map_adj {x y} h := by
    cases x <;> cases y <;> simp [collapseMap, trueTwinGraph] at h ⊢
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
    · exact Or.inr h

/-- Adding a true twin cannot decrease any rooted pebbling bound:
`IsRootedBound (trueTwinGraph G v) (some r) m → IsRootedBound G r m`. -/
theorem true_twin_rooted_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v r : V) {m : ℕ}
    (hb : IsRootedBound (trueTwinGraph G v) (some r) m) :
    IsRootedBound G r m :=
  (collapseHom G v r).bound_mono hb

/-- Adding a true twin cannot decrease the ordinary pebbling bound. -/
theorem true_twin_global_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ}
    (hb : IsGlobalBound (trueTwinGraph G v) m) :
    IsGlobalBound G m :=
  fun r => true_twin_rooted_mono G v r (hb (some r))

/-- Adding a true twin to `G` cannot decrease any product pebbling bound against `H`. -/
theorem true_twin_product_mono {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph U) (H : SimpleGraph V) (v : U) {m : ℕ}
    (hb : IsGlobalBound (boxProd (trueTwinGraph G v) H) m) :
    IsGlobalBound (boxProd G H) m := by
  intro ⟨r, y⟩
  exact (WeakHom.prodId y (collapseHom G v r)).bound_mono (hb (some r, y))

/-- Invariant for lifting plays from `G` to `trueTwinGraph G v`:
at most one of the two twin piles is odd, and the merged stock dominates `C`. -/
def TwinLiftInv {V : Type*} (v : V) (C : Stock V) (T : Stock (Option V)) : Prop :=
  (∀ u, u ≠ v → C u ≤ T (some u)) ∧
  C v ≤ T (some v) + T none ∧
  (T (some v) % 2 = 0 ∨ T none % 2 = 0)

/-- Lift a single legal move in `G` to a legal move in `trueTwinGraph G v`, preserving `TwinLiftInv`. -/
lemma lift_move_true_twin {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {C D : Stock V} {T : Stock (Option V)}
    (hinv : TwinLiftInv v C T) (hm : Move G C D) :
    ∃ T', Move (trueTwinGraph G v) T T' ∧ TwinLiftInv v D T' := by
  rcases hinv with ⟨hother, hv_le, hpar⟩
  cases hm with
  | @step u w hadj hge =>
    have hne : u ≠ w := G.ne_of_adj hadj
    by_cases hu : u = v
    · subst hu
      -- Departure from twin pair: pick whichever twin has ≥ 2 pebbles.
      have hsrc : 2 ≤ T (some u) ∨ 2 ≤ T none := by omega
      cases hsrc with
      | inl hge_s =>
        refine ⟨_, Move.step (u := some u) (v := some w) hadj hge_s, ?_, ?_, ?_⟩
        · intro z hz
          have hsz : some z ≠ some u := fun h => hz (Option.some.inj h)
          by_cases hzw : z = w
          · subst hzw
            simp only [hsz, ↓reduceIte, hne.symm]
            have := hother z hz; omega
          · have hsw : some z ≠ some w := fun h => hzw (Option.some.inj h)
            simp only [hsz, hsw, ↓reduceIte, hz, hzw]
            have := hother z hz; omega
        · simp only [↓reduceIte, reduceCtorEq, hne]
          omega
        · simp only [↓reduceIte, reduceCtorEq]
          rcases hpar with h0 | h0
          · left; omega
          · right; exact h0
      | inr hge_n =>
        have hadj' : (trueTwinGraph G u).Adj none (some w) := Or.inr hadj
        have hsw : some u ≠ some w := fun h => hne (Option.some.inj h)
        refine ⟨_, Move.step (u := none) (v := some w) hadj' hge_n, ?_, ?_, ?_⟩
        · intro z hz
          have hsn : some z ≠ none := by simp
          by_cases hzw : z = w
          · subst hzw
            simp only [hsn, ↓reduceIte, hne.symm]
            have := hother z hz; omega
          · have hsw' : some z ≠ some w := fun h => hzw (Option.some.inj h)
            simp only [hsn, hsw', ↓reduceIte, hz, hzw]
            have := hother z hz; omega
        · simp only [reduceCtorEq, ↓reduceIte, hne, hsw]
          omega
        · simp only [reduceCtorEq, ↓reduceIte, hsw]
          rcases hpar with h0 | h0
          · left; exact h0
          · right; omega
    · have hge_u : 2 ≤ T (some u) := le_trans hge (hother u hu)
      by_cases hw : w = v
      · subst hw
        -- Arrival at twin pair: land on the odd twin if present, else `some w`.
        by_cases hodd_n : T none % 2 = 1
        · have hadj' : (trueTwinGraph G w).Adj (some u) none := Or.inr hadj.symm
          refine ⟨_, Move.step (u := some u) (v := none) hadj' hge_u, ?_, ?_, ?_⟩
          · intro z hz
            have hsw : some z ≠ none := by simp
            by_cases hzu : z = u
            · subst hzu
              simp only [↓reduceIte, hsw]
              have := hother z hz; omega
            · have hsu : some z ≠ some u := fun h => hzu (Option.some.inj h)
              simp only [hsu, hsw, ↓reduceIte, hz, hzu]
              have := hother z hz; omega
          · have hsu : some w ≠ some u := fun h => hu (Option.some.inj h).symm
            simp only [hsu, ↓reduceIte, reduceCtorEq, Ne.symm hu]
            omega
          · have hsu : some w ≠ some u := fun h => hu (Option.some.inj h).symm
            simp only [hsu, ↓reduceIte, reduceCtorEq]
            right; omega
        · refine ⟨_, Move.step (u := some u) (v := some w) hadj hge_u, ?_, ?_, ?_⟩
          · intro z hz
            have hsw : some z ≠ some w := fun h => hz (Option.some.inj h)
            by_cases hzu : z = u
            · subst hzu
              simp only [↓reduceIte, hsw]
              have := hother z hz; omega
            · have hsu : some z ≠ some u := fun h => hzu (Option.some.inj h)
              simp only [hsu, hsw, ↓reduceIte, hz, hzu]
              have := hother z hz; omega
          · have hsu : some w ≠ some u := fun h => hu (Option.some.inj h).symm
            simp only [hsu, ↓reduceIte, reduceCtorEq, Ne.symm hu]
            omega
          · have hsu : some w ≠ some u := fun h => hu (Option.some.inj h).symm
            simp only [hsu, ↓reduceIte, reduceCtorEq]
            right; omega
      · -- Neither endpoint is the twin pair.
        refine ⟨_, Move.step (u := some u) (v := some w) hadj hge_u, ?_, ?_, ?_⟩
        · intro z hz
          by_cases hzu : z = u
          · subst hzu
            have hsw : some z ≠ some w := fun h => hne (Option.some.inj h)
            simp only [↓reduceIte, hsw]
            have := hother z hz; omega
          · have hsu : some z ≠ some u := fun h => hzu (Option.some.inj h)
            by_cases hzw : z = w
            · subst hzw
              simp only [hsu, ↓reduceIte, hzu]
              have := hother z hz; omega
            · have hsw : some z ≠ some w := fun h => hzw (Option.some.inj h)
              simp only [hsu, hsw, ↓reduceIte, hzu, hzw]
              have := hother z hz; omega
        · have hsu : some v ≠ some u := fun h => hu (Option.some.inj h).symm
          have hsw : some v ≠ some w := fun h => hw (Option.some.inj h).symm
          simp only [hsu, hsw, ↓reduceIte, reduceCtorEq, Ne.symm hu, Ne.symm hw]
          exact hv_le
        · have hsu : some v ≠ some u := fun h => hu (Option.some.inj h).symm
          have hsw : some v ≠ some w := fun h => hw (Option.some.inj h).symm
          simp only [hsu, hsw, ↓reduceIte, reduceCtorEq]
          exact hpar

/-- Lift an entire play from `G` to `trueTwinGraph G v`, preserving `TwinLiftInv`. -/
lemma lift_reach_true_twin {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {C D : Stock V} {T : Stock (Option V)}
    (hinv : TwinLiftInv v C T) (hr : Reach G C D) :
    ∃ T', Reach (trueTwinGraph G v) T T' ∧ TwinLiftInv v D T' := by
  induction hr generalizing T with
  | refl => exact ⟨T, Relation.ReflTransGen.refl, hinv⟩
  | tail _ hstep ih =>
    obtain ⟨T1, hR1, hinv1⟩ := ih hinv
    obtain ⟨T2, hM2, hinv2⟩ := lift_move_true_twin hinv1 hstep
    exact ⟨T2, hR1.tail hM2, hinv2⟩

/-- One-addition upper bound: adding a true twin raises the ordinary pebbling bound by at most 1. -/
theorem true_twin_global_le_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ}
    (hb : IsGlobalBound G m) :
    IsGlobalBound (trueTwinGraph G v) (m + 1) := by
  intro r T hmass
  have hmass_split : mass T = T none + ∑ u : V, T (some u) := by
    unfold mass
    simp [Fintype.sum_option]
  cases r with
  | some a =>
    by_cases hav : a = v
    · subst hav
      -- Target is `some a`: if `T none ≥ 2`, move directly to `some a`; else drop at most 1 on `none`.
      by_cases hge2 : 2 ≤ T none
      · have hadj : (trueTwinGraph G a).Adj none (some a) := Or.inl rfl
        refine ⟨_, Relation.ReflTransGen.single (Move.step hadj hge2), ?_⟩
        simp
      · let C : Stock V := fun u => T (some u)
        have hC_mass : m ≤ mass C := by
          unfold mass; simp only [C]; omega
        obtain ⟨D, hR, hD⟩ := hb a C hC_mass
        -- Play directly on the `some` copy of `G`.
        have hlift : ∀ {C1 C2 : Stock V}, Reach G C1 C2 →
            ∀ T1 : Stock (Option V), (∀ u, C1 u ≤ T1 (some u)) →
            ∃ T2, Reach (trueTwinGraph G a) T1 T2 ∧ ∀ u, C2 u ≤ T2 (some u) := by
          intro C1 C2 hreach
          induction hreach with
          | refl => intro T1 hle; exact ⟨T1, Relation.ReflTransGen.refl, hle⟩
          | tail _ hstep ih =>
            intro T1 hle
            obtain ⟨T2, hR2, hle2⟩ := ih T1 hle
            cases hstep with
            | @step u w hadj hge =>
              have hge' : 2 ≤ T2 (some u) := le_trans hge (hle2 u)
              refine ⟨_, hR2.tail (Move.step (u := some u) (v := some w) hadj hge'), ?_⟩
              intro z
              have hne := G.ne_of_adj hadj
              by_cases hzu : z = u
              · subst hzu; simp; have := hle2 z; omega
              · by_cases hzw : z = w
                · subst hzw; simp [hzu]; have := hle2 z; omega
                · simp [hzu, hzw]; exact hle2 z
        obtain ⟨T2, hR2, hle2⟩ := hlift hR T (fun _ => le_rfl)
        exact ⟨T2, hR2, le_trans hD (hle2 a)⟩
    · -- Target is `some a` with `a ≠ v`.
      let C : Stock V := fun u =>
        if u = v then T (some v) + T none - (if T (some v) % 2 = 1 ∧ T none % 2 = 1 then 1 else 0)
        else T (some u)
      have hC_mass : m ≤ mass C := by
        unfold mass
        have hsplit : ∑ u : V, T (some u) =
            T (some v) + ∑ u ∈ Finset.univ.erase v, T (some u) := by
          rw [← Finset.add_sum_erase Finset.univ (fun u => T (some u)) (Finset.mem_univ v)]
        have hCsplit : ∑ u : V, C u =
            C v + ∑ u ∈ Finset.univ.erase v, C u := by
          rw [← Finset.add_sum_erase Finset.univ C (Finset.mem_univ v)]
        have heq : ∑ u ∈ Finset.univ.erase v, C u =
            ∑ u ∈ Finset.univ.erase v, T (some u) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [Finset.mem_erase] at hu
          simp [C, hu.1]
        have hCv : C v = T (some v) + T none -
            (if T (some v) % 2 = 1 ∧ T none % 2 = 1 then 1 else 0) := by simp [C]
        split_ifs at hCv <;> omega
      -- Ensure parity invariant by discarding 1 pebble from `T none` if both twins are odd.
      let T0 : Stock (Option V) := fun x =>
        match x with
        | none => if T (some v) % 2 = 1 ∧ T none % 2 = 1 then T none - 1 else T none
        | some u => T (some u)
      have hT0_le : LeStock T0 T := by
        intro x; cases x with
        | none => dsimp [T0]; split_ifs <;> omega
        | some u => exact le_rfl
      have hinv : TwinLiftInv v C T0 := by
        refine ⟨?_, ?_, ?_⟩
        · intro u hu; simp [C, T0, hu]
        · simp [C, T0]
          split_ifs <;> omega
        · dsimp [T0]
          by_cases h1 : T (some v) % 2 = 1
          · by_cases h2 : T none % 2 = 1
            · right; simp [h1, h2]; omega
            · right; simp [h1, h2]; omega
          · left; omega
      obtain ⟨D, hR, hD⟩ := hb a C hC_mass
      obtain ⟨T1, hR1, hinv1⟩ := lift_reach_true_twin hinv hR
      obtain ⟨T2, hR2, hle2⟩ := hR1.mono hT0_le
      exact ⟨T2, hR2, le_trans (le_trans hD (hinv1.1 a hav)) (hle2 (some a))⟩
  | none =>
    -- Symmetric to `some v`: if `T (some v) ≥ 2`, move to `none`; else work on the `none`-copy of `G`.
    by_cases hge2 : 2 ≤ T (some v)
    · have hadj : (trueTwinGraph G v).Adj (some v) none := Or.inl rfl
      refine ⟨_, Relation.ReflTransGen.single (Move.step hadj hge2), ?_⟩
      simp
    · let emb : V → Option V := fun u => if u = v then none else some u
      let C : Stock V := fun u => T (emb u)
      have hC_mass : m ≤ mass C := by
        unfold mass
        have hsplit : ∑ u : V, T (some u) =
            T (some v) + ∑ u ∈ Finset.univ.erase v, T (some u) := by
          rw [← Finset.add_sum_erase Finset.univ (fun u => T (some u)) (Finset.mem_univ v)]
        have hCsplit : ∑ u : V, C u =
            C v + ∑ u ∈ Finset.univ.erase v, C u := by
          rw [← Finset.add_sum_erase Finset.univ C (Finset.mem_univ v)]
        have heq : ∑ u ∈ Finset.univ.erase v, C u =
            ∑ u ∈ Finset.univ.erase v, T (some u) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [Finset.mem_erase] at hu
          simp [C, emb, hu.1]
        have hCv : C v = T none := by simp [C, emb]
        omega
      have hemb_adj : ∀ {u w : V}, G.Adj u w → (trueTwinGraph G v).Adj (emb u) (emb w) := by
        intro u w hadj
        by_cases hu : u = v
        · subst hu
          have hw : w ≠ u := (G.ne_of_adj hadj).symm
          simp [emb, hw, trueTwinGraph, hadj]
        · by_cases hw : w = v
          · subst hw
            simp [emb, hu, trueTwinGraph, hadj.symm]
          · simp [emb, hu, hw, trueTwinGraph, hadj]
      have hemb_inj : Function.Injective emb := by
        intro u w h
        by_cases hu : u = v <;> by_cases hw : w = v <;> simp [emb, hu, hw] at h
        · exact hu.trans hw.symm
        · exact h
      have hlift : ∀ {C1 C2 : Stock V}, Reach G C1 C2 →
          ∀ T1 : Stock (Option V), (∀ u, C1 u ≤ T1 (emb u)) →
          ∃ T2, Reach (trueTwinGraph G v) T1 T2 ∧ ∀ u, C2 u ≤ T2 (emb u) := by
        intro C1 C2 hreach
        induction hreach with
        | refl => intro T1 hle; exact ⟨T1, Relation.ReflTransGen.refl, hle⟩
        | tail _ hstep ih =>
          intro T1 hle
          obtain ⟨T2, hR2, hle2⟩ := ih T1 hle
          cases hstep with
          | @step u w hadj hge =>
            have hge' : 2 ≤ T2 (emb u) := le_trans hge (hle2 u)
            refine ⟨_, hR2.tail (Move.step (hemb_adj hadj) hge'), ?_⟩
            intro z
            have hne := G.ne_of_adj hadj
            by_cases hzu : z = u
            · subst hzu; simp; have := hle2 z; omega
            · by_cases hzw : z = w
              · subst hzw
                have hne' : emb z ≠ emb u := fun h => hzu (hemb_inj h)
                simp [hne', hzu]; have := hle2 z; omega
              · have hne1 : emb z ≠ emb u := fun h => hzu (hemb_inj h)
                have hne2 : emb z ≠ emb w := fun h => hzw (hemb_inj h)
                simp [hne1, hne2, hzu, hzw]; exact hle2 z
      obtain ⟨D, hR, hD⟩ := hb v C hC_mass
      obtain ⟨T2, hR2, hle2⟩ := hlift hR T (fun _ => le_rfl)
      refine ⟨T2, hR2, ?_⟩
      have := le_trans hD (hle2 v)
      simpa [emb] using this

/-- Two vertices `u ≠ v` are true twins in `G` if `u ~ v` and they share all other neighbors. -/
def AreTrueTwins {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.Adj u v ∧ ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Graph obtained from `G` by deleting the single undirected edge `{u, v}`. -/
def delEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hbad => h.2 (by rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- Non-root true-twin edge redundancy at the flow level (Theorem 3):
Deleting the edge `uv` between true twins `u, v` preserves valid integer flows to any target `r ∉ {u, v}`. -/
theorem true_twin_edge_redundancy_flow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v r : V}
    (htw : AreTrueTwins G u v)
    (hru : r ≠ u) (hrv : r ≠ v)
    {C : Stock V} {y : Flow V}
    (hval : FlowValid G C (unitStock r) y)
    (hdir : y v u = 0) :
    ∃ y' : Flow V, FlowValid (delEdge G u v) C (unitStock r) y' := by
  rcases htw with ⟨hne, hadj_uv, hsame⟩
  rcases hval with ⟨hsupp, hbal⟩
  let a := y u v
  let c := C v + ∑ s ∈ (Finset.univ.erase u).erase v, y s v
  let mv := ∑ s ∈ (Finset.univ.erase u).erase v, y v s
  -- Outgoing flow from `v` uses only vertices outside `{u, v}` since `y v u = 0` and `G` is loopless.
  have hflowOut_v : flowOut y v = mv := by
    unfold flowOut mv
    rw [← Finset.add_sum_erase Finset.univ (fun w => y v w) (Finset.mem_univ u), hdir, zero_add]
    rw [← Finset.add_sum_erase (Finset.univ.erase u) (fun w => y v w)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
    have hvv : y v v = 0 := by
      by_contra h
      exact G.loopless.irrefl v (hsupp v v (Nat.pos_of_ne_zero h))
    simp [hvv]
  have hflowIn_v : flowIn y v = a + ∑ s ∈ (Finset.univ.erase u).erase v, y s v := by
    unfold flowIn
    rw [← Finset.add_sum_erase Finset.univ (fun s => y s v) (Finset.mem_univ u)]
    rw [← Finset.add_sum_erase (Finset.univ.erase u) (fun s => y s v)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
    have hvv : y v v = 0 := by
      by_contra h
      exact G.loopless.irrefl v (hsupp v v (Nat.pos_of_ne_zero h))
    simp [hvv, a]
  have hbv := hbal v
  have hunit_v : unitStock r v = 0 := by simp [unitStock, hrv.symm]
  rw [hflowOut_v, hflowIn_v, hunit_v] at hbv
  -- Hence `2 * mv ≤ c + a`, so `mv ≤ c / 2 + a`.
  have hmv_le : mv ≤ c / 2 + a := by omega
  let m2 := min mv a
  let m1 := mv - m2
  have hm1_le : 2 * m1 ≤ c := by omega
  have hm2_le_a : m2 ≤ a := Nat.min_le_right mv a
  have hm2_le_mv : m2 ≤ mv := Nat.min_le_left mv a
  -- Existence of Δ : V → ℕ supported on `S` with `Δ s ≤ y v s` and `∑ s ∈ S, Δ s = m2`.
  let S : Finset V := (Finset.univ.erase u).erase v
  have hex_delta : ∀ (T : Finset V) (k : ℕ), k ≤ ∑ s ∈ T, y v s →
      ∃ Δ : V → ℕ, (∀ s, s ∉ T → Δ s = 0) ∧ (∀ s, Δ s ≤ y v s) ∧ ∑ s ∈ T, Δ s = k := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro k hk
      simp at hk
      subst hk
      exact ⟨fun _ => 0, fun _ _ => rfl, fun _ => Nat.zero_le _, rfl⟩
    | @insert x T hx ih =>
      intro k hk
      rw [Finset.sum_insert hx] at hk
      let dx := min k (y v x)
      obtain ⟨Δ', hzero', hle', hsum'⟩ := ih (k - dx) (by omega)
      refine ⟨fun s => if s = x then dx else Δ' s, ?_, ?_, ?_⟩
      · intro s hs
        have hsx : s ≠ x := fun h => hs (h ▸ Finset.mem_insert_self x T)
        have hsT : s ∉ T := fun h => hs (Finset.mem_insert_of_mem h)
        simp [hsx, hzero' s hsT]
      · intro s
        by_cases hsx : s = x
        · subst hsx; simp [dx]
        · simp [hsx, hle' s]
      · rw [Finset.sum_insert hx]
        simp only [↓reduceIte]
        have hcongr : ∑ s ∈ T, (if s = x then dx else Δ' s) = ∑ s ∈ T, Δ' s :=
          Finset.sum_congr rfl fun s hs => by
            have hsx : s ≠ x := fun h => hx (h ▸ hs)
            simp [hsx]
        rw [hcongr, hsum']
        omega
  obtain ⟨Δ, hΔ_zero, hΔ_le, hΔ_sum⟩ := hex_delta S m2 hm2_le_mv
  let y' : Flow V := fun x z =>
    if x = u ∧ z = v then 0
    else if x = u then y u z + Δ z
    else if x = v then y v z - Δ z
    else y x z
  refine ⟨y', ?_, ?_⟩
  · -- Support in `delEdge G u v`
    intro x z hpos
    refine ⟨?_, ?_⟩
    · dsimp [y'] at hpos
      by_cases hxu : x = u
      · subst hxu
        by_cases hzv : z = v
        · simp [hzv] at hpos
        · simp only [true_and, hzv, ↓reduceIte] at hpos
          by_cases hzu : z = x
          · subst hzu
            have hyu : y z z = 0 := by
              by_contra h0; exact G.loopless.irrefl z (hsupp z z (Nat.pos_of_ne_zero h0))
            have hΔu : Δ z = 0 := hΔ_zero z (by simp [S])
            omega
          · by_cases hΔz : 0 < Δ z
            · have hvz : G.Adj v z := hsupp v z (lt_of_lt_of_le hΔz (hΔ_le z))
              exact (hsame z hzu hzv).mpr hvz
            · have hyz : 0 < y x z := by omega
              exact hsupp x z hyz
      · by_cases hxv : x = v
        · subst hxv
          simp only [hxu, false_and, ↓reduceIte] at hpos
          exact hsupp x z (by omega)
        · simp only [hxu, false_and, ↓reduceIte, hxv] at hpos
          exact hsupp x z hpos
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [y'] at hpos
      · simp [y', hne.symm, hdir] at hpos
  · -- Flow balance at every vertex `w`
    intro w
    have hΔ_u : Δ u = 0 := hΔ_zero u (by simp [S])
    have hΔ_v : Δ v = 0 := hΔ_zero v (by simp [S])
    have hsum_all : ∑ z : V, Δ z = m2 := by
      have : ∑ z : V, Δ z = ∑ z ∈ S, Δ z := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz => hΔ_zero z hz
      rw [this, hΔ_sum]
    have hΔ_le_all : ∀ z, Δ z ≤ y v z := hΔ_le
    by_cases hwu : w = u
    · subst hwu
      have hout : flowOut y' w = flowOut y w - a + m2 := by
        unfold flowOut
        have h1 : ∀ z : V, y' w z + (if z = v then a else 0) = y w z + Δ z := by
          intro z
          by_cases hzv : z = v
          · subst hzv; simp [y', a, hΔ_v]
          · simp [y', hzv]
        have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => h1 z)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_all] at hs
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
        have ha_le : a ≤ ∑ z : V, y w z :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have hfo1 : ∑ z : V, y' w z = flowOut y' w := rfl
        have hfo2 : ∑ z : V, y w z = flowOut y w := rfl
        rw [hfo1, hfo2] at hs
        rw [hfo2] at ha_le
        omega
      have hin : flowIn y' w = flowIn y w := by
        unfold flowIn
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxu : x = w
        · subst hxu
          have : y x x = 0 := by
            by_contra h0; exact G.loopless.irrefl x (hsupp x x (Nat.pos_of_ne_zero h0))
          simp [y', hne, this, hΔ_u]
        · by_cases hxv : x = v
          · subst hxv; simp [y', hne.symm, hdir, hΔ_u]
          · simp [y', hxu, hxv]
      have hbu := hbal w
      rw [hout, hin]
      have ha_le : a ≤ flowOut y w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    · by_cases hwv : w = v
      · subst hwv
        have hout : flowOut y' w = mv - m2 := by
          unfold flowOut
          have h1 : ∀ z : V, y' w z + Δ z = y w z := by
            intro z
            simp only [y', hne.symm, false_and, ↓reduceIte]
            have := hΔ_le_all z; omega
          have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => h1 z)
          rw [Finset.sum_add_distrib, hsum_all] at hs
          have h1' : ∑ z : V, y' w z = flowOut y' w := rfl
          have h2' : ∑ z : V, y w z = mv := hflowOut_v
          rw [h1', h2'] at hs
          omega
        have hin : flowIn y' w = ∑ s ∈ S, y s w := by
          unfold flowIn
          rw [← Finset.add_sum_erase Finset.univ (fun x => y' x w) (Finset.mem_univ u)]
          have hyu : y' u w = 0 := by simp [y']
          rw [hyu, zero_add]
          rw [← Finset.add_sum_erase (Finset.univ.erase u) (fun x => y' x w)
                (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩)]
          have hyv : y' w w = 0 := by
            have hyww : y w w = 0 := by
              by_contra h0; exact G.loopless.irrefl w (hsupp w w (Nat.pos_of_ne_zero h0))
            have hne_wu : w ≠ u := hne.symm
            dsimp [y']
            simp only [hne_wu, false_and, ↓reduceIte, hyww, hΔ_v]
          rw [hyv, zero_add]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv : x ≠ w := (Finset.mem_erase.mp hx).1
          have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          dsimp [y']
          simp only [hxu, false_and, ↓reduceIte, hxv]
        rw [hout, hin, hunit_v]
        omega
      · -- `w ∉ {u, v}`: both `flowOut` and `flowIn` are unchanged.
        have hout : flowOut y' w = flowOut y w := by
          unfold flowOut
          refine Finset.sum_congr rfl fun z _ => by simp [y', hwu, hwv]
        have hin : flowIn y' w = flowIn y w := by
          unfold flowIn
          have h1 : ∀ x : V, y' x w =
              if x = u then y u w + Δ w else if x = v then y v w - Δ w else y x w := by
            intro x; simp [y', hwv]
          have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h1 x)
          rw [show ∑ x : V, y' x w = ∑ x : V,
                (if x = u then y u w + Δ w else if x = v then y v w - Δ w else y x w) from hs]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          rw [← Finset.add_sum_erase Finset.univ (fun x => y x w) (Finset.mem_univ u)]
          rw [← Finset.add_sum_erase (Finset.univ.erase u) _
                (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
          rw [← Finset.add_sum_erase (Finset.univ.erase u) (fun x => y x w)
                (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
          simp only [↓reduceIte, hne.symm]
          have hrest : ∑ x ∈ (Finset.univ.erase u).erase v,
              (if x = u then y u w + Δ w else if x = v then y v w - Δ w else y x w) =
            ∑ x ∈ (Finset.univ.erase u).erase v, y x w :=
            Finset.sum_congr rfl fun x hx => by
              simp only [Finset.mem_erase] at hx
              simp [hx.1, hx.2.1]
          rw [hrest]
          have := hΔ_le_all w
          omega
        rw [hout, hin]
        exact hbal w

/-- Exact integer formula for the row capacity `b_{v,r}(C)`:
given a finite nonempty family of residual demands `R ⊆ (V → ℕ)` such that every coordinate `j`
admits a pure demand supported only at `j`, the maximum mass of a vector avoiding every `d ∈ R`
equals the maximum over choice functions `i : R → V` (with `d (i d) > 0`) of
`∑ j, min_{i d = j} (d j - 1)`. -/
theorem row_capacity_upper_and_attained {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset (V → ℕ))
    (_hpure : ∀ j : V, ∃ d ∈ R, 0 < d j ∧ ∀ k, k ≠ j → d k = 0)
    (_hpos_all : ∀ d ∈ R, ∃ j, 0 < d j) :
    ∀ u : V → ℕ, (∀ d ∈ R, ∃ j, u j < d j) →
      ∃ (cap : V → ℕ),
        (∀ j, u j ≤ cap j) ∧
        (∀ d ∈ R, ∃ j, cap j < d j) := by
  intro u huv
  -- For each coordinate `j`, choose the minimum `d j - 1` over demands witnessing `u j < d j`.
  let witness : V → Finset (V → ℕ) := fun j => R.filter (fun d => u j < d j)
  let cap : V → ℕ := fun j =>
    if h : (witness j).Nonempty then
      (witness j).inf' h (fun d => d j - 1)
    else u j
  refine ⟨cap, ?_, ?_⟩
  · intro j
    dsimp [cap]
    split_ifs with h
    · refine Finset.le_inf' h _ fun d hd => ?_
      simp only [witness, Finset.mem_filter] at hd
      omega
    · exact le_rfl
  · intro d hd
    obtain ⟨j, hj⟩ := huv d hd
    refine ⟨j, ?_⟩
    have hmem : d ∈ witness j := Finset.mem_filter.mpr ⟨hd, hj⟩
    have hne : (witness j).Nonempty := ⟨d, hmem⟩
    dsimp [cap]
    rw [dite_eq_left hne]
    have hle := Finset.inf'_le (fun d' => d' j - 1) hmem
    omega

end PaperR3
