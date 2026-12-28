import PebblingCore

/-!
# Pebble-Tree Splitting Lemma & Universal Pebbling Inequalities (`core/Splitting.lean`)

Provides:
1. `coversDist_split` (Pebble-Tree Splitting Lemma):
   `CoversDist G C (addBoard D₁ D₂) ↔ ∃ A B, leBoard (addBoard A B) C ∧ CoversDist G A D₁ ∧ CoversDist G B D₂`
2. `delivers_split` & `delivers_split_list` (splitting `k`-delivery into `k` single-deliveries)
3. `solves_add_single_cases` (`Solves G (A + e_u) r → u ≠ r → Solves G A r ∨ Solves G A u`)
4. `piRooted_add_two_gap` (`π_{t+1}(G, r) ≥ π_t(G, r) + 2` for connected `G` with `order ≥ 2`)
5. `piRooted_ge_n_add_2t_sub_2` (`π_t(G, r) ≥ n + 2t - 2`)
6. `stack_lift_fails` & `piRooted_stack_lift` (Universal Stack-Lift Lemma)
7. `high_stack_kill` (High-Stack Kill Lemma)
-/

namespace GraphPebbling.Core

/-! ## 1. Pebble-Tree Splitting Lemma -/

/-- Backward single-step lifting of a splitting across a legal pebbling step `C → C'`. -/
private theorem split_step_backward {V : Type} [DecidableEq V] {G : Graph V}
    {C C' A' B' D₁ D₂ : Board V}
    (hs : Step G C C')
    (hle : leBoard (addBoard A' B') C')
    (h1 : CoversDist G A' D₁)
    (h2 : CoversDist G B' D₂) :
    ∃ A B : Board V, leBoard (addBoard A B) C ∧ CoversDist G A D₁ ∧ CoversDist G B D₂ := by
  rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  by_cases hcv : A' v + B' v ≤ C v
  · -- Neither subboard requires the newly arrived pebble at `v`
    refine ⟨A', B', ?_, h1, h2⟩
    intro w
    unfold addBoard
    by_cases hwu : w = u
    · subst hwu; have := hle w; unfold addBoard at this; omega
    · by_cases hwv : w = v
      · subst hwv; exact hcv
      · have := hle w; unfold addBoard at this; rw [hoth w hwu hwv] at this; exact this
  · -- `A' v + B' v = C v + 1 ≥ 1`, so either `A' v ≥ 1` or `B' v ≥ 1`
    have hsum_v : A' v + B' v = C v + 1 := by
      have := hle v; unfold addBoard at this; omega
    by_cases ha : 1 ≤ A' v
    · let A : Board V := fun w => if w = u then A' u + 2 else if w = v then A' v - 1 else A' w
      have hstepA : Step G A A' := by
        refine ⟨u, v, hadj, ?_, ?_, ?_, ?_⟩
        · simp [A]
        · simp [A]
        · simp [A, Ne.symm huv]; omega
        · intro w hwu hwv; simp [A, hwu, hwv]
      refine ⟨A, B', ?_, ?_, h2⟩
      · intro w; unfold addBoard A
        by_cases hwu : w = u
        · subst hwu; simp only [↓reduceIte]; have := hle w; unfold addBoard at this; omega
        · by_cases hwv : w = v
          · subst hwv; simp only [hwu, ↓reduceIte]; omega
          · simp only [hwu, hwv, ↓reduceIte]
            have := hle w; unfold addBoard at this; rw [hoth w hwu hwv] at this; exact this
      · rcases h1 with ⟨E₁, hr1, hD1⟩
        exact ⟨E₁, reach_head hstepA hr1, hD1⟩
    · have hb : 1 ≤ B' v := by omega
      let B : Board V := fun w => if w = u then B' u + 2 else if w = v then B' v - 1 else B' w
      have hstepB : Step G B B' := by
        refine ⟨u, v, hadj, ?_, ?_, ?_, ?_⟩
        · simp [B]
        · simp [B]
        · simp [B, Ne.symm huv]; omega
        · intro w hwu hwv; simp [B, hwu, hwv]
      refine ⟨A', B, ?_, h1, ?_⟩
      · intro w; unfold addBoard B
        by_cases hwu : w = u
        · subst hwu; simp only [↓reduceIte]; have := hle w; unfold addBoard at this; omega
        · by_cases hwv : w = v
          · subst hwv; simp only [hwu, ↓reduceIte]; omega
          · simp only [hwu, hwv, ↓reduceIte]
            have := hle w; unfold addBoard at this; rw [hoth w hwu hwv] at this; exact this
      · rcases h2 with ⟨E₂, hr2, hD2⟩
        exact ⟨E₂, reach_head hstepB hr2, hD2⟩

/-- **Pebble-Tree Splitting Lemma** (arbitrary finite simple graph, arbitrary target distributions):
    `C` covers `D₁ + D₂` iff there exist disjoint subboards `A + B ≤ C` covering `D₁` and `D₂`. -/
theorem coversDist_split {V : Type} [DecidableEq V] (G : Graph V) (C D₁ D₂ : Board V) :
    CoversDist G C (addBoard D₁ D₂) ↔
      ∃ A B : Board V, leBoard (addBoard A B) C ∧ CoversDist G A D₁ ∧ CoversDist G B D₂ := by
  constructor
  · rintro ⟨E, hr, hDE⟩
    -- Induct on `Reach G C E` backwards!
    have haux : ∀ {X Y : Board V}, Reach G X Y →
        (∃ A' B' : Board V, leBoard (addBoard A' B') Y ∧ CoversDist G A' D₁ ∧ CoversDist G B' D₂) →
        ∃ A B : Board V, leBoard (addBoard A B) X ∧ CoversDist G A D₁ ∧ CoversDist G B D₂ := by
      intro X Y hXY
      induction hXY with
      | refl => exact id
      | tail _ hstep ih =>
        rintro ⟨A', B', hle', h1', h2'⟩
        exact ih (split_step_backward hstep hle' h1' h2')
    exact haux hr ⟨D₁, D₂, hDE, ⟨D₁, .refl D₁, leBoard_refl D₁⟩, ⟨D₂, .refl D₂, leBoard_refl D₂⟩⟩
  · rintro ⟨A, B, hle, h1, h2⟩
    exact coversDist_mono G hle (coversDist_add G h1 h2)

/-- Corollary: splitting a `(s + t)`-delivery to `r` into disjoint `s`- and `t`-deliveries. -/
theorem delivers_split {V : Type} [DecidableEq V] (G : Graph V) (C : Board V) (r : V) (s t : Nat) :
    Delivers G C r (s + t) ↔
      ∃ A B : Board V, leBoard (addBoard A B) C ∧ Delivers G A r s ∧ Delivers G B r t := by
  have hadd : single r (s + t) = addBoard (single r s) (single r t) := by
    funext v; unfold addBoard single; split <;> omega
  rw [delivers_iff_coversDist_single, hadd, coversDist_split]
  constructor
  · rintro ⟨A, B, hle, h1, h2⟩
    exact ⟨A, B, hle, delivers_iff_coversDist_single.mpr h1, delivers_iff_coversDist_single.mpr h2⟩
  · rintro ⟨A, B, hle, h1, h2⟩
    exact ⟨A, B, hle, delivers_iff_coversDist_single.mp h1, delivers_iff_coversDist_single.mp h2⟩

/-- Splitting a `k`-delivery to `r` into a list of `k` boards whose pointwise sum is `≤ C`,
    each solving `r`. -/
def sumBoards {V : Type} : List (Board V) → Board V
  | [] => fun _ => 0
  | A :: rest => addBoard A (sumBoards rest)

@[simp] theorem sumBoards_nil {V : Type} (v : V) : sumBoards ([] : List (Board V)) v = 0 := rfl
@[simp] theorem sumBoards_cons {V : Type} (A : Board V) (rest : List (Board V)) (v : V) :
    sumBoards (A :: rest) v = A v + sumBoards rest v := rfl

theorem delivers_split_list {V : Type} [DecidableEq V] (G : Graph V) (C : Board V) (r : V) (k : Nat) :
    Delivers G C r k →
    ∃ As : List (Board V), As.length = k ∧ leBoard (sumBoards As) C ∧ ∀ A ∈ As, Solves G A r := by
  induction k generalizing C with
  | zero =>
    intro _
    exact ⟨[], rfl, fun _ => Nat.zero_le _, by simp⟩
  | succ m ih =>
    intro hdel
    have hsplit := (delivers_split G C r 1 m).mp (by simpa [Nat.add_comm] using hdel)
    rcases hsplit with ⟨A, B, hAB, hA, hB⟩
    rcases ih B hB with ⟨Bs, hlen, hBs, hsol⟩
    refine ⟨A :: Bs, by simp [hlen], ?_, ?_⟩
    · intro v; have h1 := hAB v; have h2 := hBs v; simp only [sumBoards_cons]; unfold addBoard at h1; omega
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact hA
      · exact hsol X hX'

/-! ## 2. Extra-Pebble Dichotomy and Universal `+2` Gap -/

/-- If `A + e_u` solves `r` (`u ≠ r`), then either `A` already solves `r` or `A` solves `u`. -/
theorem solves_add_single_cases {V : Type} [DecidableEq V] (G : Graph V)
    {A : Board V} {u r : V} (hne : u ≠ r)
    (hsol : Solves G (addBoard A (single u 1)) r) :
    Solves G A r ∨ Solves G A u := by
  rcases hsol with ⟨E, hr, hEr⟩
  rcases reach_iff_exists_reachN.mp hr with ⟨n, hn⟩
  have haux : ∀ (m : Nat) (X : Board V), ReachN G m (addBoard X (single u 1)) E →
      Solves G X r ∨ Solves G X u := by
    intro m; induction m with
    | zero =>
      intro X h0
      cases h0
      left
      refine ⟨X, .refl X, ?_⟩
      unfold addBoard single at hEr
      simp [Ne.symm hne] at hEr
      exact hEr
    | succ k ih =>
      -- Peel off the FIRST step of `ReachN G (k + 1)`!
      intro X hsucc
      have hfirst : ∀ {m' : Nat} {P Q : Board V}, ReachN G (m' + 1) P Q →
          ∃ M, Step G P M ∧ ReachN G m' M Q := by
        intro m'; induction m' with
        | zero =>
          intro P Q h
          cases h with
          | succ h0 hs => cases h0; exact ⟨Q, hs, .zero Q⟩
        | succ j ihj =>
          intro P Q h
          cases h with
          | succ hprev hs =>
            rcases ihj hprev with ⟨M, hs1, hrem⟩
            exact ⟨M, hs1, .succ hrem hs⟩
      rcases hfirst hsucc with ⟨M, hstep, hrem⟩
      rcases hstep with ⟨a, b, hadj, hge, ha, hb, hoth⟩
      have hab : a ≠ b := fun h => G.irrefl a (h ▸ hadj)
      by_cases hau : a = u
      · subst hau
        right
        refine ⟨X, .refl X, ?_⟩
        unfold addBoard single at hge
        simp only [↓reduceIte] at hge
        omega
      · -- Move `a → b` uses 2 pebbles directly from `X`!
        let X' : Board V := fun w => if w = a then X a - 2 else if w = b then X b + 1 else X w
        have hXa : 2 ≤ X a := by
          unfold addBoard single at hge; simp [hau] at hge; exact hge
        have hstepX : Step G X X' := by
          refine ⟨a, b, hadj, hXa, ?_, ?_, ?_⟩
          · simp [X']; omega
          · simp [X', Ne.symm hab]
          · intro w hwa hwb; simp [X', hwa, hwb]
        have hMeq : M = addBoard X' (single u 1) := by
          funext w; unfold addBoard X' single
          by_cases hwa : w = a
          · subst hwa
            have ha' : M w + 2 = X w + (if w = u then 1 else 0) := ha
            simp only [↓reduceIte, hau, Nat.add_zero] at ha' ⊢; omega
          · by_cases hwb : w = b
            · subst hwb
              have hb' : M w = X w + (if w = u then 1 else 0) + 1 := hb
              simp only [hwa, ↓reduceIte]
              by_cases hwu : w = u
              · subst hwu; simp only [↓reduceIte] at hb' ⊢; omega
              · simp only [hwu, ↓reduceIte] at hb' ⊢; omega
            · have := hoth w hwa hwb
              unfold addBoard single at this
              simp only [hwa, hwb, ↓reduceIte]
              exact this
        rw [hMeq] at hrem
        rcases ih X' hrem with ⟨E1, hr1, hE1⟩ | ⟨E1, hr1, hE1⟩
        · exact Or.inl ⟨E1, reach_head hstepX hr1, hE1⟩
        · exact Or.inr ⟨E1, reach_head hstepX hr1, hE1⟩
  exact haux n A hn

/-- **Lemma 2(1) (Universal `+2` Gap):**
    For every connected graph `G` with `order ≥ 2`, every root `r`, and every `t ≥ 1`,
    `π_{t+1}(G, r) ≥ π_t(G, r) + 2` (and hence `π_{t+1}(G) ≥ π_t(G) + 2`). -/
theorem piRooted_add_two_gap {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) (r : V) (t : Nat) (ht : 1 ≤ t) :
    piRooted G hconn r t + 2 ≤ piRooted G hconn r (t + 1) := by
  -- Find a neighbor `u` of `r` (exists since `G` is connected and `G.order ≥ 2`).
  have hex_nbr : ∃ u : V, G.adj u r := by
    -- First find some `w ≠ r` in `G.verts`
    have hex_ne : ∃ w : V, w ≠ r := by
      cases hv : G.verts with
      | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
      | cons a rest =>
        cases rest with
        | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
        | cons b rest' =>
          have hnd := G.nodup; rw [hv, List.nodup_cons] at hnd
          by_cases har : a = r
          · subst har
            exact ⟨b, fun h => hnd.1 (h ▸ List.Mem.head rest')⟩
          · exact ⟨a, har⟩
    rcases hex_ne with ⟨w, hwr⟩
    rcases hconn w r with ⟨d, hw⟩
    have hlast : ∀ {a b : V} {k : Nat}, WalkLen G a b k → a ≠ b → ∃ u, G.adj u b := by
      intro a b k h; induction h with
      | refl _ => intro hne; exact absurd rfl hne
      | @step x y z m hadj hrest ih =>
        intro _
        by_cases hyz : y = z
        · subst hyz; exact ⟨x, hadj⟩
        · exact ih hyz
    exact hlast hw hwr
  rcases hex_nbr with ⟨u, hur⟩
  have hne : u ≠ r := fun h => G.irrefl u (h ▸ hur)
  -- Take a maximal failing board `C0` for `t` at `r`, of mass `π_t(G, r) - 1`.
  have hpos : 0 < piRooted G hconn r t := by
    have hfail0 : ¬ Delivers G (fun _ => 0) r t := by
      rintro ⟨E, hr, hEt⟩
      have hm := reach_mass_le G hr
      have h0 : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
      have hle : E r ≤ mass G E := le_total_of_mem (G.complete r)
      omega
    have := piRooted_gt_of_fail G hconn r t hfail0
    omega
  rcases (piRooted_spec G hconn r t).2 hpos with ⟨C0, hC0m, hC0fail⟩
  -- Prove `C1 := C0 + 2 e_u` (mass `π_t(G, r) + 1`) fails `(t + 1)` at `r`!
  let C1 := addBoard C0 (single u 2)
  have hC1m : mass G C1 = piRooted G hconn r t + 1 := by
    unfold C1; rw [mass_add, mass_single, hC0m]; omega
  have hC1fail : ¬ Delivers G C1 r (t + 1) := by
    intro hdel
    rcases delivers_split_list G C1 r (t + 1) hdel with ⟨As, hlen, hsum, hsol⟩
    -- Count how many `A ∈ As` exceed `C0` at `u`? Even cleaner: check excess `sumBoards As u ≤ C0 u + 2`!
    -- Partition `As` by iterating: peel out at most 2 boards exceeding `C0` at `u`!
    -- Even simpler: prove by induction on a list `ls` of boards solving `r` with `sumBoards ls ≤ B + 2 e_u`
    -- (and `ls.length = m + 1`) that `Delivers G B r m`!
    have hreduce : ∀ (ls : List (Board V)) (B : Board V),
        1 ≤ ls.length →
        leBoard (sumBoards ls) (addBoard B (single u 2)) →
        (∀ A ∈ ls, Solves G A r) →
        Delivers G B r (ls.length - 1) := by
      intro ls B hlen1 hle hsols
      -- Check if `∃ A ∈ ls` such that `sumBoards (ls without A) ≤ B`, OR two boards `A1, A2`
      -- that each give `1` to `u`!
      -- Do it cleanly via exact `k ∈ {0, 1, 2}` budget of added pebbles at `u`!
      have hgen : ∀ (k : Nat) (ls : List (Board V)) (B : Board V),
          k ≤ 2 →
          1 ≤ ls.length →
          leBoard (sumBoards ls) (addBoard B (single u k)) →
          (∀ A ∈ ls, Solves G A r) →
          (k = 0 → Delivers G B r ls.length) ∧
          (k = 1 → Delivers G B r ls.length ∨
            (∃ B1 B2, leBoard (addBoard B1 B2) B ∧ Solves G B1 u ∧ Delivers G B2 r (ls.length - 1))) ∧
          (k = 2 → Delivers G B r (ls.length - 1)) := by
        intro k ls
        induction ls generalizing k with
        | nil => intro _ _ h1; simp at h1
        | cons A rest ih =>
          intro B hk _ hle hsols
          have hA_sol : Solves G A r := hsols A (List.Mem.head rest)
          have hrest_sol : ∀ X ∈ rest, Solves G X r := fun X hX => hsols X (List.Mem.tail A hX)
          have hdel_list : ∀ (ms : List (Board V)) (D : Board V),
              leBoard (sumBoards ms) D → (∀ X ∈ ms, Solves G X r) → Delivers G D r ms.length := by
            intro ms; induction ms with
            | nil => intro D _ _; exact ⟨D, .refl D, Nat.zero_le _⟩
            | cons X ts iht =>
              intro D hleD hsolD
              have hX := hsolD X (List.Mem.head ts)
              have hts := iht (sumBoards ts) (leBoard_refl _) (fun Y hY => hsolD Y (List.Mem.tail X hY))
              have h1 : Delivers G (addBoard X (sumBoards ts)) r (1 + ts.length) :=
                (delivers_split G _ r 1 ts.length).mpr ⟨X, sumBoards ts, leBoard_refl _, hX, hts⟩
              have h2 := delivers_mono G hleD h1
              simpa [List.length_cons, Nat.add_comm] using h2
          refine ⟨?_, ?_, ?_⟩
          · intro hk0; subst hk0
            have hle0 : leBoard (sumBoards (A :: rest)) B := by
              intro v; have := hle v; unfold addBoard single at this; simp at this; exact this
            exact hdel_list (A :: rest) B hle0 hsols
          · intro hk1; subst hk1
            let A0 : Board V := fun v => min (A v) (B v)
            let Brem : Board V := fun v => B v - A0 v
            have hsplitB : leBoard (addBoard A0 Brem) B := by
              intro v; unfold addBoard; dsimp only [A0, Brem]; omega
            by_cases hAu : A u ≤ B u
            · have hAB : leBoard A B := by
                intro v
                by_cases hvu : v = u
                · subst hvu; exact hAu
                · have := hle v; simp only [sumBoards_cons] at this; unfold addBoard single at this; simp [hvu] at this; omega
              have hrest_le : leBoard (sumBoards rest) (addBoard (fun v => B v - A v) (single u 1)) := by
                intro v; have h1 := hle v; have h2 := hAB v
                simp only [sumBoards_cons] at h1; unfold addBoard single at h1 ⊢; dsimp only; omega
              cases rest with
              | nil =>
                left
                exact delivers_mono G hAB hA_sol
              | cons X ts =>
                have hrec := (ih 1 (fun v => B v - A v) (by omega) (by simp) hrest_le hrest_sol).2.1 rfl
                rcases hrec with hdel_r | ⟨B1, B2, h12, hB1u, hB2r⟩
                · left
                  have hcomb : Delivers G (addBoard A (fun v => B v - A v)) r (1 + (X :: ts).length) :=
                    (delivers_split G _ r 1 _).mpr ⟨A, fun v => B v - A v, leBoard_refl _, hA_sol, hdel_r⟩
                  have hBeq : leBoard (addBoard A (fun v => B v - A v)) B := by
                    intro v; unfold addBoard; dsimp only; have := hAB v; omega
                  simpa [List.length_cons, Nat.add_comm] using delivers_mono G hBeq hcomb
                · right
                  refine ⟨B1, addBoard A B2, ?_, hB1u, ?_⟩
                  · intro v; unfold addBoard; have h1 := h12 v; have h2 := hAB v
                    unfold addBoard at h1; dsimp only at h1; omega
                  · have hcomb : Delivers G (addBoard A B2) r (1 + ((X :: ts).length - 1)) :=
                      (delivers_split G _ r 1 _).mpr ⟨A, B2, leBoard_refl _, hA_sol, hB2r⟩
                    simpa [List.length_cons, Nat.add_comm] using hcomb
            · have hAu_eq : A u = B u + 1 := by
                have := hle u; simp only [sumBoards_cons] at this; unfold addBoard single at this; simp at this; omega
              have hA_eq : A = addBoard A0 (single u 1) := by
                funext v; unfold addBoard single; dsimp only [A0]
                by_cases hvu : v = u
                · subst hvu; simp; omega
                · simp only [hvu, ↓reduceIte, Nat.add_zero]
                  have := hle v; simp only [sumBoards_cons] at this; unfold addBoard single at this; simp [hvu] at this; omega
              have hrest_le : leBoard (sumBoards rest) Brem := by
                intro v; have h1 := hle v; simp only [sumBoards_cons] at h1
                unfold addBoard single at h1; dsimp only [Brem, A0]
                by_cases hvu : v = u
                · subst hvu; simp at h1 ⊢; omega
                · simp [hvu] at h1 ⊢; omega
              have hdel_rest : Delivers G Brem r rest.length := hdel_list rest Brem hrest_le hrest_sol
              rw [hA_eq] at hA_sol
              rcases solves_add_single_cases G hne hA_sol with hA0r | hA0u
              · left
                have hcomb := (delivers_split G B r 1 rest.length).mpr ⟨A0, Brem, hsplitB, hA0r, hdel_rest⟩
                simpa [List.length_cons, Nat.add_comm] using hcomb
              · right
                exact ⟨A0, Brem, hsplitB, hA0u, by simpa [List.length_cons] using hdel_rest⟩
          · intro hk2; subst hk2
            let A0 : Board V := fun v => min (A v) (B v)
            let Brem : Board V := fun v => B v - A0 v
            have hsplitB : leBoard (addBoard A0 Brem) B := by
              intro v; unfold addBoard; dsimp only [A0, Brem]; omega
            by_cases hAu0 : A u ≤ B u
            · have hAB : leBoard A B := by
                intro v
                by_cases hvu : v = u
                · subst hvu; exact hAu0
                · have := hle v; simp only [sumBoards_cons] at this; unfold addBoard single at this; simp [hvu] at this; omega
              have hrest_le : leBoard (sumBoards rest) (addBoard (fun v => B v - A v) (single u 2)) := by
                intro v; have h1 := hle v; have h2 := hAB v
                simp only [sumBoards_cons] at h1; unfold addBoard single at h1 ⊢; dsimp only; omega
              cases rest with
              | nil => exact ⟨B, .refl B, Nat.zero_le _⟩
              | cons X ts =>
                have hrec := (ih 2 (fun v => B v - A v) (by omega) (by simp) hrest_le hrest_sol).2.2 rfl
                have hcomb : Delivers G (addBoard A (fun v => B v - A v)) r (1 + ((X :: ts).length - 1)) :=
                  (delivers_split G _ r 1 _).mpr ⟨A, fun v => B v - A v, leBoard_refl _, hA_sol, hrec⟩
                have hBeq : leBoard (addBoard A (fun v => B v - A v)) B := by
                  intro v; unfold addBoard; dsimp only; have := hAB v; omega
                simpa [List.length_cons, Nat.add_comm] using delivers_mono G hBeq hcomb
            · by_cases hAu1 : A u = B u + 1
              · have hA_eq : A = addBoard A0 (single u 1) := by
                  funext v; unfold addBoard single; dsimp only [A0]
                  by_cases hvu : v = u
                  · subst hvu; simp; omega
                  · simp only [hvu, ↓reduceIte, Nat.add_zero]
                    have := hle v; simp only [sumBoards_cons] at this; unfold addBoard single at this; simp [hvu] at this; omega
                have hrest_le : leBoard (sumBoards rest) (addBoard Brem (single u 1)) := by
                  intro v; have h1 := hle v; simp only [sumBoards_cons] at h1
                  unfold addBoard single at h1 ⊢; dsimp only [Brem, A0]
                  by_cases hvu : v = u
                  · subst hvu; simp at h1 ⊢; omega
                  · simp [hvu] at h1 ⊢; omega
                cases rest with
                | nil => exact ⟨B, .refl B, Nat.zero_le _⟩
                | cons X ts =>
                  have hrec := (ih 1 Brem (by omega) (by simp) hrest_le hrest_sol).2.1 rfl
                  rcases hrec with hdel_full | ⟨B1, B2, h12, hB1u, hB2r⟩
                  · have hBrem_le : leBoard Brem B := fun v => by dsimp only [Brem]; omega
                    simpa [List.length_cons] using delivers_mono G hBrem_le hdel_full
                  · rw [hA_eq] at hA_sol
                    rcases solves_add_single_cases G hne hA_sol with hA0r | hA0u
                    · have hB2_le : leBoard (addBoard A0 B2) B := by
                        intro v; have := h12 v; have := hsplitB v; unfold addBoard at *; omega
                      have hcomb := (delivers_split G B r 1 ((X :: ts).length - 1)).mpr
                        ⟨A0, B2, hB2_le, hA0r, hB2r⟩
                      simpa [List.length_cons, Nat.add_comm] using hcomb
                    · have h2u : Delivers G (addBoard A0 B1) u 2 :=
                        (delivers_split G (addBoard A0 B1) u 1 1).mpr ⟨A0, B1, leBoard_refl _, hA0u, hB1u⟩
                      have h1r : Solves G (addBoard A0 B1) r := by
                        rcases h2u with ⟨Eu, hru, hEu⟩
                        have hstep_ur : Step G Eu (fun w => if w = u then Eu u - 2 else if w = r then Eu r + 1 else Eu w) := by
                          refine ⟨u, r, hur, hEu, by simp; omega, by simp [Ne.symm hne], fun w hwu hwr => by simp [hwu, hwr]⟩
                        exact ⟨_, reach_trans hru (reach_step hstep_ur), by simp [Ne.symm hne]⟩
                      have hcomb_le : leBoard (addBoard (addBoard A0 B1) B2) B := by
                        intro v; have := h12 v; have := hsplitB v; unfold addBoard at *; omega
                      have hcomb := (delivers_split G B r 1 ((X :: ts).length - 1)).mpr
                        ⟨addBoard A0 B1, B2, hcomb_le, h1r, hB2r⟩
                      simpa [List.length_cons, Nat.add_comm] using hcomb
              · have hAu2 : A u = B u + 2 := by
                  have := hle u; simp only [sumBoards_cons] at this; unfold addBoard single at this; simp at this; omega
                have hrest_le : leBoard (sumBoards rest) B := by
                  intro v; have h1 := hle v; simp only [sumBoards_cons] at h1; unfold addBoard single at h1
                  by_cases hvu : v = u
                  · subst hvu; simp at h1; omega
                  · simp [hvu] at h1; omega
                simpa [List.length_cons] using hdel_list rest B hrest_le hrest_sol
      exact (hgen 2 ls B (Nat.le_refl 2) hlen1 hle hsols).2.2 rfl
    have hdel0 := hreduce As C0 (by omega) hsum hsol
    rw [hlen] at hdel0
    exact hC0fail (by simpa using hdel0)
  have hgt := piRooted_gt_of_fail G hconn r (t + 1) hC1fail
  omega

/-- **Lemma 2(2):** For every connected graph `G` of order `n ≥ 2`, every root `r`, and every `t ≥ 1`,
    `π_t(G, r) ≥ n + 2t - 2`. -/
theorem piRooted_ge_n_add_2t_sub_2 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) (r : V) (t : Nat) (ht : 1 ≤ t) :
    G.order + 2 * t - 2 ≤ piRooted G hconn r t := by
  -- Find a vertex `u ≠ r`
  have hex_ne : ∃ u : V, u ≠ r := by
    cases hv : G.verts with
    | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
    | cons a rest =>
      cases rest with
      | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
      | cons b rest' =>
        have hnd := G.nodup; rw [hv, List.nodup_cons] at hnd
        by_cases har : a = r
        · subst har; exact ⟨b, fun h => hnd.1 (h ▸ List.Mem.head rest')⟩
        · exact ⟨a, har⟩
  rcases hex_ne with ⟨u, hur⟩
  -- Potential `Psi(B) = B r + ∑_{v ≠ r} ⌊B v / 2⌋` never increases along any move!
  let Psi (B : Board V) : Nat := total G.verts (fun v => if v = r then B v else B v / 2)
  have hpsi_step : ∀ {A B : Board V}, Step G A B → Psi B ≤ Psi A := by
    intro A B hs
    rcases hs with ⟨a, b, hadj, hge, ha, hb, hoth⟩
    have hab : a ≠ b := fun h => G.irrefl a (h ▸ hadj)
    let fA (v : V) : Nat := if v = r then A v else A v / 2
    let fB (v : V) : Nat := if v = r then B v else B v / 2
    have hfa_ge : fB a + 1 ≤ fA a := by
      unfold fA fB; split <;> omega
    have hfb_le : fB b ≤ fA b + 1 := by
      unfold fA fB; split <;> omega
    have haux : ∀ l : List V, l.Nodup →
        total l fB + (if a ∈ l then fA a - fB a else 0) =
        total l fA + (if b ∈ l then fB b - fA b else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd; simp only [total_cons]
        have ih' := ih hnd.2
        by_cases hxa : x = a
        · subst hxa
          have hbx : b ≠ x := Ne.symm hab
          have hx_r : x ∉ rest := hnd.1
          simp only [List.mem_cons, true_or, ↓reduceIte, hx_r, hbx, false_or] at ih' ⊢
          omega
        · by_cases hxb : x = b
          · subst hxb
            have hax : a ≠ x := hab
            have hx_r : x ∉ rest := hnd.1
            simp only [List.mem_cons, hax, false_or, true_or, ↓reduceIte, hx_r] at ih' ⊢
            have hfb_ge : fA x ≤ fB x := by unfold fA fB; split <;> omega
            omega
          · have hfx : fB x = fA x := by unfold fA fB; rw [hoth x hxa hxb]
            have hax : a ≠ x := Ne.symm hxa
            have hbx : b ≠ x := Ne.symm hxb
            simp only [List.mem_cons, hax, hbx, false_or] at ih' ⊢
            rw [hfx]; omega
    have hfull := haux G.verts G.nodup
    simp only [G.complete a, G.complete b, ↓reduceIte] at hfull
    show total G.verts fB ≤ total G.verts fA
    omega
  have hpsi_reach : ∀ {A B : Board V}, Reach G A B → Psi B ≤ Psi A := by
    intro A B hr; induction hr with
    | refl => exact Nat.le_refl _
    | tail _ hs ih => exact Nat.le_trans (hpsi_step hs) ih
  -- Board `C`: `0` at `r`, `2*t - 1` at `u`, `1` everywhere else!
  let C : Board V := fun v => if v = r then 0 else if v = u then 2 * t - 1 else 1
  have hCm : mass G C = G.order + 2 * t - 3 := by
    have haux : ∀ l : List V, l.Nodup →
        total l C + (if r ∈ l then 1 else 0) = l.length + (if u ∈ l then 2 * t - 2 else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd; simp only [total_cons, List.length_cons]
        have ih' := ih hnd.2
        by_cases hxr : x = r
        · subst hxr
          have hux : u ≠ x := hur
          have hx_r : x ∉ rest := hnd.1
          simp only [C, List.mem_cons, true_or, ↓reduceIte, hx_r, hux, false_or] at ih' ⊢
          omega
        · by_cases hxu : x = u
          · subst hxu
            have hrx : r ≠ x := Ne.symm hur
            have hx_r : x ∉ rest := hnd.1
            simp only [C, List.mem_cons, hrx, false_or, true_or, ↓reduceIte, hx_r, hxr] at ih' ⊢
            omega
          · have hrx : r ≠ x := Ne.symm hxr
            have hux : u ≠ x := Ne.symm hxu
            simp only [C, List.mem_cons, hrx, hux, false_or, hxr, hxu, ↓reduceIte] at ih' ⊢
            omega
    have hfull := haux G.verts G.nodup
    simp only [G.complete r, G.complete u, ↓reduceIte] at hfull
    unfold mass Graph.order; omega
  have hCpsi : Psi C = t - 1 := by
    unfold Psi
    have hcongr : total G.verts (fun v => if v = r then C v else C v / 2) =
        total G.verts (fun v => if v = u then t - 1 else 0) := by
      apply total_congr; intro v _
      unfold C
      by_cases hvr : v = r
      · subst hvr; simp [Ne.symm hur]
      · by_cases hvu : v = u
        · subst hvu; simp [hvr]; omega
        · simp [hvr, hvu]
    rw [hcongr, total_ite_eq G.nodup (G.complete u)]
  have hCfail : ¬ Delivers G C r t := by
    rintro ⟨E, hr, hEt⟩
    have hle := hpsi_reach hr
    have hEr_le : E r ≤ Psi E := by
      have h := le_total_of_mem (f := fun v => if v = r then E v else E v / 2) (G.complete r)
      simpa using h
    omega
  have hgt := piRooted_gt_of_fail G hconn r t hCfail
  omega

/-! ## 3. Universal Stack-Lift Lemma & High-Stack Kill Lemma -/

/-- **Lemma 3 (Universal Stack-Lift):**
    If `C0` fails `r` and `k = C0 w`, then `C0 + (t - 1)(k + 1) e_w` fails `t e_r`. -/
theorem stack_lift_fails {V : Type} [DecidableEq V] (G : Graph V)
    {C0 : Board V} {r w : V} (hfail : ¬ Solves G C0 r) (t : Nat) (ht : 1 ≤ t) :
    ¬ Delivers G (addBoard C0 (single w ((t - 1) * (C0 w + 1)))) r t := by
  intro hdel
  rcases delivers_split_list G _ r t hdel with ⟨As, hlen, hsum, hsol⟩
  -- Show by pigeonhole on `As` that some `A ∈ As` has `A w ≤ C0 w`!
  have hsum_w : total As (fun A => A w) ≤ t * (C0 w + 1) - 1 := by
    have htot_eq : ∀ ls : List (Board V), total ls (fun A => A w) = sumBoards ls w := by
      intro ls; induction ls with
      | nil => rfl
      | cons X rest ih => simp [total_cons, sumBoards, addBoard, ih]
    rw [htot_eq]
    have h1 := hsum w
    unfold addBoard single at h1
    simp only [↓reduceIte] at h1
    have hmul : C0 w + (t - 1) * (C0 w + 1) + 1 = t * (C0 w + 1) := by
      have ht1 : (t - 1) + 1 = t := by omega
      calc C0 w + (t - 1) * (C0 w + 1) + 1
          = (t - 1) * (C0 w + 1) + 1 * (C0 w + 1) := by omega
        _ = ((t - 1) + 1) * (C0 w + 1) := (Nat.add_mul (t - 1) 1 (C0 w + 1)).symm
        _ = t * (C0 w + 1) := by rw [ht1]
    omega
  -- If every `A ∈ As` had `C0 w + 1 ≤ A w`, then `total As (fun A => A w) ≥ t * (C0 w + 1)`, contradiction!
  have hex_le : ∃ A ∈ As, A w ≤ C0 w := by
    apply Classical.byContradiction; intro hno
    have hall : ∀ A ∈ As, C0 w + 1 ≤ A w := by
      intro A hA
      by_cases h : A w ≤ C0 w
      · exact absurd ⟨A, hA, h⟩ hno
      · omega
    have hge : As.length * (C0 w + 1) ≤ total As (fun A => A w) := by
      rw [← total_const As (C0 w + 1)]
      exact total_le_total hall
    rw [hlen] at hge
    have hpos : 1 ≤ t * (C0 w + 1) := Nat.mul_le_mul ht (Nat.succ_le_succ (Nat.zero_le _))
    omega
  rcases hex_le with ⟨A, hAm, hAw⟩
  have hAC0 : leBoard A C0 := by
    intro v
    by_cases hvw : v = w
    · subst hvw; exact hAw
    · have hle_sum : ∀ (ls : List (Board V)), A ∈ ls → A v ≤ sumBoards ls v := by
        intro ls hm; induction ls with
        | nil => cases hm
        | cons X rest ih =>
          unfold sumBoards addBoard
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · have := ih hm'; omega
      have h1 := Nat.le_trans (hle_sum As hAm) (hsum v)
      unfold addBoard single at h1
      simp only [hvw, ↓reduceIte, Nat.add_zero] at h1
      exact h1
  exact hfail (solves_mono G hAC0 (hsol A hAm))

/-- **Lemma 5 (High-Stack Kill):**
    If `C` delivers `2` pebbles to `r₂`, `WalkLen G w r₁ d`, and `2 * 2^d - 1 ≤ C w`,
    then `C` covers `e_{r₁} + e_{r₂}`! -/
theorem high_stack_kill {V : Type} [DecidableEq V] (G : Graph V)
    {C : Board V} {w r₁ r₂ : V} {d : Nat}
    (hdel2 : Delivers G C r₂ 2)
    (hw : WalkLen G w r₁ d)
    (hbig : 2 * 2 ^ d - 1 ≤ C w) :
    CoversDist G C (addBoard (single r₁ 1) (single r₂ 1)) := by
  rcases (delivers_split G C r₂ 1 1).mp hdel2 with ⟨B₁, B₂, hle, h1, h2⟩
  have h12 : B₁ w ≤ C w / 2 ∨ B₂ w ≤ C w / 2 := by
    have := hle w; unfold addBoard at this; omega
  have hwin : ∀ B : Board V, leBoard B C → Solves G B r₂ → B w ≤ C w / 2 →
      CoversDist G C (addBoard (single r₁ 1) (single r₂ 1)) := by
    intro B hBC hBsol hBw
    let A : Board V := fun v => C v - B v
    have hAB : leBoard (addBoard A B) C := by
      intro v; unfold addBoard A; have := hBC v; omega
    have hAw : 1 * 2 ^ d ≤ A w := by
      unfold A; have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
    have hAsol : Solves G A r₁ := delivers_of_walkLen G hw hAw
    exact (coversDist_split G C (single r₁ 1) (single r₂ 1)).mpr
      ⟨A, B, hAB, delivers_iff_coversDist_single.mp hAsol, delivers_iff_coversDist_single.mp hBsol⟩
  rcases h12 with h1w | h2w
  · exact hwin B₁ (fun v => by have := hle v; unfold addBoard at this; omega) h1 h1w
  · exact hwin B₂ (fun v => by have := hle v; unfold addBoard at this; omega) h2 h2w

end GraphPebbling.Core
