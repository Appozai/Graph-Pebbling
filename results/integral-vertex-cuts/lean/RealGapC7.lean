import PaperD_TwoPebbling

open GraphPebbling.Core GraphPebbling.PaperD

namespace PaperQ.RealGapC7

/-!
# The Seven-Cycle Integrality Gap (Core Lean 4.34.1)

Formalizes the gap between the two-constraint real-move relaxation `ρ(C_7, 0) = 9`
and the rooted pebbling number `π(C_7, 0) ≥ 11`:
1. `C7Graph` on `Fin 7` and connectedness (`C7_connected`).
2. Charged-set formula bound (`C7_charged_bound`): `2^K + 5 - |C| ≤ 9` on `C_7`,
   attained at `v = 3, K = 3, |C| = 4` (`C7_charged_attained`).
3. Scaled-by-2 real-move flow witness (`realFlow2`) delivering `a_0 = 1` (scaled: `2`)
   from `board55 = 5 e_3 + 5 e_4` (mass `10`) under both constraints of the relaxation.
4. Exact integral failure `C7_five_five_fails : ¬ Solves C7Graph board55 0` via
   root-departure-free flow extraction (`root_flow_from_reach`) and 2-cycle cancellation
   (`flow_cancel_two_cycles`), yielding `C7_pi_ge_eleven : 11 ≤ piRooted C7Graph C7_connected 0 1`.
-/

def C7Adj (u v : Fin 7) : Prop :=
  (u.val + 1) % 7 = v.val ∨ (v.val + 1) % 7 = u.val

instance : DecidableRel C7Adj := fun u v => by
  unfold C7Adj; infer_instance

def C7Graph : Graph (Fin 7) where
  verts := [0, 1, 2, 3, 4, 5, 6]
  nodup := by decide
  complete := by decide
  adj := C7Adj
  symm := by intro u v h; exact h.symm
  irrefl := by intro u h; unfold C7Adj at h; omega

instance : DecidableRel C7Graph.adj := fun u v => by
  change Decidable (C7Adj u v); infer_instance

theorem C7_connected : Connected C7Graph := by
  intro u v
  have to0 : ∀ x : Fin 7, ∃ k, WalkLen C7Graph x 0 k := by
    intro x
    have hval : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
                x.val = 4 ∨ x.val = 5 ∨ x.val = 6 := by omega
    rcases hval with h | h | h | h | h | h | h
    · exact ⟨0, by rw [show x = 0 from Fin.ext h]; exact .refl 0⟩
    · exact ⟨1, by rw [show x = 1 from Fin.ext h]; exact .step (v := 0) (by decide) (.refl 0)⟩
    · exact ⟨2, by rw [show x = 2 from Fin.ext h]; exact .step (v := 1) (by decide) (.step (v := 0) (by decide) (.refl 0))⟩
    · exact ⟨3, by rw [show x = 3 from Fin.ext h]; exact .step (v := 2) (by decide) (.step (v := 1) (by decide) (.step (v := 0) (by decide) (.refl 0)))⟩
    · exact ⟨3, by rw [show x = 4 from Fin.ext h]; exact .step (v := 5) (by decide) (.step (v := 6) (by decide) (.step (v := 0) (by decide) (.refl 0)))⟩
    · exact ⟨2, by rw [show x = 5 from Fin.ext h]; exact .step (v := 6) (by decide) (.step (v := 0) (by decide) (.refl 0))⟩
    · exact ⟨1, by rw [show x = 6 from Fin.ext h]; exact .step (v := 0) (by decide) (.refl 0)⟩
  obtain ⟨k1, w1⟩ := to0 u
  obtain ⟨k2, w2⟩ := to0 v
  exact ⟨k1 + k2, walkLen_trans w1 (walkLen_symm w2)⟩

/-- Exact formula upper bound on `C_7`: if `K ≤ 3` and two internally disjoint arcs
    each contain at least `K - 1` charged sites (so `2 * (K - 1) ≤ c`), then
    `2 ^ K + 5 - c ≤ 9`. -/
theorem C7_charged_bound (K c : Nat) (hK : K ≤ 3) (hc : 2 * (K - 1) ≤ c) :
    2 ^ K + 5 - c ≤ 9 := by
  have hcase : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> omega

/-- Attainment of `9` on `C_7` at `v = 3, K = 3, |C| = 4`. -/
theorem C7_charged_attained : 2 ^ 3 + 5 - 4 = 9 := rfl

/-- The losing integral board `5 e_3 + 5 e_4` of mass `10` on `C_7`. -/
def board55 : Board (Fin 7) := fun i =>
  if i = 3 ∨ i = 4 then 5 else 0

theorem board55_mass : mass C7Graph board55 = 10 := by
  unfold mass board55 C7Graph; decide

/-- Scaled-by-2 real-move flow (`y2 u v = 2 * y u v`) on `C_7` for `board55`:
    `3→2` (flow `2`), `2→1` (flow `1`), `1→0` (flow `1/2`),
    `4→5` (flow `2`), `5→6` (flow `1`), `6→0` (flow `1/2`). -/
def realFlow2 (u v : Fin 7) : Nat :=
  if u = 3 ∧ v = 2 then 4
  else if u = 2 ∧ v = 1 then 2
  else if u = 1 ∧ v = 0 then 1
  else if u = 4 ∧ v = 5 then 4
  else if u = 5 ∧ v = 6 then 2
  else if u = 6 ∧ v = 0 then 1
  else 0

theorem realFlow2_adj : ∀ u v : Fin 7, 0 < realFlow2 u v → C7Graph.adj u v := by
  decide

theorem realFlow2_no_root_out : ∀ v : Fin 7, realFlow2 0 v = 0 := by
  decide

theorem realFlow2_constraints :
    let m := fun i : Fin 7 => total C7Graph.verts (fun j => realFlow2 i j)
    let a := fun i : Fin 7 => total C7Graph.verts (fun j => realFlow2 j i)
    a 0 = 2 ∧
    (∀ i : Fin 7, i ≠ 0 →
      m i ≤ 2 * (board55 i / 2) + a i ∧
      2 * m i ≤ 2 * board55 i + a i) := by
  decide

/-- An integer arc flow with no departures from root `r`. -/
def RootFlow {V : Type} (G : Graph V) (C E : Board V) (r : V) : Prop :=
  ∃ y : V → V → Nat,
    (∀ u v, 0 < y u v → G.adj u v) ∧
    (∀ v, y r v = 0) ∧
    (∀ v, E v + 2 * total G.verts (fun w => y v w) ≤
          C v + total G.verts (fun u => y u v))

private theorem root_flow_mono {V : Type} {G : Graph V} {C E E' : Board V} {r : V}
    (h : RootFlow G C E r) (hle : leBoard E' E) : RootFlow G C E' r := by
  rcases h with ⟨y, hadj, hno, hbal⟩
  refine ⟨y, hadj, hno, fun v => ?_⟩
  have := hle v; have := hbal v; omega

private theorem root_flow_of_reach_aux {V : Type} [DecidableEq V] (G : Graph V)
    {C E : Board V} {r : V} (hr : Reach G C E) :
    RootFlow G C (single r 1) r ∨ RootFlow G C E r := by
  induction hr with
  | refl =>
    right
    refine ⟨fun _ _ => 0, fun _ _ h => absurd h (Nat.not_lt_zero 0), fun _ => rfl, fun v => ?_⟩
    rw [total_zero_of_all_zero (fun _ _ => rfl)]
    omega
  | @tail B E' _ hs ih =>
    rcases ih with hwin | hcur
    · exact Or.inl hwin
    · rcases hs with ⟨u0, v0, hadj0, hB2, hu0, hv0, hoth⟩
      by_cases hur : u0 = r
      · subst hur
        left
        refine root_flow_mono hcur (fun v => ?_)
        by_cases hvr : v = u0
        · subst hvr; simp only [single, ↓reduceIte]; omega
        · simp [single, hvr]
      · right
        rcases hcur with ⟨y, hadj, hno, hbal⟩
        let y' : V → V → Nat := fun a b => y a b + (if a = u0 ∧ b = v0 then 1 else 0)
        refine ⟨y', ?_, ?_, ?_⟩
        · intro a b hpos
          dsimp only [y'] at hpos
          by_cases hab : a = u0 ∧ b = v0
          · rcases hab with ⟨rfl, rfl⟩; exact hadj0
          · simp only [hab, ↓reduceIte, Nat.add_zero] at hpos; exact hadj a b hpos
        · intro v
          dsimp only [y']
          have hne : r ≠ u0 := Ne.symm hur
          simp [hne, hno v]
        · intro v
          have hout : total G.verts (fun w => y' v w) =
              total G.verts (fun w => y v w) + (if v = u0 then 1 else 0) := by
            dsimp only [y']; rw [total_add]; congr 1
            by_cases hvu : v = u0
            · subst hvu
              have hc : total G.verts (fun w => if v = v ∧ w = v0 then 1 else 0) =
                  total G.verts (fun w => if w = v0 then 1 else 0) :=
                total_congr (fun _ _ => by simp only [true_and])
              rw [hc, total_ite_eq G.nodup (G.complete v0) 1]; simp only [↓reduceIte]
            · simp only [hvu, ↓reduceIte]
              exact total_zero_of_all_zero (fun _ _ => by simp only [false_and, ↓reduceIte])
          have hin : total G.verts (fun u => y' u v) =
              total G.verts (fun u => y u v) + (if v = v0 then 1 else 0) := by
            dsimp only [y']; rw [total_add]; congr 1
            by_cases hvv : v = v0
            · subst hvv
              have hc : total G.verts (fun u => if u = u0 ∧ v = v then 1 else 0) =
                  total G.verts (fun u => if u = u0 then 1 else 0) :=
                total_congr (fun _ _ => by simp only [and_true])
              rw [hc, total_ite_eq G.nodup (G.complete u0) 1]; simp only [↓reduceIte]
            · simp only [hvv, ↓reduceIte]
              exact total_zero_of_all_zero (fun _ _ => by simp only [and_false, ↓reduceIte])
          rw [hout, hin]
          have hbv := hbal v
          have huv0 : u0 ≠ v0 := fun h => G.irrefl u0 (h ▸ hadj0)
          by_cases hvu : v = u0
          · subst hvu; simp only [↓reduceIte, huv0]; omega
          · by_cases hvv : v = v0
            · subst hvv; simp only [hvu, ↓reduceIte]; omega
            · have heq := hoth v hvu hvv
              simp only [hvu, hvv, ↓reduceIte]; omega

/-- Any winning play produces a 2-cycle-free arc flow with no departures from root `r`. -/
theorem solves_implies_reduced_flow {V : Type} [DecidableEq V] (G : Graph V)
    {C : Board V} {r : V} (hs : Solves G C r) :
    ∃ y : V → V → Nat,
      (∀ u v, 0 < y u v → G.adj u v) ∧
      (∀ v, y r v = 0) ∧
      (∀ u v, y u v = 0 ∨ y v u = 0) ∧
      (∀ v, single r 1 v + 2 * total G.verts (fun w => y v w) ≤
            C v + total G.verts (fun u => y u v)) := by
  obtain ⟨E, hr, hEr⟩ := hs
  have hrf : RootFlow G C (single r 1) r := by
    rcases root_flow_of_reach_aux G hr with h | h
    · exact h
    · refine root_flow_mono h (fun v => ?_)
      by_cases hvr : v = r
      · subst hvr; simp only [single, ↓reduceIte]; exact hEr
      · simp [single, hvr]
  obtain ⟨y0, hadj0, hno0, hbal0⟩ := hrf
  let y : V → V → Nat := fun u v => y0 u v - min (y0 u v) (y0 v u)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro u v hpos
    dsimp only [y] at hpos
    exact hadj0 u v (by omega)
  · intro v; dsimp only [y]; rw [hno0 v]; omega
  · intro u v; dsimp only [y]; omega
  · intro v
    have hdiff : ∀ (l : List V),
        2 * total l (fun w => y v w) + total l (fun u => y0 u v) ≤
        2 * total l (fun w => y0 v w) + total l (fun u => y u v) := by
      intro l; induction l with
      | nil => simp
      | cons x rest ih =>
        simp only [total_cons]
        have hterm : 2 * y v x + y0 x v ≤ 2 * y0 v x + y x v := by dsimp only [y]; omega
        omega
    have h1 := hdiff G.verts
    have h2 := hbal0 v
    omega

/-- **Exact Integral Failure of `5 e_3 + 5 e_4` on `C_7`:**
    No legal pebbling play reaches vertex `0` from `5 e_3 + 5 e_4`. -/
theorem C7_five_five_fails : ¬ Solves C7Graph board55 0 := by
  intro hs
  obtain ⟨y, hadj, hno, hcyc, hbal⟩ := solves_implies_reduced_flow C7Graph hs
  have hzero : ∀ u v : Fin 7, ¬ C7Adj u v → y u v = 0 := by
    intro u v hn
    by_cases hp : 0 < y u v
    · exact absurd (hadj u v hp) hn
    · omega
  have hb0 := hbal 0; have hb1 := hbal 1; have hb2 := hbal 2
  have hb3 := hbal 3; have hb4 := hbal 4; have hb5 := hbal 5; have hb6 := hbal 6
  dsimp only [C7Graph, single, board55] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  simp only [total_cons, total_nil, ↓reduceIte, or_self, or_true, true_or,
    show (0 : Fin 7) ≠ 3 by decide, show (0 : Fin 7) ≠ 4 by decide,
    show (1 : Fin 7) ≠ 3 by decide, show (1 : Fin 7) ≠ 4 by decide,
    show (2 : Fin 7) ≠ 3 by decide, show (2 : Fin 7) ≠ 4 by decide,
    show (5 : Fin 7) ≠ 3 by decide, show (5 : Fin 7) ≠ 4 by decide,
    show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 4 by decide,
    show (1 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 0 by decide,
    show (3 : Fin 7) ≠ 0 by decide, show (4 : Fin 7) ≠ 0 by decide,
    show (5 : Fin 7) ≠ 0 by decide, show (6 : Fin 7) ≠ 0 by decide] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  have hz01 : y 0 1 = 0 := hno 1
  have hz06 : y 0 6 = 0 := hno 6
  -- Zero all non-edges explicitly
  have n13 : y 1 3 = 0 := hzero 1 3 (by decide)
  have n14 : y 1 4 = 0 := hzero 1 4 (by decide)
  have n15 : y 1 5 = 0 := hzero 1 5 (by decide)
  have n16 : y 1 6 = 0 := hzero 1 6 (by decide)
  have n11 : y 1 1 = 0 := hzero 1 1 (by decide)
  have n20 : y 2 0 = 0 := hzero 2 0 (by decide)
  have n22 : y 2 2 = 0 := hzero 2 2 (by decide)
  have n24 : y 2 4 = 0 := hzero 2 4 (by decide)
  have n25 : y 2 5 = 0 := hzero 2 5 (by decide)
  have n26 : y 2 6 = 0 := hzero 2 6 (by decide)
  have n30 : y 3 0 = 0 := hzero 3 0 (by decide)
  have n31 : y 3 1 = 0 := hzero 3 1 (by decide)
  have n33 : y 3 3 = 0 := hzero 3 3 (by decide)
  have n35 : y 3 5 = 0 := hzero 3 5 (by decide)
  have n36 : y 3 6 = 0 := hzero 3 6 (by decide)
  have n40 : y 4 0 = 0 := hzero 4 0 (by decide)
  have n41 : y 4 1 = 0 := hzero 4 1 (by decide)
  have n42 : y 4 2 = 0 := hzero 4 2 (by decide)
  have n44 : y 4 4 = 0 := hzero 4 4 (by decide)
  have n46 : y 4 6 = 0 := hzero 4 6 (by decide)
  have n50 : y 5 0 = 0 := hzero 5 0 (by decide)
  have n51 : y 5 1 = 0 := hzero 5 1 (by decide)
  have n52 : y 5 2 = 0 := hzero 5 2 (by decide)
  have n53 : y 5 3 = 0 := hzero 5 3 (by decide)
  have n55 : y 5 5 = 0 := hzero 5 5 (by decide)
  have n61 : y 6 1 = 0 := hzero 6 1 (by decide)
  have n62 : y 6 2 = 0 := hzero 6 2 (by decide)
  have n63 : y 6 3 = 0 := hzero 6 3 (by decide)
  have n64 : y 6 4 = 0 := hzero 6 4 (by decide)
  have n66 : y 6 6 = 0 := hzero 6 6 (by decide)
  have hz00 : y 0 0 = 0 := hno 0
  have hz02 : y 0 2 = 0 := hno 2
  have hz03 : y 0 3 = 0 := hno 3
  have hz04 : y 0 4 = 0 := hno 4
  have hz05 : y 0 5 = 0 := hno 5
  simp only [hz00, hz01, hz02, hz03, hz04, hz05, hz06,
    n11, n13, n14, n15, n16, n20, n22, n24, n25, n26,
    n30, n31, n33, n35, n36, n40, n41, n42, n44, n46,
    n50, n51, n52, n53, n55, n61, n62, n63, n64, n66,
    Nat.add_zero, Nat.zero_add] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  -- Now hb0..hb6 involve only the 12 cycle arcs.
  have h10_or_60 : 1 ≤ y 1 0 ∨ 1 ≤ y 6 0 := by omega
  rcases h10_or_60 with h10 | h60
  · have h21 : 2 ≤ y 2 1 := by omega
    have h12 : y 1 2 = 0 := by rcases hcyc 1 2 with h | h <;> omega
    have h32 : 4 ≤ y 3 2 := by omega
    have h23 : y 2 3 = 0 := by rcases hcyc 2 3 with h | h <;> omega
    have h43 : 3 ≤ y 4 3 := by omega
    have h34 : y 3 4 = 0 := by rcases hcyc 3 4 with h | h <;> omega
    have h54 : 1 ≤ y 5 4 := by omega
    have h45 : y 4 5 = 0 := by rcases hcyc 4 5 with h | h <;> omega
    have h65 : 2 ≤ y 6 5 := by omega
    have h56 : y 5 6 = 0 := by rcases hcyc 5 6 with h | h <;> omega
    omega
  · have h56 : 2 ≤ y 5 6 := by omega
    have h65 : y 6 5 = 0 := by rcases hcyc 5 6 with h | h <;> omega
    have h45 : 4 ≤ y 4 5 := by omega
    have h54 : y 5 4 = 0 := by rcases hcyc 4 5 with h | h <;> omega
    have h34 : 3 ≤ y 3 4 := by omega
    have h43 : y 4 3 = 0 := by rcases hcyc 3 4 with h | h <;> omega
    have h23 : 1 ≤ y 2 3 := by omega
    have h32 : y 3 2 = 0 := by rcases hcyc 2 3 with h | h <;> omega
    have h12 : 2 ≤ y 1 2 := by omega
    have h21 : y 2 1 = 0 := by rcases hcyc 1 2 with h | h <;> omega
    omega

/-- **Lower bound on the rooted pebbling number of `C_7`:** `11 ≤ π(C_7, 0)`. -/
theorem C7_pi_ge_eleven : 11 ≤ piRooted C7Graph C7_connected 0 1 := by
  have hfail : ¬ Delivers C7Graph board55 0 1 := by
    intro ⟨E, hr, hE⟩
    exact C7_five_five_fails ⟨E, hr, hE⟩
  have hgt := piRooted_gt_of_fail C7Graph C7_connected 0 1 hfail
  rw [board55_mass] at hgt
  omega

end PaperQ.RealGapC7
