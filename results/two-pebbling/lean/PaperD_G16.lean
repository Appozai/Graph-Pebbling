import PebblingCore
import Splitting
import PaperD_TwoPebbling

/-!
# Paper D: The 16-Vertex 3-Connected True-Twin-Free Class-0 Odd-2PP Counterexample (`G16_ttf`)

Formalizes the concrete 16-vertex, 48-edge, diameter-4, 3-connected, true-twin-free graph
`G16_ttf`:
1. Exact adjacency, order 16, 48 edges (degree sum 96), diameter 4, 3-connectivity, true-twin freedom.
2. Explicit 7-orbit automorphism group covering all 16 vertices with representatives `{0, 1, 5, 7, 8, 14, 15}`.
3. Pure-Lean analytic proof (zero board enumeration) that `HasExactRootedPrice G16_ttf r 1 16`
   holds at every root `r : Fin 16`, hence `G16_ttf` is globally Class 0 (`π(G16_ttf) = 16`).
4. Explicit board `g16_B19 = 1_{8..14} + 19 e_{15}` (`mass = 26`, `oddCount = 8`, `supportSize = 8`)
   failing 2-delivery at root `0` via `flow_weighted_identity`, refuting both rooted/global odd-2PP
   and ordinary 2PP on a 3-connected, true-twin-free, globally Class-0 graph.
-/

namespace GraphPebbling.PaperD

open GraphPebbling.Core

/-! ## 1. Literal 16-Vertex 48-Edge Graph `G16_ttf` -/

/-- The 9 independent parts of `G16_ttf`:
`0:{0}`, `1:{1..4}`, `2:{5}`, `3:{6}`, `4:{7}`, `5:{8..10}`, `6:{11..13}`, `7:{14}`, `8:{15}`. -/
def g16Part (u : Fin 16) : Fin 9 :=
  if u.val = 0 then 0
  else if u.val ≤ 4 then 1
  else if u.val = 5 then 2
  else if u.val = 6 then 3
  else if u.val = 7 then 4
  else if u.val ≤ 10 then 5
  else if u.val ≤ 13 then 6
  else if u.val = 14 then 7
  else 8

def g16PartAdj (p q : Fin 9) : Bool :=
  let a := min p.val q.val
  let b := max p.val q.val
  (a == 0 && b == 1) ||
  (a == 1 && (2 <= b && b <= 4)) ||
  ((2 <= a && a <= 4) && (2 <= b && b <= 4) && a < b) ||
  (a == 2 && b == 5) || (a == 3 && b == 6) || (a == 4 && b == 7) ||
  ((5 <= a && a <= 7) && (5 <= b && b <= 7) && a < b) ||
  ((5 <= a && a <= 7) && b == 8)

def g16AdjBool (u v : Fin 16) : Bool :=
  g16PartAdj (g16Part u) (g16Part v)

def G16_ttf : Graph (Fin 16) where
  verts := List.finRange 16
  nodup := List.nodup_finRange 16
  complete := fun v => List.mem_finRange v
  adj := fun u v => g16AdjBool u v = true
  irrefl := fun v => by
    have hir : ∀ p : Fin 9, g16PartAdj p p = false := by decide
    change g16PartAdj (g16Part v) (g16Part v) = true → False
    rw [hir]; intro h; cases h
  symm := by
    intro u v h
    change g16PartAdj (g16Part v) (g16Part u) = true
    unfold g16PartAdj
    rw [Nat.min_comm (g16Part v).val (g16Part u).val, Nat.max_comm (g16Part v).val (g16Part u).val]
    exact h

instance (u v : Fin 16) : Decidable (G16_ttf.adj u v) :=
  inferInstanceAs (Decidable (g16AdjBool u v = true))

theorem g16_order : G16_ttf.order = 16 := by decide

private theorem g16_verts_eq :
    G16_ttf.verts = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide

theorem g16_degree_sum :
    total G16_ttf.verts (fun u => total G16_ttf.verts (fun v => if g16AdjBool u v then 1 else 0)) = 96 := by
  have hrow : ∀ u : Fin 16, total G16_ttf.verts (fun v => if g16AdjBool u v then 1 else 0) =
      match g16Part u with
      | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 9 | ⟨4, _⟩ => 7
      | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 6 | ⟨7, _⟩ => 8 | ⟨8, _⟩ => 7 := by
    intro u
    rw [g16_verts_eq]; simp only [total_cons, total_nil]
    have hp : ∀ p : Fin 9,
        (if g16PartAdj p 0 then 1 else 0) + ((if g16PartAdj p 1 then 1 else 0) +
        ((if g16PartAdj p 1 then 1 else 0) + ((if g16PartAdj p 1 then 1 else 0) +
        ((if g16PartAdj p 1 then 1 else 0) + ((if g16PartAdj p 2 then 1 else 0) +
        ((if g16PartAdj p 3 then 1 else 0) + ((if g16PartAdj p 4 then 1 else 0) +
        ((if g16PartAdj p 5 then 1 else 0) + ((if g16PartAdj p 5 then 1 else 0) +
        ((if g16PartAdj p 5 then 1 else 0) + ((if g16PartAdj p 6 then 1 else 0) +
        ((if g16PartAdj p 6 then 1 else 0) + ((if g16PartAdj p 6 then 1 else 0) +
        ((if g16PartAdj p 7 then 1 else 0) + ((if g16PartAdj p 8 then 1 else 0) + 0))))))))))))))) =
        match p with
        | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 9 | ⟨4, _⟩ => 7
        | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 6 | ⟨7, _⟩ => 8 | ⟨8, _⟩ => 7 := by decide
    exact hp (g16Part u)
  rw [total_congr (fun u _ => hrow u), g16_verts_eq]
  decide

private def g16PartRep (r : Fin 9) : Fin 16 :=
  match r.val with
  | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 11 | 7 => 14 | _ => 15

theorem g16_true_twin_free : IsTrueTwinFree G16_ttf := by
  have hpart_ttf : ∀ p q : Fin 9, g16PartAdj p q = true →
      ∃ r : Fin 9, r ≠ p ∧ r ≠ q ∧ g16PartAdj r p ≠ g16PartAdj r q := by decide
  have hrep_part : ∀ r : Fin 9, g16Part (g16PartRep r) = r := by decide
  rintro ⟨u, v, hadj, htw⟩
  rcases hpart_ttf (g16Part u) (g16Part v) hadj with ⟨r, hrp, hrq, hdiff⟩
  let w := g16PartRep r
  have hwu : w ≠ u := fun h => hrp (by rw [← hrep_part r]; exact congrArg g16Part h)
  have hwv : w ≠ v := fun h => hrq (by rw [← hrep_part r]; exact congrArg g16Part h)
  have hdiff' : g16AdjBool w u ≠ g16AdjBool w v := by
    unfold g16AdjBool; rw [hrep_part r]; exact hdiff
  have heq := htw w
  cases hu : g16AdjBool w u <;> cases hv : g16AdjBool w v
  · exact hdiff' (hu.trans hv.symm)
  · rcases heq.mpr (Or.inr hv) with h | h
    · exact absurd h hwu
    · change g16AdjBool w u = true at h; rw [hu] at h; cases h
  · rcases heq.mp (Or.inr hu) with h | h
    · exact absurd h hwv
    · change g16AdjBool w v = true at h; rw [hv] at h; cases h
  · exact hdiff' (hu.trans hv.symm)

private theorem fin16_cases (x : Fin 16) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
    x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by
  revert x; decide

private theorem g16_walk_to_5 (x : Fin 16) : ∃ d, d ≤ 2 ∧ WalkLen G16_ttf x 5 d := by
  rcases fin16_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by omega, .step (v := 1) (by decide) (.step (by decide) (.refl _))⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨0, by omega, .refl _⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨1, by omega, .step (by decide) (.refl _)⟩
  · exact ⟨2, by omega, .step (v := 6) (by decide) (.step (by decide) (.refl _))⟩
  · exact ⟨2, by omega, .step (v := 6) (by decide) (.step (by decide) (.refl _))⟩
  · exact ⟨2, by omega, .step (v := 6) (by decide) (.step (by decide) (.refl _))⟩
  · exact ⟨2, by omega, .step (v := 7) (by decide) (.step (by decide) (.refl _))⟩
  · exact ⟨2, by omega, .step (v := 8) (by decide) (.step (by decide) (.refl _))⟩

theorem g16_connected : Connected G16_ttf := fun u v => by
  rcases g16_walk_to_5 u with ⟨d1, _, hw1⟩
  rcases g16_walk_to_5 v with ⟨d2, _, hw2⟩
  exact ⟨d1 + d2, walkLen_trans hw1 (walkLen_symm hw2)⟩

/-- Diameter of `G16_ttf` is exactly `4`: every pair has a walk of length `≤ 4`,
and `(0, 15)` has no walk of length `≤ 3`. -/
theorem g16_diam_eq_4 :
    (∀ u v : Fin 16, ∃ d, d ≤ 4 ∧ WalkLen G16_ttf u v d) ∧
    (∀ d, WalkLen G16_ttf 0 15 d → 4 ≤ d) := by
  constructor
  · intro u v
    rcases g16_walk_to_5 u with ⟨d1, hd1, hw1⟩
    rcases g16_walk_to_5 v with ⟨d2, hd2, hw2⟩
    exact ⟨d1 + d2, by omega, walkLen_trans hw1 (walkLen_symm hw2)⟩
  · intro d hw
    let layer : Fin 16 → Nat := fun v =>
      if v.val = 0 then 0 else if v.val ≤ 4 then 1 else if v.val ≤ 7 then 2
      else if v.val ≤ 14 then 3 else 4
    have hstep : ∀ u v : Fin 16, G16_ttf.adj u v → layer v ≤ layer u + 1 := by
      let partLayer : Fin 9 → Nat := fun p =>
        if p.val = 0 then 0 else if p.val = 1 then 1 else if p.val ≤ 4 then 2 else if p.val ≤ 7 then 3 else 4
      have hpl : ∀ u : Fin 16, layer u = partLayer (g16Part u) := by decide
      have hpstep : ∀ p q : Fin 9, g16PartAdj p q = true → partLayer q ≤ partLayer p + 1 := by decide
      intro u v h; rw [hpl u, hpl v]; exact hpstep (g16Part u) (g16Part v) h
    have hwalk : ∀ {u v : Fin 16} {k : Nat}, WalkLen G16_ttf u v k → layer v ≤ layer u + k := by
      intro u v k h; induction h with
      | refl _ => omega
      | step hadj _ ih => have := hstep _ _ hadj; omega
    have h := hwalk hw
    have h0 : layer 0 = 0 := rfl
    have h15 : layer 15 = 4 := rfl
    omega

/-- `G16_ttf` is 3-connected (removing any `< 3` vertices leaves it connected). -/
theorem g16_is_3_connected : IsKConnected G16_ttf 3 := by
  refine ⟨by rw [g16_order]; omega, ?_⟩
  intro S hS u v hu hv
  have hwalk_symm : ∀ {x y : Fin 16}, WalkAvoid G16_ttf S x y → WalkAvoid G16_ttf S y x := by
    intro x y h; induction h with
    | refl hx => exact .refl hx
    | @step x' y' _ hx hxy hrest ih =>
      have htrans : ∀ {a b c : Fin 16}, WalkAvoid G16_ttf S a b → WalkAvoid G16_ttf S b c →
          WalkAvoid G16_ttf S a c := by
        intro a b c h1 h2; induction h1 with
        | refl _ => exact h2
        | step ha hab _ ih' => exact .step ha hab (ih' h2)
      have hy : y' ∉ S := by cases hrest with | refl h => exact h | step h _ _ => exact h
      exact htrans ih (.step hy (G16_ttf.symm hxy) (.refl hx))
  have hwalk_trans : ∀ {a b c : Fin 16}, WalkAvoid G16_ttf S a b → WalkAvoid G16_ttf S b c →
      WalkAvoid G16_ttf S a c := by
    intro a b c h1 h2; induction h1 with
    | refl _ => exact h2
    | step ha hab _ ih => exact .step ha hab (ih h2)
  have hex_not_mem : ∀ (l : List (Fin 16)), l.Nodup → 3 ≤ l.length → ∃ x ∈ l, x ∉ S := by
    intro l hnd hlen
    apply Classical.byContradiction; intro h
    have hsub : ∀ x ∈ l, x ∈ S := fun x hx => by
      by_cases hm : x ∈ S; exact hm; exact absurd ⟨x, hx, hm⟩ h
    have hle : l.length ≤ S.length := by
      have haux : ∀ (xs ys : List (Fin 16)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
        intro xs; induction xs with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons x rs ih =>
          intro ys hnd' hsub'
          rw [List.nodup_cons] at hnd'
          let ys' := ys.filter (fun y => decide (y ≠ x))
          have hsub_rs : ∀ r ∈ rs, r ∈ ys' := fun r hr =>
            List.mem_filter.mpr ⟨hsub' r (List.Mem.tail x hr), decide_eq_true (fun heq => hnd'.1 (heq ▸ hr))⟩
          have hxys : x ∈ ys := hsub' x (List.Mem.head rs)
          have hlt : ys'.length < ys.length := by
            have hdrop : ∀ (zs : List (Fin 16)), x ∈ zs → (zs.filter (fun y => decide (y ≠ x))).length < zs.length := by
              intro zs; induction zs with
              | nil => intro h; cases h
              | cons z rzs ihz =>
                intro hmem; simp only [List.filter_cons, List.length_cons]
                rcases List.mem_cons.mp hmem with rfl | hr
                · have hdec : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
                  rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have := List.length_filter_le (fun y => decide (y ≠ x)) rzs; omega
                · have := ihz hr; by_cases hzx : z = x
                  · have hdec : decide (z ≠ x) = false := decide_eq_false (fun h => h hzx)
                    rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                  · have hdec : decide (z ≠ x) = true := decide_eq_true hzx
                    rw [hdec]; simp only [↓reduceIte, List.length_cons]; omega
            exact hdrop ys hxys
          have := ih ys' hnd'.2 hsub_rs
          simp only [List.length_cons]; omega
      exact haux l S hnd hsub
    omega
  -- Survive at least one vertex in L1={1,2,3,4}, L2={5,6,7}, A={8,9,10}, B={11,12,13}
  have hL1 : ∃ x ∈ ([1, 2, 3, 4] : List (Fin 16)), x ∉ S := hex_not_mem [1, 2, 3, 4] (by decide) (by decide)
  have hL2 : ∃ x ∈ ([5, 6, 7] : List (Fin 16)), x ∉ S := hex_not_mem [5, 6, 7] (by decide) (by decide)
  have hA  : ∃ x ∈ ([8, 9, 10] : List (Fin 16)), x ∉ S := hex_not_mem [8, 9, 10] (by decide) (by decide)
  have hB  : ∃ x ∈ ([11, 12, 13] : List (Fin 16)), x ∉ S := hex_not_mem [11, 12, 13] (by decide) (by decide)
  rcases hL1 with ⟨x1, hx1m, hx1S⟩
  rcases hL2 with ⟨x2, hx2m, hx2S⟩
  rcases hA  with ⟨xA, hxAm, hxAS⟩
  rcases hB  with ⟨xB, hxBm, hxBS⟩
  have hA_info : ∀ x : Fin 16, x ∈ ([8, 9, 10] : List (Fin 16)) →
      x ∈ ([8, 9, 10, 11, 12, 13, 14] : List (Fin 16)) ∧ G16_ttf.adj 5 x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hB_info : ∀ x : Fin 16, x ∈ ([11, 12, 13] : List (Fin 16)) →
      x ∈ ([8, 9, 10, 11, 12, 13, 14] : List (Fin 16)) ∧ G16_ttf.adj 6 x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hL3_notA_adj_A : ∀ b x : Fin 16, b ∈ ([8, 9, 10, 11, 12, 13, 14] : List (Fin 16)) →
      b ∉ ([8, 9, 10] : List (Fin 16)) → x ∈ ([8, 9, 10] : List (Fin 16)) → G16_ttf.adj b x := by
    intro b x hb hbn hx
    have hxp : g16Part x = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
    have hbp : g16Part b = 6 ∨ g16Part b = 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hbn
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hbn
      · exact absurd (Or.inr (Or.inl rfl)) hbn
      · exact absurd (Or.inr (Or.inr rfl)) hbn
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    change g16PartAdj (g16Part b) (g16Part x) = true; rw [hxp]
    rcases hbp with h | h <;> rw [h] <;> decide
  have h0_L1 : ∀ x : Fin 16, x ∈ ([1, 2, 3, 4] : List (Fin 16)) → G16_ttf.adj 0 x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hrest_A : ∀ z x : Fin 16, z ≠ 0 → z ∉ ([1, 2, 3, 4] : List (Fin 16)) →
      z ∉ ([5, 6, 7] : List (Fin 16)) → z ∉ ([8, 9, 10] : List (Fin 16)) →
      x ∈ ([8, 9, 10] : List (Fin 16)) → G16_ttf.adj z x := by
    intro z x hz0 hz1 hz2 hzA hx
    have hxp : g16Part x = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
    have hzp : g16Part z = 6 ∨ g16Part z = 7 ∨ g16Part z = 8 := by
      rcases fin16_cases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hz0
      · exact absurd (by decide) hz1
      · exact absurd (by decide) hz1
      · exact absurd (by decide) hz1
      · exact absurd (by decide) hz1
      · exact absurd (by decide) hz2
      · exact absurd (by decide) hz2
      · exact absurd (by decide) hz2
      · exact absurd (by decide) hzA
      · exact absurd (by decide) hzA
      · exact absurd (by decide) hzA
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    change g16PartAdj (g16Part z) (g16Part x) = true; rw [hxp]
    rcases hzp with h | h | h <;> rw [h] <;> decide
  -- Bridge between L2 and L3 avoiding S: pick (b2, b3) with b2 ∈ L2\S, b3 ∈ L3\S, b2 ~ b3
  have hbridge : ∃ b2 b3 : Fin 16, b2 ∈ ([5, 6, 7] : List (Fin 16)) ∧ b3 ∈ ([8, 9, 10, 11, 12, 13, 14] : List (Fin 16)) ∧
      b2 ∉ S ∧ b3 ∉ S ∧ G16_ttf.adj b2 b3 := by
    by_cases h5 : (5 : Fin 16) ∉ S
    · exact ⟨5, xA, by decide, (hA_info xA hxAm).1, h5, hxAS, (hA_info xA hxAm).2⟩
    · by_cases h6 : (6 : Fin 16) ∉ S
      · exact ⟨6, xB, by decide, (hB_info xB hxBm).1, h6, hxBS, (hB_info xB hxBm).2⟩
      · have h5S : (5 : Fin 16) ∈ S := Classical.not_not.mp h5
        have h6S : (6 : Fin 16) ∈ S := Classical.not_not.mp h6
        have honly56 : ∀ z : Fin 16, z ∈ S → z = 5 ∨ z = 6 := by
          intro z hz
          apply Classical.byContradiction; intro hne
          have h3 : ([5, 6, z] : List (Fin 16)).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
            · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h; exact absurd h (by decide); exact hne (Or.inl h.symm)
            · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              exact hne (Or.inr h.symm)
          have := hex_not_mem [5, 6, z] h3 (by simp)
          rcases this with ⟨w, hwm, hwS⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
          rcases hwm with rfl | rfl | rfl
          · exact hwS h5S
          · exact hwS h6S
          · exact hwS hz
        have h7S : (7 : Fin 16) ∉ S := fun h => by rcases honly56 7 h with h' | h' <;> cases h'
        have h14S : (14 : Fin 16) ∉ S := fun h => by rcases honly56 14 h with h' | h' <;> cases h'
        exact ⟨7, 14, by decide, by decide, h7S, h14S, by decide⟩
  rcases hbridge with ⟨b2, b3, hb2m, hb3m, hb2S, hb3S, hb23⟩
  -- Every surviving vertex reaches `b2` avoiding `S`!
  have hreach_b2 : ∀ z : Fin 16, z ∉ S → WalkAvoid G16_ttf S z b2 := fun z hzS => by
    have hL2_adj : ∀ p q : Fin 16, p ∈ ([5, 6, 7] : List (Fin 16)) → q ∈ ([5, 6, 7] : List (Fin 16)) →
        p ≠ q → G16_ttf.adj p q := by
      intro p q hp hq hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · decide
      · exact absurd rfl hne
      · decide
      · decide
      · decide
      · exact absurd rfl hne
    have hL1_L2 : ∀ p q : Fin 16, p ∈ ([1, 2, 3, 4] : List (Fin 16)) → q ∈ ([5, 6, 7] : List (Fin 16)) →
        G16_ttf.adj p q := by
      intro p q hp hq
      have hpp : g16Part p = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl
      have hqp : g16Part q = 2 ∨ g16Part q = 3 ∨ g16Part q = 4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      change g16PartAdj (g16Part p) (g16Part q) = true; rw [hpp]
      rcases hqp with h | h | h <;> rw [h] <;> decide
    have hAB_adj : ∀ p q : Fin 16, p ∈ ([8, 9, 10] : List (Fin 16)) → q ∈ ([11, 12, 13] : List (Fin 16)) →
        G16_ttf.adj p q := by
      intro p q hp hq
      have hpp : g16Part p = 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl
      have hqp : g16Part q = 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl
      change g16PartAdj (g16Part p) (g16Part q) = true; rw [hpp, hqp]; decide
    have hb3_to_xA : WalkAvoid G16_ttf S b3 xA := by
      by_cases hA3 : b3 ∈ ([8, 9, 10] : List (Fin 16))
      · exact .step hb3S (hAB_adj b3 xB hA3 hxBm) (.step hxBS (G16_ttf.symm (hAB_adj xA xB hxAm hxBm)) (.refl hxAS))
      · exact .step hb3S (hL3_notA_adj_A b3 xA hb3m hA3 hxAm) (.refl hxAS)
    have hxA_to_b2 : WalkAvoid G16_ttf S xA b2 :=
      hwalk_trans (hwalk_symm hb3_to_xA) (.step hb3S (G16_ttf.symm hb23) (.refl hb2S))
    by_cases hz0 : z = 0
    · subst hz0
      exact .step hzS (h0_L1 x1 hx1m) (.step hx1S (hL1_L2 x1 b2 hx1m hb2m) (.refl hb2S))
    · by_cases hz1 : z ∈ ([1, 2, 3, 4] : List (Fin 16))
      · exact .step hzS (hL1_L2 z b2 hz1 hb2m) (.refl hb2S)
      · by_cases hz2 : z ∈ ([5, 6, 7] : List (Fin 16))
        · by_cases heq : z = b2
          · subst heq; exact .refl hzS
          · exact .step hzS (hL2_adj z b2 hz2 hb2m heq) (.refl hb2S)
        · by_cases hzA : z ∈ ([8, 9, 10] : List (Fin 16))
          · exact hwalk_trans (.step hzS (hAB_adj z xB hzA hxBm)
              (.step hxBS (G16_ttf.symm (hAB_adj xA xB hxAm hxBm)) (.refl hxAS))) hxA_to_b2
          · exact hwalk_trans (.step hzS (hrest_A z xA hz0 hz1 hz2 hzA hxAm) (.refl hxAS)) hxA_to_b2
  exact hwalk_trans (hreach_b2 u hu) (hwalk_symm (hreach_b2 v hv))

/-! ## 2. Explicit 7-Orbit Automorphisms of `G16_ttf` -/

private def g16IsoOfInvol (f : Fin 16 → Fin 16)
    (hinv : ∀ x : Fin 16, f (f x) = x)
    (hadj : ∀ u v : Fin 16, g16AdjBool (f u) (f v) = g16AdjBool u v) :
    GraphIso G16_ttf G16_ttf where
  toFun := f
  invFun := f
  left_inv := hinv
  right_inv := hinv
  map_adj := fun {u v} h => by change g16AdjBool (f u) (f v) = true; rw [hadj]; exact h
  inv_adj := fun {u v} h => by change g16AdjBool (f u) (f v) = true; rw [hadj]; exact h

private def g16Swap (a b : Fin 16) (x : Fin 16) : Fin 16 :=
  if x = a then b else if x = b then a else x

private def g16SwapAB (x : Fin 16) : Fin 16 :=
  match x.val with
  | 5 => 6 | 6 => 5
  | 8 => 11 | 9 => 12 | 10 => 13
  | 11 => 8 | 12 => 9 | 13 => 10
  | _ => x

private theorem g16Swap_invol (a b : Fin 16) (x : Fin 16) :
    g16Swap a b (g16Swap a b x) = x := by
  unfold g16Swap
  by_cases h1 : x = a
  · rw [h1]; by_cases h2 : b = a <;> simp [h2]
  · by_cases h2 : x = b
    · rw [h2]; simp
    · simp [h1, h2]

private theorem g16Swap_samePart_adj (a b : Fin 16) (hab : g16Part a = g16Part b) :
    ∀ u v : Fin 16, g16AdjBool (g16Swap a b u) (g16Swap a b v) = g16AdjBool u v := by
  have hpart : ∀ x : Fin 16, g16Part (g16Swap a b x) = g16Part x := fun x => by
    unfold g16Swap
    by_cases h1 : x = a
    · subst h1; simp only [↓reduceIte]; exact hab.symm
    · by_cases h2 : x = b
      · subst h2; simp only [h1, ↓reduceIte]; exact hab
      · simp only [h1, h2, ↓reduceIte]
  intro u v; unfold g16AdjBool; rw [hpart u, hpart v]

private theorem g16SwapAB_invol (x : Fin 16) : g16SwapAB (g16SwapAB x) = x := by
  rcases fin16_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def g16PartSwapAB (p : Fin 9) : Fin 9 :=
  match p.val with | 2 => 3 | 3 => 2 | 5 => 6 | 6 => 5 | _ => p

private theorem g16SwapAB_adj : ∀ u v : Fin 16, g16AdjBool (g16SwapAB u) (g16SwapAB v) = g16AdjBool u v := by
  have hpart : ∀ x : Fin 16, g16Part (g16SwapAB x) = g16PartSwapAB (g16Part x) := by decide
  have hpadj : ∀ p q : Fin 9, g16PartAdj (g16PartSwapAB p) (g16PartSwapAB q) = g16PartAdj p q := by decide
  intro u v; unfold g16AdjBool; rw [hpart u, hpart v, hpadj]

/-- Every vertex of `G16_ttf` lies in the automorphism orbit of one of the 7 representatives
`{0, 1, 5, 7, 8, 14, 15}`. -/
theorem g16_orbit_rep (r : Fin 16) :
    ∃ r0 : Fin 16, (r0 = 0 ∨ r0 = 1 ∨ r0 = 5 ∨ r0 = 7 ∨ r0 = 8 ∨ r0 = 14 ∨ r0 = 15) ∧
      ∃ iso : GraphIso G16_ttf G16_ttf, iso.toFun r0 = r := by
  let idIso : GraphIso G16_ttf G16_ttf := g16IsoOfInvol id (fun _ => rfl) (fun _ _ => rfl)
  let s12 := g16IsoOfInvol (g16Swap 1 2) (g16Swap_invol 1 2) (g16Swap_samePart_adj 1 2 rfl)
  let s13 := g16IsoOfInvol (g16Swap 1 3) (g16Swap_invol 1 3) (g16Swap_samePart_adj 1 3 rfl)
  let s14 := g16IsoOfInvol (g16Swap 1 4) (g16Swap_invol 1 4) (g16Swap_samePart_adj 1 4 rfl)
  let sAB := g16IsoOfInvol g16SwapAB g16SwapAB_invol g16SwapAB_adj
  let s89 := g16IsoOfInvol (g16Swap 8 9) (g16Swap_invol 8 9) (g16Swap_samePart_adj 8 9 rfl)
  let s8_10 := g16IsoOfInvol (g16Swap 8 10) (g16Swap_invol 8 10) (g16Swap_samePart_adj 8 10 rfl)
  let compIso (f g : GraphIso G16_ttf G16_ttf) : GraphIso G16_ttf G16_ttf := {
    toFun := fun x => f.toFun (g.toFun x)
    invFun := fun x => g.invFun (f.invFun x)
    left_inv := fun x => by simp [f.left_inv, g.left_inv]
    right_inv := fun x => by simp [f.right_inv, g.right_inv]
    map_adj := fun h => f.map_adj (g.map_adj h)
    inv_adj := fun h => g.inv_adj (f.inv_adj h)
  }
  rcases fin16_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, idIso, rfl⟩
  · exact ⟨1, by decide, idIso, rfl⟩
  · exact ⟨1, by decide, s12, by decide⟩
  · exact ⟨1, by decide, s13, by decide⟩
  · exact ⟨1, by decide, s14, by decide⟩
  · exact ⟨5, by decide, idIso, rfl⟩
  · exact ⟨5, by decide, sAB, by decide⟩
  · exact ⟨7, by decide, idIso, rfl⟩
  · exact ⟨8, by decide, idIso, rfl⟩
  · exact ⟨8, by decide, s89, by decide⟩
  · exact ⟨8, by decide, s8_10, by decide⟩
  · exact ⟨8, by decide, sAB, by decide⟩
  · exact ⟨8, by decide, compIso sAB s89, by decide⟩
  · exact ⟨8, by decide, compIso sAB s8_10, by decide⟩
  · exact ⟨14, by decide, idIso, rfl⟩
  · exact ⟨15, by decide, idIso, rfl⟩

/-! ## 3. Universal Layered Delivery Helpers for Analytic Class-0 Proofs -/

/-- Pebbles delivered to target `v` from initial `b` pebbles on `v`, middle layer `X` with
`p` pairs and `o` odd piles, and `q` external pairs adjacent to every vertex of `X`. -/
def dto (b p o q : Nat) : Nat :=
  b + p + min q o + (q - min q o) / 2

/-- Minimal external pairs `q` needed for `dto b p o q ≥ 2`. -/
def need2 (b p o : Nat) : Nat :=
  if 2 ≤ b + p then 0
  else if b + p = 1 then (if 1 ≤ o then 1 else 2)
  else if 2 ≤ o then 2
  else if o = 1 then 3
  else 4

private theorem dto_ge2_of_need2 (b p o q : Nat) (h : need2 b p o ≤ q) :
    2 ≤ dto b p o q := by
  unfold dto need2 at *
  split at h
  · omega
  · split at h
    · split at h <;> omega
    · split at h
      · omega
      · split at h <;> omega

private theorem dto_le3_linear (b p o q : Nat) (h : dto b p o q ≤ 3) :
    2 * (b + p) + q + min q o ≤ 7 := by
  unfold dto at h; omega

/-- Restrict a board to a vertex list `S`. -/
private def restrictBoard {V : Type} [DecidableEq V] (S : List V) (B : Board V) : Board V :=
  fun v => if v ∈ S then B v else 0

private theorem restrictBoard_le {V : Type} [DecidableEq V] (S : List V) (B : Board V) :
    leBoard (restrictBoard S B) B := fun v => by
  unfold restrictBoard
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem restrictBoard_disj_le {V : Type} [DecidableEq V] (S₁ S₂ : List V)
    (hdisj : ∀ x ∈ S₁, x ∉ S₂) (B : Board V) :
    leBoard (addBoard (restrictBoard S₁ B) (restrictBoard S₂ B)) B := fun v => by
  unfold addBoard restrictBoard
  by_cases h1 : v ∈ S₁
  · have h2 : v ∉ S₂ := hdisj v h1
    simp only [h1, h2, ↓reduceIte, Nat.add_zero]; exact Nat.le_refl _
  · by_cases h2 : v ∈ S₂
    · simp only [h1, h2, ↓reduceIte, Nat.zero_add]; exact Nat.le_refl _
    · simp only [h1, h2, ↓reduceIte, Nat.add_zero]; exact Nat.zero_le _

/-- Split `q1 + q2` pairs from a vertex list `Y` into two disjoint subboards `s1, s2`
supported on `Y` with `addBoard s1 s2 ≤ restrictBoard Y B`. -/
private theorem split_pairs_on_list {V : Type} [DecidableEq V] (Y : List V) (hYnd : Y.Nodup)
    (B : Board V) (q1 q2 : Nat) (hq : q1 + q2 ≤ total Y (fun y => B y / 2)) :
    ∃ s1 s2 : Board V,
      leBoard (addBoard s1 s2) (restrictBoard Y B) ∧
      (∀ v, 0 < s1 v → v ∈ Y) ∧ (∀ v, 0 < s2 v → v ∈ Y) ∧
      q1 ≤ total Y (fun y => s1 y / 2) ∧ q2 ≤ total Y (fun y => s2 y / 2) := by
  induction Y generalizing q1 q2 with
  | nil =>
    simp only [total_nil] at hq
    refine ⟨fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _,
      fun _ h => by dsimp only at h; omega, fun _ h => by dsimp only at h; omega, by omega, by omega⟩
  | cons y rest ih =>
    rw [List.nodup_cons] at hYnd
    rw [total_cons] at hq
    let ky := B y / 2
    let a1 := min q1 ky
    let a2 := min q2 (ky - a1)
    have hrem : (q1 - a1) + (q2 - a2) ≤ total rest (fun z => B z / 2) := by dsimp only [ky, a1, a2]; omega
    rcases ih hYnd.2 (q1 - a1) (q2 - a2) hrem with ⟨r1, r2, hle_r, hsupp1, hsupp2, hq1r, hq2r⟩
    let s1 : Board V := addBoard (single y (2 * a1)) r1
    let s2 : Board V := addBoard (single y (2 * a2)) r2
    have hry1 : r1 y = 0 := by by_cases h : r1 y = 0; exact h; exact absurd (hsupp1 y (by omega)) hYnd.1
    have hry2 : r2 y = 0 := by by_cases h : r2 y = 0; exact h; exact absurd (hsupp2 y (by omega)) hYnd.1
    refine ⟨s1, s2, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; dsimp only [s1, s2, addBoard, single, restrictBoard]
      by_cases hvy : v = y
      · subst hvy; simp only [List.mem_cons, true_or, ↓reduceIte, hry1, hry2, Nat.add_zero]
        dsimp only [ky, a1, a2]; omega
      · simp only [hvy, ↓reduceIte, Nat.zero_add]
        have hlv := hle_r v; dsimp only [addBoard, restrictBoard] at hlv
        by_cases hvr : v ∈ rest
        · simp only [List.mem_cons, hvy, hvr, or_true, ↓reduceIte] at hlv ⊢; exact hlv
        · simp only [List.mem_cons, hvy, hvr, or_self, ↓reduceIte] at hlv ⊢; exact hlv
    · intro v hv; dsimp only [s1, addBoard, single] at hv
      by_cases hvy : v = y
      · subst hvy; exact List.Mem.head rest
      · simp only [hvy, ↓reduceIte, Nat.zero_add] at hv; exact List.Mem.tail y (hsupp1 v hv)
    · intro v hv; dsimp only [s2, addBoard, single] at hv
      by_cases hvy : v = y
      · subst hvy; exact List.Mem.head rest
      · simp only [hvy, ↓reduceIte, Nat.zero_add] at hv; exact List.Mem.tail y (hsupp2 v hv)
    · rw [total_cons]
      have hy1 : s1 y / 2 = a1 := by dsimp only [s1, addBoard, single]; simp [hry1]
      have hrest1 : total rest (fun z => s1 z / 2) = total rest (fun z => r1 z / 2) :=
        total_congr (fun z hz => by
          have hzy : z ≠ y := fun h => hYnd.1 (h ▸ hz)
          dsimp only [s1, addBoard, single]; simp [hzy])
      rw [hy1, hrest1]; omega
    · rw [total_cons]
      have hy2 : s2 y / 2 = a2 := by dsimp only [s2, addBoard, single]; simp [hry2]
      have hrest2 : total rest (fun z => s2 z / 2) = total rest (fun z => r2 z / 2) :=
        total_congr (fun z hz => by
          have hzy : z ≠ y := fun h => hYnd.1 (h ▸ hz)
          dsimp only [s2, addBoard, single]; simp [hzy])
      rw [hy2, hrest2]; omega

/-- Push `m` pebbles from a source board `sY` (supported on `Y`) to an arbitrary target
distribution `D` supported on `X` with `total X D = m`, when every `y ∈ Y` is adjacent to
every `x ∈ X` and `m ≤ total Y (fun y => sY y / 2)`. -/
private theorem reach_push_complete_bipartite {V : Type} [DecidableEq V] (G : Graph V)
    (Y X : List V) (hYnd : Y.Nodup) (hXnd : X.Nodup)
    (hadj : ∀ y ∈ Y, ∀ x ∈ X, G.adj y x)
    (sY : Board V) (D : Board V) (hDsupp : ∀ v, 0 < D v → v ∈ X)
    (hm : total X D ≤ total Y (fun y => sY y / 2)) :
    ∃ E : Board V, Reach G sY E ∧ leBoard D E := by
  induction X generalizing sY D with
  | nil =>
    refine ⟨sY, .refl sY, fun v => ?_⟩
    by_cases h : D v = 0; · omega
    · exact absurd (hDsupp v (by omega)) (by simp)
  | cons x rest ih =>
    rw [List.nodup_cons] at hXnd
    rw [total_cons] at hm
    have hsplit_Y : ∀ (L : List V), L.Nodup → (∀ y ∈ L, G.adj y x) →
        ∀ (S : Board V) (k : Nat), k ≤ total L (fun y => S y / 2) →
        ∃ S1 S2 : Board V, leBoard (addBoard S1 S2) S ∧
          (∀ y ∈ L, S2 y / 2 = S y / 2 - S1 y / 2) ∧
          total L (fun y => S1 y / 2) = k ∧
          ∃ E1 : Board V, Reach G S1 E1 ∧ leBoard (single x k) E1 := by
      intro L; induction L with
      | nil =>
        intro _ _ S k hk; simp only [total_nil] at hk
        have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨fun _ => 0, S, fun v => by simp [addBoard],
          (fun _ h => by cases h), rfl, ⟨fun _ => 0, Reach.refl _, fun v => by unfold single; split <;> omega⟩⟩
      | cons y rL ihL =>
        intro hLnd hLadj S k hk
        rw [List.nodup_cons] at hLnd; rw [total_cons] at hk
        let take_y := min k (S y / 2)
        have hrem : k - take_y ≤ total rL (fun z => S z / 2) := by dsimp only [take_y]; omega
        let S_r : Board V := fun v => if v = y then 0 else S v
        have hSr_tot : total rL (fun z => S_r z / 2) = total rL (fun z => S z / 2) :=
          total_congr (fun z hz => by
            have hzy : z ≠ y := fun h => hLnd.1 (h ▸ hz)
            dsimp only [S_r]; simp [hzy])
        rcases ihL hLnd.2 (fun z hz => hLadj z (List.Mem.tail y hz)) S_r (k - take_y) (by omega) with
          ⟨R1, R2, hRle, hRdiv, hRtot, ER1, hER1, hER1le⟩
        have hR1y : R1 y = 0 := by
          have := hRle y; dsimp only [addBoard, S_r] at this; simp at this; omega
        have hR2y : R2 y = 0 := by
          have := hRle y; dsimp only [addBoard, S_r] at this; simp at this; omega
        let S1 := addBoard (single y (2 * take_y)) R1
        let S2 := addBoard (single y (S y - 2 * take_y)) R2
        refine ⟨S1, S2, ?_, ?_, ?_, ?_⟩
        · intro v; dsimp only [S1, S2, addBoard, single]
          by_cases hvy : v = y
          · subst hvy; simp only [↓reduceIte, hR1y, hR2y, Nat.add_zero]; dsimp only [take_y]; omega
          · simp only [hvy, ↓reduceIte, Nat.zero_add]
            have := hRle v; dsimp only [addBoard, S_r] at this; simp only [hvy, ↓reduceIte] at this; exact this
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzr
          · dsimp only [S1, S2, addBoard, single]; simp only [↓reduceIte, hR1y, hR2y, Nat.add_zero]
            dsimp only [take_y]; omega
          · have hzy : z ≠ y := fun h => hLnd.1 (h ▸ hzr)
            have h1 := hRdiv z hzr
            dsimp only [S1, S2, addBoard, single, S_r] at h1 ⊢; simp only [hzy, ↓reduceIte, Nat.zero_add] at h1 ⊢; exact h1
        · rw [total_cons]
          have hy1 : S1 y / 2 = take_y := by dsimp only [S1, addBoard, single]; simp [hR1y]
          have hr1 : total rL (fun z => S1 z / 2) = total rL (fun z => R1 z / 2) :=
            total_congr (fun z hz => by
              have hzy : z ≠ y := fun h => hLnd.1 (h ▸ hz)
              dsimp only [S1, addBoard, single]; simp [hzy])
          rw [hy1, hr1, hRtot]; dsimp only [take_y]; omega
        · refine ⟨addBoard (single x take_y) ER1,
            reach_add G (reach_edge_push G (hLadj y (List.Mem.head rL)) take_y) hER1, ?_⟩
          intro v; dsimp only [addBoard, single]
          by_cases hvx : v = x
          · subst hvx; simp only [↓reduceIte]; have := hER1le v; simp only [single, ↓reduceIte] at this
            dsimp only [take_y]; omega
          · simp only [hvx, ↓reduceIte]; exact Nat.zero_le _
    rcases hsplit_Y Y hYnd (fun y hy => hadj y hy x (List.Mem.head rest)) sY (D x) (by omega) with
      ⟨S1, S2, hSle, hS2div, hS1tot, E1, hr1, hE1le⟩
    let Drest : Board V := fun v => if v = x then 0 else D v
    have hDrest_supp : ∀ v, 0 < Drest v → v ∈ rest := fun v hv => by
      dsimp only [Drest] at hv
      by_cases hvx : v = x
      · simp [hvx] at hv
      · simp only [hvx, ↓reduceIte] at hv
        rcases List.mem_cons.mp (hDsupp v hv) with rfl | hvr
        · exact absurd rfl hvx
        · exact hvr
    have hDrest_tot : total rest Drest = total rest D :=
      total_congr (fun z hz => by
        have hzx : z ≠ x := fun h => hXnd.1 (h ▸ hz)
        dsimp only [Drest]; simp [hzx])
    have hS2_tot : total rest Drest ≤ total Y (fun y => S2 y / 2) := by
      rw [hDrest_tot]
      have hsum_eq : total Y (fun y => S1 y / 2) + total Y (fun y => S2 y / 2) = total Y (fun y => sY y / 2) := by
        rw [← total_add]
        apply total_congr; intro y hy
        have hd := hS2div y hy
        have hle1 : S1 y / 2 ≤ sY y / 2 := by
          have := hSle y; dsimp only [addBoard] at this; omega
        omega
      omega
    rcases ih hXnd.2 (fun y hy z hz => hadj y hy z (List.Mem.tail x hz)) S2 Drest hDrest_supp hS2_tot with
      ⟨E2, hr2, hE2le⟩
    rcases reach_mono G hSle (reach_add G hr1 hr2) with ⟨E, hrE, hEle⟩
    refine ⟨E, hrE, fun v => ?_⟩
    have hv := hEle v; dsimp only [addBoard] at hv
    by_cases hvx : v = x
    · subst hvx; have h1 := hE1le v; simp only [single, ↓reduceIte] at h1; omega
    · have h2 := hE2le v; dsimp only [Drest] at h2; simp only [hvx, ↓reduceIte] at h2; omega

/-- **Universal Layered Delivery Lemma (`star_layer_deliver`):**
Given a target vertex `v`, a nonempty middle layer `X` (`v ∉ X`, all adjacent to `v`),
and an external supply board `sY` supported on `Y` (all adjacent to all of `X`) with
`q ≤ total Y (fun y => sY y / 2)`, the board `single v (B v) + restrictBoard X B + sY`
delivers `dto (B v) pX oX q` pebbles to `v`. -/
private theorem star_layer_deliver {V : Type} [DecidableEq V] (G : Graph V)
    (v : V) (X Y : List V) (hXnd : X.Nodup) (hYnd : Y.Nodup)
    (hXne : X ≠ [])
    (hXv : ∀ x ∈ X, G.adj x v) (hYX : ∀ y ∈ Y, ∀ x ∈ X, G.adj y x)
    (B sY : Board V) (q : Nat) (hq : q ≤ total Y (fun y => sY y / 2)) :
    Delivers G (addBoard (single v (B v)) (addBoard (restrictBoard X B) sY)) v
      (dto (B v) (total X (fun x => B x / 2)) (total X (fun x => B x % 2)) q) := by
  let Xodd := X.filter (fun x => decide (B x % 2 = 1))
  have hXodd_nd : Xodd.Nodup := nodup_filter _ hXnd
  have hXodd_len : Xodd.length = total X (fun x => B x % 2) := by
    have haux : ∀ l : List V, (l.filter (fun x => decide (B x % 2 = 1))).length = total l (fun x => B x % 2) := by
      intro l; induction l with
      | nil => rfl
      | cons x rs ih =>
        simp only [List.filter_cons, total_cons]
        by_cases ho : B x % 2 = 1
        · simp only [ho, decide_true, ↓reduceIte, List.length_cons]; omega
        · have h0 : B x % 2 = 0 := by omega
          have hdec : decide (0 = 1) = false := rfl
          rw [h0, hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    exact haux X
  let t := min q (total X (fun x => B x % 2))
  let chosenOdd := Xodd.take t
  have hco_nd : chosenOdd.Nodup := by
    have htake : ∀ {l : List V} {k : Nat}, l.Nodup → (l.take k).Nodup := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons a rs ih =>
        intro k hnd; cases k with
        | zero => simp
        | succ k' =>
          rw [List.nodup_cons] at hnd; simp only [List.take_succ_cons, List.nodup_cons]
          exact ⟨fun h => hnd.1 (List.mem_of_mem_take h), ih hnd.2⟩
    exact htake hXodd_nd
  have hco_len : chosenOdd.length = t := by
    dsimp only [chosenOdd]; rw [List.length_take, hXodd_len]; dsimp only [t]; omega
  rcases List.exists_cons_of_ne_nil hXne with ⟨x0, restX, hXeq⟩
  have hx0X : x0 ∈ X := hXeq ▸ List.Mem.head restX
  let D : Board V := fun u => (if u ∈ chosenOdd then 1 else 0) + (if u = x0 then q - t else 0)
  have hDsupp : ∀ u, 0 < D u → u ∈ X := fun u hu => by
    dsimp only [D] at hu
    by_cases h1 : u ∈ chosenOdd
    · exact (List.mem_filter.mp (List.mem_of_mem_take h1)).1
    · simp only [h1, ↓reduceIte, Nat.zero_add] at hu
      by_cases h2 : u = x0
      · subst h2; exact hx0X
      · simp [h2] at hu
  have hDtot : total X D = q := by
    dsimp only [D]; rw [total_add, total_ite_eq hXnd hx0X (q - t)]
    have hco_tot : total X (fun u => if u ∈ chosenOdd then 1 else 0) = chosenOdd.length := by
      have hsub : ∀ u ∈ chosenOdd, u ∈ X := fun u hu => (List.mem_filter.mp (List.mem_of_mem_take hu)).1
      have haux : ∀ (l : List V), l.Nodup → (∀ u ∈ chosenOdd, u ∈ l) →
          total l (fun u => if u ∈ chosenOdd then 1 else 0) = chosenOdd.length := by
        intro l hnd hsub'
        let fl := l.filter (fun u => decide (u ∈ chosenOdd))
        have hfl_eq : total l (fun u => if u ∈ chosenOdd then 1 else 0) = fl.length := by
          clear hnd hsub'; induction l with
          | nil => rfl
          | cons a rs ih =>
            simp only [total_cons, fl, List.filter_cons]
            by_cases ha : a ∈ chosenOdd
            · simp only [ha, decide_true, ↓reduceIte, List.length_cons]; omega
            · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
        rw [hfl_eq]
        have hperm := total_nodup_perm_eq fl chosenOdd (nodup_filter _ hnd) hco_nd
          (fun u => by
            simp only [fl, List.mem_filter, decide_eq_true_eq]
            exact ⟨fun h => h.2, fun h => ⟨hsub' u h, h⟩⟩) (fun _ => 1)
        simp only [total_const, Nat.mul_one] at hperm; exact hperm
      exact haux X hXnd hsub
    rw [hco_tot, hco_len]; dsimp only [t]; omega
  rcases reach_push_complete_bipartite G Y X hYnd hXnd hYX sY D hDsupp (by omega) with ⟨EY, hrY, hEYle⟩
  -- Now push all pairs from `X` directly to `v`
  have hpushX : ∀ (L : List V), L.Nodup → (∀ x ∈ L, G.adj x v) →
      ∀ (C : Board V), ∃ E : Board V, Reach G C E ∧
        total L (fun x => C x / 2) ≤ E v := by
    intro L; induction L with
    | nil => intro _ _ C; exact ⟨C, .refl C, Nat.zero_le _⟩
    | cons x rs ih =>
      intro hnd hadjL C; rw [List.nodup_cons] at hnd; rw [total_cons]
      let C1 := single x (2 * (C x / 2))
      let C2 : Board V := fun u => if u = x then 0 else C u
      have hCle : leBoard (addBoard C1 C2) C := fun u => by
        dsimp only [addBoard, C1, C2, single]
        by_cases hux : u = x; subst hux; simp; omega; simp [hux]
      have hr1 := reach_edge_push G (hadjL x (List.Mem.head rs)) (C x / 2)
      rcases ih hnd.2 (fun z hz => hadjL z (List.Mem.tail x hz)) C2 with ⟨E2, hr2, hE2⟩
      have hC2_tot : total rs (fun z => C2 z / 2) = total rs (fun z => C z / 2) :=
        total_congr (fun z hz => by
          have hzx : z ≠ x := fun h => hnd.1 (h ▸ hz)
          dsimp only [C2]; simp [hzx])
      rcases reach_mono G hCle (reach_add G hr1 hr2) with ⟨E, hrE, hEle⟩
      refine ⟨E, hrE, ?_⟩
      have hv := hEle v; dsimp only [addBoard, single] at hv; simp only [↓reduceIte] at hv; omega
  let BX := addBoard (restrictBoard X B) D
  rcases hpushX X hXnd hXv BX with ⟨EX, hrX, hEXv⟩
  have hBX_pairs : total X (fun x => B x / 2) + t + (q - t) / 2 ≤ total X (fun x => BX x / 2) := by
    have hpt : ∀ x ∈ X, B x / 2 + (if x ∈ chosenOdd then 1 else 0) + (if x = x0 then (q - t) / 2 else 0) ≤ BX x / 2 := by
      intro x hx
      dsimp only [BX, addBoard, restrictBoard, D]
      simp only [hx, ↓reduceIte]
      by_cases hco : x ∈ chosenOdd
      · have hodd : B x % 2 = 1 := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hco)).2
        simp only [hco, ↓reduceIte]
        by_cases hx0 : x = x0
        · subst hx0; simp only [↓reduceIte]; omega
        · simp only [hx0, ↓reduceIte]; omega
      · simp only [hco, ↓reduceIte]
        by_cases hx0 : x = x0
        · subst hx0; simp only [↓reduceIte]; omega
        · simp only [hx0, ↓reduceIte]; omega
    have htot := total_le_total hpt
    rw [total_add, total_add, total_ite_eq hXnd hx0X ((q - t) / 2)] at htot
    have hco_tot : total X (fun u => if u ∈ chosenOdd then 1 else 0) = t := by
      have hsub : ∀ u ∈ chosenOdd, u ∈ X := fun u hu => (List.mem_filter.mp (List.mem_of_mem_take hu)).1
      have hfl_eq : ∀ l : List V, total l (fun u => if u ∈ chosenOdd then 1 else 0) =
          (l.filter (fun u => decide (u ∈ chosenOdd))).length := by
        intro l; induction l with
        | nil => rfl
        | cons a rs ih =>
          simp only [total_cons, List.filter_cons]
          by_cases ha : a ∈ chosenOdd
          · simp only [ha, decide_true, ↓reduceIte, List.length_cons]; omega
          · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
      rw [hfl_eq X]
      have hperm := total_nodup_perm_eq (X.filter (fun u => decide (u ∈ chosenOdd))) chosenOdd (nodup_filter _ hXnd) hco_nd
        (fun u => by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hsub u h, h⟩⟩) (fun _ => 1)
      simp only [total_const, Nat.mul_one] at hperm; rw [hperm, hco_len]
    rw [hco_tot] at htot; exact htot
  -- Combine: `single v (B v) + restrictBoard X B + sY →* single v (B v) + restrictBoard X B + EY ≥ single v (B v) + BX →* single v (B v) + EX`
  have hr_step1 : Reach G (addBoard (single v (B v)) (addBoard (restrictBoard X B) sY))
      (addBoard (single v (B v)) (addBoard (restrictBoard X B) EY)) :=
    reach_add_left G (single v (B v)) (reach_add_left G (restrictBoard X B) hrY)
  have hle_mid : leBoard (addBoard (single v (B v)) BX)
      (addBoard (single v (B v)) (addBoard (restrictBoard X B) EY)) := fun u => by
    dsimp only [BX, addBoard]; have := hEYle u; omega
  have hr_step2 : Reach G (addBoard (single v (B v)) BX) (addBoard (single v (B v)) EX) :=
    reach_add_left G (single v (B v)) hrX
  rcases reach_mono G hle_mid hr_step2 with ⟨Efinal, hr2, hEfinal⟩
  refine ⟨Efinal, reach_trans hr_step1 hr2, ?_⟩
  have hv := hEfinal v; dsimp only [addBoard, single] at hv; simp only [↓reduceIte] at hv
  unfold dto; dsimp only [t] at hBX_pairs ⊢; omega

/-! ## 4. Analytic Class-0 Proofs for All 7 Orbit Representatives of `G16_ttf` -/

private theorem g16_mass_eq (B : Board (Fin 16)) :
    mass G16_ttf B =
      B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 +
      B 8 + B 9 + B 10 + B 11 + B 12 + B 13 + B 14 + B 15 := by
  unfold mass; change total (List.finRange 16) B = _
  have hfr : List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hfr]; simp only [total_cons, total_nil]; omega

/-- Elementary lower bound: any single root `r` admits an unsolved board of mass `15`. -/
private theorem g16_root_lower (r : Fin 16) :
    0 < 16 → ∃ B : Board (Fin 16), mass G16_ttf B = 16 - 1 ∧ ¬ Delivers G16_ttf B r 1 := fun _ => by
  let B : Board (Fin 16) := fun v => if v = r then 0 else 1
  have hBm : mass G16_ttf B = 15 := by
    have h1 := total_ite_eq G16_ttf.nodup (G16_ttf.complete r) 1
    have hsplit : total G16_ttf.verts (fun v => B v + (if v = r then 1 else 0)) =
        total G16_ttf.verts (fun _ => 1) :=
      total_congr (fun v _ => by dsimp only [B]; by_cases h : v = r <;> simp [h])
    rw [total_add, h1, total_const] at hsplit
    have hlen : G16_ttf.verts.length = 16 := by decide
    unfold mass; omega
  refine ⟨B, hBm, ?_⟩
  rintro ⟨E, hr, hEr⟩
  have hstay : ∀ {X : Board (Fin 16)}, Reach G16_ttf B X → X = B := by
    intro X h; induction h with
    | refl => rfl
    | tail _ hs ih =>
      subst ih; rcases hs with ⟨u, _, _, hge, _, _, _⟩
      dsimp only [B] at hge; split at hge <;> omega
  rw [hstay hr] at hEr; simp [B] at hEr

/-- Elementary winning helpers for any unsolved board `B` at root `r` in `G16_ttf`. -/
private theorem g16_win_root {B : Board (Fin 16)} {r : Fin 16} (hns : ¬ Delivers G16_ttf B r 1) :
    B r = 0 := by
  by_cases h : B r = 0; exact h; exact absurd ⟨B, .refl B, by omega⟩ hns

private theorem g16_win_adj {B : Board (Fin 16)} {r u : Fin 16}
    (hns : ¬ Delivers G16_ttf B r 1) (hadj : G16_ttf.adj u r) : B u ≤ 1 := by
  by_cases h : B u ≤ 1; exact h
  exact absurd (delivers_of_walkLen G16_ttf (.step hadj (.refl r)) (by omega)) hns

private theorem g16_win_2path {B : Board (Fin 16)} {r u w : Fin 16}
    (hns : ¬ Delivers G16_ttf B r 1) (huw : G16_ttf.adj u w) (hwr : G16_ttf.adj w r) :
    B u ≤ 3 ∧ (2 ≤ B u → B w = 0) := by
  have hne : u ≠ w := fun h => G16_ttf.irrefl u (h ▸ huw)
  refine ⟨?_, ?_⟩
  · by_cases h : B u ≤ 3; exact h
    exact absurd (delivers_of_walkLen G16_ttf (.step huw (.step hwr (.refl r))) (by omega)) hns
  · intro hBu; by_cases h0 : B w = 0; exact h0
    have hle : leBoard (addBoard (single u 2) (single w 1)) B := fun x => by
      unfold addBoard single; by_cases hx1 : x = u; subst hx1; simp [hne]; omega
      by_cases hx2 : x = w; subst hx2; simp [hx1]; omega; simp [hx1, hx2]
    have hr1 : Reach G16_ttf (addBoard (single u 2) (single w 1)) (single w 2) := by
      have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext x; unfold addBoard single; split <;> omega
      rw [← heq]; exact reach_add_right G16_ttf (single w 1) (reach_edge_push G16_ttf huw 1)
    exact absurd (delivers_mono G16_ttf hle ⟨single r 1, reach_trans hr1 (reach_edge_push G16_ttf hwr 1), by simp [single]⟩) hns

private theorem g16_win_2merge {B : Board (Fin 16)} {r x y w : Fin 16}
    (hns : ¬ Delivers G16_ttf B r 1) (hxy : x ≠ y)
    (hxw : G16_ttf.adj x w) (hyw : G16_ttf.adj y w) (hwr : G16_ttf.adj w r)
    (hBx : 2 ≤ B x) (hBy : 2 ≤ B y) : False := by
  have hle : leBoard (addBoard (single x 2) (single y 2)) B := fun v => by
    unfold addBoard single; by_cases hvx : v = x; subst hvx; simp [hxy]; omega
    by_cases hvy : v = y; subst hvy; simp [hvx]; omega; simp [hvx, hvy]
  have hr1 : Reach G16_ttf (addBoard (single x 2) (single y 2)) (single w 2) := by
    have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext v; unfold addBoard single; split <;> omega
    rw [← heq]; exact reach_add G16_ttf (reach_edge_push G16_ttf hxw 1) (reach_edge_push G16_ttf hyw 1)
  exact hns (delivers_mono G16_ttf hle ⟨single r 1, reach_trans hr1 (reach_edge_push G16_ttf hwr 1), by simp [single]⟩)

private theorem g16_win_3chain {B : Board (Fin 16)} {r x u w : Fin 16}
    (hns : ¬ Delivers G16_ttf B r 1) (hxu : x ≠ u) (huw : u ≠ w) (hxw : x ≠ w)
    (h1 : G16_ttf.adj x u) (h2 : G16_ttf.adj u w) (h3 : G16_ttf.adj w r)
    (hBx : 2 ≤ B x) (hBu : 1 ≤ B u) (hBw : 1 ≤ B w) : False := by
  have hle : leBoard (addBoard (single x 2) (addBoard (single u 1) (single w 1))) B := fun v => by
    unfold addBoard single
    by_cases hvx : v = x; subst hvx; simp [hxu, hxw]; omega
    by_cases hvu : v = u; subst hvu; simp [hvx, huw]; omega
    by_cases hvw : v = w; subst hvw; simp [hvx, hvu]; omega; simp [hvx, hvu, hvw]
  have hr1 : Reach G16_ttf (addBoard (single x 2) (addBoard (single u 1) (single w 1))) (addBoard (single u 2) (single w 1)) := by
    have heq : addBoard (single u 1) (addBoard (single u 1) (single w 1)) = addBoard (single u 2) (single w 1) := by
      funext v; unfold addBoard single; by_cases hv : v = u <;> simp [hv] <;> omega
    rw [← heq]; exact reach_add_right G16_ttf _ (reach_edge_push G16_ttf h1 1)
  have hr2 : Reach G16_ttf (addBoard (single u 2) (single w 1)) (single w 2) := by
    have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext v; unfold addBoard single; split <;> omega
    rw [← heq]; exact reach_add_right G16_ttf _ (reach_edge_push G16_ttf h2 1)
  exact hns (delivers_mono G16_ttf hle ⟨single r 1, reach_trans (reach_trans hr1 hr2) (reach_edge_push G16_ttf h3 1), by simp [single]⟩)

/-- Upper-layer `{0, 1, 2, 3, 4}` delivery capacity to any vertex `v ∈ {5, 6, 7}`. -/
private def g16_d01 (B : Board (Fin 16)) : Nat :=
  dto 0 (B 1 / 2 + B 2 / 2 + B 3 / 2 + B 4 / 2)
        (B 1 % 2 + B 2 % 2 + B 3 % 2 + B 4 % 2) (B 0 / 2)

private theorem g16_d01_delivers (B : Board (Fin 16)) (v : Fin 16) (hv : v = 5 ∨ v = 6 ∨ v = 7) :
    Delivers G16_ttf (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) v (B v + g16_d01 B) := by
  have h1 := star_layer_deliver G16_ttf v [1, 2, 3, 4] [0] (by decide) (by decide) (by decide)
    (fun x hx => by rcases hv with rfl | rfl | rfl <;> revert x hx <;> decide)
    (fun y hy x hx => by revert y hy x hx; decide)
    B (restrictBoard [0] B) (B 0 / 2) (by simp [total_cons, total_nil, restrictBoard])
  have hle : leBoard (addBoard (single v (B v)) (addBoard (restrictBoard [1, 2, 3, 4] B) (restrictBoard [0] B)))
      (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) := fun u => by
    unfold addBoard restrictBoard
    by_cases h0 : u = 0
    · subst h0; simp
    · by_cases h14 : u ∈ ([1, 2, 3, 4] : List (Fin 16))
      · have hmem : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)) := List.Mem.tail 0 h14
        simp only [h0, h14, hmem, List.mem_singleton, ↓reduceIte, Nat.add_zero]; exact Nat.le_refl _
      · simp only [h0, h14, List.mem_singleton, ↓reduceIte, Nat.add_zero]; omega
  have hsum : dto (B v) (total [1, 2, 3, 4] (fun x => B x / 2)) (total [1, 2, 3, 4] (fun x => B x % 2)) (B 0 / 2) =
      B v + g16_d01 B := by
    unfold g16_d01 dto; simp only [total_cons, total_nil]; omega
  rw [hsum] at h1
  exact delivers_mono G16_ttf hle h1

private theorem g16_d01_mass_bounds (B : Board (Fin 16)) :
    (g16_d01 B = 0 → B 0 + B 1 + B 2 + B 3 + B 4 ≤ 5) ∧
    (g16_d01 B = 1 → B 0 + B 1 + B 2 + B 3 + B 4 ≤ 7) ∧
    (g16_d01 B = 2 → B 0 + B 1 + B 2 + B 3 + B 4 ≤ 11) ∧
    (g16_d01 B = 3 → B 0 + B 1 + B 2 + B 3 + B 4 ≤ 15) := by
  unfold g16_d01 dto; refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Orbit Rep 1 (`r = 5`):** immediate corollary of `thm_diam2_two_common_nbrs_class0`. -/
theorem g16_root5_class0 : HasExactRootedPrice G16_ttf 5 1 16 := by
  have hecc : HasRootEccAtMostTwo G16_ttf 5 := fun u => by
    rcases fin16_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨1, by decide, by decide⟩)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr ⟨6, by decide, by decide⟩)
    · exact Or.inr (Or.inr ⟨6, by decide, by decide⟩)
    · exact Or.inr (Or.inr ⟨6, by decide, by decide⟩)
    · exact Or.inr (Or.inr ⟨7, by decide, by decide⟩)
    · exact Or.inr (Or.inr ⟨8, by decide, by decide⟩)
  have h2nbr : ∀ u : Fin 16, u ≠ 5 → ¬ G16_ttf.adj u 5 →
      ∃ w₁ w₂ : Fin 16, w₁ ≠ w₂ ∧ G16_ttf.adj u w₁ ∧ G16_ttf.adj w₁ 5 ∧
        G16_ttf.adj u w₂ ∧ G16_ttf.adj w₂ 5 := fun u hne hna => by
    rcases fin16_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact absurd (by decide) hna
    · exact absurd (by decide) hna
    · exact absurd (by decide) hna
    · exact absurd (by decide) hna
    · exact absurd rfl hne
    · exact absurd (by decide) hna
    · exact absurd (by decide) hna
    · exact absurd (by decide) hna
    · exact absurd (by decide) hna
    · exact absurd (by decide) hna
    · exact ⟨6, 8, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨6, 8, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨6, 8, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨7, 8, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨8, 9, by decide, by decide, by decide, by decide, by decide⟩
  have h := thm_diam2_two_common_nbrs_class0 G16_ttf g16_connected 5 hecc h2nbr
  rw [g16_order] at h; exact h

/-- **Orbit Rep 2 (`r = 7`):** analytic Class-0 proof (`ecc = 2`, only `15` has single gate `14`). -/
theorem g16_root7_class0 : HasExactRootedPrice G16_ttf 7 1 16 := by
  refine ⟨?_, g16_root_lower 7⟩
  intro B hBm; rw [g16_mass_eq] at hBm
  apply Classical.byContradiction; intro hns
  have h7 := g16_win_root hns
  have h1 := g16_win_adj hns (by decide : G16_ttf.adj 1 7)
  have h2 := g16_win_adj hns (by decide : G16_ttf.adj 2 7)
  have h3 := g16_win_adj hns (by decide : G16_ttf.adj 3 7)
  have h4 := g16_win_adj hns (by decide : G16_ttf.adj 4 7)
  have h5 := g16_win_adj hns (by decide : G16_ttf.adj 5 7)
  have h6 := g16_win_adj hns (by decide : G16_ttf.adj 6 7)
  have h14 := g16_win_adj hns (by decide : G16_ttf.adj 14 7)
  have h01 := g16_win_2path hns (by decide : G16_ttf.adj 0 1) (by decide)
  have h02 := g16_win_2path hns (by decide : G16_ttf.adj 0 2) (by decide)
  have h03 := g16_win_2path hns (by decide : G16_ttf.adj 0 3) (by decide)
  have h04 := g16_win_2path hns (by decide : G16_ttf.adj 0 4) (by decide)
  have h01234 : B 0 + B 1 + B 2 + B 3 + B 4 ≤ 5 := by
    by_cases h0 : 2 ≤ B 0
    · have := h01.2 h0; have := h02.2 h0; have := h03.2 h0; have := h04.2 h0; omega
    · omega
  have h15_2 := g16_win_2path hns (by decide : G16_ttf.adj 15 14) (by decide)
  have h8_2 := g16_win_2path hns (by decide : G16_ttf.adj 8 14) (by decide)
  have h9_2 := g16_win_2path hns (by decide : G16_ttf.adj 9 14) (by decide)
  have h10_2 := g16_win_2path hns (by decide : G16_ttf.adj 10 14) (by decide)
  have h11_2 := g16_win_2path hns (by decide : G16_ttf.adj 11 14) (by decide)
  have h12_2 := g16_win_2path hns (by decide : G16_ttf.adj 12 14) (by decide)
  have h13_2 := g16_win_2path hns (by decide : G16_ttf.adj 13 14) (by decide)
  have h8_5 := (g16_win_2path hns (by decide : G16_ttf.adj 8 5) (by decide)).2
  have h9_5 := (g16_win_2path hns (by decide : G16_ttf.adj 9 5) (by decide)).2
  have h10_5 := (g16_win_2path hns (by decide : G16_ttf.adj 10 5) (by decide)).2
  have h11_6 := (g16_win_2path hns (by decide : G16_ttf.adj 11 6) (by decide)).2
  have h12_6 := (g16_win_2path hns (by decide : G16_ttf.adj 12 6) (by decide)).2
  have h13_6 := (g16_win_2path hns (by decide : G16_ttf.adj 13 6) (by decide)).2
  have hmerge14 : ∀ x y : Fin 16, x ≠ y → G16_ttf.adj x 14 → G16_ttf.adj y 14 → 2 ≤ B x → B y ≤ 1 :=
    fun x y hxy hx hy hBx => by
      by_cases h : B y ≤ 1; exact h
      exact False.elim (g16_win_2merge hns hxy hx hy (by decide) hBx (by omega))
  by_cases h15ge : 2 ≤ B 15
  · have h14z := h15_2.2 h15ge
    have h8le := hmerge14 15 8 (by decide) (by decide) (by decide) h15ge
    have h9le := hmerge14 15 9 (by decide) (by decide) (by decide) h15ge
    have h10le := hmerge14 15 10 (by decide) (by decide) (by decide) h15ge
    have h11le := hmerge14 15 11 (by decide) (by decide) (by decide) h15ge
    have h12le := hmerge14 15 12 (by decide) (by decide) (by decide) h15ge
    have h13le := hmerge14 15 13 (by decide) (by decide) (by decide) h15ge
    have h5A : B 5 + B 8 + B 9 + B 10 ≤ 3 := by
      by_cases h5p : 1 ≤ B 5
      · have : B 8 = 0 := by by_cases h : B 8 = 0; exact h; exact False.elim (g16_win_3chain hns (by decide) (by decide) (by decide) (by decide : G16_ttf.adj 15 8) (by decide) (by decide) h15ge (by omega) h5p)
        have : B 9 = 0 := by by_cases h : B 9 = 0; exact h; exact False.elim (g16_win_3chain hns (by decide) (by decide) (by decide) (by decide : G16_ttf.adj 15 9) (by decide) (by decide) h15ge (by omega) h5p)
        have : B 10 = 0 := by by_cases h : B 10 = 0; exact h; exact False.elim (g16_win_3chain hns (by decide) (by decide) (by decide) (by decide : G16_ttf.adj 15 10) (by decide) (by decide) h15ge (by omega) h5p)
        omega
      · omega
    have h6B : B 6 + B 11 + B 12 + B 13 ≤ 3 := by
      by_cases h6p : 1 ≤ B 6
      · have : B 11 = 0 := by by_cases h : B 11 = 0; exact h; exact False.elim (g16_win_3chain hns (by decide) (by decide) (by decide) (by decide : G16_ttf.adj 15 11) (by decide) (by decide) h15ge (by omega) h6p)
        have : B 12 = 0 := by by_cases h : B 12 = 0; exact h; exact False.elim (g16_win_3chain hns (by decide) (by decide) (by decide) (by decide : G16_ttf.adj 15 12) (by decide) (by decide) h15ge (by omega) h6p)
        have : B 13 = 0 := by by_cases h : B 13 = 0; exact h; exact False.elim (g16_win_3chain hns (by decide) (by decide) (by decide) (by decide : G16_ttf.adj 15 13) (by decide) (by decide) h15ge (by omega) h6p)
        omega
      · omega
    omega
  · -- `B 15 ≤ 1`: at most one of `{8..13}` has `≥ 2`, forcing `B 14 = 0` and `B 5 = 0` or `B 6 = 0`
    have hbot : B 5 + B 6 + B 8 + B 9 + B 10 + B 11 + B 12 + B 13 + B 14 ≤ 9 := by
      by_cases h8g : 2 ≤ B 8
      · have := h8_2.2 h8g; have := h8_5 h8g
        have := hmerge14 8 9 (by decide) (by decide) (by decide) h8g
        have := hmerge14 8 10 (by decide) (by decide) (by decide) h8g
        have := hmerge14 8 11 (by decide) (by decide) (by decide) h8g
        have := hmerge14 8 12 (by decide) (by decide) (by decide) h8g
        have := hmerge14 8 13 (by decide) (by decide) (by decide) h8g; omega
      · by_cases h9g : 2 ≤ B 9
        · have := h9_2.2 h9g; have := h9_5 h9g
          have := hmerge14 9 10 (by decide) (by decide) (by decide) h9g
          have := hmerge14 9 11 (by decide) (by decide) (by decide) h9g
          have := hmerge14 9 12 (by decide) (by decide) (by decide) h9g
          have := hmerge14 9 13 (by decide) (by decide) (by decide) h9g; omega
        · by_cases h10g : 2 ≤ B 10
          · have := h10_2.2 h10g; have := h10_5 h10g
            have := hmerge14 10 11 (by decide) (by decide) (by decide) h10g
            have := hmerge14 10 12 (by decide) (by decide) (by decide) h10g
            have := hmerge14 10 13 (by decide) (by decide) (by decide) h10g; omega
          · by_cases h11g : 2 ≤ B 11
            · have := h11_2.2 h11g; have := h11_6 h11g
              have := hmerge14 11 12 (by decide) (by decide) (by decide) h11g
              have := hmerge14 11 13 (by decide) (by decide) (by decide) h11g; omega
            · by_cases h12g : 2 ≤ B 12
              · have := h12_2.2 h12g; have := h12_6 h12g
                have := hmerge14 12 13 (by decide) (by decide) (by decide) h12g; omega
              · by_cases h13g : 2 ≤ B 13
                · have := h13_2.2 h13g; have := h13_6 h13g; omega
                · omega
    omega

/-- **Orbit Rep 3 (`r = 15`):** analytic Class-0 proof via `g16_d01` (`d ∈ {0, 1, 2, 3}`). -/
theorem g16_root15_class0 : HasExactRootedPrice G16_ttf 15 1 16 := by
  refine ⟨?_, g16_root_lower 15⟩
  intro B hBm; rw [g16_mass_eq] at hBm
  apply Classical.byContradiction; intro hns
  have h15 := g16_win_root hns
  have h8 := g16_win_adj hns (by decide : G16_ttf.adj 8 15)
  have h9 := g16_win_adj hns (by decide : G16_ttf.adj 9 15)
  have h10 := g16_win_adj hns (by decide : G16_ttf.adj 10 15)
  have h11 := g16_win_adj hns (by decide : G16_ttf.adj 11 15)
  have h12 := g16_win_adj hns (by decide : G16_ttf.adj 12 15)
  have h13 := g16_win_adj hns (by decide : G16_ttf.adj 13 15)
  have h14 := g16_win_adj hns (by decide : G16_ttf.adj 14 15)
  -- Upper layer `{0..4}` + vertex `v ∈ {5,6,7}` gives `B v + d` at `v`, leaving `w ∈ L3` untouched!
  have hd_cap : ∀ (v w : Fin 16), (v = 5 ∨ v = 6 ∨ v = 7) → G16_ttf.adj v w → G16_ttf.adj w 15 →
      B v + g16_d01 B ≤ 3 ∧ (2 ≤ B v + g16_d01 B → B w = 0) := fun v w hv hvw hw15 => by
    have hdel := g16_d01_delivers B v hv
    have hvnot04 : v ∉ ([0, 1, 2, 3, 4] : List (Fin 16)) := by rcases hv with rfl | rfl | rfl <;> decide
    have hwnot04 : w ∉ ([0, 1, 2, 3, 4] : List (Fin 16)) := by
      have hall : ∀ x : Fin 16, G16_ttf.adj x 15 → x ∉ ([0, 1, 2, 3, 4] : List (Fin 16)) := by decide
      exact hall w hw15
    have hvw_ne : v ≠ w := fun h => G16_ttf.irrefl v (h ▸ hvw)
    refine ⟨?_, ?_⟩
    · by_cases hle : B v + g16_d01 B ≤ 3; exact hle
      rcases hdel with ⟨E1, hr1, hE1⟩
      have hle_B : leBoard (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) B := fun u => by
        unfold addBoard single restrictBoard
        by_cases huv : u = v; subst huv; simp [hvnot04]
        by_cases hu04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [huv, hu04]; simp [huv, hu04]
      rcases reach_mono G16_ttf hle_B hr1 with ⟨E2, hr2, hE2⟩
      have hge4 : 4 ≤ E2 v := by have := hE2 v; omega
      rcases delivers_of_walkLen G16_ttf (.step hvw (.step hw15 (.refl 15))) (B := E2) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr2 hrf, hEf⟩ hns
    · intro hge2; by_cases h0 : B w = 0; exact h0
      have hle_B : leBoard (addBoard (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) (single w 1)) B := fun u => by
        unfold addBoard single restrictBoard
        by_cases huv : u = v; subst huv; simp [hvnot04, hvw_ne]
        by_cases huw : u = w; subst huw; simp [huv, hwnot04]; omega
        by_cases hu04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [huv, huw, hu04]; simp [huv, huw, hu04]
      rcases hdel with ⟨E1, hr1, hE1⟩
      rcases reach_mono G16_ttf hle_B (reach_add_right G16_ttf (single w 1) hr1) with ⟨E2, hr2, hE2⟩
      have hv2 : 2 ≤ E2 v := by have := hE2 v; dsimp only [addBoard, single] at this; omega
      have hw1 : 1 ≤ E2 w := by have := hE2 w; dsimp only [addBoard, single] at this; simp at this; omega
      have hle2 : leBoard (addBoard (single v 2) (single w 1)) E2 := fun u => by
        unfold addBoard single; by_cases huv : u = v; subst huv; simp [hvw_ne]; omega
        by_cases huw : u = w; subst huw; simp [huv]; omega; simp [huv, huw]
      have hrw2 : Reach G16_ttf (addBoard (single v 2) (single w 1)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext x; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right G16_ttf (single w 1) (reach_edge_push G16_ttf hvw 1)
      rcases reach_mono G16_ttf hle2 (reach_trans hrw2 (reach_edge_push G16_ttf hw15 1)) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr2 hrf, by have := hEf 15; simp [single] at this; exact this⟩ hns
  have hc5_8 := hd_cap 5 8 (Or.inl rfl) (by decide) (by decide)
  have hc5_9 := hd_cap 5 9 (Or.inl rfl) (by decide) (by decide)
  have hc5_10 := hd_cap 5 10 (Or.inl rfl) (by decide) (by decide)
  have hc6_11 := hd_cap 6 11 (Or.inr (Or.inl rfl)) (by decide) (by decide)
  have hc6_12 := hd_cap 6 12 (Or.inr (Or.inl rfl)) (by decide) (by decide)
  have hc6_13 := hd_cap 6 13 (Or.inr (Or.inl rfl)) (by decide) (by decide)
  have hc7_14 := hd_cap 7 14 (Or.inr (Or.inr rfl)) (by decide) (by decide)
  have hmb := g16_d01_mass_bounds B
  by_cases hd3 : g16_d01 B = 3
  · have := hmb.2.2.2 hd3
    have := hc5_8.2 (by omega); have := hc5_9.2 (by omega); have := hc5_10.2 (by omega)
    have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega)
    have := hc7_14.2 (by omega); omega
  · by_cases hd2 : g16_d01 B = 2
    · have := hmb.2.2.1 hd2
      have := hc5_8.2 (by omega); have := hc5_9.2 (by omega); have := hc5_10.2 (by omega)
      have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega)
      have := hc7_14.2 (by omega); omega
    · by_cases hd1 : g16_d01 B = 1
      · have hm01 := hmb.2.1 hd1
        have h5A : B 5 + B 8 + B 9 + B 10 ≤ 3 := by
          by_cases h : 1 ≤ B 5
          · have := hc5_8.2 (by omega); have := hc5_9.2 (by omega); have := hc5_10.2 (by omega); omega
          · omega
        have h6B : B 6 + B 11 + B 12 + B 13 ≤ 3 := by
          by_cases h : 1 ≤ B 6
          · have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega); omega
          · omega
        have h7C : B 7 + B 14 ≤ 2 := by
          by_cases h : 1 ≤ B 7
          · have := hc7_14.2 (by omega); omega
          · omega
        omega
      · have hd0 : g16_d01 B = 0 := by omega
        have hm01 := hmb.1 hd0
        -- Clique L2={5,6,7}: if any v ∈ L2 has ≥ 2, pushing to u ∈ L2 kills L3-neighbors of u when B u ≥ 1
        have hchain5A : ∀ v : Fin 16, (v = 6 ∨ v = 7) → 2 ≤ B v → B 5 + B 8 + B 9 + B 10 ≤ 3 := by
          intro v hv hBv
          have hne : v ≠ 5 := by rcases hv with rfl | rfl <;> decide
          have hadj : G16_ttf.adj v 5 := by rcases hv with rfl | rfl <;> decide
          by_cases h5p : 1 ≤ B 5
          · have h80 : B 8 = 0 := by by_cases h : B 8 = 0; exact h; exact False.elim (g16_win_3chain (r := 15) (x := v) (u := 5) (w := 8) hns hne (by decide) (by rcases hv with rfl | rfl <;> decide) hadj (by decide) (by decide) hBv h5p (by omega))
            have h90 : B 9 = 0 := by by_cases h : B 9 = 0; exact h; exact False.elim (g16_win_3chain (r := 15) (x := v) (u := 5) (w := 9) hns hne (by decide) (by rcases hv with rfl | rfl <;> decide) hadj (by decide) (by decide) hBv h5p (by omega))
            have h100 : B 10 = 0 := by by_cases h : B 10 = 0; exact h; exact False.elim (g16_win_3chain (r := 15) (x := v) (u := 5) (w := 10) hns hne (by decide) (by rcases hv with rfl | rfl <;> decide) hadj (by decide) (by decide) hBv h5p (by omega))
            omega
          · omega
        have hchain6B : ∀ v : Fin 16, (v = 5 ∨ v = 7) → 2 ≤ B v → B 6 + B 11 + B 12 + B 13 ≤ 3 := by
          intro v hv hBv
          have hne : v ≠ 6 := by rcases hv with rfl | rfl <;> decide
          have hadj : G16_ttf.adj v 6 := by rcases hv with rfl | rfl <;> decide
          by_cases h6p : 1 ≤ B 6
          · have h110 : B 11 = 0 := by by_cases h : B 11 = 0; exact h; exact False.elim (g16_win_3chain (r := 15) (x := v) (u := 6) (w := 11) hns hne (by decide) (by rcases hv with rfl | rfl <;> decide) hadj (by decide) (by decide) hBv h6p (by omega))
            have h120 : B 12 = 0 := by by_cases h : B 12 = 0; exact h; exact False.elim (g16_win_3chain (r := 15) (x := v) (u := 6) (w := 12) hns hne (by decide) (by rcases hv with rfl | rfl <;> decide) hadj (by decide) (by decide) hBv h6p (by omega))
            have h130 : B 13 = 0 := by by_cases h : B 13 = 0; exact h; exact False.elim (g16_win_3chain (r := 15) (x := v) (u := 6) (w := 13) hns hne (by decide) (by rcases hv with rfl | rfl <;> decide) hadj (by decide) (by decide) hBv h6p (by omega))
            omega
          · omega
        by_cases h7g : 2 ≤ B 7
        · have := hc7_14.2 (by omega)
          have := hchain5A 7 (Or.inr rfl) h7g
          have := hchain6B 7 (Or.inr rfl) h7g; omega
        · by_cases h5g : 2 ≤ B 5
          · have := hc5_8.2 (by omega); have := hc5_9.2 (by omega); have := hc5_10.2 (by omega)
            have := hchain6B 5 (Or.inl rfl) h5g; omega
          · by_cases h6g : 2 ≤ B 6
            · have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega)
              have := hchain5A 6 (Or.inl rfl) h6g; omega
            · omega

/-- **Orbit Rep 4 (`r = 14`):** analytic Class-0 proof via `g16_d01` (`d ∈ {0, 1}`). -/
theorem g16_root14_class0 : HasExactRootedPrice G16_ttf 14 1 16 := by
  refine ⟨?_, g16_root_lower 14⟩
  intro B hBm; rw [g16_mass_eq] at hBm
  apply Classical.byContradiction; intro hns
  have h14 := g16_win_root hns
  have h7 := g16_win_adj hns (by decide : G16_ttf.adj 7 14)
  have h8 := g16_win_adj hns (by decide : G16_ttf.adj 8 14)
  have h9 := g16_win_adj hns (by decide : G16_ttf.adj 9 14)
  have h10 := g16_win_adj hns (by decide : G16_ttf.adj 10 14)
  have h11 := g16_win_adj hns (by decide : G16_ttf.adj 11 14)
  have h12 := g16_win_adj hns (by decide : G16_ttf.adj 12 14)
  have h13 := g16_win_adj hns (by decide : G16_ttf.adj 13 14)
  have h15 := g16_win_adj hns (by decide : G16_ttf.adj 15 14)
  -- `g16_d01` delivers `B 7 + d` to `7 ~ 14`, hence `B 7 + d ≤ 1`!
  have hd7 : B 7 + g16_d01 B ≤ 1 := by
    by_cases hle : B 7 + g16_d01 B ≤ 1; exact hle
    rcases g16_d01_delivers B 7 (Or.inr (Or.inr rfl)) with ⟨E1, hr1, hE1⟩
    have hle_B : leBoard (addBoard (single 7 (B 7)) (restrictBoard [0, 1, 2, 3, 4] B)) B := fun u => by
      unfold addBoard single restrictBoard
      by_cases h : u = 7; subst h; simp
      by_cases h04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [h, h04]; simp [h, h04]
    rcases reach_mono G16_ttf hle_B hr1 with ⟨E2, hr2, hE2⟩
    have hge2 : 2 ≤ E2 7 := by have := hE2 7; omega
    rcases delivers_of_walkLen G16_ttf (.step (by decide : G16_ttf.adj 7 14) (.refl 14)) (B := E2) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
    exact absurd ⟨Ef, reach_trans hr2 hrf, hEf⟩ hns
  have hd_cap : ∀ (v w : Fin 16), (v = 5 ∨ v = 6) → G16_ttf.adj v w → G16_ttf.adj w 14 →
      w ∉ ([0, 1, 2, 3, 4] : List (Fin 16)) →
      B v + g16_d01 B ≤ 3 ∧ (2 ≤ B v + g16_d01 B → B w = 0) := fun v w hv hvw hw14 hwnot04 => by
    have hvnot04 : v ∉ ([0, 1, 2, 3, 4] : List (Fin 16)) := by rcases hv with rfl | rfl <;> decide
    have hvw_ne : v ≠ w := fun h => G16_ttf.irrefl v (h ▸ hvw)
    have hdel := g16_d01_delivers B v (by rcases hv with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    refine ⟨?_, ?_⟩
    · by_cases hle : B v + g16_d01 B ≤ 3; exact hle
      rcases hdel with ⟨E1, hr1, hE1⟩
      have hle_B : leBoard (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) B := fun u => by
        unfold addBoard single restrictBoard
        by_cases huv : u = v; subst huv; simp [hvnot04]
        by_cases hu04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [huv, hu04]; simp [huv, hu04]
      rcases reach_mono G16_ttf hle_B hr1 with ⟨E2, hr2, hE2⟩
      have hge4 : 4 ≤ E2 v := by have := hE2 v; omega
      rcases delivers_of_walkLen G16_ttf (.step hvw (.step hw14 (.refl 14))) (B := E2) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr2 hrf, hEf⟩ hns
    · intro hge2; by_cases h0 : B w = 0; exact h0
      have hle_B : leBoard (addBoard (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) (single w 1)) B := fun u => by
        unfold addBoard single restrictBoard
        by_cases huv : u = v; subst huv; simp [hvnot04, hvw_ne]
        by_cases huw : u = w; subst huw; simp [huv, hwnot04]; omega
        by_cases hu04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [huv, huw, hu04]; simp [huv, huw, hu04]
      rcases hdel with ⟨E1, hr1, hE1⟩
      rcases reach_mono G16_ttf hle_B (reach_add_right G16_ttf (single w 1) hr1) with ⟨E2, hr2, hE2⟩
      have hv2 : 2 ≤ E2 v := by have := hE2 v; dsimp only [addBoard, single] at this; omega
      have hw1 : 1 ≤ E2 w := by have := hE2 w; dsimp only [addBoard, single] at this; simp at this; omega
      have hle2 : leBoard (addBoard (single v 2) (single w 1)) E2 := fun u => by
        unfold addBoard single; by_cases huv : u = v; subst huv; simp [hvw_ne]; omega
        by_cases huw : u = w; subst huw; simp [huv]; omega; simp [huv, huw]
      have hrw2 : Reach G16_ttf (addBoard (single v 2) (single w 1)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext x; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right G16_ttf (single w 1) (reach_edge_push G16_ttf hvw 1)
      rcases reach_mono G16_ttf hle2 (reach_trans hrw2 (reach_edge_push G16_ttf hw14 1)) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr2 hrf, by have := hEf 14; simp [single] at this; exact this⟩ hns
  have hc5_8 := hd_cap 5 8 (Or.inl rfl) (by decide) (by decide) (by decide)
  have hc5_9 := hd_cap 5 9 (Or.inl rfl) (by decide) (by decide) (by decide)
  have hc5_10 := hd_cap 5 10 (Or.inl rfl) (by decide) (by decide) (by decide)
  have hc6_11 := hd_cap 6 11 (Or.inr rfl) (by decide) (by decide) (by decide)
  have hc6_12 := hd_cap 6 12 (Or.inr rfl) (by decide) (by decide) (by decide)
  have hc6_13 := hd_cap 6 13 (Or.inr rfl) (by decide) (by decide) (by decide)
  have hmb := g16_d01_mass_bounds B
  by_cases hd1 : g16_d01 B = 1
  · have hm01 := hmb.2.1 hd1
    have h5A : B 5 + B 8 + B 9 + B 10 ≤ 3 := by
      by_cases h : 1 ≤ B 5
      · have := hc5_8.2 (by omega); have := hc5_9.2 (by omega); have := hc5_10.2 (by omega); omega
      · omega
    have h6B : B 6 + B 11 + B 12 + B 13 ≤ 3 := by
      by_cases h : 1 ≤ B 6
      · have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega); omega
      · omega
    omega
  · have hd0 : g16_d01 B = 0 := by omega
    have hm01 := hmb.1 hd0
    have h56 : 2 ≤ B 5 → B 6 ≤ 1 := fun h5 => by
      by_cases h : B 6 ≤ 1; exact h
      exact False.elim (g16_win_2merge hns (by decide) (by decide : G16_ttf.adj 5 7) (by decide : G16_ttf.adj 6 7) (by decide) h5 (by omega))
    have h5_7 := (g16_win_2path hns (by decide : G16_ttf.adj 5 7) (by decide)).2
    have h6_7 := (g16_win_2path hns (by decide : G16_ttf.adj 6 7) (by decide)).2
    by_cases h5g : 2 ≤ B 5
    · have := hc5_8.2 (by omega); have := hc5_9.2 (by omega); have := hc5_10.2 (by omega)
      have := h56 h5g; have := h5_7 h5g; omega
    · by_cases h6g : 2 ≤ B 6
      · have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega)
        have := h6_7 h6g; omega
      · omega

/-- **Orbit Rep 5 (`r = 8`):** analytic Class-0 proof via `g16_d01` (`d ∈ {0, 1}`). -/
theorem g16_root8_class0 : HasExactRootedPrice G16_ttf 8 1 16 := by
  refine ⟨?_, g16_root_lower 8⟩
  intro B hBm; rw [g16_mass_eq] at hBm
  apply Classical.byContradiction; intro hns
  have h8 := g16_win_root hns
  have h5 := g16_win_adj hns (by decide : G16_ttf.adj 5 8)
  have h11 := g16_win_adj hns (by decide : G16_ttf.adj 11 8)
  have h12 := g16_win_adj hns (by decide : G16_ttf.adj 12 8)
  have h13 := g16_win_adj hns (by decide : G16_ttf.adj 13 8)
  have h14 := g16_win_adj hns (by decide : G16_ttf.adj 14 8)
  have h15 := g16_win_adj hns (by decide : G16_ttf.adj 15 8)
  have hd5 : B 5 + g16_d01 B ≤ 1 := by
    by_cases hle : B 5 + g16_d01 B ≤ 1; exact hle
    rcases g16_d01_delivers B 5 (Or.inl rfl) with ⟨E1, hr1, hE1⟩
    have hle_B : leBoard (addBoard (single 5 (B 5)) (restrictBoard [0, 1, 2, 3, 4] B)) B := fun u => by
      unfold addBoard single restrictBoard
      by_cases h : u = 5; subst h; simp
      by_cases h04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [h, h04]; simp [h, h04]
    rcases reach_mono G16_ttf hle_B hr1 with ⟨E2, hr2, hE2⟩
    have hge2 : 2 ≤ E2 5 := by have := hE2 5; omega
    rcases delivers_of_walkLen G16_ttf (.step (by decide : G16_ttf.adj 5 8) (.refl 8)) (B := E2) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
    exact absurd ⟨Ef, reach_trans hr2 hrf, hEf⟩ hns
  have hd_cap : ∀ (v w : Fin 16), (v = 6 ∨ v = 7) → G16_ttf.adj v w → G16_ttf.adj w 8 →
      w ∉ ([0, 1, 2, 3, 4] : List (Fin 16)) →
      B v + g16_d01 B ≤ 3 ∧ (2 ≤ B v + g16_d01 B → B w = 0) := fun v w hv hvw hw8 hwnot04 => by
    have hvnot04 : v ∉ ([0, 1, 2, 3, 4] : List (Fin 16)) := by rcases hv with rfl | rfl <;> decide
    have hvw_ne : v ≠ w := fun h => G16_ttf.irrefl v (h ▸ hvw)
    have hdel := g16_d01_delivers B v (by rcases hv with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl))
    refine ⟨?_, ?_⟩
    · by_cases hle : B v + g16_d01 B ≤ 3; exact hle
      rcases hdel with ⟨E1, hr1, hE1⟩
      have hle_B : leBoard (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) B := fun u => by
        unfold addBoard single restrictBoard
        by_cases huv : u = v; subst huv; simp [hvnot04]
        by_cases hu04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [huv, hu04]; simp [huv, hu04]
      rcases reach_mono G16_ttf hle_B hr1 with ⟨E2, hr2, hE2⟩
      have hge4 : 4 ≤ E2 v := by have := hE2 v; omega
      rcases delivers_of_walkLen G16_ttf (.step hvw (.step hw8 (.refl 8))) (B := E2) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr2 hrf, hEf⟩ hns
    · intro hge2; by_cases h0 : B w = 0; exact h0
      have hle_B : leBoard (addBoard (addBoard (single v (B v)) (restrictBoard [0, 1, 2, 3, 4] B)) (single w 1)) B := fun u => by
        unfold addBoard single restrictBoard
        by_cases huv : u = v; subst huv; simp [hvnot04, hvw_ne]
        by_cases huw : u = w; subst huw; simp [huv, hwnot04]; omega
        by_cases hu04 : u ∈ ([0, 1, 2, 3, 4] : List (Fin 16)); simp [huv, huw, hu04]; simp [huv, huw, hu04]
      rcases hdel with ⟨E1, hr1, hE1⟩
      rcases reach_mono G16_ttf hle_B (reach_add_right G16_ttf (single w 1) hr1) with ⟨E2, hr2, hE2⟩
      have hv2 : 2 ≤ E2 v := by have := hE2 v; dsimp only [addBoard, single] at this; omega
      have hw1 : 1 ≤ E2 w := by have := hE2 w; dsimp only [addBoard, single] at this; simp at this; omega
      have hle2 : leBoard (addBoard (single v 2) (single w 1)) E2 := fun u => by
        unfold addBoard single; by_cases huv : u = v; subst huv; simp [hvw_ne]; omega
        by_cases huw : u = w; subst huw; simp [huv]; omega; simp [huv, huw]
      have hrw2 : Reach G16_ttf (addBoard (single v 2) (single w 1)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext x; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right G16_ttf (single w 1) (reach_edge_push G16_ttf hvw 1)
      rcases reach_mono G16_ttf hle2 (reach_trans hrw2 (reach_edge_push G16_ttf hw8 1)) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr2 hrf, by have := hEf 8; simp [single] at this; exact this⟩ hns
  have hc6_11 := hd_cap 6 11 (Or.inl rfl) (by decide) (by decide) (by decide)
  have hc6_12 := hd_cap 6 12 (Or.inl rfl) (by decide) (by decide) (by decide)
  have hc6_13 := hd_cap 6 13 (Or.inl rfl) (by decide) (by decide) (by decide)
  have hc7_14 := hd_cap 7 14 (Or.inr rfl) (by decide) (by decide) (by decide)
  have h9_2 := g16_win_2path hns (by decide : G16_ttf.adj 9 5) (by decide)
  have h10_2 := g16_win_2path hns (by decide : G16_ttf.adj 10 5) (by decide)
  have h6_5 := (g16_win_2path hns (by decide : G16_ttf.adj 6 5) (by decide)).2
  have h7_5 := (g16_win_2path hns (by decide : G16_ttf.adj 7 5) (by decide)).2
  have hmerge5 : ∀ x y : Fin 16, x ≠ y → G16_ttf.adj x 5 → G16_ttf.adj y 5 → 2 ≤ B x → B y ≤ 1 :=
    fun x y hxy hx hy hBx => by
      by_cases h : B y ≤ 1; exact h
      exact False.elim (g16_win_2merge hns hxy hx hy (by decide) hBx (by omega))
  have hkill_N8 : ∀ x : Fin 16, (x = 9 ∨ x = 10) → 2 ≤ B x →
      B 5 = 0 ∧ B 11 = 0 ∧ B 12 = 0 ∧ B 13 = 0 ∧ B 14 = 0 ∧ B 15 = 0 := fun x hx hBx => by
    rcases hx with rfl | rfl
    · exact ⟨(g16_win_2path hns (by decide : G16_ttf.adj 9 5) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 9 11) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 9 12) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 9 13) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 9 14) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 9 15) (by decide)).2 hBx⟩
    · exact ⟨(g16_win_2path hns (by decide : G16_ttf.adj 10 5) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 10 11) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 10 12) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 10 13) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 10 14) (by decide)).2 hBx,
        (g16_win_2path hns (by decide : G16_ttf.adj 10 15) (by decide)).2 hBx⟩
  have hmb := g16_d01_mass_bounds B
  by_cases hd1 : g16_d01 B = 1
  · have hm01 := hmb.2.1 hd1
    by_cases h9g : 2 ≤ B 9
    · have hk := hkill_N8 9 (Or.inl rfl) h9g
      have := hmerge5 9 10 (by decide) (by decide) (by decide) h9g
      have := hmerge5 9 6 (by decide) (by decide) (by decide) h9g
      have := hmerge5 9 7 (by decide) (by decide) (by decide) h9g; omega
    · by_cases h10g : 2 ≤ B 10
      · have hk := hkill_N8 10 (Or.inr rfl) h10g
        have := hmerge5 10 6 (by decide) (by decide) (by decide) h10g
        have := hmerge5 10 7 (by decide) (by decide) (by decide) h10g; omega
      · have h6B : B 6 + B 11 + B 12 + B 13 ≤ 3 := by
          by_cases h : 1 ≤ B 6
          · have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega); omega
          · omega
        have h7C : B 7 + B 14 ≤ 2 := by
          by_cases h : 1 ≤ B 7
          · have := hc7_14.2 (by omega); omega
          · omega
        omega
  · have hd0 : g16_d01 B = 0 := by omega
    have hm01 := hmb.1 hd0
    by_cases h9g : 2 ≤ B 9
    · have hk := hkill_N8 9 (Or.inl rfl) h9g
      have := hmerge5 9 10 (by decide) (by decide) (by decide) h9g
      have := hmerge5 9 6 (by decide) (by decide) (by decide) h9g
      have := hmerge5 9 7 (by decide) (by decide) (by decide) h9g; omega
    · by_cases h10g : 2 ≤ B 10
      · have hk := hkill_N8 10 (Or.inr rfl) h10g
        have := hmerge5 10 6 (by decide) (by decide) (by decide) h10g
        have := hmerge5 10 7 (by decide) (by decide) (by decide) h10g; omega
      · by_cases h6g : 2 ≤ B 6
        · have := h6_5 h6g
          have := hc6_11.2 (by omega); have := hc6_12.2 (by omega); have := hc6_13.2 (by omega)
          have := hmerge5 6 7 (by decide) (by decide) (by decide) h6g; omega
        · by_cases h7g : 2 ≤ B 7
          · have := h7_5 h7g; have := hc7_14.2 (by omega); omega
          · omega

/-! ### Bottom-Half Arithmetic & Delivery Lemmas for Orbit Reps `r = 1` and `r = 0` -/

private theorem g16_bot_le1_arith (b5 b6 b7 pA oA pB oB pC oC k15 o15 : Nat)
    (hb5 : b5 ≤ 1) (hb6 : b6 ≤ 1) (hb7 : b7 ≤ 1)
    (hoA : oA ≤ 3) (hoB : oB ≤ 3) (hoC : oC ≤ 1) (ho15 : o15 ≤ 1)
    (_hA : dto b5 pA oA (pB + pC + k15) ≤ 1)
    (hB : dto b6 pB oB (pA + pC + k15) ≤ 1)
    (hC : dto b7 pC oC (pA + pB + k15) ≤ 1) :
    b5 + b6 + b7 + 2 * (pA + pB + pC + k15) + oA + oB + oC + o15 ≤ 11 := by
  unfold dto at hB hC; omega

private theorem need2_lin3 (b p o : Nat) (hbp : b + p ≤ 1) (ho : o ≤ 3) :
    b + 2 * p + o + need2 b p o ≤ 5 + p ∧
    2 * (b + 2 * p + o) + 3 * need2 b p o ≤ 12 + p := by
  unfold need2
  have h2 : ¬ (2 ≤ b + p) := by omega
  simp only [h2, ↓reduceIte]
  by_cases h1 : b + p = 1
  · simp only [h1, ↓reduceIte]
    by_cases ho1 : 1 ≤ o
    · simp only [ho1, ↓reduceIte]; omega
    · simp only [ho1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases ho2 : 2 ≤ o
    · simp only [ho2, ↓reduceIte]; omega
    · simp only [ho2, ↓reduceIte]
      by_cases ho1 : o = 1
      · simp only [ho1, ↓reduceIte]; omega
      · simp only [ho1, ↓reduceIte]; omega

private theorem need2_lin1 (b p o : Nat) (hbp : b + p ≤ 1) (ho : o ≤ 1) :
    b + 2 * p + o + need2 b p o ≤ 4 + p ∧
    2 * (b + 2 * p + o) + 3 * need2 b p o ≤ 12 := by
  unfold need2
  have h2 : ¬ (2 ≤ b + p) := by omega
  simp only [h2, ↓reduceIte]
  by_cases h1 : b + p = 1
  · simp only [h1, ↓reduceIte]
    by_cases ho1 : 1 ≤ o
    · simp only [ho1, ↓reduceIte]; omega
    · simp only [ho1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    have ho2 : ¬ (2 ≤ o) := by omega
    simp only [ho2, ↓reduceIte]
    by_cases ho1 : o = 1
    · simp only [ho1, ↓reduceIte]; omega
    · simp only [ho1, ↓reduceIte]; omega

private theorem dto_ge2_sum3 (b p o q : Nat) (hge : 2 ≤ b + p) (ho : o ≤ 3) (h : dto b p o q ≤ 3) :
    b + p + o + q ≤ 6 := by
  unfold dto at h; omega

private theorem dto_ge2_sum1 (b p o q : Nat) (hge : 2 ≤ b + p) (ho : o ≤ 1) (h : dto b p o q ≤ 3) :
    b + p + o + q ≤ 5 := by
  unfold dto at h; omega

private theorem g16_bot_case4 (S N k15 pA pB pC : Nat)
    (hpA : pA ≤ 1) (hpB : pB ≤ 1) (hpC : pC ≤ 1)
    (hS_le : S ≤ 12 + pC)
    (hSN1 : S + N ≤ 14 + pA + pB + pC)
    (hSN2 : 2 * S + 3 * N ≤ 36 + pA + pB)
    (hN_ge : 3 * k15 + pA + pB + pC + 3 ≤ 2 * N) :
    S + 2 * k15 ≤ 14 := by
  have h4 : 4 * (S + 2 * k15) + k15 + pA + pB + 3 * pC ≤ 63 := by omega
  by_cases hk0 : k15 = 0
  · omega
  · by_cases hbig : 4 ≤ k15 + pA + pB + 3 * pC
    · omega
    · by_cases hk1 : k15 = 1
      · omega
      · omega

private theorem g16_bot_m0_arith (b5 b6 b7 pA oA pB oB pC oC k15 o15 : Nat)
    (_hL2 : b5 / 2 + b6 / 2 + b7 / 2 ≤ 1)
    (hoA : oA ≤ 3) (hoB : oB ≤ 3) (hoC : oC ≤ 1) (ho15 : o15 ≤ 1)
    (hA : dto b5 pA oA (pB + pC + k15) ≤ 3)
    (hB : dto b6 pB oB (pA + pC + k15) ≤ 3)
    (hC : dto b7 pC oC (pA + pB + k15) ≤ 3)
    (hAB : k15 + pC < need2 b5 pA oA + need2 b6 pB oB)
    (hAC : k15 + pB < need2 b5 pA oA + need2 b7 pC oC)
    (hBC : k15 + pA < need2 b6 pB oB + need2 b7 pC oC) :
    b5 + b6 + b7 + 2 * (pA + pB + pC + k15) + oA + oB + oC + o15 ≤ 15 := by
  by_cases h1 : 2 ≤ b5 + pA
  · have hnA : need2 b5 pA oA = 0 := by unfold need2; simp only [h1, ↓reduceIte]
    rw [hnA] at hAB hAC
    by_cases h2 : 2 ≤ b6 + pB
    · have hnB : need2 b6 pB oB = 0 := by unfold need2; simp only [h2, ↓reduceIte]
      rw [hnB] at hAB; omega
    · by_cases h3 : 2 ≤ b7 + pC
      · have hnC : need2 b7 pC oC = 0 := by unfold need2; simp only [h3, ↓reduceIte]
        rw [hnC] at hAC; omega
      · have hA_sum := dto_ge2_sum3 b5 pA oA (pB + pC + k15) h1 hoA hA
        have hB_lin := (need2_lin3 b6 pB oB (by omega) hoB).1
        have hC_lin := (need2_lin1 b7 pC oC (by omega) hoC).1
        clear hA hB hC _hL2; omega
  · by_cases h2 : 2 ≤ b6 + pB
    · have hnB : need2 b6 pB oB = 0 := by unfold need2; simp only [h2, ↓reduceIte]
      rw [hnB] at hAB hBC
      by_cases h3 : 2 ≤ b7 + pC
      · have hnC : need2 b7 pC oC = 0 := by unfold need2; simp only [h3, ↓reduceIte]
        rw [hnC] at hBC; omega
      · have hB_sum := dto_ge2_sum3 b6 pB oB (pA + pC + k15) h2 hoB hB
        have hA_lin := (need2_lin3 b5 pA oA (by omega) hoA).1
        have hC_lin := (need2_lin1 b7 pC oC (by omega) hoC).1
        clear hA hB hC _hL2; omega
    · by_cases h3 : 2 ≤ b7 + pC
      · have hnC : need2 b7 pC oC = 0 := by unfold need2; simp only [h3, ↓reduceIte]
        rw [hnC] at hAC hBC
        have hC_sum := dto_ge2_sum1 b7 pC oC (pA + pB + k15) h3 hoC hC
        have hA_lin := (need2_lin3 b5 pA oA (by omega) hoA).1
        have hB_lin := (need2_lin3 b6 pB oB (by omega) hoB).1
        clear hA hB hC _hL2; omega
      · rcases need2_lin3 b5 pA oA (by omega) hoA with ⟨hA1, hA2⟩
        rcases need2_lin3 b6 pB oB (by omega) hoB with ⟨hB1, hB2⟩
        rcases need2_lin1 b7 pC oC (by omega) hoC with ⟨hC1, hC2⟩
        have hS2k := g16_bot_case4
          (b5 + b6 + b7 + 2 * (pA + pB + pC) + oA + oB + oC)
          (need2 b5 pA oA + need2 b6 pB oB + need2 b7 pC oC)
          k15 pA pB pC (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        omega

/-- Bottom-half single-group delivery from `L2 ∪ L3 ∪ L4` to `v ∈ {5, 6, 7}`. -/
private theorem g16_bot_deliver_5 (B : Board (Fin 16)) :
    Delivers G16_ttf (restrictBoard [5, 8, 9, 10, 11, 12, 13, 14, 15] B) 5
      (dto (B 5) (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2)
        ((B 11 / 2 + B 12 / 2 + B 13 / 2) + B 14 / 2 + B 15 / 2)) := by
  have h1 := star_layer_deliver G16_ttf 5 [8, 9, 10] [11, 12, 13, 14, 15]
    (by decide) (by decide) (by decide)
    (fun x hx => by revert x hx; decide)
    (fun y hy x hx => by revert y hy x hx; decide)
    B (restrictBoard [11, 12, 13, 14, 15] B)
    ((B 11 / 2 + B 12 / 2 + B 13 / 2) + B 14 / 2 + B 15 / 2)
    (by simp [total_cons, total_nil, restrictBoard]; omega)
  have hle : leBoard (addBoard (single 5 (B 5)) (addBoard (restrictBoard [8, 9, 10] B) (restrictBoard [11, 12, 13, 14, 15] B)))
      (restrictBoard [5, 8, 9, 10, 11, 12, 13, 14, 15] B) := fun u => by
    unfold addBoard single restrictBoard
    rcases fin16_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have heq : dto (B 5) (total [8, 9, 10] (fun x => B x / 2)) (total [8, 9, 10] (fun x => B x % 2))
      ((B 11 / 2 + B 12 / 2 + B 13 / 2) + B 14 / 2 + B 15 / 2) =
      dto (B 5) (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2)
      ((B 11 / 2 + B 12 / 2 + B 13 / 2) + B 14 / 2 + B 15 / 2) := by
    simp only [total_cons, total_nil]; congr 1 <;> omega
  rw [heq] at h1; exact delivers_mono G16_ttf hle h1

private theorem g16_bot_deliver_6 (B : Board (Fin 16)) :
    Delivers G16_ttf (restrictBoard [6, 8, 9, 10, 11, 12, 13, 14, 15] B) 6
      (dto (B 6) (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2)
        ((B 8 / 2 + B 9 / 2 + B 10 / 2) + B 14 / 2 + B 15 / 2)) := by
  have h1 := star_layer_deliver G16_ttf 6 [11, 12, 13] [8, 9, 10, 14, 15]
    (by decide) (by decide) (by decide)
    (fun x hx => by revert x hx; decide)
    (fun y hy x hx => by revert y hy x hx; decide)
    B (restrictBoard [8, 9, 10, 14, 15] B)
    ((B 8 / 2 + B 9 / 2 + B 10 / 2) + B 14 / 2 + B 15 / 2)
    (by simp [total_cons, total_nil, restrictBoard]; omega)
  have hle : leBoard (addBoard (single 6 (B 6)) (addBoard (restrictBoard [11, 12, 13] B) (restrictBoard [8, 9, 10, 14, 15] B)))
      (restrictBoard [6, 8, 9, 10, 11, 12, 13, 14, 15] B) := fun u => by
    unfold addBoard single restrictBoard
    rcases fin16_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have heq : dto (B 6) (total [11, 12, 13] (fun x => B x / 2)) (total [11, 12, 13] (fun x => B x % 2))
      ((B 8 / 2 + B 9 / 2 + B 10 / 2) + B 14 / 2 + B 15 / 2) =
      dto (B 6) (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2)
      ((B 8 / 2 + B 9 / 2 + B 10 / 2) + B 14 / 2 + B 15 / 2) := by
    simp only [total_cons, total_nil]; congr 1 <;> omega
  rw [heq] at h1; exact delivers_mono G16_ttf hle h1

private theorem g16_bot_deliver_7 (B : Board (Fin 16)) :
    Delivers G16_ttf (restrictBoard [7, 8, 9, 10, 11, 12, 13, 14, 15] B) 7
      (dto (B 7) (B 14 / 2) (B 14 % 2)
        ((B 8 / 2 + B 9 / 2 + B 10 / 2) + (B 11 / 2 + B 12 / 2 + B 13 / 2) + B 15 / 2)) := by
  have h1 := star_layer_deliver G16_ttf 7 [14] [8, 9, 10, 11, 12, 13, 15]
    (by decide) (by decide) (by decide)
    (fun x hx => by revert x hx; decide)
    (fun y hy x hx => by revert y hy x hx; decide)
    B (restrictBoard [8, 9, 10, 11, 12, 13, 15] B)
    ((B 8 / 2 + B 9 / 2 + B 10 / 2) + (B 11 / 2 + B 12 / 2 + B 13 / 2) + B 15 / 2)
    (by simp [total_cons, total_nil, restrictBoard]; omega)
  have hle : leBoard (addBoard (single 7 (B 7)) (addBoard (restrictBoard [14] B) (restrictBoard [8, 9, 10, 11, 12, 13, 15] B)))
      (restrictBoard [7, 8, 9, 10, 11, 12, 13, 14, 15] B) := fun u => by
    unfold addBoard single restrictBoard
    rcases fin16_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have heq : dto (B 7) (total [14] (fun x => B x / 2)) (total [14] (fun x => B x % 2))
      ((B 8 / 2 + B 9 / 2 + B 10 / 2) + (B 11 / 2 + B 12 / 2 + B 13 / 2) + B 15 / 2) =
      dto (B 7) (B 14 / 2) (B 14 % 2)
      ((B 8 / 2 + B 9 / 2 + B 10 / 2) + (B 11 / 2 + B 12 / 2 + B 13 / 2) + B 15 / 2) := by
    simp only [total_cons, total_nil]; congr 1 <;> omega
  rw [heq] at h1; exact delivers_mono G16_ttf hle h1

/-- Disjoint 2-group delivery from `L2 ∪ L3 ∪ L4` to root `0` (via vertex `1`). -/
private theorem g16_bot_disjoint_solve0 (B : Board (Fin 16))
    (v₁ v₂ : Fin 16) (X₁ X₂ Y : List (Fin 16))
    (hX1nd : X₁.Nodup) (hX2nd : X₂.Nodup) (hYnd : Y.Nodup)
    (hX1ne : X₁ ≠ []) (hX2ne : X₂ ≠ [])
    (hv1ne : v₁ ≠ v₂)
    (hv1X1 : v₁ ∉ X₁) (hv1X2 : v₁ ∉ X₂) (hv1Y : v₁ ∉ Y)
    (hv2X1 : v₂ ∉ X₁) (hv2X2 : v₂ ∉ X₂) (hv2Y : v₂ ∉ Y)
    (hX12 : ∀ x ∈ X₁, x ∉ X₂) (hX1Y : ∀ x ∈ X₁, x ∉ Y) (hX2Y : ∀ x ∈ X₂, x ∉ Y)
    (hv1_1 : G16_ttf.adj v₁ 1) (hv2_1 : G16_ttf.adj v₂ 1)
    (hX1v1 : ∀ x ∈ X₁, G16_ttf.adj x v₁) (hX2v2 : ∀ x ∈ X₂, G16_ttf.adj x v₂)
    (hYX1 : ∀ y ∈ Y, ∀ x ∈ X₁, G16_ttf.adj y x) (hYX2 : ∀ y ∈ Y, ∀ x ∈ X₂, G16_ttf.adj y x)
    (hq : need2 (B v₁) (total X₁ (fun x => B x / 2)) (total X₁ (fun x => B x % 2)) +
          need2 (B v₂) (total X₂ (fun x => B x / 2)) (total X₂ (fun x => B x % 2)) ≤
          total Y (fun y => B y / 2)) :
    Delivers G16_ttf B 0 1 := by
  let q1 := need2 (B v₁) (total X₁ (fun x => B x / 2)) (total X₁ (fun x => B x % 2))
  let q2 := need2 (B v₂) (total X₂ (fun x => B x / 2)) (total X₂ (fun x => B x % 2))
  rcases split_pairs_on_list Y hYnd B q1 q2 hq with ⟨s1, s2, hsle, hs1, hs2, hq1, hq2⟩
  have hd1 := star_layer_deliver G16_ttf v₁ X₁ Y hX1nd hYnd hX1ne hX1v1 hYX1 B s1 q1 hq1
  have hd2 := star_layer_deliver G16_ttf v₂ X₂ Y hX2nd hYnd hX2ne hX2v2 hYX2 B s2 q2 hq2
  have hge1 : 2 ≤ dto (B v₁) (total X₁ (fun x => B x / 2)) (total X₁ (fun x => B x % 2)) q1 :=
    dto_ge2_of_need2 _ _ _ _ (Nat.le_refl _)
  have hge2 : 2 ≤ dto (B v₂) (total X₂ (fun x => B x / 2)) (total X₂ (fun x => B x % 2)) q2 :=
    dto_ge2_of_need2 _ _ _ _ (Nat.le_refl _)
  rcases hd1 with ⟨E1, hr1, hE1⟩
  rcases hd2 with ⟨E2, hr2, hE2⟩
  have hle_B : leBoard
      (addBoard (addBoard (single v₁ (B v₁)) (addBoard (restrictBoard X₁ B) s1))
                (addBoard (single v₂ (B v₂)) (addBoard (restrictBoard X₂ B) s2))) B := fun u => by
    unfold addBoard single restrictBoard
    have hs := hsle u; dsimp only [addBoard, restrictBoard] at hs
    by_cases hu1 : u = v₁
    · subst hu1; simp only [hv1ne, hv1X1, hv1X2, hv1Y, ↓reduceIte] at hs ⊢; omega
    · by_cases hu2 : u = v₂
      · subst hu2; simp only [hu1, hv2X1, hv2X2, hv2Y, ↓reduceIte] at hs ⊢; omega
      · by_cases hx1 : u ∈ X₁
        · have hx2 : u ∉ X₂ := hX12 u hx1; have hy : u ∉ Y := hX1Y u hx1
          simp only [hu1, hu2, hx1, hx2, hy, ↓reduceIte] at hs ⊢; omega
        · by_cases hx2 : u ∈ X₂
          · have hy : u ∉ Y := hX2Y u hx2
            simp only [hu1, hu2, hx1, hx2, hy, ↓reduceIte] at hs ⊢; omega
          · by_cases hy : u ∈ Y
            · simp only [hu1, hu2, hx1, hx2, hy, ↓reduceIte] at hs ⊢; omega
            · simp only [hu1, hu2, hx1, hx2, hy, ↓reduceIte] at hs ⊢; omega
  rcases reach_mono G16_ttf hle_B (reach_add G16_ttf hr1 hr2) with ⟨Emid, hrmid, hEmid⟩
  have hpush1 : Reach G16_ttf (addBoard (single v₁ 2) (single v₂ 2)) (single 0 1) := by
    have heq : addBoard (single (1 : Fin 16) 1) (single (1 : Fin 16) 1) = single (1 : Fin 16) 2 := by
      funext x; unfold addBoard single; split <;> omega
    exact reach_trans (heq ▸ reach_add G16_ttf (reach_edge_push G16_ttf hv1_1 1) (reach_edge_push G16_ttf hv2_1 1))
      (reach_edge_push G16_ttf (by decide : G16_ttf.adj 1 0) 1)
  have hle_mid : leBoard (addBoard (single v₁ 2) (single v₂ 2)) Emid := fun u => by
    unfold addBoard single
    by_cases hu1 : u = v₁
    · subst hu1; simp only [hv1ne, ↓reduceIte, Nat.add_zero]; have := hEmid u; dsimp only [addBoard] at this; omega
    · by_cases hu2 : u = v₂
      · subst hu2; simp only [hu1, ↓reduceIte, Nat.zero_add]; have := hEmid u; dsimp only [addBoard] at this; omega
      · simp only [hu1, hu2, ↓reduceIte, Nat.add_zero]; exact Nat.zero_le _
  rcases reach_mono G16_ttf hle_mid hpush1 with ⟨Ef, hrf, hEf⟩
  exact ⟨Ef, reach_trans hrmid hrf, by have := hEf 0; simp [single] at this; exact this⟩

/-- **Orbit Rep 6 (`r = 1`):** analytic Class-0 proof via `g16_bot_le1_arith`. -/
theorem g16_root1_class0 : HasExactRootedPrice G16_ttf 1 1 16 := by
  refine ⟨?_, g16_root_lower 1⟩
  intro B hBm; rw [g16_mass_eq] at hBm
  apply Classical.byContradiction; intro hns
  have h1 := g16_win_root hns
  have h0 := g16_win_adj hns (by decide : G16_ttf.adj 0 1)
  have h5 := g16_win_adj hns (by decide : G16_ttf.adj 5 1)
  have h6 := g16_win_adj hns (by decide : G16_ttf.adj 6 1)
  have h7 := g16_win_adj hns (by decide : G16_ttf.adj 7 1)
  have h2_0 := g16_win_2path hns (by decide : G16_ttf.adj 2 0) (by decide)
  have h3_0 := g16_win_2path hns (by decide : G16_ttf.adj 3 0) (by decide)
  have h4_0 := g16_win_2path hns (by decide : G16_ttf.adj 4 0) (by decide)
  have hmerge0 : ∀ x y : Fin 16, x ≠ y → G16_ttf.adj x 0 → G16_ttf.adj y 0 → 2 ≤ B x → B y ≤ 1 :=
    fun x y hxy hx hy hBx => by
      by_cases h : B y ≤ 1; exact h
      exact False.elim (g16_win_2merge hns hxy hx hy (by decide) hBx (by omega))
  -- Case 1: some `u ∈ {2, 3, 4}` has `B u ≥ 2` → `u` pushes 1 to any of `{5,6,7}`, so bottom cannot deliver even 1 to `{5,6,7}`!
  have hcase_234 : ∀ u : Fin 16, (u = 2 ∨ u = 3 ∨ u = 4) → 2 ≤ B u → False := fun u hu hBu => by
    have hu_le3 : B u ≤ 3 := by rcases hu with rfl | rfl | rfl; exact h2_0.1; exact h3_0.1; exact h4_0.1
    have htop : B 0 + B 1 + B 2 + B 3 + B 4 ≤ 5 := by
      rcases hu with rfl | rfl | rfl
      · have := h2_0.2 hBu; have := hmerge0 2 3 (by decide) (by decide) (by decide) hBu
        have := hmerge0 2 4 (by decide) (by decide) (by decide) hBu; omega
      · have := h3_0.2 hBu; have := hmerge0 3 2 (by decide) (by decide) (by decide) hBu
        have := hmerge0 3 4 (by decide) (by decide) (by decide) hBu; omega
      · have := h4_0.2 hBu; have := hmerge0 4 2 (by decide) (by decide) (by decide) hBu
        have := hmerge0 4 3 (by decide) (by decide) (by decide) hBu; omega
    have hu5 : G16_ttf.adj u 5 := by rcases hu with rfl | rfl | rfl <;> decide
    have hu6 : G16_ttf.adj u 6 := by rcases hu with rfl | rfl | rfl <;> decide
    have hu7 : G16_ttf.adj u 7 := by rcases hu with rfl | rfl | rfl <;> decide
    have h5z := (g16_win_2path hns hu5 (by decide)).2 hBu
    have h6z := (g16_win_2path hns hu6 (by decide)).2 hBu
    have h7z := (g16_win_2path hns hu7 (by decide)).2 hBu
    have hno2_L3 : ∀ w v : Fin 16, w ≠ u → G16_ttf.adj w v → G16_ttf.adj u v → G16_ttf.adj v 1 → B w ≤ 1 :=
      fun w v hwu hwv huv hv1 => by
        by_cases h : B w ≤ 1; exact h
        exact False.elim (g16_win_2merge hns hwu hwv huv hv1 (by omega) hBu)
    have h8 := hno2_L3 8 5 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) hu5 (by decide)
    have h9 := hno2_L3 9 5 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) hu5 (by decide)
    have h10 := hno2_L3 10 5 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) hu5 (by decide)
    have h11 := hno2_L3 11 6 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) hu6 (by decide)
    have h12 := hno2_L3 12 6 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) hu6 (by decide)
    have h13 := hno2_L3 13 6 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) hu6 (by decide)
    have h14 := hno2_L3 14 7 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) hu7 (by decide)
    by_cases h15g : 2 ≤ B 15
    · -- `15` pushes 1 to `8` (or `9..14`): if `B w ≥ 1`, `w` reaches 2 → pushes 1 to `5/6/7`, merging with `u`!
      have h15le3 : B 15 ≤ 3 := by
        by_cases h : B 15 ≤ 3; exact h
        have hle : leBoard (addBoard (single u 2) (single 15 4)) B := fun x => by
          unfold addBoard single
          have hu15 : u ≠ 15 := by rcases hu with rfl | rfl | rfl <;> decide
          by_cases hxu : x = u
          · rw [hxu]; simp only [↓reduceIte, hu15, Nat.add_zero]; exact hBu
          · by_cases hx15 : x = 15
            · rw [hx15]; simp only [↓reduceIte, Ne.symm hu15, Nat.zero_add]; omega
            · simp only [hxu, hx15, ↓reduceIte, Nat.add_zero]; exact Nat.zero_le _
        have hr15 : Reach G16_ttf (single 15 4) (single 5 1) :=
          reach_trans (reach_edge_push G16_ttf (by decide : G16_ttf.adj 15 8) 2)
            (reach_edge_push G16_ttf (by decide : G16_ttf.adj 8 5) 1)
        have heq5 : addBoard (single (5 : Fin 16) 1) (single (5 : Fin 16) 1) = single (5 : Fin 16) 2 := by
          funext x; unfold addBoard single; split <;> omega
        have hrall := reach_trans (heq5 ▸ reach_add G16_ttf (reach_edge_push G16_ttf hu5 1) hr15)
          (reach_edge_push G16_ttf (by decide : G16_ttf.adj 5 1) 1)
        exact absurd (delivers_mono G16_ttf hle ⟨single 1 1, hrall, by simp [single]⟩) hns
      have hkill : ∀ w v : Fin 16, w ≠ u → w ≠ 15 → G16_ttf.adj 15 w → G16_ttf.adj w v → G16_ttf.adj u v → G16_ttf.adj v 1 → B w = 0 :=
        fun w v hwu hw15 h15w hwv huv hv1 => by
          by_cases h0 : B w = 0; exact h0
          have hu15 : u ≠ 15 := by rcases hu with rfl | rfl | rfl <;> decide
          have hle : leBoard (addBoard (single u 2) (addBoard (single 15 2) (single w 1))) B := fun x => by
            unfold addBoard single
            by_cases hxu : x = u; subst hxu; simp [hu15, Ne.symm hwu]; omega
            by_cases hx15 : x = 15; subst hx15; simp [hxu, Ne.symm hw15]; omega
            by_cases hxw : x = w; subst hxw; simp [hxu, hx15]; omega; simp [hxu, hx15, hxw]
          have hrw : Reach G16_ttf (addBoard (single 15 2) (single w 1)) (single v 1) := by
            have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext x; unfold addBoard single; split <;> omega
            exact reach_trans (heq ▸ reach_add_right G16_ttf _ (reach_edge_push G16_ttf h15w 1))
              (reach_edge_push G16_ttf hwv 1)
          have heqv : addBoard (single v 1) (single v 1) = single v 2 := by funext x; unfold addBoard single; split <;> omega
          have hrall := reach_trans (heqv ▸ reach_add G16_ttf (reach_edge_push G16_ttf huv 1) hrw)
            (reach_edge_push G16_ttf hv1 1)
          exact absurd (delivers_mono G16_ttf hle ⟨single 1 1, hrall, by simp [single]⟩) hns
      have := hkill 8 5 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide) hu5 (by decide)
      have := hkill 9 5 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide) hu5 (by decide)
      have := hkill 10 5 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide) hu5 (by decide)
      have := hkill 11 6 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide) hu6 (by decide)
      have := hkill 12 6 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide) hu6 (by decide)
      have := hkill 13 6 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide) hu6 (by decide)
      have := hkill 14 7 (by rcases hu with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide) hu7 (by decide)
      omega
    · omega
  by_cases h2g : 2 ≤ B 2; exact hcase_234 2 (Or.inl rfl) h2g
  by_cases h3g : 2 ≤ B 3; exact hcase_234 3 (Or.inr (Or.inl rfl)) h3g
  by_cases h4g : 2 ≤ B 4; exact hcase_234 4 (Or.inr (Or.inr rfl)) h4g
  -- Now `B 0..4 ≤ 4`, and bottom half cannot deliver `2` to any of `5, 6, 7`!
  have hd5 : dto (B 5) (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2)
      ((B 11 / 2 + B 12 / 2 + B 13 / 2) + B 14 / 2 + B 15 / 2) ≤ 1 := by
    apply Classical.byContradiction; intro h
    rcases delivers_mono G16_ttf (restrictBoard_le _ B) (g16_bot_deliver_5 B) with ⟨E, hr, hE⟩
    rcases delivers_of_walkLen G16_ttf (.step (by decide : G16_ttf.adj 5 1) (.refl 1)) (B := E) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
    exact absurd ⟨Ef, reach_trans hr hrf, hEf⟩ hns
  have hd6 : dto (B 6) (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2)
      ((B 8 / 2 + B 9 / 2 + B 10 / 2) + B 14 / 2 + B 15 / 2) ≤ 1 := by
    apply Classical.byContradiction; intro h
    rcases delivers_mono G16_ttf (restrictBoard_le _ B) (g16_bot_deliver_6 B) with ⟨E, hr, hE⟩
    rcases delivers_of_walkLen G16_ttf (.step (by decide : G16_ttf.adj 6 1) (.refl 1)) (B := E) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
    exact absurd ⟨Ef, reach_trans hr hrf, hEf⟩ hns
  have hd7 : dto (B 7) (B 14 / 2) (B 14 % 2)
      ((B 8 / 2 + B 9 / 2 + B 10 / 2) + (B 11 / 2 + B 12 / 2 + B 13 / 2) + B 15 / 2) ≤ 1 := by
    apply Classical.byContradiction; intro h
    rcases delivers_mono G16_ttf (restrictBoard_le _ B) (g16_bot_deliver_7 B) with ⟨E, hr, hE⟩
    rcases delivers_of_walkLen G16_ttf (.step (by decide : G16_ttf.adj 7 1) (.refl 1)) (B := E) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
    exact absurd ⟨Ef, reach_trans hr hrf, hEf⟩ hns
  have hbot := g16_bot_le1_arith (B 5) (B 6) (B 7)
    (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2)
    (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2)
    (B 14 / 2) (B 14 % 2) (B 15 / 2) (B 15 % 2)
    h5 h6 h7 (by omega) (by omega) (by omega) (by omega) hd5 hd6 hd7
  omega

/-- **Orbit Rep 7 (`r = 0`):** analytic Class-0 proof via `g16_bot_le1_arith` (when `m1 ≥ 1`)
and `g16_bot_m0_arith` (when `m1 = 0`). -/
theorem g16_root0_class0 : HasExactRootedPrice G16_ttf 0 1 16 := by
  refine ⟨?_, g16_root_lower 0⟩
  intro B hBm; rw [g16_mass_eq] at hBm
  apply Classical.byContradiction; intro hns
  have h0 := g16_win_root hns
  have h1 := g16_win_adj hns (by decide : G16_ttf.adj 1 0)
  have h2 := g16_win_adj hns (by decide : G16_ttf.adj 2 0)
  have h3 := g16_win_adj hns (by decide : G16_ttf.adj 3 0)
  have h4 := g16_win_adj hns (by decide : G16_ttf.adj 4 0)
  by_cases hm1 : 1 ≤ B 1 + B 2 + B 3 + B 4
  · -- Pick an occupied `u ∈ {1, 2, 3, 4}`; then `B 5, B 6, B 7 ≤ 1` and bottom cannot deliver `2` to any of `{5, 6, 7}`!
    have hex_u : ∃ u : Fin 16, (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) ∧ 1 ≤ B u := by
      by_cases c1 : 1 ≤ B 1; exact ⟨1, Or.inl rfl, c1⟩
      by_cases c2 : 1 ≤ B 2; exact ⟨2, Or.inr (Or.inl rfl), c2⟩
      by_cases c3 : 1 ≤ B 3; exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), c3⟩
      exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
    rcases hex_u with ⟨u, hu, hBu⟩
    have hu0 : G16_ttf.adj u 0 := by rcases hu with rfl | rfl | rfl | rfl <;> decide
    have h5u : G16_ttf.adj 5 u := by rcases hu with rfl | rfl | rfl | rfl <;> decide
    have h6u : G16_ttf.adj 6 u := by rcases hu with rfl | rfl | rfl | rfl <;> decide
    have h7u : G16_ttf.adj 7 u := by rcases hu with rfl | rfl | rfl | rfl <;> decide
    have h5le : B 5 ≤ 1 := by by_cases h : B 5 ≤ 1; exact h; have := (g16_win_2path hns h5u hu0).2 (by omega); omega
    have h6le : B 6 ≤ 1 := by by_cases h : B 6 ≤ 1; exact h; have := (g16_win_2path hns h6u hu0).2 (by omega); omega
    have h7le : B 7 ≤ 1 := by by_cases h : B 7 ≤ 1; exact h; have := (g16_win_2path hns h7u hu0).2 (by omega); omega
    have hkill_bot2 : ∀ (S : List (Fin 16)) (v : Fin 16) (k : Nat),
        u ∉ S → G16_ttf.adj v u → Delivers G16_ttf (restrictBoard S B) v k → k ≤ 1 := by
      intro S v k hunS hvu hdel
      by_cases hle : k ≤ 1; exact hle
      have hle_B : leBoard (addBoard (restrictBoard S B) (single u 1)) B := fun x => by
        unfold addBoard restrictBoard single
        by_cases hxu : x = u; subst hxu; simp [hunS]; omega
        by_cases hxS : x ∈ S; simp [hxu, hxS]; simp [hxu, hxS]
      rcases hdel with ⟨E1, hr1, hE1⟩
      rcases reach_mono G16_ttf hle_B (reach_add_right G16_ttf (single u 1) hr1) with ⟨E2, hr2, hE2⟩
      have hv2 : 2 ≤ E2 v := by have := hE2 v; dsimp only [addBoard] at this; omega
      have hu1 : 1 ≤ E2 u := by have := hE2 u; dsimp only [addBoard, single] at this; simp at this; omega
      have hvu_ne : v ≠ u := fun h => G16_ttf.irrefl v (h ▸ hvu)
      have hle2 : leBoard (addBoard (single v 2) (single u 1)) E2 := fun x => by
        unfold addBoard single; by_cases hxv : x = v; subst hxv; simp [hvu_ne]; omega
        by_cases hxu : x = u; subst hxu; simp [hxv]; omega; simp [hxv, hxu]
      have hru2 : Reach G16_ttf (addBoard (single v 2) (single u 1)) (single u 2) := by
        have heq : addBoard (single u 1) (single u 1) = single u 2 := by funext x; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right G16_ttf _ (reach_edge_push G16_ttf hvu 1)
      rcases reach_mono G16_ttf hle2 (reach_trans hru2 (reach_edge_push G16_ttf hu0 1)) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr2 hrf, by have := hEf 0; simp [single] at this; exact this⟩ hns
    have hd5 := hkill_bot2 [5, 8, 9, 10, 11, 12, 13, 14, 15] 5 _ (by rcases hu with rfl | rfl | rfl | rfl <;> decide) h5u (g16_bot_deliver_5 B)
    have hd6 := hkill_bot2 [6, 8, 9, 10, 11, 12, 13, 14, 15] 6 _ (by rcases hu with rfl | rfl | rfl | rfl <;> decide) h6u (g16_bot_deliver_6 B)
    have hd7 := hkill_bot2 [7, 8, 9, 10, 11, 12, 13, 14, 15] 7 _ (by rcases hu with rfl | rfl | rfl | rfl <;> decide) h7u (g16_bot_deliver_7 B)
    have hbot := g16_bot_le1_arith (B 5) (B 6) (B 7)
      (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2)
      (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2)
      (B 14 / 2) (B 14 % 2) (B 15 / 2) (B 15 % 2)
      h5le h6le h7le (by omega) (by omega) (by omega) (by omega) hd5 hd6 hd7
    omega
  · -- Case `m1 = 0`: `B 0 = B 1 = B 2 = B 3 = B 4 = 0`; apply `g16_bot_m0_arith`!
    have hL2_le1 : B 5 / 2 + B 6 / 2 + B 7 / 2 ≤ 1 := by
      have h5_3 := (g16_win_2path hns (by decide : G16_ttf.adj 5 1) (by decide)).1
      have h6_3 := (g16_win_2path hns (by decide : G16_ttf.adj 6 1) (by decide)).1
      have h7_3 := (g16_win_2path hns (by decide : G16_ttf.adj 7 1) (by decide)).1
      have h56 : 2 ≤ B 5 → B 6 ≤ 1 := fun h => by by_cases h' : B 6 ≤ 1; exact h'; exact False.elim (g16_win_2merge hns (by decide) (by decide : G16_ttf.adj 5 1) (by decide : G16_ttf.adj 6 1) (by decide) h (by omega))
      have h57 : 2 ≤ B 5 → B 7 ≤ 1 := fun h => by by_cases h' : B 7 ≤ 1; exact h'; exact False.elim (g16_win_2merge hns (by decide) (by decide : G16_ttf.adj 5 1) (by decide : G16_ttf.adj 7 1) (by decide) h (by omega))
      have h67 : 2 ≤ B 6 → B 7 ≤ 1 := fun h => by by_cases h' : B 7 ≤ 1; exact h'; exact False.elim (g16_win_2merge hns (by decide) (by decide : G16_ttf.adj 6 1) (by decide : G16_ttf.adj 7 1) (by decide) h (by omega))
      by_cases c5 : 2 ≤ B 5
      · have := h56 c5; have := h57 c5; omega
      · by_cases c6 : 2 ≤ B 6
        · have := h67 c6; omega
        · omega
    have hno4 : ∀ (v : Fin 16) (k : Nat), G16_ttf.adj v 1 → Delivers G16_ttf B v k → k ≤ 3 := fun v k hv1 hdel => by
      by_cases h : k ≤ 3; exact h
      rcases hdel with ⟨E, hr, hE⟩
      rcases delivers_of_walkLen G16_ttf (.step hv1 (.step (by decide : G16_ttf.adj 1 0) (.refl 0))) (B := E) (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans hr hrf, hEf⟩ hns
    have hd5 := hno4 5 _ (by decide) (delivers_mono G16_ttf (restrictBoard_le _ B) (g16_bot_deliver_5 B))
    have hd6 := hno4 6 _ (by decide) (delivers_mono G16_ttf (restrictBoard_le _ B) (g16_bot_deliver_6 B))
    have hd7 := hno4 7 _ (by decide) (delivers_mono G16_ttf (restrictBoard_le _ B) (g16_bot_deliver_7 B))
    have hAB : B 15 / 2 + B 14 / 2 <
        need2 (B 5) (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2) +
        need2 (B 6) (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2) := by
      apply Classical.byContradiction; intro hge
      exact hns (g16_bot_disjoint_solve0 B 5 6 [8, 9, 10] [11, 12, 13] [14, 15]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun x hx => by revert x hx; decide) (fun x hx => by revert x hx; decide)
        (fun y hy x hx => by revert y hy x hx; decide) (fun y hy x hx => by revert y hy x hx; decide)
        (by simp only [total_cons, total_nil, Nat.add_zero, ← Nat.add_assoc]; omega))
    have hAC : B 15 / 2 + (B 11 / 2 + B 12 / 2 + B 13 / 2) <
        need2 (B 5) (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2) +
        need2 (B 7) (B 14 / 2) (B 14 % 2) := by
      apply Classical.byContradiction; intro hge
      exact hns (g16_bot_disjoint_solve0 B 5 7 [8, 9, 10] [14] [11, 12, 13, 15]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun x hx => by revert x hx; decide) (fun x hx => by revert x hx; decide)
        (fun y hy x hx => by revert y hy x hx; decide) (fun y hy x hx => by revert y hy x hx; decide)
        (by simp only [total_cons, total_nil, Nat.add_zero, ← Nat.add_assoc]; omega))
    have hBC : B 15 / 2 + (B 8 / 2 + B 9 / 2 + B 10 / 2) <
        need2 (B 6) (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2) +
        need2 (B 7) (B 14 / 2) (B 14 % 2) := by
      apply Classical.byContradiction; intro hge
      exact hns (g16_bot_disjoint_solve0 B 6 7 [11, 12, 13] [14] [8, 9, 10, 15]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun x hx => by revert x hx; decide) (fun x hx => by revert x hx; decide)
        (fun y hy x hx => by revert y hy x hx; decide) (fun y hy x hx => by revert y hy x hx; decide)
        (by simp only [total_cons, total_nil, Nat.add_zero, ← Nat.add_assoc]; omega))
    have hbot := g16_bot_m0_arith (B 5) (B 6) (B 7)
      (B 8 / 2 + B 9 / 2 + B 10 / 2) (B 8 % 2 + B 9 % 2 + B 10 % 2)
      (B 11 / 2 + B 12 / 2 + B 13 / 2) (B 11 % 2 + B 12 % 2 + B 13 % 2)
      (B 14 / 2) (B 14 % 2) (B 15 / 2) (B 15 % 2)
      hL2_le1 (by omega) (by omega) (by omega) (by omega) hd5 hd6 hd7 hAB hAC hBC
    omega

/-- **Global Class-0 Theorem for `G16_ttf`:** every root `r : Fin 16` has exact pebbling price `16`. -/
theorem g16_global_class0 :
    (∀ r : Fin 16, HasExactRootedPrice G16_ttf r 1 16) ∧
    HasExactGlobalKPrice G16_ttf 1 16 := by
  have hall : ∀ r : Fin 16, HasExactRootedPrice G16_ttf r 1 16 := fun r => by
    rcases g16_orbit_rep r with ⟨r0, hr0, iso, hiso⟩
    have hbase : HasExactRootedPrice G16_ttf r0 1 16 := by
      rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact g16_root0_class0
      · exact g16_root1_class0
      · exact g16_root5_class0
      · exact g16_root7_class0
      · exact g16_root8_class0
      · exact g16_root14_class0
      · exact g16_root15_class0
    refine ⟨fun B hBm => ?_, g16_root_lower r⟩
    have hBm' : 16 ≤ mass G16_ttf (iso.symm.mapBoard B) := by rw [iso.symm.mapBoard_mass]; exact hBm
    have hdel := iso.map_delivers (hbase.1 (iso.symm.mapBoard B) hBm')
    have heq : iso.mapBoard (iso.symm.mapBoard B) = B := by
      funext x; simp only [GraphIso.mapBoard, GraphIso.symm]; exact congrArg B (iso.right_inv x)
    rw [heq, hiso] at hdel; exact hdel
  refine ⟨hall, fun r => (hall r).1, fun hpos => ?_⟩
  exact ⟨0, g16_root_lower 0 hpos⟩

/-! ## 5. Explicit Odd-2PP & 2PP Failure Board `g16_B19` on `G16_ttf` -/

def g16_B19 : Board (Fin 16)
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 => 1
  | 15 => 19
  | _ => 0

/-- **Paper D Climax (`G16_ttf` Refutes Global/Rooted Odd-2PP and 2PP):**
On the 16-vertex, 48-edge, diameter-4, 3-connected, true-twin-free, globally Class-0 graph
`G16_ttf`, the board `g16_B19 = 1_{8..14} + 19 e_{15}` has mass `26`, odd count `8`,
support size `8` (exceeding `2π - oddCount + 1 = 25` and `2π - supportSize + 1 = 25`),
yet fails 2-delivery at root `0`. -/
theorem thm_g16_refutes_odd2pp_and_2pp :
    mass G16_ttf g16_B19 = 26 ∧
    oddCount G16_ttf g16_B19 = 8 ∧
    supportSize G16_ttf g16_B19 = 8 ∧
    ¬ Delivers G16_ttf g16_B19 0 2 ∧
    ¬ HasRootedOdd2PP G16_ttf g16_connected 0 ∧
    ¬ HasGlobalOdd2PP G16_ttf g16_connected ∧
    ¬ HasRooted2PP G16_ttf g16_connected 0 ∧
    ¬ HasGlobal2PP G16_ttf g16_connected := by
  have hm : mass G16_ttf g16_B19 = 26 := by decide
  have ho : oddCount G16_ttf g16_B19 = 8 := by decide
  have hs : supportSize G16_ttf g16_B19 = 8 := by decide
  have hfail : ¬ Delivers G16_ttf g16_B19 0 2 := by
    rintro ⟨E, hr, hE0⟩
    rcases reach_exists_flow G16_ttf hr with ⟨y, hadj, hbal⟩
    let pw : Fin 9 → Nat := fun p =>
      if p.val = 0 then 16 else if p.val = 1 then 8 else if p.val ≤ 4 then 4
      else if p.val ≤ 7 then 2 else 1
    let w : Fin 16 → Nat := fun v => pw (g16Part v)
    have hpw : ∀ p q : Fin 9, g16PartAdj p q = true → pw q ≤ 2 * pw p := by decide
    have hpw_ge2 : ∀ p q : Fin 9, g16PartAdj p q = true → pw q ≠ 2 * pw p → 2 ≤ 2 * pw p - pw q := by decide
    have hw : ∀ u v : Fin 16, G16_ttf.adj u v → w v ≤ 2 * w u := fun u v h => hpw (g16Part u) (g16Part v) h
    have hid := flow_weighted_identity G16_ttf hadj hbal w hw
    have hRHS : total G16_ttf.verts (fun v => w v * g16_B19 v) = 33 := by decide
    rw [hRHS] at hid
    have h0_le : 16 * E 0 ≤ total G16_ttf.verts (fun v => w v * E v) :=
      le_total_of_mem (f := fun v => w v * E v) (G16_ttf.complete 0)
    have hslack_le : total G16_ttf.verts (fun u => total G16_ttf.verts (fun v => (2 * w u - w v) * y u v)) ≤ 1 := by
      omega
    have hEv_zero : ∀ v : Fin 16, v ≠ 0 → 2 ≤ w v → E v = 0 := fun v hv0 hwg => by
      have h0v : w 0 * E 0 + w v * E v ≤ total G16_ttf.verts (fun x => w x * E x) := by
        have hle := total_le_total (xs := G16_ttf.verts)
          (f := fun x => (if x = 0 then w 0 * E 0 else 0) + (if x = v then w v * E v else 0))
          (g := fun x => w x * E x) (fun x _ => by
            by_cases hx0 : x = 0
            · subst hx0; simp [Ne.symm hv0]
            · by_cases hxv : x = v; subst hxv; simp [hx0]; simp [hx0, hxv])
        rw [total_add, total_ite_eq G16_ttf.nodup (G16_ttf.complete 0),
            total_ite_eq G16_ttf.nodup (G16_ttf.complete v)] at hle
        exact hle
      have hw0 : w 0 = 16 := rfl
      rw [hw0] at h0v
      by_cases hE : E v = 0; exact hE
      have : 2 * 1 ≤ w v * E v := Nat.mul_le_mul hwg (by omega)
      omega
    have hE15_le : E 15 ≤ 1 := by
      have h015 : w 0 * E 0 + w 15 * E 15 ≤ total G16_ttf.verts (fun x => w x * E x) := by
        have hle := total_le_total (xs := G16_ttf.verts)
          (f := fun x => (if x = 0 then w 0 * E 0 else 0) + (if x = 15 then w 15 * E 15 else 0))
          (g := fun x => w x * E x) (fun x _ => by
            by_cases hx0 : x = 0
            · subst hx0; simp
            · by_cases hx15 : x = 15; subst hx15; simp [hx0]; simp [hx0, hx15])
        rw [total_add, total_ite_eq G16_ttf.nodup (G16_ttf.complete 0),
            total_ite_eq G16_ttf.nodup (G16_ttf.complete 15)] at hle
        exact hle
      have hw0 : w 0 = 16 := rfl; have hw15 : w 15 = 1 := rfl
      rw [hw0, hw15] at h015; omega
    -- Every non-upward edge (where `¬ adj` or `2*w u - w v ≥ 2`) has zero flow!
    have hy0 : ∀ u v : Fin 16, (¬ G16_ttf.adj u v ∨ 2 ≤ 2 * w u - w v) → y u v = 0 := fun u v h => by
      rcases h with hna | hge
      · by_cases h0 : y u v = 0; exact h0; exact absurd (hadj u v (by omega)) hna
      · have h1 : (2 * w u - w v) * y u v ≤ total G16_ttf.verts (fun v' => (2 * w u - w v') * y u v') :=
          le_total_of_mem (f := fun v' => (2 * w u - w v') * y u v') (G16_ttf.complete v)
        have h2 : total G16_ttf.verts (fun v' => (2 * w u - w v') * y u v') ≤
            total G16_ttf.verts (fun u' => total G16_ttf.verts (fun v' => (2 * w u' - w v') * y u' v')) :=
          le_total_of_mem (f := fun u' => total G16_ttf.verts (fun v' => (2 * w u' - w v') * y u' v')) (G16_ttf.complete u)
        by_cases h0 : y u v = 0; exact h0
        have : 2 * 1 ≤ (2 * w u - w v) * y u v := Nat.mul_le_mul hge (by omega)
        omega
    -- Helper: sum of `y u v` over `G16_ttf.verts` collapses to the zero-slack upward edges!
    have hup_only : ∀ u v : Fin 16, w v ≠ 2 * w u → y u v = 0 := fun u v hne => by
      by_cases had : G16_ttf.adj u v
      · have hge2 : 2 ≤ 2 * w u - w v := hpw_ge2 (g16Part u) (g16Part v) had hne
        exact hy0 u v (Or.inr hge2)
      · exact hy0 u v (Or.inl had)
    have hfr : G16_ttf.verts = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
    -- Balance at 15: `E 15 + 2 * (y 15 8 + ... + y 15 14) = 19`
    have h15_bal : E 15 + 2 * (y 15 8 + y 15 9 + y 15 10 + y 15 11 + y 15 12 + y 15 13 + y 15 14) = 19 := by
      have hb := hbal 15; dsimp only [g16_B19] at hb
      have hin0 : total G16_ttf.verts (fun u => y u 15) = 0 :=
        total_zero_of_all_zero (fun u _ => hup_only u 15 (by revert u; decide))
      have hout : total G16_ttf.verts (fun v => y 15 v) =
          y 15 8 + y 15 9 + y 15 10 + y 15 11 + y 15 12 + y 15 13 + y 15 14 := by
        rw [hfr]; simp only [total_cons, total_nil]
        have hz : ∀ v : Fin 16, v ∉ ([8, 9, 10, 11, 12, 13, 14] : List (Fin 16)) → y 15 v = 0 := fun v hv =>
          hup_only 15 v (by revert v hv; decide)
        simp only [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
          hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), hz 15 (by decide),
          Nat.add_zero, Nat.zero_add]; omega
      rw [hin0, hout] at hb; omega
    -- Balance at every `j ∈ {8..14}` with unique upward parent `p`: `2 * y j p = 1 + y 15 j`
    have hL3_bal : ∀ j p : Fin 16,
        (∀ v : Fin 16, v ≠ p → ¬ G16_ttf.adj j v ∨ w v ≠ 2 * w j) →
        (∀ u : Fin 16, u ≠ 15 → ¬ G16_ttf.adj u j ∨ w j ≠ 2 * w u) →
        j ≠ 0 → 2 ≤ w j → g16_B19 j = 1 →
        2 * y j p = 1 + y 15 j := fun j p hout_z hin_z hj0 hwg hBj => by
      have hb := hbal j; rw [hEv_zero j hj0 hwg, hBj] at hb
      have hout : total G16_ttf.verts (fun v => y j v) = y j p := by
        have hc : total G16_ttf.verts (fun v => y j v) =
            total G16_ttf.verts (fun v => if v = p then y j p else 0) :=
          total_congr (fun v _ => by
            by_cases h : v = p
            · subst h; simp
            · simp only [h, ↓reduceIte]
              rcases hout_z v h with hna | hne
              · exact hy0 j v (Or.inl hna)
              · exact hup_only j v hne)
        rw [hc, total_ite_eq G16_ttf.nodup (G16_ttf.complete p)]
      have hin : total G16_ttf.verts (fun u => y u j) = y 15 j := by
        have hc : total G16_ttf.verts (fun u => y u j) =
            total G16_ttf.verts (fun u => if u = 15 then y 15 j else 0) :=
          total_congr (fun u _ => by
            by_cases h : u = 15
            · subst h; simp
            · simp only [h, ↓reduceIte]
              rcases hin_z u h with hna | hne
              · exact hy0 u j (Or.inl hna)
              · exact hup_only u j hne)
        rw [hc, total_ite_eq G16_ttf.nodup (G16_ttf.complete 15)]
      rw [hout, hin] at hb; omega
    have h8b : 2 * y 8 5 = 1 + y 15 8 := hL3_bal 8 5 (by decide) (by decide) (by decide) (by decide) rfl
    have h9b : 2 * y 9 5 = 1 + y 15 9 := hL3_bal 9 5 (by decide) (by decide) (by decide) (by decide) rfl
    have h10b : 2 * y 10 5 = 1 + y 15 10 := hL3_bal 10 5 (by decide) (by decide) (by decide) (by decide) rfl
    have h11b : 2 * y 11 6 = 1 + y 15 11 := hL3_bal 11 6 (by decide) (by decide) (by decide) (by decide) rfl
    have h12b : 2 * y 12 6 = 1 + y 15 12 := hL3_bal 12 6 (by decide) (by decide) (by decide) (by decide) rfl
    have h13b : 2 * y 13 6 = 1 + y 15 13 := hL3_bal 13 6 (by decide) (by decide) (by decide) (by decide) rfl
    have h14b : 2 * y 14 7 = 1 + y 15 14 := hL3_bal 14 7 (by decide) (by decide) (by decide) (by decide) rfl
    -- Balance at `5` and `6`: `y 8 5 + y 9 5 + y 10 5` and `y 11 6 + y 12 6 + y 13 6` are EVEN!
    have h5_even : ∃ k, 2 * k = y 8 5 + y 9 5 + y 10 5 := by
      have hb := hbal 5
      have hB5 : g16_B19 5 = 0 := rfl
      rw [hEv_zero 5 (by decide) (by decide), hB5] at hb
      have hin : total G16_ttf.verts (fun u => y u 5) = y 8 5 + y 9 5 + y 10 5 := by
        rw [hfr]; simp only [total_cons, total_nil]
        have hz : ∀ u : Fin 16, u ∉ ([8, 9, 10] : List (Fin 16)) → y u 5 = 0 := fun u hu => by
          by_cases had : G16_ttf.adj u 5
          · exact hup_only u 5 (by
              have : ∀ x : Fin 16, x ∉ ([8, 9, 10] : List (Fin 16)) → G16_ttf.adj x 5 → w 5 ≠ 2 * w x := by decide
              exact this u hu had)
          · exact hy0 u 5 (Or.inl had)
        simp only [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
          hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide),
          hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide),
          Nat.add_zero, Nat.zero_add]; omega
      rw [hin] at hb; exact ⟨total G16_ttf.verts (fun w => y 5 w), by omega⟩
    have h6_even : ∃ k, 2 * k = y 11 6 + y 12 6 + y 13 6 := by
      have hb := hbal 6
      have hB6 : g16_B19 6 = 0 := rfl
      rw [hEv_zero 6 (by decide) (by decide), hB6] at hb
      have hin : total G16_ttf.verts (fun u => y u 6) = y 11 6 + y 12 6 + y 13 6 := by
        rw [hfr]; simp only [total_cons, total_nil]
        have hz : ∀ u : Fin 16, u ∉ ([11, 12, 13] : List (Fin 16)) → y u 6 = 0 := fun u hu => by
          by_cases had : G16_ttf.adj u 6
          · exact hup_only u 6 (by
              have : ∀ x : Fin 16, x ∉ ([11, 12, 13] : List (Fin 16)) → G16_ttf.adj x 6 → w 6 ≠ 2 * w x := by decide
              exact this u hu had)
          · exact hy0 u 6 (Or.inl had)
        simp only [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
          hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide),
          hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 14 (by decide), hz 15 (by decide),
          Nat.add_zero, Nat.zero_add]; omega
      rw [hin] at hb; exact ⟨total G16_ttf.verts (fun w => y 6 w), by omega⟩
    rcases h5_even with ⟨k5, hk5⟩
    rcases h6_even with ⟨k6, hk6⟩
    -- Now `4 * k5 = 3 + sA` with `sA ≥ 3` ⇒ `sA ≥ 5`; `4 * k6 = 3 + sB` with `sB ≥ 3` ⇒ `sB ≥ 5`; `sC ≥ 1` ⇒ `sA + sB + sC ≥ 11 > 9`!
    clear hid h0_le hslack_le hEv_zero hy0 hup_only hL3_bal hbal hadj hr
    omega
  have hpi0 : piRooted G16_ttf g16_connected 0 1 = 16 :=
    exactRootedPrice_unique (piRooted_spec G16_ttf g16_connected 0 1) g16_root0_class0
  have hpiG : piK G16_ttf g16_connected 1 = 16 :=
    exactGlobalKPrice_unique (piK_spec G16_ttf g16_connected 1) g16_global_class0.2
  have hnodd_r : ¬ HasRootedOdd2PP G16_ttf g16_connected 0 := fun h =>
    hfail (h g16_B19 (by rw [hpi0, hm, ho]; omega))
  have hnodd_g : ¬ HasGlobalOdd2PP G16_ttf g16_connected := fun h =>
    hfail (h 0 g16_B19 (by rw [hpiG, hm, ho]; omega))
  have hn2pp_r : ¬ HasRooted2PP G16_ttf g16_connected 0 := fun h =>
    hnodd_r (rooted2PP_imp_rootedOdd2PP G16_ttf g16_connected 0 h)
  have hn2pp_g : ¬ HasGlobal2PP G16_ttf g16_connected := fun h =>
    hfail (h 0 g16_B19 (by rw [hpiG, hm, hs]; omega))
  exact ⟨hm, ho, hs, hfail, hnodd_r, hnodd_g, hn2pp_r, hn2pp_g⟩

end GraphPebbling.PaperD
