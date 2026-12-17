import IncidenceSquare

/-
Auxiliary Semantic Bridge for IncidenceSquare.lean.
Verifies:
1. Symmetry and connectedness of the Cartesian square J □ J.
2. Exact vertex count |V(J □ J)| = N^2.
3. Upward mass monotonicity on J: every configuration of mass ≥ 2^D solves every target t.
4. Failure of N_L^2 < 2^(L-1) for EVERY integer 3 ≤ L ≤ 99 on the fixed full family A_48.
-/

namespace SemanticBridge

open IncidenceSquare

theorem sqEdge_symm (F : FactorSystem) {z₁ z₂ : F.SqVert} (h : F.SqEdge z₁ z₂) :
    F.SqEdge z₂ z₁ := by
  rcases h with ⟨h1, he2⟩ | ⟨h2, he1⟩
  · exact Or.inl ⟨h1.symm, F.jEdge_symm he2⟩
  · exact Or.inr ⟨h2.symm, F.jEdge_symm he1⟩

inductive SqConnected (F : FactorSystem) : F.SqVert → F.SqVert → Prop where
  | refl (z : F.SqVert) : SqConnected F z z
  | step {z₁ z₂ z₃ : F.SqVert} : SqConnected F z₁ z₂ → F.SqEdge z₂ z₃ → SqConnected F z₁ z₃

theorem sqConnected_trans (F : FactorSystem) {a b c : F.SqVert}
    (h1 : SqConnected F a b) (h2 : SqConnected F b c) : SqConnected F a c := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact .step ih he

theorem sq_connected (F : FactorSystem) (z₁ z₂ : F.SqVert) : SqConnected F z₁ z₂ := by
  have h1 : ∀ u v₁ v₂ : F.JVert, F.JConnected v₁ v₂ → SqConnected F (u, v₁) (u, v₂) := by
    intro u v₁ v₂ hc
    induction hc with
    | refl => exact .refl _
    | step _ he ih => exact .step ih (Or.inl ⟨rfl, he⟩)
  have h2 : ∀ u₁ u₂ v : F.JVert, F.JConnected u₁ u₂ → SqConnected F (u₁, v) (u₂, v) := by
    intro u₁ u₂ v hc
    induction hc with
    | refl => exact .refl _
    | step _ he ih => exact .step ih (Or.inr ⟨rfl, he⟩)
  exact sqConnected_trans F (h2 z₁.1 z₂.1 z₁.2 (F.j_connected z₁.1 z₂.1))
    (h1 z₂.1 z₁.2 z₂.2 (F.j_connected z₁.2 z₂.2))

theorem allSqVerts_length (F : FactorSystem) : F.allSqVerts.length = F.N * F.N := by
  unfold FactorSystem.allSqVerts
  rw [length_flatMap_eq_sum]
  have hconst : ∀ (l : List F.JVert) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
    intro l c; induction l with
    | nil => simp
    | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hcongr : (F.allVerts.map (fun u => (F.allVerts.map (fun v => (u, v))).length)) =
      F.allVerts.map (fun _ => F.allVerts.length) := by
    apply List.map_congr_left; intro _ _; simp
  rw [hcongr, hconst, F.allVerts_length]

private theorem trim_one (F : FactorSystem) (C : F.FConfig) (hpos : 0 < F.fMass C) :
    ∃ C', F.fLe C' C ∧ F.fMass C' + 1 = F.fMass C := by
  have hex : ∃ v ∈ F.allVerts, 0 < C v := by
    have haux : ∀ l : List F.JVert, 0 < (l.map C).sum → ∃ v ∈ l, 0 < C v := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons] at hl
        by_cases ha : 0 < C a
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · rcases ih (by omega) with ⟨v, hv, hCv⟩
          exact ⟨v, List.mem_cons_of_mem a hv, hCv⟩
    exact haux F.allVerts hpos
  rcases hex with ⟨v, hv, hCv⟩
  let C' : F.FConfig := fun w => if w = v then C v - 1 else C w
  refine ⟨C', ?_, ?_⟩
  · intro w; by_cases hw : w = v <;> simp [C', hw]
  · unfold FactorSystem.fMass
    have hsum : ∀ (l : List F.JVert), l.Nodup → v ∈ l →
        (l.map C').sum + 1 = (l.map C).sum := by
      intro l hnd hvl
      induction l with
      | nil => cases hvl
      | cons a t ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases hav : a = v
        · subst hav
          have heq : t.map C' = t.map C := by
            apply List.map_congr_left; intro z hz
            have hza : z ≠ a := fun h => hnd'.1 (h ▸ hz)
            simp [C', hza]
          rw [heq]; simp only [C', ↓reduceIte]; omega
        · have hvt : v ∈ t := by
            rcases List.mem_cons.mp hvl with rfl | h
            · exact False.elim (hav rfl)
            · exact h
          have hrec := ih hnd'.2 hvt
          change (if a = v then C v - 1 else C a) + (t.map C').sum + 1 = C a + (t.map C).sum
          simp only [hav, ↓reduceIte]
          omega
    exact hsum F.allVerts F.allVerts_nodup hv

theorem trim_to_mass (F : FactorSystem) (C : F.FConfig) (m : Nat) (hm : m ≤ F.fMass C) :
    ∃ C', F.fLe C' C ∧ F.fMass C' = m := by
  obtain ⟨d, hd⟩ : ∃ d, F.fMass C = m + d := ⟨F.fMass C - m, by omega⟩
  induction d generalizing C with
  | zero => exact ⟨C, fun _ => Nat.le_refl _, by omega⟩
  | succ k ih =>
    rcases trim_one F C (by omega) with ⟨C₁, hle1, hmass1⟩
    rcases ih C₁ (by omega) (by omega) with ⟨C₂, hle2, hmass2⟩
    exact ⟨C₂, fun w => Nat.le_trans (hle2 w) (hle1 w), hmass2⟩

/-- Upward monotonicity: every configuration on J(F) of mass ≥ 2^D solves every target t. -/
theorem factor_ge_mass_solvable (F : FactorSystem) (t : F.JVert) (C : F.FConfig)
    (hmass : 2 ^ F.D ≤ F.fMass C) : F.FSolvable C t := by
  rcases trim_to_mass F C (2 ^ F.D) hmass with ⟨C₀, hle, hmass0⟩
  exact F.fSolvable_mono hle (F.factor_all_targets_solvable t C₀ hmass0)

/-- Exact minimality of L = 100 under N_L^2 < 2^(L-1) for the fixed full family A_48. -/
theorem compact_all_lt_100_fail :
    ∀ L : Nat, 3 ≤ L → L < 100 → 2 ^ (L - 1) ≤ (2 + (L - 1) * (48 + F_exact_48)) ^ 2 := by
  have hcheck : (List.range' 3 97).all (fun L =>
      decide (2 ^ (L - 1) ≤ (2 + (L - 1) * (48 + F_exact_48)) ^ 2)) = true := by
    decide
  intro L h3 h100
  have hmem : L ∈ List.range' 3 97 := by
    rw [List.mem_range']; exact ⟨L - 3, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hcheck L hmem)

#print axioms sqEdge_symm
#print axioms sq_connected
#print axioms allSqVerts_length
#print axioms factor_ge_mass_solvable
#print axioms compact_all_lt_100_fail

end SemanticBridge
