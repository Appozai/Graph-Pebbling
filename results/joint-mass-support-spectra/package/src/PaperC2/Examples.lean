import PaperC2.Basic
import PaperC2.Orthants
import PaperC2.Spectrum
import PaperC2.Factorization
import PaperC2.Certificates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
Concrete machine-checked small-graph certificates illustrating Paper C2:
- `P_3` (path on 3 vertices, root `0`): verified winning portfolio, absent
  mass-4 slice certifying `∀ C, mass C ≥ 4 → Reachable P3 C 0`, and an
  incomplete subfamily whose present pair `(2, 1)` still reaches root `0`.
- `K_3` (triangle on 3 vertices, root `0`): verified winning portfolio and
  absent mass-3 slice certifying `∀ C, mass C ≥ 3 → Reachable K3 C 0`.
- `C_4` (4-cycle, root `0`): verified winning portfolio including joint minimal
  demands `(0, 1, 2, 0)` and `(0, 0, 2, 1)`, and absent mass-4 slice.
- `C_5` (5-cycle, root `0`): verified mass-5 winning trace for `(0, 0, 2, 3, 0)`
  witnessing a present-gap winner under the mass-≤4 subfamily.
- Concrete checked rational cofactor refutation tree over `ℚ`.
-/
namespace PaperC2.Examples

open PaperC2 PaperC2.Demands PaperC2.Certificates

/-! ### Path `P_3` on `Fin 3`: edges `0-1`, `1-2` -/

def P3 : SimpleGraph (Fin 3) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel P3.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)))

def p3_d0 : Config (Fin 3) := fun v => match v with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
def p3_d1 : Config (Fin 3) := fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
def p3_d2 : Config (Fin 3) := fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
def p3_d3 : Config (Fin 3) := fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 4

def p3_W : Finset (Config (Fin 3)) := {p3_d0, p3_d1, p3_d2, p3_d3}

theorem p3_portfolio_wins : ∀ d ∈ p3_W, Reachable P3 d 0 := by
  intro d hd
  simp only [p3_W, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact checkReachable_sound P3 p3_d0 0 1 [] (by decide)
  · exact checkReachable_sound P3 p3_d1 0 1 [(1, 0)] (by decide)
  · exact checkReachable_sound P3 p3_d2 0 1 [(2, 1), (1, 0)] (by decide)
  · exact checkReachable_sound P3 p3_d3 0 1 [(2, 1), (2, 1), (1, 0)] (by decide)

theorem p3_mass4_covered : ∀ s, (4, s) ∉ spectrum (fun _ => 0) (fun _ => 4) p3_W := by
  intro s hmem
  obtain ⟨C, _, hav, hm, _⟩ := (mem_spectrum _ _ _ 4 s).mp hmem
  have hsum : C 0 + C 1 + C 2 = 4 := by
    simpa [mass, Fin.sum_univ_three, Nat.add_assoc] using hm
  apply hav
  by_cases h0 : 1 ≤ C 0
  · exact ⟨p3_d0, by simp [p3_W], fun v => by fin_cases v <;> dsimp [p3_d0] <;> omega⟩
  · by_cases h1 : 2 ≤ C 1
    · exact ⟨p3_d1, by simp [p3_W], fun v => by fin_cases v <;> dsimp [p3_d1] <;> omega⟩
    · by_cases h2 : 4 ≤ C 2
      · exact ⟨p3_d3, by simp [p3_W], fun v => by fin_cases v <;> dsimp [p3_d3] <;> omega⟩
      · exact ⟨p3_d2, by simp [p3_W], fun v => by fin_cases v <;> dsimp [p3_d2] <;> omega⟩

/-- Positive-cover capacity upper bound on `P_3`: every stock of mass ≥ 4 reaches `0`. -/
theorem p3_all_mass_ge_4_win (C : Config (Fin 3)) (hM : 4 ≤ mass C) :
    Reachable P3 C 0 :=
  positive_cover_capacity_upper_bound P3 0 (fun _ => 4) p3_W 4
    (fun _ => Nat.le_refl 4) p3_portfolio_wins p3_mass4_covered C hM

/-- Present-gap illustration on `P_3`: deleting `p3_d1 = (0, 2, 0)` leaves `(2, 1)`
present in the spectrum on `[0, (0, 2, 3)]`, yet `p3_d1` still reaches root `0`. -/
theorem p3_incomplete_present_gap_still_wins :
    let Winc : Finset (Config (Fin 3)) := {p3_d0, p3_d2, p3_d3}
    (2, 1) ∈ spectrum (fun _ => 0)
      (fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3) Winc ∧
    Reachable P3 p3_d1 0 := by
  intro Winc
  have hbox : InStockRectangle (fun _ => 0)
      (fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3) p3_d1 := by
    constructor <;> intro v <;> fin_cases v <;> simp [p3_d1]
  have hav : Avoids Winc p3_d1 := by
    rintro ⟨d, hd, hdom⟩
    simp only [Winc, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · have := hdom 0; simp [p3_d0, p3_d1] at this
    · have := hdom 2; simp [p3_d2, p3_d1] at this
    · have := hdom 2; simp [p3_d3, p3_d1] at this
  have hwin : Reachable P3 p3_d1 0 := checkReachable_sound P3 p3_d1 0 1 [(1, 0)] (by decide)
  have hres := present_pair_can_still_win P3 0 _ _ Winc p3_d1 p3_d1 hbox hav hwin (dominates_refl _)
  have hm : mass p3_d1 = 2 := by simp [mass, Fin.sum_univ_three, p3_d1]
  have hs : (support p3_d1).card = 1 := by decide
  rwa [hm, hs] at hres

/-! ### Triangle `K_3` on `Fin 3` -/

def K3 : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel K3.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v))

def k3_W : Finset (Config (Fin 3)) :=
  {p3_d0, p3_d1, fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2}

theorem k3_portfolio_wins : ∀ d ∈ k3_W, Reachable K3 d 0 := by
  intro d hd
  simp only [k3_W, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact checkReachable_sound K3 _ 0 1 [] (by decide)
  · exact checkReachable_sound K3 _ 0 1 [(1, 0)] (by decide)
  · exact checkReachable_sound K3 _ 0 1 [(2, 0)] (by decide)

theorem k3_mass3_covered : ∀ s, (3, s) ∉ spectrum (fun _ => 0) (fun _ => 3) k3_W := by
  intro s hmem
  obtain ⟨C, _, hav, hm, _⟩ := (mem_spectrum _ _ _ 3 s).mp hmem
  have hsum : C 0 + C 1 + C 2 = 3 := by
    simpa [mass, Fin.sum_univ_three, Nat.add_assoc] using hm
  apply hav
  by_cases h0 : 1 ≤ C 0
  · exact ⟨p3_d0, by simp [k3_W], fun v => by fin_cases v <;> dsimp [p3_d0] <;> omega⟩
  · by_cases h1 : 2 ≤ C 1
    · exact ⟨p3_d1, by simp [k3_W], fun v => by fin_cases v <;> dsimp [p3_d1] <;> omega⟩
    · exact ⟨fun v => match v with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2,
        by simp [k3_W], fun v => by fin_cases v <;> dsimp <;> omega⟩

theorem k3_all_mass_ge_3_win (C : Config (Fin 3)) (hM : 3 ≤ mass C) :
    Reachable K3 C 0 :=
  positive_cover_capacity_upper_bound K3 0 (fun _ => 3) k3_W 3
    (fun _ => Nat.le_refl 3) k3_portfolio_wins k3_mass3_covered C hM

/-! ### Cycle `C_4` on `Fin 4`: edges `0-1-2-3-0` -/

def C4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel C4.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

def c4_d0 : Config (Fin 4) := fun v => if v = 0 then 1 else 0
def c4_d1 : Config (Fin 4) := fun v => if v = 1 then 2 else 0
def c4_d3 : Config (Fin 4) := fun v => if v = 3 then 2 else 0
def c4_d21 : Config (Fin 4) := fun v => if v = 1 then 1 else if v = 2 then 2 else 0
def c4_d23 : Config (Fin 4) := fun v => if v = 2 then 2 else if v = 3 then 1 else 0
def c4_d2 : Config (Fin 4) := fun v => if v = 2 then 4 else 0

def c4_W : Finset (Config (Fin 4)) := {c4_d0, c4_d1, c4_d3, c4_d21, c4_d23, c4_d2}

theorem c4_portfolio_wins : ∀ d ∈ c4_W, Reachable C4 d 0 := by
  intro d hd
  simp only [c4_W, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkReachable_sound C4 _ 0 1 [] (by decide)
  · exact checkReachable_sound C4 _ 0 1 [(1, 0)] (by decide)
  · exact checkReachable_sound C4 _ 0 1 [(3, 0)] (by decide)
  · exact checkReachable_sound C4 _ 0 1 [(2, 1), (1, 0)] (by decide)
  · exact checkReachable_sound C4 _ 0 1 [(2, 3), (3, 0)] (by decide)
  · exact checkReachable_sound C4 _ 0 1 [(2, 1), (2, 1), (1, 0)] (by decide)

theorem c4_mass4_covered : ∀ s, (4, s) ∉ spectrum (fun _ => 0) (fun _ => 4) c4_W := by
  intro s hmem
  obtain ⟨C, _, hav, hm, _⟩ := (mem_spectrum _ _ _ 4 s).mp hmem
  have hsum : C 0 + C 1 + C 2 + C 3 = 4 := by
    simpa [mass, Fin.sum_univ_four, Nat.add_assoc] using hm
  apply hav
  by_cases h0 : 1 ≤ C 0
  · exact ⟨c4_d0, by simp [c4_W], fun v => by fin_cases v <;> simp [c4_d0] <;> omega⟩
  · by_cases h1 : 2 ≤ C 1
    · exact ⟨c4_d1, by simp [c4_W], fun v => by fin_cases v <;> simp [c4_d1] <;> omega⟩
    · by_cases h3 : 2 ≤ C 3
      · exact ⟨c4_d3, by simp [c4_W], fun v => by fin_cases v <;> simp [c4_d3] <;> omega⟩
      · by_cases h2 : 4 ≤ C 2
        · exact ⟨c4_d2, by simp [c4_W], fun v => by fin_cases v <;> simp [c4_d2] <;> omega⟩
        · by_cases h1p : 1 ≤ C 1
          · exact ⟨c4_d21, by simp [c4_W], fun v => by fin_cases v <;> simp [c4_d21] <;> omega⟩
          · exact ⟨c4_d23, by simp [c4_W], fun v => by fin_cases v <;> simp [c4_d23] <;> omega⟩

theorem c4_all_mass_ge_4_win (C : Config (Fin 4)) (hM : 4 ≤ mass C) :
    Reachable C4 C 0 :=
  positive_cover_capacity_upper_bound C4 0 (fun _ => 4) c4_W 4
    (fun _ => Nat.le_refl 4) c4_portfolio_wins c4_mass4_covered C hM

/-! ### Cycle `C_5` on `Fin 5`: verified mass-5 winning trace `(0, 0, 2, 3, 0)` -/

def C5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel C5.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))

def c5_gap_stock : Config (Fin 5) :=
  fun v => match v with | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | _ => 0

theorem c5_gap_stock_wins : Reachable C5 c5_gap_stock 0 :=
  checkReachable_sound C5 c5_gap_stock 0 1 [(2, 3), (3, 4), (3, 4), (4, 0)] (by decide)

/-! ### Concrete verified rational cofactor refutation tree over `ℚ` -/

theorem toy_rational_tree_refutes :
    ∀ x : Fin 2 → ℚ,
      (∀ i, x i = 0 ∨ x i = 1) →
      x 0 + x 1 ≤ 1 →
      x 0 + x 1 = 2 →
      False := by
  intro x hbool hle heq
  let rSum : LinIneq 2 := ⟨fun _ => 1, 1⟩
  let r0 : LinIneq 2 := ⟨fun i => if i = 0 then 1 else 0, 1⟩
  let r1 : LinIneq 2 := ⟨fun i => if i = 1 then 1 else 0, 1⟩
  let f0 : LinIneq 2 := ⟨fun i => if i = 0 then 1 else 0, 0⟩
  let f1 : LinIneq 2 := ⟨fun i => if i = 1 then 1 else 0, 0⟩
  let t0 : LinIneq 2 := ⟨fun i => if i = 0 then -1 else 0, -1⟩
  let t1 : LinIneq 2 := ⟨fun i => if i = 1 then -1 else 0, -1⟩
  let tree : CofactorTree 2 :=
    .branch 0
      (.massBound 2 (fun _ => 1) [(1, f0), (1, r1)])
      (.branch 1
        (.massBound 2 (fun _ => 1) [(1, r0), (1, f1)])
        (.farkas [(1, rSum), (1, t0), (1, t1)]))
  apply CofactorTree.valid_sound tree [rSum, r0, r1] 2 (fun _ => 1) [] x hbool
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simpa [LinIneq.holds, rSum, Fin.sum_univ_two] using hle
    · have : x 0 = 0 ∨ x 0 = 1 := hbool 0
      simpa [LinIneq.holds, r0, Fin.sum_univ_two] using (by rcases this with h | h <;> linarith : x 0 ≤ 1)
    · have : x 1 = 0 ∨ x 1 = 1 := hbool 1
      simpa [LinIneq.holds, r1, Fin.sum_univ_two] using (by rcases this with h | h <;> linarith : x 1 ≤ 1)
  · simpa [Fin.sum_univ_two] using heq
  · intro _ h; simp at h
  · refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by norm_num, Or.inr ⟨(0, false), by simp, by simp [f0]⟩⟩
      · exact ⟨by norm_num, Or.inl (by simp)⟩
    · intro i; fin_cases i <;> simp [combineRows, f0, r1]
    · simp [combineRows, f0, r1]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by norm_num, Or.inl (by simp)⟩
      · exact ⟨by norm_num, Or.inr ⟨(1, false), by simp, by simp [f1]⟩⟩
    · intro i; fin_cases i <;> simp [combineRows, r0, f1]
    · simp [combineRows, r0, f1]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by norm_num, Or.inl (by simp)⟩
      · exact ⟨by norm_num, Or.inr ⟨(0, true), by simp, by simp [t0]⟩⟩
      · exact ⟨by norm_num, Or.inr ⟨(1, true), by simp, by simp [t1]⟩⟩
    · intro i; fin_cases i <;> simp [combineRows, rSum, t0, t1]
    · simp [combineRows, rSum, t0, t1]

end PaperC2.Examples
