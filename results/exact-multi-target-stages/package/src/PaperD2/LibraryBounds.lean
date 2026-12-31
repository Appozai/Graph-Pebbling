import PaperD2.Allocation
import Mathlib.Data.Finset.Max

/-! Finite minimal-demand libraries and exact-mass reserve shortcuts. -/

namespace PaperD2

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Finite coordinate box of all configurations bounded pointwise by `C`. -/
noncomputable def boundedStockBox (C : Config V) : Finset (Config V) :=
  Finset.univ.image (fun f : (v : V) → Fin (C v + 1) => fun v => (f v).val)

theorem mem_boundedStockBox_iff (C D : Config V) :
    D ∈ boundedStockBox C ↔ ConfigLe D C := by
  classical
  rw [boundedStockBox, Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩ v
    exact Nat.le_of_lt_succ (f v).isLt
  · intro h
    refine ⟨fun v => ⟨D v, Nat.lt_succ_of_le (h v)⟩, Finset.mem_univ _, ?_⟩
    funext v; rfl

private theorem mass_mono {A B : Config V} (h : ConfigLe A B) : mass A ≤ mass B :=
  Finset.sum_le_sum fun v _ => h v

private def addUnit (C : Config V) (v : V) : Config V :=
  fun x => C x + unitDemand v x

private theorem mass_addUnit (C : Config V) (v : V) :
    mass (addUnit C v) = mass C + 1 := by
  classical
  simp [mass, addUnit, unitDemand, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- Any finite configuration contains a pointwise substock of every mass up to its total mass. -/
theorem exists_substock_of_mass (C : Config V) (n : ℕ) (hn : n ≤ mass C) :
    ∃ D, ConfigLe D C ∧ mass D = n := by
  classical
  let stocks := (boundedStockBox C).filter fun D => mass D ≤ n
  have hstocks : stocks.Nonempty := by
    refine ⟨fun _ => 0, Finset.mem_filter.mpr ⟨?_, by simp [mass]⟩⟩
    exact (mem_boundedStockBox_iff C _).mpr fun _ => Nat.zero_le _
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image stocks mass hstocks
  have hDle : ConfigLe D C := (mem_boundedStockBox_iff C D).mp (Finset.mem_filter.mp hDmem).1
  have hDn : mass D ≤ n := (Finset.mem_filter.mp hDmem).2
  by_cases heq : mass D = n
  · exact ⟨D, hDle, heq⟩
  · have hstrict : ∃ v, D v < C v := by
      by_contra h
      push_neg at h
      have := mass_mono h
      omega
    obtain ⟨v, hv⟩ := hstrict
    let D' := addUnit D v
    have hD'le : ConfigLe D' C := by
      intro x
      by_cases hx : x = v
      · subst x; change D v + unitDemand v v ≤ C v; simp [unitDemand]; omega
      · change D x + unitDemand v x ≤ C x; simp [unitDemand, hx]; exact hDle x
    have hD'mass : mass D' ≤ n := by rw [mass_addUnit]; omega
    have hD'mem : D' ∈ stocks :=
      Finset.mem_filter.mpr ⟨(mem_boundedStockBox_iff C D').mpr hD'le, hD'mass⟩
    have hmax' := hDmax D' hD'mem
    rw [mass_addUnit] at hmax'
    omega

/-- Every stock of exact mass `N` delivers one pebble to `root`. -/
def UniversalAtMass (G : SimpleGraph V) (root : V) (N : ℕ) : Prop :=
  ∀ C : Config V, mass C = N → CanReachK G C root 1

theorem universalAtMass_reaches_of_ge (G : SimpleGraph V) (root : V) (N : ℕ)
    (huniv : UniversalAtMass G root N) (C : Config V) (hN : N ≤ mass C) :
    CanReachK G C root 1 := by
  obtain ⟨D, hDC, hmass⟩ := exists_substock_of_mass C N hN
  exact canReachK_monotone G root 1 (huniv D hmass) hDC

/-- Under a universal exact-mass bound `N`, every minimal demand has mass at most `N`. -/
theorem minimalDemand_mass_le_of_universalAtMass (G : SimpleGraph V) (root : V)
    (N : ℕ) (huniv : UniversalAtMass G root N) (w : Config V)
    (hminimal : IsMinimalDemand G root w) : mass w ≤ N := by
  by_contra hbound
  have hNw : N ≤ mass w := by omega
  obtain ⟨D, hDw, hmass⟩ := exists_substock_of_mass w N hNw
  have hwin := universalAtMass_reaches_of_ge G root N huniv D (by simpa [hmass])
  have hwd : ConfigLe w D := hminimal.2 D hwin hDw
  have := mass_mono hwd
  have := mass_mono hDw
  omega

/-- Coordinate box enclosing every configuration of mass at most `N`. -/
noncomputable def finiteMassBox (N : ℕ) : Finset (Config V) :=
  Finset.univ.image (fun f : (v : V) → Fin (N + 1) => fun v => (f v).val)

theorem mem_finiteMassBox_iff (N : ℕ) (C : Config V) :
    C ∈ finiteMassBox N ↔ ∀ v, C v ≤ N := by
  classical
  rw [finiteMassBox, Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩ v
    exact Nat.le_of_lt_succ (f v).isLt
  · intro h
    refine ⟨fun v => ⟨C v, Nat.lt_succ_of_le (h v)⟩, Finset.mem_univ _, ?_⟩
    funext v; rfl

/-- Finite library of all minimal one-pebble demands of mass at most `N`. -/
noncomputable def completeMinimalDemandLibrary (G : SimpleGraph V) (root : V)
    (N : ℕ) : Finset (Config V) := by
  classical
  exact (finiteMassBox N).filter fun C => mass C ≤ N ∧ IsMinimalDemand G root C

theorem mem_completeMinimalDemandLibrary_iff (G : SimpleGraph V) (root : V)
    (N : ℕ) (C : Config V) :
    C ∈ completeMinimalDemandLibrary G root N ↔
      C ∈ finiteMassBox N ∧ mass C ≤ N ∧ IsMinimalDemand G root C := by
  classical
  simp [completeMinimalDemandLibrary]

/-- Completeness of the bounded minimal-demand library under `UniversalAtMass`. -/
theorem finiteMassLibrary_complete (G : SimpleGraph V) (root : V) (N : ℕ)
    (huniv : UniversalAtMass G root N) :
    ∀ C, IsMinimalDemand G root C → C ∈ completeMinimalDemandLibrary G root N := by
  intro C hC
  have hmass := minimalDemand_mass_le_of_universalAtMass G root N huniv C hC
  have hcoord : ∀ v, C v ≤ N := fun v =>
    le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (C x)) (Finset.mem_univ v)) hmass
  exact (mem_completeMinimalDemandLibrary_iff G root N C).mpr
    ⟨(mem_finiteMassBox_iff N C).mpr hcoord, hmass, hC⟩

private def configSub (A C : Config V) : Config V := fun v => C v - A v

private theorem configAdd_sub_eq {A C : Config V} (h : ConfigLe A C) :
    configAdd A (configSub A C) = C := by
  funext v; simp [configSub, configAdd]; have := h v; omega

private theorem mass_configAdd (A B : Config V) :
    mass (configAdd A B) = mass A + mass B := by
  classical
  simp [mass, configAdd, Finset.sum_add_distrib]

private theorem mass_configSub {A C : Config V} (h : ConfigLe A C) :
    mass (configSub A C) = mass C - mass A := by
  have hm := mass_configAdd A (configSub A C)
  rw [configAdd_sub_eq h] at hm
  omega

/-- Extract `K` pairwise-compatible exact-mass-`N` substocks whenever `N * K ≤ mass C`. -/
theorem exists_exactMass_substocks (C : Config V) (N K : ℕ) (hNK : N * K ≤ mass C) :
    ∃ xs : List (Config V), xs.length = K ∧
      (∀ A, A ∈ xs → mass A = N) ∧ ConfigLe (sumStocks xs) C := by
  induction K generalizing C with
  | zero =>
      exact ⟨[], rfl, fun _ h => by simp at h, fun _ => by simp [sumStocks]⟩
  | succ K ih =>
      have hsplitN : N + N * K ≤ mass C := by simpa [Nat.mul_succ, Nat.add_comm] using hNK
      obtain ⟨A, hAC, hmassA⟩ := exists_substock_of_mass C N (by omega)
      let R := configSub A C
      have hsplit : configAdd A R = C := configAdd_sub_eq hAC
      have hK : N * K ≤ mass R := by rw [mass_configSub hAC, hmassA]; omega
      obtain ⟨xs, hlen, hxsMass, hxsLe⟩ := ih R hK
      refine ⟨A :: xs, by simp [hlen], ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hmassA
        · exact hxsMass B hB
      · intro v
        change A v + sumStocks xs v ≤ C v
        rw [← hsplit]
        exact Nat.add_le_add_left (hxsLe v) (A v)

theorem canReachK_add (G : SimpleGraph V) (t : V) {A B : Config V} {a b : ℕ}
    (ha : CanReachK G A t a) (hb : CanReachK G B t b) :
    CanReachK G (configAdd A B) t (a + b) := by
  obtain ⟨A', hA, hAout⟩ := ha
  obtain ⟨B', hB, hBout⟩ := hb
  have hFirst : Steps G (configAdd A B) (configAdd A' B) := steps_add_reserve G hA
  have hSecond : Steps G (configAdd A' B) (configAdd A' B') :=
    steps_add_reserve_left G A' B B' hB
  refine ⟨configAdd A' B', Steps.trans hFirst hSecond, ?_⟩
  change a + b ≤ A' t + B' t
  omega

private theorem canReachK_sumStocks (G : SimpleGraph V) (t : V) (xs : List (Config V))
    (hxs : ∀ A, A ∈ xs → CanReachK G A t 1) :
    CanReachK G (sumStocks xs) t xs.length := by
  induction xs with
  | nil => exact canReachK_of_stock G (sumStocks []) t 0 (by simp [sumStocks])
  | cons A xs ih =>
      have hA := hxs A (List.Mem.head xs)
      have hrest := ih (fun B hB => hxs B (List.Mem.tail A hB))
      simpa [sumStocks, Nat.add_comm] using canReachK_add G t hA hrest

/-- Universal exact-mass shortcut: `N * K ≤ mass C` delivers `K` pebbles to `t`. -/
theorem canReachK_of_universalAtMass_mul (G : SimpleGraph V) (t : V)
    (N K : ℕ) (huniv : UniversalAtMass G t N) (C : Config V)
    (hNK : N * K ≤ mass C) : CanReachK G C t K := by
  obtain ⟨xs, hlen, hmass, hcover⟩ := exists_exactMass_substocks C N K hNK
  have hsum := canReachK_sumStocks G t xs (fun A hA => huniv A (hmass A hA))
  rw [hlen] at hsum
  exact canReachK_monotone G t K hsum hcover

/-- Support-restricted universal exact-mass reachability. -/
def SupportedAtMass (G : SimpleGraph V) (t : V) (S : V → Prop) (N : ℕ) : Prop :=
  ∀ C : Config V, (∀ v, C v ≠ 0 → S v) → mass C = N → CanReachK G C t 1

private theorem member_le_sumStocks (xs : List (Config V)) {A : Config V} (hA : A ∈ xs) :
    ∀ v, A v ≤ sumStocks xs v := by
  induction xs with
  | nil => simp at hA
  | cons B ys ih =>
      rcases List.mem_cons.mp hA with rfl | hA
      · intro v; exact Nat.le_add_right _ _
      · intro v; exact Nat.le_trans (ih hA v) (Nat.le_add_left _ _)

/-- Support-preserving exact-mass shortcut. -/
theorem canReachK_of_supportedAtMass_mul (G : SimpleGraph V) (t : V)
    (S : V → Prop) (N k : ℕ) (huniv : SupportedAtMass G t S N)
    (C : Config V) (hC : ∀ v, C v ≠ 0 → S v)
    (hNK : N * k ≤ mass C) : CanReachK G C t k := by
  obtain ⟨xs, hlen, hmass, hcover⟩ := exists_exactMass_substocks C N k hNK
  have hwin : ∀ A, A ∈ xs → CanReachK G A t 1 := by
    intro A hA
    refine huniv A (fun v hAv => ?_) (hmass A hA)
    have hpos : 0 < C v := lt_of_lt_of_le (Nat.pos_of_ne_zero hAv)
      (le_trans (member_le_sumStocks xs hA v) (hcover v))
    exact hC v (Nat.ne_of_gt hpos)
  have hsum := canReachK_sumStocks G t xs hwin
  rw [hlen] at hsum
  exact canReachK_monotone G t k hsum hcover

end PaperD2
