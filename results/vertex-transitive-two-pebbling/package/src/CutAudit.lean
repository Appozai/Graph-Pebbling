import CutClose
import CutLimit
import CertMain
import TenResidual
import OrbitTen
import PeakLimit
import BridgeResult
import TenSix
import TenExtended
import JointLimit
import CrossLimit
import OrbitDefect
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Universal vertex-transitive two-pebbling, exactly. -/
def Target : Prop := ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
  (∀ r, TransitiveAt G r) → HasGlobal2PP G c

variable {V : Type} [DecidableEq V] {G : Graph V} {B T : Board V} {r : V} {k : Nat}

/-- A board from which `reach_law` would finish. -/
def Filled (G : Graph V) (r : V) (B : Board V) (k : Nat) : Prop :=
  ∃ T, CoversDist G B T ∧ T r = 0 ∧ (∀ v, G.adj v r → T v ≤ 1) ∧
    sites G (Gate G r T) + 2 ≤ mass G (fun v => T v / 2) ∧ zeroCount G T < k

/-- The fill lemma for losses is equivalent to two-pebbling. It is a restatement, not a reduction. -/
theorem fill_iff (c : Connected G) (conn : IsKConnected G k) : HasGlobal2PP G c ↔
    ∀ r B, 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B → ¬ Delivers G B r 2 → Filled G r B k := by
  constructor
  · intro h r B sc bad
    exact (bad (h r B sc)).elim
  · intro h r B sc
    apply Classical.byContradiction; intro bad
    obtain ⟨T, play, hr, near, pairs, z⟩ := h r B sc bad
    have := reach_law conn bad play hr near pairs
    omega

/-- Filling below `k` holes from a packed board needs this much mass and support. -/
theorem fill_cost (p : TenNext.Packed G B) (f : Filled G r B k) :
    3 * G.order + 5 ≤ mass G B + 2 * supportSize G B + 3 * k := by
  obtain ⟨T, ⟨E, play, le⟩, _, _, pairs, z⟩ := f
  have a := TenBridge.support_cost p play
  have b : mass G T ≤ mass G E := total_le_total fun v _ => le v
  have s : supportSize G T ≤ supportSize G E := by
    rw [support_count, support_count]
    apply total_le_total; intro v _
    have := le v
    split <;> split <;> omega
  have e : supportSize G T + mass G (fun v => T v / 2) ≤ mass G T := by
    rw [support_count]; unfold mass; rw [← total_add]
    apply total_le_total; intro v _; split <;> omega
  have := support_zero_sum G T
  omega

/-- At the exact threshold the fill route is impossible once there are more than
`3k + 2h - 4` empty sites, where `h` is price minus order. -/
theorem fill_range (c : Connected G) (sc : mass G B + supportSize G B = 2 * piK G c 1 + 1)
    (p : TenNext.Packed G B) (f : Filled G r B k) :
    zeroCount G B + 4 ≤ 3 * k + 2 * (piK G c 1 - G.order) := by
  have := fill_cost p f
  have := support_zero_sum G B
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  omega

/-- The frozen reduction with the cut law added to the hypotheses on the board. -/
theorem cut_reduction (c : Connected G) (tr : TransitiveAt G r) (conn : IsKConnected G k) :
    HasGlobal2PP G c ↔ ∀ B, Candidate G c r B →
      (∀ T, CoversDist G B T → T r = 0 → (∀ v, G.adj v r → T v ≤ 1) →
        sites G (Gate G r T) + 2 ≤ mass G (fun v => T v / 2) →
          ∃ X, Side G r X ∧ (∀ v, X v → T v ≤ 1) ∧ k ≤ sites G (Border G X) ∧
            sites G (Border G X) ≤ zeroCount G T) → Delivers G B r 2 := by
  refine ⟨fun h B a _ => h r B a.score, fun h => (TenNext.reduction c tr).mpr fun B a => ?_⟩
  apply Classical.byContradiction; intro bad
  refine bad (h B a fun T play hr near pairs => ?_)
  have lose : ¬ Delivers G T r 2 := by
    intro w
    obtain ⟨E, p, e⟩ := play
    obtain ⟨F, q, f⟩ := GraphPebbling.Core.delivers_mono G e w
    exact bad ⟨F, reach_trans p q, f⟩
  obtain ⟨X, x, free, half, _, b, q, _, o, n⟩ := cut_law hr near lose pairs
  exact ⟨X, ⟨x, half, q, o, n⟩, free, border_large conn x o n, by omega⟩

/-- Exhaustive split of the remaining boards. The two halves share no witness. -/
theorem flat_tall (c : Connected G) (tr : TransitiveAt G r) : HasGlobal2PP G c ↔
    (∀ B, Candidate G c r B → (∀ v, B v ≤ 2) → Delivers G B r 2) ∧
    (∀ B, Candidate G c r B → (∃ v, 3 ≤ B v) → Delivers G B r 2) := by
  refine ⟨fun h => ⟨fun B a _ => h r B a.score, fun B a _ => h r B a.score⟩, fun h => ?_⟩
  refine (TenNext.reduction c tr).mpr fun B a => ?_
  by_cases f : ∃ v, 3 ≤ B v
  · exact h.2 B a f
  · exact h.1 B a fun v => Nat.le_of_not_lt fun b => f ⟨v, b⟩

/-- No flat loss when connectivity plus price excess is nine, diameter at most three. -/
theorem flat_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (high : 9 ≤ k + (piK G c 1 - G.order))
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (flat : ∀ v, B v ≤ 2) :
    Delivers G B r 2 := by
  apply Classical.byContradiction; intro bad
  have p : TenNext.Packed G B := fun x h => by have := flat x; omega
  obtain ⟨F⟩ := exists_frame d
  have hot := (nine_rows c tr d conn high sc bad p F).1
  have ex : AtGate.Expensive G r B := fun W le w => by
    have := no_cheap c sc bad le w
    have := (ordinary_holes c conn sc bad).1
    omega
  obtain ⟨y, h⟩ := sites_some (G := G) (p := Hot F B) (by omega)
  obtain ⟨x, _, b⟩ := (AtGate.info ex p h).2.2.1
  have := flat x
  omega

/-- **Pressure of a flat loss.** Every connected graph, every diameter. In a threshold loss with all
piles at most two, more twos lie beyond the border of the cut than the border has sites. -/
theorem flat_pressure (c : Connected G)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (flat : ∀ v, B v ≤ 2) :
    ∃ X, Side G r X ∧ (∀ v, X v → B v ≤ 1) ∧ sites G (Border G X) ≤ zeroCount G B ∧
      zeroCount G B + 2 * (piK G c 1 - G.order) + 1 ≤
        sites G (fun v => B v = 2 ∧ ¬ X v ∧ ¬ Border G X v) := by
  classical
  obtain ⟨X, x, free, half, _, b, q, _, o, n⟩ := loss_cut c sc bad
  refine ⟨X, ⟨x, half, q, o, n⟩, free, by omega, ?_⟩
  have t : mass G B ≤ supportSize G B + sites G (Border G X) +
      sites G (fun v => B v = 2 ∧ ¬ X v ∧ ¬ Border G X v) := by
    rw [support_count]
    unfold mass sites
    rw [← total_add, ← total_add]
    apply total_le_total; intro v _
    have := flat v
    by_cases xv : X v
    · have := free v xv; split <;> omega
    by_cases bv : Border G X v
    · rw [ite_eq_left bv]; split <;> omega
    by_cases two : B v = 2
    · rw [ite_eq_left (show B v = 2 ∧ ¬ X v ∧ ¬ Border G X v from ⟨two, xv, bv⟩), ite_eq_left (show 0 < B v by omega)]; omega
    · split <;> omega
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  omega

/-- **Flat boards at radius three.** Any connected graph, any degree, no symmetry. A threshold board
with all piles at most two delivers two once empty sites plus price excess reach seven. -/
theorem flat_three (c : Connected G) (d : Within G r)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (flat : ∀ v, B v ≤ 2)
    (seven : 7 ≤ zeroCount G B + (piK G c 1 - G.order)) : Delivers G B r 2 := by
  classical
  apply Classical.byContradiction; intro bad
  obtain ⟨F⟩ := exists_frame d
  have co : Costly G r B := fun W le w => by have := no_cheap c sc bad le w; omega
  let out := fun v => if Outer G r v then B v - 1 else 0
  have go : mass G (loadAt F B) = mass G out :=
    Seven.push (G := G) G.verts F.a (Outer G r) (fun v => B v - 1)
  have pay : sites G (F.Big B) ≤ sites G (Gate G r B) := by
    apply inject_sites (fun x v => F.z x = v)
    · intro x b
      obtain ⟨e, n⟩ := F.mid _ b.1
      exact ⟨F.z x, ⟨n, F.big_nbr co b e n⟩, rfl⟩
    intro x y w a b e f
    exact F.z_inj co a b (e.trans f.symm)
  have same : ∀ y, loadAt F B y = F.got B y := by
    intro y
    apply total_congr; intro v _
    have := flat v
    split <;> omega
  have bound : mass G B + supportSize G B + mass G (loadAt F B) + mass G (single r 2) +
      2 * sites G (Gate G r B) ≤ 2 * mass G (fun _ => 1) + mass G out + 2 * sites G (F.Big B) := by
    rw [support_count]
    unfold mass sites
    simp only [← total_scale_left, ← total_add]
    apply total_le_total
    intro v _
    have fv := flat v
    have off : ¬ Mid G r v → loadAt F B v = 0 := by
      intro n
      apply total_zero_of_all_zero
      intro x _
      exact ite_eq_right fun f : Outer G r x ∧ F.a x = v => n (f.2 ▸ (F.outer x f.1).2)
    simp only [out, single]
    by_cases m : Mid G r v
    · have a := F.rest_le co m
      rw [F.rest_mid B m] at a
      rw [same v, ite_eq_right m.1, ite_eq_right (fun t : Gate G r B v => m.2.1 t.1)]
      by_cases b : F.Big B v
      · rw [ite_eq_left b]; split <;> omega
      · have : ¬ 2 ≤ B v + F.got B v := fun t => b ⟨m, by rw [F.rest_mid B m]; exact t⟩
        rw [ite_eq_right b]; split <;> omega
    rw [off m]
    by_cases o : Outer G r v
    · rw [ite_eq_right o.1, ite_eq_right (fun t : Gate G r B v => o.2.1 t.1), ite_eq_left o]
      split <;> omega
    rw [ite_eq_right o]
    by_cases e : v = r
    · subst v
      rw [ite_eq_right (fun t : Gate G r B r => G.irrefl r t.1), costly_root co]; simp
    have near := near_of e o m
    have low := TokenFrame.near_le co near
    rw [ite_eq_right e]
    by_cases g : Gate G r B v
    · have := g.2
      rw [ite_eq_left g, ite_eq_right (show ¬ 0 < B v by omega)]; omega
    · have : B v ≠ 0 := fun t => g ⟨near, t⟩
      rw [ite_eq_right g, ite_eq_left (show 0 < B v by omega)]; omega
  rw [mass_single, show mass G (fun _ => 1) = G.order from Seven.total_one] at bound
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  omega

end Cut
#print axioms Cut.flat_three
#print axioms Cut.flat_pressure
#print axioms Cut.flat_tall
#print axioms Cut.flat_nine
#print axioms TenCross.diameter_three_ten
#print axioms TenCross.degree_ten
#print axioms TenCross.nine_residue
#print axioms TenPeak.order_bound
#print axioms TenPeak.degree_nine_cases
#print axioms TenPeak.local_case
#print axioms TenPeak.fifty_two
#print axioms TenBridge.six_up
#print axioms TenBridge.sufficient
#print axioms TenNext.degree_six
#print axioms TenNext.flexible_nine
#print axioms TenNext.finite_order
#print axioms TenJoint.joint_degree
#print axioms TenCross.all_sizes
#print axioms Cert.closes
#print Cut.Target
#print axioms Cut.fill_iff
#print axioms Cut.fill_cost
#print axioms Cut.fill_range
#print axioms Cut.cut_reduction
#print axioms Cut.close_nine
#print axioms Cut.cut_law
#print axioms Cut.loss_cut
#print axioms Cut.reach_law
#print axioms Cut.border_limit
#print axioms Cert.invisible
#print axioms TenNext.reduction
#print axioms Prepub.EccTwo.one_root_iff
#print axioms Prepub.EccTwo.diameter_two
#print HasGlobal2PP
#print HasRootedStdTPP
#print TransitiveAt
