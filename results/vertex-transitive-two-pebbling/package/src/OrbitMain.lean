import Orbit
import JointLimit
/- Vertex-transitive two-pebbling for every diameter above a degree threshold of order (diameter)^2 * 2^diameter. The earlier
all-diameter theorem `TenJoint.joint_degree` needs degree of order 4^diameter. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry
namespace Orbit
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat}

def bound (D : Nat) : Nat := 4 * ((D+1) * (D+1) * 2 ^ (D+1)) + 3 * ((D+1) * 2 ^ (D+1))

theorem same_degree (tr : TransitiveAt G r) (a : V) : sites G (G.adj a) = sites G (G.adj r) := by
  obtain ⟨e, he⟩ := tr a
  rw [← TenAtoms.pre_sites e (G.adj r)]
  congr 1; funext v; apply propext
  show G.adj a v ↔ G.adj r (e.toFun v)
  rw [← he]
  refine ⟨e.map_adj, fun k => ?_⟩
  have := e.inv_adj k
  rwa [e.left_inv, e.left_inv] at this

/-- **Symmetry averaging, every diameter.** A connected vertex-transitive graph in which every vertex is
within `D` of the root, with degree at least `bound D`, has the two-pebbling property. -/
theorem wide (c : Connected G) (tr : TransitiveAt G r) (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d) (D1 : 1 ≤ D)
    (deg : bound D ≤ sites G (G.adj r)) : HasGlobal2PP G c := by
  classical
  refine (one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => ?_
  -- constants
  obtain ⟨d, hd⟩ : ∃ d, d = sites G (G.adj r) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = D + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (D+1) := ⟨_, rfl⟩
  have q2 : 2 * 2 ^ D = q := by rw [hq, Nat.pow_succ]; omega
  have qpos : 4 ≤ q := by
    rw [hq]; exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ D+1 by omega))
  obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have dg : 4 * (b * b * q) + 3 * (b * q) ≤ d := by rw [hb, hq, hd]; exact deg
  have lim : TenNext.Limited G B m := by
    have := TenNext.limited_of_failure rad bad
    rwa [show 2 * 2 ^ D - 1 = m by omega] at this
  -- counts
  let Z := fun v => B v = 0
  obtain ⟨n, hn⟩ : ∃ n, n = G.order := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = sites G Z := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = pairSum G B := ⟨_, rfl⟩
  have z0 : zeroCount G B = z := by rw [hz]; exact Cut.zeros G B
  have wid : TenAtoms.width G r ≤ d + 1 := by
    have := sites_or (G := G) (fun v => v = r) (G.adj r)
    rw [sites_eq] at this
    show sites G (fun u => u = r ∨ G.adj r u) ≤ _
    omega
  have wid' : d ≤ TenAtoms.width G r := by rw [hd]; exact sites_mono fun _ i => .inr i
  have wn := TenNext.width_le_order G r
  have n0 : 0 < n := by rw [hn]; exact List.length_pos_of_mem (G.complete r)
  have bb : 2 * (b * q) ≤ b * b * q := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have bq : 2 * q ≤ b * q := Nat.mul_le_mul_right _ (by omega)
  have zlow : 4 * (b * q) + 2 * q ≤ z := by
    rw [← z0]
    refine (TenNext.ordinary_holes c (TenAtoms.connected_of_width c tr ?_ ?_) sc bad).1
    · omega
    · omega
  have above : z < P := by
    have a := Middle.score_pairs (H := G) B
    have s := support_zero_sum G B
    have o := Chain.order_le G c r
    unfold score at a
    have : piRooted G c r 1 ≤ piK G c 1 := piRooted_le_piK G c r 1
    omega
  -- symmetry
  obtain ⟨S, h, h0, aut, bal⟩ := balanced tr
  obtain ⟨p, rt⟩ := routes rad
  have nh : 0 < n * h := Nat.mul_pos n0 h0
  have dga : ∀ a, sites G (G.adj a) = d := fun a => (same_degree tr a).trans hd.symm
  have dgb : ∀ v, sites G (fun a => G.adj a v) = d := fun v => by
    rw [← dga v]; congr 1; funext a; exact propext ⟨fun k => G.symm k, fun k => G.symm k⟩
  -- pairs times degree is at most m * n
  have dens : d * P ≤ m * n := by
    have w := swap (fun (v a : V) => (if G.adj a v then 1 else 0) * (B a / 2)) G.verts G.verts
    have l : (total G.verts fun v => total G.verts fun a => (if G.adj a v then 1 else 0) * (B a / 2)) ≤ m * n := by
      have : (total G.verts fun _ : V => m) = m * n := by rw [total_const, hn, Nat.mul_comm]; rfl
      rw [← this]
      refine total_le_total fun v _ => Nat.le_trans (Nat.le_of_eq (total_congr fun a _ => ?_)) (collect lim v)
      by_cases k : G.adj a v <;> simp [k]
    rw [w] at l
    refine Nat.le_trans (Nat.le_of_eq ?_) l
    rw [hP]; unfold pairSum; rw [← total_scale_left]
    refine total_congr fun a _ => ?_
    rw [scale_right]; congr 1; rw [← dga a]; unfold sites
    exact total_congr fun v _ => by split <;> rfl
  -- a target that few routes miss
  obtain ⟨t, ht⟩ := least_value (G := G) (blocked G S r p D Z) r
  have bt : blocked G S r p D Z t ≤ b * (n * (h * m)) := by
    have l := load (G := G) (r := r) (p := p) (D := D) bal Z (fun _ => 1) d (fun v => by
      refine Nat.le_of_eq (Eq.trans ?_ (dgb v)); unfold sites; exact total_congr fun a _ => by split <;> rfl)
    rw [total_congr fun a _ => Nat.one_mul _, ← hb, ← hn, ← hz] at l
    rw [← hn] at ht
    exact num1 n0 (Nat.le_trans ht l) dens (Nat.le_of_lt above)
  -- piles that few routes miss
  let Q := fun w => blocked G S r p D Z w ≤ 2 * (m * (b * (n * h)))
  have badw : 2 * (total G.verts fun w => if Q w then 0 else B w / 2) ≤ z := by
    have l := load (G := G) (r := r) (p := p) (D := D) bal Z (fun a => B a / 2) m (collect lim)
    rw [← hb, ← hn, ← hz] at l
    refine num2 (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) nh)) (Nat.le_trans ?_ l)
    rw [← scale_right]
    refine total_le_total fun w _ => ?_
    by_cases k : Q w
    · rw [ite_eq_left k, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right k]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_le k))
  have cap : B t / 2 ≤ m := Nat.le_trans (Nat.div_le_self _ _) (lim t _ ⟨B, .refl _, Nat.le_refl _⟩)
  have good : P ≤ (total G.verts fun v => if Q v ∧ v ≠ t then B v / 2 else 0) +
      (total G.verts fun w => if Q w then 0 else B w / 2) + B t / 2 := by
    rw [← total_ite_eq G.nodup (G.complete t) (B t / 2), ← total_add, ← total_add, hP]
    refine total_le_total fun v _ => ?_
    by_cases k : Q v
    · by_cases e : v = t
      · subst e; simp
      · simp [k, e]
    · simp [k]
  -- deliver q pebbles to the target
  have win : Delivers G B t (m+1) := by
    refine gather (Q := Q) (L := 2 * b) (fun F sf w qw _ => ?_) ?_
    · have fb : ∀ a, blocked G S r p D F a ≤ b * (n * (h * (q * (2 * b)))) := fun a => by
        have l := load (G := G) (r := r) (p := p) (D := D) bal F (fun x => if x = a then 1 else 0) 1 (fun v => by
          refine Nat.le_trans (total_le_total (g := fun x => if x = a then 1 else 0) fun x _ => ?_)
            (Nat.le_of_eq (total_ite_eq G.nodup (G.complete a) 1))
          split
          · exact Nat.le_refl _
          · exact Nat.zero_le _)
        rw [← hb, ← hn, Nat.one_mul] at l
        refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq ?_) l) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [hm]; exact sf))))
        refine ((total_congr fun x _ => ?_).trans (total_ite_eq G.nodup (G.complete a) (blocked G S r p D F a))).symm
        by_cases k : x = a
        · subst k; simp
        · simp [k]
      have b1 := blocked_or (G := G) (S := S) (r := r) (p := p) (D := D) Z F w
      have b2 := blocked_or (G := G) (S := S) (r := r) (p := p) (D := D) Z F t
      have tot := num3 nh (by omega) (show m < q by omega) dg qw bt (fb w)
      obtain ⟨k, kl, kw⟩ := meet bal aut rt (X := fun v => Z v ∨ F v) (dga w) (dga t) (by
        rw [← hn]
        refine Nat.lt_of_le_of_lt (Nat.add_le_add b1 b2) (Nat.lt_of_le_of_lt ?_ (num3 nh (by omega) (show m < q by omega) dg qw bt (Nat.le_refl _)))
        have := fb w; have := fb t; omega)
      exact ⟨k, by rw [hb]; exact kl, kw.mono fun v i => i.imp (fun j => ⟨fun e => j (.inl e), fun e => j (.inr e)⟩) id⟩
    · have : (m+1) * (2 * b) = 2 * (b * q) := by rw [← hm]; ac_rfl
      rw [this]; omega
  have := lim t _ win
  omega

/-- The connected-diameter form, for the frozen target. -/
theorem wide_target (c : Connected G) (tr : ∀ r, TransitiveAt G r) (diam : ∀ x y, ∃ d, d ≤ D ∧ WalkLen G x y d)
    (D1 : 1 ≤ D) (x : V) (deg : bound D ≤ sites G (G.adj x)) : HasGlobal2PP G c :=
  wide c (tr x) (fun v => diam v x) D1 deg

/-- From diameter seven on, this threshold is below the old one. -/
theorem lower {D : Nat} (h : 7 ≤ D) : 2 * (bound D + 2) < 3 * TenJoint.cutoff D := by
  have key : ∀ k, 4 * ((k+8) * (k+8)) + 3 * (k+8) ≤ 280 * 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => have small : k < 2 ^ k := Nat.lt_two_pow_self
                   rw [Nat.pow_succ]; have : (k+1+8) * (k+1+8) = (k+8)*(k+8) + 2*(k+8) + 1 := by
                     rw [show k+1+8 = (k+8)+1 by omega, Nat.add_mul, Nat.mul_add]; omega
                   omega
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 7 := ⟨D - 7, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ k := ⟨_, rfl⟩
  have x1 : 1 ≤ x := by rw [hx]; exact Nat.pow_pos (by decide)
  have e8 : 2 ^ (k+7+1) = 256 * x := by rw [hx, show k+7+1 = k+8 by omega, Nat.pow_add]; omega
  have e7 : 2 * 2 ^ (k+7) = 256 * x := by rw [hx, Nat.pow_add]; omega
  have b1 : bound (k+7) = (4 * ((k+8) * (k+8)) + 3 * (k+8)) * (256 * x) := by
    have gen : ∀ a b y : Nat, 4 * (a * y) + 3 * (b * y) = (4 * a + 3 * b) * y := fun a b y => by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    unfold bound; rw [e8, show k+7+1 = k+8 by omega]; exact gen _ _ _
  have b2 := Nat.mul_le_mul_right (256 * x) (key k)
  rw [← hx] at b2
  have b3 : 280 * x * (256 * x) = 71680 * (x * x) := by
    rw [show 280 * x * (256 * x) = 280 * 256 * (x * x) by ac_rfl]
  have b4 : TenJoint.cutoff (k+7) = (256 * x - 1) * (256 * x - 1) := by unfold TenJoint.cutoff; rw [e7]
  obtain ⟨y, hy⟩ : ∃ y, 256 * x = y + 1 := ⟨256 * x - 1, by omega⟩
  have b5 : (y + 1) * (y + 1) = y * y + 2 * y + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
  have b6 : (256 * x) * (256 * x) = 65536 * (x * x) := by
    rw [show 256 * x * (256 * x) = 256 * 256 * (x * x) by ac_rfl]
  have b7 : x ≤ x * x := Nat.le_mul_of_pos_right x x1
  rw [b4, hy, Nat.add_sub_cancel]
  rw [hy, b5] at b6
  omega
end Orbit
#print axioms Orbit.wide
#print axioms Orbit.lower
