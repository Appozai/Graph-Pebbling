import Sym
import Carry
import TenDiameter
/- Symmetry averaging. Route pebbles along translates of one fixed system of routes. Averaged over all
automorphisms the load on every vertex is even, so few routes are blocked by empty sites. This closes every
vertex-transitive graph whose degree is about (diameter)^2 * 2^diameter, for every diameter. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Sym Carry
namespace Orbit
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Numbers -/
theorem num1 {n d b h z q P x : Nat} (n0 : 0 < n) (a : n * x ≤ d * (b * (n * (h * z)))) (l : d * P ≤ q * n)
    (c : z ≤ P) : x ≤ b * (n * (h * q)) := by
  have e : d * (b * (n * (h * z))) = n * (b * (h * (d * z))) := by ac_rfl
  rw [e] at a
  refine Nat.le_trans (Nat.le_of_mul_le_mul_left a n0) ?_
  have : d * z ≤ q * n := Nat.le_trans (Nat.mul_le_mul_left _ c) l
  have := Nat.mul_le_mul_left b (Nat.mul_le_mul_left h this)
  rwa [show b * (h * (q * n)) = b * (n * (h * q)) by ac_rfl] at this

theorem num2 {W q b n h z : Nat} (pos : 0 < q * (b * (n * h)))
    (a : W * (2 * (q * (b * (n * h)))) ≤ q * (b * (n * (h * z)))) : 2 * W ≤ z := by
  rw [show W * (2 * (q * (b * (n * h)))) = q * (b * (n * h)) * (2 * W) by ac_rfl,
    show q * (b * (n * (h * z))) = q * (b * (n * h)) * z by ac_rfl] at a
  exact Nat.le_of_mul_le_mul_left a pos

theorem num3 {n h d b q p x y f : Nat} (c0 : 0 < n * h) (b0 : 0 < b) (l : p < q)
    (deg : 4 * (b * b * q) + 3 * (b * q) ≤ d) (hx : x ≤ 2 * (p * (b * (n * h)))) (hy : y ≤ b * (n * (h * p)))
    (hf : f ≤ b * (n * (h * (q * (2 * b))))) : (x + f) + (y + f) < n * (h * d) := by
  have e1 : 2 * (p * (b * (n * h))) = n * h * (2 * (b * p)) := by ac_rfl
  have e2 : b * (n * (h * p)) = n * h * (b * p) := by ac_rfl
  have e3 : b * (n * (h * (q * (2 * b)))) = n * h * (2 * (b * b * q)) := by ac_rfl
  have e4 : n * (h * d) = n * h * d := by ac_rfl
  have bp : b * p < b * q := Nat.mul_lt_mul_of_pos_left l b0
  have := Nat.mul_lt_mul_of_pos_left (show 2 * (b * p) + 2 * (b * b * q) + (b * p + 2 * (b * b * q)) < d by omega) c0
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at this
  omega

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {S : List (V → V)} {h D : Nat} {p : V → Nat → V}

/-! ### A fixed system of routes from the root -/
theorem routes (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d) : ∃ p : V → Nat → V, ∀ u, p u 0 = r ∧ p u D = u ∧
    ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1)) := by
  have go : ∀ {v x : V} {d}, WalkLen G v x d → ∃ q : Nat → V, q 0 = x ∧ (∀ j, d ≤ j → q j = v) ∧
      ∀ i, q i = q (i+1) ∨ G.adj (q i) (q (i+1)) := by
    intro v x d w
    induction w with
    | refl a => exact ⟨fun _ => a, rfl, fun _ _ => rfl, fun _ => .inl rfl⟩
    | @step a b c d e _ ih =>
      obtain ⟨q, q0, qd, qs⟩ := ih
      refine ⟨fun i => if i ≤ d then q i else a, by simp [q0], fun j l => ite_eq_right (by omega), fun i => ?_⟩
      by_cases l : i < d
      · simp only [show i ≤ d by omega, show i + 1 ≤ d by omega, if_true]; exact qs i
      by_cases m : i = d
      · subst m; right
        simp only [Nat.le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
        rw [qd i (Nat.le_refl _)]; exact G.symm e
      · left; simp only [show ¬ i ≤ d by omega, show ¬ i + 1 ≤ d by omega, if_false]
  have all : ∀ u, ∃ q : Nat → V, q 0 = r ∧ q D = u ∧ ∀ i, q i = q (i+1) ∨ G.adj (q i) (q (i+1)) := fun u => by
    obtain ⟨d, l, w⟩ := rad u
    obtain ⟨q, a, b, c⟩ := go w
    exact ⟨q, a, b D l, c⟩
  exact ⟨fun u => Classical.choose (all u), fun u => Classical.choose_spec (all u)⟩

theorem along {A : V → Prop} {q : Nat → V} (s : ∀ i, q i = q (i+1) ∨ G.adj (q i) (q (i+1))) :
    ∀ j, (∀ i, i ≤ j → A (q i)) → ∃ n, n ≤ j ∧ Go G A (q 0) (q j) n
  | 0, _ => ⟨0, Nat.le_refl _, .refl _⟩
  | j+1, h => by
    obtain ⟨n, l, w⟩ := along s j fun i k => h i (by omega)
    rcases s j with e | e
    · exact ⟨n, by omega, e ▸ w⟩
    · exact ⟨n+1, by omega, w.trans (.step e (h _ (Nat.le_refl _)) (.refl _))⟩

/-! ### Counting blocked routes -/
/-- `f` carries the route to `u` through a site of `X`. -/
def Hit (p : V → Nat → V) (D : Nat) (X : V → Prop) (f : V → V) (u : V) : Prop := ∃ i, i ≤ D ∧ X (f (p u i))

open Classical in
/-- Number of routes that leave `a` and are blocked by `X`. -/
noncomputable def blocked (G : Graph V) (S : List (V → V)) (r : V) (p : V → Nat → V) (D : Nat) (X : V → Prop) (a : V) : Nat :=
  total S fun f => if G.adj a (f r) then sites G (Hit p D X f) else 0

theorem hits (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (X : V → Prop) [DecidablePred X] (b : V) :
    (total S fun f => if X (f b) then 1 else 0) = h * sites G X := by
  have w := swap (fun (f : V → V) (v : V) => (if f b = v then 1 else 0) * (if X v then 1 else 0)) G.verts S
  rw [total_congr fun v _ => (scale_right S (if X v then 1 else 0) _).trans (by rw [bal b v])] at w
  rw [total_scale_left] at w
  refine Eq.trans (total_congr fun f _ => ?_) (w.trans (by unfold sites; congr 1; exact total_congr fun v _ => by split <;> rfl))
  refine ((total_congr fun v _ => ?_).trans (total_ite_eq G.nodup (G.complete (f b)) (if X (f b) then 1 else 0))).symm
  by_cases e : f b = v
  · subst e; simp
  · simp [e, Ne.symm e]

theorem sites_ex (R : V → Nat → Prop) (D : Nat) :
    sites G (fun u => ∃ i, i ≤ D ∧ R u i) ≤ total (List.range (D+1)) fun i => sites G fun u => R u i := by
  classical
  unfold sites
  rw [swap (fun (i : Nat) (u : V) => if R u i then 1 else 0)]
  refine total_le_total fun u _ => ?_
  by_cases e : ∃ i, i ≤ D ∧ R u i
  · obtain ⟨i, l, k⟩ := e
    refine Nat.le_trans ?_ (le_total_of_mem (f := fun i => if R u i then 1 else 0) (List.mem_range.mpr (show i < D+1 by omega)))
    simp only [k, if_true]; split <;> omega
  · rw [ite_eq_right e]; exact Nat.zero_le _

theorem volume (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (X : V → Prop) :
    (total S fun f => sites G (Hit p D X f)) ≤ (D+1) * (G.order * (h * sites G X)) := by
  classical
  refine Nat.le_trans (total_le_total fun f _ => sites_ex (G := G) (fun u i => X (f (p u i))) D) ?_
  rw [swap (fun (f : V → V) (i : Nat) => sites G fun u => X (f (p u i)))]
  have each : ∀ i, (total S fun f => sites G fun u => X (f (p u i))) = G.order * (h * sites G X) := fun i => by
    have w := swap (fun (f : V → V) (u : V) => if X (f (p u i)) then 1 else 0) G.verts S
    refine Eq.trans (total_congr fun f _ => total_congr fun u _ => ?_) (w.trans ?_)
    · split <;> rfl
    · rw [total_congr fun u _ => hits (G := G) bal X (p u i), total_const]; rfl
  rw [total_congr fun i _ => each i, total_const, List.length_range]
  exact Nat.le_refl _

/-- **Even load.** If no vertex sees more than `M` units of `g` next to it, the blocked weight is small. -/
theorem load (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (X : V → Prop) (g : V → Nat) (M : Nat)
    (top : ∀ v, (open Classical in total G.verts fun a => if G.adj a v then g a else 0) ≤ M) :
    (total G.verts fun a => g a * blocked G S r p D X a) ≤ M * ((D+1) * (G.order * (h * sites G X))) := by
  classical
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left M (volume (G := G) (p := p) (D := D) bal X))
  rw [← total_scale_left]
  have e : (total G.verts fun a => g a * blocked G S r p D X a) =
      total S fun f => (total G.verts fun a => if G.adj a (f r) then g a else 0) * sites G (Hit p D X f) := by
    have w := swap (fun (a : V) (f : V → V) => (if G.adj a (f r) then g a else 0) * sites G (Hit p D X f)) S G.verts
    refine Eq.trans (total_congr fun a _ => ?_) (w.trans (total_congr fun f _ => scale_right _ _ _))
    unfold blocked; rw [← total_scale_left]
    refine total_congr fun f _ => ?_
    by_cases k : G.adj a (f r) <;> simp [k]
  rw [e]
  exact total_le_total fun f _ => Nat.mul_le_mul_right _ (top (f r))

/-- Vertices not reached from `a` within `D+1` steps outside `X`. -/
def Far (G : Graph V) (D : Nat) (X : V → Prop) (a e : V) : Prop := ¬ ∃ n, n ≤ D+1 ∧ Go G (fun v => ¬ X v) a e n

theorem far_few (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h)
    (aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f)
    (rt : ∀ u, p u 0 = r ∧ p u D = u ∧ ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1))) (X : V → Prop) (a : V) :
    sites G (Far G D X a) * (h * sites G (G.adj a)) ≤ blocked G S r p D X a := by
  classical
  rw [← hits (G := G) bal (G.adj a) r, ← total_scale_left]
  unfold blocked
  refine total_le_total fun f m => ?_
  by_cases k : G.adj a (f r)
  · rw [ite_eq_left k, ite_eq_left k, Nat.mul_one]
    obtain ⟨e, rfl⟩ := aut f m
    rw [← TenAtoms.pre_sites e (Far G D X a)]
    refine sites_mono fun u far => ?_
    apply Classical.byContradiction; intro no
    apply far
    have free : ∀ i, i ≤ D → ¬ X (e.toFun (p u i)) := fun i l x => no ⟨i, l, x⟩
    obtain ⟨n, l, w⟩ := along (G := G) (A := fun v => ¬ X v) (q := fun i => e.toFun (p u i))
      (fun i => ((rt u).2.2 i).imp (congrArg e.toFun) e.map_adj) D free
    rw [(rt u).2.1] at w
    have f0 := free 0 (Nat.zero_le _)
    refine ⟨n+1, by omega, .step (b := e.toFun (p u 0)) (by rw [(rt u).1]; exact k) f0 w⟩
  · rw [ite_eq_right k, ite_eq_right k]; exact Nat.le_refl _

theorem blocked_or (X Y : V → Prop) (a : V) :
    blocked G S r p D (fun v => X v ∨ Y v) a ≤ blocked G S r p D X a + blocked G S r p D Y a := by
  unfold blocked; rw [← total_add]
  refine total_le_total fun f _ => ?_
  split
  · refine Nat.le_trans (sites_mono (q := fun u => Hit p D X f u ∨ Hit p D Y f u) ?_) (sites_or _ _)
    rintro u ⟨i, l, x | y⟩
    · exact .inl ⟨i, l, x⟩
    · exact .inr ⟨i, l, y⟩
  · exact Nat.le_refl _

/-- Two vertices with few blocked routes are joined by a short route avoiding `X`. -/
theorem meet (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h)
    (aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f)
    (rt : ∀ u, p u 0 = r ∧ p u D = u ∧ ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1))) {X : V → Prop} {w t : V}
    {d : Nat} (dw : sites G (G.adj w) = d) (dt : sites G (G.adj t) = d)
    (few : blocked G S r p D X w + blocked G S r p D X t < G.order * (h * d)) :
    ∃ n, n ≤ 2 * (D+1) ∧ Go G (fun v => ¬ X v ∨ v = t) w t n := by
  have a := far_few bal aut rt X w
  have b := far_few bal aut rt X t
  rw [dw] at a; rw [dt] at b
  obtain ⟨e, x, y⟩ : ∃ e, ¬ Far G D X w e ∧ ¬ Far G D X t e := by
    apply Classical.byContradiction; intro no
    have all : G.order ≤ sites G (Far G D X w) + sites G (Far G D X t) := by
      refine Nat.le_trans ?_ (sites_or _ _)
      rw [← Seven.total_one (G := G)]
      refine Nat.le_trans (total_le_total fun v _ => ?_) (Nat.le_refl (sites G fun v => Far G D X w v ∨ Far G D X t v))
      by_cases k : Far G D X w v ∨ Far G D X t v
      · rw [ite_eq_left k]; exact Nat.le_refl _
      · exact (no ⟨v, fun i => k (.inl i), fun i => k (.inr i)⟩).elim
    have := Nat.mul_le_mul_right (h * d) all
    rw [Nat.add_mul] at this; omega
  obtain ⟨m, ml, mw⟩ := Classical.not_not.mp x
  obtain ⟨k, kl, kw⟩ := Classical.not_not.mp y
  exact ⟨m + k, by omega, (mw.mono fun _ i => .inl i).trans kw.back⟩

theorem least_value (g : V → Nat) (a : V) : ∃ t, G.order * g t ≤ total G.verts g := by
  obtain ⟨m, ⟨t, e⟩, low⟩ := nat_least (fun m => ∃ t, g t = m) ⟨g a, a, rfl⟩
  refine ⟨t, ?_⟩
  rw [show G.order * g t = total G.verts fun _ => g t from (total_const _ _).symm]
  refine total_le_total fun v _ => ?_
  apply Nat.le_of_not_lt; intro l
  exact low (g v) (by omega) ⟨v, rfl⟩

/-- All pairs next to `v` can be moved onto `v`. -/
theorem collect {B : Board V} {q : Nat} (lim : TenNext.Limited G B q) (v : V) :
    (open Classical in total G.verts fun a => if G.adj a v then B a / 2 else 0) ≤ q := by
  classical
  let E : Board V := fun a => if G.adj a v then B a else 0
  obtain ⟨T, on, m, Z, z, le⟩ := Root.sweep_on (H := G) (Q := fun a => G.adj a v) (P := fun x => x = v)
    (fun a k => ⟨v, rfl, k⟩) (E := E) (fun a n => by
      apply Classical.byContradiction; intro k; exact n (by simp only [E, k, ite_false]))
  have tv : mass G T = T v := by
    rw [← mass_single G v (T v)]; congr 1; funext x
    by_cases k : x = v
    · subst k; simp [single]
    · have : T x = 0 := Classical.byContradiction fun n => k (on x n)
      simp [single, k, this]
  have e : (total G.verts fun a => if G.adj a v then B a / 2 else 0) = pairSum G E :=
    total_congr fun a _ => by by_cases k : G.adj a v <;> simp [E, k]
  rw [e, ← m, tv]
  refine lim v _ (delivers_mono G (A := E) (fun a => ?_) ⟨Z, z, le v⟩)
  show (if G.adj a v then B a else 0) ≤ B a
  split <;> omega
end Orbit
