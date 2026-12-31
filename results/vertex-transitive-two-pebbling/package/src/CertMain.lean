import CertRound
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace Cert
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V}

/-- The potential of a stock. The first pebble of a site is worth `d`, later ones `f`.
Every pebble at the root is worth `f r`. -/
def value (G : Graph V) (f d : V → Nat) (r : V) (B : Board V) : Nat :=
  mass G (fun v => if v = r then f r * B r else if 0 < B v then f v * (B v - 1) + d v else 0)

/-- `f` at most doubles on an edge, and `d u` pays for the largest increase at `u`. -/
structure Fits (G : Graph V) (f d : V → Nat) : Prop where
  small : ∀ v, d v ≤ f v
  rise : ∀ u w, G.adj u w → f w ≤ f u + d u

/-- Soundness. A `k`-fold delivery needs potential at least `k * f r`. -/
theorem sound {f d : V → Nat} (h : Fits G f d) {r : V} {B : Board V} {k : Nat}
    (q : Delivers G B r k) : k * f r ≤ value G f d r B := by
  have mono : ∀ A A', Step G A A' → value G f d r A' ≤ value G f d r A := by
    rintro A A' ⟨u, w, e, two, lu, lw, off⟩
    have ne : u ≠ w := fun t => G.irrefl _ (t ▸ e)
    have gain : (if w = r then f r * A' r else if 0 < A' w then f w * (A' w - 1) + d w else 0) ≤
        (if w = r then f r * A r else if 0 < A w then f w * (A w - 1) + d w else 0) + f w := by
      by_cases a : w = r
      · subst a; simp only [ite_true]; rw [lw, Nat.mul_succ]; omega
      simp only [a, ite_false]
      have := h.small w
      by_cases b : 0 < A w
      · have x : A' w - 1 = (A w - 1) + 1 := by omega
        rw [ite_eq_left (by omega : 0 < A' w), ite_eq_left b, x, Nat.mul_succ]; omega
      · have x : A' w - 1 = 0 := by omega
        rw [ite_eq_left (by omega : 0 < A' w), ite_eq_right b, x]; omega
    refine step_sum e (fun v p s => ?_) ?_ gain
    · by_cases a : v = r
      · subst a; simp only [ite_true, off v p s]
      · simp only [a, ite_false, off v p s]
    have r1 := h.rise u w e
    have r2 := h.small u
    by_cases a : u = r
    · subst a; simp only [ite_true]; rw [← lu, Nat.mul_add]; omega
    simp only [a, ite_false]
    rw [ite_eq_left (by omega : 0 < A u)]
    by_cases b : 0 < A' u
    · have x : A u - 1 = (A' u - 1) + 2 := by omega
      rw [ite_eq_left b, x, Nat.mul_add]; omega
    · have x : A u - 1 = 1 := by omega
      rw [ite_eq_right b, x]; omega
  obtain ⟨A, t, l⟩ := q
  have a := reach_mono (F := value G f d r) mono t
  have b := le_total_of_mem (f := fun v => if v = r then f r * A r else
    if 0 < A v then f v * (A v - 1) + d v else 0) (G.complete r)
  simp only [ite_true] at b
  have b' : f r * A r ≤ value G f d r A := b
  have := Nat.mul_le_mul_left (f r) l
  rw [Nat.mul_comm k]; omega

open Classical in
/-- The quantitative two-pebbling bound for potentials. No diameter, degree, connectivity or
symmetry hypothesis. Every unit of score beyond `2 * price + 1` adds `min f`. -/
theorem gap (c : Connected G) {f d : V → Nat} (rise : ∀ u w, G.adj u w → f w ≤ f u + d u)
    (small : ∀ v, d v ≤ f v) {m : Nat} (pos : 0 < m) {o : V} (eo : f o = m) (low : ∀ v, m ≤ f v)
    {r : V} {B : Board V} (empty : B r = 0) :
    2 * f r + m * (mass G B + supportSize G B) ≤
      value G f d r B + m * (2 * piRooted G c r 1 + 1) := by
  let K := mass G (fun v => f v + d v)
  let C := 2 ^ K * m
  obtain ⟨S, hS⟩ : ∃ S : V → Prop, ∀ v, S v ↔ 0 < B v := ⟨_, fun _ => Iff.rfl⟩
  have big : ∀ v, f v + d v ≤ C := by
    intro v
    have a : f v + d v ≤ K := le_total_of_mem (f := fun v => f v + d v) (G.complete v)
    have b : K < 2 ^ K := Nat.lt_two_pow_self
    have := Nat.mul_le_mul_left (2 ^ K) pos
    show _ ≤ 2 ^ K * m
    omega
  have avg : ∀ a, m ≤ a → a ≤ C →
      sm C (fun i => 2 ^ lev (C + i + 1) (2 ^ K * a) K) = 2 ^ K * a := by
    intro a l u
    rw [average C K a (Nat.mul_le_mul_left _ l)]
    exact Nat.min_eq_left (Nat.mul_le_mul_left _ u)
  have each : ∀ i, i < C →
      2 * 2 ^ lev (C + i + 1) (2 ^ K * f r) K + 2 * sites G S ≤ 2 * piRooted G c r 1 + 1 +
        mass G (fun v => if S v then 2 ^ lev (C + i + 1) (2 ^ K * (f v + d v)) K -
          2 ^ lev (C + i + 1) (2 ^ K * f v) K else 0) := by
    intro i _
    have := dyadic c (l := fun v => lev (C + i + 1) (2 ^ K * f v) K)
      (E := fun v => lev (C + i + 1) (2 ^ K * (f v + d v)) K)
      (fun u w e => lev_double K (by
        have a := rise u w e
        have b := small u
        have := Nat.mul_le_mul_left (2 ^ K) (show f w ≤ 2 * f u by omega)
        rwa [Nat.mul_left_comm] at this))
      (fun u w e => lev_mono K (Nat.mul_le_mul_left _ (rise u w e)))
      (o := o) (r := r) (lev_zero K (by rw [eo]; show C < _; omega)) S (fun t => by have := (hS r).mp t; omega)
    exact this
  have all := sm_le each
  rw [sm_add, sm_add, sm_const, sm_const, sm_mul, avg _ (low r) (by have := big r; omega),
    sm_mass] at all
  have cost : mass G (fun v => sm C (fun i => if S v then 2 ^ lev (C + i + 1) (2 ^ K * (f v + d v)) K -
      2 ^ lev (C + i + 1) (2 ^ K * f v) K else 0)) ≤ 2 ^ K * mass G (fun v => if S v then d v else 0) := by
    unfold mass
    rw [← total_scale_left]
    apply total_le_total
    intro v _
    by_cases s : S v
    · simp only [s, ite_true]
      have t : sm C (fun i => (2 ^ lev (C + i + 1) (2 ^ K * (f v + d v)) K -
          2 ^ lev (C + i + 1) (2 ^ K * f v) K) + 2 ^ lev (C + i + 1) (2 ^ K * f v) K) =
          2 ^ K * (f v + d v) := by
        refine Eq.trans ?_ (avg (f v + d v) (by have := low v; omega) (big v))
        apply sm_congr
        intro i _
        exact Nat.sub_add_cancel (Nat.pow_le_pow_right (n := 2) (by decide)
          (lev_mono K (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))))
      rw [sm_add, avg (f v) (low v) (by have := big v; omega)] at t
      have e := Nat.mul_add (2 ^ K) (f v) (d v)
      omega
    · simp only [s, ite_false, sm_const]; omega
  have main : 2 * f r + 2 * (m * sites G S) ≤
      m * (2 * piRooted G c r 1 + 1) + mass G (fun v => if S v then d v else 0) := by
    have pk : 0 < 2 ^ K := Nat.pow_pos (by decide)
    refine Nat.le_of_mul_le_mul_left ?_ pk
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (2 ^ K) 2, Nat.mul_left_comm (2 ^ K) 2,
      ← Nat.mul_assoc (2 ^ K) m, ← Nat.mul_assoc (2 ^ K) m]
    have x : C * (2 * sites G S) = 2 * (C * sites G S) := Nat.mul_left_comm _ _ _
    rw [x] at all
    show _ + 2 * (C * _) ≤ C * _ + _
    omega
  have stock : m * mass G B + mass G (fun v => if S v then d v else 0) ≤
      value G f d r B + m * sites G S := by
    unfold value mass sites
    rw [← total_scale_left, ← total_scale_left, ← total_add, ← total_add]
    apply total_le_total
    intro v _
    by_cases a : v = r
    · subst a
      have ns : ¬ S v := fun t => by have := (hS v).mp t; omega
      simp [ns, empty]
    simp only [a, ite_false]
    by_cases s : 0 < B v
    · simp only [(hS v).mpr s, s, ite_true]
      have x := Nat.mul_le_mul_right (B v - 1) (low v)
      have y : m * B v = m * (B v - 1) + m := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    · have z : B v = 0 := by omega
      have ns : ¬ S v := fun t => s ((hS v).mp t)
      simp [ns, z]
  have supp : supportSize G B = sites G S := by
    rw [support_count]; apply total_congr; intro v _; by_cases s : 0 < B v
    · rw [ite_eq_left s, ite_eq_left ((hS v).mpr s)]
    · rw [ite_eq_right s, ite_eq_right fun t => s ((hS v).mp t)]
  rw [supp, Nat.mul_add]; omega

/-- **No potential can certify a two-pebbling failure**, on any connected graph.
At the ordinary threshold every admissible potential is already large enough for two pebbles. -/
theorem two_paid (c : Connected G) {f d : V → Nat} (h : Fits G f d) (pos : ∀ v, 0 < f v)
    {r : V} {B : Board V} (empty : B r = 0)
    (sc : 2 * piRooted G c r 1 + 1 ≤ mass G B + supportSize G B) :
    2 * f r ≤ value G f d r B := by
  obtain ⟨o, _, l⟩ := TenAtoms.least (fun _ : V => True) f r trivial
  have a := gap c h.rise h.small (pos o) rfl (fun v => l v trivial) empty
  have := Nat.mul_le_mul_left (f o) sc
  omega

/-- A potential proving that `B` has no `k`-fold delivery to `r`. -/
def Refutes (G : Graph V) (r : V) (B : Board V) (k : Nat) : Prop :=
  ∃ f d : V → Nat, Fits G f d ∧ (∀ v, 0 < f v) ∧ value G f d r B < k * f r

theorem Refutes.sound {r : V} {B : Board V} {k : Nat} (h : Refutes G r B k) : ¬ Delivers G B r k := by
  obtain ⟨f, d, a, _, b⟩ := h
  intro t
  have := Cert.sound a t
  omega

/-- Every losing board with score above twice the price is invisible to all potentials. -/
theorem invisible (c : Connected G) {r : V} {B : Board V}
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    ¬ Refutes G r B 2 := by
  rintro ⟨f, d, h, pos, lt⟩
  have := two_paid c h pos (root_empty c sc bad) (by have := piRooted_le_piK G c r 1; omega)
  omega

/-- Sufficient test for one graph. If every packed two-pebble loss has a potential certificate,
the graph has the two-pebbling property. The hypothesis is NOT universal: on the 5-cycle the loss
(0,1,3,3,0) has no certificate. This does not settle vertex-transitive two-pebbling. -/
theorem closes (c : Connected G)
    (h : ∀ r B, B r = 0 → Packed G B → ¬ Delivers G B r 2 → Refutes G r B 2) : HasGlobal2PP G c := by
  intro r B sc
  apply Classical.byContradiction; intro bad
  obtain ⟨A, t, e, p⟩ := minimal_failure c sc bad
  exact invisible c t e (h r A (root_empty c t e) p e)

end Cert
#print axioms Cert.sound
#print axioms Cert.gap
#print axioms Cert.two_paid
#print axioms Cert.invisible
#print axioms Cert.closes
