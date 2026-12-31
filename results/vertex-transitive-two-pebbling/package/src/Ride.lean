import Fixed
/- Averaged routes in rounds of doubling length. The position spreads out as fast as the route grows,
so the blocked share is a convergent sum and the diameter does not enter. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow
namespace Ride
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A uniform family of automorphisms together with one shortest route from `r` to every vertex. -/
structure Kit (c : Connected G) (r : V) where
  S : List (V → V)
  h : Nat
  h0 : 0 < h
  aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f
  bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h
  p : V → Nat → V
  start : ∀ u, p u 0 = r
  stop : ∀ u i, dst c r u ≤ i → p u i = u
  move : ∀ u i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1))

theorem walk_fun {a b : V} {n : Nat} (w : WalkLen G a b n) : ∃ q : Nat → V, q 0 = a ∧ (∀ i, n ≤ i → q i = b) ∧
    ∀ i, q i = q (i+1) ∨ G.adj (q i) (q (i+1)) := by
  induction w with
  | refl a => exact ⟨fun _ => a, rfl, fun _ _ => rfl, fun _ => .inl rfl⟩
  | @step a b c' n e _ ih =>
    obtain ⟨q, q0, qe, qs⟩ := ih
    refine ⟨fun i => match i with | 0 => a | i+1 => q i, rfl, fun i l => ?_, fun i => ?_⟩
    · match i, l with
      | i+1, l => exact qe i (by omega)
    · match i with
      | 0 => right; show G.adj a (q 0); rw [q0]; exact e
      | i+1 => exact qs i

theorem kit (c : Connected G) (tr : TransitiveAt G r) : Nonempty (Kit c r) := by
  obtain ⟨S, h, h0, aut, bal⟩ := balanced tr
  have w : ∀ u, ∃ q : Nat → V, q 0 = r ∧ (∀ i, dst c r u ≤ i → q i = u) ∧ ∀ i, q i = q (i+1) ∨ G.adj (q i) (q (i+1)) :=
    fun u => walk_fun (Prepub.Demand.metric c r u).1
  exact ⟨⟨S, h, h0, aut, bal, fun u => Classical.choose (w u), fun u => (Classical.choose_spec (w u)).1,
    fun u => (Classical.choose_spec (w u)).2.1, fun u => (Classical.choose_spec (w u)).2.2⟩⟩

variable {c : Connected G} (K : Kit c r)

open Classical in
/-- Weight carried by free routes of length `ρ` to `v`. -/
noncomputable def push (X : V → Prop) (ρ : Nat) (a : V → Nat) (v : V) : Nat :=
  total K.S fun f => total G.verts fun u =>
    if f u = v then (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then a (f r) else 0) else 0

open Classical in
/-- Weight lost on blocked routes. -/
noncomputable def hit (X : V → Prop) (ρ : Nat) (a : V → Nat) : Nat :=
  total K.S fun f => total G.verts fun u => if dst c r u ≤ ρ ∧ ∃ i, i ≤ ρ ∧ X (f (K.p u i)) then a (f r) else 0

theorem starts (a : V → Nat) (v : V) : (total K.S fun f => a (f v)) = K.h * total G.verts a := by
  have e : ∀ f : V → V, a (f v) = total G.verts fun x => if f v = x then a x else 0 := fun f => by
    refine Eq.trans (b := total G.verts fun x => if x = f v then a (f v) else 0) ?_ (total_congr fun x _ => ?_)
    · exact (total_ite_eq G.nodup (G.complete (f v)) (a (f v))).symm
    · by_cases i : x = f v
      · rw [ite_eq_left i, ite_eq_left i.symm, i]
      · rw [ite_eq_right i, ite_eq_right fun j => i j.symm]
  rw [total_congr fun f _ => e f, swap (fun (f : V → V) (x : V) => if f v = x then a x else 0), ← total_scale_left]
  refine total_congr fun x _ => ?_
  rw [← K.bal v x, Nat.mul_comm, ← total_scale_left]
  exact total_congr fun f _ => by split <;> simp

theorem ball_sum (ρ : Nat) (s : Nat) : (total G.verts fun u => if dst c r u ≤ ρ then s else 0) = ball c ρ r * s := by
  unfold ball sites
  rw [← scale_right]
  exact total_congr fun u _ => by split <;> simp

theorem split_sum (X : V → Prop) (ρ : Nat) (a : V → Nat) :
    total G.verts (push K X ρ a) + hit K X ρ a = K.h * ball c ρ r * total G.verts a := by
  classical
  unfold push hit
  rw [swap (fun (v : V) (f : V → V) => total G.verts fun u =>
    if f u = v then (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then a (f r) else 0) else 0), ← total_add]
  have e : ∀ f : V → V, (total G.verts fun v => total G.verts fun u =>
      if f u = v then (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then a (f r) else 0) else 0) =
      total G.verts fun u => if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then a (f r) else 0 := fun f => by
    rw [swap (fun (v u : V) => if f u = v then (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then a (f r) else 0) else 0)]
    refine total_congr fun u _ => ?_
    refine Eq.trans (total_congr fun v _ => ?_) (total_ite_eq G.nodup (G.complete (f u)) _)
    by_cases i : v = f u
    · rw [ite_eq_left i, ite_eq_left i.symm]
    · rw [ite_eq_right i, ite_eq_right fun j => i j.symm]
  have one : ∀ f : V → V, ((total G.verts fun v => total G.verts fun u =>
      if f u = v then (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then a (f r) else 0) else 0) +
      total G.verts fun u => if dst c r u ≤ ρ ∧ ∃ i, i ≤ ρ ∧ X (f (K.p u i)) then a (f r) else 0) = ball c ρ r * a (f r) := fun f => by
    rw [e f, ← total_add, ← ball_sum]
    refine total_congr fun u _ => ?_
    by_cases d : dst c r u ≤ ρ
    · by_cases x : ∃ i, i ≤ ρ ∧ X (f (K.p u i))
      · rw [ite_eq_right (fun k => by obtain ⟨i, l, m⟩ := x; exact k.2 i l m), ite_eq_left ⟨d, x⟩, ite_eq_left d, Nat.zero_add]
      · rw [ite_eq_left ⟨d, fun i l m => x ⟨i, l, m⟩⟩, ite_eq_right fun k => x k.2, ite_eq_left d]; omega
    · rw [ite_eq_right fun k => d k.1, ite_eq_right fun k => d k.1, ite_eq_right d]
  rw [total_congr fun f _ => one f, total_scale_left, starts]; ac_rfl

theorem hit_le (X : V → Prop) (ρ : Nat) (a : V → Nat) (s : Nat) (sup : ∀ v, a v ≤ s) :
    hit K X ρ a ≤ (ρ+1) * sites G X * s * (K.h * ball c ρ r) := by
  classical
  have l : hit K X ρ a ≤ total K.S fun f => total G.verts fun u => if dst c r u ≤ ρ then
      s * total (List.range (ρ+1)) (fun i => if X (f (K.p u i)) then 1 else 0) else 0 := by
    unfold hit
    refine total_le_total fun f _ => total_le_total fun u _ => ?_
    by_cases d : dst c r u ≤ ρ
    · by_cases x : ∃ i, i ≤ ρ ∧ X (f (K.p u i))
      · rw [ite_eq_left ⟨d, x⟩, ite_eq_left d]
        obtain ⟨i, l, m⟩ := x
        have : 1 ≤ total (List.range (ρ+1)) (fun i => if X (f (K.p u i)) then 1 else 0) := by
          refine Nat.le_trans (Nat.le_of_eq (total_ite_eq List.nodup_range (List.mem_range.mpr (show i < ρ+1 by omega)) 1).symm)
            (total_le_total fun j _ => ?_)
          by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ite_eq_left m]; exact Nat.le_refl _
          · rw [ite_eq_right e]; exact Nat.zero_le _
        exact Nat.le_trans (sup _) (Nat.le_mul_of_pos_right _ this)
      · rw [ite_eq_right fun k => x k.2]; exact Nat.zero_le _
    · rw [ite_eq_right fun k => d k.1]; exact Nat.zero_le _
  refine Nat.le_trans l (Nat.le_of_eq ?_)
  rw [swap (fun (f : V → V) (u : V) => if dst c r u ≤ ρ then
      s * total (List.range (ρ+1)) (fun i => if X (f (K.p u i)) then 1 else 0) else 0)]
  have e : ∀ u, (total K.S fun f => if dst c r u ≤ ρ then s * total (List.range (ρ+1)) (fun i => if X (f (K.p u i)) then 1 else 0) else 0) =
      if dst c r u ≤ ρ then s * ((ρ+1) * (K.h * sites G X)) else 0 := fun u => by
    by_cases d : dst c r u ≤ ρ
    · simp only [d, ite_true]
      rw [total_scale_left, swap (fun (f : V → V) (i : Nat) => if X (f (K.p u i)) then 1 else 0),
        total_congr fun i _ => hits (G := G) K.bal X (K.p u i), total_const, List.length_range]
    · simp only [d, ite_false]; exact total_zero_of_all_zero fun _ _ => rfl
  rw [total_congr fun u _ => e u, ball_sum]; ac_rfl

theorem hit_or (X Y : V → Prop) (ρ : Nat) (a : V → Nat) : hit K (fun v => X v ∨ Y v) ρ a ≤ hit K X ρ a + hit K Y ρ a := by
  classical
  unfold hit; rw [← total_add]
  refine total_le_total fun f _ => ?_
  rw [← total_add]
  refine total_le_total fun u _ => ?_
  by_cases q : dst c r u ≤ ρ ∧ ∃ i, i ≤ ρ ∧ (X (f (K.p u i)) ∨ Y (f (K.p u i)))
  · rw [ite_eq_left q]
    obtain ⟨d, i, l, m | m⟩ := q
    · rw [ite_eq_left ⟨d, i, l, m⟩]; exact Nat.le_add_right _ _
    · rw [ite_eq_left (c := dst c r u ≤ ρ ∧ ∃ i, i ≤ ρ ∧ Y (f (K.p u i))) ⟨d, i, l, m⟩]; exact Nat.le_add_left _ _
  · rw [ite_eq_right q]; exact Nat.zero_le _

theorem hit_mono (X : V → Prop) (ρ : Nat) {a b : V → Nat} (le : ∀ v, a v ≤ b v) : hit K X ρ a ≤ hit K X ρ b := by
  unfold hit
  refine total_le_total fun f _ => total_le_total fun u _ => ?_
  split
  · exact le _
  · exact Nat.le_refl _

theorem push_mono {X Y : V → Prop} (sub : ∀ v, Y v → X v) (ρ : Nat) {a b : V → Nat} (le : ∀ v, a v ≤ b v) (v : V) :
    push K X ρ a v ≤ push K Y ρ b v := by
  classical
  unfold push
  refine total_le_total fun f _ => total_le_total fun u _ => ?_
  by_cases e : f u = v
  · rw [ite_eq_left e, ite_eq_left e]
    by_cases q : dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i))
    · rw [ite_eq_left q, ite_eq_left (c := dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ Y (f (K.p u i))) ⟨q.1, fun i l y => q.2 i l (sub _ y)⟩]
      exact le _
    · rw [ite_eq_right q]; exact Nat.zero_le _
  · rw [ite_eq_right e, ite_eq_right e]; exact Nat.le_refl _

/-- No vertex receives more than one share per start. -/
theorem push_total (X : V → Prop) (ρ : Nat) (a : V → Nat) (v : V) : push K X ρ a v ≤ K.h * total G.verts a := by
  rw [← starts K a r]; unfold push
  refine total_le_total fun f m => ?_
  obtain ⟨e, rfl⟩ := K.aut f m
  refine Nat.le_trans (total_le_total (g := fun u => if u = e.invFun v then a (e.toFun r) else 0) fun u _ => ?_)
    (Nat.le_of_eq (total_ite_eq G.nodup (G.complete _) _))
  by_cases i : e.toFun u = v
  · rw [ite_eq_left i, ite_eq_left (show u = e.invFun v by rw [← i, e.left_inv])]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · rw [ite_eq_right i]; exact Nat.zero_le _

theorem push_sup (X : V → Prop) (ρ : Nat) (a : V → Nat) (s : Nat) (sup : ∀ v, a v ≤ s) (v : V) :
    push K X ρ a v ≤ K.h * ball c ρ r * s := by
  unfold push
  refine Nat.le_trans (total_le_total (g := fun f => total G.verts fun u => (if f u = v then 1 else 0) * if dst c r u ≤ ρ then s else 0)
    fun f _ => total_le_total fun u _ => ?_) (Nat.le_of_eq ?_)
  · by_cases e : f u = v
    · rw [ite_eq_left e, ite_eq_left e, Nat.one_mul]
      by_cases d : dst c r u ≤ ρ
      · rw [ite_eq_left d]; split
        · exact sup _
        · exact Nat.zero_le _
      · rw [ite_eq_right d, ite_eq_right fun k => d k.1]; exact Nat.le_refl _
    · rw [ite_eq_right e]; exact Nat.zero_le _
  · rw [swap (fun (f : V → V) (u : V) => (if f u = v then 1 else 0) * if dst c r u ≤ ρ then s else 0)]
    rw [total_congr fun u _ => (scale_right K.S _ fun f => if f u = v then 1 else 0).trans (by rw [K.bal]), total_scale_left, ball_sum]
    ac_rfl

/-- Where weight can come from. -/
theorem push_from {X : V → Prop} {ρ : Nat} {a : V → Nat} {v : V} (n0 : push K X ρ a v ≠ 0) :
    ∃ w n, a w ≠ 0 ∧ ¬ X w ∧ n ≤ ρ ∧ Go G (fun x => ¬ X x) w v n := by
  classical
  apply Classical.byContradiction; intro no
  apply n0
  unfold push
  refine total_zero_of_all_zero fun f m => total_zero_of_all_zero fun u _ => ?_
  obtain ⟨e, rfl⟩ := K.aut f m
  by_cases i : e.toFun u = v
  · rw [ite_eq_left i]
    by_cases q : dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (e.toFun (K.p u i))
    · rw [ite_eq_left q]
      apply Classical.byContradiction; intro z
      obtain ⟨n, l, w⟩ := along (G := G) (A := fun v => ¬ X v) (q := fun i => e.toFun (K.p u i))
        (fun i => (K.move u i).imp (congrArg e.toFun) e.map_adj) ρ q.2
      have f0 := q.2 0 (Nat.zero_le _)
      simp only [K.start u, K.stop u ρ q.1, i] at w f0
      exact no ⟨_, n, z, f0, l, w⟩
    · rw [ite_eq_right q]
  · rw [ite_eq_right i]

theorem push_sum (X : V → Prop) (ρ : Nat) (g : V → Nat) (A : V → V → Nat) (v : V) :
    push K X ρ (fun x => total G.verts fun w => g w * A w x) v = total G.verts fun w => g w * push K X ρ (A w) v := by
  classical
  unfold push
  have e : ∀ w, (g w * total K.S fun f => total G.verts fun u => if f u = v then
      (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then A w (f r) else 0) else 0) =
      total K.S fun f => total G.verts fun u => g w * if f u = v then
      (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then A w (f r) else 0) else 0 := fun w => by
    rw [← total_scale_left]; exact total_congr fun f _ => (total_scale_left _ _ _).symm
  rw [total_congr fun w _ => e w, swap (fun (w : V) (f : V → V) => total G.verts fun u => g w * if f u = v then
      (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then A w (f r) else 0) else 0)]
  refine total_congr fun f _ => ?_
  rw [swap (fun (w u : V) => g w * if f u = v then
      (if dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i)) then A w (f r) else 0) else 0)]
  refine total_congr fun u _ => ?_
  by_cases i : f u = v
  · by_cases q : dst c r u ≤ ρ ∧ ∀ i, i ≤ ρ → ¬ X (f (K.p u i))
    · simp only [ite_eq_left i, ite_eq_left q]
    · simp only [ite_eq_left i, ite_eq_right q, Nat.mul_zero]; exact (total_zero_of_all_zero fun _ _ => rfl).symm
  · simp only [ite_eq_right i, Nat.mul_zero]; exact (total_zero_of_all_zero fun _ _ => rfl).symm

/-- Rounds `1, …, m`; round `j` has length `2^j * i`. -/
noncomputable def run (X : V → Prop) (i : Nat) (a : V → Nat) : Nat → V → Nat
  | 0 => a
  | m+1 => push K X (2 ^ (m+1) * i) (run X i a m)

/-- The weight if nothing is blocked, from a start of weight one per vertex of a ball. -/
noncomputable def full (i : Nat) : Nat → Nat
  | 0 => ball c i r
  | m+1 => K.h * ball c (2 ^ (m+1) * i) r * full i m

/-- One unit on every vertex within `i` of `w`. -/
noncomputable def disk (c : Connected G) (i : Nat) (w v : V) : Nat := if dst c w v ≤ i then 1 else 0

/-- Reached by a free route of length at most `ℓ` from within `i`. -/
def Fr (c : Connected G) (X : V → Prop) (i ℓ : Nat) (w v : V) : Prop :=
  ∃ u n, dst c w u ≤ i ∧ ¬ X u ∧ n ≤ ℓ ∧ Go G (fun x => ¬ X x) u v n

theorem run_sum (X : V → Prop) (i : Nat) (g : V → Nat) (A : V → V → Nat) : ∀ m v,
    run K X i (fun x => total G.verts fun w => g w * A w x) m v = total G.verts fun w => g w * run K X i (A w) m v
  | 0, _ => rfl
  | m+1, v => by
    have ih : run K X i (fun x => total G.verts fun w => g w * A w x) m = fun v => total G.verts fun w => g w * run K X i (A w) m v :=
      funext (run_sum X i g A m)
    unfold run; rw [ih]; exact push_sum K X _ g _ v

theorem run_mono {X Y : V → Prop} (sub : ∀ v, Y v → X v) (i : Nat) (a : V → Nat) : ∀ m v, run K X i a m v ≤ run K Y i a m v
  | 0, _ => Nat.le_refl _
  | m+1, v => push_mono K sub _ (run_mono sub i a m) v

theorem disk_total (tr : TransitiveAt G r) (i : Nat) (w : V) : total G.verts (disk c i w) = ball c i r := by
  rw [← ball_same c tr i w]; unfold ball sites disk; exact total_congr fun _ _ => by split <;> rfl

theorem run_total (tr : TransitiveAt G r) (X : V → Prop) (i : Nat) (w : V) : ∀ m, total G.verts (run K X i (disk c i w) m) ≤ full K i m
  | 0 => Nat.le_of_eq (disk_total tr i w)
  | m+1 => by
    have a := split_sum K X (2 ^ (m+1) * i) (run K X i (disk c i w) m)
    have b := Nat.mul_le_mul_left (K.h * ball c (2 ^ (m+1) * i) r) (run_total tr X i w m)
    show total G.verts (push K X (2 ^ (m+1) * i) (run K X i (disk c i w) m)) ≤ K.h * ball c (2 ^ (m+1) * i) r * full K i m
    omega

/-- One start is spread evenly: after round `m` its weight on any vertex is at most a `1/ball` share. -/
theorem run_flat (tr : TransitiveAt G r) (X : V → Prop) (i : Nat) (w : V) (m : Nat) (v : V) :
    ball c (2 ^ m * i) r * run K X i (disk c i w) m v ≤ full K i m := by
  cases m with
  | zero =>
    have : run K X i (disk c i w) 0 v ≤ 1 := by show disk c i w v ≤ 1; unfold disk; split <;> omega
    rw [Nat.pow_zero, Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ this) (Nat.le_of_eq (Nat.mul_one _))
  | succ m =>
    have a := Nat.le_trans (push_total K X (2 ^ (m+1) * i) (run K X i (disk c i w) m) v) (Nat.mul_le_mul_left _ (run_total K tr X i w m))
    refine Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_of_eq ?_)
    show _ = K.h * ball c (2 ^ (m+1) * i) r * full K i m
    ac_rfl

theorem run_from (X : V → Prop) (i : Nat) (w : V) : ∀ m v, run K X i (disk c i w) m v ≠ 0 →
    (m = 0 ∧ dst c w v ≤ i) ∨ ∃ u n, dst c w u ≤ i ∧ ¬ X u ∧ n + 2 * i ≤ 2 ^ (m+1) * i ∧ Go G (fun x => ¬ X x) u v n
  | 0, v, n => .inl ⟨rfl, by
      apply Classical.byContradiction; intro k; exact n (by show disk c i w v = 0; unfold disk; rw [ite_eq_right k])⟩
  | m+1, v, n => by
    right
    obtain ⟨x, k, ax, fx, kl, q⟩ := push_from K (show push K X (2 ^ (m+1) * i) (run K X i (disk c i w) m) v ≠ 0 from n)
    have e : 2 ^ (m+1+1) * i = 2 * (2 ^ (m+1) * i) := by rw [Nat.pow_succ (n := 2) (m := m+1)]; ac_rfl
    have o : 2 * i ≤ 2 ^ (m+1) * i := Nat.mul_le_mul_right _ (by rw [Nat.pow_succ]; have : 1 ≤ 2 ^ m := Nat.pow_pos (by decide); omega)
    rcases run_from X i w m x ax with ⟨_, d⟩ | ⟨u, n', d, fu, l, q'⟩
    · exact ⟨x, k, d, fx, by omega, q⟩
    · exact ⟨u, n' + k, d, fu, by omega, q'.trans q⟩

/-- **The convergent sum.** If in every round the blocked positions carry a small enough share, at least `15/16` of the
weight survives. -/
theorem survive (tr : TransitiveAt G r) (X : V → Prop) (i M : Nat) (g : V → Nat) (s : Nat → Nat)
    (sup : ∀ m, m < M → ∀ v, run K X i (fun x => total G.verts fun w => g w * disk c i w x) m v ≤ s m)
    (loss : ∀ m, m < M → 16 * 2 ^ (m+1) * ((2 ^ (m+1) * i + 1) * sites G X * s m) ≤ total G.verts g * full K i m) :
    15 * (total G.verts g * full K i M) ≤
      16 * total G.verts (run K X i (fun x => total G.verts fun w => g w * disk c i w x) M) := by
  obtain ⟨a, ha⟩ : ∃ a, a = fun x => total G.verts fun w => g w * disk c i w x := ⟨_, rfl⟩
  rw [← ha] at sup ⊢
  have start : total G.verts a = total G.verts g * full K i 0 := by
    rw [ha, swap (fun (x w : V) => g w * disk c i w x), ← scale_right]
    refine total_congr fun w _ => ?_
    rw [total_scale_left, disk_total tr]; rfl
  have go : ∀ m, m ≤ M → (15 * 2 ^ m + 1) * (total G.verts g * full K i m) ≤ 16 * 2 ^ m * total G.verts (run K X i a m) := by
    intro m
    induction m with
    | zero => intro _; show (15 * 2 ^ 0 + 1) * (total G.verts g * full K i 0) ≤ 16 * 2 ^ 0 * total G.verts a; rw [start]; simp
    | succ m ih =>
      intro l
      have ih := ih (by omega)
      have L := loss m (by omega)
      obtain ⟨N, hN⟩ : ∃ N, N = K.h * ball c (2 ^ (m+1) * i) r := ⟨_, rfl⟩
      have sp := split_sum K X (2 ^ (m+1) * i) (run K X i a m)
      have hl := hit_le K X (2 ^ (m+1) * i) _ (s m) (sup m (by omega))
      rw [← hN] at sp hl
      have f : full K i (m+1) = N * full K i m := by rw [hN]; rfl
      show (15 * 2 ^ (m+1) + 1) * (total G.verts g * full K i (m+1)) ≤ 16 * 2 ^ (m+1) * total G.verts (push K X (2 ^ (m+1) * i) (run K X i a m))
      obtain ⟨T, hT⟩ : ∃ T, T = total G.verts (run K X i a m) := ⟨_, rfl⟩
      obtain ⟨T1, hT1⟩ : ∃ T1, T1 = total G.verts (push K X (2 ^ (m+1) * i) (run K X i a m)) := ⟨_, rfl⟩
      obtain ⟨H, hH⟩ : ∃ H, H = hit K X (2 ^ (m+1) * i) (run K X i a m) := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = total G.verts g * full K i m := ⟨_, rfl⟩
      rw [← hT, ← hQ] at ih
      rw [← hT, ← hT1, ← hH] at sp
      rw [← hH] at hl
      rw [← hQ] at L
      rw [f, ← hT1, show total G.verts g * (N * full K i m) = N * Q by rw [hQ]; ac_rfl]
      obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ m := ⟨_, rfl⟩
      rw [Nat.pow_succ, ← hP] at L ⊢
      rw [← hP] at ih
      have b1 : 16 * (P * 2) * H ≤ N * Q := by
        refine Nat.le_trans (Nat.mul_le_mul_left _ hl) ?_
        rw [← Nat.mul_assoc, Nat.mul_comm N]
        rw [Nat.pow_succ, ← hP] at *
        exact Nat.mul_le_mul_right N L
      have b2 := Nat.mul_le_mul_left (2 * N) ih
      have b3 : 2 * N * (16 * P * T) = 16 * (P * 2) * T1 + 16 * (P * 2) * H := by
        rw [← Nat.mul_add, sp]; ac_rfl
      have b4 : 2 * N * ((15 * P + 1) * Q) = (15 * (P * 2) + 1) * (N * Q) + N * Q := by
        have : 2 * N * ((15 * P + 1) * Q) = (2 * (15 * P + 1)) * (N * Q) := by ac_rfl
        rw [this, show 2 * (15 * P + 1) = (15 * (P * 2) + 1) + 1 by omega, Nat.add_mul _ 1, Nat.one_mul]
      omega
  have e := go M (Nat.le_refl _)
  have p : 0 < 2 ^ M := Nat.pow_pos (by decide)
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans ?_ (Nat.le_trans e (Nat.le_of_eq ?_))) p
  · rw [← Nat.mul_assoc, Nat.mul_comm _ 15]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · ac_rfl

/-- **Few extra obstacles.** Adding `F` costs one start at most `1/16` of its weight. -/
theorem leak (tr : TransitiveAt G r) (X F : V → Prop) (i M : Nat) (t : V)
    (loss : ∀ m, m < M → 16 * 2 ^ (m+1) * ((2 ^ (m+1) * i + 1) * sites G F) ≤ ball c (2 ^ m * i) r) :
    16 * total G.verts (run K X i (disk c i t) M) ≤
      16 * total G.verts (run K (fun v => X v ∨ F v) i (disk c i t) M) + full K i M := by
  have go : ∀ m, m ≤ M → 16 * 2 ^ m * total G.verts (run K X i (disk c i t) m) + full K i m ≤
      16 * 2 ^ m * total G.verts (run K (fun v => X v ∨ F v) i (disk c i t) m) + 2 ^ m * full K i m := by
    intro m
    induction m with
    | zero => intro _; show 16 * 2 ^ 0 * total G.verts (disk c i t) + _ ≤ 16 * 2 ^ 0 * total G.verts (disk c i t) + _; simp
    | succ m ih =>
      intro l
      have ih := ih (by omega)
      have L := loss m (by omega)
      obtain ⟨N, hN⟩ : ∃ N, N = K.h * ball c (2 ^ (m+1) * i) r := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a = run K X i (disk c i t) m := ⟨_, rfl⟩
      obtain ⟨a', ha'⟩ : ∃ a', a' = run K (fun v => X v ∨ F v) i (disk c i t) m := ⟨_, rfl⟩
      have sp := split_sum K X (2 ^ (m+1) * i) a
      have sp' := split_sum K (fun v => X v ∨ F v) (2 ^ (m+1) * i) a'
      have or := hit_or K X F (2 ^ (m+1) * i) a'
      have mono := hit_mono K X (2 ^ (m+1) * i) (a := a') (b := a) (by rw [ha, ha']; exact run_mono K (fun _ => .inl) i _ m)
      rw [← hN] at sp sp'
      have b0 : 0 < ball c (2 ^ m * i) r := by
        refine Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_of_eq (sites_eq (G := G) r).symm) (sites_mono fun u e => ?_))
        subst e; exact Nat.le_trans ((Prepub.Demand.metric c u u).2 0 (.refl u)) (Nat.zero_le _)
      have b1 : 16 * 2 ^ (m+1) * hit K F (2 ^ (m+1) * i) a' ≤ N * full K i m := by
        have hl := hit_le K F (2 ^ (m+1) * i) a' (full K i m / ball c (2 ^ m * i) r) fun v => by
          rw [Nat.le_div_iff_mul_le b0, Nat.mul_comm, ha']; exact run_flat K tr _ i t m v
        rw [← hN] at hl
        have d := Nat.div_mul_le_self (full K i m) (ball c (2 ^ m * i) r)
        have := Nat.mul_le_mul_right (full K i m / ball c (2 ^ m * i) r) L
        refine Nat.le_trans (Nat.mul_le_mul_left _ hl) ?_
        rw [← Nat.mul_assoc, Nat.mul_comm N]
        refine Nat.mul_le_mul_right N (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) d)))
        ac_rfl
      show 16 * 2 ^ (m+1) * total G.verts (push K X (2 ^ (m+1) * i) (run K X i (disk c i t) m)) + K.h * ball c (2 ^ (m+1) * i) r * full K i m ≤
        16 * 2 ^ (m+1) * total G.verts (push K (fun v => X v ∨ F v) (2 ^ (m+1) * i) (run K (fun v => X v ∨ F v) i (disk c i t) m)) +
          2 ^ (m+1) * (K.h * ball c (2 ^ (m+1) * i) r * full K i m)
      rw [← ha, ← ha', ← hN]
      rw [← ha, ← ha'] at ih
      obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (m+1) * i := ⟨_, rfl⟩
      obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ m := ⟨_, rfl⟩
      rw [← hW] at sp sp' or mono b1 ⊢
      rw [Nat.pow_succ, ← hP] at b1 ⊢
      rw [← hP] at ih
      have b2 := Nat.mul_le_mul_left (2 * N) ih
      have b3 : 2 * N * (16 * P * total G.verts a + full K i m) =
          16 * (P * 2) * total G.verts (push K X W a) + 16 * (P * 2) * hit K X W a + 2 * (N * full K i m) := by
        rw [Nat.mul_add, ← Nat.mul_add (16 * (P * 2)), sp]; congr 1 <;> ac_rfl
      have b4 : 2 * N * (16 * P * total G.verts a' + P * full K i m) =
          16 * (P * 2) * total G.verts (push K (fun v => X v ∨ F v) W a') + 16 * (P * 2) * hit K (fun v => X v ∨ F v) W a' +
            P * 2 * (N * full K i m) := by
        rw [Nat.mul_add, ← Nat.mul_add (16 * (P * 2)), sp']; congr 1 <;> ac_rfl
      have b5 := Nat.mul_le_mul_left (16 * (P * 2)) (Nat.le_trans or (Nat.add_le_add_right mono _))
      rw [Nat.mul_add] at b5
      omega
  have e := go M (Nat.le_refl _)
  have p : 0 < 2 ^ M := Nat.pow_pos (by decide)
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans ?_ (Nat.le_trans e (Nat.le_of_eq ?_))) p
  · rw [show 2 ^ M * (16 * total G.verts (run K X i (disk c i t) M)) = 16 * 2 ^ M * total G.verts (run K X i (disk c i t) M) by ac_rfl]
    exact Nat.le_add_right _ _
  · rw [Nat.mul_add]; congr 1; ac_rfl

/-- After the last round the surviving share of weight is a share of the vertices. -/
theorem reached (tr : TransitiveAt G r) (X : V → Prop) (i M a : Nat) (w : V) (le : ∀ x y, dst c x y ≤ 2 ^ (M+1) * i)
    (big : a * full K i (M+1) ≤ 16 * total G.verts (run K X i (disk c i w) (M+1))) :
    a * G.order ≤ 16 * sites G fun v => ∃ u n, dst c w u ≤ i ∧ ¬ X u ∧ Go G (fun x => ¬ X x) u v n := by
  have b : ball c (2 ^ (M+1) * i) r = G.order := by
    unfold ball sites; rw [← Seven.total_one (G := G)]
    exact total_congr fun v _ => by rw [ite_eq_left (le r v)]
  have fp : ∀ m, 0 < full K i m := by
    have b0 : ∀ k, 0 < ball c k r := fun k => by
      refine Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_of_eq (sites_eq (G := G) r).symm) (sites_mono fun u e => ?_))
      subst e; exact Nat.le_trans ((Prepub.Demand.metric c u u).2 0 (.refl u)) (Nat.zero_le _)
    intro m
    induction m with
    | zero => exact b0 _
    | succ m ih => exact Nat.mul_pos (Nat.mul_pos K.h0 (b0 _)) ih
  have t : total G.verts (run K X i (disk c i w) (M+1)) * G.order ≤
      (sites G fun v => ∃ u n, dst c w u ≤ i ∧ ¬ X u ∧ Go G (fun x => ¬ X x) u v n) * full K i (M+1) := by
    unfold sites; rw [← scale_right, ← scale_right]
    refine total_le_total fun v _ => ?_
    by_cases z : run K X i (disk c i w) (M+1) v = 0
    · rw [z, Nat.zero_mul]; exact Nat.zero_le _
    · rcases run_from K X i w (M+1) v z with ⟨k, _⟩ | ⟨u, n, d, f, _, q⟩
      · omega
      · rw [ite_eq_left ⟨u, n, d, f, q⟩, Nat.one_mul, ← b, Nat.mul_comm]; exact run_flat K tr X i w (M+1) v
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_left 16 t) (Nat.le_of_eq ?_))) (fp (M+1))
  · have := Nat.mul_le_mul_right G.order big
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_)) <;> ac_rfl
  · ac_rfl
end Ride
#print axioms Ride.survive
#print axioms Ride.leak
#print axioms Ride.reached
