import Cheap
/- Averaged routes that start anywhere in a ball of radius `j`, not only next to a vertex. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow
namespace Pile
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {S : List (V → V)} {h : Nat} {p : V → Nat → V}

/-- Blocked routes over all starts within `j` of `a`. -/
noncomputable def blk (c : Connected G) (S : List (V → V)) (r : V) (p : V → Nat → V) (D j : Nat) (X : V → Prop) (a : V) : Nat :=
  total S fun f => if dst c a (f r) ≤ j then sites G (Hit p D X f) else 0

theorem loadJ (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (c : Connected G) (j : Nat) (X : V → Prop)
    (g : V → Nat) (M : Nat) (top : ∀ v, (total G.verts fun a => if dst c a v ≤ j then g a else 0) ≤ M) :
    (total G.verts fun a => g a * blk c S r p D j X a) ≤ M * ((D+1) * (G.order * (h * sites G X))) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left M (volume (G := G) (p := p) (D := D) bal X))
  rw [← total_scale_left]
  have e : (total G.verts fun a => g a * blk c S r p D j X a) =
      total S fun f => (total G.verts fun a => if dst c a (f r) ≤ j then g a else 0) * sites G (Hit p D X f) := by
    have w := swap (fun (a : V) (f : V → V) => (if dst c a (f r) ≤ j then g a else 0) * sites G (Hit p D X f)) S G.verts
    refine Eq.trans (total_congr fun a _ => ?_) (w.trans (total_congr fun f _ => scale_right _ _ _))
    unfold blk; rw [← total_scale_left]
    refine total_congr fun f _ => ?_
    by_cases k : dst c a (f r) ≤ j <;> simp [k]
  rw [e]
  exact total_le_total fun f _ => Nat.mul_le_mul_right _ (top (f r))

theorem smallJ (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (c : Connected G) (j : Nat) (X : V → Prop)
    (a : V) : blk c S r p D j X a ≤ (D+1) * (G.order * (h * sites G X)) := by
  have l := loadJ (r := r) (p := p) (D := D) bal c j X (fun x => if x = a then 1 else 0) 1 (fun v => by
    refine Nat.le_trans (total_le_total (g := fun x => if x = a then 1 else 0) fun x _ => ?_)
      (Nat.le_of_eq (total_ite_eq G.nodup (G.complete a) 1))
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _)
  rw [Nat.one_mul] at l
  refine Nat.le_trans (Nat.le_of_eq ?_) l
  refine ((total_congr fun x _ => ?_).trans (total_ite_eq G.nodup (G.complete a) (blk c S r p D j X a))).symm
  by_cases k : x = a
  · subst k; simp
  · simp [k]

theorem blk_or (c : Connected G) (j : Nat) (X Y : V → Prop) (a : V) :
    blk c S r p D j (fun v => X v ∨ Y v) a ≤ blk c S r p D j X a + blk c S r p D j Y a := by
  unfold blk; rw [← total_add]
  refine total_le_total fun f _ => ?_
  split
  · refine Nat.le_trans (sites_mono (q := fun u => Hit p D X f u ∨ Hit p D Y f u) ?_) (sites_or _ _)
    rintro u ⟨i, l, x | y⟩
    · exact .inl ⟨i, l, x⟩
    · exact .inr ⟨i, l, y⟩
  · exact Nat.le_refl _

/-- Vertices with no short free route from the ball around `a`. -/
def FarJ (c : Connected G) (D j : Nat) (X : V → Prop) (a e : V) : Prop :=
  ¬ ∃ u n, dst c a u ≤ j ∧ ¬ X u ∧ n ≤ D ∧ Go G (fun v => ¬ X v) u e n

theorem far_few (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h)
    (aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f)
    (rt : ∀ u, p u 0 = r ∧ p u D = u ∧ ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1)))
    (c : Connected G) (tr : TransitiveAt G r) (j : Nat) (X : V → Prop) (a : V) :
    sites G (FarJ c D j X a) * (h * ball c j r) ≤ blk c S r p D j X a := by
  rw [← ball_same c tr j a]; unfold ball
  rw [← hits (G := G) bal (fun v => dst c a v ≤ j) r, ← total_scale_left]
  unfold blk
  refine total_le_total fun f m => ?_
  by_cases k : dst c a (f r) ≤ j
  · rw [ite_eq_left k, ite_eq_left k, Nat.mul_one]
    obtain ⟨e, rfl⟩ := aut f m
    rw [← TenAtoms.pre_sites e (FarJ c D j X a)]
    refine sites_mono fun u far => ?_
    apply Classical.byContradiction; intro no
    apply far
    have free : ∀ i, i ≤ D → ¬ X (e.toFun (p u i)) := fun i l x => no ⟨i, l, x⟩
    obtain ⟨n, l, w⟩ := along (G := G) (A := fun v => ¬ X v) (q := fun i => e.toFun (p u i))
      (fun i => ((rt u).2.2 i).imp (congrArg e.toFun) e.map_adj) D free
    rw [(rt u).2.1] at w
    have f0 := free 0 (Nat.zero_le _)
    exact ⟨e.toFun (p u 0), n, by rw [(rt u).1]; exact k, f0, l, w⟩
  · rw [ite_eq_right k, ite_eq_right k]; exact Nat.le_refl _

/-- Two balls with few blocked routes are joined by a short free route. -/
theorem meetJ (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (h0 : 0 < h)
    (aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f)
    (rt : ∀ u, p u 0 = r ∧ p u D = u ∧ ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1)))
    (c : Connected G) (tr : TransitiveAt G r) {i l : Nat} {X : V → Prop} {w t : V}
    (fw : 4 * blk c S r p D i X w ≤ G.order * (h * ball c i r)) (ft : 4 * blk c S r p D l X t ≤ G.order * (h * ball c l r)) :
    ∃ u v n, dst c w u ≤ i ∧ dst c t v ≤ l ∧ ¬ X u ∧ ¬ X v ∧ n ≤ 2 * D ∧ Go G (fun x => ¬ X x) u v n := by
  have n0 : 0 < G.order := order_pos G r
  have bp : ∀ j, 0 < h * ball c j r := fun j => Nat.mul_pos h0 (by
    refine Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_of_eq (sites_eq (G := G) r).symm) (sites_mono fun u e => ?_))
    subst e; exact Nat.le_trans ((Prepub.Demand.metric c u u).2 0 (.refl u)) (Nat.zero_le _))
  have quarter : ∀ {j a}, 4 * blk c S r p D j X a ≤ G.order * (h * ball c j r) → 4 * sites G (FarJ c D j X a) ≤ G.order := by
    intro j a q
    have := Nat.le_trans (Nat.mul_le_mul_left 4 (far_few bal aut rt c tr j X a)) q
    rw [← Nat.mul_assoc] at this
    exact Nat.le_of_mul_le_mul_right this (bp j)
  have a := quarter fw; have b := quarter ft
  obtain ⟨e, x, y⟩ : ∃ e, ¬ FarJ c D i X w e ∧ ¬ FarJ c D l X t e := by
    apply Classical.byContradiction; intro no
    have all : G.order ≤ sites G (FarJ c D i X w) + sites G (FarJ c D l X t) := by
      refine Nat.le_trans ?_ (sites_or _ _)
      rw [← Seven.total_one (G := G)]
      refine Nat.le_trans (total_le_total fun v _ => ?_) (Nat.le_refl (sites G fun v => FarJ c D i X w v ∨ FarJ c D l X t v))
      by_cases k : FarJ c D i X w v ∨ FarJ c D l X t v
      · rw [ite_eq_left k]; exact Nat.le_refl _
      · exact (no ⟨v, fun i => k (.inl i), fun i => k (.inr i)⟩).elim
    omega
  obtain ⟨u, m, u1, u2, ml, mw⟩ := Classical.not_not.mp x
  obtain ⟨v, k, v1, v2, kl, kw⟩ := Classical.not_not.mp y
  exact ⟨u, v, m + k, u1, v1, u2, v2, by omega, mw.trans (kw.back.mono fun x i => i.elim id fun e => e ▸ v2)⟩

/-- Sites strictly closer than `i`. -/
noncomputable def low (c : Connected G) (i : Nat) (v : V) : Nat := sites G fun u => dst c v u < i

theorem low_same (c : Connected G) (tr : TransitiveAt G r) (i : Nat) (v : V) : low c i v = low c i r := by
  have := same c tr (fun x => if x < i then 1 else 0) v
  unfold low sites
  refine Eq.trans (total_congr fun u _ => ?_) (this.trans (total_congr fun u _ => ?_)) <;> split <;> rfl

/-- **A clear centre nearby.** Within `k` of `x` some `t` has few blocked routes at scale `l` and no `Z` closer than `i`. -/
theorem pick (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (h0 : 0 < h) (c : Connected G)
    (tr : TransitiveAt G r) {k l i : Nat} (Z : V → Prop)
    (big : sites G Z * (8 * (D+1) + low c i r) < ball c k r) (x : V) :
    ∃ t, dst c x t ≤ k ∧ 8 * blk c S r p D l Z t ≤ G.order * (h * ball c l r) ∧ ∀ v, dst c t v < i → ¬ Z v := by
  classical
  apply Classical.byContradiction; intro no
  obtain ⟨N, hN⟩ : ∃ N, N = G.order * (h * ball c l r) := ⟨_, rfl⟩
  have b0 : 0 < ball c l r := by
    refine Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_of_eq (sites_eq (G := G) r).symm) (sites_mono fun u e => ?_))
    subst e; exact Nat.le_trans ((Prepub.Demand.metric c u u).2 0 (.refl u)) (Nat.zero_le _)
  have N0 : 0 < N := by rw [hN]; exact Nat.mul_pos (order_pos G r) (Nat.mul_pos h0 b0)
  let cnt := fun t => sites G fun v => dst c t v < i ∧ Z v
  let g := fun t => if dst c x t ≤ k then 1 else 0
  have each : ∀ t, g t * N ≤ 8 * (g t * blk c S r p D l Z t) + N * cnt t := fun t => by
    by_cases d : dst c x t ≤ k
    · simp only [g, d, ite_true, Nat.one_mul]
      by_cases q : 8 * blk c S r p D l Z t ≤ N
      · have : 1 ≤ cnt t := by
          obtain ⟨v, a, b⟩ : ∃ v, dst c t v < i ∧ Z v := Classical.byContradiction fun m =>
            no ⟨t, d, by rw [← hN]; exact q, fun v a b => m ⟨v, a, b⟩⟩
          refine Nat.le_trans (Nat.le_of_eq (sites_eq (G := G) v).symm) (sites_mono fun u e => ?_)
          subst e; exact ⟨a, b⟩
        have := Nat.mul_le_mul_left N this
        omega
      · omega
    · simp only [g, d, ite_false, Nat.zero_mul]; exact Nat.zero_le _
  have s1 : (total G.verts fun t => g t * N) = ball c k r * N := by
    rw [scale_right, ← ball_same c tr k x]; congr 1
    unfold ball sites; exact total_congr fun _ _ => by simp only [g]; split <;> rfl
  have s2 : (total G.verts fun t => g t * blk c S r p D l Z t) ≤ ball c l r * ((D+1) * (G.order * (h * sites G Z))) := by
    refine loadJ bal c l Z g _ fun v => ?_
    rw [← ball_same c tr l v]; unfold ball sites
    refine total_le_total fun a _ => ?_
    by_cases d : dst c a v ≤ l
    · rw [ite_eq_left d, ite_eq_left (show dst c v a ≤ l by rw [dst_symm]; exact d)]; simp only [g]; split <;> omega
    · rw [ite_eq_right d]; exact Nat.zero_le _
  have s3 : (total G.verts fun t => cnt t) = sites G Z * low c i r := by
    have e : ∀ t, cnt t = total G.verts fun v => (if dst c v t < i then 1 else 0) * (if Z v then 1 else 0) := fun t => by
      simp only [cnt]; unfold sites
      refine total_congr fun v _ => ?_
      rw [dst_symm c v t]
      by_cases a : dst c t v < i <;> by_cases b : Z v <;> simp [a, b]
    rw [total_congr fun t _ => e t, swap (fun (t v : V) => (if dst c v t < i then 1 else 0) * (if Z v then 1 else 0))]
    have : ∀ v, (total G.verts fun t => (if dst c v t < i then 1 else 0) * (if Z v then 1 else 0)) =
        (if Z v then 1 else 0) * low c i r := fun v => by
      rw [scale_right, Nat.mul_comm]; congr 1; rw [← low_same c tr i v]
      unfold low sites; exact total_congr fun _ _ => by split <;> rfl
    rw [total_congr fun v _ => this v, scale_right]; congr 1
  have tot := total_le_total (xs := G.verts) fun t _ => each t
  rw [total_add, total_scale_left, total_scale_left, s1, s3] at tot
  have e1 : 8 * (ball c l r * ((D+1) * (G.order * (h * sites G Z)))) = sites G Z * (8 * (D+1)) * N := by rw [hN]; ac_rfl
  have e2 : N * (sites G Z * low c i r) = sites G Z * low c i r * N := Nat.mul_comm _ _
  have : ball c k r * N ≤ sites G Z * (8 * (D+1) + low c i r) * N := by
    rw [Nat.mul_add, Nat.add_mul, ← e1, ← e2]; omega
  have := Nat.le_of_mul_le_mul_right this N0
  omega
end Pile
#print axioms Pile.meetJ
#print axioms Pile.pick
