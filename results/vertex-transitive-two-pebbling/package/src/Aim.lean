import Heap
import Flow
/- A clear target near the root, and the link between tokens and target that no small cut can break. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Chain Sym Carry Orbit Law Grow Pile Ride Heap
namespace Aim
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem pw {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
theorem lin (n : Nat) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

/-- One round costs at most `2^(3ρ+4)` per obstacle. -/
theorem round {m i : Nat} (i1 : 1 ≤ i) (s : Nat) :
    16 * 2 ^ (m+1) * ((2 ^ (m+1) * i + 1) * s) ≤ 2 ^ (3 * (2 ^ m * i) + 4) * s := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 ^ m * i := ⟨_, rfl⟩
  have a : 2 ^ m ≤ ρ := by rw [hρ]; exact Nat.le_mul_of_pos_right _ i1
  have b : m + 1 ≤ ρ := Nat.le_trans (lin m) a
  have d : 2 ^ (m+1) * i + 1 ≤ 2 ^ (2 * ρ) := by
    have e : 2 ^ (m+1) * i = 2 * ρ := by rw [Nat.pow_succ, hρ]; ac_rfl
    rw [e]; exact lin _
  rw [← hρ, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right s (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (pw b)) d) (Nat.le_of_eq ?_))
  rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

/-- Enough rounds to cross the graph, all of them short. -/
theorem rounds {i D : Nat} (i1 : 1 ≤ i) (iD : i ≤ D) : ∃ M, D ≤ 2 ^ (M+1) * i ∧ ∀ m, m < M + 1 → 2 ^ m * i ≤ D := by
  obtain ⟨M, a, low⟩ := nat_least (fun M => D ≤ 2 ^ (M+1) * i) ⟨D, Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (lin D) (pw (Nat.le_succ D)))) (Nat.le_mul_of_pos_right _ i1)⟩
  refine ⟨M, a, fun m l => ?_⟩
  cases M with
  | zero => rw [show m = 0 by omega, Nat.pow_zero, Nat.one_mul]; exact iD
  | succ M =>
    have := Nat.lt_of_not_le (low M (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_right i (pw (show m ≤ M+1 by omega))) (Nat.le_of_lt this)

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {c : Connected G} (K : Kit c r)

theorem ball_pos (k : Nat) : 0 < ball c k r := by
  refine Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_of_eq (sites_eq (G := G) r).symm) (sites_mono fun u e => ?_))
  subst e; exact Nat.le_trans ((Prepub.Demand.metric c u u).2 0 (.refl u)) (Nat.zero_le _)

theorem ball_mono {a b : Nat} (h : a ≤ b) : ball c a r ≤ ball c b r := sites_mono fun _ l => Nat.le_trans l h

theorem full_pos (i : Nat) : ∀ m, 0 < full K i m
  | 0 => ball_pos _
  | m+1 => Nat.mul_pos (Nat.mul_pos K.h0 (ball_pos _)) (full_pos i m)

theorem run_cap (X : V → Prop) (i : Nat) (a : V → Nat) (h : ∀ v, a v ≤ ball c i r) : ∀ m v, run K X i a m v ≤ full K i m
  | 0, v => h v
  | m+1, v => push_sup K X _ _ _ (run_cap X i a h m) v

/-- **A clear target.** Some vertex within `k` of the root has no obstacle closer than `l` and keeps `14/16` of its weight. -/
theorem target (tr : TransitiveAt G r) {k l M Z : Nat} {X : V → Prop} (sX : sites G X ≤ Z) (l1 : 1 ≤ l)
    (clear : 4 * (Z * low c l r) ≤ ball c k r)
    (close : ∀ m, m < M → 2 ^ m * l ≤ k → 2 ^ (3 * (2 ^ m * l) + 4) * Z ≤ ball c k r)
    (far : ∀ m, m < M → k < 2 ^ m * l → 2 ^ (3 * (2 ^ m * l) + 4) * Z ≤ ball c (2 ^ m * l) r) :
    ∃ t, dst c r t ≤ k ∧ (∀ v, dst c t v < l → ¬ X v) ∧ 14 * full K l M ≤ 16 * total G.verts (run K X l (disk c l t) M) := by
  classical
  apply Classical.byContradiction; intro no
  let gQ : V → Nat := fun t => if dst c r t ≤ k then 1 else 0
  have gm : total G.verts gQ = ball c k r := total_congr fun _ _ => by simp only [gQ]; split <;> rfl
  have gone : ∀ t, gQ t ≤ 1 := fun t => by simp only [gQ]; split <;> omega
  have a0 : ∀ v, (total G.verts fun w => gQ w * disk c l w v) ≤ ball c l r := fun v => by
    rw [← ball_same c tr l v]; unfold ball sites
    refine total_le_total fun w _ => ?_
    unfold disk
    have := gone w
    by_cases d : dst c w v ≤ l
    · have d' : dst c v w ≤ l := by rw [dst_symm]; exact d
      rw [ite_eq_left d, ite_eq_left (show (fun u => dst c v u ≤ l) w from d')]; omega
    · rw [ite_eq_right d]; exact Nat.zero_le _
  have ex : ∀ m, ∃ s, m < M → (∀ v, run K X l (fun x => total G.verts fun w => gQ w * disk c l w x) m v ≤ s) ∧
      16 * 2 ^ (m+1) * ((2 ^ (m+1) * l + 1) * sites G X * s) ≤ total G.verts gQ * full K l m := by
    intro m
    by_cases mM : m < M
    rotate_left
    · exact ⟨0, fun z => (mM z).elim⟩
    rw [gm]
    have loss : ∀ s, 16 * 2 ^ (m+1) * ((2 ^ (m+1) * l + 1) * sites G X * s) ≤ 2 ^ (3 * (2 ^ m * l) + 4) * Z * s := fun s => by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right s (Nat.le_trans (round l1 _) (Nat.mul_le_mul_left _ sX))
    by_cases d : 2 ^ m * l ≤ k
    · exact ⟨full K l m, fun _ => ⟨run_cap K X l _ a0 m, Nat.le_trans (loss _) (Nat.mul_le_mul_right _ (close m mM d))⟩⟩
    · have b0 : 0 < ball c (2 ^ m * l) r := ball_pos _
      refine ⟨ball c k r * full K l m / ball c (2 ^ m * l) r, fun _ => ⟨fun v => ?_, ?_⟩⟩
      · rw [Nat.le_div_iff_mul_le b0, run_sum, ← scale_right, ← gm, ← scale_right]
        refine total_le_total fun w _ => ?_
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; exact run_flat K tr X l w m v)
      · refine Nat.le_trans (loss _) (Nat.le_trans (Nat.mul_le_mul_right _ (far m mM (Nat.lt_of_not_le d))) ?_)
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let s : Nat → Nat := fun m => Classical.choose (ex m)
  have hs := fun m => Classical.choose_spec (ex m)
  have sv := survive K tr X l M gQ s (fun m h => (hs m h).1) (fun m h => (hs m h).2)
  rw [gm] at sv
  have T : total G.verts (run K X l (fun x => total G.verts fun w => gQ w * disk c l w x) M) =
      total G.verts fun t => gQ t * total G.verts (run K X l (disk c l t) M) := by
    rw [total_congr fun v _ => run_sum K X l gQ (disk c l) M v, swap (fun (v w : V) => gQ w * run K X l (disk c l w) M v)]
    exact total_congr fun w _ => total_scale_left _ _ _
  rw [T, ← total_scale_left] at sv
  obtain ⟨U, hU⟩ : ∃ U, U = full K l M := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; exact full_pos K l M
  let bad : V → Nat := fun t => total G.verts fun v => (if dst c v t < l then 1 else 0) * (if X v then 1 else 0)
  have bs : total G.verts bad = sites G X * low c l r := by
    show (total G.verts fun t => total G.verts fun v => (if dst c v t < l then 1 else 0) * (if X v then 1 else 0)) = _
    rw [swap (fun (t v : V) => (if dst c v t < l then 1 else 0) * (if X v then 1 else 0))]
    have : ∀ v, (total G.verts fun t => (if dst c v t < l then 1 else 0) * (if X v then 1 else 0)) =
        (if X v then 1 else 0) * low c l r := fun v => by
      rw [scale_right, Nat.mul_comm]; congr 1; rw [← _root_.Pile.low_same c tr l v]
      unfold _root_.Pile.low sites; exact total_congr fun _ _ => by split <;> rfl
    rw [total_congr fun v _ => this v, scale_right]; congr 1
  have each : ∀ t, 16 * (gQ t * total G.verts (run K X l (disk c l t) M)) ≤ gQ t * (14 * U) + bad t * (2 * U) := fun t => by
    by_cases d : dst c r t ≤ k
    · have g1 : gQ t = 1 := ite_eq_left d
      rw [g1, Nat.one_mul, Nat.one_mul]
      by_cases q : ∀ v, dst c t v < l → ¬ X v
      · have := Nat.lt_of_not_le fun z => no ⟨t, d, q, z⟩
        rw [← hU] at this
        exact Nat.le_trans (Nat.le_of_lt this) (Nat.le_add_right _ _)
      · obtain ⟨v, a, b⟩ : ∃ v, dst c t v < l ∧ X v := Classical.byContradiction fun z => q fun v a b => z ⟨v, a, b⟩
        have one : 1 ≤ bad t := by
          refine Nat.le_trans (Nat.le_of_eq (total_ite_eq G.nodup (G.complete v) 1).symm) (total_le_total fun x _ => ?_)
          by_cases e : x = v
          · subst e; rw [ite_eq_left rfl, ite_eq_left (by rw [dst_symm]; exact a), ite_eq_left b]; exact Nat.le_refl _
          · rw [ite_eq_right e]; exact Nat.zero_le _
        have := run_total K tr X l t M
        rw [← hU] at this
        have := Nat.mul_le_mul_right (2 * U) one
        omega
    · have g0 : gQ t = 0 := ite_eq_right d
      rw [g0, Nat.zero_mul, Nat.zero_mul]; exact Nat.zero_le _
  have tot := total_le_total (xs := G.verts) fun t _ => each t
  rw [total_add, scale_right, scale_right, gm, bs] at tot
  have few : 4 * (sites G X * low c l r) ≤ ball c k r := Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ sX)) clear
  have b0 : 0 < ball c k r := ball_pos _
  have f2 := Nat.mul_le_mul_right U few
  have pos := Nat.mul_pos b0 U0
  have e1 : ball c k r * (14 * U) = 14 * (ball c k r * U) := Nat.mul_left_comm _ _ _
  have e2 : sites G X * low c l r * (2 * U) = 2 * (sites G X * low c l r * U) := Nat.mul_left_comm _ _ _
  have e3 : 4 * (sites G X * low c l r) * U = 4 * (sites G X * low c l r * U) := Nat.mul_assoc _ _ _
  rw [← hU] at sv
  have := Nat.le_trans sv tot
  omega

include K in
/-- **Tokens that never crowd get everywhere.** Some token still reaches `15/16` of all vertices. -/
theorem roam (tr : TransitiveAt G r) {i M : Nat} {X : V → Prop} {g : Board V} (i1 : 1 ≤ i) (le : ∀ x y, dst c x y ≤ 2 ^ (M+1) * i)
    (thin : ∀ m, m < M + 1 → ∀ v, crowd c X i (2 ^ (m+1) * i) g v ≤ 2 ^ (16 * (2 ^ m * i)))
    (g0 : 0 < mass G g)
    (loss : ∀ m, m < M + 1 → 2 ^ (19 * (2 ^ m * i) + 4) * sites G X ≤ mass G g * ball c (2 ^ m * i) r) :
    ∃ w, 1 ≤ g w ∧ 15 * G.order ≤ 16 * sites G fun v => ∃ u n, dst c w u ≤ i ∧ ¬ X u ∧ Go G (fun x => ¬ X x) u v n := by
  classical
  have flat : ∀ m, m < M + 1 → ∀ v, ball c (2 ^ m * i) r * run K X i (fun x => total G.verts fun w => g w * disk c i w x) m v ≤
      2 ^ (16 * (2 ^ m * i)) * full K i m := fun m h v => by
    rw [run_sum, ← total_scale_left]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (thin m h v))
    unfold Heap.crowd; rw [← scale_right]
    refine total_le_total fun w _ => ?_
    by_cases z : run K X i (disk c i w) m v = 0
    · rw [z, Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _
    · have nr : Near c X i (2 ^ (m+1) * i) w v := by
        rcases run_from K X i w m v z with ⟨_, d⟩ | ⟨u, n, d, f, a, q⟩
        · exact .inl d
        · exact .inr ⟨u, n, d, f, by omega, q⟩
      rw [ite_eq_left nr, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (run_flat K tr X i w m v)
  have sv := survive K tr X i (M+1) g (fun m => 2 ^ (16 * (2 ^ m * i)) * full K i m / ball c (2 ^ m * i) r)
    (fun m h v => by rw [Nat.le_div_iff_mul_le (ball_pos _), Nat.mul_comm]; exact flat m h v) (fun m h => by
      have b0 : 0 < ball c (2 ^ m * i) r := ball_pos _
      obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (16 * (2 ^ m * i)) * full K i m / ball c (2 ^ m * i) r := ⟨_, rfl⟩
      rw [← hs]
      have d : s * ball c (2 ^ m * i) r ≤ 2 ^ (16 * (2 ^ m * i)) * full K i m := by rw [hs]; exact Nat.div_mul_le_self _ _
      refine Nat.le_of_mul_le_mul_right ?_ b0
      rw [← Nat.mul_assoc]
      have a := Nat.mul_le_mul (round (m := m) i1 (sites G X)) d
      have b := Nat.mul_le_mul_right (full K i m) (loss m h)
      refine Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _)) (Nat.le_trans a (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans b (Nat.le_of_eq ?_))))
      · rw [show 19 * (2 ^ m * i) + 4 = 3 * (2 ^ m * i) + 4 + 16 * (2 ^ m * i) by omega, Nat.pow_add 2 (3 * (2 ^ m * i) + 4)]; ac_rfl
      · ac_rfl)
  have T : total G.verts (run K X i (fun x => total G.verts fun w => g w * disk c i w x) (M+1)) =
      total G.verts fun t => g t * total G.verts (run K X i (disk c i t) (M+1)) := by
    rw [total_congr fun v _ => run_sum K X i g (disk c i) (M+1) v, swap (fun (v w : V) => g w * run K X i (disk c i w) (M+1) v)]
    exact total_congr fun w _ => total_scale_left _ _ _
  rw [T] at sv
  obtain ⟨w, w1, hw⟩ : ∃ w, 1 ≤ g w ∧ 15 * full K i (M+1) ≤ 16 * total G.verts (run K X i (disk c i w) (M+1)) := by
    apply Classical.byContradiction; intro no
    obtain ⟨U, hU⟩ : ∃ U, U = full K i (M+1) := ⟨_, rfl⟩
    rw [← hU] at sv no
    have each : ∀ w, g w + 16 * (g w * total G.verts (run K X i (disk c i w) (M+1))) ≤ g w * (15 * U) := fun w => by
      by_cases k : 1 ≤ g w
      · have := Nat.lt_of_not_le fun z => no ⟨w, k, z⟩
        have := Nat.mul_le_mul_left (g w) (show 1 + 16 * total G.verts (run K X i (disk c i w) (M+1)) ≤ 15 * U by omega)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at this; exact this
      · rw [show g w = 0 by omega]; simp
    have tot := total_le_total (xs := G.verts) fun w _ => each w
    rw [total_add, total_scale_left, scale_right] at tot
    have e : total G.verts g * (15 * U) = 15 * (total G.verts g * U) := Nat.mul_left_comm _ _ _
    unfold mass at g0
    omega
  exact ⟨w, w1, reached K tr X i M 15 w le hw⟩

include K in
/-- **No small cut.** A clear target stays linked to the tokens after removing any small set. -/
theorem link (tr : TransitiveAt G r) {i l M N : Nat} {X F T : V → Prop} {g : Board V} {t : V} (i1 : 1 ≤ i) (l1 : 1 ≤ l)
    (le : ∀ x y, dst c x y ≤ 2 ^ (M+1) * i) (le' : ∀ x y, dst c x y ≤ 2 ^ (N+1) * l)
    (thin : ∀ m, m < M + 1 → ∀ v, crowd c X i (2 ^ (m+1) * i) g v ≤ 2 ^ (16 * (2 ^ m * i)))
    (g0 : 0 < mass G g)
    (loss : ∀ m, m < M + 1 → 2 ^ (19 * (2 ^ m * i) + 4) * sites G (fun v => X v ∨ F v) ≤ mass G g * ball c (2 ^ m * i) r)
    (keep : 14 * full K l (N+1) ≤ 16 * total G.verts (run K X l (disk c l t) (N+1)))
    (small : ∀ m, m < N + 1 → 2 ^ (3 * (2 ^ m * l) + 4) * sites G F ≤ ball c (2 ^ m * l) r)
    (tar : ∀ v, dst c t v ≤ l → ¬ X v → T v) :
    ∃ w u v n, 1 ≤ g w ∧ dst c w u ≤ i ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u v n ∧ T v := by
  classical
  obtain ⟨w, w1, hw⟩ := roam K tr (X := fun v => X v ∨ F v) i1 le (fun m h v => Nat.le_trans (total_le_total fun w _ => by
      by_cases k : Near c (fun v => X v ∨ F v) i (2 ^ (m+1) * i) w v
      · have : Near c X i (2 ^ (m+1) * i) w v := k.imp id fun ⟨u, n, a, b, d, q⟩ => ⟨u, n, a, fun z => b (.inl z), d, q.mono fun _ z y => z (.inl y)⟩
        rw [ite_eq_left k, ite_eq_left this]; exact Nat.le_refl _
      · rw [ite_eq_right k]; exact Nat.zero_le _) (thin m h v)) g0 loss
  have lk := leak K tr X F l (N+1) t fun m h => Nat.le_trans (round l1 _) (small m h)
  have ht := reached K tr (fun v => X v ∨ F v) l N 13 t le' (by omega)
  obtain ⟨x, ⟨u, n, d, fu, q⟩, ⟨u', n', d', fu', q'⟩⟩ : ∃ x, (∃ u n, dst c w u ≤ i ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u x n) ∧
      ∃ u n, dst c t u ≤ l ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u x n := by
    apply Classical.byContradiction; intro no
    have : sites G (fun v => ∃ u n, dst c w u ≤ i ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u v n) +
        sites G (fun v => ∃ u n, dst c t u ≤ l ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u v n) ≤ G.order := by
      unfold sites; rw [← total_add, ← Seven.total_one (G := G)]
      refine total_le_total fun v _ => ?_
      by_cases a : ∃ u n, dst c w u ≤ i ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u v n
      · rw [ite_eq_left a, ite_eq_right fun b => no ⟨v, a, b⟩]; exact Nat.le_refl _
      · rw [ite_eq_right a, Nat.zero_add]; split <;> omega
    have := order_pos G r
    omega
  exact ⟨w, u, u', n + n', w1, d, fu, q.trans (q'.back.mono fun x z => z.elim id fun e => e ▸ fu'), tar u' d' fun z => fu' (.inl z)⟩
end Aim
#print axioms Aim.target
#print axioms Aim.link
