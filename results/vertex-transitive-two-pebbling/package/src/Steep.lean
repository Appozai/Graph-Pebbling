import Swell
/- **Sharper large-order theorem.** Piles form only on routes up to half the diameter; longer rounds use the absolute number of sites. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow Pile Ride Heap Aim Swell
namespace Steep
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem sq_two : ∀ n, 1 ≤ n → n * (2 * n + 1) ≤ 4 * 2 ^ n
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | n+4, _ => by
    have ih := sq_two (n+3) (by omega)
    have l := lin (n+3)
    rw [Nat.pow_succ]
    have e : (n+4) * (2 * (n+4) + 1) = (n+3) * (2 * (n+3) + 1) + (4 * n + 15) := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    rw [e]; omega

/-- One round costs at most `2^(ρ+7)` per obstacle. -/
theorem cost {m i : Nat} (i1 : 1 ≤ i) (s : Nat) :
    16 * 2 ^ (m+1) * ((2 ^ (m+1) * i + 1) * s) ≤ 2 ^ (2 ^ m * i + 7) * s := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 ^ m * i := ⟨_, rfl⟩
  have a : 2 ^ m ≤ ρ := by rw [hρ]; exact Nat.le_mul_of_pos_right _ i1
  have ρ1 : 1 ≤ ρ := Nat.le_trans (Nat.pow_pos (by decide)) a
  have e : 2 ^ (m+1) * i = 2 * ρ := by rw [Nat.pow_succ, hρ]; ac_rfl
  rw [← hρ, e, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right s ?_
  have b := sq_two ρ ρ1
  have d := Nat.mul_le_mul_right (2 * ρ + 1) a
  rw [Nat.pow_succ, Nat.pow_add, show 16 * (2 ^ m * 2) * (2 * ρ + 1) = 16 * 2 * (2 ^ m * (2 * ρ + 1)) by ac_rfl]
  omega

/-- Exponent of the bound on sites per token. -/
def ex (i : Nat) : Nat := if i = 1 then 1 else 7 * i - 3

theorem ex_le {i : Nat} (i1 : 1 ≤ i) : ex i + 3 ≤ 7 * i := by unfold ex; split <;> omega
theorem ex_round {i ρ : Nat} (i1 : 1 ≤ i) (h : i ≤ ρ) : ex i + 6 ≤ 9 * ρ := by unfold ex; split <;> omega
theorem ex_pos {i : Nat} (i1 : 1 ≤ i) : i ≤ ex i := by unfold ex; split <;> omega
theorem ex_two {ρ : Nat} (h : 1 ≤ ρ) : ex (2 * ρ) + 3 = 14 * ρ := by unfold ex; split <;> omega
theorem ex_next {i m ρ : Nat} (i1 : 1 ≤ i) (hρ : ρ = 2 ^ m * i) : 2 * m + ex i + 9 ≤ 10 * ρ := by
  have a := lin m
  have b : (m + 1) * i ≤ ρ := by rw [hρ]; exact Nat.mul_le_mul_right i a
  rw [Nat.add_mul, Nat.one_mul] at b
  have d : m ≤ m * i := Nat.le_mul_of_pos_right _ i1
  unfold ex; split <;> omega

/-- The new tokens keep the bound on sites per token. -/
theorem grow_step {i m p E ρ s : Nat} (hρ : ρ = 2 ^ m * i) (i1 : 1 ≤ i) (p1 : 1 ≤ p) (mu : E / (32 * 4 ^ m) ≤ p * 2 ^ (6 * ρ + 6))
    (hs : s ≤ 2 ^ (ex i) * E + 2 ^ (m+1) * i * (p * 2 ^ (6 * ρ + 6))) : s ≤ 2 ^ (ex (2 * ρ)) * (p * 2 ^ (2 * ρ + 6)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = p * 2 ^ (6 * ρ + 6) := ⟨_, rfl⟩
  rw [← hQ] at mu hs
  have ρ1 : 1 ≤ ρ := by rw [hρ]; exact Nat.mul_pos (Nat.pow_pos (by decide)) i1
  have Q32 : 32 ≤ Q := by
    rw [hQ]; exact Nat.le_trans (pw (show 5 ≤ 6 * ρ + 6 by omega)) (Nat.le_mul_of_pos_left _ p1)
  obtain ⟨F, hF⟩ : ∃ F, F = 4 ^ m := ⟨_, rfl⟩
  have F1 : 0 < F := by rw [hF]; exact Nat.pow_pos (by decide)
  rw [← hF] at mu
  have e1 : E ≤ 33 * (F * Q) := by
    have a := Nat.lt_mul_div_succ E (show 0 < 32 * F by omega)
    have b := Nat.mul_le_mul_left (32 * F) (show E / (32 * F) + 1 ≤ Q + 1 by omega)
    have d := Nat.mul_le_mul_left F Q32
    have e : 32 * F * (Q + 1) = 32 * (F * Q) + F * 32 := by rw [Nat.mul_add, Nat.mul_assoc]; omega
    omega
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (10 * ρ - 9) := ⟨_, rfl⟩
  have e2 : 2 ^ (ex i) * F ≤ W := by
    rw [hF, hW, show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_add]
    exact pw (by have := ex_next i1 hρ; omega)
  have e3 : 2 * ρ ≤ 31 * W := by
    have := lin (10 * ρ - 9); rw [← hW] at this; omega
  have e4 : 2 ^ (m+1) * i = 2 * ρ := by rw [Nat.pow_succ, hρ]; ac_rfl
  rw [e4] at hs
  have e5 : 2 ^ (ex (2 * ρ)) * (p * 2 ^ (2 * ρ + 6)) = 64 * W * Q := by
    rw [hQ, hW, Nat.mul_left_comm, Nat.mul_left_comm _ p, show 64 = 2 ^ 6 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; have := ex_two ρ1; omega
  rw [e5]
  have h1 := Nat.mul_le_mul_left (2 ^ (ex i)) e1
  have h2 := Nat.mul_le_mul_right Q e2
  have h3 := Nat.mul_le_mul_right Q e3
  rw [show 2 ^ (ex i) * (33 * (F * Q)) = 33 * (2 ^ (ex i) * F * Q) by ac_rfl] at h1
  rw [Nat.mul_assoc 31] at h3
  rw [Nat.mul_assoc 64]
  omega

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {c : Connected G} (K : Kit c r)

include K in
/-- **Tokens that never crowd get everywhere**, with any crowd bounds. -/
theorem roam (tr : TransitiveAt G r) {i M : Nat} {X : V → Prop} {g : Board V} {θ : Nat → Nat} (i1 : 1 ≤ i) (le : ∀ x y, dst c x y ≤ 2 ^ (M+1) * i)
    (thin : ∀ m, m < M + 1 → ∀ v, crowd c X i (2 ^ (m+1) * i) g v ≤ θ m)
    (g0 : 0 < mass G g)
    (loss : ∀ m, m < M + 1 → 2 ^ (2 ^ m * i + 7) * (θ m * sites G X) ≤ mass G g * ball c (2 ^ m * i) r) :
    ∃ w, 1 ≤ g w ∧ 15 * G.order ≤ 16 * sites G fun v => ∃ u n, dst c w u ≤ i ∧ ¬ X u ∧ Go G (fun x => ¬ X x) u v n := by
  classical
  have flat : ∀ m, m < M + 1 → ∀ v, ball c (2 ^ m * i) r * run K X i (fun x => total G.verts fun w => g w * disk c i w x) m v ≤
      θ m * full K i m := fun m h v => by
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
  have sv := survive K tr X i (M+1) g (fun m => θ m * full K i m / ball c (2 ^ m * i) r)
    (fun m h v => by rw [Nat.le_div_iff_mul_le (ball_pos _), Nat.mul_comm]; exact flat m h v) (fun m h => by
      have b0 : 0 < ball c (2 ^ m * i) r := ball_pos _
      obtain ⟨s, hs⟩ : ∃ s, s = θ m * full K i m / ball c (2 ^ m * i) r := ⟨_, rfl⟩
      rw [← hs]
      have d : s * ball c (2 ^ m * i) r ≤ θ m * full K i m := by rw [hs]; exact Nat.div_mul_le_self _ _
      refine Nat.le_of_mul_le_mul_right ?_ b0
      rw [← Nat.mul_assoc]
      have a := Nat.mul_le_mul (cost (m := m) i1 (sites G X)) d
      have b := Nat.mul_le_mul_right (full K i m) (loss m h)
      refine Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _)) (Nat.le_trans a (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans b (Nat.le_of_eq ?_))))
      · ac_rfl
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
/-- **No small cut**, with any crowd bounds. -/
theorem link (tr : TransitiveAt G r) {i l M N : Nat} {X F T : V → Prop} {g : Board V} {t : V} {θ : Nat → Nat} (i1 : 1 ≤ i) (l1 : 1 ≤ l)
    (le : ∀ x y, dst c x y ≤ 2 ^ (M+1) * i) (le' : ∀ x y, dst c x y ≤ 2 ^ (N+1) * l)
    (thin : ∀ m, m < M + 1 → ∀ v, crowd c X i (2 ^ (m+1) * i) g v ≤ θ m)
    (g0 : 0 < mass G g)
    (loss : ∀ m, m < M + 1 → 2 ^ (2 ^ m * i + 7) * (θ m * sites G (fun v => X v ∨ F v)) ≤ mass G g * ball c (2 ^ m * i) r)
    (keep : 14 * full K l (N+1) ≤ 16 * total G.verts (run K X l (disk c l t) (N+1)))
    (small : ∀ m, m < N + 1 → 2 ^ (2 ^ m * l + 7) * sites G F ≤ ball c (2 ^ m * l) r)
    (tar : ∀ v, dst c t v ≤ l → ¬ X v → T v) :
    ∃ w u v n, 1 ≤ g w ∧ dst c w u ≤ i ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u v n ∧ T v := by
  classical
  obtain ⟨w, w1, hw⟩ := roam K tr (X := fun v => X v ∨ F v) i1 le (fun m h v => Nat.le_trans (total_le_total fun w _ => by
      by_cases k : Near c (fun v => X v ∨ F v) i (2 ^ (m+1) * i) w v
      · have : Near c X i (2 ^ (m+1) * i) w v := k.imp id fun ⟨u, n, a, b, d, q⟩ => ⟨u, n, a, fun z => b (.inl z), d, q.mono fun _ z y => z (.inl y)⟩
        rw [ite_eq_left k, ite_eq_left this]; exact Nat.le_refl _
      · rw [ite_eq_right k]; exact Nat.zero_le _) (thin m h v)) g0 loss
  have lk := leak K tr X F l (N+1) t fun m h => Nat.le_trans (cost l1 _) (small m h)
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

variable {D : Nat}

/-- **No crowd, then win.** -/
theorem through (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D2 : 2 ≤ D)
    (near : ∀ j, 1 ≤ j → 2 * j ≤ D → 2 ^ (16 * j + 8) ≤ ball c j r) (wide : ∀ j, j ≤ D → D < 2 * j → 2 ^ (12 * D) ≤ ball c j r)
    {i M E : Nat} {B H g : Board V} {X : V → Prop} {θ : Nat → Nat} (i1 : 1 ≤ i)
    (across : D ≤ 2 ^ (M+1) * i) (short : ∀ m, m < M + 1 → 2 ^ m * i ≤ D)
    (occ : ∀ u, ¬ X u → 1 ≤ H u) (cov : CoversDist G B (addBoard H (scale (2 ^ i) g)))
    (size : 8 * sites G X ≤ 9 * (2 ^ (ex i) * E)) (abs : sites G X + 1 ≤ 4 * (D * (2 * 4 ^ D))) (keep : 24 * E ≤ 24 * mass G g + E)
    (e1 : 2 ^ (i + 6) ≤ E) (e3 : E ≤ 2 * 4 ^ D)
    (thin : ∀ m, m < M + 1 → ∀ v, Heap.crowd c X i (2 ^ (m+1) * i) g v ≤ θ m)
    (th : ∀ m, m < M + 1 → (2 * (2 ^ m * i) ≤ D ∧ θ m ≤ 2 ^ (6 * (2 ^ m * i) + 6)) ∨ (D < 2 * (2 ^ m * i) ∧ θ m ≤ E)) : Delivers G B r 2 := by
  classical
  obtain ⟨K⟩ := kit c tr
  have pos : ∀ (m a : Nat), a ≤ 2 ^ m * a := fun m a => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  obtain ⟨R, hR⟩ : ∃ R, R = 2 ^ (ex i) := ⟨_, rfl⟩
  have R2 : 2 ≤ R := by rw [hR]; exact pw (show 1 ≤ ex i by have := ex_pos i1; omega)
  have E1 : 128 ≤ E := Nat.le_trans (pw (show 7 ≤ i + 6 by omega)) e1
  rw [← hR] at size
  have RE : 2 * E ≤ R * E := Nat.mul_le_mul_right E R2
  have hR1 : 2 ^ (ex i + 1) * E = 2 * (R * E) := by rw [Nat.pow_succ, ← hR]; ac_rfl
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = sites G X + 1 := ⟨_, rfl⟩
  rw [← hZ] at abs
  have Z1 : 1 ≤ Z := by omega
  have Zrel : Z ≤ 2 ^ (ex i + 1) * E := by rw [hR1]; omega
  have DD : D * (2 * 4 ^ D) ≤ 2 ^ (3 * D + 1) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_succ D) (lin D))) (Nat.le_of_eq ?_)
    rw [show (4:Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_left_comm, ← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]; congr 1; omega
  have Zabs : Z ≤ 2 ^ (3 * D + 3) := by
    refine Nat.le_trans abs (Nat.le_trans (Nat.mul_le_mul_left 4 DD) (Nat.le_of_eq ?_))
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  -- the root radius `k`
  have far0 : ∀ j, D / 2 + 1 ≤ j → j ≤ D → Z * 2 ^ (3 * j + 8) ≤ ball c j r := fun j a b => by
    refine Nat.le_trans (Nat.mul_le_mul_right _ Zabs) (Nat.le_trans ?_ (wide j b (by omega)))
    rw [← Nat.pow_add]; exact pw (by omega)
  obtain ⟨k, ⟨k1, Pk⟩, lowk⟩ := nat_least (fun k => 1 ≤ k ∧ ∀ j, k ≤ j → j ≤ D → Z * 2 ^ (3 * j + 8) ≤ ball c j r) ⟨D / 2 + 1, by omega, far0⟩
  have kle : k ≤ D / 2 + 1 := Nat.le_of_not_lt fun a => lowk _ a ⟨by omega, far0⟩
  have kD : k ≤ D := by omega
  have kstep : k = 1 ∨ 2 ^ (13 * (k - 1)) < 2 ^ (ex i + 1) * E := by
    by_cases one : k = 1
    · exact .inl one
    right
    have a : ball c (k-1) r < Z * 2 ^ (3 * (k-1) + 8) := by
      apply Nat.lt_of_not_le; intro h
      refine lowk (k-1) (by omega) ⟨by omega, fun j a b => ?_⟩
      by_cases e : j = k - 1
      · rw [e]; exact h
      · exact Pk j (by omega) b
    have b := near (k-1) (by omega) (by omega)
    have d := Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right _ Zrel))
    rw [show 16 * (k-1) + 8 = 13 * (k-1) + (3 * (k-1) + 8) by omega, Nat.pow_add] at d
    exact Nat.lt_of_mul_lt_mul_right d
  -- the landing radius `l`
  have lk0 : ∀ j, k ≤ j → j ≤ D → 2 ^ (k + 2 * j + 8) ≤ ball c j r := fun j a b =>
    Nat.le_trans (Nat.le_trans (pw (by omega)) (Nat.le_mul_of_pos_left _ Z1)) (Pk j a b)
  obtain ⟨l, ⟨l1, Pl⟩, lowl⟩ := nat_least (fun l => 1 ≤ l ∧ ∀ j, l ≤ j → j ≤ D → 2 ^ (k + 2 * j + 8) ≤ ball c j r) ⟨k, k1, lk0⟩
  have lk : l ≤ k := Nat.le_of_not_lt fun a => lowl k a ⟨k1, lk0⟩
  have lstep : l ≠ 1 → ball c (l-1) r < 2 ^ (k + 2 * (l-1) + 8) := fun one => by
    apply Nat.lt_of_not_le; intro h
    refine lowl (l-1) (by omega) ⟨by omega, fun j a b => ?_⟩
    by_cases e : j = l - 1
    · rw [e]; exact h
    · exact Pl j (by omega) b
  have lsmall : l = 1 ∨ 14 * (l - 1) < k := by
    by_cases one : l = 1
    · exact .inl one
    right
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt (near (l-1) (by omega) (by omega)) (lstep one))
    omega
  have lowb : 4 * low c l r ≤ 2 ^ (3 * k + 8) := by
    have i : low c l r ≤ ball c (l-1) r := sites_mono fun u i => by omega
    by_cases one : l = 1
    · rw [one, show 1 - 1 = 0 from rfl, ball_zero] at i
      have := pw (show 2 ≤ 3 * k + 8 by omega); rw [one]; omega
    · refine Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans i (Nat.le_of_lt (lstep one)))) ?_
      rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; exact pw (by omega)
  -- enough tokens
  have Ek : 2 ^ (k + l + 5) ≤ E := by
    apply Nat.le_of_not_lt; intro small
    have a := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt e1 small)
    have x := ex_le i1
    rcases kstep with one | q
    · omega
    · have y := Nat.lt_of_lt_of_le q (Nat.mul_le_mul_left _ (Nat.le_of_lt small))
      rw [← Nat.pow_add] at y
      have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp y
      omega
  obtain ⟨N, crossN, shortN⟩ := rounds l1 (Nat.le_trans lk kD)
  obtain ⟨t, tk, inn, tw⟩ := target K tr (k := k) (l := l) (M := N+1) (Z := Z) (show sites G X ≤ Z by omega) l1
    (by
      refine Nat.le_trans ?_ (Pk k (Nat.le_refl _) kD)
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left Z lowb)
    (fun m _ d => by
      refine Nat.le_trans ?_ (Pk k (Nat.le_refl _) kD)
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Z (pw (by omega)))
    (fun m h d => by
      refine Nat.le_trans ?_ (Pk (2 ^ m * l) (Nat.le_of_lt d) (shortN m h))
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Z (pw (by omega)))
  -- deliveries
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * 2 ^ k * 2 ^ l := ⟨_, rfl⟩
  have q1 : q = 2 ^ (k + l + 1) := by rw [hq, Nat.pow_succ, Nat.pow_add]; ac_rfl
  have q2 : 16 * q ≤ E := by
    refine Nat.le_trans (Nat.le_of_eq ?_) Ek
    rw [q1, show 16 = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
  obtain ⟨H', ℓ, cv, lm, lon, same⟩ := Flow.deliver c (q := q) (H := H) (g := g) (X := X) (T := fun v => dst c t v ≤ l ∧ ¬ X v) occ (fun _ h => h.2)
    (fun F g' sF gl gm => by
      refine link K tr i1 l1 (fun x y => Nat.le_trans (le x y) across) (fun x y => Nat.le_trans (le x y) crossN)
        (fun m h v => Nat.le_trans (crowd_mono c (fun _ z => z) gl v) (thin m h v)) (by omega) (fun m h => ?_) tw (fun m h => ?_) fun v a b => ⟨a, b⟩
      · have s := sites_or (G := G) X F
        have ρ1 := pos m i
        have ρD := short m h
        obtain ⟨S, hS⟩ : ∃ S, S = sites G (fun v => X v ∨ F v) := ⟨_, rfl⟩
        obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 ^ m * i := ⟨_, rfl⟩
        obtain ⟨T, hT⟩ : ∃ T, T = mass G g' := ⟨_, rfl⟩
        have tm := th m h
        rw [← hS] at s ⊢; rw [← hρ] at ρ1 ρD tm ⊢; rw [← hT] at gm ⊢
        rcases tm with ⟨near', tm⟩ | ⟨far', tm⟩
        · have s2 : S ≤ 2 ^ (ex i + 1) * T := by
            have a : R * (7 * E) ≤ R * (8 * T) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.pow_succ, ← hR, Nat.mul_right_comm]
            rw [Nat.mul_left_comm, Nat.mul_left_comm R 8] at a
            omega
          refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul tm s2)) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left T (Nat.le_trans (pw (show (ρ + 7) + (6 * ρ + 6) + (ex i + 1) ≤ 16 * ρ + 8 by have := ex_round i1 ρ1; omega)) (near ρ (by omega) near'))))
          · rw [Nat.pow_add 2 (ρ + 7 + (6 * ρ + 6)), Nat.pow_add 2 (ρ + 7)]; ac_rfl
        · have s2 : S ≤ 2 ^ (3 * D + 4) := by
            have : 2 ^ (3 * D + 4) = 2 * 2 ^ (3 * D + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
            have : 2 * 4 ^ D ≤ 2 ^ (3 * D + 3) := by
              rw [show (4:Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm 2, ← Nat.pow_succ]; exact pw (by omega)
            omega
          have t2 : θ m ≤ 2 * T := by omega
          refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul t2 s2)) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left T (Nat.le_trans (pw (show (ρ + 7) + (3 * D + 4) + 1 ≤ 12 * D by omega)) (wide ρ ρD far'))))
          · rw [Nat.pow_add 2 (ρ + 7 + (3 * D + 4)) 1, Nat.pow_add 2 (ρ + 7) (3 * D + 4), Nat.pow_one]; ac_rfl
      · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt sF)) (Nat.le_trans ?_ (Pl (2 ^ m * l) (pos m l) (shortN m h)))
        rw [q1, ← Nat.pow_add]; exact pw (by have := pos m l; omega))
  obtain ⟨A, ra, et⟩ := covers_delivers (Odd.covers_trans cov cv) (fold c t (q := 2 * 2 ^ k) l H' ℓ (fun v n => by
      have := lon v n
      exact ⟨this.1, by rw [same v this]; exact occ v this.2⟩)
    (fun v d => by rw [same v ⟨Nat.le_of_lt d, inn v d⟩]; exact occ v (inn v d)) (by rw [lm, hq]; exact Nat.le_refl _))
  obtain ⟨A1, r1, f1⟩ := delivers_of_walkLen G (k := 2) (B := A) (Prepub.Demand.metric c t r).1
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by
      show dst c t r ≤ k
      rw [dst_symm]; exact tk))) et)
  exact ⟨A1, reach_trans ra r1, f1⟩

/-- **One stage.** Either the board wins, or the tokens can be exchanged for fewer, more valuable ones; token level never passes `D`. -/
theorem stage (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D2 : 2 ≤ D)
    (near : ∀ j, 1 ≤ j → 2 * j ≤ D → 2 ^ (16 * j + 8) ≤ ball c j r) (wide : ∀ j, j ≤ D → D < 2 * j → 2 ^ (12 * D) ≤ ball c j r)
    {B : Board V} (bad : ¬ Delivers G B r 2) {i : Nat} {H g : Board V} {X : V → Prop} (i1 : 1 ≤ i) (iD : i ≤ D) (occ : ∀ u, ¬ X u → 1 ≤ H u)
    (cov : CoversDist G B (addBoard H (scale (2 ^ i) g))) (size : sites G X ≤ 2 ^ (ex i) * mass G g) (abs : sites G X ≤ 2 * (i * (2 * 4 ^ D)))
    (e1 : 2 ^ (i + 6) ≤ mass G g) (e3 : mass G g ≤ 2 * 4 ^ D) :
    ∃ (i' : Nat) (H' g' : Board V) (X' : V → Prop), i + 1 ≤ i' ∧ i' ≤ D ∧ (∀ u, ¬ X' u → 1 ≤ H' u) ∧
      CoversDist G B (addBoard H' (scale (2 ^ i') g')) ∧ sites G X' ≤ 2 ^ (ex i') * mass G g' ∧ sites G X' ≤ 2 * (i' * (2 * 4 ^ D)) ∧
      2 ^ (i' + 6) ≤ mass G g' ∧ mass G g' ≤ 2 * 4 ^ D := by
  classical
  obtain ⟨M, across, short⟩ := rounds i1 iD
  obtain ⟨E, hE⟩ : ∃ E, E = mass G g := ⟨_, rfl⟩
  have alt := fun m => piles c (i := i) (ℓ := 2 ^ (m+1) * i) (θ := 2 ^ (6 * (2 ^ m * i) + 6)) (q := 2 ^ (4 * (2 ^ m * i) + 6)) (μ := E / (32 * 4 ^ m))
    (H := H) (g := g) (X := X) occ (by
      have e : 2 ^ (m+1) * i = 2 * (2 ^ m * i) := by rw [Nat.pow_succ]; ac_rfl
      rw [e, ← Nat.pow_add]; exact pw (by omega)) (Nat.pow_pos (by decide))
  by_cases adv : ∃ m, (m < M + 1 ∧ 2 * (2 ^ m * i) ≤ D) ∧ ∃ (p : Nat) (b H' : Board V) (F : V → Prop), 1 ≤ p ∧ E / (32 * 4 ^ m) ≤ p * 2 ^ (6 * (2 ^ m * i) + 6) ∧
      p * 2 ^ (6 * (2 ^ m * i) + 6) ≤ mass G g ∧ mass G b = p ∧ sites G F ≤ 2 ^ (m+1) * i * (p * 2 ^ (6 * (2 ^ m * i) + 6)) ∧
      (∀ u, ¬ F u → H' u = H u) ∧ CoversDist G (addBoard H (scale (2 ^ i) g)) (addBoard H' (scale (2 ^ (4 * (2 ^ m * i) + 6)) b))
  · obtain ⟨m, ⟨_, half⟩, p, b, H', F, p1, mu, pE, bm, sF, same, cv⟩ := adv
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 ^ m * i := ⟨_, rfl⟩
    have iρ : i ≤ ρ := by rw [hρ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have sX := sites_or (G := G) X F
    rw [← hρ] at mu pE sF cv half
    have gm : mass G (scale (2 ^ (2 * ρ + 6)) b) = p * 2 ^ (2 * ρ + 6) := by unfold mass scale; rw [scale_right]; exact congrArg (· * _) bm
    refine ⟨2 * ρ, H', scale (2 ^ (2 * ρ + 6)) b, fun u => X u ∨ F u, by omega, half, fun u k => ?_, Odd.covers_trans cov (Odd.covers_trans cv (cle fun v => ?_)), ?_, ?_, ?_, ?_⟩
    · rw [same u fun z => k (.inr z)]; exact occ u fun z => k (.inl z)
    · show H' v + b v * 2 ^ (2 * ρ + 6) * 2 ^ (2 * ρ) ≤ H' v + b v * 2 ^ (4 * ρ + 6)
      rw [Nat.mul_assoc, ← Nat.pow_add, show 2 * ρ + 6 + 2 * ρ = 4 * ρ + 6 by omega]; exact Nat.le_refl _
    · rw [gm]; exact grow_step hρ i1 p1 mu (Nat.le_trans sX (Nat.add_le_add (by rw [hE]; exact size) sF))
    · have e4 : 2 ^ (m+1) * i = 2 * ρ := by rw [Nat.pow_succ, hρ]; ac_rfl
      rw [e4] at sF
      have a := Nat.mul_le_mul_left (2 * ρ) (Nat.le_trans pE e3)
      have b := Nat.mul_le_mul_right (2 * 4 ^ D) iρ
      rw [Nat.mul_assoc 2 ρ (2 * 4 ^ D)] at a ⊢
      omega
    · rw [gm]; exact Nat.le_mul_of_pos_left _ p1
    · rw [gm]; exact Nat.le_trans (Nat.mul_le_mul_left p (pw (show 2 * ρ + 6 ≤ 6 * ρ + 6 by omega))) (Nat.le_trans pE e3)
  -- otherwise nothing is crowded on short routes
  exfalso
  have ex' : ∀ m, ∃ (gF : Board V × (V → Prop)), (∀ w, gF.1 w ≤ g w) ∧ mass G g ≤ mass G gF.1 + E / (32 * 4 ^ m) ∧
      sites G gF.2 ≤ 2 ^ (m+1) * i * (E / (32 * 4 ^ m)) ∧
      (m < M + 1 → 2 * (2 ^ m * i) ≤ D → ∀ v, Heap.crowd c (fun u => X u ∨ gF.2 u) i (2 ^ (m+1) * i) gF.1 v < 2 ^ (6 * (2 ^ m * i) + 6)) := by
    intro m
    by_cases h : m < M + 1 ∧ 2 * (2 ^ m * i) ≤ D
    · rcases alt m with ⟨p, b, H', F, z⟩ | ⟨g', F, a, b, d, e⟩
      · exact (adv ⟨m, h, p, b, H', F, z⟩).elim
      · exact ⟨(g', F), a, b, d, fun _ _ => e⟩
    · refine ⟨(g, fun _ => False), fun _ => Nat.le_refl _, Nat.le_add_right _ _, ?_, fun a b => (h ⟨a, b⟩).elim⟩
      have : sites G (fun _ : V => False) = 0 := by unfold sites; exact total_zero_of_all_zero fun _ _ => by simp
      show sites G (fun _ : V => False) ≤ _
      rw [this]; exact Nat.zero_le _
  let gs : Nat → Board V := fun m => (Classical.choose (ex' m)).1
  let Fs : Nat → V → Prop := fun m => (Classical.choose (ex' m)).2
  have spec := fun m => Classical.choose_spec (ex' m)
  let g' : Board V := fun w => g w - sm (fun m => g w - gs m w) (M+1)
  have gle : ∀ w, g' w ≤ g w := fun w => Nat.sub_le _ _
  have lost : mass G g ≤ mass G g' + sm (fun m => E / (32 * 4 ^ m)) (M+1) := by
    have a : mass G g ≤ mass G g' + total G.verts fun w => sm (fun m => g w - gs m w) (M+1) := by
      unfold mass; rw [← total_add]; exact total_le_total fun w _ => by show g w ≤ g w - _ + _; omega
    rw [sm_total G.verts (fun m w => g w - gs m w)] at a
    refine Nat.le_trans a (Nat.add_le_add_left (sm_le fun m _ => ?_) _)
    have s := spec m
    have : (total G.verts fun w => g w - gs m w) + mass G (gs m) = mass G g := by
      unfold mass; rw [← total_add]; exact total_congr fun w _ => by show g w - gs m w + gs m w = g w; have : gs m w ≤ g w := s.1 w; omega
    have := s.2.1
    have e : mass G (gs m) = mass G (Classical.choose (ex' m)).1 := rfl
    omega
  have g1 : ∀ m, m < M + 1 → ∀ w, g' w ≤ gs m w := fun m h w => by
    have : g w - gs m w ≤ sm (fun m => g w - gs m w) (M+1) := sm_mem (f := fun m => g w - gs m w) h
    show g w - _ ≤ _; omega
  have q := quarter (E := E) (M+1)
  have hv := halves (E := E) (M+1)
  have four : 0 < 4 ^ (M+1) := Nat.pow_pos (by decide)
  have two : 0 < 2 ^ (M+1) := Nat.pow_pos (by decide)
  have more : 8 * sites G (fun u => X u ∨ ∃ m, m < M + 1 ∧ Fs m u) ≤ 8 * sites G X + i * E := by
    have u1 := sites_or (G := G) X fun u => ∃ m, m < M + 1 ∧ Fs m u
    have u2 := union (G := G) Fs (M+1)
    have u3 : sm (fun m => sites G (Fs m)) (M+1) ≤ 2 * i * sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) (M+1) := by
      have go : ∀ n, sm (fun m => sites G (Fs m)) n ≤ 2 * i * sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) n := by
        intro n
        induction n with
        | zero => exact Nat.zero_le _
        | succ n a =>
          have b := (spec n).2.2.1
          show sm (fun m => sites G (Fs m)) n + sites G (Fs n) ≤ 2 * i * (sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) n + 2 ^ n * (E / (32 * 4 ^ n)))
          rw [Nat.mul_add]
          refine Nat.add_le_add a (Nat.le_trans b (Nat.le_of_eq ?_))
          rw [Nat.pow_succ]; ac_rfl
      exact go _
    obtain ⟨s, hs⟩ : ∃ s, s = sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) (M+1) := ⟨_, rfl⟩
    rw [← hs] at u3 hv
    have s16 : 16 * s ≤ E := by
      refine Nat.le_of_mul_le_mul_left (show 2 ^ (M+1) * (16 * s) ≤ 2 ^ (M+1) * E from ?_) two
      rw [show 2 ^ (M+1) * (16 * s) = 16 * 2 ^ (M+1) * s by ac_rfl]; omega
    have f := Nat.mul_le_mul_left i s16
    rw [Nat.mul_left_comm] at f
    rw [Nat.mul_assoc] at u3
    omega
  refine bad (through (c := c) tr le D2 near wide (M := M) (E := E) (H := H) (g := g') (X := fun u => X u ∨ ∃ m, m < M + 1 ∧ Fs m u)
    (θ := fun m => if 2 * (2 ^ m * i) ≤ D then 2 ^ (6 * (2 ^ m * i) + 6) else E) i1 across short
    (fun u k => occ u fun z => k (.inl z)) (Odd.covers_trans cov (cle fun v => ?_)) ?_ ?_ ?_ (by rw [hE]; exact e1) (by rw [hE]; exact e3) (fun m h v => ?_) fun m _ => ?_)
  · show H v + g' v * 2 ^ i ≤ H v + g v * 2 ^ i
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (gle v)) _
  · have i12 : i ≤ 2 ^ (ex i) := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (lin i) (pw (ex_pos i1)))
    have := Nat.mul_le_mul_right E i12
    rw [← hE] at size; omega
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * 4 ^ D := ⟨_, rfl⟩
    rw [← hY] at abs e3 ⊢; rw [← hE] at e3
    have a := Nat.mul_le_mul_right Y iD
    have b := Nat.mul_le_mul_left i e3
    have Y1 : 1 ≤ Y := by rw [hY]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have d := Nat.mul_le_mul D2 Y1
    omega
  · obtain ⟨s, hs⟩ : ∃ s, s = sm (fun m => E / (32 * 4 ^ m)) (M+1) := ⟨_, rfl⟩
    rw [← hs] at q lost
    have : 24 * s ≤ E := by
      refine Nat.le_of_mul_le_mul_left (show 4 ^ (M+1) * (24 * s) ≤ 4 ^ (M+1) * E from ?_) four
      rw [show 4 ^ (M+1) * (24 * s) = 24 * 4 ^ (M+1) * s by ac_rfl]; omega
    omega
  · by_cases hl : 2 * (2 ^ m * i) ≤ D
    · show _ ≤ if 2 * (2 ^ m * i) ≤ D then _ else _
      rw [if_pos hl]
      exact Nat.le_trans (crowd_mono c (Y := fun u => X u ∨ Fs m u) (fun u z => z.imp id fun k => ⟨m, h, k⟩) (g1 m h) v) (Nat.le_of_lt ((spec m).2.2.2 h hl v))
    · show _ ≤ if 2 * (2 ^ m * i) ≤ D then _ else _
      rw [if_neg hl, hE]
      unfold Heap.crowd mass
      exact total_le_total fun w _ => by split; exact gle w; exact Nat.zero_le _
  · by_cases hl : 2 * (2 ^ m * i) ≤ D
    · exact .inl ⟨hl, by show (if 2 * (2 ^ m * i) ≤ D then _ else _) ≤ _; rw [if_pos hl]; exact Nat.le_refl _⟩
    · exact .inr ⟨by omega, by show (if 2 * (2 ^ m * i) ≤ D then _ else _) ≤ _; rw [if_neg hl]; exact Nat.le_refl _⟩

/-- **Steady growth wins.** Growth `2^(16j+8)` up to half the diameter, and `2^(12D)` beyond it. -/
theorem steep (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D2 : 2 ≤ D)
    (near : ∀ j, 1 ≤ j → 2 * j ≤ D → 2 ^ (16 * j + 8) ≤ ball c j r) (wide : ∀ j, j ≤ D → D < 2 * j → 2 ^ (12 * D) ≤ ball c j r) : HasGlobal2PP G c := by
  classical
  refine (one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => ?_
  obtain ⟨z, hz⟩ : ∃ z, z = zeroCount G B := ⟨_, rfl⟩
  have few := few_holes c tr le sc bad
  have above : z < pairSum G B := by
    have a := Middle.score_pairs (H := G) B
    have s := support_zero_sum G B
    have o := Chain.order_le G c r
    unfold score at a
    have : piRooted G c r 1 ≤ piK G c 1 := piRooted_le_piK G c r 1
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = sites G (G.adj r) := ⟨_, rfl⟩
  have wid : d ≤ TenAtoms.width G r := by rw [hd]; exact sites_mono fun _ i => .inr i
  have wn := TenNext.width_le_order G r
  have b1 : ball c 1 r ≤ d + 1 := by rw [hd]; exact ball_one c r
  have big : 10000 ≤ d + 1 := Nat.le_trans (Nat.le_trans (show 10000 ≤ 2 ^ (16 * 1 + 8) by decide) (near 1 (Nat.le_refl _) (by omega))) b1
  have zlow : d ≤ 2 * z := by
    have k := TenAtoms.connected_of_width c tr (k := (d+1)/2) (by omega) (by omega)
    have := (TenNext.ordinary_holes c k sc bad).1
    omega
  obtain ⟨g0, g0l, g0m⟩ := trim (G := G) (fun v => B v / 2) z (Nat.le_of_lt above)
  let H0 : Board V := fun v => B v - g0 v * 2
  have z0 : sites G (fun v => B v = 0) = z := by rw [hz]; exact (Cut.zeros G B).symm
  have ζ2 : sites G (fun v => H0 v = 0) ≤ 2 * z := by
    have a : sites G (fun v => 1 ≤ g0 v) ≤ z := by
      rw [← g0m]; unfold sites mass
      refine total_le_total fun v _ => ?_
      split
      · assumption
      · exact Nat.zero_le _
    refine Nat.le_trans (Nat.le_trans (sites_mono (q := fun v => B v = 0 ∨ 1 ≤ g0 v) fun v e => ?_) (sites_or _ _)) (by omega)
    by_cases i : 1 ≤ g0 v
    · exact .inr i
    · left; have : B v - g0 v * 2 = 0 := e
      omega
  have climb : ∀ n, ∃ (i : Nat) (H g : Board V) (X : V → Prop), n + 1 ≤ i ∧ i ≤ D ∧ (∀ u, ¬ X u → 1 ≤ H u) ∧
      CoversDist G B (addBoard H (scale (2 ^ i) g)) ∧ sites G X ≤ 2 ^ (ex i) * mass G g ∧ sites G X ≤ 2 * (i * (2 * 4 ^ D)) ∧
      2 ^ (i + 6) ≤ mass G g ∧ mass G g ≤ 2 * 4 ^ D := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, H0, g0, fun v => H0 v = 0, Nat.le_refl _, by omega, fun u k => Nat.pos_of_ne_zero k, cle fun v => ?_, ?_, by omega, by rw [g0m]; exact Nat.le_trans (by decide : 2 ^ (1 + 6) ≤ 4096) (by omega), by omega⟩
      · show B v - g0 v * 2 + g0 v * 2 ≤ B v
        have : g0 v ≤ B v / 2 := g0l v
        omega
      · rw [g0m]; exact ζ2
    | succ n ih =>
      obtain ⟨i, H, g, X, ni, iD, occ, cov, size, abs, e1, e3⟩ := ih
      obtain ⟨i', H', g', X', a, rest⟩ := stage tr le D2 near wide bad (by omega) iD occ cov size abs e1 e3
      exact ⟨i', H', g', X', by omega, rest⟩
  obtain ⟨i, _, _, _, ni, iD, _⟩ := climb D
  omega

/-- **B1 with constant 24.** Order at least `2^(24 D)` forces two-pebbling, at every diameter. -/
theorem large (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (size : 2 ^ (24 * D) ≤ G.order) : HasGlobal2PP G c := by
  by_cases one : D = 1
  · subst one
    refine Inward.half_degree c tr le (Nat.le_refl _) ?_
    have a := order_le_pow c tr le (k := 1) (a := 1) (by omega)
    have b := ball_one c r
    have d : sites G (G.adj r) ≤ TenAtoms.width G r := sites_mono fun _ i => .inr i
    rw [Nat.pow_one] at a
    have : 10000 ≤ 2 ^ (24 * 1) := by decide
    omega
  refine steep c tr le (by omega) (fun j j1 jD => ?_) fun j _ jD => ?_
  · apply Nat.le_of_not_lt; intro small
    have p := Nat.div_add_mod (D + j - 1) j
    have q := Nat.mod_lt (D + j - 1) (show 0 < j by omega)
    obtain ⟨a, ha⟩ : ∃ a, a = (D + j - 1) / j := ⟨_, rfl⟩
    rw [← ha] at p
    have a2 : 2 ≤ a := by
      apply Nat.le_of_not_lt; intro h
      have : j * a ≤ j * 1 := Nat.mul_le_mul_left j (by omega)
      omega
    have n1 := order_le_pow c tr le (k := j) (a := a) (by omega)
    have n2 := Nat.pow_lt_pow_left small (show a ≠ 0 by omega)
    rw [← Nat.pow_mul] at n2
    have key : (16 * j + 8) * a ≤ 24 * D := by
      obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
      obtain ⟨w, rfl⟩ : ∃ w, a = w + 2 := ⟨a - 2, by omega⟩
      simp only [Nat.mul_add, Nat.add_mul] at p ⊢
      have uw : 16 * u * w = 16 * (u * w) := Nat.mul_assoc _ _ _
      rw [uw]
      by_cases w0 : w = 0
      · subst w0; simp only [Nat.mul_zero] at p ⊢; omega
      · have := Nat.le_mul_of_pos_right u (show 0 < w by omega)
        omega
    have n3 := pw key
    omega
  · apply Nat.le_of_not_lt; intro small
    have n1 := order_le_pow c tr le (k := j) (a := 2) (by omega)
    have n2 := Nat.pow_lt_pow_left small (show 2 ≠ 0 by decide)
    rw [← Nat.pow_mul, show 12 * D * 2 = 24 * D by omega] at n2
    omega

/-- The leftover graphs now all have order below `2^(24 D)`. -/
def Left (G : Graph V) (c : Connected G) : Prop := Swell.Left G c ∧
  ∀ D : Nat, (∀ x y, dst c x y ≤ D) → 1 ≤ D → G.order < 2 ^ (24 * D)

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => Swell.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  refine no (t V G c tr ⟨l, fun D le D1 => Nat.lt_of_not_le fun size => ?_⟩)
  obtain ⟨r⟩ : Nonempty V := Classical.byContradiction fun e => by
    have : G.order = 0 := by
      unfold Graph.order
      cases h : G.verts with
      | nil => rfl
      | cons x _ => exact (e ⟨x⟩).elim
    have := Nat.pow_pos (n := 24 * D) (show 0 < 2 by decide); omega
  exact no (large c (tr r) le D1 size)
end Steep
#print axioms Steep.steep
#print axioms Steep.large
#print axioms Steep.frontier
