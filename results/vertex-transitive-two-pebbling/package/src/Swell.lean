import Aim
import Rest
/- **Large order, every diameter.** One growth constant, no degree condition and no bound on the diameter. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow Pile Ride Heap Aim
namespace Swell
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sums over rounds -/
def sm (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sm f n + f n

theorem sm_le {f g : Nat → Nat} : ∀ {n}, (∀ m, m < n → f m ≤ g m) → sm f n ≤ sm g n
  | 0, _ => Nat.le_refl _
  | n+1, h => Nat.add_le_add (sm_le fun m l => h m (by omega)) (h n (by omega))

theorem sm_mem {f : Nat → Nat} : ∀ {n m}, m < n → f m ≤ sm f n
  | n+1, m, h => by
    show f m ≤ sm f n + f n
    by_cases k : m = n
    · rw [k]; omega
    · have := sm_mem (f := f) (n := n) (m := m) (by omega); omega

theorem sm_total {α : Type} (xs : List α) (f : Nat → α → Nat) : ∀ n, (total xs fun w => sm (fun m => f m w) n) = sm (fun m => total xs (f m)) n
  | 0 => total_zero_of_all_zero fun _ _ => rfl
  | n+1 => by
    show (total xs fun w => sm (fun m => f m w) n + f n w) = _
    rw [total_add, sm_total xs f n]; rfl

theorem quarter {E : Nat} : ∀ n, 24 * 4 ^ n * sm (fun m => E / (32 * 4 ^ m)) n + E ≤ 4 ^ n * E
  | 0 => by simp [sm]
  | n+1 => by
    have ih := quarter (E := E) n
    have d : 32 * 4 ^ n * (E / (32 * 4 ^ n)) ≤ E := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    show 24 * 4 ^ (n+1) * (sm (fun m => E / (32 * 4 ^ m)) n + E / (32 * 4 ^ n)) + E ≤ 4 ^ (n+1) * E
    obtain ⟨y, hy⟩ : ∃ y, y = E / (32 * 4 ^ n) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = sm (fun m => E / (32 * 4 ^ m)) n := ⟨_, rfl⟩
    rw [← hy] at d ⊢; rw [← hs] at ih ⊢
    rw [Nat.pow_succ]
    obtain ⟨P, hP⟩ : ∃ P, P = 4 ^ n := ⟨_, rfl⟩
    rw [← hP] at ih d ⊢
    have e1 : 24 * (P * 4) * (s + y) = 4 * (24 * P * s) + 3 * (32 * P * y) := by
      rw [Nat.mul_add, show 24 * (P * 4) * s = 4 * (24 * P * s) by ac_rfl, show 24 * (P * 4) * y = 24 * 4 * (P * y) by ac_rfl,
        show 32 * P * y = 32 * (P * y) from Nat.mul_assoc _ _ _]; omega
    have e2 : P * 4 * E = 4 * (P * E) := by ac_rfl
    rw [e1, e2]; omega

theorem halves {E : Nat} : ∀ n, 16 * 2 ^ n * sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) n + E ≤ 2 ^ n * E
  | 0 => by simp [sm]
  | n+1 => by
    have ih := halves (E := E) n
    have d : 32 * 4 ^ n * (E / (32 * 4 ^ n)) ≤ E := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    show 16 * 2 ^ (n+1) * (sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) n + 2 ^ n * (E / (32 * 4 ^ n))) + E ≤ 2 ^ (n+1) * E
    obtain ⟨y, hy⟩ : ∃ y, y = E / (32 * 4 ^ n) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) n := ⟨_, rfl⟩
    rw [← hy] at d ⊢; rw [← hs] at ih ⊢
    rw [show 4 ^ n = 2 ^ n * 2 ^ n by rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]] at d
    rw [Nat.pow_succ]
    obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ n := ⟨_, rfl⟩
    rw [← hP] at ih d ⊢
    have e1 : 16 * (P * 2) * (s + P * y) = 2 * (16 * P * s) + 32 * (P * P) * y := by
      rw [Nat.mul_add, show 16 * (P * 2) * s = 2 * (16 * P * s) by ac_rfl, show 16 * (P * 2) * (P * y) = 16 * 2 * (P * P * y) by ac_rfl,
        Nat.mul_assoc 32]
    have e2 : P * 2 * E = 2 * (P * E) := by ac_rfl
    rw [e1, e2]; omega

/-! ### Numbers for one stage -/
theorem grow_step {i m p E ρ s : Nat} (hρ : ρ = 2 ^ m * i) (i1 : 1 ≤ i) (p1 : 1 ≤ p) (mu : E / (32 * 4 ^ m) ≤ p * 2 ^ (16 * ρ))
    (hs : s ≤ 2 ^ (11 * i) * E + 2 ^ (m+1) * i * (p * 2 ^ (16 * ρ))) : s ≤ 2 ^ (11 * (2 * ρ)) * (p * 2 ^ (12 * ρ)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = p * 2 ^ (16 * ρ) := ⟨_, rfl⟩
  rw [← hQ] at mu hs
  have Q1 : 1 ≤ Q := by rw [hQ]; exact Nat.mul_pos p1 (Nat.pow_pos (by decide))
  have i2 : i ≤ ρ := by rw [hρ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have mρ : m + 1 ≤ ρ := Nat.le_trans (lin m) (by rw [hρ]; exact Nat.le_mul_of_pos_right _ i1)
  have e1 : E ≤ 2 ^ (2 * m + 6) * Q := by
    have pos : 0 < 32 * 4 ^ m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have a := Nat.lt_mul_div_succ E pos
    have b := Nat.mul_le_mul_left (32 * 4 ^ m) (show E / (32 * 4 ^ m) + 1 ≤ 2 * Q by omega)
    refine Nat.le_trans (Nat.le_of_lt a) (Nat.le_trans b (Nat.le_of_eq ?_))
    rw [Nat.pow_add, Nat.pow_mul, show (2:Nat) ^ 2 = 4 from rfl, show (2:Nat) ^ 6 = 32 * 2 from rfl]; ac_rfl
  have e2 : 2 ^ (11 * i) * E ≤ 2 ^ (13 * ρ + 4) * Q := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ e1) ?_
    rw [← Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.mul_le_mul_right _ (pw (by omega))
  have e3 : 2 ^ (m+1) * i * Q ≤ 2 ^ (13 * ρ + 4) * Q := by
    refine Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq (show 2 ^ (m+1) * i = 2 * ρ by rw [Nat.pow_succ, hρ]; ac_rfl)) ?_)
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (lin (2 * ρ)) (pw (by omega)))
  have e4 : 2 ^ (13 * ρ + 5) * Q ≤ 2 ^ (11 * (2 * ρ)) * (p * 2 ^ (12 * ρ)) := by
    rw [hQ, Nat.mul_left_comm, Nat.mul_left_comm _ p, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.mul_le_mul_left _ (pw (by omega))
  rw [Nat.pow_succ (m := 13 * ρ + 4)] at e4
  have : 2 ^ (13 * ρ + 4) * 2 * Q = 2 * (2 ^ (13 * ρ + 4) * Q) := by ac_rfl
  omega

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat}

theorem ball_zero (c : Connected G) : ball c 0 r = 1 := by
  have : ball c 0 r = sites G fun u => u = r := by
    unfold ball; congr 1; funext u; apply propext
    refine ⟨fun l => dst_zero c (Nat.le_zero.mp l), fun e => ?_⟩
    subst e; exact (Prepub.Demand.metric c u u).2 0 (.refl u)
  rw [this, sites_eq]

theorem crowd_mono (c : Connected G) {X Y : V → Prop} {i ℓ : Nat} {g g' : Board V} (sub : ∀ v, Y v → X v) (le : ∀ w, g' w ≤ g w) (v : V) :
    Heap.crowd c X i ℓ g' v ≤ Heap.crowd c Y i ℓ g v := by
  classical
  unfold Heap.crowd
  refine total_le_total fun w _ => ?_
  by_cases k : Near c X i ℓ w v
  · have : Near c Y i ℓ w v := k.imp id fun ⟨u, n, a, b, d, q⟩ => ⟨u, n, a, fun z => b (sub _ z), d, q.mono fun x z y => z (sub x y)⟩
    rw [ite_eq_left k, ite_eq_left this]; exact le w
  · rw [ite_eq_right k]; exact Nat.zero_le _

theorem union (F : Nat → V → Prop) : ∀ n, sites G (fun v => ∃ m, m < n ∧ F m v) ≤ sm (fun m => sites G (F m)) n
  | 0 => Nat.le_of_eq (total_zero_of_all_zero fun v _ => by simp)
  | n+1 => by
    refine Nat.le_trans (Nat.le_trans (sites_mono (q := fun v => (∃ m, m < n ∧ F m v) ∨ F n v) fun v ⟨m, a, b⟩ => ?_) (sites_or _ _))
      (Nat.add_le_add_right (union F n) _)
    by_cases k : m = n
    · exact .inr (k ▸ b)
    · exact .inl ⟨m, by omega, b⟩

/-- **No crowd, then win.** -/
theorem through (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D)
    (grow : ∀ j, 1 ≤ j → j ≤ D → 2 ^ (37 * j) ≤ ball c j r) {i M E : Nat} {B H g : Board V} {X : V → Prop} (i1 : 1 ≤ i) (iD : i < D)
    (across : D ≤ 2 ^ (M+1) * i) (short : ∀ m, m < M + 1 → 2 ^ m * i ≤ D)
    (occ : ∀ u, ¬ X u → 1 ≤ H u) (cov : CoversDist G B (addBoard H (scale (2 ^ i) g)))
    (size : sites G X ≤ 2 ^ (11 * i + 1) * E) (keep : 24 * E ≤ 24 * mass G g + E) (e1 : 4096 ≤ E) (e2 : 2 ^ (6 * i) ≤ E) (e3 : E ≤ 2 * 4 ^ D)
    (thin : ∀ m, m < M + 1 → ∀ v, Heap.crowd c X i (2 ^ (m+1) * i) g v ≤ 2 ^ (16 * (2 ^ m * i))) : Delivers G B r 2 := by
  classical
  obtain ⟨K⟩ := kit c tr
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (11 * i + 1) * E := ⟨_, rfl⟩
  rw [← hZ] at size
  have EZ : 2 * E ≤ Z := by rw [hZ]; exact Nat.mul_le_mul_right _ (pw (show 1 ≤ 11 * i + 1 by omega))
  have Z1 : 1 ≤ Z := by omega
  -- the root radius `k`
  have kD : Z * Z * 2 ^ (8 * D) ≤ ball c D r := by
    have a : Z ≤ 2 ^ (13 * D + 2) := by
      rw [hZ]; refine Nat.le_trans (Nat.mul_le_mul_left _ e3) ?_
      rw [show 2 * 4 ^ D = 2 ^ (2 * D + 1) by rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm], ← Nat.pow_add]
      exact pw (by omega)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul a a)) (Nat.le_trans ?_ (grow D (by omega) (Nat.le_refl _)))
    rw [← Nat.pow_add, ← Nat.pow_add]; exact pw (by omega)
  obtain ⟨k, Pk, lowk⟩ := nat_least (fun k => Z * Z * 2 ^ (8 * k) ≤ ball c k r) ⟨D, kD⟩
  have kle : k ≤ D := Nat.le_of_not_lt fun a => lowk D a kD
  have ZZ : Z ≤ Z * Z := Nat.le_mul_of_pos_left _ Z1
  have k1 : 1 ≤ k := by
    apply Nat.pos_of_ne_zero; intro e; subst e
    rw [ball_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at Pk; omega
  have Ek : 2 ^ (2 * k + 5) ≤ E := by
    by_cases one : k ≤ 3
    · exact Nat.le_trans (pw (show 2 * k + 5 ≤ 12 by omega)) e1
    apply Nat.le_of_not_lt; intro small
    have a := Nat.lt_of_not_le (lowk (k-1) (by omega))
    have g := grow (k-1) (by omega) (by omega)
    have z4 : Z ≤ 2 * (E * E * E) := by
      rw [hZ, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      refine Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right E (Nat.le_trans ?_ (Nat.mul_le_mul e2 e2)))
      rw [← Nat.pow_add]; exact pw (by omega)
    have s2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt small) (Nat.le_of_lt small)) (Nat.le_of_lt small)
    rw [← Nat.pow_add, ← Nat.pow_add] at s2
    have z5 : Z ≤ 2 ^ (6 * k + 16) := by
      refine Nat.le_trans z4 (Nat.le_trans (Nat.mul_le_mul_left 2 s2) (Nat.le_of_eq ?_))
      rw [Nat.mul_comm 2, ← Nat.pow_succ]; congr 1; omega
    have a' := Nat.lt_of_le_of_lt g (Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right _ (Nat.mul_le_mul z5 z5)))
    rw [← Nat.pow_add, ← Nat.pow_add] at a'
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp a'
    omega
  -- the landing radius `l`
  have Lk : 2 ^ (2 * k + 4 * k) ≤ ball c k r :=
    Nat.le_trans (Nat.le_trans (pw (by omega)) (Nat.le_mul_of_pos_left _ (Nat.mul_pos Z1 Z1))) Pk
  obtain ⟨l, Pl, lowl⟩ := nat_least (fun l => 2 ^ (2 * k + 4 * l) ≤ ball c l r) ⟨k, Lk⟩
  have lk : l ≤ k := Nat.le_of_not_lt fun a => lowl k a Lk
  have l1 : 1 ≤ l := by
    apply Nat.pos_of_ne_zero; intro e; subst e
    rw [ball_zero] at Pl
    have := pw (show 1 ≤ 2 * k + 4 * 0 by omega); omega
  have lowb : low c l r ≤ 2 ^ (6 * k) := by
    have a := Nat.lt_of_not_le (lowl (l-1) (by omega))
    have i : low c l r ≤ ball c (l-1) r := sites_mono fun u i => by omega
    have := pw (show 2 * k + 4 * (l-1) ≤ 6 * k by omega)
    omega
  obtain ⟨N, crossN, shortN⟩ := rounds l1 (Nat.le_trans lk kle)
  have sq : ∀ {a b : Nat}, a * a ≤ b * b → a ≤ b := fun h => Nat.le_of_not_lt fun z => by
    have := Nat.mul_lt_mul_of_lt_of_le z (Nat.le_of_lt z) (by omega); omega
  have pos : ∀ (m a : Nat), a ≤ 2 ^ m * a := fun m a => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  obtain ⟨t, tk, inn, tw⟩ := target K tr (k := k) (l := l) (M := N+1) size l1
    (by
      refine Nat.le_trans ?_ Pk
      refine Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left Z lowb)) ?_
      rw [Nat.mul_left_comm, show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]
      exact Nat.mul_le_mul ZZ (pw (by omega)))
    (fun m _ d => by
      refine Nat.le_trans ?_ Pk
      rw [Nat.mul_comm]; exact Nat.mul_le_mul ZZ (pw (by omega)))
    (fun m h d => by
      apply sq
      have a := ball_mono (c := c) (r := r) (Nat.le_of_lt d)
      have b := grow (2 ^ m * l) (Nat.le_trans l1 (pos m l)) (shortN m h)
      refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul (Nat.le_mul_of_pos_right (Z * Z) (Nat.pow_pos (n := 8 * k) (show 0 < 2 by decide)))
        (pw (show 3 * (2 ^ m * l) + 4 + (3 * (2 ^ m * l) + 4) ≤ 37 * (2 ^ m * l) by have := pos m l; omega)))) (Nat.mul_le_mul (Nat.le_trans Pk a) b)
      rw [Nat.pow_add 2 (3 * (2 ^ m * l) + 4) (3 * (2 ^ m * l) + 4)]
      generalize 2 ^ (3 * (2 ^ m * l) + 4) = W
      ac_rfl)
  -- deliveries
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * 2 ^ k * 2 ^ l := ⟨_, rfl⟩
  have q1 : q = 2 ^ (k + l + 1) := by rw [hq, Nat.pow_succ, Nat.pow_add]; ac_rfl
  have q2 : 16 * q ≤ E := by
    refine Nat.le_trans ?_ Ek
    rw [q1, show 16 = 2 ^ 4 from rfl, ← Nat.pow_add]; exact pw (by omega)
  obtain ⟨H', ℓ, cv, lm, lon, same⟩ := Flow.deliver c (q := q) (H := H) (g := g) (X := X) (T := fun v => dst c t v ≤ l ∧ ¬ X v) occ (fun _ h => h.2)
    (fun F g' sF gl gm => by
      refine link K tr i1 l1 (fun x y => Nat.le_trans (le x y) across) (fun x y => Nat.le_trans (le x y) crossN)
        (fun m h v => Nat.le_trans (crowd_mono c (fun _ z => z) gl v) (thin m h v)) (by omega) (fun m h => ?_) tw (fun m h => ?_) fun v a b => ⟨a, b⟩
      · have s := sites_or (G := G) X F
        have b := grow (2 ^ m * i) (Nat.le_trans i1 (pos m i)) (short m h)
        have s2 : sites G (fun v => X v ∨ F v) ≤ 2 ^ (11 * i + 3) * mass G g' := by
          have a : 2 ^ (11 * i + 1) * E ≤ 2 ^ (11 * i + 1) * (2 * mass G g') := Nat.mul_le_mul_left _ (by omega)
          have e : 2 ^ (11 * i + 3) * mass G g' = 2 * (2 ^ (11 * i + 1) * (2 * mass G g')) := by
            rw [show 11 * i + 3 = 11 * i + 1 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; ac_rfl
          rw [e]; omega
        refine Nat.le_trans (Nat.mul_le_mul_left _ s2) ?_
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (pw (by have := pos m i; omega)) b)
      · apply sq
        have a := ball_mono (c := c) (r := r) (pos m l)
        have b := grow (2 ^ m * l) (Nat.le_trans l1 (pos m l)) (shortN m h)
        have f : 2 ^ (3 * (2 ^ m * l) + 4) * sites G F ≤ 2 ^ (3 * (2 ^ m * l) + 4 + (k + l + 1)) := by
          rw [Nat.pow_add 2 (3 * (2 ^ m * l) + 4) (k + l + 1), ← q1]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt sF)
        refine Nat.le_trans (Nat.mul_le_mul f f) (Nat.le_trans ?_ (Nat.mul_le_mul (Nat.le_trans Pl a) b))
        rw [← Nat.pow_add, ← Nat.pow_add]; exact pw (by have := pos m l; omega))
  obtain ⟨A, ra, et⟩ := covers_delivers (Odd.covers_trans cov cv) (fold c t (q := 2 * 2 ^ k) l H' ℓ (fun v n => by
      have := lon v n
      exact ⟨this.1, by rw [same v this]; exact occ v this.2⟩)
    (fun v d => by rw [same v ⟨Nat.le_of_lt d, inn v d⟩]; exact occ v (inn v d)) (by rw [lm, hq]; exact Nat.le_refl _))
  obtain ⟨A1, r1, f1⟩ := delivers_of_walkLen G (k := 2) (B := A) (Prepub.Demand.metric c t r).1
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by
      show dst c t r ≤ k
      rw [dst_symm]; exact tk))) et)
  exact ⟨A1, reach_trans ra r1, f1⟩

/-- **One stage.** Either the board wins, or the tokens can be exchanged for fewer, more valuable ones. -/
theorem stage (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D)
    (grow : ∀ j, 1 ≤ j → j ≤ D → 2 ^ (37 * j) ≤ ball c j r) {B : Board V} (bad : ¬ Delivers G B r 2)
    {i : Nat} {H g : Board V} {X : V → Prop} (i1 : 1 ≤ i) (occ : ∀ u, ¬ X u → 1 ≤ H u)
    (cov : CoversDist G B (addBoard H (scale (2 ^ i) g))) (size : sites G X ≤ 2 ^ (11 * i) * mass G g)
    (e1 : 4096 ≤ mass G g) (e2 : 2 ^ (6 * i) ≤ mass G g) (e3 : mass G g ≤ 2 * 4 ^ D) :
    i < D ∧ ∃ (i' : Nat) (H' g' : Board V) (X' : V → Prop), i + 1 ≤ i' ∧ (∀ u, ¬ X' u → 1 ≤ H' u) ∧
      CoversDist G B (addBoard H' (scale (2 ^ i') g')) ∧ sites G X' ≤ 2 ^ (11 * i') * mass G g' ∧
      4096 ≤ mass G g' ∧ 2 ^ (6 * i') ≤ mass G g' ∧ mass G g' ≤ 2 * 4 ^ D := by
  classical
  have iD : i < D := by
    apply Nat.lt_of_not_le; intro Di
    obtain ⟨g', _, _, cv⟩ := merge c (j := i) (x := r) 2 g (by
      have : (total G.verts fun w => if dst c w r ≤ i then g w else 0) = mass G g :=
        total_congr fun w _ => ite_eq_left (Nat.le_trans (le w r) Di)
      rw [this]; omega)
    refine bad (covers_delivers (Odd.covers_trans cov (coversDist_add G (cle (A := H) fun _ => Nat.le_refl _) cv)) ⟨_, .refl _, ?_⟩)
    simp [addBoard, single]; omega
  refine ⟨iD, ?_⟩
  obtain ⟨M, across, short⟩ := rounds i1 (Nat.le_of_lt iD)
  obtain ⟨E, hE⟩ : ∃ E, E = mass G g := ⟨_, rfl⟩
  have alt := fun m => piles c (i := i) (ℓ := 2 ^ (m+1) * i) (θ := 2 ^ (16 * (2 ^ m * i))) (q := 2 ^ (14 * (2 ^ m * i))) (μ := E / (32 * 4 ^ m))
    (H := H) (g := g) (X := X) occ (by
      have e : 2 ^ (m+1) * i = 2 * (2 ^ m * i) := by rw [Nat.pow_succ]; ac_rfl
      rw [e, ← Nat.pow_add]; exact pw (by omega)) (Nat.pow_pos (by decide))
  by_cases adv : ∃ m, m < M + 1 ∧ ∃ (p : Nat) (b H' : Board V) (F : V → Prop), 1 ≤ p ∧ E / (32 * 4 ^ m) ≤ p * 2 ^ (16 * (2 ^ m * i)) ∧
      p * 2 ^ (16 * (2 ^ m * i)) ≤ mass G g ∧ mass G b = p ∧ sites G F ≤ 2 ^ (m+1) * i * (p * 2 ^ (16 * (2 ^ m * i))) ∧
      (∀ u, ¬ F u → H' u = H u) ∧ CoversDist G (addBoard H (scale (2 ^ i) g)) (addBoard H' (scale (2 ^ (14 * (2 ^ m * i))) b))
  · obtain ⟨m, _, p, b, H', F, p1, mu, pE, bm, sF, same, cv⟩ := adv
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 ^ m * i := ⟨_, rfl⟩
    have iρ : i ≤ ρ := by rw [hρ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have sX := sites_or (G := G) X F
    rw [← hρ] at mu pE sF cv
    have gm : mass G (scale (2 ^ (12 * ρ)) b) = p * 2 ^ (12 * ρ) := by unfold mass scale; rw [scale_right]; exact congrArg (· * _) bm
    refine ⟨2 * ρ, H', scale (2 ^ (12 * ρ)) b, fun u => X u ∨ F u, by omega, fun u k => ?_, Odd.covers_trans cov (Odd.covers_trans cv (cle fun v => ?_)), ?_, ?_, ?_, ?_⟩
    · rw [same u fun z => k (.inr z)]; exact occ u fun z => k (.inl z)
    · show H' v + b v * 2 ^ (12 * ρ) * 2 ^ (2 * ρ) ≤ H' v + b v * 2 ^ (14 * ρ)
      rw [Nat.mul_assoc, ← Nat.pow_add, show 12 * ρ + 2 * ρ = 14 * ρ by omega]; exact Nat.le_refl _
    · rw [gm]; exact grow_step hρ i1 p1 mu (Nat.le_trans sX (Nat.add_le_add (by rw [hE]; exact size) sF))
    · rw [gm]; exact Nat.le_trans (pw (show 12 ≤ 12 * ρ by omega)) (Nat.le_mul_of_pos_left _ p1)
    · rw [gm]; exact Nat.le_trans (pw (show 6 * (2 * ρ) ≤ 12 * ρ by omega)) (Nat.le_mul_of_pos_left _ p1)
    · rw [gm]; exact Nat.le_trans (Nat.mul_le_mul_left p (pw (show 12 * ρ ≤ 16 * ρ by omega))) (Nat.le_trans pE e3)
  -- otherwise nothing is crowded at any length
  exfalso
  have ex : ∀ m, ∃ (gF : Board V × (V → Prop)), m < M + 1 → (∀ w, gF.1 w ≤ g w) ∧ mass G g ≤ mass G gF.1 + E / (32 * 4 ^ m) ∧
      sites G gF.2 ≤ 2 ^ (m+1) * i * (E / (32 * 4 ^ m)) ∧
      ∀ v, Heap.crowd c (fun u => X u ∨ gF.2 u) i (2 ^ (m+1) * i) gF.1 v < 2 ^ (16 * (2 ^ m * i)) := by
    intro m
    by_cases h : m < M + 1
    · rcases alt m with ⟨p, b, H', F, z⟩ | ⟨g', F, z⟩
      · exact (adv ⟨m, h, p, b, H', F, z⟩).elim
      · exact ⟨(g', F), fun _ => z⟩
    · exact ⟨(g, X), fun z => (h z).elim⟩
  let gs : Nat → Board V := fun m => (Classical.choose (ex m)).1
  let Fs : Nat → V → Prop := fun m => (Classical.choose (ex m)).2
  have spec := fun m (h : m < M + 1) => Classical.choose_spec (ex m) h
  let g' : Board V := fun w => g w - sm (fun m => g w - gs m w) (M+1)
  have lost : mass G g ≤ mass G g' + sm (fun m => E / (32 * 4 ^ m)) (M+1) := by
    have a : mass G g ≤ mass G g' + total G.verts fun w => sm (fun m => g w - gs m w) (M+1) := by
      unfold mass; rw [← total_add]; exact total_le_total fun w _ => by show g w ≤ g w - _ + _; omega
    rw [sm_total G.verts (fun m w => g w - gs m w)] at a
    refine Nat.le_trans a (Nat.add_le_add_left (sm_le fun m h => ?_) _)
    have s := spec m h
    have : (total G.verts fun w => g w - gs m w) + mass G (gs m) = mass G g := by
      unfold mass; rw [← total_add]; exact total_congr fun w _ => by have := s.1 w; show g w - gs m w + gs m w = g w; have : gs m w ≤ g w := s.1 w; omega
    have := s.2.1
    have e : mass G (gs m) = mass G (Classical.choose (ex m)).1 := rfl
    omega
  have g1 : ∀ m, m < M + 1 → ∀ w, g' w ≤ gs m w := fun m h w => by
    have : g w - gs m w ≤ sm (fun m => g w - gs m w) (M+1) := sm_mem (f := fun m => g w - gs m w) h
    show g w - _ ≤ _; omega
  have q := quarter (E := E) (M+1)
  have hv := halves (E := E) (M+1)
  have four : 0 < 4 ^ (M+1) := Nat.pow_pos (by decide)
  have two : 0 < 2 ^ (M+1) := Nat.pow_pos (by decide)
  refine bad (through c tr le grow (M := M) (E := E) (H := H) (g := g') (X := fun u => X u ∨ ∃ m, m < M + 1 ∧ Fs m u) i1 iD across short
    (fun u k => occ u fun z => k (.inl z)) (Odd.covers_trans cov (cle fun v => ?_)) ?_ ?_ (by omega) (by rw [hE]; exact e2) (by rw [hE]; exact e3) fun m h v => ?_)
  · show H v + g' v * 2 ^ i ≤ H v + g v * 2 ^ i
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  · have u1 := sites_or (G := G) X fun u => ∃ m, m < M + 1 ∧ Fs m u
    have u2 := union (G := G) Fs (M+1)
    have u3 : sm (fun m => sites G (Fs m)) (M+1) ≤ 2 * i * sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) (M+1) := by
      have go : ∀ n, n ≤ M + 1 → sm (fun m => sites G (Fs m)) n ≤ 2 * i * sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) n := by
        intro n
        induction n with
        | zero => exact fun _ => Nat.zero_le _
        | succ n ih =>
          intro h
          have a := ih (by omega)
          have b := (spec n (by omega)).2.2.1
          show sm (fun m => sites G (Fs m)) n + sites G (Fs n) ≤ 2 * i * (sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) n + 2 ^ n * (E / (32 * 4 ^ n)))
          rw [Nat.mul_add]
          refine Nat.add_le_add a (Nat.le_trans b (Nat.le_of_eq ?_))
          rw [Nat.pow_succ]; ac_rfl
      exact go _ (Nat.le_refl _)
    obtain ⟨s, hs⟩ : ∃ s, s = sm (fun m => 2 ^ m * (E / (32 * 4 ^ m))) (M+1) := ⟨_, rfl⟩
    rw [← hs] at u3 hv
    have s16 : 16 * s ≤ E := by
      refine Nat.le_of_mul_le_mul_left (show 2 ^ (M+1) * (16 * s) ≤ 2 ^ (M+1) * E from ?_) two
      rw [show 2 ^ (M+1) * (16 * s) = 16 * 2 ^ (M+1) * s by ac_rfl]; omega
    have i12 : i ≤ 2 ^ (11 * i) := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (lin i) (pw (by omega)))
    have f : 2 * i * s ≤ 2 ^ (11 * i) * E := by
      rw [show 2 * i * s = i * (2 * s) by ac_rfl]; exact Nat.mul_le_mul i12 (by omega)
    rw [← hE] at size
    have e : 2 ^ (11 * i + 1) * E = 2 * (2 ^ (11 * i) * E) := by rw [Nat.pow_succ]; ac_rfl
    rw [e]; omega
  · obtain ⟨s, hs⟩ : ∃ s, s = sm (fun m => E / (32 * 4 ^ m)) (M+1) := ⟨_, rfl⟩
    rw [← hs] at q lost
    have : 24 * s ≤ E := by
      refine Nat.le_of_mul_le_mul_left (show 4 ^ (M+1) * (24 * s) ≤ 4 ^ (M+1) * E from ?_) four
      rw [show 4 ^ (M+1) * (24 * s) = 24 * 4 ^ (M+1) * s by ac_rfl]; omega
    omega
  · refine Nat.le_trans (crowd_mono c (Y := fun u => X u ∨ Fs m u) (fun u z => z.imp id fun k => ⟨m, h, k⟩) (g1 m h) v) (Nat.le_of_lt ((spec m h).2.2.2 v))

/-- **Exponential growth wins, at every diameter.** -/
theorem swell (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (grow : ∀ j, 1 ≤ j → j ≤ D → 2 ^ (37 * j) ≤ ball c j r) : HasGlobal2PP G c := by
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
  have g1 := grow 1 (Nat.le_refl _) D1
  have b1 : ball c 1 r ≤ d + 1 := by rw [hd]; exact ball_one c r
  have big : 10000 ≤ d + 1 := Nat.le_trans (Nat.le_trans (show 10000 ≤ 2 ^ (37 * 1) by decide) g1) b1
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
  have climb : ∀ n, ∃ (i : Nat) (H g : Board V) (X : V → Prop), n + 1 ≤ i ∧ (∀ u, ¬ X u → 1 ≤ H u) ∧
      CoversDist G B (addBoard H (scale (2 ^ i) g)) ∧ sites G X ≤ 2 ^ (11 * i) * mass G g ∧
      4096 ≤ mass G g ∧ 2 ^ (6 * i) ≤ mass G g ∧ mass G g ≤ 2 * 4 ^ D := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, H0, g0, fun v => H0 v = 0, Nat.le_refl _, fun u k => Nat.pos_of_ne_zero k, cle fun v => ?_, ?_, by omega, by rw [g0m]; exact Nat.le_trans (by decide : 2 ^ (6 * 1) ≤ 4096) (by omega), by omega⟩
      · show B v - g0 v * 2 + g0 v * 2 ≤ B v
        have : g0 v ≤ B v / 2 := g0l v
        omega
      · rw [g0m]; exact Nat.le_trans ζ2 (Nat.mul_le_mul_right z (by decide))
    | succ n ih =>
      obtain ⟨i, H, g, X, ni, occ, cov, size, e1, e2, e3⟩ := ih
      obtain ⟨_, i', H', g', X', a, rest⟩ := stage c tr le grow bad (by omega) occ cov size e1 e2 e3
      exact ⟨i', H', g', X', by omega, rest⟩
  obtain ⟨i, H, g, X, ni, occ, cov, size, e1, e2, e3⟩ := climb D
  have := (stage c tr le grow bad (by omega) occ cov size e1 e2 e3).1
  omega

/-- **B1 for every diameter.** Order at least `2^(74 D)` forces two-pebbling. -/
theorem large (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (size : 2 ^ (74 * D) ≤ G.order) : HasGlobal2PP G c := by
  refine swell c tr le D1 fun j j1 jD => ?_
  apply Nat.le_of_not_lt; intro small
  have p := Nat.div_add_mod (D + j - 1) j
  have q := Nat.mod_lt (D + j - 1) (show 0 < j by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = (D + j - 1) / j := ⟨_, rfl⟩
  rw [← ha] at p
  have a0 : a ≠ 0 := fun e => by rw [e] at p; omega
  have n1 := order_le_pow c tr le (k := j) (a := a) (by omega)
  have n2 := Nat.pow_lt_pow_left small a0
  rw [← Nat.pow_mul] at n2
  have n3 : 2 ^ (37 * j * a) ≤ 2 ^ (74 * D) := pw (by rw [Nat.mul_assoc]; omega)
  omega

/-- The leftover graphs now all have order below `2^(74 D)`. -/
def Left (G : Graph V) (c : Connected G) : Prop := Inward.Left G c ∧
  ∀ D : Nat, (∀ x y, dst c x y ≤ D) → 1 ≤ D → G.order < 2 ^ (74 * D)

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => Inward.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  refine no (t V G c tr ⟨l, fun D le D1 => Nat.lt_of_not_le fun size => ?_⟩)
  obtain ⟨r⟩ : Nonempty V := Classical.byContradiction fun e => by
    have : G.order = 0 := by
      unfold Graph.order
      cases h : G.verts with
      | nil => rfl
      | cons x _ => exact (e ⟨x⟩).elim
    have := Nat.pow_pos (n := 74 * D) (show 0 < 2 by decide); omega
  exact no (large c (tr r) le D1 size)
end Swell
#print axioms Swell.swell
#print axioms Swell.large
#print axioms Swell.frontier
