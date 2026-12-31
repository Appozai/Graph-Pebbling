import Flux

open scoped BigOperators
open PaperL2.Flux

namespace PaperL2.Adaptive

/-! ## Adaptive weights, dyadic exchange, opposite-set bounds, and half-block tests -/

section Weights
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Safe (G : SimpleGraph V) (w : Board V) : Prop :=
  ∀ i j, G.Adj i j → w j ≤ 2 * w i

omit [Fintype V] [DecidableEq V] in
theorem safe_lesser {f g : Board V} (sf : Safe G f) (sg : Safe G g) (m n : Nat) :
    Safe G (fun i => min (m * f i) (n * g i)) := by
  intro i j e
  have a := Nat.mul_le_mul_left m (sf i j e)
  have b := Nat.mul_le_mul_left n (sg i j e)
  rw [Nat.mul_left_comm] at a b
  dsimp only; omega

theorem safe_value {w : Board V} {C : Board V} {u : V} {t : Nat}
    (sw : Safe G w) (win : Delivers G C u t) : w u * t ≤ load w C := by
  obtain ⟨E, p, hr⟩ := win
  have z := tariff G (fun i j => w i * j) (fun i => 2 * w i)
    (fun i j e n => by rw [Nat.mul_succ]; exact Nat.add_le_add_left (sw i j e) _)
    (fun i n => by rw [Nat.mul_add, Nat.mul_comm (w i) 2]) p
  exact Nat.le_trans (Nat.mul_le_mul_left _ hr) (Nat.le_trans (le_load_of_mem w E u) z)

theorem sum_charges {w p C D : Board V}
    (one : ∀ B, leBoard B C → ∀ z, 0 < D z → Solves G B z → p z ≤ load w B)
    (win : CoversDist G C D) : load p D ≤ load w C := by
  induction n : mass D generalizing C D with
  | zero =>
    have hz := mass_eq_zero_iff.mp n
    have : load p D = 0 := by simp [load, hz]
    rw [this]; exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨r, hr⟩ := positive_site (B := D) (by omega)
    rw [← addBoard_decAt_single hr] at win ⊢
    obtain ⟨A, B, sub, pay, hit⟩ := (coversDist_split G).mp win
    have l : leBoard A C := fun i => Nat.le_trans (Nat.le_add_right _ _) (sub i)
    have r' : leBoard B C := fun i => Nat.le_trans (Nat.le_add_left _ _) (sub i)
    have ha := ih (C := A) (D := decAt D r)
      (fun X hk i hi => one X (leBoard_trans hk l) i
        (by by_cases e : i = r <;> [exact e ▸ hr; simpa [decAt, e] using hi]))
      pay (by have := mass_decAt hr; omega)
    have hb := one B r' r hr ((delivers_iff_coversDist_single G).mpr hit)
    rw [load_add, single_load, Nat.mul_one]
    exact Nat.le_trans (Nat.add_le_add ha hb) (by rw [← load_add]; exact load_mono w sub)

def discounted (f g w : Board V) : Board V :=
  fun i => if w i < g i then f i else 0

theorem outside {f g w B : Board V} {u : V} {a q : Nat}
    (sf : Safe G f) (sg : Safe G g) (ha : 0 < a)
    (cap : load (discounted f g w) B ≤ a)
    (fu : a ≤ f u) (gu : q ≤ g u) (win : Delivers G B u 2) :
    q ≤ load w B := by
  let z : Board V := fun i => min (q * f i) (a * g i)
  have upper : load z B ≤ q * load (discounted f g w) B + a * load w B := by
    calc load z B = ∑ i : V, z i * B i := rfl
      _ ≤ ∑ i : V, (q * (discounted f g w i * B i) + a * (w i * B i)) :=
        Finset.sum_le_sum fun i _ => by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
          apply Nat.mul_le_mul_right
          unfold discounted z
          split
          · omega
          · next h =>
            have l := Nat.mul_le_mul_left a (Nat.le_of_not_gt h)
            omega
      _ = q * load (discounted f g w) B + a * load w B := by
        simp [load, Finset.sum_add_distrib, Finset.mul_sum]
  have lower : a * q ≤ z u := by
    have s := Nat.mul_le_mul_left q fu; rw [Nat.mul_comm q a] at s
    have t := Nat.mul_le_mul_left a gu
    unfold z; omega
  have pv := safe_value (safe_lesser sf sg q a) win
  change z u * 2 ≤ load z B at pv
  have c := Nat.mul_le_mul_left q cap; rw [Nat.mul_comm q a] at c
  exact Nat.le_of_mul_le_mul_left (by omega : a * q ≤ a * load w B) ha

def Shield (G : SimpleGraph V) (f g : Board V) (a : Nat) (P : V → Prop) : Prop :=
  ∀ v, P v → g v ≤ f v ∨ (2 * a ≤ f v ∧ ∀ u, G.Adj u v → g u < g v → P u)

theorem shield_hit {f g w C : Board V} {a : Nat} {P : V → Prop} {v : V}
    (sf : Safe G f) (sg : Safe G g) (ha : 0 < a)
    (pw : ∀ i, min (f i) (g i) ≤ w i)
    (sh : Shield G f g a P) (cap : load (discounted f g w) C ≤ a)
    (pv : P v) (win : Solves G C v) : g v ≤ load w C := by
  induction n : mass C using Nat.strongRecOn generalizing C v with
  | ind n ih =>
    rcases sh v pv with good | ⟨big, step⟩
    · have s := safe_value (safe_lesser sf sg 1 1) (t := 1) win
      simp only [Nat.one_mul, Nat.mul_one, Nat.min_eq_right good] at s
      exact Nat.le_trans s (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (pw i))
    obtain ⟨E, p, hr⟩ := win
    rcases last_entry G p hr with now | ⟨u, adj, two⟩
    · have wc := le_load_of_mem w C v
      have dc := le_load_of_mem (discounted f g w) C v
      have hl : g v ≤ w v := by
        by_contra hc; push Not at hc
        rw [show discounted f g w v = f v by simp [discounted, hc]] at dc
        have := Nat.le_mul_of_pos_right (f v) now; omega
      exact Nat.le_trans hl (Nat.le_trans (Nat.le_mul_of_pos_right _ now) wc)
    by_cases close : g u < g v
    · obtain ⟨A, B, s, m, k⟩ := (delivers_split G (a := 1) (b := 1)).mp two
      have ma : 0 < mass A := by
        obtain ⟨F, rF, hF⟩ := m
        exact Nat.lt_of_lt_of_le (Nat.le_trans hF (le_mass_of_mem F u)) (reach_mass_le G rF)
      have mb : 0 < mass B := by
        obtain ⟨F, rF, hF⟩ := k
        exact Nat.lt_of_lt_of_le (Nat.le_trans hF (le_mass_of_mem F u)) (reach_mass_le G rF)
      have tot := mass_mono s; rw [mass_add] at tot
      have ca : leBoard A C := fun i => Nat.le_trans (Nat.le_add_right _ _) (s i)
      have cb : leBoard B C := fun i => Nat.le_trans (Nat.le_add_left _ _) (s i)
      have sub := load_mono w s; rw [load_add] at sub
      have a1 := ih (mass A) (by omega) (Nat.le_trans (load_mono _ ca) cap) (step u adj close) m rfl
      have b1 := ih (mass B) (by omega) (Nat.le_trans (load_mono _ cb) cap) (step u adj close) k rfl
      have := sg u v adj; omega
    · exact outside sf sg ha cap (by have := sf u v adj; omega) (Nat.le_of_not_gt close) two

theorem shield_joint {f g w C D : Board V} {a : Nat} {P : V → Prop}
    (sf : Safe G f) (sg : Safe G g) (ha : 0 < a)
    (pw : ∀ i, min (f i) (g i) ≤ w i)
    (sh : Shield G f g a P) (cap : load (discounted f g w) C ≤ a)
    (targets : ∀ v, 0 < D v → P v) (win : CoversDist G C D) :
    load g D ≤ load w C :=
  sum_charges (fun _ l i q => shield_hit sf sg ha pw sh
    (Nat.le_trans (load_mono _ l) cap) (targets i q)) win

end Weights

/-! ## Dyadic exchange theorem -/

section Exchange
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x y r : V} {m k s t a b L : Nat} {C D : Board V} (h : Connected G)

omit [Fintype V] [DecidableEq V] in
theorem safe_cost (x : V) (u : Nat) : Safe G (fun i => u * cost h x i) := by
  intro v w e
  have g := cost_step h x e
  change u * cost h x w ≤ 2 * (u * cost h x v)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ g

theorem escape (hne : x ≠ y) (pos : 0 < a)
    (win : Delivers G (addBoard (single x a) (single y b)) r t)
    (cheap : a + L * b < L * cost h y r * t) :
    ∃ v, dist h y v + dist h v r = dist h y r ∧ cost h x v < 2 * a ∧
      cost h x v < L * cost h y v := by
  by_contra no; push Not at no
  let C0 := addBoard (single x a) (single y b)
  let f := cost h x
  let g := fun i => L * cost h y i
  let w := fun i => if i = x then 1 else g i
  let P := fun i => dist h y i + dist h i r = dist h y r
  have sf : Safe G f := by simpa [f] using safe_cost h x 1
  have sg : Safe G g := safe_cost h y L
  have pw : ∀ i, min (f i) (g i) ≤ w i := fun i => by
    by_cases e : i = x
    · subst e; simp [w, f, cost_self]
    · simp [w, e]
  have sh : Shield G f g a P := fun v pv => by
    by_cases q : g v ≤ f v
    · exact .inl q
    right
    have hlt : f v < g v := Nat.lt_of_not_ge q
    have hbig : 2 * a ≤ f v := by
      by_contra hnb; push Not at hnb
      exact Nat.not_le_of_gt hlt (no v pv (by omega))
    refine ⟨hbig, fun u adj less => ?_⟩
    have dy : dist h y u < dist h y v := by
      by_contra hc; push Not at hc
      exact Nat.not_le_of_gt less (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) hc))
    have dr : dist h u r ≤ dist h v r + 1 := by
      rw [dist_symm h u r, dist_symm h v r]; exact dist_step h r adj.symm
    have := dist_triangle h y u r
    unfold P at *; omega
  have cap : load (discounted f g w) C0 ≤ a := by
    have dx : discounted f g w x ≤ 1 := by unfold discounted; split <;> simp [f, cost_self]
    have dy : discounted f g w y = 0 := by simp [discounted, w, hne.symm]
    unfold C0
    rw [load_add, single_load, single_load, dy, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_trans (Nat.mul_le_mul_right a dx) (by simp)
  have res := shield_joint sf sg pos pw sh cap
    (D := single r t) (fun i hi => by
      by_cases e : i = r
      · subst e; simp [P, dist_self]
      · simp [single, e] at hi)
    ((delivers_iff_coversDist_single G).mp win)
  unfold C0 at res
  rw [single_load, load_add, single_load, single_load] at res
  simp only [w, g, ↓reduceIte, hne.symm, cost_self, Nat.mul_one, Nat.one_mul] at res
  exact Nat.not_le_of_gt cheap res

theorem route {v : V} (line : dist h y v + dist h v r = m)
    (sx : dist h x v ≤ k) (ratio : dist h x v + s ≤ k + dist h y v) (sm : s ≤ m) :
    Solves G (addBoard (single x (2 ^ k)) (single y (2 ^ m - 2 ^ s))) r := by
  let n := s - dist h y v
  let q := 2 ^ n
  have xcost : q * 2 ^ dist h x v ≤ 2 ^ k := by
    unfold q; rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have save : 2 ^ s ≤ q * 2 ^ dist h y v := by
    unfold q; rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have ycost : (2 ^ dist h v r - q) * 2 ^ dist h y v ≤ 2 ^ m - 2 ^ s := by
    have ht : 2 ^ dist h v r * 2 ^ dist h y v = 2 ^ m := by
      rw [← Nat.pow_add, Nat.add_comm, line]
    rw [Nat.sub_mul, ht]; omega
  have hp : Delivers G (single x (2 ^ k)) v q :=
    delivers_of_walkLen G (metric h x v).1 (by simpa [single] using xcost)
  have hz : Delivers G (single y (2 ^ m - 2 ^ s)) v (2 ^ dist h v r - q) :=
    delivers_of_walkLen G (metric h y v).1 (by simpa [single] using ycost)
  obtain ⟨B, hw, hu⟩ := (delivers_split G).mpr
    ⟨single x (2 ^ k), single y (2 ^ m - 2 ^ s), leBoard_refl _, hp, hz⟩
  have hqle : q ≤ 2 ^ dist h v r := Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  obtain ⟨E, hw', hk'⟩ := delivers_of_walkLen G (metric h v r).1 (m := 1) (C := B) (by omega)
  exact ⟨E, reach_trans G hw hw', hk'⟩

private theorem exp_le {i j : Nat} (p : 2 ^ i < 2 * 2 ^ j) : i ≤ j := by
  by_contra hc; push Not at hc
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ i by omega)
  rw [Nat.pow_succ] at e; omega

/-- **Dyadic exchange theorem:** any two-source delivery beating exchange ratio
    `L = 2^(k - s + 1)` forces a legal one-hit delivery `(2^k, 2^m - 2^s)`. -/
theorem exchange (hne : x ≠ y) (dy : dist h y r = m)
    (sk : s ≤ k) (sm : s ≤ m) (pos : 0 < a) (small : a ≤ 2 ^ k)
    (win : Delivers G (addBoard (single x a) (single y b)) r t)
    (cheap : a + 2 ^ (k - s + 1) * b < 2 ^ (k - s + 1) * 2 ^ m * t) :
    Solves G (addBoard (single x (2 ^ k)) (single y (2 ^ m - 2 ^ s))) r := by
  obtain ⟨v, eq, f, g⟩ := escape h hne pos win (L := 2 ^ (k - s + 1))
    (by simpa only [cost, dy] using cheap)
  have i : dist h x v ≤ k := exp_le (by unfold cost at f; omega)
  have j : dist h x v ≤ k - s + dist h y v := by
    unfold cost at g
    rw [← Nat.pow_add, show k - s + 1 + dist h y v = (k - s + dist h y v) + 1 by omega,
      Nat.pow_succ, Nat.mul_comm] at g
    exact exp_le g
  exact route h (eq.trans dy) i (by omega) sm

/-! ## Support-discounted forcing and two-source theorems -/

theorem marked (w : Board V) (pos : 0 < mass D)
    (cash : piK h t + 1 ≤ mass C + supportSize D)
    {q : Nat} (low : load w C < t * q) :
    ∃ U z, leBoard U C ∧ 0 < D z ∧ Solves G U z ∧ load w U < q := by
  obtain ⟨r, hr⟩ := positive_site pos
  let A := decAt (marks D) r
  have extra : Extra D A := fun i => by
    by_cases e : i = r
    · subst e; simp [A, decAt, marks, hr]
    · simp [A, decAt, marks, e]; split <;> omega
  have z : A r = 0 := by simp [A, decAt, marks, hr]
  have cnt : mass A + 1 = supportSize D := mass_decAt (by simp [marks, hr])
  have hit := (piK_spec h t).1 r (addBoard C A) (by rw [mass_add]; omega)
  by_contra no; push Not at no
  apply Nat.not_le_of_gt low
  exact hit_count_load w extra z hit fun U v sub e win =>
    no U v sub (by rcases e with rfl | pv <;> assumption) win

theorem force (hne : x ≠ y) (far : ∀ z, 0 < D z → dist h y z = m)
    (pos : 0 < mass D) (ht : 0 < t) (sk : s ≤ k) (km : k ≤ m)
    (room : 2 * (piK h t + 1) + 2 ^ s < 2 * (t * 2 ^ m + supportSize D + 2 ^ k)) :
    ∃ r, 0 < D r ∧ Solves G (addBoard (single x (2 ^ k)) (single y (2 ^ m - 2 ^ s))) r := by
  let L := 2 ^ (k - s + 1)
  have pl : 0 < L := Nat.one_le_two_pow
  have id : L * 2 ^ s = 2 * 2 ^ k := by
    unfold L; rw [← Nat.pow_add, show k - s + 1 + s = k + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  let b := piK h t + 1 - (supportSize D + 2 ^ k)
  let T := addBoard (single x (2 ^ k)) (single y b)
  let w : Board V := fun i => if i = x then 1 else L
  have cash : piK h t + 1 ≤ mass T + supportSize D := by
    unfold T; rw [mass_add, mass_single, mass_single]; unfold b; omega
  have bd : 2 * b + 2 ^ s < 2 * (t * 2 ^ m) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans sk km)
    have := Nat.le_mul_of_pos_left (2 ^ m) ht
    have : 0 < 2 ^ m := Nat.one_le_two_pow
    unfold b; omega
  have low : load w T < t * (L * 2 ^ m) := by
    unfold T; rw [load_add, single_load, single_load]
    have b1 := Nat.mul_lt_mul_of_pos_left bd pl
    rw [Nat.mul_add, id, Nat.mul_left_comm L 2, Nat.mul_left_comm L 2,
      Nat.mul_left_comm L t] at b1
    simp only [w, ↓reduceIte, hne.symm, Nat.one_mul]; omega
  obtain ⟨U, z, sub, p, win, cheap⟩ := marked h w pos cash low
  have thin : PairStock U x y := thinner (C := T)
    (fun i j k => by simp [T, addBoard, single, j, k]) sub
  have lim : U x ≤ 2 ^ k := by simpa [T, addBoard, single, hne] using sub x
  rw [pair_form hne thin] at win cheap
  unfold supply at win cheap
  rw [load_add, single_load, single_load] at cheap
  simp only [w, ↓reduceIte, hne.symm, Nat.one_mul] at cheap
  have posx : 0 < U x := by
    by_contra hx0
    have e : U x = 0 := by omega
    have p1 := safe_value (safe_cost h y L) (t := 1) win
    rw [load_add, single_load, single_load, e, Nat.mul_zero, Nat.zero_add] at p1
    simp only [cost, far z p, dist_self, Nat.pow_zero, Nat.mul_one] at p1
    omega
  exact ⟨z, p, exchange h hne (far z p) sk (Nat.le_trans sk km) posx lim
    (t := 1) win (by rw [Nat.mul_one]; exact cheap)⟩

theorem shortest_relay_solves {u v z : V} {a b m : Nat}
    (geo : dist h u v + dist h v z = m) (hsum : 2 ^ m ≤ a + b) (hcap : a < 2 ^ m) :
    Solves G (addBoard (single u a) (single v b)) z := by
  let du := dist h u v
  let dv := dist h v z
  have hmul : 2 ^ du * 2 ^ dv = 2 ^ m := by rw [← Nat.pow_add, geo]
  have hp : 0 < 2 ^ du := Nat.one_le_two_pow
  let q := a / 2 ^ du
  have hp1 : Delivers G (single u a) v q :=
    delivers_of_walkLen G (metric h u v).1 (by
      simpa [single, q, Nat.mul_comm] using Nat.mul_div_le a (2 ^ du))
  have hneed : 2 ^ dv ≤ q + b := by
    by_cases hdu : du = 0
    · have h1 : 2 ^ du = 1 := by simp [hdu]
      have : q = a := by simp [q, h1]
      have : 2 ^ dv = 2 ^ m := by rw [h1, Nat.one_mul] at hmul; exact hmul
      omega
    · have h2du : 2 ≤ 2 ^ du := by
        cases hdu' : du with
        | zero => contradiction
        | succ d' => rw [Nat.pow_succ]; have : 0 < 2 ^ d' := Nat.one_le_two_pow; omega
      have hdiv := Nat.div_add_mod a (2 ^ du)
      have hmod := Nat.mod_lt a hp
      by_cases hq0 : 2 ^ dv ≤ q
      · omega
      · by_cases hq1 : q + 1 = 2 ^ dv
        · omega
        · have hge2 : 2 ≤ 2 ^ dv - q := by omega
          have h1 : 2 ^ du * (2 ^ dv - q - 1) ≤ b - 1 := by
            have hstep : 2 ^ du * (q + 1) = 2 ^ du * q + 2 ^ du := by rw [Nat.mul_succ]
            have hprod : 2 ^ du * (2 ^ dv - q - 1) + 2 ^ du * (q + 1) = 2 ^ m := by
              rw [← Nat.mul_add, show 2 ^ dv - q - 1 + (q + 1) = 2 ^ dv by omega, hmul]
            have ha_lt : a < 2 ^ du * (q + 1) := by
              have : 2 ^ du * q + a % 2 ^ du = a := hdiv
              omega
            have hb_ge : 2 ^ du * (2 ^ dv - q - 1) < b := by omega
            omega
          have h2 : 2 * (2 ^ dv - q - 1) ≤ 2 ^ du * (2 ^ dv - q - 1) :=
            Nat.mul_le_mul_right _ h2du
          omega
  obtain ⟨B, hw, hu⟩ := (delivers_split G (r := v) (a := q) (b := b)).mpr
    ⟨single u a, single v b, leBoard_refl _, hp1,
      delivers_of_walkLen G (.refl v) (by simp [single])⟩
  have hdv_le : 2 ^ dist h v z ≤ B v := by change 2 ^ dv ≤ B v; omega
  obtain ⟨E, hw', hk'⟩ := delivers_of_walkLen G (metric h v z).1 (m := 1) (C := B) (by omega)
  exact ⟨E, reach_trans G hw hw', hk'⟩

theorem interval (hne : x ≠ y) (pos : 0 < mass D) (ht : 0 < t)
    (far : ∀ z, 0 < D z → dist h y z = m)
    (price : piK h t + 1 ≤ t * 2 ^ m + supportSize D) :
    ∃ r, 0 < D r ∧ dist h y x + dist h x r = m := by
  obtain ⟨r, p, hit⟩ := force h hne far pos ht (k := 0) (s := 0) (by decide)
    (Nat.zero_le _) (by simp only [Nat.pow_zero]; omega)
  have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨v, z, lt, _⟩ := escape h hne (a := 1) (b := 2 ^ m - 1) (t := 1) (L := 2) (by decide)
    hit (by unfold cost; rw [far r p]; omega)
  have zero : dist h x v = 0 := by
    by_contra hc
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ dist h x v by omega)
    unfold cost at lt; omega
  have eq := (dist_eq_zero_iff h).mp zero
  exact ⟨r, p, by rw [eq, z, far r p]⟩

theorem single_source_strong_target {m : Nat} (diam : HasDiam G m) (pos : 0 < mass D)
    {u : V} (thin : ∀ v, v ≠ u → C v = 0)
    (cash : piK h (mass D) + 1 ≤ mass C + supportSize D) :
    CoversDist G C D := by
  have haux : ∀ (t0 : Nat) (n : Nat) (c : Nat) (E : Board V),
      mass E = n → 0 < t0 →
      piK h t0 + 1 + n * 2 ^ m ≤ t0 * 2 ^ m + supportSize E + c →
      CoversDist G (single u c) E := by
    intro t0 n
    induction n with
    | zero =>
      intro c E hn _ _
      exact ⟨single u c, .refl _, fun v => by have := mass_eq_zero_iff.mp hn v; omega⟩
    | succ n ih =>
      intro c E hn ht0 hinv
      by_cases hnear : ∃ z, 0 < E z ∧ dist h u z < m
      · obtain ⟨z, hz, hlt⟩ := hnear
        have hm1 : 1 ≤ m := by omega
        have hhalf : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
          have := Nat.pow_succ 2 (m - 1)
          rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hm1] at this; omega
        have h1pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
        have hcost : 2 ^ dist h u z ≤ 2 ^ (m - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hcz : 2 ^ (m - 1) ≤ c := by
          have hfl := stack_floor h diam t0
          have hsz : supportSize E ≤ n + 1 := hn ▸ supportSize_le_mass E
          have h1 : n * 2 ^ m + 2 ^ m = (n + 1) * 2 ^ m := by rw [Nat.succ_mul]
          have h2 : n ≤ n * 2 ^ (m - 1) := Nat.le_mul_of_pos_right n h1pos
          have h3 : n * 2 ^ m = n * 2 ^ (m - 1) + n * 2 ^ (m - 1) := by rw [hhalf, Nat.mul_add]
          omega
        have hrest := ih (c - 2 ^ (m - 1)) (decAt E z)
          (by have := mass_decAt hz; omega) ht0
          (by
            have := supportSize_decAt_ge E z
            rw [Nat.succ_mul] at hinv; omega)
        have hone : Solves G (single u (2 ^ (m - 1))) z :=
          delivers_of_walkLen G (metric h u z).1 (by simpa [single] using hcost)
        have hjoin := coversDist_add G hrest ((delivers_iff_coversDist_single G).mp hone)
        rw [addBoard_decAt_single hz, single_add, show c - 2 ^ (m - 1) + 2 ^ (m - 1) = c by omega] at hjoin
        exact hjoin
      · push Not at hnear
        obtain ⟨r, hr⟩ := positive_site (B := E) (by omega)
        have hrm : dist h r u = m := by
          rw [dist_symm h r u]
          exact Nat.le_antisymm (dist_le_diam h diam u r) (hnear r hr)
        have hgap := free_sites_gap h (A := decAt (marks E) r) (x := u) (r := r) (m := m) (j := m)
          (t := t0) hrm ht0 (by simp [decAt, marks, hr])
          (fun v => by by_cases e : v = r <;> simp [decAt, marks, e] <;> split <;> omega)
          (fun v hv => by
            have hvr : v ≠ r := by rintro rfl; simp [decAt, marks, hr] at hv
            have hvE : 0 < E v := by by_contra hc; simp [decAt, marks, hvr, Nat.eq_zero_of_not_pos hc] at hv
            have hd1 : m ≤ dist h u v := hnear v hvE
            have hd2 : 0 < dist h r v := Nat.pos_of_ne_zero fun hz => hvr ((dist_eq_zero_iff h).mp hz).symm
            exact ⟨hd1, by omega⟩)
        have hma : mass (decAt (marks E) r) + 1 = supportSize E := mass_decAt (by simp [marks, hr])
        have hle := piRooted_le_piK h r t0
        have hbig : (n + 1) * 2 ^ m ≤ c := by omega
        have hchunks : n + 1 ≤ c / 2 ^ m := by
          have hdm := Nat.div_add_mod c (2 ^ m)
          have hmd := Nat.mod_lt c (Nat.one_le_two_pow (n := m))
          by_contra hc; push Not at hc
          have hmul : 2 ^ m * (c / 2 ^ m + 1) ≤ 2 ^ m * (n + 1) := Nat.mul_le_mul_left (2 ^ m) hc
          rw [Nat.mul_succ] at hmul
          rw [Nat.mul_comm (n + 1) (2 ^ m)] at hbig
          omega
        exact coversDist_mono G (fun v => by
          by_cases e : v = u
          · subst e; simp [scale, chunks, single]; exact Nat.mul_div_le _ _
          · simp [scale, chunks, single, e])
          (chunk_play h diam (chunks m (single u c)) E (by
            have : mass (chunks m (single u c)) = c / 2 ^ m := by
              have hfun : chunks m (single u c) = single u (c / 2 ^ m) := by
                funext v; by_cases e : v = u <;> simp [chunks, single, e]
              rw [hfun, mass_single]
            omega))
  have hC : C = single u (C u) := funext fun v => by
    by_cases e : v = u
    · subst e; simp [single]
    · simp [single, e, thin v e]
  rw [hC]
  have hmC : mass C = C u := by rw [hC, mass_single]; simp [single]
  exact haux (mass D) (mass D) (C u) D rfl pos (by omega)

/-! ## Opposite-set no-diameter lower bound and single-half peeling -/

theorem separated_price {m t : Nat} (hm : 0 < m) (ht : 0 < t)
    (src : 0 < mass C) (req : 0 < mass D)
    (sep : ∀ i, 0 < C i → ∀ j, 0 < D j → m ≤ dist h j i) :
    t * 2 ^ m + supportSize C + supportSize D ≤ piK h t + 2 := by
  classical
  obtain ⟨x, px⟩ := positive_site src
  obtain ⟨r, pr⟩ := positive_site req
  let L : V → Nat := fun v =>
    (Finset.univ.image fun z => if 0 < D z then m - dist h z v else 0).max'
      ⟨if 0 < D r then m - dist h r v else 0, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
  let N : V → Nat := fun v => max (L v) (if v = x then 0 else 1)
  let A : Board V := addBoard (decAt (marks C) x) (decAt (marks D) r)
  have L_le : ∀ v b, (∀ z : V, (if 0 < D z then m - dist h z v else 0) ≤ b) → L v ≤ b := by
    intro v b hb
    apply Finset.max'_le
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact hb z
  have le_L : ∀ v z, (if 0 < D z then m - dist h z v else 0) ≤ L v := fun v z =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun w => if 0 < D w then m - dist h w v else 0) (Finset.mem_univ z))
  have low : ∀ u, 0 < C u → L u = 0 := fun u hu =>
    Nat.le_zero.mp (L_le u 0 fun z => by
      split
      · next dz => exact Nat.le_of_eq (Nat.sub_eq_zero_of_le (sep u hu z dz))
      · exact Nat.le_refl 0)
  have cap : ∀ u, N u ≤ m := fun u => by
    have hb := L_le u m fun z => by split <;> omega
    unfold N; split <;> omega
  have high : ∀ u, 0 < D u → m ≤ N u := fun u hu =>
    Nat.le_trans (by have := le_L u u; simp [hu, dist_self] at this; exact this) (Nat.le_max_left _ _)
  have step : ∀ u v, G.Adj u v → N v ≤ L u + 1 := fun u v e => by
    have hd : L v ≤ L u + 1 := L_le v (L u + 1) fun z => by
      have a := le_L u z
      have b := dist_step h z e.symm
      split at a <;> rename_i p <;> simp [p] <;> omega
    unfold N; split <;> omega
  have dis : ∀ u, 0 < D u → C u = 0 := fun u hu =>
    Nat.eq_zero_of_not_pos fun c => by have := sep u c u hu; rw [dist_self] at this; omega
  have ar : A r = 0 := by simp [A, addBoard, marks, decAt, dis r pr, pr, px]
  have bit : ∀ v, A v ≤ 1 := fun v => by
    have a : decAt (marks C) x v ≤ marks C v := by by_cases e : v = x <;> simp [decAt, e]
    have b : decAt (marks D) r v ≤ marks D v := by by_cases e : v = r <;> simp [decAt, e]
    change decAt (marks C) x v + decAt (marks D) r v ≤ 1
    by_cases p : 0 < D v
    · have hCv : C v = 0 := dis v p
      have : marks C v = 0 := by simp [marks, hCv]
      have : marks D v = 1 := by simp [marks, p]
      omega
    · have : marks D v = 0 := by simp [marks, p]
      have : marks C v ≤ 1 := by unfold marks; split <;> omega
      omega
  have edge : ∀ u v, G.Adj u v → 2 ^ N v ≤ if A u = 0 then 2 * 2 ^ N u else 2 ^ N u := by
    intro u v e
    have a := step u v e
    split
    · rw [Nat.mul_comm, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by have : L u ≤ N u := Nat.le_max_left _ _; omega)
    · next nz =>
      apply Nat.pow_le_pow_right (by decide)
      by_cases b : 0 < D u
      · exact Nat.le_trans (cap v) (high u b)
      have c : 0 < C u := by
        by_contra hc; push Not at hc
        exact nz (by simp [A, addBoard, marks, decAt, b, Nat.eq_zero_of_le_zero hc, px, pr])
      have hne : u ≠ x := by rintro rfl; exact nz (by simp [A, addBoard, marks, decAt, b, c, pr])
      rw [low u c] at a
      have g : 1 ≤ N u := by simp [N, hne]
      omega
  have hp := free_sites_price (w := fun v => 2 ^ N v) (x := x) h
    (by simp [N, low x px]) ar bit edge (t := t) (Nat.mul_pos ht Nat.one_le_two_pow)
  change t * 2 ^ N r + mass A ≤ piRooted h r t at hp
  unfold A at hp
  rw [mass_add, Nat.le_antisymm (cap r) (high r pr)] at hp
  have ca := mass_decAt (B := marks C) (v := x) (by simp [marks, px])
  have da := mass_decAt (B := marks D) (v := r) (by simp [marks, pr])
  have hle := piRooted_le_piK h r t
  unfold supportSize
  omega

theorem close_pair {k t : Nat} (ht : 0 < t) (src : 0 < mass C) (req : 0 < mass D)
    (price : piK h t + 2 < t * 2 ^ (k + 1) + supportSize C + supportSize D) :
    ∃ x z, 0 < C x ∧ 0 < D z ∧ dist h x z ≤ k := by
  by_contra no; push Not at no
  apply Nat.not_le_of_gt price
  exact separated_price h (by omega) ht src req fun i hi j hj => by
    rw [dist_symm h j i]; exact no i j hi hj

theorem single_halves {k t u : Nat} {F W : Board V} (diam : HasDiam G (k + 1)) (ht : 0 < t)
    (num : mass D ≤ mass F + u) (stock : u ≤ mass W)
    (price : piK h t + 2 * u < t * 2 ^ (k + 1) + supportSize W + supportSize D) :
    CoversDist G (addBoard (scale (2 ^ (k + 1)) F) (scale (2 ^ k) W)) D := by
  induction u generalizing W D with
  | zero => exact coversDist_mono G (fun _ => Nat.le_add_right _ _) (chunk_play h diam F D (by omega))
  | succ u ih =>
    by_cases paid : mass D ≤ mass F
    · exact coversDist_mono G (fun _ => Nat.le_add_right _ _) (chunk_play h diam F D paid)
    obtain ⟨x, z, p, q, dz⟩ := close_pair h (k := k) (C := W) (D := D) ht (by omega) (by omega) (by omega)
    have wd := mass_decAt p; have dd := mass_decAt q
    have ws := supportSize_decAt_ge W x; have ds := supportSize_decAt_ge D z
    have w := ih (W := decAt W x) (D := decAt D z) (by omega) (by omega) (by omega)
    have one : Solves G (single x (2 ^ k)) z :=
      delivers_of_walkLen G (metric h x z).1 (by
        simpa [single] using Nat.pow_le_pow_right (by decide : 0 < 2) dz)
    have total := coversDist_add G w ((delivers_iff_coversDist_single G).mp one)
    rw [addBoard_decAt_single q] at total
    apply coversDist_mono G _ total
    intro i
    by_cases e : i = x
    · subst e
      have eq : 2 ^ k * (W i - 1) + 2 ^ k = 2 ^ k * W i := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel p]
      simp [addBoard, scale, single, decAt]; omega
    · simp [addBoard, scale, single, decAt, e]

/-! ## Paired half-blocks and residual test -/

theorem marked_meeting {L : Nat} (hne : x ≠ y) (far : Far h D x y m)
    (pos : 0 < mass D) (ht : 0 < t)
    (price : piK h t + 1 ≤ t * 2 ^ m + supportSize D + L) :
    ∃ z j, 0 < D z ∧ Meet h z m j x y ∧ 2 ^ j ≤ 3 * L + 1 := by
  obtain ⟨j, jm, ⟨z, p, mt⟩, sp⟩ := earliest h pos far
  refine ⟨z, j, p, mt, ?_⟩
  by_contra gap; push Not at gap
  have hj := Nat.pow_le_pow_right (by decide : 0 < 2) jm
  have hm := Nat.le_mul_of_pos_left (2 ^ m) ht
  let B := addBoard (single x (2 * L + 1)) (single y (t * 2 ^ m - L - 1))
  let w : Board V := fun v => if v = x then 1 else 2
  have cash : piK h t + 1 ≤ mass B + supportSize D := by
    unfold B; rw [mass_add, mass_single, mass_single]; omega
  have cheap : load w B < t * (2 * 2 ^ m) := by
    unfold B; rw [load_add, single_load, single_load, Nat.mul_left_comm t 2]
    simp only [w, ↓reduceIte, hne.symm]; omega
  obtain ⟨U, v, sub, pv, win, lt⟩ := marked h w pos cash cheap
  have thin : PairStock U x y := thinner (C := B) (fun i a b => by simp [B, addBoard, single, a, b]) sub
  have lim : U x ≤ 2 * L + 1 := by simpa [B, addBoard, single, hne] using sub x
  rw [pair_form hne thin] at win lt
  unfold supply at win lt
  rw [load_add, single_load, single_load] at lt
  simp only [w, ↓reduceIte, hne.symm] at lt
  obtain ⟨n, _, a, b⟩ := two_sources h (t := 1) (far v pv).1 (far v pv).2
    (distinct_level h hne mt) jm (sp v pv) win
  rw [Nat.mul_one] at a b
  have hn : 0 < n := Nat.pos_of_mul_pos_left (a := 2 ^ j) (by omega)
  have := Nat.le_mul_of_pos_right (2 ^ j) hn
  omega

theorem halves {k t L : Nat} (diam : HasDiam G (k + 1)) (x y : V)
    (pos : 0 < mass D) (ht : 0 < t) (gap : 3 * L + 1 < 2 ^ (k + 1))
    (price : piK h t + 1 ≤ t * 2 ^ (k + 1) + supportSize D + L) :
    ∃ z, 0 < D z ∧ Solves G (addBoard (single x (2 ^ k)) (single y (2 ^ k))) z := by
  by_contra no; push Not at no
  let B := addBoard (single x (2 ^ k)) (single y (2 ^ k))
  have short : ∀ v z, 0 < D z → B v < 2 ^ dist h v z := fun v z p => by
    by_contra hc; push Not at hc
    exact no z p (delivers_of_walkLen G (metric h v z).1 (m := 1) (by simpa using hc))
  have hne : x ≠ y := by
    rintro rfl
    obtain ⟨z, p⟩ := positive_site pos
    have a := short x z p
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (dist_le_diam h diam x z)
    rw [Nat.pow_succ] at b; simp [B, addBoard, single] at a; omega
  have far : Far h D x y (k + 1) := fun z p => by
    have f : ∀ v, 2 ^ k ≤ B v → dist h z v = k + 1 := fun v big => by
      rw [dist_symm h z v]
      apply Nat.le_antisymm (dist_le_diam h diam v z)
      by_contra a; push Not at a
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show dist h v z ≤ k by omega)
      have := short v z p; omega
    exact ⟨f x (by simp [B, addBoard, single]), f y (by simp [B, addBoard, single])⟩
  obtain ⟨z, j, p, mt, b⟩ := marked_meeting h hne far pos ht price
  have jk : j ≤ k := by
    by_contra lt; push Not at lt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) lt; omega
  exact no z p (via_dvd h (t := 1) mt (by rw [Nat.pow_succ]; omega) (pow_divides jk))

theorem allocate {k t u L : Nat} {F W : Board V} (diam : HasDiam G (k + 1)) (ht : 0 < t)
    (gap : 3 * L + 1 < 2 ^ (k + 1)) (num : mass D ≤ mass F + u) (stock : 2 * u ≤ mass W)
    (price : piK h t ≤ t * 2 ^ (k + 1) + L ∨
      piK h t + u ≤ t * 2 ^ (k + 1) + supportSize D + L) :
    CoversDist G (addBoard (scale (2 ^ (k + 1)) F) (scale (2 ^ k) W)) D := by
  induction u generalizing D W with
  | zero => exact coversDist_mono G (fun _ => Nat.le_add_right _ _) (chunk_play h diam F D (by omega))
  | succ u ih =>
    by_cases paid : mass D ≤ mass F
    · exact coversDist_mono G (fun _ => Nat.le_add_right _ _) (chunk_play h diam F D paid)
    have pos : 0 < mass D := by omega
    have sz := supportSize_pos_of_mass pos
    obtain ⟨x, hx⟩ := positive_site (B := W) (by omega)
    obtain ⟨W', e, _, m'⟩ := take_pile (v := x) (a := 1) hx
    obtain ⟨y, hy⟩ := positive_site (B := W') (by omega)
    obtain ⟨R, g, _, mR⟩ := take_pile (v := y) (a := 1) hy
    obtain ⟨z, p, win⟩ := halves h diam x y pos ht gap (by omega)
    have low := supportSize_decAt_ge D z
    have massD := mass_decAt p
    have tailwin := ih (D := decAt D z) (W := R) (by omega) (by omega) (by omega)
    have all := coversDist_add G tailwin ((delivers_iff_coversDist_single G).mp win)
    rw [addBoard_decAt_single p] at all
    apply coversDist_mono G _ all
    rw [e, g]; intro i
    simp only [scale, addBoard, single, Nat.mul_add]
    split <;> split <;> simp <;> omega

theorem half_test {k t L : Nat} (diam : HasDiam G (k + 1)) (ht : 0 < t)
    (gap : 3 * L + 1 < 2 ^ (k + 1))
    (stock : 2 * (mass D - mass (chunks (k + 1) C)) ≤ mass (chunks k (tail (k + 1) C)))
    (price : piK h t ≤ t * 2 ^ (k + 1) + L ∨
      piK h t + (mass D - mass (chunks (k + 1) C)) ≤
        t * 2 ^ (k + 1) + supportSize D + L) :
    CoversDist G C D := by
  have hp := allocate h diam ht gap (F := chunks (k + 1) C) (D := D) (by omega) stock price
  apply coversDist_mono G _ hp
  intro i
  have a : 2 ^ k * chunks k (tail (k + 1) C) i ≤ tail (k + 1) C i :=
    Nat.mul_div_le (tail (k + 1) C i) (2 ^ k)
  have b := congrFun (remainder_split (k + 1) C) i
  simp [addBoard, scale] at b ⊢; omega

/-! ## Power-of-two residue and diameter-three two-source Strong Target -/

theorem rescue (diam : HasDiam G m) (hne : x ≠ y) (pos : 0 < mass D)
    (last : mass D ≤ mass (chunks m C) + 1) (sk : s ≤ k) (km : k ≤ m)
    (helper : 2 ^ k ≤ tail m C x) (anchor : 2 ^ m ≤ tail m C y + 2 ^ s)
    (large : 2 ^ m ≤ 2 * tail m C y)
    (room : 2 * (piK h (mass D) + 1) + 2 ^ s <
      2 * (mass D * 2 ^ m + supportSize D + 2 ^ k)) :
    CoversDist G C D := by
  by_contra fail
  have no : ∀ z, 0 < D z → ¬ Solves G (tail m C) z := fun z hz hit =>
    remainder_miss h diam fail (single z 1)
      (fun i => by by_cases e : i = z <;> simp [single, e]; omega)
      (by rw [mass_single]; omega)
      ((delivers_iff_coversDist_single G).mp hit)
  have far : ∀ z, 0 < D z → dist h y z = m := fun z hz => by
    apply Nat.le_antisymm (dist_le_diam h diam y z)
    by_contra lt; push Not at lt
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) lt
    rw [Nat.pow_succ] at le
    exact no z hz (delivers_of_walkLen G (metric h y z).1 (by omega))
  obtain ⟨z, hz, w⟩ := force h hne far pos pos sk km room
  apply no z hz
  apply solves_mono G _ w
  intro i
  by_cases e : i = x
  · subst e; simp [addBoard, single, hne, helper]
  by_cases f : i = y
  · subst f; simp [addBoard, single, hne.symm]; omega
  simp [addBoard, single, e, f]

private theorem ceiling_pow {a k : Nat} (p : 0 < a) (le : a ≤ 2 ^ k) :
    ∃ s, s ≤ k ∧ a ≤ 2 ^ s ∧ 2 ^ s < 2 * a := by
  obtain ⟨s, e, lt⟩ := nat_least (fun i => a ≤ 2 ^ i) ⟨k, le⟩
  refine ⟨s, Nat.le_of_not_gt fun q => lt k q le, e, ?_⟩
  cases s with
  | zero => simp; omega
  | succ j => have := lt j (Nat.lt_succ_self j); rw [Nat.pow_succ]; omega

theorem power_tail (diam : HasDiam G m) (hne : x ≠ y) (pos : 0 < mass D)
    (thin : PairStock (tail m C) x y) (base : mass D * 2 ^ m ≤ mass C)
    (cash : piK h (mass D) + 1 ≤ mass C + supportSize D)
    (power : tail m C x = 2 ^ k) : CoversDist G C D := by
  by_contra fail
  have hk := (residue_loss h diam fail base).1
  have tx : tail m C x < 2 ^ m := Nat.mod_lt _ Nat.one_le_two_pow
  have ty : tail m C y < 2 ^ m := Nat.mod_lt _ Nat.one_le_two_pow
  have tsum : mass (tail m C) = tail m C x + tail m C y := pair_sum hne thin
  have hcnt := remainder_count m C
  have hk1 : mass (chunks m C) + 1 = mass D := by
    by_contra hne1
    have h2 : mass (chunks m C) + 2 ≤ mass D := by omega
    have := Nat.mul_le_mul_right (2 ^ m) h2; rw [Nat.add_mul] at this; omega
  have hmul : (mass (chunks m C) + 1) * 2 ^ m = mass D * 2 ^ m := congrArg (· * 2 ^ m) hk1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have lt : k < m := Nat.lt_of_not_ge fun g =>
    Nat.not_le_of_gt tx (power ▸ Nat.pow_le_pow_right (by decide) g)
  have half := Nat.pow_le_pow_right (by decide : 0 < 2) lt
  rw [Nat.pow_succ] at half
  obtain ⟨s, sk, c, d⟩ := ceiling_pow (a := 2 ^ m - tail m C y) (k := k) (by omega) (by omega)
  exact fail (rescue h diam hne pos (by omega) sk (Nat.le_of_lt lt) (by omega)
    (by omega) (by omega) (by omega))

end Exchange

end PaperL2.Adaptive
