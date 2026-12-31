import Core

open scoped BigOperators

namespace PaperL2.Flux

/-! ## Geodesic flux balance, cone bounds, first meeting, and sharp interchange -/

section Balance
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {H : Nat}

/-- Two disjoint regions `X` and `Y` strictly below the crossing threshold `H`. -/
structure Cut (G : SimpleGraph V) (H : Nat) where
  w : Board V
  X : V → Bool
  Y : V → Bool
  left : ∀ v, X v = true → w v < H ∧ Y v = false
  right : ∀ v, Y v = true → w v < H
  change : ∀ u v, G.Adj u v → w v ≤ w u ∨ w v = 2 * w u
  alongX : ∀ u v, G.Adj u v → X u = true → w v = 2 * w u → X v = true ∨ w v = H
  alongY : ∀ u v, G.Adj u v → Y u = true → w v = 2 * w u → Y v = true ∨ w v = H

def inside (c : Cut G H) : Board V := fun i => if c.X i then c.w i else 0
def room (c : Cut G H) : Board V := fun i => if c.Y i = false ∧ c.w i < H then c.w i else 0

omit [Fintype V] [DecidableEq V] in
theorem cut_edge (c : Cut G H) {u v : V} (e : G.Adj u v) :
    ∃ a : Nat, c.w v ≤ 2 * c.w u ∧
      2 * inside c u + 2 * c.w v ≤ H * a + inside c v + 4 * c.w u ∧
      H * a + room c v + c.w v ≤ 2 * room c u + 2 * c.w u := by
  have hl : inside c u ≤ c.w u := by simp [inside]; split <;> omega
  have hr : room c v ≤ c.w v := by simp [room]; split <;> omega
  rcases c.change u v e with p | p
  · exact ⟨0, by omega, by simp; omega, by simp; omega⟩
  by_cases gx : c.X u = true
  · have hw := c.left u gx
    have hru : room c u = c.w u := by simp [room, hw]
    rcases c.alongX u v e gx p with b | b
    · have hiv : inside c v = c.w v := by simp [inside, b]
      exact ⟨0, by omega, by simp; omega, by simp; omega⟩
    have hrv : room c v = 0 := by simp [room, b]
    exact ⟨1, by omega, by simp; omega, by simp; omega⟩
  have hiu : inside c u = 0 := by simp [inside, gx]
  refine ⟨0, by omega, by simp; omega, ?_⟩
  by_cases hy : c.Y u = true
  · have hrv : room c v = 0 := by
      rcases c.alongY u v e hy p with f | f <;> simp [room, f]
    simp [hrv]; omega
  by_cases hb : c.w u < H
  · have hru : room c u = c.w u := by simp [room, hy, hb]
    simp; omega
  have hf : ¬ c.w v < H := by omega
  simp [room, hf]; omega

theorem load_move {C D : Board V} {u v : V} (e : G.Adj u v)
    (spend : D u + 2 = C u) (gain : D v = C v + 1)
    (stay : ∀ i, i ≠ u → i ≠ v → D i = C i) (w : Board V) :
    load w D + 2 * w u = load w C + w v := by
  have hne : u ≠ v := G.ne_of_adj e
  have ha : addBoard D (single u 2) = addBoard C (single v 1) := by
    funext i
    by_cases bu : i = u
    · subst bu; simp [addBoard, single, hne, spend]
    by_cases bv : i = v
    · subst bv; simp [addBoard, single, hne.symm, gain]
    simp [addBoard, single, bu, bv, stay i bu bv]
  have hj := congrArg (load w) ha
  rw [load_add, load_add, single_load, single_load, Nat.mul_one, Nat.mul_comm (w u)] at hj
  exact hj

theorem cut_track (c : Cut G H) {C D : Board V} (p : Reach G C D) :
    ∃ n : Nat, load c.w D ≤ load c.w C ∧
      load (inside c) C + 2 * load c.w D ≤ H * n + load (inside c) D + 2 * load c.w C ∧
      H * n + load (room c) D + load c.w D ≤ load (room c) C + load c.w C := by
  induction p with
  | refl => exact ⟨0, by simp⟩
  | @tail A B _ s ih =>
    obtain ⟨n, hl, hj, hg⟩ := ih
    obtain ⟨u, v, e, _, hu, hv, ho⟩ := s
    obtain ⟨i, hr, ht, hz⟩ := cut_edge c e
    have fw := load_move e hu hv ho c.w
    have fi := load_move e hu hv ho (inside c)
    have fr := load_move e hu hv ho (room c)
    refine ⟨n + i, by omega, ?_, ?_⟩ <;> rw [Nat.mul_add] <;> omega

theorem sandwich (c : Cut G H) {C : Board V} {r : V} {t : Nat}
    (big : H ≤ c.w r) (hit : Delivers G C r t) :
    ∃ n : Nat, c.w r * t ≤ load c.w C ∧
      load (inside c) C + 2 * (c.w r * t) ≤ H * n + 2 * load c.w C ∧
      H * n + c.w r * t ≤ load (room c) C + load c.w C := by
  obtain ⟨E, p, hr⟩ := hit
  obtain ⟨n, hd, hj, hq⟩ := cut_track c p
  have hle : leBoard (addBoard (fun i => inside c i * E i) (single r (c.w r * t)))
      (fun i => c.w i * E i) := by
    intro i
    by_cases hi : i = r
    · subst hi
      have hm : ¬ c.X i = true := fun a => Nat.not_lt_of_le big (c.left i a).1
      simpa [addBoard, inside, single, hm] using Nat.mul_le_mul_left (c.w i) hr
    simp [addBoard, inside, single, hi]; split <;> simp
  have hv := mass_mono hle
  rw [mass_add, mass_single] at hv
  change load (inside c) E + c.w r * t ≤ load c.w E at hv
  exact ⟨n, by omega, by omega, by omega⟩

end Balance

section Cone
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r x y : V}
  {C D : Board V} {t m k : Nat} (h : Connected G)

noncomputable def level (r : V) (m : Nat) (v : V) : Nat := m - dist h r v
noncomputable def wt (r : V) (m : Nat) (v : V) : Nat := 2 ^ level h r m v

def Near (r : V) (m k : Nat) (x v : V) : Prop :=
  level h r m v < k ∧ dist h x v ≤ level h r m v

def Sep (r : V) (m k : Nat) (x y : V) : Prop :=
  ∀ v, Near h r m k x v → Near h r m k y v → False

def Meet (r : V) (m k : Nat) (x y : V) : Prop :=
  ∃ v, dist h r v + k = m ∧ dist h x v ≤ k ∧ dist h y v ≤ k

def Far (D : Board V) (x y : V) (m : Nat) : Prop :=
  ∀ z, 0 < D z → dist h z x = m ∧ dist h z y = m

omit [Fintype V] [DecidableEq V] in
theorem level_rise (r : V) (m : Nat) {u v : V} (e : G.Adj u v) :
    level h r m v ≤ level h r m u + 1 := by
  have := dist_step h r e.symm
  unfold level; omega

omit [Fintype V] [DecidableEq V] in
theorem wt_next (r : V) (m : Nat) {u v : V} (e : G.Adj u v) :
    wt h r m v ≤ wt h r m u ∨ wt h r m v = 2 * wt h r m u := by
  by_cases s : level h r m v ≤ level h r m u
  · exact .inl (Nat.pow_le_pow_right (by decide) s)
  have := level_rise h r m e
  right; unfold wt
  rw [show level h r m v = level h r m u + 1 by omega, Nat.pow_succ, Nat.mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem near_forward {u v : V} (e : G.Adj u v) (a : Near h r m k x u)
    (p : wt h r m v = 2 * wt h r m u) :
    Near h r m k x v ∨ wt h r m v = 2 ^ k := by
  have s : level h r m u < level h r m v := by
    by_contra hc; push Not at hc
    have hl : wt h r m v ≤ wt h r m u := Nat.pow_le_pow_right (by decide) hc
    have hj : 0 < wt h r m u := Nat.one_le_two_pow
    omega
  have := level_rise h r m e
  have := dist_step h x e
  unfold Near at *
  by_cases z : level h r m v < k
  · exact .inl ⟨z, by omega⟩
  right; unfold wt; rw [show level h r m v = k by omega]

noncomputable def cones (s : Sep h r m k x y) : Cut G (2 ^ k) := by
  classical
  refine ⟨wt h r m, fun i => decide (Near h r m k x i), fun i => decide (Near h r m k y i),
    ?_, ?_, fun _ _ => wt_next h r m, ?_, ?_⟩
  · intro v
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    exact fun b => ⟨Nat.pow_lt_pow_right (by decide) b.1, s v b⟩
  · intro v
    simp only [decide_eq_true_eq]
    exact fun b => Nat.pow_lt_pow_right (by decide) b.1
  · intro u v e; simp only [decide_eq_true_eq]; exact near_forward h e
  · intro u v e; simp only [decide_eq_true_eq]; exact near_forward h e

/-- **Two-source flux cone inequality:** if `x, y` lie at distance `m` from `r` and their
    geodesic cones are disjoint below level `k` (`0 < k ≤ m`), any `t`-delivery to `r` from
    `a e_x + b e_y` yields an integer `n` satisfying the exact sandwich bounds. -/
theorem two_sources {a b : Nat} (dx : dist h r x = m) (dy : dist h r y = m)
    (pos : 0 < k) (le : k ≤ m) (s : Sep h r m k x y)
    (p : Delivers G (addBoard (single x a) (single y b)) r t) :
    ∃ n : Nat, 2 ^ m * t ≤ a + b ∧
      a + 2 * (2 ^ m * t) ≤ 2 ^ k * n + 2 * (a + b) ∧
      2 ^ k * n + 2 ^ m * t ≤ a + (a + b) := by
  classical
  let c := cones h s
  have hR : c.w r = 2 ^ m := by change wt h r m r = _; simp [wt, level, dist_self]
  have hX : c.w x = 1 := by change wt h r m x = _; simp [wt, level, dx]
  have hY : c.w y = 1 := by change wt h r m y = _; simp [wt, level, dy]
  have hxx : c.X x = true := by
    change decide (Near h r m k x x) = true; simp [Near, level, dx, dist_self, pos]
  have hyy : c.Y y = true := by
    change decide (Near h r m k y y) = true; simp [Near, level, dy, dist_self, pos]
  have hxy : c.X y = false := by
    cases e : c.X y
    · rfl
    · have := (c.left y e).2; simp [hyy] at this
  have hyx := c.left x hxx
  have hf := sandwich c (r := r) (hR ▸ Nat.pow_le_pow_right (by decide) le) p
  simp only [load_add, single_load] at hf
  simpa [inside, room, hR, hX, hY, hxx, hxy, hyy, hyx.2,
    show 1 < 2 ^ k by rw [← hX]; exact hyx.1] using hf

omit [Fintype V] [DecidableEq V] in
theorem first_meet (dx : dist h r x = m) (dy : dist h r y = m) :
    ∃ k, k ≤ m ∧ Meet h r m k x y ∧ Sep h r m k x y := by
  have yes : Meet h r m m x y :=
    ⟨r, by simp [dist_self],
      by rw [dist_symm h x r, dx],
      by rw [dist_symm h y r, dy]⟩
  obtain ⟨i, p, o⟩ := nat_least (fun k => Meet h r m k x y) ⟨m, yes⟩
  refine ⟨i, Nat.le_of_not_gt fun s => o m s yes, p, ?_⟩
  intro v hl hj
  have hb : dist h r v ≤ m := by
    by_contra hc; push Not at hc
    have ha : dist h x v = 0 := by have := hl.2; unfold level at this; omega
    have hx := (dist_eq_zero_iff h).mp ha
    subst hx; omega
  exact o _ hl.1 ⟨v, by unfold level; omega, hl.2, hj.2⟩

omit [Fintype V] [DecidableEq V] in
theorem pow_factor (le : k ≤ m) : 2 ^ m * t = 2 ^ k * (t * 2 ^ (m - k)) := by
  rw [Nat.mul_comm t, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le le]

omit [Fintype V] [DecidableEq V] in
theorem pow_divides (le : k ≤ m) : 2 ^ k ∣ 2 ^ m :=
  ⟨2 ^ (m - k), by rw [← Nat.pow_add, Nat.add_sub_of_le le]⟩

omit [Fintype V] [DecidableEq V] in
theorem distinct_level (hne : x ≠ y) (mt : Meet h r m k x y) : 0 < k := by
  obtain ⟨v, _, hx, hy⟩ := mt
  by_contra hc
  have k0 : k = 0 := by omega
  subst k0
  have ex := (dist_eq_zero_iff h).mp (Nat.eq_zero_of_le_zero hx)
  have ey := (dist_eq_zero_iff h).mp (Nat.eq_zero_of_le_zero hy)
  exact hne (ex.trans ey.symm)

theorem via_meet {a b : Nat} (v : Meet h r m k x y)
    (pool : t * 2 ^ (m - k) ≤ a / 2 ^ k + b / 2 ^ k) :
    Delivers G (addBoard (single x a) (single y b)) r t := by
  obtain ⟨z, hg, hu, hf⟩ := v
  have feed : ∀ (w : V) (n : Nat), dist h w z ≤ k → Delivers G (single w n) z (n / 2 ^ k) := by
    intro w n hs
    apply delivers_of_walkLen G (metric h w z).1
    simp only [single, ↓reduceIte]; rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs))
      (Nat.mul_div_le _ _)
  have hp := (delivers_split G).mpr
    ⟨single x a, single y b, leBoard_refl _, feed x a hu, feed y b hf⟩
  obtain ⟨B, hw, hl⟩ := hp
  have he : t * 2 ^ dist h r z ≤ B z := by
    rw [show dist h r z = m - k by omega]
    exact Nat.le_trans pool hl
  obtain ⟨E, hw', hl'⟩ := delivers_of_walkLen G (walkLen_symm G (metric h r z).1) he
  exact ⟨E, reach_trans G hw hw', hl'⟩

theorem via_enough {a b : Nat} (v : Meet h r m k x y) (pay : 2 ^ m * t + 2 ^ k ≤ a + b + 1) :
    Delivers G (addBoard (single x a) (single y b)) r t := by
  have le : k ≤ m := by obtain ⟨_, q, _⟩ := v; omega
  have hl : 0 < 2 ^ k := Nat.one_le_two_pow
  apply via_meet h v
  by_contra hlt; push Not at hlt
  have bad := Nat.mul_le_mul_left (2 ^ k) hlt
  rw [Nat.mul_succ, Nat.mul_add, ← pow_factor le] at bad
  have := Nat.div_add_mod a (2 ^ k); have := Nat.div_add_mod b (2 ^ k)
  have := Nat.mod_lt a hl; have := Nat.mod_lt b hl; omega

theorem via_dvd {a b : Nat} (v : Meet h r m k x y)
    (pay : a + b = 2 ^ m * t) (ok : 2 ^ k ∣ a) :
    Delivers G (addBoard (single x a) (single y b)) r t := by
  have le : k ≤ m := by obtain ⟨_, q, _⟩ := v; omega
  have hl : 0 < 2 ^ k := Nat.one_le_two_pow
  apply via_meet h v
  by_contra hlt; push Not at hlt
  have bad := Nat.mul_le_mul_left (2 ^ k) hlt
  rw [Nat.mul_succ, Nat.mul_add, ← pow_factor le] at bad
  have := Nat.div_add_mod a (2 ^ k); have := Nat.div_add_mod b (2 ^ k)
  have := Nat.mod_eq_zero_of_dvd ok; have := Nat.mod_lt b hl; omega

/-- **Exact baseline characterization:** at exact mass `t * 2^m`, delivery to `r` from
    two equidistant sources `{x, y}` succeeds iff `2^k ∣ a` at the first meeting level `k`. -/
theorem exact_split {a b : Nat} (dx : dist h r x = m) (dy : dist h r y = m)
    (v : Meet h r m k x y) (s : Sep h r m k x y) (pay : a + b = 2 ^ m * t) :
    Delivers G (addBoard (single x a) (single y b)) r t ↔ 2 ^ k ∣ a := by
  have le : k ≤ m := by obtain ⟨_, q, _⟩ := v; omega
  constructor
  · intro p
    by_cases pos : 0 < k
    · obtain ⟨n, _, o, j⟩ := two_sources h dx dy pos le s p
      exact ⟨n, by omega⟩
    simp [show k = 0 by omega]
  · exact via_dvd h v pay

theorem gap_mod {a b : Nat} (v : Meet h r m k x y)
    (fail : ¬ Delivers G (addBoard (single x a) (single y b)) r t) :
    a + b < 2 ^ m * t + a % 2 ^ k ∧ a + b < 2 ^ m * t + b % 2 ^ k := by
  have le : k ≤ m := by obtain ⟨_, q, _⟩ := v; omega
  have hl : 0 < 2 ^ k := Nat.one_le_two_pow
  have hpool : ¬ (t * 2 ^ (m - k) ≤ a / 2 ^ k + b / 2 ^ k) := fun ok => fail (via_meet h v ok)
  have h1 := Nat.div_add_mod a (2 ^ k); have h2 := Nat.div_add_mod b (2 ^ k)
  have hm1 := Nat.mod_lt a hl; have hm2 := Nat.mod_lt b hl
  have hlt : a / 2 ^ k + b / 2 ^ k + 1 ≤ t * 2 ^ (m - k) := by omega
  have hmul' : 2 ^ k * (a / 2 ^ k) + 2 ^ k * (b / 2 ^ k) + 2 ^ k ≤ 2 ^ m * t := by
    have : 2 ^ k * (a / 2 ^ k + b / 2 ^ k + 1) ≤ 2 ^ m * t := Nat.mul_le_mul_left (2 ^ k) hlt |> fun h' => by
      rwa [← pow_factor le] at h'
    rwa [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
  have ha_eq : 2 ^ k * (a / 2 ^ k) + a % 2 ^ k = a := Nat.div_add_mod a (2 ^ k)
  have hb_eq : 2 ^ k * (b / 2 ^ k) + b % 2 ^ k = b := Nat.div_add_mod b (2 ^ k)
  omega

theorem shape (hne : x ≠ y) (c : PairStock C x y)
    (dx : dist h r x = m) (dy : dist h r y = m) (w : Solves G C r) :
    2 ^ m ≤ mass C ∧ (mass C = 2 ^ m → ∀ j, j ≤ m → Sep h r m j x y → 2 ^ j ∣ C x) := by
  have hw : C = addBoard (single x (C x)) (single y (C y)) := pair_form hne c
  have hs := pair_sum hne c
  have hfloor : 2 ^ m ≤ mass C := by
    have htar := tariff G (fun v i => wt h r m v * i) (fun v => 2 * wt h r m v)
      (fun u v e i => by
        rw [Nat.mul_succ]
        have h1 : wt h r m v ≤ 2 * wt h r m u := by
          rcases wt_next h r m e with p | p <;> omega
        exact Nat.add_le_add_left h1 _)
      (fun u i => by rw [Nat.mul_add, Nat.mul_comm (wt h r m u) 2])
      (Classical.choose_spec w).1
    have hload : load (wt h r m) C = mass C := by
      rw [hw, load_add, single_load, single_load, mass_add, mass_single, mass_single]
      simp [wt, level, dx, dy]
    have hfin := le_load_of_mem (wt h r m) (Classical.choose w) r
    have hwr : wt h r m r = 2 ^ m := by simp [wt, level, dist_self]
    have hEr := (Classical.choose_spec w).2
    have hm := Nat.mul_le_mul_left (2 ^ m) hEr
    rw [hwr] at hfin; change load (wt h r m) _ ≤ load (wt h r m) C at htar; omega
  refine ⟨hfloor, fun eq j jm sp => ?_⟩
  by_cases pos : 0 < j
  · have w' : Delivers G (addBoard (single x (C x)) (single y (C y))) r 1 := by rwa [← hw]
    obtain ⟨n, _, o, g⟩ := two_sources h dx dy pos jm sp w'
    exact ⟨n, by omega⟩
  · simp [show j = 0 by omega]

omit [DecidableEq V] in
theorem earliest (p : 0 < mass D) (f : Far h D x y m) :
    ∃ k, k ≤ m ∧ (∃ r, 0 < D r ∧ Meet h r m k x y) ∧
      ∀ z, 0 < D z → Sep h z m k x y := by
  obtain ⟨u, l⟩ := positive_site p
  obtain ⟨i, _, v, _⟩ := first_meet h (f u l).1 (f u l).2
  obtain ⟨j, ⟨r, a, b⟩, s⟩ := nat_least (fun n => ∃ z, 0 < D z ∧ Meet h z m n x y) ⟨i, u, l, v⟩
  have le : j ≤ m := by obtain ⟨_, q, _⟩ := b; omega
  refine ⟨j, le, ⟨r, a, b⟩, fun z hz => ?_⟩
  obtain ⟨k, _, w, g⟩ := first_meet h (f z hz).1 (f z hz).2
  have hle : j ≤ k := Nat.le_of_not_gt fun o => s k o ⟨z, hz, w⟩
  intro v ha hb
  exact g v ⟨Nat.lt_of_lt_of_le ha.1 hle, ha.2⟩ ⟨Nat.lt_of_lt_of_le hb.1 hle, hb.2⟩

omit [DecidableEq V] in
theorem latest (p : 0 < mass D) (f : Far h D x y m) :
    ∃ r k, 0 < D r ∧ k ≤ m ∧ Meet h r m k x y ∧ Sep h r m k x y ∧
      ∀ z, 0 < D z → ∃ j, j ≤ k ∧ Meet h z m j x y := by
  have exm : ∀ z, 0 < D z → ∃ j, j ≤ m ∧ Meet h z m j x y := fun z hz => by
    obtain ⟨j, jm, v, _⟩ := first_meet h (f z hz).1 (f z hz).2; exact ⟨j, jm, v⟩
  obtain ⟨k, ok, least⟩ := nat_least (fun n => ∀ z, 0 < D z → ∃ j, j ≤ n ∧ Meet h z m j x y) ⟨m, exm⟩
  have km : k ≤ m := Nat.le_of_not_gt fun gt => least m gt exm
  cases k with
  | zero =>
    obtain ⟨r, hr⟩ := positive_site p
    obtain ⟨j, j0, v⟩ := ok r hr
    have hj : j = 0 := by omega
    rw [hj] at v
    exact ⟨r, 0, hr, Nat.zero_le _, v, fun _ a _ => by have := a.1; omega, ok⟩
  | succ k' =>
    have notprev := least k' (Nat.lt_succ_self k')
    have pick : ∃ r, 0 < D r ∧ ∀ j, j ≤ k' → ¬ Meet h r m j x y := by
      by_contra no; push Not at no; exact notprev no
    obtain ⟨r, hr, nole⟩ := pick
    obtain ⟨j, jk, vj⟩ := ok r hr
    have hjk : j = k' + 1 := by by_cases hle : j ≤ k' <;> [exact (nole j hle vj).elim; omega]
    subst hjk
    obtain ⟨i, _, vi, si⟩ := first_meet h (f r hr).1 (f r hr).2
    have ki : k' + 1 ≤ i := Nat.le_of_not_gt fun lt => nole i (by omega) vi
    exact ⟨r, k' + 1, hr, km, vj,
      fun u a b => si u ⟨Nat.lt_of_lt_of_le a.1 ki, a.2⟩ ⟨Nat.lt_of_lt_of_le b.1 ki, b.2⟩, ok⟩

/-! ### Exact and near-exact (`δ = 2`) interchangeability -/

theorem load_wt_step (r : V) (m : Nat) {A B : Board V} (s : Step G A B) :
    load (wt h r m) B ≤ load (wt h r m) A := by
  obtain ⟨u, v, e, _, hu, hv, ho⟩ := s
  have mv := load_move e hu hv ho (wt h r m)
  have nx := wt_next h r m e
  omega

theorem load_wt_reach (r : V) (m : Nat) {A B : Board V} (p : Reach G A B) :
    load (wt h r m) B ≤ load (wt h r m) A := by
  induction p with
  | refl => exact Nat.le_refl _
  | tail _ s ih => exact Nat.le_trans (load_wt_step h r m s) ih

theorem load_wt_solves {X : Board V} (w : Solves G X r) :
    2 ^ m ≤ load (wt h r m) X := by
  obtain ⟨E, p, hr⟩ := w
  have mono := load_wt_reach h r m p
  have wr : wt h r m r = 2 ^ m := by simp [wt, level, dist_self]
  have leE := le_load_of_mem (wt h r m) E r
  have mul := Nat.mul_le_mul_left (2 ^ m) hr
  rw [wr] at leE; omega

theorem load_wt_pair (hne : x ≠ y) (c : PairStock C x y)
    (dx : dist h r x = m) (dy : dist h r y = m) :
    load (wt h r m) C = mass C := by
  have hw : C = addBoard (single x (C x)) (single y (C y)) := pair_form hne c
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  rw [load_add, single_load, single_load, mass_add, mass_single, mass_single]
  simp [wt, level, dx, dy]

theorem exact_interchange (hne : x ≠ y) (c : PairStock C x y) (f : Far h D x y m)
    (hr : 0 < D r) (le : k ≤ m) (sp : Sep h r m k x y)
    (top : ∀ z, 0 < D z → ∃ j, j ≤ k ∧ Meet h z m j x y)
    (w : Solves G C r) (eq : mass C = 2 ^ m) :
    ∀ z, 0 < D z → Solves G C z := by
  have dvd := (shape h hne c (f r hr).1 (f r hr).2 w).2 eq k le sp
  intro z hz
  obtain ⟨j, jk, v⟩ := top z hz
  have dvdj : 2 ^ j ∣ C x := Nat.dvd_trans (pow_divides jk) dvd
  rw [pair_form hne c]
  exact via_dvd h v (by rw [← pair_sum hne c, eq, Nat.mul_one]) dvdj

theorem zero_loss_parity {A B : Board V} (p : Reach G A B)
    (eq : load (wt h r m) A = load (wt h r m) B) {q : V} (wq : wt h r m q = 1) :
    B q ≤ A q ∧ (A q - B q) % 2 = 0 ∧
      (A q % 2 = 1 →
        Reach G (fun i => if i = q then A q - 1 else A i)
                (fun i => if i = q then B q - 1 else B i)) := by
  induction p with
  | refl => exact ⟨Nat.le_refl _, by simp, fun _ => .refl _⟩
  | @tail Y Z prev s ih =>
    have l1 := load_wt_reach h r m prev
    have l2 := load_wt_step h r m s
    obtain ⟨yq, ypar, yreach⟩ := ih (by omega)
    obtain ⟨u, v, e, _, hu, hv, ho⟩ := s
    have mv := load_move e hu hv ho (wt h r m)
    have wv : wt h r m v = 2 * wt h r m u := by omega
    have wupos : 0 < wt h r m u := Nat.one_le_two_pow
    have vnq : v ≠ q := by rintro rfl; omega
    by_cases uq : u = q
    · subst uq
      refine ⟨by omega, by omega, fun odd => .tail (yreach odd)
        ⟨u, v, e, by simp; omega, by simp; omega, by simp [vnq]; omega,
          fun i iu iv => by simp [iu, ho i iu iv]⟩⟩
    · have zq : Z q = Y q := ho q (Ne.symm uq) (Ne.symm vnq)
      refine ⟨by omega, by omega, fun odd => .tail (yreach odd)
        ⟨u, v, e, by simp [uq]; omega, by simp [uq]; omega, by simp [vnq]; omega,
          fun i iu iv => by
            by_cases iq : i = q
            · subst iq; simp [zq]
            · simp [iq, ho i iu iv]⟩⟩

theorem drop_one_split {A B : Board V} (p : Reach G A B)
    (drop : load (wt h r m) A = load (wt h r m) B + 1) :
    ∃ Y Z u v, Reach G A Y ∧ load (wt h r m) A = load (wt h r m) Y ∧
      G.Adj u v ∧ wt h r m u = 1 ∧ wt h r m v = 1 ∧ 2 ≤ Y u ∧
      Z = (fun i => if i = u then Y u - 2 else if i = v then Y v + 1 else Y i) ∧
      Reach G Z B ∧ load (wt h r m) Z = load (wt h r m) B := by
  induction p with
  | refl => omega
  | @tail Y Z prev s ih =>
    have l1 := load_wt_reach h r m prev
    have l2 := load_wt_step h r m s
    by_cases zstep : load (wt h r m) Y = load (wt h r m) Z
    · obtain ⟨Y0, Z0, u, v, r1, e1, adj, wu, wv, yu, zeq, r2, e2⟩ := ih (by omega)
      exact ⟨Y0, Z0, u, v, r1, e1, adj, wu, wv, yu, zeq, .tail r2 s, by omega⟩
    · obtain ⟨u, v, e, hge, hu, hv, ho⟩ := s
      have mv := load_move e hu hv ho (wt h r m)
      have eqw : 2 * wt h r m u = wt h r m v + 1 := by omega
      have wv : wt h r m v = 1 := by
        unfold wt at eqw ⊢
        cases hl : level h r m v with
        | zero => rfl
        | succ k' => rw [hl, Nat.pow_succ] at eqw; omega
      have wu : wt h r m u = 1 := by omega
      have zeq : Z = (fun i => if i = u then Y u - 2 else if i = v then Y v + 1 else Y i) := by
        funext i
        by_cases iu : i = u
        · subst iu; simp; omega
        by_cases iv : i = v
        · subst iv; simp [iu, hv]
        simp [iu, iv, ho i iu iv]
      exact ⟨Y, Z, u, v, prev, by omega, e, wu, wv, hge, zeq, .refl Z, rfl⟩

theorem zero_loss_shift {A B : Board V} (p : Reach G A B)
    (eq : load (wt h r m) A = load (wt h r m) B)
    {u v : V} (hne : u ≠ v) (wu : wt h r m u = 1) (wv : wt h r m v = 1) (bu : 2 ≤ B u) :
    Reach G (fun i => if i = u then A u - 2 else if i = v then A v + 1 else A i)
            (fun i => if i = u then B u - 2 else if i = v then B v + 1 else B i) := by
  induction p with
  | refl => exact .refl _
  | @tail Y Z prev s ih =>
    have l1 := load_wt_reach h r m prev
    have l2 := load_wt_step h r m s
    obtain ⟨a, b, e, hge, ha, hb, ho⟩ := s
    have mv := load_move e ha hb ho (wt h r m)
    have wb : wt h r m b = 2 * wt h r m a := by omega
    have wapos : 0 < wt h r m a := Nat.one_le_two_pow
    have bnu : b ≠ u := by rintro rfl; omega
    have bnv : b ≠ v := by rintro rfl; omega
    have yu : 2 ≤ Y u := by
      by_cases au : a = u
      · subst au; omega
      · have := ho u (Ne.symm au) bnu.symm; omega
    have st : Step G (fun i => if i = u then Y u - 2 else if i = v then Y v + 1 else Y i)
                     (fun i => if i = u then Z u - 2 else if i = v then Z v + 1 else Z i) := by
      refine ⟨a, b, e, ?_, ?_, ?_, ?_⟩
      · by_cases au : a = u
        · subst au; simp; omega
        by_cases av : a = v
        · subst av; simp [hne.symm]; omega
        simp [au, av]; omega
      · by_cases au : a = u
        · subst au; simp; omega
        by_cases av : a = v
        · subst av; simp [hne.symm]; omega
        simp [au, av]; omega
      · simp [bnu, bnv]; omega
      · intro i ia ib
        have hi := ho i ia ib
        by_cases iu : i = u
        · subst iu; simp [hi]
        by_cases iv : i = v
        · subst iv; simp [iu, hi]
        simp [iu, iv, hi]
    exact .tail (ih (by omega) yu) st

theorem far_chunk_play {S : Board V} (c : PairStock S x y) (f : Far h D x y m)
    {E : Board V} (sub : leBoard E D) (enough : mass E ≤ mass S) :
    CoversDist G (scale (2 ^ m) S) E := by
  induction n : mass E using Nat.strongRecOn generalizing S E with
  | ind n ih =>
    by_cases z : mass E = 0
    · exact ⟨_, .refl _, fun i => by have := mass_eq_zero_iff.mp z i; omega⟩
    obtain ⟨w, hw⟩ := positive_site (B := E) (by omega)
    obtain ⟨u, hu⟩ := positive_site (B := S) (by omega)
    obtain ⟨E', de, subE', me⟩ := take_pile (a := 1) (v := w) hw
    obtain ⟨S', su, subS', ms⟩ := take_pile (a := 1) (v := u) hu
    have split : scale (2 ^ m) S = addBoard (scale (2 ^ m) S') (single u (2 ^ m)) := by
      rw [su]; funext i; by_cases e : i = u <;> simp [addBoard, scale, single, e, Nat.mul_add]
    have uxy : u = x ∨ u = y := by
      by_contra no; push Not at no; have := c u no.1 no.2; omega
    have dw : 0 < D w := Nat.lt_of_lt_of_le hw (sub w)
    have duw : dist h u w = m := by
      rw [dist_symm h u w]
      rcases uxy with rfl | rfl
      · exact (f w dw).1
      · exact (f w dw).2
    rw [split, de]
    exact coversDist_add G
      (ih (mass E') (by omega) (thinner c subS') (leBoard_trans subE' sub) (by omega) rfl)
      ((delivers_iff_coversDist_single G).mp
        (delivers_of_walkLen G (metric h u w).1 (by simp [single, duw])))

theorem far_residue_loss (hne : x ≠ y) (c : PairStock C x y) (f : Far h D x y m)
    (fail : ¬ CoversDist G C D) (base : mass D * 2 ^ m ≤ mass C) :
    mass (chunks m C) + 1 = mass D ∧
    mass (tail m C) + mass D * 2 ^ m = mass C + 2 ^ m ∧
    ∀ z, 0 < D z → ¬ Solves G (tail m C) z := by
  have cch : PairStock (chunks m C) x y := fun i ix iy => by simp [chunks, c i ix iy]
  have ctl : PairStock (tail m C) x y := fun i ix iy => by simp [tail, c i ix iy]
  have fewer : mass (chunks m C) < mass D := by
    by_contra ge; push Not at ge
    apply fail
    apply coversDist_mono G _ (far_chunk_play h cch f (leBoard_refl D) ge)
    intro i; exact Nat.mul_div_le _ _
  have small : mass (tail m C) < 2 * 2 ^ m := by
    rw [pair_sum hne ctl]
    have hx : tail m C x < 2 ^ m := Nat.mod_lt _ Nat.one_le_two_pow
    have hy : tail m C y < 2 ^ m := Nat.mod_lt _ Nat.one_le_two_pow
    omega
  have q := remainder_count m C
  have eq : mass (chunks m C) + 1 = mass D := by
    apply Nat.le_antisymm fewer
    by_contra u; push Not at u
    have mul := Nat.mul_le_mul_right (2 ^ m) u
    rw [Nat.succ_mul, Nat.succ_mul] at mul; omega
  have j := congrArg (fun a => a * 2 ^ m) eq
  simp only [Nat.succ_mul] at j
  refine ⟨eq, by omega, fun z hz w => ?_⟩
  obtain ⟨D', de, subD', md⟩ := take_pile (a := 1) (v := z) hz
  have a := far_chunk_play h cch f subD' (by omega)
  have r := coversDist_add G a ((delivers_iff_coversDist_single G).mp w)
  rw [← de, remainder_split] at r
  exact fail r

/-- **Sharp `δ = 2` interchangeability:** any two-source payment of mass `< 2^m + 2`
    solving the latest-meeting request `r` also solves every requested vertex on the sphere. -/
theorem near_exact_interchange (hne : x ≠ y) (c : PairStock C x y) (f : Far h D x y m)
    (hr : 0 < D r) (le : k ≤ m) (sp : Sep h r m k x y)
    (top : ∀ z, 0 < D z → ∃ j, j ≤ k ∧ Meet h z m j x y)
    (w : Solves G C r) (small : mass C < 2 ^ m + 2) :
    ∀ z, 0 < D z → Solves G C z := by
  have lo := (shape h hne c (f r hr).1 (f r hr).2 w).1
  by_cases eq0 : mass C = 2 ^ m
  · exact exact_interchange h hne c f hr le sp top w eq0
  have eq1 : mass C = 2 ^ m + 1 := by omega
  have mpos : 0 < m := by
    by_contra hm0
    have ex := (dist_eq_zero_iff h).mp (show dist h r x = 0 by have := (f r hr).1; omega)
    have ey := (dist_eq_zero_iff h).mp (show dist h r y = 0 by have := (f r hr).2; omega)
    exact hne (ex.symm.trans ey)
  have pow_ge2 : 2 ≤ 2 ^ m := by
    cases hm : m with
    | zero => omega
    | succ m' => rw [Nat.pow_succ]; have : 0 < 2 ^ m' := Nat.one_le_two_pow; omega
  have wx : wt h r m x = 1 := by simp [wt, level, (f r hr).1]
  have wy : wt h r m y = 1 := by simp [wt, level, (f r hr).2]
  have wr : wt h r m r = 2 ^ m := by simp [wt, level, dist_self]
  have loadC : load (wt h r m) C = 2 ^ m + 1 := by
    rw [load_wt_pair h hne c (f r hr).1 (f r hr).2, eq1]
  obtain ⟨E, p, er⟩ := w
  have loadE_lo : 2 ^ m ≤ load (wt h r m) E := by
    have leE := le_load_of_mem (wt h r m) E r
    have := Nat.mul_le_mul_left (2 ^ m) er
    rw [wr] at leE; omega
  have loadE_hi := load_wt_reach h r m p
  by_cases zdrop : load (wt h r m) E = 2 ^ m + 1
  · have sumC := pair_sum hne c
    have odd_src : ∃ q, (q = x ∨ q = y) ∧ C q % 2 = 1 := by
      by_cases ox : C x % 2 = 1
      · exact ⟨x, .inl rfl, ox⟩
      · exact ⟨y, .inr rfl, by
          have : (2 ^ m) % 2 = 0 := by
            cases hm : m with
            | zero => omega
            | succ m' => rw [Nat.pow_succ]; omega
          omega⟩
    obtain ⟨q, qxy, qodd⟩ := odd_src
    have wq : wt h r m q = 1 := by rcases qxy with rfl | rfl <;> assumption
    have qnr : q ≠ r := by rintro rfl; omega
    let C' : Board V := fun i => if i = q then C q - 1 else C i
    have reach' := (zero_loss_parity h p (r := r) (m := m) (by omega) wq).2.2 qodd
    have sol' : Solves G C' r := ⟨_, reach', by simp [qnr.symm]; omega⟩
    have subC' : leBoard C' C := fun i => by by_cases iq : i = q <;> simp [C', iq]
    have eqC' : addBoard C' (single q 1) = C := funext fun i => by
      by_cases iq : i = q <;> simp [C', addBoard, single, iq]; omega
    have mC' : mass C' = 2 ^ m := by
      have ma := mass_add C' (single q 1); rw [eqC', mass_single] at ma; omega
    exact fun z hz => solves_mono G subC' (exact_interchange h hne (thinner c subC') f hr le sp top sol' mC' z hz)
  · obtain ⟨Y, Z, u, v, r1, e1, adj, wu, wv, yu, zeq, r2, e2⟩ :=
      drop_one_split h p (r := r) (m := m) (by omega)
    have yule := (zero_loss_parity h r1 e1 wu).1
    have yvle := (zero_loss_parity h r1 e1 wv).1
    have uxy : u = x ∨ u = y := by
      by_contra no; push Not at no; have := c u no.1 no.2; omega
    have uvne : u ≠ v := G.ne_of_adj adj
    have vxy : v = x ∨ v = y := by
      by_contra no; push Not at no
      have cv : C v = 0 := c v no.1 no.2
      have zv : Z v = 1 := by rw [zeq]; simp [uvne.symm]; omega
      have evpar := (zero_loss_parity h r2 e2 wv).2.1
      have evle := (zero_loss_parity h r2 e2 wv).1
      have vnr : v ≠ r := by rintro rfl; omega
      have hle : leBoard (addBoard (single r (2 ^ m)) (single v 1)) (fun i => wt h r m i * E i) := by
        intro i
        by_cases ir : i = r
        · subst ir; simp [addBoard, single, vnr.symm, wr]; simpa using Nat.mul_le_mul_left (2 ^ m) er
        by_cases iv : i = v
        · subst iv; simp [addBoard, single, ir, wv]; omega
        simp [addBoard, single, ir, iv]
      have bigE := mass_mono hle
      rw [mass_add, mass_single, mass_single] at bigE
      change 2 ^ m + 1 ≤ load (wt h r m) E at bigE; omega
    let C1 : Board V := fun i => if i = u then C u - 2 else if i = v then C v + 1 else C i
    have st1 : Step G C C1 :=
      ⟨u, v, adj, by omega, by simp [C1]; omega, by simp [C1, uvne.symm],
        fun i iu iv => by simp [C1, iu, iv]⟩
    have sh := zero_loss_shift h r1 e1 uvne wu wv yu
    rw [← zeq] at sh
    have sol1 : Solves G C1 r := ⟨E, reach_trans G sh r2, er⟩
    have ps1 : PairStock C1 x y := fun i ix iy => by
      have iu : i ≠ u := by rcases uxy with rfl | rfl <;> assumption
      have iv : i ≠ v := by rcases vxy with rfl | rfl <;> assumption
      simp [C1, iu, iv, c i ix iy]
    have mC1 : mass C1 = 2 ^ m := by
      have mv := load_move (C := C) (D := C1) adj (by simp [C1]; omega)
        (by simp [C1, uvne.symm]) (fun i iu iv => by simp [C1, iu, iv]) (fun _ => 1)
      have hl : ∀ B : Board V, load (fun _ => 1) B = mass B := fun B => by simp [load, mass]
      rw [hl, hl] at mv; omega
    have allz := exact_interchange h hne ps1 f hr le sp top sol1 mC1
    intro z hz
    obtain ⟨Ez, rz, hz'⟩ := allz z hz
    exact ⟨Ez, reach_head G st1 rz, hz'⟩

/-! ### Strong Target on `{x, y}` and failure dichotomy -/

theorem pair_strong_target (hne : x ≠ y) (c : PairStock C x y) (f : Far h D x y m)
    (hr : 0 < D r) (le : k ≤ m) (sp : Sep h r m k x y)
    (top : ∀ z, 0 < D z → ∃ j, j ≤ k ∧ Meet h z m j x y)
    (budget : piRooted h r (mass D) + 1 ≤ mass C + supportSize D)
    (slack : piRooted h r (mass D) ≤ mass D * 2 ^ m + supportSize D + 2 * D r) :
    CoversDist G C D := by
  have pos : 0 < mass D := Nat.lt_of_lt_of_le hr (le_mass_of_mem D r)
  have hpr := piRooted_ge_pow h (f r hr).1 (mass D)
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hmul : mass D ≤ mass D * 2 ^ m := Nat.le_mul_of_pos_right _ hpow
  let m0 := piRooted h r (mass D) + 1 - supportSize D
  obtain ⟨C0, subC0, mC0⟩ := trim_board C m0 (by omega)
  have ps0 : PairStock C0 x y := thinner c subC0
  let A := decAt (marks D) r
  have ex : Extra D A := fun i => by
    by_cases e : i = r
    · subst e; simp [A, decAt, marks, hr]
    · simp [A, decAt, marks, e]; split <;> omega
  have a0 : A r = 0 := by simp [A, decAt, marks, hr]
  have mA : mass A + 1 = supportSize D := mass_decAt (by simp [marks, hr])
  have win : Delivers G (addBoard C0 A) r (mass D) :=
    (piRooted_spec h r (mass D)).1 _ (by rw [mass_add, mC0]; omega)
  have fl : ∀ U z, leBoard U C0 → (z = r ∨ 0 < D z) → Solves G U z → 2 ^ m ≤ mass U := by
    intro U z hU hz sol
    have dz : 0 < D z := by rcases hz with rfl | p <;> assumption
    exact (shape h hne (thinner ps0 hU) (f z dz).1 (f z dz).2 sol).1
  have ch : ∀ U, leBoard U C0 → Solves G U r → mass U < 2 ^ m + 2 →
      ∀ z, 0 < D z → Solves G U z :=
    fun U hU sol lt => near_exact_interchange h hne (thinner ps0 hU) f hr le sp top sol lt
  obtain ⟨B, bsub, bm, bcov⟩ :=
    redirect_unit (Q := 2 ^ m) (δ := 2) ex a0 (Nat.le_refl _) win fl ch (by rw [mC0]; omega)
  rw [equal_of_mass bsub bm] at bcov
  exact coversDist_mono G subC0 bcov

theorem pair_strong_global (hne : x ≠ y) (c : PairStock C x y) (f : Far h D x y m)
    (pos : 0 < mass D)
    (budget : piK h (mass D) + 1 ≤ mass C + supportSize D)
    (slack : piK h (mass D) ≤ mass D * 2 ^ m + supportSize D + 2) :
    CoversDist G C D := by
  obtain ⟨r, k, hr, km, _, sp, top⟩ := latest h pos f
  have hle := piRooted_le_piK h r (mass D)
  exact pair_strong_target h hne c f hr km sp top (by omega) (by omega)

theorem pair_strong_failure (hne : x ≠ y) (c : PairStock C x y) (f : Far h D x y m)
    (pos : 0 < mass D)
    (budget : piK h (mass D) + 1 ≤ mass C + supportSize D)
    (fail : ¬ CoversDist G C D) :
    ∃ r k, 0 < D r ∧ k ≤ m ∧ Meet h r m k x y ∧ Sep h r m k x y ∧
      (∀ z, 0 < D z → ∃ j, j ≤ k ∧ Meet h z m j x y) ∧
      mass D * 2 ^ m + supportSize D + 2 * D r < piRooted h r (mass D) ∧
      mass D * 2 ^ m + 2 * D r + 2 ≤ mass C ∧
      (∀ z, 0 < D z → ¬ Solves G (tail m C) z) ∧
      (∀ z j, 0 < D z → Meet h z m j x y → 2 * D r + 3 < 2 ^ j) := by
  obtain ⟨r, k, hr, km, mr, sp, top⟩ := latest h pos f
  have rle := piRooted_le_piK h r (mass D)
  have hsz := supportSize_le_mass D
  have big_pr : mass D * 2 ^ m + supportSize D + 2 * D r < piRooted h r (mass D) := by
    by_contra hc; push Not at hc
    exact fail (pair_strong_target h hne c f hr km sp top (by omega) hc)
  have big_C : mass D * 2 ^ m + 2 * D r + 2 ≤ mass C := by omega
  obtain ⟨ch_eq, tl_eq, hrem⟩ := far_residue_loss h hne c f fail (by omega)
  refine ⟨r, k, hr, km, mr, sp, top, big_pr, big_C, hrem, ?_⟩
  intro z j hz vz
  have ctl : PairStock (tail m C) x y := fun i ix iy => by simp [tail, c i ix iy]
  have fz : ¬ Delivers G (addBoard (single x (tail m C x)) (single y (tail m C y))) z 1 := by
    change ¬ Solves G (supply x y (tail m C x, tail m C y)) z
    rw [← pair_form hne ctl]; exact hrem z hz
  have en : ¬ (2 ^ m * 1 + 2 ^ j ≤ tail m C x + tail m C y + 1) := fun o => fz (via_enough h vz o)
  have hsum : mass (tail m C) = tail m C x + tail m C y := pair_sum hne ctl
  omega

end Cone

/-! ## Sharpness witness `G12`: `δ = 2` in near-exact interchange is tight -/

section SharpG12

def adj12 (u v : Fin 12) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 4) || (a == 4 && b == 5) || (a == 2 && b == 5) ||
  (a == 0 && b == 6) || (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 2 && b == 8) ||
  (a == 1 && b == 7) ||
  (a == 4 && b == 9) || (a == 3 && b == 9) ||
  (a == 1 && b == 10) || (a == 10 && b == 11) || (a == 3 && b == 11)

def G12 : SimpleGraph (Fin 12) where
  Adj u v := adj12 u v = true
  symm := ⟨fun {u v} => by revert u v; decide⟩
  loopless := ⟨fun v => by revert v; decide⟩

instance (u v : Fin 12) : Decidable (G12.Adj u v) :=
  inferInstanceAs (Decidable (adj12 u v = true))

def L12 : Fin 12 → List Fee
  | ⟨0, _⟩  => [(0, 8), (1, 0)]
  | ⟨1, _⟩  => [(0, 1), (8, 0)]
  | ⟨2, _⟩  => [(0, 8), (4, 6), (8, 0)]
  | ⟨3, _⟩  => [(0, 8), (8, 0)]
  | ⟨4, _⟩  => [(0, 16), (1, 8), (2, 0)]
  | ⟨5, _⟩  => [(0, 16), (3, 8), (4, 0)]
  | ⟨6, _⟩  => [(0, 4), (2, 0)]
  | ⟨7, _⟩  => [(0, 2), (4, 0)]
  | ⟨8, _⟩  => [(0, 4), (4, 2), (8, 0)]
  | ⟨9, _⟩  => [(0, 16), (3, 8), (4, 0)]
  | ⟨10, _⟩ => [(0, 2), (8, 1), (16, 0)]
  | ⟨11, _⟩ => [(0, 4), (8, 3), (16, 0)]

set_option maxHeartbeats 2000000 in
theorem G12_exact : Exact G12 0 1 L12 where
  left := by decide
  right := by decide
  close := by decide
  make := by decide

def dist12 (u v : Fin 12) : Nat :=
  match u.val, v.val with
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 3 | 0, 3 => 3 | 0, 4 => 1 | 0, 5 => 2
  | 0, 6 => 1 | 0, 7 => 2 | 0, 8 => 3 | 0, 9 => 2 | 0, 10 => 4 | 0, 11 => 4
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 3 | 1, 4 => 4 | 1, 5 => 4
  | 1, 6 => 2 | 1, 7 => 1 | 1, 8 => 2 | 1, 9 => 4 | 1, 10 => 1 | 1, 11 => 2
  | 2, 0 => 3 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 2 | 2, 5 => 1
  | 2, 6 => 3 | 2, 7 => 2 | 2, 8 => 1 | 2, 9 => 3 | 2, 10 => 4 | 2, 11 => 5
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 3
  | 3, 6 => 4 | 3, 7 => 4 | 3, 8 => 5 | 3, 9 => 1 | 3, 10 => 2 | 3, 11 => 1
  | _, _ => 0

private theorem G12_step_dist (r : Fin 12) (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3)
    {u v : Fin 12} (e : G12.Adj u v) : dist12 r v ≤ dist12 r u + 1 := by
  rcases hr with rfl | rfl | rfl | rfl <;> (revert u v e; decide)

private theorem G12_walk_ge (r : Fin 12) (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3)
    {u v : Fin 12} {k : Nat} (w : WalkLen G12 u v k) :
    dist12 r v ≤ dist12 r u + k := by
  induction w with
  | refl => omega
  | @step _ _ _ _ e _ ih => have := G12_step_dist r hr e; omega

private theorem G12_walk_from (r : Fin 12) (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3)
    (v : Fin 12) : WalkLen G12 r v (dist12 r v) := by
  have h1 : ∀ u v : Fin 12, adj12 u v = true → WalkLen G12 u v 1 := fun _ _ e => .step e (.refl _)
  have h2 : ∀ u a v : Fin 12, adj12 u a = true → adj12 a v = true → WalkLen G12 u v 2 :=
    fun _ _ _ e1 e2 => .step e1 (.step e2 (.refl _))
  have h3 : ∀ u a b v : Fin 12, adj12 u a = true → adj12 a b = true → adj12 b v = true →
      WalkLen G12 u v 3 := fun _ _ _ _ e1 e2 e3 => .step e1 (.step e2 (.step e3 (.refl _)))
  have h4 : ∀ u a b c v : Fin 12, adj12 u a = true → adj12 a b = true → adj12 b c = true →
      adj12 c v = true → WalkLen G12 u v 4 :=
    fun _ _ _ _ _ e1 e2 e3 e4 => .step e1 (.step e2 (.step e3 (.step e4 (.refl _))))
  have h5 : ∀ u a b c d v : Fin 12, adj12 u a = true → adj12 a b = true → adj12 b c = true →
      adj12 c d = true → adj12 d v = true → WalkLen G12 u v 5 :=
    fun _ _ _ _ _ _ e1 e2 e3 e4 e5 => .step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.refl _)))))
  rcases hr with rfl | rfl | rfl | rfl
  · match v with
    | ⟨0, _⟩  => exact .refl 0 | ⟨1, _⟩  => exact h3 0 6 7 1 rfl rfl rfl
    | ⟨2, _⟩  => exact h3 0 4 5 2 rfl rfl rfl | ⟨3, _⟩  => exact h3 0 4 9 3 rfl rfl rfl
    | ⟨4, _⟩  => exact h1 0 4 rfl | ⟨5, _⟩  => exact h2 0 4 5 rfl rfl
    | ⟨6, _⟩  => exact h1 0 6 rfl | ⟨7, _⟩  => exact h2 0 6 7 rfl rfl
    | ⟨8, _⟩  => exact h3 0 6 7 8 rfl rfl rfl | ⟨9, _⟩  => exact h2 0 4 9 rfl rfl
    | ⟨10, _⟩ => exact h4 0 6 7 1 10 rfl rfl rfl rfl | ⟨11, _⟩ => exact h4 0 4 9 3 11 rfl rfl rfl rfl
  · match v with
    | ⟨0, _⟩  => exact h3 1 7 6 0 rfl rfl rfl | ⟨1, _⟩  => exact .refl 1
    | ⟨2, _⟩  => exact h3 1 7 8 2 rfl rfl rfl | ⟨3, _⟩  => exact h3 1 10 11 3 rfl rfl rfl
    | ⟨4, _⟩  => exact h4 1 7 6 0 4 rfl rfl rfl rfl | ⟨5, _⟩  => exact h4 1 7 8 2 5 rfl rfl rfl rfl
    | ⟨6, _⟩  => exact h2 1 7 6 rfl rfl | ⟨7, _⟩  => exact h1 1 7 rfl
    | ⟨8, _⟩  => exact h2 1 7 8 rfl rfl | ⟨9, _⟩  => exact h4 1 10 11 3 9 rfl rfl rfl rfl
    | ⟨10, _⟩ => exact h1 1 10 rfl | ⟨11, _⟩ => exact h2 1 10 11 rfl rfl
  · match v with
    | ⟨0, _⟩  => exact h3 2 5 4 0 rfl rfl rfl | ⟨1, _⟩  => exact h3 2 8 7 1 rfl rfl rfl
    | ⟨2, _⟩  => exact .refl 2 | ⟨3, _⟩  => exact h4 2 5 4 9 3 rfl rfl rfl rfl
    | ⟨4, _⟩  => exact h2 2 5 4 rfl rfl | ⟨5, _⟩  => exact h1 2 5 rfl
    | ⟨6, _⟩  => exact h3 2 8 7 6 rfl rfl rfl | ⟨7, _⟩  => exact h2 2 8 7 rfl rfl
    | ⟨8, _⟩  => exact h1 2 8 rfl | ⟨9, _⟩  => exact h3 2 5 4 9 rfl rfl rfl
    | ⟨10, _⟩ => exact h4 2 8 7 1 10 rfl rfl rfl rfl | ⟨11, _⟩ => exact h5 2 5 4 9 3 11 rfl rfl rfl rfl rfl
  · match v with
    | ⟨0, _⟩  => exact h3 3 9 4 0 rfl rfl rfl | ⟨1, _⟩  => exact h3 3 11 10 1 rfl rfl rfl
    | ⟨2, _⟩  => exact h4 3 9 4 5 2 rfl rfl rfl rfl | ⟨3, _⟩  => exact .refl 3
    | ⟨4, _⟩  => exact h2 3 9 4 rfl rfl | ⟨5, _⟩  => exact h3 3 9 4 5 rfl rfl rfl
    | ⟨6, _⟩  => exact h4 3 9 4 0 6 rfl rfl rfl rfl | ⟨7, _⟩  => exact h4 3 11 10 1 7 rfl rfl rfl rfl
    | ⟨8, _⟩  => exact h5 3 9 4 5 2 8 rfl rfl rfl rfl rfl | ⟨9, _⟩  => exact h1 3 9 rfl
    | ⟨10, _⟩ => exact h2 3 11 10 rfl rfl | ⟨11, _⟩ => exact h1 3 11 rfl

theorem G12_connected : Connected G12 := fun u v =>
  ⟨dist12 0 u + dist12 0 v,
    walkLen_trans G12 (walkLen_symm G12 (G12_walk_from 0 (.inl rfl) u)) (G12_walk_from 0 (.inl rfl) v)⟩

theorem G12_dist_eq (r : Fin 12) (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (v : Fin 12) :
    dist G12_connected r v = dist12 r v := by
  apply dist_eq G12_connected
  refine ⟨G12_walk_from r hr v, fun k w => ?_⟩
  have ge := G12_walk_ge r hr w
  have z : dist12 r r = 0 := by rcases hr with rfl | rfl | rfl | rfl <;> rfl
  omega

/-- **Sharpness of `δ = 2`:** in `G12`, `x = 0` and `y = 1` lie at common distance `m = 3` from
    both `r = 2` and `z = 3`, both have first-meeting level `k = 3`, yet `(4, 6)` of mass
    `10 = 2^3 + 2` solves `r = 2` and fails `z = 3`. -/
theorem delta_two_sharp :
    let B := supply (0 : Fin 12) 1 (4, 6)
    let D := addBoard (single (2 : Fin 12) 1) (single (3 : Fin 12) 1)
    PairStock B 0 1 ∧ mass B = 2 ^ 3 + 2 ∧
    Far G12_connected D 0 1 3 ∧
    Sep G12_connected 2 3 3 0 1 ∧ Sep G12_connected 3 3 3 0 1 ∧
    Solves G12 B 2 ∧ ¬ Solves G12 B 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v v0 v1; simp [supply, addBoard, single, v0, v1]
  · simp [supply, mass_add, mass_single]
  · intro u hu
    have h23 : u = 2 ∨ u = 3 := by revert u hu; decide
    rcases h23 with rfl | rfl
    · exact ⟨G12_dist_eq 2 (.inr (.inr (.inl rfl))) 0, G12_dist_eq 2 (.inr (.inr (.inl rfl))) 1⟩
    · exact ⟨G12_dist_eq 3 (.inr (.inr (.inr rfl))) 0, G12_dist_eq 3 (.inr (.inr (.inr rfl))) 1⟩
  · intro v a b
    unfold Near level at a b
    rw [G12_dist_eq 2 (.inr (.inr (.inl rfl))) v] at a b
    rw [G12_dist_eq 0 (.inl rfl) v] at a
    rw [G12_dist_eq 1 (.inr (.inl rfl)) v] at b
    revert v a b; decide
  · intro v a b
    unfold Near level at a b
    rw [G12_dist_eq 3 (.inr (.inr (.inr rfl))) v] at a b
    rw [G12_dist_eq 0 (.inl rfl) v] at a
    rw [G12_dist_eq 1 (.inr (.inl rfl)) v] at b
    revert v a b; decide
  · exact exact_realize G12_exact (c := (4, 6)) (z := 2) (by decide)
  · rw [exact_one (by decide) G12_exact]; decide

end SharpG12

end PaperL2.Flux
