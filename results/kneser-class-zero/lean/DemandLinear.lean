import DemandMetric
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V]

theorem from_pile (h : Connected G) (B : Board V) (x : V) (C : Board V)
    (enough : bill G (cost h) B x ≤ C x) : CoversDist G C B := by
  induction n : mass G B using Nat.strongRecOn generalizing C B with
  | ind n ih =>
    by_cases z : mass G B = 0
    · refine ⟨C,.refl _,fun y => ?_⟩
      have := (total_eq_zero_iff.mp z) y (G.complete y)
      omega
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=B) (by omega)
    obtain ⟨D,hd,_,md⟩ := take_pile G (a:=1) (x:=y) hy
    rw [hd,bill_add_one] at enough
    obtain ⟨A,ha,_,_⟩ := take_pile G (B:=C) (x:=x) (a:=cost h x y) (by omega)
    have e := congrFun ha x
    simp only [addBoard,single,↓reduceIte] at e
    rw [ha,hd]
    exact coversDist_add G (ih (mass G D) (by omega) D A (by omega) rfl)
      (delivers_iff_coversDist_single.mp (path_cost h x y))

theorem add_large (h : Connected G) (B E : Board V)
    {a : Nat} (lo : piDist G h B ≤ a) (big : G.order * slope h E ≤ a) :
    piDist G h (addBoard B E) ≤ a + slope h E := by
  apply piDist_le_of_upper
  intro C m
  by_cases z : mass G E = 0
  · have e : addBoard B E = B := by
      funext y; simp [addBoard,(total_eq_zero_iff.mp z) y (G.complete y)]
    rw [e]
    exact (piDist_spec G h B).1 C (by omega)
  obtain ⟨u,_⟩ := positive_site (G:=G) (B:=E) (by omega)
  have pos := Nat.le_trans (mass_le_bill G (cost_pos h) E u) (bill_le h E u)
  obtain ⟨x,_,hx⟩ := exists_ge_of_total_gt G.verts C (slope h E)
    (show G.order * slope h E < mass G C by omega)
  obtain ⟨A,ha,_,ma⟩ := take_pile G (B:=C) (x:=x) (a:=slope h E) (by omega)
  rw [ha]
  exact coversDist_add G ((piDist_spec G h B).1 A (by omega))
    (from_pile h E x _ (by simpa [single] using bill_le h E x))

theorem linear_tail (f : Nat → Nat) (m n : Nat) (lo : ∀ k, k*m ≤ f k)
    (step : ∀ k, n ≤ k → f (k+1) ≤ f k + m) :
    ∃ K c, n ≤ K ∧ (∀ k, n ≤ k → k*m+c ≤ f k) ∧
      ∀ k, K ≤ k → f k = k*m+c := by
  obtain ⟨c,⟨K,hK,hc⟩,least⟩ := nat_least (fun c => ∃ k, n ≤ k ∧ f k - k*m = c)
    ⟨_,n,Nat.le_refl _,rfl⟩
  have lb (k : Nat) (hk : n ≤ k) : k*m+c ≤ f k := by
    have : c ≤ f k - k*m := Nat.le_of_not_gt fun lt => least _ lt ⟨k,hk,rfl⟩
    have := lo k
    omega
  refine ⟨K,c,hK,lb,?_⟩
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction i with
  | zero => rw [Nat.add_zero]; have := lo K; omega
  | succ i ih =>
    have := step (K+i) (by omega)
    have l := lb (K+i+1) (by omega)
    rw [← Nat.add_assoc]
    rw [Nat.succ_mul] at l ⊢
    omega

theorem distribution_tail (h : Connected G) (B : Board V) :
    ∃ K c, G.order ≤ K ∧ (∀ k, G.order ≤ k → k*slope h B+c ≤ piDist G h (scale k B)) ∧
      ∀ k, K ≤ k → piDist G h (scale k B) = k*slope h B+c := by
  have lb (k : Nat) : k * slope h B ≤ piDist G h (scale k B) := by
    rw [← slope_scale]
    exact lower h _
  apply linear_tail _ _ _ lb
  intro k hk
  have e : scale (k+1) B = addBoard (scale k B) B := by
    funext x; simp [scale,addBoard,Nat.succ_mul]
  rw [e]
  exact add_large h _ _ (Nat.le_refl _) (Nat.le_trans (Nat.mul_le_mul_right _ hk) (lb k))

theorem stack_floor (h : Connected G) {m : Nat} (diam : HasDiam G m) (k : Nat) :
    k * 2^m ≤ piK G h k := by
  obtain ⟨x,y,xy⟩ := diam.2
  have a := pile_lower h (single y k) x
  rw [single_bill,piDist_single_eq_piRooted,cost,dist_eq h xy] at a
  exact Nat.le_trans a (piRooted_le_piK G h y k)

theorem singleton_bound (h : Connected G) {m : Nat} (diam : HasDiam G m) (x : V) (k : Nat) :
    slope h (single x k) ≤ k * 2^m := by
  apply top_le
  intro u _
  rw [single_bill]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (bounded h diam u x))

theorem stack_window (h : Connected G) {m : Nat} (diam : HasDiam G m) (k : Nat) :
    k * 2^m ≤ piK G h k ∧ piK G h k ≤ k * 2^m + G.order * (2^m - 1) := by
  refine ⟨stack_floor h diam k,piK_le_of_upper G h k ?_⟩
  intro x C big
  apply delivers_iff_coversDist_single.mpr
  apply (piDist_spec G h (single x k)).1
  have w := (window h (single x k) 1 diam).2
  have e : scale 1 (single x k) = single x k := by funext y; simp [scale]
  rw [e,Nat.one_mul] at w
  have := singleton_bound h diam x k
  omega

theorem stack_tail (h : Connected G) {m : Nat} (diam : HasDiam G m) :
    ∃ K c, G.order ≤ K ∧ (∀ k, G.order ≤ k → k*2^m+c ≤ piK G h k) ∧
      ∀ k, K ≤ k → piK G h k = k*2^m+c := by
  apply linear_tail _ _ _ (stack_floor h diam)
  intro k hk
  apply piK_le_of_upper
  intro x C big
  apply delivers_iff_coversDist_single.mpr
  apply (piDist_spec G h (single x (k+1))).1
  have w := singleton_bound h diam x 1
  rw [Nat.one_mul] at w
  have e : single x (k+1) = addBoard (single x k) (single x 1) := by
    funext y; by_cases a : y = x <;> simp [addBoard,single,a]
  have b := piRooted_le_piK G h x k
  rw [← piDist_single_eq_piRooted] at b
  rw [e]
  have t := Nat.le_trans (Nat.mul_le_mul hk w) (stack_floor h diam k)
  have := add_large h _ _ b t
  omega

end Prepub.Demand
