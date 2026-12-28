import PebblingCore

namespace Prepub.Grid
set_option maxHeartbeats 1300000

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sum n f + f n

def W (n : Nat) (f : Nat → Nat) := sum n (fun i => 2^i * f i)
@[simp] theorem s0 (f : Nat → Nat) : sum 0 f=0 := rfl
theorem ss (n : Nat) (f : Nat → Nat) : sum (n+1) f = sum n f + f n := rfl
@[simp] theorem w0 (f : Nat → Nat) : W 0 f=0 := rfl
theorem ws (n : Nat) (f : Nat → Nat) : W (n+1) f = W n f + 2^n * f n := rfl

theorem congr_sum {n : Nat} {f g : Nat → Nat} (h : ∀ i, i<n → f i=g i) : sum n f=sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ss,ss,ih (fun i k => h i (by omega)),h n (by omega)]

theorem le_sum {n : Nat} {f g : Nat → Nat} (h : ∀ i, i<n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i k => h i (by omega))) (h n (by omega))

theorem add_sum (n : Nat) (f g : Nat → Nat) : sum n (fun i => f i+g i)=sum n f +sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ss,ih]; omega

theorem mul_sum (n c : Nat) (f : Nat → Nat) : sum n (fun i => c*f i)=c*sum n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [ss,ih,Nat.mul_add]

theorem sum_nil (n : Nat) : sum n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ss,ih]

theorem sum_site (n j c : Nat) : sum n (fun i => if i=j then c else 0) = if j<n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ss,ih]; split <;> split <;> split <;> omega

theorem W_nil (n : Nat) : W n (fun _ => 0) = 0 := by simp [W,sum_nil]

theorem W_site (n j c : Nat) :
    W n (fun i => if i=j then c else 0) = if j<n then 2^j*c else 0 := by
  unfold W
  rw [← sum_site]
  apply congr_sum; intro i _
  by_cases a : i=j <;> simp [a]

theorem add_W (n : Nat) (f g : Nat → Nat) : W n (fun i => f i+g i)=W n f + W n g := by
  simp only [W,Nat.mul_add,add_sum]

theorem mul_W (n c : Nat) (f : Nat → Nat) : W n (fun i => c*f i)=c*W n f := by
  unfold W; rw [← mul_sum]
  exact congr_sum (fun i _ => Nat.mul_left_comm _ _ _)

def skip (e : Nat → Nat) (i : Nat) := if e i = 0 then 2^i else 0
def unit (i : Nat) := if i=0 then 1 else 2
def miss (e : Nat → Nat) (i : Nat) := if e i = 0 then unit i else 0

/-- The demanded weight has a binary expansion, allowing two units at
the far row when the whole budget is demanded. -/
theorem digits (n : Nat) (hn : 1 ≤ n) (D : Nat) (bd : D ≤ 2^n) :
    ∃ e, W n e = D ∧ e n = 0 ∧
      (sum n (skip e) = 0 ∨ sum n (skip e) + D + 1 ≤ 2^n) := by
  induction n generalizing D with
  | zero => omega
  | succ n ih =>
    by_cases nz : n=0
    · subst n
      refine ⟨fun i => if i=0 then D else 0,by simp [ws],by decide +revert,?_⟩
      simp [ss,skip]; split <;> omega
    let u := if 2^n ≤ D then 1 else 0
    let d := D-2^n*u
    rw [Nat.pow_succ] at bd
    have t : d+2^n*u=D ∧ d ≤ 2^n ∧ (u=0 → d<2^n) ∧ (u=0 ∨ u=1) := by
      unfold d u; split <;> simp <;> omega
    obtain ⟨a,qa,_,sa⟩ := ih (by omega) d t.2.1
    let e (i : Nat) := if i<n then a i else if i=n then u else 0
    have l (i) (hi : i<n) : e i=a i := by simp [e,hi]
    have w : W n e = W n a := congr_sum (fun i hi => by rw [l i hi])
    have k : sum n (skip e) = sum n (skip a) :=
      congr_sum (fun i hi => by unfold skip; rw [l i hi])
    have en : e n=u := by simp [e]
    refine ⟨e,by rw [ws,w,qa,en]; exact t.1,by simp [e]; omega,?_⟩
    rw [ss,k,show skip e n = (if u=0 then 2^n else 0) by simp [skip,en],Nat.pow_succ]
    rcases t.2.2.2 with i|i <;> simp [i] at t ⊢ <;> omega

theorem miss_bound (n : Nat) (e : Nat → Nat) :
    sum n (miss e) ≤ sum n (skip e) ∧
    4 * sum n (miss e) ≤ 3 * sum n (skip e) + (if n=0 then 0 else if n=1 then 1 else 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ss,ss]
    have z : 4 ≤ 2^n ∨ n=0 ∨ n=1 := by
      by_cases j : 2 ≤ n
      · exact .inl (Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) j)
      omega
    unfold miss skip unit at *
    rcases z with z|z|z
    · have ne : n ≠ 0 := fun q => by subst n; contradiction
      have nt : n ≠ 1 := fun q => by subst n; contradiction
      simp [ne,nt] at ih ⊢; split <;> omega
    · subst n; simp at ih ⊢; split <;> omega
    · subst n; simp at ih ⊢; split <;> omega

theorem residual (a L w q F R r : Nat) (hn : 1 ≤ a) (hl : 1 ≤ L) (side : L ≤ 2^a)
    (small : w < 2^a) (_bound : q=0 ∨ q+1 ≤ w) (fraction : 4*q ≤ 3*w)
    (paid : L*w ≤ F) (cost : 2*R ≤ F+q*(L-1)) (top : 2^a*r < R+r) :
    R+r ≤ F := by
  have sub := Nat.mul_le_mul_left q (show L-1 ≤ L by omega)
  have val := Nat.mul_le_mul_right L fraction
  rw [Nat.mul_assoc,Nat.mul_assoc 3,Nat.mul_comm w L] at val
  by_cases z : a=1
  · subst a; simp at small top; have q0 : q=0 := by omega
    rw [q0,Nat.zero_mul] at cost; omega
  by_cases t : a=2
  · subst a; simp at small side top
    have v : 3*q ≤ 2*w := by omega
    have hh := Nat.mul_le_mul_right (L-1) v
    have rr := Nat.mul_le_mul_left w (show 4*(L-1) ≤ 3*L by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc 2] at hh
    rw [Nat.mul_left_comm w 4,Nat.mul_left_comm w 3,Nat.mul_comm w L] at rr
    omega
  have g : 8 ≤ 2^a := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 3 ≤ a by omega)
  have := Nat.mul_le_mul_right r g
  omega

def value (R : Nat → Nat) (i : Nat) := if i=0 then 2*R i else R i

theorem accounting (R : Nat → Nat) (L : Nat) (hl : 1 ≤ L) (e : Nat → Nat) (i : Nat) :
    let Q := value R i / L
    let U := value R i % L
    let A := L*Q + (if e i=0 then 0 else U)
    let T := L*e i - U
    2*R i ≤ 2^i*A + miss e i*(L-1) ∧
    L*Q ≤ A ∧ L*(Q+e i) ≤ value R i + T ∧ T+A = L*(Q+e i) := by
  dsimp only
  have d := Nat.mod_add_div (value R i) L
  have s := Nat.mod_lt (value R i) hl
  rw [Nat.mul_add L _ (e i)]
  have m : 2 ≤ 2^i ∨ i=0 := by
    by_cases h : i=0
    · exact .inr h
    exact .inl (Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 1 ≤ i by omega))
  have k : e i=0 ∨ L ≤ L*e i := by
    by_cases h : e i=0
    · exact .inl h
    exact .inr (Nat.le_mul_of_pos_right _ (by omega))
  by_cases j : e i=0
  · simp only [miss,j,↓reduceIte,Nat.mul_zero,Nat.zero_sub,Nat.add_zero,Nat.zero_add]
    rcases m with m|m
    · have h : i ≠ 0 := fun u => by subst i; contradiction
      have := Nat.mul_le_mul_right (L*(value R i/L)) m
      simp [value,unit,h] at *; omega
    subst i; simp [value,unit] at *; omega
  have u := k.resolve_left j
  simp only [miss,j,↓reduceIte,Nat.zero_mul,Nat.add_zero]
  rcases m with m|m
  · have h : i ≠ 0 := fun b => by subst i; contradiction
    have := Nat.mul_le_mul_right (L*(value R i/L)+value R i%L) m
    simp [value,h] at *; omega
  subst i; simp [value] at *; omega

/-- R is the row mass after reserving the far corner pile p. -/
theorem distribute (a L p : Nat) (R : Nat → Nat) (side : L ≤ 2^a) (hl : 1 ≤ L)
    (h : 2^a*L ≤ sum (a+1) R + p) :
    ∃ q t : Nat → Nat, 2^a ≤ W (a+1) q ∧ W (a+1) t ≤ p ∧
      ∀ i, i ≤ a → L*q i ≤ value R i + t i := by
  by_cases top : 2^a*(L-value R a) ≤ p
  · refine ⟨fun i => if i=a then 1 else 0, fun i => if i=a then L-value R a else 0,
        by simp [W_site],by simpa [W_site] using top,?_⟩
    intro i _
    by_cases e : i=a <;> simp [e] <;> omega
  have ha : 1 ≤ a := by
    by_cases e : a=0
    · subst a; simp [value,ss] at top h; omega
    omega
  have ht : 2^a*R a < sum a R+R a := by
    rw [Nat.mul_sub,show value R a=R a by simp [value,show a≠0 by omega]] at top
    rw [ss] at h; omega
  let Q (i) := value R i / L
  by_cases high : 2^a ≤ W a Q
  · refine ⟨Q,fun _ => 0,by rw [ws]; omega,by simp [W_nil],?_⟩
    intro i _
    simpa [Q,Nat.mul_comm] using Nat.div_mul_le_self (value R i) L
  obtain ⟨e,ew,ez,sk⟩ := digits a ha (2^a-W a Q) (by omega)
  let A (i) := L * Q i + (if e i=0 then 0 else value R i % L)
  let T (i) := L*e i - value R i % L
  let q (i) := Q i+e i
  have qa : W a q=2^a := by unfold q; rw [add_W]; omega
  have c (i : Nat) : 2*R i ≤ 2^i*A i + miss e i*(L-1) ∧
      L*Q i ≤ A i ∧ L*q i ≤ value R i + T i ∧ T i + A i = L*q i :=
    accounting R L hl e i
  have together : W a T + W a A = L*2^a := by
    rw [← add_W,← qa,← mul_W]
    exact congr_sum (fun i _ => by dsimp only; rw [(c i).2.2.2])
  have pay : L*W a Q ≤ W a A := by
    rw [← mul_W]
    exact le_sum (fun i _ => Nat.mul_le_mul_left _ (c i).2.1)
  have co : 2*sum a R ≤ W a A + sum a (miss e)*(L-1) := by
    unfold W
    rw [Nat.mul_comm (sum a (miss e)),← mul_sum,← mul_sum,← add_sum]
    exact le_sum (fun i _ => by rw [Nat.mul_comm (L-1)]; exact (c i).1)
  have mb := miss_bound a e
  have b := residual a L (W a Q) (sum a (miss e)) (W a A) (sum a R) (R a)
    ha hl side (by omega) (by omega) (by split at mb <;> (try split at mb) <;> omega) pay co ht
  refine ⟨q,T,by rw [ws,qa]; omega,?_,fun i _ => (c i).2.2.1⟩
  rw [ws,show T a=0 by simp [T,ez],Nat.mul_zero]
  rw [ss,Nat.mul_comm] at h
  omega
end Prepub.Grid
