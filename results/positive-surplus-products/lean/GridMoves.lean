import GridBudget
open GraphPebbling.Core
namespace Prepub.Grid
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V] {G H : Graph V}

def many (n : Nat) (A : Nat → Board V) : Board V := fun v => sum n (fun i => A i v)
def line (n : Nat) (f : Nat → V) (b : Nat → Nat) := many n (fun i => single (f i) (b i))

omit [DecidableEq V] in
theorem more (n : Nat) (A : Nat → Board V) : many (n+1) A = addBoard (many n A) (A n) := rfl

omit [DecidableEq V] in
theorem many_add (n : Nat) (A B : Nat → Board V) :
    many n (fun i => addBoard (A i) (B i)) = addBoard (many n A) (many n B) :=
  funext (fun _ => add_sum _ _ _)

omit [DecidableEq V] in
theorem mass_many (G : Graph V) (n : Nat) (A : Nat → Board V) :
    mass G (many n A) = sum n (fun i => mass G (A i)) := by
  induction n with
  | zero => exact total_zero_of_all_zero (by intro v _; rfl)
  | succ n ih => rw [ss,more,mass_add,ih]

omit [DecidableEq V] in
theorem many_play {n : Nat} {A B : Nat → Board V}
    (h : ∀ i, i<n → CoversDist G (A i) (B i)) : CoversDist G (many n A) (many n B) := by
  induction n with
  | zero => exact ⟨_,.refl _,leBoard_refl _⟩
  | succ n ih =>
    rw [more,more]
    exact coversDist_add G (ih (fun i k => h i (by omega))) (h n (by omega))

omit [DecidableEq V] in
theorem stay {A B : Board V} (le : leBoard B A) : CoversDist G A B :=
  ⟨_,.refl _,le⟩

omit [DecidableEq V] in
theorem follow {A B C : Board V} (i : CoversDist G A B) (j : CoversDist G B C) :
    CoversDist G A C := by
  obtain ⟨E,e,b⟩ := i
  obtain ⟨F,f,c⟩ := coversDist_mono G b j
  exact ⟨F,reach_trans e f,c⟩

theorem join (v : V) (a b : Nat) :
    addBoard (single v a) (single v b) = single v (a+b) := by
  funext x; unfold addBoard single; split <;> omega

theorem same (n : Nat) (v : V) (u : Nat → Nat) :
    many n (fun i => single v (u i)) = single v (sum n u) := by
  induction n with
  | zero => exact funext (fun x => by simp [many,single])
  | succ n ih => rw [more,ih,join,ss]

theorem enough (v : V) {a b : Nat} (h : a ≤ b) :
    leBoard (single v a) (single v b) := by intro z; unfold single; split <;> omega

omit [DecidableEq V] in
theorem walk {a : Nat} {f : Nat → V} (h : ∀ i, i<a → G.adj (f i) (f (i+1))) :
    WalkLen G (f 0) (f a) a := by
  induction a with
  | zero => exact .refl _
  | succ a ih =>
    exact walkLen_trans (ih (fun i k => h i (by omega))) (.step (h a (by omega)) (.refl _))

theorem fanout {a p : Nat} {f : Nat → V} (h : ∀ i, i<a → G.adj (f i) (f (i+1)))
    (t : Nat → Nat) (cost : W (a+1) t ≤ p) :
    CoversDist G (single (f 0) p) (line (a+1) f t) := by
  apply coversDist_mono G (enough (f 0) cost)
  unfold W line
  rw [← same]
  apply many_play; intro i k
  rw [← delivers_iff_coversDist_single]
  exact delivers_of_walkLen G (walk (a:=i) (f:=f) (fun j q => h j (by omega)))
    (by simp [single,Nat.mul_comm])

theorem sweep {a q : Nat} {f : Nat → V} (h : ∀ i, i<a → G.adj (f i) (f (i+1)))
    (b : Nat → Nat) (cost : 2^a*q ≤ W (a+1) b) :
    CoversDist G (line (a+1) f b) (single (f a) q) := by
  induction a generalizing q with
  | zero =>
    simp [ws] at cost
    have z : line 1 f b=single (f 0) (b 0) := by funext v; simp [line,many,ss]
    rw [z]; exact stay (enough _ cost)
  | succ a ih =>
    let m := q-b (a+1)
    have k : 2^a*(2*m) ≤ W (a+1) b := by
      rw [ws (a+1)] at cost
      rw [← Nat.mul_assoc,← Nat.pow_succ]
      unfold m; rw [Nat.mul_sub,show a.succ=a+1 from rfl]; omega
    have u := ih (fun i j => h i (by omega)) k
    have v : CoversDist G (single (f a) (2*m)) (single (f (a+1)) m) :=
      ⟨_,reach_edge_push G (h a (by omega)) m,leBoard_refl _⟩
    have w := coversDist_add G (follow u v) (stay (G:=G) (leBoard_refl (single (f (a+1)) (b (a+1)))))
    rw [join] at w
    exact follow w (stay (enough _ (by unfold m; omega)))

def matrix (a b : Nat) (f : Nat → Nat → V) (C : Board V) :=
  many (a+1) (fun i => line (b+1) (f i) (fun j => C (f i j)))

def Index (a b : Nat) (f : Nat → Nat → V) :=
  ∀ v, ∃ i j, i ≤ a ∧ j ≤ b ∧ ∀ x y, x ≤ a → y ≤ b → (v=f x y ↔ x=i ∧ y=j)

theorem reconstruct {a b : Nat} {f : Nat → Nat → V} (ix : Index a b f) (C : Board V) :
    matrix a b f C = C := by
  funext v
  obtain ⟨i,j,u,w,h⟩ := ix v
  unfold matrix many
  have eq : sum (a+1) (fun x => line (b+1) (f x) (fun y => C (f x y)) v) =
      sum (a+1) (fun x => if x=i then C v else 0) := by
    apply congr_sum; intro x hx
    have m : line (b+1) (f x) (fun y => C (f x y)) v =
        sum (b+1) (fun y => if y=j then (if x=i then C v else 0) else 0) := by
      apply congr_sum; intro y hy
      have t := h x y (by omega) (by omega)
      change (if v=f x y then C (f x y) else 0) = _
      by_cases g : v=f x y
      · have p := t.mp g
        simp [p.1,p.2,g]
      split <;> (try split) <;> (try split) <;> simp_all
    rw [m,sum_site]; simp [show j<b+1 by omega]
  rw [eq,sum_site]; simp [show i<a+1 by omega]

theorem area {a b : Nat} {f : Nat → Nat → V} (G : Graph V) (ix : Index a b f) (C : Board V) :
    mass G C = sum (a+1) (fun i => sum (b+1) (fun j => C (f i j))) := by
  have h := congrArg (mass G) (reconstruct ix C)
  rw [← h]
  simp only [matrix,line,mass_many,mass_single]

/-- Each Reach runs in a graph with only one of the two coordinate edge sets. -/
def Three (G H : Graph V) (C : Board V) (r : V) :=
  ∃ A B E, Reach G C A ∧ Reach H A B ∧ Reach G B E ∧ 1 ≤ E r

theorem execute {A B C : Board V} {r : V} (u : CoversDist G C A)
    (v : CoversDist H A B) (w : CoversDist G B (single r 1)) : Three G H C r := by
  obtain ⟨X,g,s⟩ := u
  obtain ⟨Y,h,t⟩ := coversDist_mono H s v
  obtain ⟨Z,k,l⟩ := coversDist_mono G t w
  exact ⟨X,Y,Z,g,h,k,by simpa [single] using l r⟩
end Prepub.Grid
