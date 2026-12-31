import TenHoles
import DemandMetric

open GraphPebbling.Core GraphPebbling.PaperD Prepub Prepub.EccTwo Prepub.Demand
namespace TenSym
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x : V} {D t u : Nat}

/-- A stack plus singletons on a plateau. Each occupied plateau site sees
    no cheaper neighbour, so arrivals can pay the parity charge. -/
theorem plateau (c : Connected G) (h : Board V) (A : Board V)
    (source : h x = 0) (target : h r = D)
    (rise : ∀ u v, G.adj u v → h v ≤ h u + 1)
    (thin : ∀ v, A v ≤ 1) (sx : A x = 0) (sr : A r = 0)
    (flat : ∀ u v, G.adj u v → 0 < A v → h v ≤ h u) :
    2^D + mass G A ≤ piRooted G c r 1 := by
  let W (v : V) := 2 ^ h v
  let f (v : V) (j : Nat) := (if 0 < A v then 2 * (j / 2) else j) * W v
  have edge (a b : V) (e : G.adj a b) (j : Nat) : f b (j+1) ≤ f b j + 2 * W a := by
    by_cases m : 0 < A b
    · have w : W b ≤ W a := Nat.pow_le_pow_right (by decide) (flat a b e m)
      simp only [f, m, ↓reduceIte]
      have k : 2*((j+1)/2) ≤ 2*(j/2)+2 := by omega
      have l := Nat.mul_le_mul_right (W b) k
      rw [Nat.add_mul] at l
      omega
    have w : W b ≤ 2 * W a := by
      simpa [W,Nat.pow_succ,Nat.mul_comm] using
        Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) (rise a b e)
    simp only [f,m,↓reduceIte,Nat.add_mul,Nat.one_mul]
    omega
  have pay (a : V) (j : Nat) : f a j + 2 * W a ≤ f a (j+2) := by
    unfold f
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    split <;> omega
  let k := 2^D - 1
  let B := addBoard (single x k) A
  have start : (fun v => f v (B v)) = single x k := by
    funext v
    by_cases eq : v=x
    · subst v; simp [f,B,single,addBoard,sx,W,source]
    have := thin v
    simp only [f,B,single,addBoard,eq,↓reduceIte,Nat.zero_add]
    split
    · rw [show A v / 2 = 0 by omega]; simp
    · rw [show A v = 0 by omega]; simp
  have bad : ¬ Delivers G B r 1 := by
    rintro ⟨Y,j,t⟩
    have a := tariff G f (fun v => 2 * W v) edge pay j
    rw [start,show total G.verts (single x k) = k from mass_single G x k] at a
    have l := Nat.le_trans (le_total_of_mem (f:=fun v => f v (Y v)) (G.complete r)) a
    have p : 1 ≤ 2^D := Nat.one_le_two_pow
    have v : 2^D ≤ Y r * 2^D := Nat.le_mul_of_pos_left _ t
    simp [f,W,sr,target,k] at l
    omega
  have l := piRooted_gt_of_fail G c r 1 bad
  unfold B at l
  rw [mass_add,mass_single] at l
  unfold k at l
  omega

noncomputable def ball (c : Connected G) (x : V) (t : Nat) : Board V :=
  fun v => if d c x v ≤ t then 1 else 0

noncomputable def volume (c : Connected G) (x : V) (t : Nat) := mass G (ball c x t)

omit [DecidableEq V] in
theorem diag (c : Connected G) (v : V) : d c v v = 0 :=
  dist_eq c ⟨.refl _,fun _ _ => Nat.zero_le _⟩

/-- Any two disjoint balls separated by an edge or more. -/
theorem ball_price (c : Connected G) (apart : t+u+1 ≤ d c x r) :
    2^(t+u+1) + G.order ≤ piRooted G c r 1 + volume c x t + volume c r u := by
  let h (v : V) := max (min (d c x v) t) (t+u+1-d c r v)
  let A (v : V) := if t < d c x v ∧ u < d c r v then 1 else 0
  have hx : h x = 0 := by
    have := (metric c x r).2 _ (walkLen_symm (metric c r x).1)
    unfold h; rw [diag c]; omega
  have hr : h r = t+u+1 := by unfold h; rw [diag c]; omega
  have grow (a b : V) (e : G.adj a b) : h b ≤ h a + 1 := by
    have := dist_step c x e
    have := dist_step c r (G.symm e)
    unfold h; omega
  have paid (a b : V) (e : G.adj a b) (m : 0 < A b) : h b ≤ h a := by
    have := dist_step c x e
    have := dist_step c r (G.symm e)
    unfold h A at *
    split at m <;> omega
  have p := plateau c h A hx hr grow (by intro v; unfold A; split <;> omega)
    (by simp [A,diag]) (by simp [A,diag]) paid
  have l : leBoard (fun _ => 1) (addBoard (addBoard A (ball c x t)) (ball c r u)) := by
    intro v
    simp only [addBoard,A,ball]
    split <;> split <;> split <;> omega
  have q := mass_mono G l
  rw [mass_add,mass_add,show mass G (fun _ => 1) = G.order from Seven.total_one] at q
  unfold volume
  omega

omit [DecidableEq V] in
theorem iso_dist (c : Connected G) (e : GraphIso G G) (x y : V) :
    d c (e.toFun x) (e.toFun y) = d c x y := by
  apply Nat.le_antisymm
  · exact (metric c _ _).2 _ (e.map_walkLen (metric c x y).1)
  have a := e.symm.map_walkLen (metric c (e.toFun x) (e.toFun y)).1
  change WalkLen G (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) _ at a
  rw [e.left_inv,e.left_inv] at a
  exact (metric c x y).2 _ a

theorem uniform (c : Connected G) (tr : TransitiveAt G r) (x : V) (k : Nat) :
    volume c x k = volume c r k := by
  obtain ⟨e,hr⟩ := tr x
  have a : e.mapBoard (ball c x k) = ball c r k := by
    funext v
    change (if d c x (e.invFun v) ≤ k then 1 else 0) = (if d c r v ≤ k then 1 else 0)
    rw [← iso_dist c e x (e.invFun v),hr,e.right_inv]
  unfold volume
  rw [←a,e.mapBoard_mass]

theorem vt_price (c : Connected G) (tr : TransitiveAt G r) (apart : t+u+1 ≤ d c x r) :
    2^(t+u+1) + G.order ≤ piRooted G c r 1 + volume c r t + volume c r u := by
  rw [← uniform c tr x t]
  exact ball_price c apart
end TenSym
#check TenSym.plateau
#check TenSym.ball_price
#check TenSym.uniform
#check TenSym.vt_price
#print axioms TenSym.plateau
#print axioms TenSym.ball_price
#print axioms TenSym.uniform
#print axioms TenSym.vt_price
