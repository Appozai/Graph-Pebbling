import DemandProduct
import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {D s : Nat}

/-- Each vertex lies between the endpoints of every diametric pair. -/
def Intervals (h : Connected G) (D : Nat) :=
  ∀ x a, d h x a = D → ∀ i, d h x i + d h i a = D

theorem toward (h : Connected G) {u v : V} (e : G.adj u v) (y : V) :
    d h u y ≤ d h v y + 1 :=
  (metric h u y).2 _ (.step e (metric h v y).1)

theorem diagonal (h : Connected G) (x : V) : d h x x = 0 :=
  dist_eq h ⟨.refl _,fun _ _ => Nat.zero_le _⟩

theorem triangle_dist (h : Connected G) (x i a : V) :
    d h x a ≤ d h x i + d h i a :=
  (metric h x a).2 _ (walkLen_trans (metric h x i).1 (metric h i a).1)

variable [DecidableEq V]

theorem ignore_one (h : Connected G) {x i a : V} (far : d h x a = D)
    (outside : D < d h x i + d h i a) (cap : d h i a ≤ D)
    (p s : Nat) (win : Delivers G (addBoard (single x p) (single i 1)) a s) :
    s*2^D ≤ p := by
  have ix : i ≠ x := by intro e; subst i; rw [diagonal,far] at outside;omega
  have ia : i ≠ a := by intro e; subst i; rw [diagonal,far] at outside;omega
  let E := D - d h i a + 1
  let r := fun v => max (D - d h v a) (E - d h v i)
  let w := fun v => 2 ^ r v
  let f := fun v j => if v = i then (j-1) * w v else j * w v
  have base : w x = 1 := by
    have z : r x = 0 := by unfold r E; omega
    simp [w,z]
  have dest : 2^D ≤ w a := by
    apply Nat.pow_le_pow_right (by decide)
    unfold r; rw [diagonal];omega
  have gain (u v : V) (e : G.adj u v) : w v ≤ if u=i then w u else 2*w u := by
    have ta := toward h e a
    have ti := toward h e i
    split
    · next eq =>
      subst u
      apply Nat.pow_le_pow_right (by decide)
      unfold r E;rw [diagonal];omega
    · unfold w
      rw [Nat.mul_comm 2,← Nat.pow_succ]
      apply Nat.pow_le_pow_right (by decide)
      unfold r;omega
  obtain ⟨B,b,hs⟩ := win
  have z := tariff G f (fun u => if u=i then w u else 2*w u)
    (by
      intro u v e j
      apply Nat.le_trans _ (Nat.add_le_add_left (gain u v e) (f v j))
      unfold f
      by_cases n : v = i
      · simp only [n,↓reduceIte,Nat.add_sub_cancel]
        have l := Nat.mul_le_mul_right (w i) (show j ≤ (j-1)+1 by omega)
        rw [Nat.succ_mul] at l; exact l
      simp [n,Nat.succ_mul])
    (by
      intro u j
      unfold f
      by_cases e : u = i
      · subst u; simp only [↓reduceIte,show j+2-1=j+1 by omega,Nat.succ_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
      simp [e,Nat.add_mul]) b
  have start : (fun v => f v (addBoard (single x p) (single i 1) v)) = single x p := by
    funext v
    by_cases e : v = i
    · subst v; simp [f,addBoard,single,ix]
    by_cases l : v = x
    · subst v; simp [f,addBoard,single,e,base]
    simp [f,addBoard,single,e,l]
  rw [start] at z
  have l := le_total_of_mem (f:=fun v => f v (B v)) (G.complete a)
  have e : f a (B a) = B a * w a := by simp [f,Ne.symm ia]
  rw [e] at l
  exact Nat.le_trans (Nat.mul_le_mul hs dest)
    (Nat.le_trans l (Nat.le_trans z (Nat.le_of_eq (mass_single G x p))))

theorem interval_necessary (h : Connected G) (diam : HasDiam G D) (pos : 1 ≤ s)
    (tight : piK G h s ≤ s*2^D) : Intervals h D := by
  intro x a far i
  have triangle := triangle_dist h x i a
  apply Nat.le_antisymm _ (by omega)
  apply Nat.le_of_not_gt
  intro bad
  have p : 1 ≤ s*2^D := Nat.mul_pos pos (Nat.pow_pos (by decide))
  have w := (piK_spec G h s).1 a (addBoard (single x (s*2^D-1)) (single i 1))
    (by rw [mass_add,mass_single,mass_single];omega)
  have := ignore_one h far bad (bounded h diam i a) _ _ w
  omega

theorem size_price (h : Connected G) (a : V) (pos : 1 ≤ s) : G.order ≤ piK G h s := by
  apply Nat.le_trans (piRooted_ge_order G h a)
  apply piRooted_le_of_upper
  intro C b
  obtain ⟨E,r,l⟩ := (piK_spec G h s).1 a C b
  exact ⟨E,r,Nat.le_trans pos l⟩

end Prepub.Demand
