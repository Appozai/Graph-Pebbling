import Growth3
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub
variable {V : Type} [DecidableEq V] {G : Graph V}

theorem stack_lower (c : Connected G) {d : Nat} (diam : HasDiam G d) (t : Nat) :
    t * 2^d ≤ piK G c t := by
  obtain ⟨u,v,a⟩ := diam.2
  have l : ∀ x, ∃ n, HasDist G x v n := by
    intro x
    obtain ⟨n,h,k⟩ := nat_least (WalkLen G x v) (c x v)
    exact ⟨n,h,fun j q => Nat.le_of_not_gt (fun e => k j e q)⟩
  let f x := Classical.choose (l x)
  have p (x) : HasDist G x v (f x) := Classical.choose_spec (l x)
  have z : f v = 0 := Nat.eq_zero_of_le_zero ((p v).2 0 (.refl _))
  have w : f u = d := Nat.le_antisymm ((p u).2 _ a.1) (a.2 _ (p u).1)
  have b (x) : f x ≤ d := by
    obtain ⟨_,i,j⟩ := diam.1 x v
    exact Nat.le_trans ((p x).2 _ j) i
  have lip : ∀ {x y}, G.adj x y → f x ≤ f y + 1 := fun {x y} e => (p x).2 _ (.step e (p y).1)
  let n := piK G c t
  obtain ⟨E,r,m⟩ := (piK_spec G c t).1 v (single u n) (by rw [mass_single]; exact Nat.le_refl _)
  have q := dyadic_potential_reach G d f b lip r
  have eq : (fun x => single u n x * 2^(d-f x)) = single u n := by
    funext x; by_cases e : x = u <;> simp [single,e,w]
  rw [eq] at q
  have h := Nat.le_trans (le_total_of_mem (f:=fun x => E x * 2^(d-f x)) (G.complete v)) q
  change E v * 2^(d-f v) ≤ mass G (single u n) at h
  rw [mass_single,z,Nat.sub_zero] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ m) h

theorem large_increment (c : Connected G) (diam : HasDiam G 3) (t : Nat)
    (large : 7*(G.order-1) < 24*(t+1)) :
    piK G c (t+1) ≤ piK G c t + 8 := by
  have l := stack_lower c diam t
  rw [show 2^3 = 8 by rfl] at l
  exact increment3 c diam t (by omega)

/-- A finite test for the whole increment conjecture on any fixed diameter-three graph. -/
theorem growth_window (c : Connected G) (diam : HasDiam G 3) :
    (∀ t, 1 ≤ t → piK G c (t+1) ≤ piK G c t + 8) ↔
    (∀ t, 1 ≤ t → 24*(t+1) ≤ 7*(G.order-1) → 6*t+18 ≤ 4*G.order-7 →
      piK G c (t+1) ≤ piK G c t + 8) := by
  refine ⟨fun a t p _ _ => a t p, ?_⟩
  intro a t p
  by_cases l : 7*(G.order-1) < 24*(t+1)
  · exact large_increment c diam t l
  have o : 2 ≤ G.order := by omega
  have n := piK_ge_n_add_2t_sub_2 G c o t p
  by_cases e : 6*t+18 ≤ 4*G.order-7
  · exact a t p (by omega) e
  exact increment3 c diam t (by omega)

theorem small_order_growth (c : Connected G) (diam : HasDiam G 3) (h : G.order ≤ 7)
    (t : Nat) (p : 1 ≤ t) :
    piK G c (t+1) ≤ piK G c t + 8 :=
  large_increment c diam t (by omega)

theorem all_t_bound (c : Connected G) (diam : HasDiam G 3) (t : Nat) :
    piK G c (t+1) ≤ 7*(G.order-1)/3 + 1 + 8*t := by
  induction t with
  | zero =>
    apply piK_le_of_upper
    intro r C h
    obtain ⟨A,a,_,s⟩ := cheap3 diam r C (by omega)
    obtain ⟨E,w,e⟩ := s
    obtain ⟨F,b,k⟩ := reach_mono G a w
    exact ⟨F,b,Nat.le_trans e (k r)⟩
  | succ t ih =>
    apply piK_le_of_upper
    intro r C h
    obtain ⟨A,a,u,s⟩ := cheap3 diam r C (by omega)
    let B : Board V := fun x => C x - A x
    have eq : addBoard A B = C := by
      funext x; have := a x; simp only [addBoard,B]; omega
    have m := mass_add G A B
    rw [eq] at m
    exact (delivers_split G C r (t+1) 1).mpr
      ⟨B,A,fun x => by have := a x; simp only [B,addBoard]; omega,
        (piK_spec G c _).1 r B (by omega),s⟩
#print axioms growth_window
#print axioms all_t_bound
end Prepub
