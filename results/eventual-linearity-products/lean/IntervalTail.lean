import IntervalRows
open GraphPebbling.Core
namespace Prepub.Demand
variable {V W : Type} {G : Graph V} {H : Graph W} [DecidableEq V] [DecidableEq W]
  {D E N c k : Nat}
set_option maxHeartbeats 1800000

def overhead (n Q : Nat) := n*(Q-1)

theorem shortcut (g : Connected G) (diam : HasDiam G D) {x a : V}
    (short : d g x a < D) (C : Board V)
    (massive : k*2^D ≤ mass G C)
    (large : overhead G.order (2^D) ≤ k)
    (pile : overhead G.order (2^D) * 2^D ≤ C x) :
    Delivers G C a k := by
  let e := overhead G.order (2^D)
  have price : 2^d g x a + 1 ≤ 2^D := by
    have u := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show d g x a+1 ≤ D from short)
    rw [Nat.pow_succ] at u;have := cost_pos g x a; unfold cost at this;omega
  have v := Nat.mul_le_mul_left e price
  rw [Nat.mul_add,Nat.mul_one] at v
  change e * 2^D ≤ C x at pile
  obtain ⟨B,eq,_,m⟩ := take_pile G (B:=C) (x:=x) (a:=e*2^d g x a) (by omega)
  have w := (stack_window g diam (k-e)).2
  change piK G g (k-e) ≤ (k-e)*2^D + e at w
  rw [Nat.sub_mul] at w
  have := Nat.mul_le_mul_right (2^D) (show e ≤ k from large)
  have u := (piK_spec G g (k-e)).1 a B (by omega)
  have p : Delivers G (single x (e*2^d g x a)) a e :=
    delivers_of_walkLen G (metric g x a).1 (by simp [single])
  have b := (delivers_split G C a (k-e) e).mpr ⟨B,_,by rw [← eq]; exact leBoard_refl _,u,p⟩
  rw [Nat.sub_add_cancel large] at b;exact b

theorem interval_tail (h : Connected H) (g : Connected G)
    (dh : HasDiam H E) (dg : HasDiam G D)
    (tail : ∀ j, N ≤ j → piK H h j ≤ j*2^E+c)
    (interval : Intervals g D) :
    ∃ M, ∀ k, M ≤ k →
      piK (Cart H G) (Cart_connected h g) k ≤ k*(2^D*2^E) + G.order*c := by
  let A := Cart H G
  let R := 2^E
  let Q := 2^D
  let err := overhead A.order (2^(E+D))
  let m := N*R+c+G.order*reserveCost Q R N c + err*2^(E+D)
  refine ⟨A.order*m+err+1,?_⟩
  intro k high
  apply piK_le_of_upper
  rintro ⟨b,a⟩ C massC
  have mul : k ≤ k*(2^D*2^E) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  obtain ⟨⟨z,x⟩,_,p⟩ := exists_ge_of_total_gt A.verts C m
    (show A.order*m < mass (Cart H G) C by omega)
  by_cases far : d g x a = D
  · have prices : ∀ i, cost g x i * cost g i a = Q := by
      intro i
      unfold cost Q
      rw [← Nat.pow_add,interval x a far i]
    have fe : cost g x a = Q := by unfold cost; rw [far]
    apply interval_pile h g tail (Nat.pow_pos (by decide)) fe prices C b massC (z:=z)
    change N*R+c+G.order*reserveCost Q R N c ≤ _
    unfold m at p;omega
  have shorter : d (Cart_connected h g) (z,x) (b,a) < E+D := by
    rw [cart_dist h g]
    exact Nat.add_lt_add_of_le_of_lt (bounded h dh z b)
      (Nat.lt_of_le_of_ne (bounded g dg x a) far)
  apply shortcut (Cart_connected h g) (cart_diam h g dh dg) shorter C
  · rw [Nat.pow_add,Nat.mul_comm (2^E)];omega
  · change err ≤ k;omega
  · change err*2^(E+D) ≤ C (z,x);unfold m at p;omega

theorem full_window (h : Connected H) (g : Connected G)
    (dh : HasDiam H E) (dg : HasDiam G D) (k : Nat) :
    piK (Cart H G) (Cart_connected h g) k ≤
      k*(2^D*2^E) + overhead (Cart H G).order (2^(E+D)) := by
  have w := (stack_window (Cart_connected h g) (cart_diam h g dh dg) k).2
  have eq : 2^D*2^E = 2^(E+D) := by rw [Nat.mul_comm,Nat.pow_add]
  rw [eq];exact w

end Prepub.Demand
