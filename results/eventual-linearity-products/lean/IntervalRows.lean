import IntervalFund
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Demand
variable {V W : Type} {G : Graph V} {H : Graph W} [DecidableEq V] [DecidableEq W]
  {Q R N c k : Nat} {x a : V} {z b : W}
set_option maxHeartbeats 1600000

theorem row_pay (h : Connected H) (g : Connected G)
    (tail : ∀ j, N ≤ j → piK H h j ≤ j*R+c)
    (C : Board (W × V)) (i : V) (a x : V) (b z : W) (u A : Nat)
    (can : u = 0 ∨ (N ≤ u*cost g i a ∧ (u*cost g i a)*R+c ≤ mass H (fibre C i)+A)) :
    Delivers (Cart H G) (addBoard (rowPart C i) (single (z,x) (A*cost g x i))) (b,a) u := by
  rcases can with e|⟨large,funded⟩
  · exact ⟨_,.refl _,by omega⟩
  have w := reach_add_left (Cart H G) (rowPart C i)
    (reach_walk_push (Cart H G) (slide H z (metric g x i).1) A)
  have e : fibre (addBoard (rowPart C i) (single (z,i) A)) i =
      addBoard (fibre C i) (single z A) := by
    funext u; simp [fibre,addBoard,single,rowPart]
  have q := (piK_spec H h (u*cost g i a)).1 b
    (fibre (addBoard (rowPart C i) (single (z,i) A)) i) (by
      rw [e,mass_add,mass_single]
      exact Nat.le_trans (tail _ large) funded)
  obtain ⟨E,r,f⟩ := turn_row H G i a b (metric g i a).1 _ u q
  exact ⟨E,reach_trans w r,f⟩

theorem last_row (h : Connected H) (g : Connected G)
    (tail : ∀ j, N ≤ j → piK H h j ≤ j*R+c)
    (far : cost g x a = Q) (C : Board (W × V)) (b : W)
    (budget : k*(Q*R)+c ≤ mass (Cart H G) C)
    (big : N*R+c ≤ C (z,x))
    (alone : ∀ v i, i ≠ x → C (v,i) = 0) :
    Delivers (Cart H G) C (b,a) k := by
  have e : mass (Cart H G) C = mass H (fibre C x) := by
    rw [mass_cart_eq_sum_fibres]
    have q : (fun j => mass H (fibre C j)) = single x (mass H (fibre C x)) := by
      funext j;by_cases l : j=x
      · subst j; simp [single]
      simp only [single,l,↓reduceIte]
      exact total_zero_of_all_zero fun v _ => alone v j l
    rw [q];exact mass_single G _ _
  apply turn_row H G x a b (metric g x a).1
  change Delivers H _ _ (k*cost g x a)
  rw [far]
  by_cases p : N ≤ k*Q
  · apply (piK_spec H h _).1
    apply Nat.le_trans (tail _ p)
    rw [Nat.mul_assoc,← e]; exact budget
  have large := Nat.le_trans big (show C (z,x) ≤ mass H (fibre C x) from
    le_total_of_mem (f:=fibre C x) (H.complete z))
  obtain ⟨E,r,m⟩ := (piK_spec H h N).1 b (fibre C x) (Nat.le_trans (tail N (Nat.le_refl _)) large)
  exact ⟨E,r,by omega⟩

theorem pay_rows (h : Connected H) (g : Connected G)
    (tail : ∀ j, N ≤ j → piK H h j ≤ j*R+c) (pr : 1 ≤ R)
    (far : cost g x a = Q) (split : ∀ i, cost g x i * cost g i a = Q)
    (C : Board (W × V)) (b : W) (l : List V) (skip : x ∉ l)
    (budget : k*(Q*R)+(l.length+1)*c ≤ mass (Cart H G) C)
    (big : N*R+c+l.length*reserveCost Q R N c ≤ C (z,x))
    (supportRows : ∀ v i, i ≠ x → i ∉ l → C (v,i) = 0) :
    Delivers (Cart H G) C (b,a) k := by
  induction l generalizing C k with
  | nil =>
    apply last_row h g tail far C b (by simpa using budget) (z:=z) (by simpa using big)
    exact fun v i ne => supportRows v i ne (by simp)
  | cons i l ih =>
    rw [List.mem_cons] at skip
    have ne : i ≠ x := fun e => skip (.inl e.symm)
    obtain ⟨u,A,p,charge,can⟩ := fund (cost_pos g x i) (cost_pos g i a) pr (split i)
      N c (mass H (fibre C i))
    let r := A*cost g x i
    rw [List.length_cons,Nat.succ_mul] at big
    obtain ⟨sub,deduct,massEq⟩ := parts (H:=H) (G:=G) C ne z r (by unfold r; omega)
    have uplay := row_pay h g tail C i a x b z u A can
    by_cases done : k ≤ u
    · have first : leBoard (addBoard (rowPart C i) (single (z,x) r)) C := by
        intro v; have := sub v; simp only [addBoard] at *;omega
      obtain ⟨E,e,q⟩ := delivers_mono _ first uplay
      exact ⟨E,e,Nat.le_trans done q⟩
    have rem : (k-u)*(Q*R)+(l.length+1)*c ≤ mass (Cart H G) (restRow C i x z r) := by
      rw [List.length_cons,Nat.succ_mul (l.length+1)] at budget
      have := Nat.mul_le_mul_right (Q*R) (show u ≤ k by omega)
      unfold r at massEq ⊢
      rw [Nat.sub_mul]
      omega
    have big' : N*R+c+l.length*reserveCost Q R N c ≤ restRow C i x z r (z,x) := by
      unfold r at deduct ⊢;omega
    have rest := ih (restRow C i x z r) (fun l => skip (.inr l)) rem big' (by
      intro v j jx jl
      by_cases e : j = i
      · simp [restRow,e]
      have := supportRows v j jx (by simp [e,jl])
      simp [restRow,e,this])
    have joined := (delivers_split (Cart H G) C (b,a) u (k-u)).mpr
      ⟨_,_,sub,uplay,rest⟩
    rw [Nat.add_sub_of_le (by omega : u ≤ k)] at joined
    exact joined

theorem interval_pile (h : Connected H) (g : Connected G)
    (tail : ∀ j, N ≤ j → piK H h j ≤ j*R+c) (pr : 1 ≤ R)
    (far : cost g x a = Q) (split : ∀ i, cost g x i * cost g i a = Q)
    (C : Board (W × V)) (b : W)
    (budget : k*(Q*R)+G.order*c ≤ mass (Cart H G) C)
    (big : N*R+c+G.order*reserveCost Q R N c ≤ C (z,x)) :
    Delivers (Cart H G) C (b,a) k := by
  have len : (G.verts.erase x).length+1 = G.order := by
    rw [List.length_erase_of_mem (G.complete x),Nat.sub_add_cancel
      (List.length_pos_of_mem (G.complete x))];rfl
  apply pay_rows h g tail pr far split C b (G.verts.erase x)
    G.nodup.not_mem_erase (by rw [len];exact budget) (z:=z)
  · have := Nat.mul_le_mul_right (reserveCost Q R N c)
      (show (G.verts.erase x).length ≤ G.order by omega)
    omega
  · intro v i ne no
    exact False.elim (no ((List.mem_erase_of_ne ne).mpr (G.complete i)))

end Prepub.Demand
