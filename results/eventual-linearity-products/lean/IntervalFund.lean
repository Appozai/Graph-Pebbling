import IntervalPrice
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Demand

def reserveCost (Q R N c : Nat) := Q * ((N+1)*(Q*R)+c)

theorem fund {w v Q R : Nat} (w1 : 1 ≤ w) (v1 : 1 ≤ v) (r1 : 1 ≤ R)
    (eq : w*v = Q) (N c M : Nat) :
    ∃ u A, A*w ≤ reserveCost Q R N c ∧ M + A*w ≤ u*(Q*R)+c ∧
      (u = 0 ∨ (N ≤ u*v ∧ (u*v)*R+c ≤ M+A)) := by
  by_cases small : M ≤ c
  · exact ⟨0,0,by simp,by simpa using small,.inl rfl⟩
  have vb : v ≤ Q := eq ▸ Nat.le_mul_of_pos_left _ w1
  have wb : w ≤ Q := eq ▸ Nat.le_mul_of_pos_right _ v1
  have top : M ≤ ((N+M)*v)*R+c := by
    have := Nat.le_mul_of_pos_right (N+M) v1
    have := Nat.le_mul_of_pos_right ((N+M)*v) r1
    omega
  obtain ⟨u,⟨nu,mu⟩,least⟩ := nat_least (fun k => N ≤ k ∧ M ≤ (k*v)*R+c)
    ⟨N+M,by omega,top⟩
  let A := (u*v)*R+c-M
  have fe : M+A = (u*v)*R+c := by unfold A; omega
  have cap : A ≤ (N+1)*(Q*R)+c := by
    have vq := Nat.mul_le_mul_right R vb
    by_cases e : u = N
    · have hi := Nat.mul_le_mul (show u ≤ N+1 by omega) vq
      rw [← Nat.mul_assoc u] at hi
      omega
    have prev : (u-1)*v*R+c < M := Nat.lt_of_not_ge fun b =>
      least (u-1) (by omega) ⟨by omega,b⟩
    have inc : (u*v)*R = (u-1)*v*R + v*R := by
      rw [← Nat.add_mul,← Nat.succ_mul,show (u-1).succ=u by omega]
    have : Q*R ≤ (N+1)*(Q*R) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨u,A,?_,?_,.inr ⟨Nat.le_trans nu (Nat.le_mul_of_pos_right _ v1),Nat.le_of_eq fe.symm⟩⟩
  · rw [Nat.mul_comm]; exact Nat.mul_le_mul wb cap
  have amt : ((u*v)*R)*w = u*(Q*R) := by rw [← eq];ac_rfl
  have bill := congrArg (fun n => n*w) (show M-c+A = (u*v)*R by omega)
  change (M-c+A)*w = _ at bill
  rw [Nat.add_mul] at bill
  have := Nat.le_mul_of_pos_right (M-c) w1
  omega

variable {V W : Type} {G : Graph V} {H : Graph W} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
theorem slide (H : Graph W) {x i : V} (z : W) {d : Nat} (path : WalkLen G x i d) :
    WalkLen (Cart H G) (z,x) (z,i) d := by
  simpa using walks_cart (G:=H) (.refl z) path

/-- Raise one H-fibre from outside, then use that fibre in isolation. -/
theorem turn_row (H : Graph W) (G : Graph V) (i a : V) (b : W)
    {d : Nat} (path : WalkLen G i a d) (C : Board (W × V)) (u : Nat)
    (row : Delivers H (fibre C i) b (u * 2^d)) :
    Delivers (Cart H G) C (b,a) u := by
  obtain ⟨F,w,p⟩ := row
  obtain ⟨Y,v,e,_⟩ := reach_lift_fibre H G i w C rfl
  have hit : u * 2^d ≤ fibre Y i b := by rw [e]; exact p
  obtain ⟨Z,r,z⟩ := delivers_of_walkLen (Cart H G) (slide H b path) hit
  exact ⟨Z,reach_trans v r,z⟩

def rowPart (C : Board (W × V)) (i : V) : Board (W × V) :=
  fun p => if p.2 = i then C p else 0

def restRow (C : Board (W × V)) (i x : V) (z : W) (p : Nat) : Board (W × V) :=
  fun y => if y.2 = i then 0 else C y - single (z,x) p y

theorem parts (C : Board (W × V)) {i x : V} (ne : i ≠ x) (z : W) (p : Nat)
    (en : p ≤ C (z,x)) :
    leBoard (addBoard (addBoard (rowPart C i) (single (z,x) p)) (restRow C i x z p)) C ∧
    restRow C i x z p (z,x) + p = C (z,x) ∧
    mass (Cart H G) (restRow C i x z p) + mass H (fibre C i) + p = mass (Cart H G) C := by
  have eq : addBoard (addBoard (rowPart C i) (single (z,x) p)) (restRow C i x z p) = C := by
    funext y
    by_cases a : y = (z,x)
    · subst y; simp [addBoard,restRow,rowPart,single,Ne.symm ne];omega
    by_cases l : y.2=i <;> simp [addBoard,rowPart,restRow,single,a,l]
  refine ⟨by rw [eq]; exact leBoard_refl _,?_,?_⟩
  · simp [restRow,Ne.symm ne,single,Nat.sub_add_cancel en]
  have m : mass (Cart H G) (rowPart C i) = mass H (fibre C i) := by
    rw [mass_cart_eq_sum_fibres]
    have u : (fun j => mass H (fibre (rowPart C i) j)) = single i (mass H (fibre C i)) := by
      funext j
      by_cases a : j=i
      · subst j; simp only [single,↓reduceIte]; congr 1; funext x; simp [fibre,rowPart]
      simp only [single,a,↓reduceIte]
      exact total_zero_of_all_zero fun w _ => by simp [fibre,rowPart,a]
    rw [u]
    exact mass_single G _ _
  have b := congrArg (mass (Cart H G)) eq
  rw [mass_add,mass_add,mass_single,m] at b; omega

end Prepub.Demand
