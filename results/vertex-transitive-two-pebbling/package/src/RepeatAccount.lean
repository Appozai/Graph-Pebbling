import RepeatRegion
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenJoint
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B C N : Board V} {D k q m : Nat}

theorem repeat_account (conn : IsKConnected G k)
    (lim : Limited G B q) (many : q < pairSum G B) (le : leBoard C B) :
    ∃ m N, Account G C N q k m ∧
      mass G (excess C) + mass G (repeatCost B C N) ≤ m * (2*q) := by
  classical
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases act : ∃ x, 2 ≤ C x
    · obtain ⟨x,cx⟩ := act
      obtain ⟨A,⟨p⟩,step⟩ := repeat_step conn lim many le cx
      let R := Rim G A
      let D : Board V := fun v => if A v ∨ R v then 0 else C v
      have dl : leBoard D C := fun v => by unfold D; split <;> omega
      have less : mass G D < n := by
        obtain ⟨u,a,cu⟩ := p.source
        have sub : leBoard (addBoard D (single u 1)) C := by
          intro v
          by_cases e : v=u
          · subst v; simp [addBoard,D,single,a]; omega
          simp [addBoard,single,e,dl v]
        have := mass_mono G sub
        rw [mass_add,mass_single] at this
        omega
      have eq : ∀ v, ¬ A v → ¬ R v → D v = C v := by
        intro v na nr
        simp [D,na,nr]
      obtain ⟨m,N,t,old⟩ := ih _ less (C:=D) (fun v => Nat.le_trans (dl v) (le v)) rfl
      let L : Board V := fun v => if R v then 1 else 0
      have touch : ∀ v, 0 < N v → ¬ A v := by
        intro v a h
        obtain ⟨y,dy,e⟩ := t.neighbor v a
        have z : A y ∨ R y := by
          by_cases ay : A y
          · exact .inl ay
          exact .inr ⟨ay,v,h,G.symm e⟩
        simp [D,z] at dy
      refine ⟨m+1,addBoard N L,?_,?_⟩
      case refine_2 =>
        have h := step D N L eq (fun v r => by simp [D,R,r])
          (fun v a => Nat.eq_zero_of_not_pos fun n => touch v n a)
          (fun v r => by simp [L,R,r]) (fun v r => by simp [L,R,r])
        rw [Nat.succ_mul]; omega
      constructor
      · have l : mass G (bill C (addBoard N L)) ≤ mass G (bill D N) + mass G (dues R C) := by
          unfold mass
          rw [← total_add]
          apply total_le_total
          intro v _
          by_cases h : R v
          · simp only [bill,dues,ite_eq_left h,addBoard,L]
            split <;> omega
          by_cases a : 0 < N v
          · simp [bill,dues,addBoard,L,h,eq v (touch v a) h,a]
          simp [bill,dues,addBoard,L,h,a]
        have := p.cost D eq
        have := t.cost
        rw [Nat.succ_mul]
        unfold R at l; omega
      · have b : sites G (heavy C (addBoard N L)) ≤
            sites G (heavy D N) + sites G (fun v => R v ∧ 2 ≤ C v) := by
          refine Nat.le_trans ?_ (sites_or _ _)
          apply sites_mono
          rintro v ⟨pos,cv⟩
          by_cases u : R v
          · exact .inr ⟨u,cv.1⟩
          have nv : 0 < N v := by simpa [addBoard,L,u] using pos
          exact .inl ⟨nv,by rw [eq v (touch v nv) u]; exact cv⟩
        rw [Nat.succ_mul]
        unfold R at b
        have := p.large; have := t.large; omega
      · rw [Nat.succ_mul,mass_add]
        exact Nat.add_le_add t.count p.count
      · intro v
        obtain ⟨W,l,o,d⟩ := t.sends v
        by_cases u : R v
        · have m : Delivers G (cut C A) v (L v) := by simpa [L,u] using p.send v u
          refine ⟨addBoard W (cut C A),?_,by simp [addBoard,o,cut,u.1],delivers_plus d m⟩
          intro y
          have := l y
          by_cases h : A y
          · simp [D,h] at this
            simp [addBoard,h,cut,this]
          simp [addBoard,h,cut]
          exact Nat.le_trans (l y) (dl y)
        exact ⟨W,leBoard_trans l dl,o,by simpa [addBoard,L,u] using d⟩
      · intro v pos
        by_cases u : R v
        · obtain ⟨y,h,e⟩ := u.2
          have py : 0 < C y := by
            -- Only the existence of an occupied neighbor is needed. Region
            -- membership guarantees positivity by construction.
            exact p.occupied y h
          exact ⟨y,py,e⟩
        have nv : 0 < N v := by simpa [addBoard,L,u] using pos
        obtain ⟨y,dy,e⟩ := t.neighbor v nv
        exact ⟨y,Nat.lt_of_lt_of_le dy (dl y),e⟩
    · have z : mass G (excess C) = 0 := by
        apply total_zero_of_all_zero
        intro v _
        have t : ¬ 2 ≤ C v := fun h => act ⟨v,h⟩
        unfold excess; omega
      refine ⟨0,fun _ => 0,?_,?_⟩
      case refine_2 =>
        have o : mass G (repeatCost B C (fun _ => 0)) = 0 :=
          total_zero_of_all_zero fun v _ => by simp [repeatCost,toll]
        omega
      constructor
      · have z' : mass G (bill C (fun _ => 0)) = 0 :=
          total_zero_of_all_zero fun _ _ => by simp [bill,dues]
        omega
      · have z' : sites G (heavy C (fun _ => 0)) = 0 :=
          total_zero_of_all_zero fun _ _ => by simp [heavy]
        omega
      · simp
      · exact fun v => ⟨fun _ => 0,fun _ => Nat.zero_le _,rfl,_,.refl _,Nat.zero_le _⟩
      exact fun v h => (Nat.lt_irrefl 0 h).elim

theorem repeat_cap (a : Account G B N q k m) (lim : Limited G B q) (big : 2 ≤ q) :
    2 * mass G N ≤ q * (2 * zeroCount G B + mass G (repeatCost B B N)) := by
  classical
  have z : sites G (fun v => B v = 0) = zeroCount G B := by
    unfold zeroCount sites
    rw [filter_len_eq_total_prop]
    apply total_congr
    intro v _
    by_cases e : B v = 0 <;> simp [e]
  rw [← z]
  unfold sites mass
  simp only [← total_scale_left,← total_add]
  apply total_le_total
  intro v _
  have l := lim _ _ (a.save v)
  by_cases b : B v = 0
  · rw [ite_eq_left b, Nat.mul_add q]; omega
  rw [ite_eq_right b]
  simp only [Nat.mul_zero,Nat.zero_add,repeatCost,toll]
  by_cases e : 2 ≤ B v
  · rw [ite_eq_left e]
    exact Nat.mul_le_mul big (by split <;> omega)
  rw [ite_eq_right e]
  split <;> omega

theorem repeat_limit (c : Connected G) (conn : IsKConnected G k) (lim : Limited G B q)
    (many : q < pairSum G B) (big : 2 ≤ q)
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (r : V) :
    k < q * q := by
  obtain ⟨m,N,a,cost⟩ := repeat_account conn lim many (leBoard_refl B)
  have t := repeat_cap a lim big
  have v := excess_eq G B
  have := support_zero_sum G B
  have := piRooted_ge_order G c r
  have := piRooted_le_piK G c r 1
  have s : 2*zeroCount G B + mass G (repeatCost B B N) < m*(2*q) := by omega
  have e := Nat.mul_lt_mul_of_pos_left s (show 0 < q by omega)
  rw [Nat.mul_left_comm q m, Nat.mul_left_comm q 2, Nat.mul_left_comm m 2] at e
  have := a.count
  exact Nat.lt_of_mul_lt_mul_left (show m*k < m*(q*q) by omega)
end TenJoint
#print axioms TenJoint.repeat_account
#print axioms TenJoint.repeat_cap
#print axioms TenJoint.repeat_limit
