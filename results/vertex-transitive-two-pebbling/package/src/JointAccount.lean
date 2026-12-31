import JointRegion
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
open TenNext
namespace TenJoint
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B C : Board V} {k q : Nat}


def heavy (C N : Board V) (v : V) := 0 < N v ∧ 2 ≤ C v ∧ C v % 2 = 0
noncomputable def bill (C N : Board V) := dues (fun v => 0 < N v) C

-- The starting stock at the chosen destination is never needed for the donations.
structure Account (G : Graph V) (C N : Board V) (q k m : Nat) : Prop where
  cost : mass G (excess C) + mass G (bill C N) ≤ m * (2*q)
  large : sites G (heavy C N) ≤ m * (q-1)
  count : m * k ≤ mass G N
  sends : ∀ v, ∃ W, leBoard W C ∧ W v = 0 ∧ Delivers G W v (N v)
  neighbor : ∀ v, 0 < N v → ∃ y, 0 < C y ∧ G.adj y v

theorem Account.save {m : Nat} {N : Board V} (p : Account G C N q k m) (v : V) :
    Delivers G C v (N v + C v) := by
  obtain ⟨W,l,o,d⟩ := p.sends v
  apply GraphPebbling.Core.delivers_mono G _ (delivers_plus d (lone v (C v)))
  intro x
  by_cases e : x=v
  · subst x; simp [addBoard,single,o]
  simp [addBoard,single,e,l x]

theorem account (conn : IsKConnected G k)
    (lim : Limited G B q) (many : q < pairSum G B) (le : leBoard C B) :
    ∃ m N, Account G C N q k m := by
  classical
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases act : ∃ x, 2 ≤ C x
    · obtain ⟨x,cx⟩ := act
      obtain ⟨A,⟨p⟩⟩ := charged conn lim many le cx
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
      obtain ⟨m,N,t⟩ := ih _ less (C:=D) (fun v => Nat.le_trans (dl v) (le v)) rfl
      let L : Board V := fun v => if R v then 1 else 0
      have touch : ∀ v, 0 < N v → ¬ A v := by
        intro v a h
        obtain ⟨y,dy,e⟩ := t.neighbor v a
        have z : A y ∨ R y := by
          by_cases ay : A y
          · exact .inl ay
          exact .inr ⟨ay,v,h,G.symm e⟩
        simp [D,z] at dy
      refine ⟨m+1,addBoard N L,?_⟩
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
      refine ⟨0,fun _ => 0,?_⟩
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
end TenJoint
#print axioms TenJoint.Account.save
#print axioms TenJoint.account
