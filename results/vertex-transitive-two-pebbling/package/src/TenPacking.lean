import TenRegions
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B C : Board V} {k q : Nat}

/-- N(v) counts the selected regions adjacent to v. At each fixed v these deliveries
    coexist. Distinct v may use different plays. -/
structure Packing (G : Graph V) (C N : Board V) (q k m : Nat) : Prop where
  budget : pairSum G C ≤ m * q
  touches : sites G (fun v => 0 < N v ∧ 0 < C v) ≤ m * q
  count : m * k ≤ mass G N
  sends : ∀ v, Delivers G C v (N v)
  neighbor : ∀ v, 0 < N v → ∃ y, 0 < C y ∧ G.adj y v

theorem packing (conn : IsKConnected G k)
    (lim : Limited G B q) (many : q < pairSum G B) (le : leBoard C B) :
    ∃ m N, Packing G C N q k m := by
  classical
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases act : ∃ x, 2 ≤ C x
    · obtain ⟨x,cx⟩ := act
      obtain ⟨A,⟨p⟩⟩ := exists_region conn lim many le cx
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
      · rw [Nat.succ_mul]
        exact Nat.le_trans (p.pairs D eq) (Nat.add_le_add_right t.budget q)
      · let X := fun v => 0 < N v ∧ 0 < D v
        let Y := fun v => R v ∧ 0 < C v
        have b : sites G (fun v => 0 < addBoard N L v ∧ 0 < C v) ≤ sites G (fun v => X v ∨ Y v) := by
          apply sites_mono
          rintro v ⟨pos,cv⟩
          by_cases u : R v
          · exact .inr ⟨u,cv⟩
          have nv : 0 < N v := by simpa [addBoard,L,u] using pos
          exact .inl ⟨nv,by rw [eq v (touch v nv) u]; exact cv⟩
        rw [Nat.succ_mul]
        exact Nat.le_trans b (Nat.le_trans (sites_or X Y) (Nat.add_le_add t.touches p.small))
      · rw [Nat.succ_mul,mass_add]
        exact Nat.add_le_add t.count p.count
      · intro v
        have l : Delivers G (cut C A) v (L v) := by
          by_cases u : R v
          · simpa [L,u] using p.send v u
          exact ⟨_,.refl _,by simp [L,u]⟩
        apply GraphPebbling.Core.delivers_mono G _ (delivers_plus (t.sends v) l)
        intro y
        by_cases h : A y
        · simp [addBoard,D,h,cut]
        simp [addBoard,h,cut,dl y]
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
    · have z : pairSum G C = 0 := by
        apply total_zero_of_all_zero
        intro v _
        have t : ¬ 2 ≤ C v := fun h => act ⟨v,h⟩
        omega
      refine ⟨0,fun _ => 0,?_⟩
      constructor
      · omega
      · have z' : sites G (fun v => 0 < 0 ∧ 0 < C v) = 0 :=
          total_zero_of_all_zero fun v _ => by simp
        exact Nat.le_of_eq (by simpa using z')
      · simp
      · exact fun v => ⟨_,.refl _,Nat.zero_le _⟩
      · exact fun v h => (Nat.lt_irrefl 0 h).elim

theorem global_necessary (conn : IsKConnected G k)
    (lim : Limited G B q) (above : zeroCount G B < pairSum G B)
    (many : q < pairSum G B) (positive : 0 < q) :
    k < (q+q)*q := by
  classical
  obtain ⟨m,N,t⟩ := packing conn lim many (leBoard_refl B)
  let Z := fun v => B v = 0
  let X := fun v => 0 < N v ∧ 0 < B v
  have z : sites G Z = zeroCount G B := by
    unfold zeroCount sites Z; rw [filter_len_eq_total_prop]
    exact total_congr fun v _ => by by_cases e : B v = 0 <;> simp [e]
  have cost : sites G (fun v => Z v ∨ X v) < m * (q+q) := by
    have a := sites_or (G:=G) Z X
    have b : sites G X ≤ m*q := t.touches
    have u := t.budget
    rw [Nat.mul_add]; omega
  have bound : mass G N ≤ sites G (fun v => Z v ∨ X v) * q := by
    rw [Nat.mul_comm]
    unfold sites
    rw [← total_scale_left]
    apply total_le_total
    intro v _
    have a := lim v _ (t.sends v)
    split
    · omega
    next h =>
      have l : 0 < B v := Nat.pos_of_ne_zero fun j => h (.inl j)
      have b : ¬ 0 < N v := fun j => h (.inr ⟨j,l⟩)
      omega
  have final := Nat.lt_of_le_of_lt (Nat.le_trans t.count bound)
    (Nat.mul_lt_mul_of_pos_right cost positive)
  rw [Nat.mul_assoc] at final
  exact Nat.lt_of_mul_lt_mul_left final
end TenNext
#print axioms TenNext.packing
#print axioms TenNext.global_necessary
