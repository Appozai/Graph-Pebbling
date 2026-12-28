import NeighbourBalance
open GraphPebbling.Core
namespace Prepub.Charge
open scoped Classical
set_option maxHeartbeats 2200000
variable {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {r x y z : V}

theorem allocated (p : Full G B r) (a : B x=3) (b : B y=0) (n : y ≠ r) :
    ∃ i, Ask G B r x i y := by
  apply Classical.byContradiction;intro k
  have t := (balance p.diameter p.loss p.enough (x:=x) (fun _ _ => a)).2 y
  have z : mass G (fun i => cell G B r x i y)=0 :=
    total_zero_of_all_zero (fun i _ => by simp [cell,show ¬Ask G B r x i y from fun e => k ⟨i,e⟩])
  simp [receipts,occ,b,single,n,z] at t

theorem outlying (p : Full G B r) (a : B x=3) (b : B y=0) (n : y ≠ r) (s : ¬G.adj r y) :
    ∃ i, B i=3 ∧ i ≠ x ∧ Common G x i y := by
  obtain ⟨i,e⟩ := allocated p a b n
  exact ⟨i,e.resolve_left (fun v => s v.2.1)⟩

theorem just_one (p : Full G B r) (b : B y=0) (c : B z=0) (n : y ≠ r) (m : z ≠ r)
    (s : ¬G.adj r y) (t : ¬G.adj r z) : y=z := by
  obtain ⟨x,a⟩ := exists_three p
  obtain ⟨i,u,k,g⟩ := outlying p a b n s
  obtain ⟨_,_,_,l,_⟩ := outlying p u c m t
  obtain ⟨_,_,_,w,_⟩ := outlying p a c m t
  have f := far p.loss (x:=i) (by omega)
  obtain ⟨j,v,d⟩ := p.diameter _ _ f.1 f.2
  have j1 : j ≠ y := by rintro rfl;exact s d
  have j2 : j ≠ z := by rintro rfl;exact t d
  apply Classical.byContradiction;intro yz
  have h1 : Ask G B r x i j := .inl ⟨by omega,d,v⟩
  have h2 : Ask G B r x i y := .inr ⟨u,k,g⟩
  have h3 : Ask G B r x i z := .inr ⟨u,k,w,l⟩
  have le : leBoard (addBoard (addBoard (single j 1) (single y 1)) (single z 1))
      (cell G B r x i) := by
    intro o
    by_cases e : o=j
    · subst o;simp [addBoard,single,j1,j2,cell,h1]
    by_cases e' : o=y
    · subst o;simp [addBoard,single,e,yz,cell,h2]
    by_cases e'' : o=z
    · subst o;simp [addBoard,single,e,e',cell,h3]
    simp [addBoard,single,e,e',e'']
  have total := mass_mono G le
  rw [mass_add,mass_add,mass_single,mass_single,mass_single] at total
  have row := (balance p.diameter p.loss p.enough (x:=x) (fun _ _ => a)).1 i
  simp [invoice,single,k,occ,u] at row;omega

theorem wide_empty (p : Full G B r) (a : B x=3) (e : G.adj x y) (f : Other G r x y) : B y=0 := by
  have small : ¬ 2 ≤ B y := fun k => no_edge p.diameter p.loss a k (G.symm e)
  apply Nat.eq_zero_of_le_zero;apply Nat.le_of_not_gt;intro big
  obtain ⟨j,w,l⟩ := f
  obtain ⟨A,q,_,o,m⟩ := move p.loss e (by omega)
  have d : 2 ≤ A y := by omega
  have jy : j ≠ y := by rintro rfl;exact G.irrefl _ w.2
  have jx : j ≠ x := by rintro rfl;exact (far p.loss (x:=j) (by omega)).2 (G.symm w.1)
  have jr : j ≠ r := by rintro rfl;exact G.irrefl _ w.1
  have z := root_block q d w
  rw [m j jx jy] at z
  obtain ⟨i,g⟩ := allocated p a z jr
  rcases g with ⟨b,rj,ij⟩|⟨_,_,xj,_⟩
  · have ix : i ≠ x := by rintro rfl;exact l ij
    have iy : i ≠ y := by rintro rfl;exact small b
    have t := exclusive q (x:=i) (by rw [m i ix iy];exact b) d ⟨rj,ij⟩ w
    exact iy t
  exact l xj

theorem win (d : Dia G) (q : Bypass G r) (m : G.order ≤ mass G B) : Solves G B r := by
  apply Classical.byContradiction; intro h
  have p : Full G B r := ⟨d,h,m⟩
  obtain ⟨x,a⟩ := exists_three p
  have b : 2 ≤ B x := by omega
  obtain ⟨i,j⟩ := far h b
  obtain ⟨y,z,n,e,f,u,v,s,t,k,l⟩ := q x i j (narrow p b)
  exact n (just_one p (wide_empty p a e k) (wide_empty p a f l) u v s t)
end Prepub.Charge
