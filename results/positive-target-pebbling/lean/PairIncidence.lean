import PairFour
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

open scoped Classical
variable {r : V} {a k δ : Nat}

noncomputable def gates (G : Graph V) (r x : V) : Board V :=
  fun i => if G.adj r i ∧ G.adj x i then 1 else 0

theorem overlap (far : ¬ Near G x r) :
    degree G r + degree G x + 2 ≤ G.order + mass G (gates G r x) := by
  have sub : leBoard (addBoard (closed G r) (closed G x))
      (addBoard (fun _ => 1) (gates G r x)) := by
    intro i
    by_cases p : Near G r i
    · by_cases q : Near G x i
      · have a := p.resolve_left (fun h => far (h.symm ▸ q))
        have b := q.resolve_left (fun h => far (.inr (h.symm ▸ G.symm a)))
        simp [addBoard,closed,p,q,gates,a,b]
      simp [addBoard,closed,p,q]
    simp [addBoard,closed,p]; split <;> omega
  have b := mass_mono G sub
  rw [mass_add,mass_add,size_closed,size_closed,
    show mass G (fun _ => 1) = G.order by unfold mass Graph.order; rw [total_const,Nat.mul_one]] at b
  omega

theorem two_inside (t : 2 ≤ mass G A) : ∃ x z, leBoard (tokens x z) A := by
  obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=A) (by omega)
  obtain ⟨R,e,_,m⟩ := take_pile G (B:=A) (x:=x) (a:=1) hx
  obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=R) (by omega)
  obtain ⟨B,b,_,_⟩ := take_pile G (B:=R) (x:=z) (a:=1) hz
  refine ⟨x,z,?_⟩
  rw [e,b]; intro i; simp only [tokens,addBoard]; omega

theorem incidence_select (low : ∀ x, ¬ Near G x r → k ≤ mass G (gates G r x))
    (many : degree G r < (a+2)*k) : Selects G r a := by
  intro U b
  apply Classical.byContradiction; intro bad
  have no (x z : V) (sub : leBoard (tokens x z) U)
      (ok : Near G x r ∨ Near G z r ∨ Together G r x z) : False :=
    bad ⟨_,sub,by unfold tokens; rw [mass_add,mass_single,mass_single],pair_gate ok⟩
  have allfar (x : V) (hx : 0 < U x) : ¬ Near G x r := by
    intro near
    obtain ⟨R,e,_,m⟩ := take_pile G (B:=U) (x:=x) (a:=1) hx
    obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=R) (by omega)
    obtain ⟨B,d,_,_⟩ := take_pile G (B:=R) (x:=z) (a:=1) hz
    exact no x z (by rw [e,d]; intro i; simp only [tokens,addBoard]; omega) (.inl near)
  let F : V → V → Nat := fun x i => U x * gates G r x i
  have row : leBoard (scale k U) (Table.out G F) := by
    intro x
    unfold Table.out F scale
    rw [total_scale_left,Nat.mul_comm k]
    by_cases q : 0 < U x
    · exact Nat.mul_le_mul_left _ (low x (allfar x q))
    simp [Nat.eq_zero_of_not_pos q]
  have col : leBoard (Table.inp G F) (neighbors G r) := by
    intro i
    let T : Board V := fun x => F x i
    change mass G T ≤ neighbors G r i
    by_cases g : G.adj r i
    · rw [show neighbors G r i = 1 by simp [neighbors,g]]
      apply Nat.le_of_not_gt; intro t
      obtain ⟨x,z,sub⟩ := two_inside t
      have ts : leBoard T U := by
        intro v; simp only [T,F,gates]; split <;> simp
      have edge (v : V) (m : 0 < T v) : G.adj v i := by
        apply Classical.byContradiction; intro e
        simp [T,F,gates,e] at m
      have hz := token_pos sub
      exact no x z (fun j => Nat.le_trans (sub j) (ts j))
        (.inr (.inr ⟨i,g,edge x hz.1,edge z hz.2⟩))
    have z : mass G T = 0 := total_zero_of_all_zero (by intro v _; simp [T,F,gates,g])
    rw [z]; exact Nat.zero_le _
  have e := mass_mono G row
  rw [scale_mass,Nat.mul_comm] at e
  have v := mass_mono G col
  rw [Table.sum_in] at v
  have j : (a+2)*k ≤ degree G r :=
    Nat.le_trans (Nat.mul_le_mul_right k (by omega : a+2 ≤ mass G U)) (Nat.le_trans e v)
  omega

omit [DecidableEq V] in
theorem incidence_two (low : ∀ x, ¬ Near G x r → k ≤ mass G (gates G r x))
    (many : degree G r < (a+2)*k) : ReachTwo G r := by
  intro x far
  have p : 0 < k := by
    by_cases q : k = 0
    · simp [q] at many
    omega
  obtain ⟨i,g⟩ := positive_site (G:=G) (B:=gates G r x) (Nat.lt_of_lt_of_le p (low x far))
  have e : G.adj r i ∧ G.adj x i := by
    unfold gates at g; split at g
    · assumption
    omega
  exact ⟨i,e.2,G.symm e.1⟩

theorem incidence_target (h : Connected G) (pos : 0 < mass G D) (wide : 2 ≤ a)
    (ok : ∀ r, 0 < D r → ∃ k, (∀ x, ¬ Near G x r → k ≤ mass G (gates G r x)) ∧
      degree G r < (a+2)*k) :
    piDist G h D ≤ piK G h (mass G D) + (2*a - (supportSize G D + 2)) := by
  apply allowance_target h pos _ _ wide
  · intro i hi; obtain ⟨_,q,j⟩ := ok i hi
    exact incidence_two q j
  intro i hi; obtain ⟨_,q,j⟩ := ok i hi
  exact incidence_select q j

theorem dense_allowance (h : Connected G) (pos : 0 < mass G D) (wide : 2 ≤ a)
    (low : ∀ v, δ ≤ degree G v)
    (dense : (a+2)*G.order < (2*a+3)*δ + 2*(a+2)) :
    piDist G h D ≤ piK G h (mass G D) + (2*a - (supportSize G D + 2)) := by
  apply incidence_target h pos wide
  intro r _
  refine ⟨degree G r + δ + 2 - G.order,?_,?_⟩
  · intro x e; have := overlap e; have := low x; omega
  have inc := Nat.mul_le_mul_left (a+1) (low r)
  have k := Nat.mul_le_mul_left (a+2)
    (by omega : degree G r + δ + 2 ≤ degree G r + δ + 2 - G.order + G.order)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add (a+2) (_ - _) G.order] at k
  rw [Nat.add_mul,Nat.add_mul a 2 δ,Nat.mul_comm (a+2) 2] at k
  rw [Nat.add_mul (2*a) 3 δ, Nat.mul_assoc 2 a δ] at dense
  rw [Nat.add_mul, Nat.add_mul a 1 (degree G r),Nat.one_mul,Nat.one_mul] at inc
  omega

theorem spread_dense_target (h : Connected G) (pos : 0 < mass G D) (wide : 2 ≤ a)
    (sites : 2*a ≤ supportSize G D + 2) (low : ∀ v, δ ≤ degree G v)
    (dense : (a+2)*G.order < (2*a+3)*δ + 2*(a+2)) :
    piDist G h D ≤ piK G h (mass G D) := by
  have := dense_allowance h pos wide low dense
  omega

end Prepub.Payment
