import CrossPath
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

set_option maxHeartbeats 2500000

theorem feed_two (xu : G.adj x u) (zu : G.adj z u) (uw : G.adj u w)
    (ne : x ≠ z) (a : 3 ≤ R x) (b : 3 ≤ R z) (c : 1 ≤ R u) :
    ∃ E, Reach G R E ∧ mass G R = mass G E + 3 ∧
      1 ≤ E w ∧ ∀ v, 0 < R v → 0 < E v := by
  obtain ⟨A,s,p,q,l⟩ := EccTwo.push xu (by omega : 2 ≤ R x)
  have z1 := l z ne.symm (diff zu)
  obtain ⟨D,t,f,g,j⟩ := EccTwo.push zu (by omega : 2 ≤ A z)
  obtain ⟨E,r',h,i,k⟩ := EccTwo.push uw (by omega : 2 ≤ D u)
  refine ⟨E,.tail (.tail (.tail (.refl _) s) t) r',?_,by omega,?_⟩
  · have := step_mass G s; have := step_mass G t; have := step_mass G r'; omega
  intro v v0
  by_cases e : v=u
  · subst v; omega
  by_cases y : v=w
  · subst v; omega
  rw [k v e y]
  by_cases n : v=z
  · subst v; omega
  rw [j v n e]
  by_cases d : v=x
  · subst v; omega
  rw [l v d e]; exact v0

theorem open_gate (h : Guard G r B) (p : Packed G B) (a : Hot F B y) :
    ∃ b D, G.adj b r ∧ B b = 0 ∧ Reach G (shot F B y) D ∧
      mass G (shot F B y) ≤ mass G D + 3 ∧ 1 ≤ D b ∧ 1 ≤ D y := by
  obtain ⟨m,E,t,k⟩ := shot_win h p a
  obtain ⟨b,yb,br⟩ := a.1.2.2
  obtain ⟨D,s,l,n,_⟩ := EccTwo.push yb (by omega : 2 ≤ E y)
  have big : F.Big B y := ⟨a.1,by
    rw [F.rest_mid _ a.1,(info h p a).2.1]; decide⟩
  refine ⟨b,D,br,F.big_nbr h.co big yb br,.tail t s,?_,by omega,by omega⟩
  have g : E y ≤ mass G E := le_total_of_mem (G.complete y)
  have := step_mass G s
  omega

theorem restore_forbidden (h : Guard G r B) (s : Stable G B) (p : Packed G B) (a : Hot F B y)
    (wy : G.adj w y) (e : rem F B y w = 0) (wr : ¬ G.adj w r)
    {E : Board V} (t : Reach G (rem F B y) E) (m : mass G (rem F B y) ≤ mass G E + 3)
    (ew : 1 ≤ E w) (pos : ∀ v, 0 < rem F B y v → 0 < E v) : False := by
  classical
  obtain ⟨b,D,br,b0,play,price,db,dy⟩ := open_gate h p a
  have start : addBoard (shot F B y) (rem F B y) = B := by
    funext v; have := shot_le F B y v; unfold addBoard rem; omega
  have endplay := reach_add G play t
  rw [start] at endplay
  have le := s _ endplay (by rw [← start,mass_add,mass_add]; omega)
  have one : sites G (Lost F B y) ≤ 1 := by
    by_cases l : 1 ≤ sites G (Lost F B y)
    · obtain ⟨x,i⟩ := sites_some l
      rw [← sites_eq (G:=G) x]
      exact sites_mono fun _ v => lost_unique h p a v i
    omega
  have gain : supportSize G B + mass G (single b 1) + mass G (single w 1) ≤
      supportSize G (addBoard D E) + sites G (Lost F B y) := by
    rw [support_count,support_count]
    unfold sites mass
    simp only [← total_add]
    apply total_le_total
    intro v _
    simp only [single]
    by_cases vb : v=b
    · subst v
      have bw : b ≠ w := fun t => wr (t ▸ br)
      simp only [ite_true,ite_eq_right bw,b0,Nat.lt_irrefl,ite_false]
      rw [ite_eq_left (by unfold addBoard; omega : 0 < addBoard D E b)]; omega
    rw [ite_eq_right vb]
    by_cases vw : v=w
    · subst v
      rw [ite_eq_left (rfl : w=w),ite_eq_left (by unfold addBoard; omega : 0 < addBoard D E w)]
      by_cases bw : 0 < B w
      · have lost : Lost F B y w := Classical.byContradiction fun no => by
          have := still a bw (diff wy) no; omega
        rw [ite_eq_left lost,ite_eq_left bw]; omega
      rw [ite_eq_right bw]; omega
    rw [ite_eq_right vw]
    by_cases v0 : 0 < B v
    · rw [ite_eq_left v0]
      by_cases l : Lost F B y v
      · rw [ite_eq_left l]; omega
      by_cases vy : v=y
      · subst v; rw [ite_eq_left (by unfold addBoard; omega : 0 < addBoard D E y)]; omega
      have := pos v (still a v0 vy l)
      rw [ite_eq_left (by unfold addBoard; omega : 0 < addBoard D E v)]; omega
    rw [ite_eq_right v0]; omega
  rw [mass_single,mass_single] at gain
  omega

end TenCross
#print axioms TenCross.feed_two
#print axioms TenCross.restore_forbidden
