import GateReserve
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

namespace AtGate
variable {b : V}

def Tri (G : Graph V) (r b : V) (B : Board V) (w : V) := G.adj w r ∧ G.adj w b ∧ B w = 0

-- A donor for another row cannot reach a hot middle through a single
-- occupied relay, even if that relay would vanish in the three-pebble play.
theorem separated (h : Expensive G r B) (p : Packed G B)
    (i : Donor F B y v x) (a : Hot F B y) (q : Way G B x y) : False := by
  have f := i.feed
  have bx : 3 ≤ rem F B y x := by rw [intact a.1 f i.other]; exact i.large
  have nx := i.out a
  have no := no_way (wall h p a) (by decide) bx nx
  rcases q with e|⟨u,xu,uy,pu⟩
  · exact no (.inl e)
  by_cases pos : 1 ≤ rem F B y u
  · exact no (.inr ⟨u,xu,uy,pos⟩)
  have lost : Lost F B y u := Classical.byContradiction fun l =>
    pos (still a pu (diff uy) l)
  have free := intact (B:=B) i.hot.1 lost.1 (Ne.symm i.other)
  have bu : 2 ≤ rem F B v u := by rw [free]; have := lost.2.2; omega
  have four : 4 ≤ B x := by
    apply Nat.le_of_not_lt; intro low
    have := i.large
    exact first (odd_stop h p i.hot f (by omega)) (by decide) bu (G.symm xu)
  have sub : leBoard (single x 4) (rem F B y) := by
    intro z; by_cases e : z=x
    · subst z; simp [single,intact a.1 f i.other,four]
    simp [single,e]
  exact short_four h p a sub (by rw [mass_single]; decide)
    (move_one (k:=1) uy (move_one (k:=2) xu (lone x 4)))

theorem Reserve.charge (s : Reserve F B R b y) (idx : y=r ∨ Hot F B y) (h : Expensive G r B) (p : Packed G B)
    (i : Donor F B y v x) (wb : G.adj w b) (zero : R w = 0) (q : Way G R x w) :
    Leak F B w ∨ Tri G r b B w := by
  classical
  have wy : ¬ (w=y ∧ Hot F B y) := by
    rintro ⟨e,a⟩
    subst w
    apply separated h p i a
    rcases q with t|⟨u,l,j,k⟩
    · exact .inl t
    exact .inr ⟨u,l,j,Nat.le_trans k (s.sub u)⟩
  have bw : B w = 0 := (s.empty w (diff wb) zero).resolve_right (fun t => wy ⟨t.1,t.2.1⟩)
  by_cases wr : G.adj w r
  · exact .inr ⟨wr,wb,bw⟩
  have nr : w ≠ r := by
    intro e; subst w
    rcases q with j|⟨u,l,ur,_⟩
    · exact i.feed.1.2.1 j
    exact i.feed.1.2.2 ⟨u,l,ur⟩
  have mw : Mid G r w := ⟨nr,wr,b,wb,s.gate⟩
  have a : 3 ≤ R x := by rw [s.free _ _ i.feed i.other]; exact i.large
  obtain ⟨W,l,m,d,_,wx,_⟩ := q.play a (fun f => by subst w; omega)
  refine .inl ⟨bw,.inr ⟨mw,?_⟩⟩
  suffices F.got B w + mass G (single x 2) ≤ mass G W by rw [mass_single] at this; omega
  unfold TokenFrame.got mass
  rw [← total_add]
  apply total_le_total
  intro u _
  by_cases ux : u=x
  · subst u
    have no : ¬ (Outer G r x ∧ F.a x = w) := fun f => by
      have t : Feed F w x := f
      have := p x i.large w t.edge; omega
    simp [single,no,wx]
  rw [show single x 2 u = 0 by simp [single,ux]]
  split
  next f =>
    have feed : Feed F w u := f
    have low : ¬ 3 ≤ B u := fun t => by have := p u t w feed.edge; omega
    by_cases paid : W u = 0
    · by_cases act : 2 ≤ B u
      · have keep : 2 ≤ R u := by
          by_cases e : w=y
          · have : ¬ Hot F B y := fun t => wy ⟨e,t⟩
            -- occupied base uses y=r, which is never a middle
            exact (mw.1 (e.trans (idx.resolve_right this))).elim
          rw [s.free _ _ feed e]; exact act
        have le : leBoard (addBoard W (single u 2)) R := by
          intro z
          by_cases zu : z=u
          · subst z; simp [addBoard,single,paid,keep]
          simp [addBoard,single,zu,l z]
        exact False.elim (s.stop _ le (by rw [mass_add,mass_single]; omega)
          (move_one (k:=1) wb (delivers_plus (i:=1) (j:=1) d (move_one (k:=1) feed.edge (lone u 2)))))
      omega
    omega
  next => omega

open Classical in
theorem Reserve.bound (s : Reserve F B R b y) (idx : y=r ∨ Hot F B y) (h : Expensive G r B)
    (p : Packed G B) (diam : ∀ u, Within G u)
    (high : 2*G.order + 1 + n ≤ mass G B + supportSize G B) :
    3 + n + 2*(sites G (fun v => G.adj v r ∧ B v = 0) - sites G (F.Big B)) ≤
     sites G (Tri G r b B) + (if Hot F B y then 1 else 0) := by
  let P := fun v w => G.adj w b ∧ R w = 0 ∧
    ∃ x, Donor F B y v x ∧ Way G R x w
  let E := fun w => w=y ∧ Hot F B y
  have ub : sites G (fun v => Hot F B v ∧ v ≠ y) ≤
      sites G (fun w => Leak F B w ∨ Tri G r b B w) := by
    apply inject_sites P
    · rintro v ⟨j,l⟩
      obtain ⟨x,f,t⟩ := (info h p j).2.2.1
      have i : Donor F B y v x := ⟨j,l,f,t⟩
      obtain ⟨w,e,z,q⟩ := s.seek diam p i
      exact ⟨w,s.charge idx h p i e z q,e,z,x,i,q⟩
    rintro u v w _ _ ⟨e,t,x,i,q⟩ ⟨_,_,z,j,g⟩
    exact s.unique h p i j e t q g
  have one : sites G (Hot F B) ≤ sites G (fun v => Hot F B v ∧ v ≠ y) + sites G E := by
    refine Nat.le_trans ?_ (sites_or _ _)
    apply sites_mono; intro w t
    by_cases l : w=y
    · exact .inr ⟨l,l ▸ t⟩
    exact .inl ⟨t,l⟩
  have e : sites G E ≤ (if Hot F B y then 1 else 0) := by
    split
    next =>
      rw [← sites_eq (G:=G) y]; exact sites_mono fun _ v => v.1
    next t =>
      exact Nat.le_of_eq (total_zero_of_all_zero fun _ _ => ite_eq_right fun g => t g.2)
  have := pressure h p diam high F
  have := sites_or (G:=G) (Leak F B) (Tri G r b B)
  omega
end AtGate
end TenCross
#print axioms TenCross.AtGate.Reserve.charge
#print axioms TenCross.AtGate.Reserve.bound
