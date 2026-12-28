import PairLeave
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

structure Balance (h : Connected G) (C D : Board V) (c : Cut G) (f : Nat) : Prop where
  pos : 0 < mass G D
  empty : ∀ i, 0 < D i → C i = 0
  cash : piK G h (mass G D) + 1 ≤ mass G C + supportSize G D
  balance : mass G (pairs C) + f = 2*mass G D
  orig : cap G (pairs C) (spare C) D c = f

/-- A cut retaining source x but excluding gate u. -/
def Block (G : Graph V) (B S D : Board V) (c : Cut G) (f : Nat) (x u : V) : Prop :=
  mid G c u = true ∧ ∃ d : Cut G, cap G B S D d = f ∧ d.a x = true ∧ d.b u = false

theorem Balance.unique (p : Balance h C D c f) (ok : Valid G B (spare C) D f)
    (one : Block G B (spare C) D c f x u) (two : Block G B (spare C) D c f x v) :
    u = v := by
  obtain ⟨m,d,l,a,b⟩ := one
  obtain ⟨n,e,r,j,k⟩ := two
  have q := (meet_tight ok l r).1
  have miss : (interCut G d e).b u = false := by simp [interCut,b]
  have miss' : (interCut G d e).b v = false := by simp [interCut,k]
  have src : (interCut G d e).a x = true := by simp [interCut,a,j]
  apply Classical.byContradiction; intro ne
  have := lost_gates p.empty ne m n miss miss'
  have := sep_lower h _ src miss p.pos
  have := decomp G C
  have := p.cash
  have := p.balance
  have orig := p.orig
  unfold cap at q orig
  omega

theorem Balance.marked (p : Balance h C D c f) (pos : 0 < f)
    (one : Block G B (spare C) D c f x u) :
    f = 1 ∧ 1 ≤ spare C u + D u := by
  obtain ⟨_,d,l,a,b⟩ := one
  have t := count_out d C D p.empty
  have := sep_lower h _ a b p.pos
  have := decomp G C
  have := p.cash
  have := p.balance
  unfold cap at l
  refine ⟨by omega,?_⟩
  apply Nat.le_of_not_gt; intro no
  suffices r : mass G (spare C) + supportSize G D + 1 ≤
      mass G (outer d) + part G (mid G d) (spare C) + part G d.b D by omega
  rw [←mass_single G u 1,support_count]
  unfold part mass
  simp only [←total_add]
  apply total_le_total
  intro i _
  by_cases e : i = u
  · subst i
    simp [outer,mid,b,single,show D u = 0 by omega,show spare C u = 0 by omega]
  by_cases q : 0 < D i
  · cases a : d.a i <;> cases b : d.b i <;>
      simp [spare,outer,mid,q,p.empty i q,a,b,single,e] <;> omega
  cases a : d.a i <;> cases b : d.b i <;> simp [spare,outer,mid,q,a,b,single,e] <;> omega

theorem Balance.positive (p : Balance h C D c f) (pos : 0 < f)
    (one : Block G B (spare C) D c f x u) (two : Block G B (spare C) D c f z v) :
    u = v := by
  obtain ⟨eq,m⟩ := p.marked pos one
  have n := (p.marked pos two).2
  apply Classical.byContradiction; intro ne
  have ub : c.b u = true := by have := one.1; simp [mid] at this; exact this.1
  have vb : c.b v = true := by have := two.1; simp [mid] at this; exact this.1
  have q : 2 ≤ part G (mid G c) (spare C) + part G c.b D := by
    rw [show 2 = mass G (addBoard (single u 1) (single v 1)) by
      rw [mass_add,mass_single,mass_single]]
    unfold part mass
    rw [←total_add]
    apply total_le_total; intro i _
    by_cases e : i=u
    · subst i; simp [addBoard,single,ne,ub,one.1,m]
    by_cases j : i=v
    · subst i; simp [addBoard,single,e,vb,two.1,n]
    simp [addBoard,single,e,j]
  have o := p.orig
  unfold cap at o; omega

end Prepub.Payment
