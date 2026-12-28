import PairPayment
import PaperE_PositiveProducts_Part1
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Clone
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D : Board V}
    {U W : Board (Option V)} {k t : Nat}

def fold (x : V) : Option V → V
  | none => x
  | some i => i

def graph (G : Graph V) (x : V) : Graph (Option V) where
  verts := none :: G.verts.map some
  nodup := by
    simp only [List.nodup_cons, List.mem_map]
    exact ⟨by simp, G.nodup.map some (by intro a b h e; exact h (Option.some.inj e))⟩
  complete := by
    intro a; cases a with
    | none => simp
    | some i => simp [G.complete i]
  adj a b := a ≠ b ∧ (fold x a = fold x b ∨ G.adj (fold x a) (fold x b))
  irrefl _ e := e.1 rfl
  symm e := ⟨Ne.symm e.1,e.2.imp Eq.symm (fun h => G.symm h)⟩

theorem lift_edge (x : V) (e : G.adj y z) : (graph G x).adj (some y) (some z) :=
  ⟨by rintro a; have := Option.some.inj a; subst z; exact G.irrefl _ e,.inr e⟩

theorem copy_edge (G : Graph V) (x : V) : (graph G x).adj none (some x) :=
  ⟨by simp,.inl rfl⟩

theorem connected (h : Connected G) (x : V) : Connected (graph G x) := by
  have old (i j : V) : ∃ n, WalkLen (graph G x) (some i) (some j) n := by
    obtain ⟨n,r⟩ := h i j
    refine ⟨n,?_⟩
    induction r with
    | refl => exact .refl _
    | step a _ ih => exact .step (lift_edge _ a) ih
  have every (a : Option V) : ∃ n, WalkLen (graph G x) a (some x) n := by
    cases a with
    | none => exact ⟨1,.step (copy_edge G _) (.refl _)⟩
    | some i => exact old i x
  intro a b
  obtain ⟨_,p⟩ := every a
  obtain ⟨_,q⟩ := every b
  exact ⟨_,walkLen_trans p (walkLen_symm q)⟩

def extend (B : Board V) (a : Nat) : Board (Option V)
  | none => a
  | some i => B i

theorem total_some (l : List V) (U : Board (Option V)) :
    total (l.map some) U = total l (fun i => U (some i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem measure (G : Graph V) (x : V) (U : Board (Option V)) :
    mass (graph G x) U = U none + mass G (fun i => U (some i)) := by
  unfold mass
  simp only [graph,total_cons,total_some]

theorem weigh (G : Graph V) (x : V) (C : Board V) (k : Nat) :
    mass (graph G x) (extend C k) = k + mass G C := measure G x _

theorem lift_reach (x : V) (k : Nat) (r : Reach G C D) :
    Reach (graph G x) (extend C k) (extend D k) := by
  induction r with
  | refl => exact .refl _
  | tail _ s ih =>
    obtain ⟨i,j,e,p,q,r,w⟩ := s
    refine .tail ih ⟨_,_,lift_edge _ e,p,q,r,?_⟩
    intro u a b
    cases u with
    | none => rfl
    | some u => exact w _ (fun e => a (congrArg some e)) (fun e => b (congrArg some e))

variable [DecidableEq V]

theorem folded (G : Graph V) (x : V) (C : Board V) (k : Nat) :
    pushBoard (graph G x) (fold x) (extend C k) = addBoard C (single x k) := by
  funext y
  unfold pushBoard
  simp only [graph,total_cons,total_some,fold,extend]
  have a : total G.verts (fun i => if i=y then C i else 0) = C y := by
    refine Eq.trans (total_congr (g:=single y (C y)) ?_) (mass_single G y (C y))
    intro i _
    by_cases e:i=y <;> simp [e,single]
  exact (congrArg (fun z => (if x=y then k else 0) + z) a).trans (by
    by_cases e:x=y
    · simp [e,single,addBoard,Nat.add_comm]
    simp [single,addBoard,e,Ne.symm e])

theorem project (win : CoversDist (graph G x) (extend C 0) (extend D 1)) :
    CoversDist G C (addBoard D (single x 1)) := by
  obtain ⟨U,r,p⟩ := win
  obtain ⟨W,q,w⟩ := GraphPebbling.PaperE.weakHom_reach (G:=graph G x) (H:=G) (f:=fold x)
    (fun e => e.2) r
  rw [folded,show addBoard C (single x 0) = C by funext i; simp [addBoard,single]] at q
  refine ⟨W,q,?_⟩
  rw [← folded G x D 1]
  intro i; apply Nat.le_trans _ (w i)
  apply total_le_total; intro a _
  split <;> simp [p a]

end Prepub.Clone
