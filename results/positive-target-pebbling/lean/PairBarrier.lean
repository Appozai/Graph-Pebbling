import PairTight
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {P D B E S C : Board V}
    {c d : Cut G} {x y z u v : V} {f : Nat}

/-- Two vertices which were charged in the old cut and now lie outside
    the new cut are counted even if they hold stock or carry demand. -/
theorem lost_gates (empty : ∀ i, 0 < D i → C i = 0)
    (ne : u ≠ v) (m : mid G c u = true) (n : mid G c v = true)
    (a : d.b u = false) (b : d.b v = false) :
    mass G (spare C) + supportSize G D + 2 ≤ mass G (outer d) +
      (part G (mid G d) (spare C) + part G d.b D) +
      (part G (mid G c) (spare C) + part G c.b D) := by
  let W := addBoard (single u 1) (single v 1)
  have k : mass G W = 2 := by unfold W; rw [mass_add,mass_single,mass_single]
  rw [←k,←marks_count]
  unfold mass part
  simp only [mass,←total_add]
  apply total_le_total
  intro i _
  have small : spare C i + marks D i ≤ 1 := by
    by_cases p : 0 < D i
    · simp [spare,marks,p,empty i p]
    simp [spare,marks,p]; omega
  have z : marks D i ≤ D i := by unfold marks; split <;> omega
  by_cases j : i=u ∨ i=v
  · have w : W i = 1 ∧ mid G c i = true ∧ d.b i = false := by
      rcases j with rfl|rfl
      · simp [W,single,addBoard,ne,m,a]
      simp [W,single,addBoard,Ne.symm ne,n,b]
    have cc : c.b i = true := by
      have := w.2.1; simp [mid] at this; exact this.1
    have dd : mid G d i = false := by simp [mid,w.2.2]
    simp only [w.1,w.2.1,w.2.2,outer,dd,cc,↓reduceIte,Bool.false_eq_true]
    omega
  have w : W i = 0 := by
    simp [W,single,addBoard,show i≠u from fun e => j (.inl e),show i≠v from fun e => j (.inr e)]
  by_cases p : mid G d i = true
  · have db : d.b i = true := by simp [mid] at p; exact p.1
    simp only [w,outer,p,db,↓reduceIte]; omega
  simp only [w,outer,p,Bool.false_eq_true,↓reduceIte]; omega

omit [DecidableEq V] in
theorem gate_middle (ax : c.a x = true) (by' : c.b y = false)
    (e : G.adj x u) (j : G.adj u y) : mid G c u = true := by
  have l := c.closed x u ax (.inr e)
  have w : c.a u = false := by
    cases g : c.a u
    · rfl
    have := c.closed _ _ g (.inr j)
    simp [by'] at this
  simp [mid,l,w]

/-- If both purchases fail, the stacked price contradicts the separator
    extracted from their common obstruction. -/
theorem open_gate (h : Connected G) (pos : 0 < mass G D)
    (empty : ∀ i, 0 < D i → C i = 0)
    (cash : piK G h (mass G D) + 1 ≤ mass G C + supportSize G D)
    (balance : mass G (pairs C) + f = 2*mass G D)
    (orig : cap G (pairs C) (spare C) D c = f)
    (val : Valid G B (spare C) E f) (es : leBoard E D)
    (xs : leBoard (addBoard B (single x 1)) (pairs C))
    (zs : leBoard (addBoard B (single z 1)) (pairs C))
    (miss : ∀ d, cap G B (spare C) E d = f → d.b y = false)
    (ne : u ≠ v) (xu : G.adj x u) (uy : G.adj u y)
    (xv : G.adj x v) (vy : G.adj v y) :
    ∃ g, G.adj x g ∧ Valid G (addBoard B (single z 1))
      (addBoard (spare C) (single g 1)) E (f+1) := by
  have sub : leBoard B (pairs C) := fun i => Nat.le_trans (Nat.le_add_right ..) (xs i)
  obtain ⟨base,eq,a⟩ := same_side sub es orig val
  have ax := live_source a xs
  have az := live_source a zs
  apply Classical.byContradiction
  intro stuck
  obtain ⟨d,dd,dz,du,dv,inc⟩ := double_block val base az miss uy vy
    (fun w => stuck ⟨u,xu,w⟩) (fun w => stuck ⟨v,xv,w⟩)
  have k := lost_gates empty ne (gate_middle ax (miss _ base) xu uy)
    (gate_middle ax (miss _ base) xv vy) du dv
  have b := sep_lower h d dz du pos
  have j := same_sub es eq inc
  have := decomp G C
  unfold cap at dd orig
  omega
end Prepub.Payment
