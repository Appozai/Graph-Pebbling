import BridgeTight
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross
variable {m a k n : Nat} {A C : V → Prop}


-- D counts departures on a walk from x to y. Every departure needs one
-- partner for the travelling pebble, with multiplicity on repeated visits.
inductive Partners (G : Graph V) (x : V) : V → Board V → Prop where
  | nil : Partners G x x (fun _ => 0)
  | snoc {y z : V} {D : Board V} : Partners G x y D → G.adj y z →
      Partners G x z (addBoard D (single y 1))

variable {D E T : Board V}

theorem Partners.run (p : Partners G x y D) :
    Reach G (addBoard D (single x 1)) (single y 1) := by
  induction p with
  | nil =>
    rw [show addBoard (fun _ => 0) (single x 1) = single x 1 by funext a; simp [addBoard]]
    exact .refl _
  | @snoc y z D p e ih =>
    have q := reach_add_right G (single y 1) ih
    rw [show addBoard (single y 1) (single y 1) = single y (2*1) by
      funext a; by_cases eq : a=y <;> simp [addBoard,single,eq]] at q
    rw [show addBoard (addBoard D (single y 1)) (single x 1) =
        addBoard (addBoard D (single x 1)) (single y 1) by funext a; unfold addBoard; omega]
    exact reach_trans q (reach_edge_push G e 1)

-- Follow a marked pebble. Moves consuming it need not be simulated.
-- Instead, keep the partners apart from all the unmarked moves.
theorem trace_mark (play : Reach G (addBoard B (single x 1)) E) :
    ∃ y D T, Partners G x y D ∧ E = addBoard T (single y 1) ∧ Reach G B (addBoard T D) := by
  induction play with
  | refl =>
    refine ⟨x,_,B,.nil,rfl,?_⟩
    rw [show addBoard B (fun _ => 0) = B by funext a; simp [addBoard]]
    exact .refl _
  | @tail U E prior step ih =>
    obtain ⟨y,D,T,p,eq,q⟩ := ih
    subst U
    obtain ⟨u,v,uv,hi,hu,hv,other⟩ := step
    have ne := diff uv
    by_cases e : u=y
    · subst u
      let R := leftOver T (single y 1)
      have l : leBoard (single y 1) T := by
        intro a
        by_cases eq : a=y
        · subst a; simp [addBoard,single] at hi; simp [single]; omega
        simp [single,eq]
      have s : addBoard (single y 1) R = T := split_eq l
      refine ⟨v,_,R,p.snoc uv,?_,?_⟩
      · funext a
        have t := congrFun s a
        by_cases ay : a=y
        · subst a; simp [addBoard,single,ne] at hu t ⊢; omega
        by_cases av : a=v
        · subst a; simp [addBoard,single,ay] at hv t ⊢; omega
        rw [other a ay av]
        simp [addBoard,single,ay,av] at t ⊢; omega
      rwa [show addBoard R (addBoard D (single y 1)) = addBoard T D by
        funext a; have t := congrFun s a; unfold addBoard at *; omega]
    simp only [addBoard,single,ite_eq_right e,Nat.add_zero] at hi
    obtain ⟨R,m,su,sv,so⟩ := EccTwo.push uv hi
    refine ⟨y,D,R,p,?_,.tail q (step_add_right G D m)⟩
    funext a
    by_cases au : a=u
    · subst a; unfold addBoard at hu ⊢; omega
    by_cases av : a=v
    · subst a; unfold addBoard at hv ⊢; omega
    rw [other a au av]
    simp only [addBoard,so a au av]

-- The spare unit can supply exactly one destination after the original board
-- prepares a route and all the other demands together.
theorem mark_iff :
    CoversDist G (addBoard B (single x 1)) D ↔
    CoversDist G B D ∨ ∃ y P T, D = addBoard T (single y 1) ∧ Partners G x y P ∧
      CoversDist G B (addBoard T P) := by
  constructor
  · rintro ⟨E,play,le⟩
    obtain ⟨y,P,U,p,h,q⟩ := trace_mark play
    subst E
    by_cases pos : D y = 0
    · left
      refine ⟨_,q,?_⟩
      intro a
      by_cases ay : a=y
      · subst a; omega
      have l := le a; simp [addBoard,single,ay] at l; unfold addBoard; omega
    right
    let T := leftOver D (single y 1)
    have eq : D = addBoard T (single y 1) := by
      funext a
      by_cases ay : a=y <;> simp [T,leftOver,addBoard,single,ay] <;> omega
    refine ⟨y,P,T,eq,p,_,q,?_⟩
    intro a
    have l := le a
    rw [eq] at l; unfold addBoard at l ⊢; omega
  rintro (d|⟨y,P,T,e,p,U,q,l⟩)
  · exact coversDist_mono G (fun _ => Nat.le_add_right _ _) d
  subst D
  have t := reach_add_right G (single x 1) q
  have s := reach_add_left G T p.run
  obtain ⟨F,j,b⟩ := reach_mono G (B:=addBoard U (single x 1))
    (fun a => by have := l a; unfold addBoard at *; omega) s
  exact ⟨F,reach_trans t j,b⟩

def ReadyPath (G : Graph V) (B : Board V) (x r : V) : Prop :=
  ∃ P, Partners G x r P ∧ CoversDist G B P

theorem route_iff (loss : ¬ Solves G B r) :
    Solves G (addBoard B (single x 1)) r ↔ ReadyPath G B x r := by
  change Delivers G _ _ 1 ↔ _
  rw [delivers_iff_coversDist_single,mark_iff]
  constructor
  · rintro (d|⟨y,P,T,e,p,a⟩)
    · exact (loss (delivers_iff_coversDist_single.mpr d)).elim
    have yr : y = r := by
      apply Classical.byContradiction; intro ne
      have := congrFun e y; simp [single,addBoard,ne] at this
    subst y
    exact ⟨P,p,by obtain ⟨U,q,l⟩ := a; exact ⟨U,q,fun v => Nat.le_trans (Nat.le_add_left _ _) (l v)⟩⟩
  rintro ⟨P,p,E,q,l⟩
  exact .inr ⟨r,P,fun _ => 0,by funext a; simp [addBoard],p,E,q,by simpa [leBoard,addBoard] using l⟩

theorem Critical.routes {c : Connected G} (h : Critical G c r B) (x : V) :
    ReadyPath G B x r := (route_iff h.loses).mp (h.extra x)

end TenBridge
#print axioms TenBridge.trace_mark
#print axioms TenBridge.mark_iff
#print axioms TenBridge.route_iff
#print axioms TenBridge.Critical.routes
