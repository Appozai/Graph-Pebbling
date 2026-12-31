import CrossAtoms
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

def Same (G : Graph V) (m a : Nat) (x y : V) :=
  ∀ A C, Atom G m a A C → (A x ↔ A y)

def Link (G : Graph V) (m a : Nat) (x y : V) :=
  ∃ u v, Same G m a x u ∧ Same G m a y v ∧ N G u v

theorem Same.self (x : V) : Same G m a x x := fun _ _ _ => Iff.rfl
theorem Same.flip (b : Same G m a x y) : Same G m a y x := fun _ _ t => (b _ _ t).symm
theorem Same.then' (b : Same G m a x y) (c : Same G m a y z) : Same G m a x z :=
  fun _ _ t => (b _ _ t).trans (c _ _ t)
theorem Same.link (b : Same G m a x y) : Link G m a x y :=
  ⟨x,x,.self _,b.flip,.inl rfl⟩
theorem Link.edge (e : G.adj x y) : Link G m a x y := ⟨x,y,.self _,.self _,.inr e⟩
theorem Link.self (x : V) : Link G m a x x := (Same.self _).link
theorem Link.flip (b : Link G m a x y) : Link G m a y x := by
  obtain ⟨u,v,h,l,e⟩ := b
  exact ⟨v,u,l,h,e.imp Eq.symm G.symm⟩
theorem Link.last (b : Link G m a x y) (l : Same G m a y z) : Link G m a x z := by
  obtain ⟨u,v,h,t,e⟩ := b
  exact ⟨u,v,h,l.flip.then' t,e⟩

theorem cell (f : Best G m a) (s : Atom G m a A C) (ax : A x) :
    Same G m a x = A := by
  funext y
  apply propext
  refine ⟨fun t => (t _ _ s).mp ax,?_⟩
  intro ay X Y t
  have lo := f.lower t.toSep.swap (by rw [Nat.add_comm,t.sum])
  exact ⟨fun e => inside f s t.toSep t.sum lo ax e y ay,
         fun e => inside f s t.toSep t.sum lo ay e x ax⟩

structure Cells (G : Graph V) (m a k : Nat) : Prop where
  pos : 1 ≤ a
  sep : 2*a ≤ k
  group : ∀ x, sites G (Same G m a x) = a
  cloud : ∀ x, sites G (Link G m a x) ≤ a+k

theorem cells (c : Connected G) (tr : TransitiveAt G r)
    (f : Best G m a) (s : Atom G m a A C) : Cells G m a (G.order-m) := by
  obtain ⟨b,j⟩ := s.left
  have := sites_drop (G:=G) j
  have := s.small
  have := twice c tr f s
  constructor
  · omega
  · omega
  · intro x
    obtain ⟨X,Y,t,tx⟩ := through tr s x
    rw [cell f t tx,t.small]
  intro x
  obtain ⟨X,Y,t,tx⟩ := through tr s x
  have l : sites G (Link G m a x) ≤ sites G (fun v => ¬ Y v) := by
    apply sites_mono
    rintro y ⟨u,v,p,q,e⟩
    have xu := (p X Y t).mp tx
    have off : ¬ Y v := by
      rcases e with rfl|e
      · exact t.dis _ xu
      exact fun a => (t.apart _ _ xu a).2 e
    obtain ⟨U,W,g,gv⟩ := through tr s v
    exact whole f g t gv off y ((q U W g).mpr gv)
  have := cloud_size t
  omega

def Ball (G : Graph V) (m a : Nat) (r : V) : Nat → V → Prop
  | 0 => Same G m a r
  | n+1 => fun y => ∃ x, Ball G m a r n x ∧ Link G m a x y
def Ring (G : Graph V) (m a : Nat) (r : V) (n : Nat) (x : V) :=
  Ball G m a r (n+1) x ∧ ¬ Ball G m a r n x

theorem Ball.fill (b : Ball G m a r n x) (s : Same G m a x y) : Ball G m a r n y := by
  cases n with
  | zero => exact Same.then' b s
  | succ n =>
    obtain ⟨u,h,e⟩ := b
    exact ⟨u,h,e.last s⟩
theorem Ball.grow (b : Ball G m a r n x) : Ball G m a r (n+1) x :=
  ⟨x,b,.self _⟩
theorem Ball.root (r : V) (n : Nat) : Ball G m a r n r := by
  induction n with
  | zero => exact Same.self _
  | succ _ ih => exact ih.grow
theorem Ball.reach (h : WalkLen G x r n) {D : Nat} (l : n ≤ D) : Ball G m a r D x := by
  induction h generalizing D with
  | refl => exact .root _ _
  | step e _ ih =>
    cases D with
    | zero => omega
    | succ d => exact ⟨_,ih (D:=d) (by omega),.edge (G.symm e)⟩

theorem Ring.fill (b : Ring G m a r n x) (s : Same G m a x y) : Ring G m a r n y :=
  ⟨b.1.fill s,fun h => b.2 (h.fill s.flip)⟩
theorem Ring.prev (b : Ring G m a r (n+1) x) :
    ∃ y, Ring G m a r n y ∧ Link G m a x y := by
  obtain ⟨⟨y,h,e⟩,i⟩ := b
  exact ⟨y,⟨h,fun j => i ⟨y,j,e⟩⟩,e.flip⟩

theorem ball_add (G : Graph V) (m a : Nat) (r : V) (n : Nat) :
    sites G (Ball G m a r (n+1)) = sites G (Ball G m a r n) + sites G (Ring G m a r n) := by
  rw [sites_apart (fun _ b h => h.2 b)]
  congr 1
  funext x; apply propext
  exact ⟨fun b => Classical.byCases (fun h => Or.inl h) (fun h => Or.inr ⟨b,h⟩),fun t => t.elim Ball.grow And.left⟩
end TenCross
#print axioms TenCross.cells
#print axioms TenCross.Ball.reach
