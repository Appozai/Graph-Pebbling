import FarCore
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Far
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

/-- At each site the charge for a pair is twice w. The rate for an
incoming pebble is either w or twice w if the first singleton is free. -/
structure UnitPrice where
  w : Nat
  free : Bool

def lin (n : Nat) : UnitPrice := ⟨n,false⟩
def round (n : Nat) : UnitPrice := ⟨n,true⟩
def energy (p : UnitPrice) (k : Nat) := if p.free then 2*p.w*(k/2) else p.w*k
def rate (p : UnitPrice) := if p.free then 2*p.w else p.w
def totalE (G : Graph V) (p : V → UnitPrice) (C : Board V) :=
  mass G (fun v => energy (p v) (C v))

theorem income (p : UnitPrice) (k : Nat) : energy p (k+1) ≤ energy p k + rate p := by
  unfold energy rate; split
  · rw [← Nat.mul_succ]; apply Nat.mul_le_mul_left; omega
  · rw [Nat.mul_succ]; exact Nat.le_refl _

theorem output (p : UnitPrice) (k : Nat) : energy p (k+2)=energy p k + 2*p.w := by
  unfold energy; split
  · rw [show (k+2)/2=k/2+1 by omega,Nat.mul_succ]
  rw [Nat.mul_add,Nat.mul_comm _ 2]

theorem fall (p : V → UnitPrice) {C D : Board V} {x y : V}
    (ne : x ≠ y) (h : rate (p y) ≤ 2*(p x).w)
    (a : D x+2=C x) (b : D y=C y+1) (o : ∀ z, z ≠ x → z ≠ y → D z=C z) :
    totalE G p D ≤ totalE G p C := by
  have l : leBoard (addBoard (fun v => energy (p v) (D v)) (single x (2*(p x).w)))
      (addBoard (fun v => energy (p v) (C v)) (single y (2*(p x).w))) := by
    intro v; by_cases i : v=x
    · subst v; simp [addBoard,single,ne,← a,output]
    by_cases j : v=y
    · subst v; have := income (p y) (C y)
      simp [addBoard,single,i,b]; omega
    simp [addBoard,single,i,j,o v i j]
  have := mass_mono G l
  rw [mass_add,mass_add,mass_single,mass_single] at this
  exact Nat.le_of_add_le_add_right this

/-- One energy inequality for each possible first gate reaching two.
Other gates need no credit, because none has moved before that time. -/
structure Guard (G : Graph V) (r : V) (A : Board V) (g : V) where
  p : V → UnitPrice
  small : totalE G p A < 2*(p g).w
  ok : ∀ x y, Away G r x → G.adj x y → rate (p y) ≤ 2*(p x).w

theorem blocked {A : Board V} (z : A r=0)
    (gatesOK : ∀ g, G.adj g r → Nonempty (Guard G r A g)) : ¬ Solves G A r := by
  have inv {D : Board V} (p : Reach G A D) : D r=0 ∧
      ∀ g, G.adj g r → ∀ d : Guard G r A g, totalE G d.p D < 2*(d.p g).w := by
    induction p with
    | refl => exact ⟨z,fun _ _ d => d.small⟩
    | @tail C D _ t ih =>
      obtain ⟨x,y,e,b,a,v,o⟩ := t
      have farx : Away G r x := by
        refine ⟨fun i => by subst x; omega,?_⟩
        intro j
        obtain ⟨d⟩ := gatesOK x j
        have l := ih.2 x j d
        have k := le_total_of_mem (f:=fun u => energy (d.p u) (C u)) (G.complete x)
        change energy (d.p x) (C x) ≤ totalE G d.p C at k
        rw [show C x=C x-2+2 by omega,output] at k; omega
      have ne : x ≠ y := fun i => G.irrefl x (i ▸ e)
      refine ⟨(o _ (Ne.symm farx.1) (fun i => farx.2 (i ▸ e))).trans ih.1,?_⟩
      intro g j d
      exact Nat.lt_of_le_of_lt (fall _ ne (d.ok _ _ farx e) a v o) (ih.2 g j d)
  rintro ⟨D,p,w⟩; have := (inv p).1; omega

noncomputable def atGate (G : Graph V) (r g : V) (k : Nat)
    (f : V → UnitPrice) (v : V) := by
  classical
  exact if v=g then lin k else if Away G r v then f v else lin 0

omit [DecidableEq V] in
theorem away_gate {g : V} (h : G.adj g r) : ¬ Away G r g := fun i => i.2 h

theorem gate_rule {g : V} (eg : G.adj g r) (k : Nat) (f : V → UnitPrice)
    (fe : ∀ x y, Away G r x → Away G r y → G.adj x y → rate (f y) ≤ 2*(f x).w)
    (toG : ∀ x, Away G r x → G.adj x g → k ≤ 2*(f x).w) :
    ∀ x y, Away G r x → G.adj x y →
    rate (atGate G r g k f y) ≤ 2*(atGate G r g k f x).w := by
  classical
  intro x y a e
  have ne : x ≠ g := fun j => away_gate eg (j ▸ a)
  by_cases t : y=g
  · subst y; simpa [atGate,rate,lin,ne,a] using toG _ a e
  by_cases u : Away G r y
  · simpa [atGate,ne,t,u,a] using fe _ _ a u e
  simp [atGate,ne,t,u,a,lin,rate]

theorem guard_stack (A : Board V) {x g : V} (ex : Away G r x) (eg : G.adj g r)
    (k : Nat) (f : V → UnitPrice)
    (fe : ∀ u v, Away G r u → Away G r v → G.adj u v → rate (f v) ≤ 2*(f u).w)
    (toG : ∀ u, Away G r u → G.adj u g → k ≤ 2*(f u).w)
    (rest : ∀ y, Away G r y → y ≠ x → energy (f y) (A y)=0)
    (small : k*A g+energy (f x) (A x)<2*k) :
    Nonempty (Guard G r A g) := by
  classical
  have n : x ≠ g := fun i => away_gate eg (i ▸ ex)
  let p := atGate G r g k f
  refine ⟨p,?_,gate_rule eg k f fe toG⟩
  have l : (fun u => energy (p u) (A u)) =
      addBoard (single g (k*A g)) (single x (energy (f x) (A x))) := by
    funext v
    by_cases e : v=g
    · subst v; simp [p,atGate,energy,lin,single,addBoard,Ne.symm n]
    by_cases i : v=x
    · subst v; simp [p,atGate,ex,n,addBoard,single]
    by_cases j : Away G r v
    · simp [p,atGate,j,e,i,addBoard,single,rest _ j i]
    simp [p,atGate,j,e,i,addBoard,single,energy,lin]
  unfold totalE; rw [l,mass_add,mass_single,mass_single]
  simpa [p,atGate,lin] using small
end Prepub.Far
