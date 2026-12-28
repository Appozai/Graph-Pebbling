import NeighbourBalance
open GraphPebbling.Core Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r g h x y : V} {C D : Board V}

/-- A private vertex is one of the vertices assigned exclusively to a gateway. -/
structure Rooms (G : Graph V) (r : V) where
  site : V → V → Prop
  valid : ∀ {g x}, site g x → G.adj r g ∧ G.adj x g ∧ x ≠ r ∧ ¬G.adj r x
  unique : ∀ {g h x}, site g x → site h x → g=h

variable (L : Rooms G r)
def inside (g v : V) := (G.adj r g ∧ v=g) ∨ L.site g v
def loose (x : V) := x ≠ r ∧ ∀ g, ¬inside L g x
def sends (g x : V) := G.adj r g ∧ loose L x ∧
  (G.adj x g ∨ ∃ u v, u ≠ v ∧ L.site g u ∧ L.site g v ∧ G.adj x u ∧ G.adj x v)
def Serving := ∀ x, x ≠ r → (∃ g, inside L g x) ∨ ∃ g h, g ≠ h ∧ sends L g x ∧ sends L h x
noncomputable def point (g x : V) (n : Nat) :=
  if inside L g x then n else if sends L g x then n/2 else 0
noncomputable def score (C : Board V) (g : V) := mass G (fun v => point L g v (C v))
noncomputable def stock (C : Board V) (g : V) := mass G (fun v => if inside L g v then C v else 0)
noncomputable def quota (g : V) := stock L (fun _ => 1) g
def Dry (C : Board V) (g : V) := ∀ x, sends L g x → C x ≤ 1

omit [DecidableEq V] in
theorem owner (a : inside L g x) : G.adj r g := a.elim And.left (fun s => (L.valid s).1)

omit [DecidableEq V] in
theorem only (a : inside L g x) (b : inside L h x) : g=h := by
  rcases a with ⟨i,f⟩|i <;> rcases b with ⟨j,t⟩|j
  · exact f.symm.trans t
  · subst x; exact False.elim ((L.valid j).2.2.2 i)
  · subst x; exact False.elim ((L.valid i).2.2.2 j)
  exact L.unique i j

omit [DecidableEq V] in
theorem dry_score (a : Dry L C g) : score L C g = stock L C g := by
  apply total_congr; intro v _
  by_cases t : sends L g v
  · have := a v t;simp [point,t,show C v/2=0 by omega]
  simp [point,t]

theorem alter (f : V → Nat → Nat) (n : x ≠ y)
    (o : ∀ z, z ≠ x → z ≠ y → D z=C z)
    (a : f x (D x)+1=f x (C x)) (b : f y (D y)=f y (C y)+1) :
    mass G (fun z => f z (D z)) = mass G (fun z => f z (C z)) := by
  have e : addBoard (fun z => f z (D z)) (single x 1) =
      addBoard (fun z => f z (C z)) (single y 1) := by
    funext z
    by_cases i : z=x
    · subst z; simp [addBoard,single,n,a]
    by_cases j : z=y
    · subst z;simp [addBoard,single,i,b]
    simp [addBoard,single,i,j,o z i j]
  have v := congrArg (mass G) e;rw [mass_add,mass_add,mass_single,mass_single] at v;omega

theorem serve (bad : Miss G C r) (e : sends L g x) (a : 2 ≤ C x) (b : G.adj x y)
    (t : inside L g y) : ∃ D, Miss G D r ∧ mass G D < mass G C ∧ score L D g=score L C g ∧
      D y=C y+1 ∧ ∀ z, z ≠ x → z ≠ y → D z=C z := by
  obtain ⟨D,d,k,u,m⟩ := move bad b a
  have n : x ≠ y := by rintro rfl;exact G.irrefl _ b
  have q := step_mass G (show Step G C D from ⟨x,y,b,a,k,u,m⟩)
  refine ⟨D,d,by omega,alter (point L g) n m ?_ ?_,u,m⟩
  · simp [point,e,e.2.1.2 g];omega
  simp [point,t,u]

omit [DecidableEq V] in
theorem constant_stock (a : sends L h x) (b : inside L h y) (n : g ≠ h)
    (o : ∀ z, z ≠ x → z ≠ y → D z=C z) : stock L D g=stock L C g := by
  apply total_congr;intro z _
  split
  · rename_i t
    exact o z (by rintro rfl;exact a.2.1.2 g t) (by rintro rfl;exact n (only L t b))
  rfl

theorem normal (bad : Miss G C r) (a : G.adj r g) :
    stock L C g ≤ quota L g + 1 ∧
      (stock L C g = quota L g + 1 → C g=0 ∧
        (∀ v, L.site g v → C v%2=1) ∧ ∃ v, L.site g v ∧ C v=3) := by
  have k : C g ≤ 1 := Nat.le_of_not_gt (fun t => (far bad t).2 (G.symm a))
  by_cases act : ∃ v, L.site g v ∧ 2 ≤ C v
  · obtain ⟨v,p,j⟩ := act
    have l := (L.valid p).2.1
    have z := root_block bad j (show Common G r v g from ⟨a,l⟩)
    have m : C v ≤ 3 := by
      apply Nat.le_of_not_gt;intro t
      exact bad (delivers_of_walkLen G (.step l (.step (G.symm a) (.refl _))) (by simp;omega))
    have n : v ≠ g := by rintro rfl;exact G.irrefl _ l
    have small (x : V) (s : L.site g x) (u : x ≠ v) : C x ≤ 1 :=
      Nat.le_of_not_gt (fun w => u (exclusive bad w j ⟨a,(L.valid s).2.1⟩ ⟨a,l⟩))
    let A x := if inside L g x then 1 else 0
    let B x := if inside L g x then C x else 0
    have sub : leBoard (addBoard B (single g 1)) (addBoard A (single v 2)) := by
      intro x
      by_cases u : x=g
      · subst x;simp [addBoard,A,B,single,z,show inside L g g from .inl ⟨a,rfl⟩]
      by_cases t : x=v
      · subst x;simp [addBoard,A,B,single,u,show inside L g v from .inr p];omega
      simp only [addBoard,single,u,t,↓reduceIte,Nat.add_zero,A,B]
      split
      · rename_i e;exact small x (e.resolve_left (fun s => u s.2)) t
      exact Nat.le_refl _
    have l1 : mass G A=quota L g := rfl
    have l2 : mass G B=stock L C g := rfl
    have w := mass_mono G sub
    rw [mass_add,mass_add,mass_single,mass_single,l1,l2] at w
    refine ⟨by omega,fun full => ?_⟩
    have q := total_tight (G:=G) sub (by rw [mass_add,mass_add,mass_single,mass_single,l1,l2];omega)
    have val (x) (s : L.site g x) : C x=1+single v 2 x := by
      have i : x ≠ g := by rintro rfl; exact G.irrefl _ (L.valid s).2.1
      simpa [A,B,addBoard,single,i,show inside L g x from .inr s] using q x
    refine ⟨z,?_,v,p,by simpa [single] using val v p⟩
    intro x s;rw [val x s];unfold single;split <;> rfl
  have u : stock L C g ≤ quota L g := by
    apply total_le_total;intro x _
    split
    · rename_i j
      rcases j with ⟨_,rfl⟩|t
      · exact k
      exact Nat.le_of_not_gt (fun b => act ⟨x,t,b⟩)
    exact Nat.le_refl _
  omega
end Prepub.Paired
