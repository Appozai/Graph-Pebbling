import GatePressure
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

structure Reserve (F : TokenFrame G r) (B R : Board V) (b y : V) : Prop where
  gate : G.adj b r
  stop : ∀ W, leBoard W R → mass G W ≤ 7 → Delivers G W b 1 → False
  free : ∀ z u, Feed F z u → z ≠ y → R u = B u
  empty : ∀ u, u ≠ b → R u = 0 → B u = 0 ∨ (u=y ∧ Hot F B y ∧ G.adj u b)
  sub : leBoard R B

theorem start {W : Board V} (h : Expensive G r B) (br : G.adj b r)
    (base : Delivers G W b 1) (size : mass G W ≤ 3) (le : leBoard (addBoard W R) B) :
    ∀ T, leBoard T R → mass G T ≤ 7 → Delivers G T b 1 → False := by
  intro T l m d
  have z := h _ (show leBoard (addBoard W T) B from fun v =>
    Nat.le_trans (Nat.add_le_add_left (l v) _) (le v)) (near_two br (delivers_plus base d))
  rw [mass_add] at z; omega

theorem occupied (F : TokenFrame G r) (h : Expensive G r B) (br : G.adj b r) (bb : 1 ≤ B b) :
    ∃ R, Reserve F B R b r := by
  let R := fun v => B v - single b 1 v
  have sub : leBoard (addBoard (single b 1) R) B := by
    intro v; by_cases e : v=b <;> simp [R,addBoard,single,e] <;> omega
  refine ⟨R,br,start h br (lone b 1) (by rw [mass_single]; decide) sub,?_,?_,fun v => Nat.sub_le _ _⟩
  · intro z u f _
    have ne : u ≠ b := fun e => f.1.2.1 (e ▸ br)
    simp [R,single,ne]
  intro u ub z
  exact .inl (by simpa [R,single,ub] using z)

theorem staged (h : Expensive G r B) (p : Packed G B) (a : Hot F B y)
    (yb : G.adj y b) (br : G.adj b r) : ∃ R, Reserve F B R b y := by
  obtain ⟨by',_,⟨x,f,t⟩,_⟩ := info h p a
  let R := fun v => B v - TenCross.toll x y v
  have sub : leBoard (addBoard (TenCross.toll x y) R) B := by
    intro v
    by_cases e : v=x
    · subst v; simp [R,TenCross.toll,addBoard,single,f.ne a.1]; omega
    by_cases i : v=y <;> simp [R,TenCross.toll,addBoard,single,e,i,Ne.symm (f.ne a.1)] <;> omega
  have keep : ∀ u, u ≠ x → u ≠ y → R u = B u := by
    intro u e t; simp [R,TenCross.toll,addBoard,single,e,t]
  refine ⟨R,br,start h br (relay f.edge yb)
    (by rw [TenCross.toll,mass_add,mass_single,mass_single]; decide) sub,?_,?_,fun v => Nat.sub_le _ _⟩
  · intro z u g l
    exact keep u (fun e => l (g.2.symm.trans (by rw [e]; exact f.2)))
      (fun e => TokenFrame.not_outer_of_mid a.1 (e ▸ g.1))
  intro u _ zero
  by_cases e : u=y
  · exact .inr ⟨e,a,e ▸ yb⟩
  by_cases i : u=x
  · subst u; simp [R,TenCross.toll,addBoard,single,e] at zero; omega
  exact .inl (by rwa [keep u i e] at zero)

theorem Reserve.seek (s : Reserve F B R b y) (diam : ∀ u, Within G u) (p : Packed G B)
    (i : Donor F B y v x) :
    ∃ w, G.adj w b ∧ R w = 0 ∧ Way G R x w := by
  have n : x ≠ b := fun e => i.feed.1.2.1 (e ▸ s.gate)
  have wall : Stop G R b 7 := fun W l t _ => s.stop W l t
  have a : 3 ≤ R x := by rw [s.free _ _ i.feed i.other]; exact i.large
  apply route (by decide : 4 ≤ 7) (diam b) n wall a
  intro u xu zero
  rcases s.empty u (fun h => i.feed.1.2.2 ⟨u,xu,h ▸ s.gate⟩) zero with e|t
  · have := p x i.large u xu; omega
  exact t.2.2

theorem Reserve.unique {v' : V} (s : Reserve F B R b y) (h : Expensive G r B)
    (p : Packed G B) (i : Donor F B y v x) (j : Donor F B y v' z)
    (wb : G.adj w b) (e : R w = 0) (l : Way G R x w) (t : Way G R z w) : v=v' := by
  apply Classical.byContradiction; intro no
  have xz : x ≠ z := fun u => no (i.feed.2.symm.trans (by rw [u]; exact j.feed.2))
  have a : 3 ≤ R x := by rw [s.free _ _ i.feed i.other]; exact i.large
  have c : 3 ≤ R z := by rw [s.free _ _ j.feed j.other]; exact j.large
  have reg : ∀ u, G.adj x u → G.adj z u → R u = 1 → 4 ≤ R x := by
    intro u xu zu one
    rw [s.free _ _ i.feed i.other]
    apply Nat.le_of_not_lt; intro low
    have bx := i.large
    have odd : B x % 2 = 1 := by omega
    have nu : u ≠ v := fun eq => first (wall h p i.hot) (by decide)
      (show 2 ≤ rem F B v z by rw [intact i.hot.1 j.feed (Ne.symm no)]; have := j.large; omega) (eq ▸ zu)
    have nf : ¬ Feed F v u := by
      intro f; rw [s.free _ _ f i.other] at one
      exact apart h p i.hot i.feed j.feed (Ne.symm no) j.large odd zu (G.symm xu) one
    have small : B u ≤ 1 := by
      apply Nat.le_of_not_lt; intro big
      exact first (odd_stop h p i.hot i.feed odd) (by decide)
        (show 2 ≤ rem F B v u by rw [off nu nf]; omega) (G.symm xu)
    have := s.sub u
    exact apart h p i.hot i.feed j.feed (Ne.symm no) j.large odd zu (G.symm xu) (by omega)
  obtain ⟨W,u,m,d⟩ := joint xz a c e l t reg
  exact s.stop W u m (move_one (k:=1) wb d)

end AtGate
end TenCross
#print axioms TenCross.AtGate.staged
#print axioms TenCross.AtGate.Reserve.unique
