import NeighbourBypass
import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Charge
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {r x u y t : V}

noncomputable def nbr (G : Graph V) (x : V) : Board V := fun z => if G.adj x z then 1 else 0
noncomputable def deg (G : Graph V) (x : V) := mass G (nbr G x)
def Regular (G : Graph V) := ∀ x y, deg G x=deg G y

theorem lone (p : Full G B r) (a : B x=3) (e : Common G r x u) {v : V} (b : G.adj x v)
    (n : v ≠ u) : v ≠ r ∧ ¬G.adj r v := by
  have z : 2 ≤ B x := by omega
  exact ⟨by rintro rfl;exact (far p.loss z).2 b,fun h => narrow p z ⟨v,u,n,⟨h,b⟩,e⟩⟩

theorem alternative_hole (p : Full G B r) (a : B x=3) (e : Common G r x u)
    {v : V} (b : G.adj x v) (n : v ≠ u) (off : ¬G.adj u v) : B v=0 := by
  obtain ⟨q,h⟩ := lone p a e b n
  obtain ⟨j,l,g⟩ := p.diameter r v (Ne.symm q) h
  have k : j ≠ u := by rintro rfl;exact off (G.symm g)
  exact wide_empty p a b ⟨j,⟨l,g⟩,fun m =>
    narrow p (x:=x) (by omega) ⟨j,u,k,⟨l,m⟩,e⟩⟩

theorem first_degree (p : Full G B r) (a : B x=3) (e : Common G r x u)
    (none : ¬ ∃ y, G.adj x y ∧ y ≠ u ∧ ¬G.adj u y) : deg G x < deg G u := by
  have f := far p.loss (x:=x) (by omega)
  have le : leBoard (addBoard (addBoard (nbr G x) (single r 1)) (single x 1))
      (addBoard (nbr G u) (single u 1)) := by
    intro z
    by_cases q : z=r
    · subst z; simp [addBoard,nbr,single,f.2,Ne.symm f.1,G.symm e.1]
    by_cases t : z=x
    · subst z;simp [addBoard,nbr,single,q,G.irrefl,G.symm e.2]
    by_cases k : z=u
    · subst z;simp [addBoard,nbr,single,q,t];split <;> omega
    have h : G.adj x z → G.adj u z := fun b =>
      Classical.byContradiction (fun g => none ⟨z,b,k,g⟩)
    by_cases g : G.adj x z
    · simp [addBoard,nbr,single,q,t,g,h g]
    simp [addBoard,nbr,single,q,t,g]
  have := mass_mono G le
  simp only [mass_add,mass_single] at this
  unfold deg;omega

theorem second_degree (p : Full G B r) (a : B x=3) (e : Common G r x u)
    (b : G.adj x y) (n : y ≠ u) (off : ¬G.adj u y) :
    deg G x + deg G r < deg G u + deg G y := by
  have g := alternative_hole p a e b n off
  obtain ⟨yr,h⟩ := lone p a e b n
  obtain ⟨t,k,tx,_,l⟩ := outlying p a g yr h
  have f := far p.loss (x:=x) (by omega)
  have v := far p.loss (x:=t) (by omega)
  have w := no_edge p.diameter p.loss a (y:=t) (by omega)
  have tx' : ¬G.adj x t := fun q => w (G.symm q)
  have le : leBoard (addBoard (addBoard (addBoard (addBoard (nbr G x) (nbr G r))
      (single x 2)) (single r 1)) (single t 1))
      (addBoard (addBoard (addBoard (nbr G u) (nbr G y)) (single u 2)) (single y 1)) := by
    intro z
    by_cases z1 : z=x
    · subst z
      simp [addBoard,nbr,single,G.irrefl,G.symm b,G.symm e.2,f.1,Ne.symm tx,
        show ¬G.adj r x from fun q => f.2 (G.symm q)]; omega
    by_cases z2 : z=r
    · subst z
      simp [addBoard,nbr,single,z1,Ne.symm v.1,G.irrefl,f.2,G.symm e.1]; omega
    by_cases z3 : z=t
    · subst z
      simp [addBoard,nbr,single,z1,z2,tx',G.symm l,show ¬G.adj r t from fun q => v.2 (G.symm q)]; omega
    simp only [addBoard,single,z1,z2,z3,↓reduceIte,Nat.add_zero]
    by_cases z4 : z=u
    · subst z;simp [nbr,e.1,e.2];omega
    by_cases z5 : z=y
    · subst z;simp [nbr,h,b]
    by_cases z6 : G.adj x z
    · have u1 := lone p a e z6 z4
      have adj : G.adj u z := by
        apply Classical.byContradiction; intro no
        exact z5 (just_one p (alternative_hole p a e z6 z4 no) g u1.1 yr u1.2 h)
      simp [nbr,z6,u1.2,adj]; omega
    by_cases z7 : G.adj r z
    · have alt : G.adj u z ∨ G.adj y z := by
        by_cases d : G.adj u z
        · exact .inl d
        obtain ⟨j,s,c⟩ := p.diameter x z (Ne.symm z1) z6
        have j1 : j ≠ u := by rintro rfl;exact d (G.symm c)
        obtain ⟨j2,j3⟩ := lone p a e s j1
        have z0 : B j=0 := wide_empty p a s ⟨z,⟨z7,G.symm c⟩,z6⟩
        have eq := just_one p z0 g j2 yr j3 h
        subst j; exact .inr (G.symm c)
      rcases alt with e1|e1 <;> simp [nbr,z6,z7,e1] <;> omega
    simp [nbr,z6,z7]
  have := mass_mono G le
  simp only [mass_add,mass_single] at this
  unfold deg;omega

theorem regular_win (d : Dia G) (reg : Regular G) : HasUpperPrice G G.order := by
  intro r B m;apply Classical.byContradiction;intro bad
  have p : Full G B r := ⟨d,bad,m⟩
  obtain ⟨x,a⟩ := exists_three p
  have f := far p.loss (x:=x) (by omega)
  obtain ⟨u,j,i⟩ := d x r f.1 f.2
  have e : Common G r x u := ⟨i,j⟩
  by_cases q : ∃ y, G.adj x y ∧ y ≠ u ∧ ¬G.adj u y
  · obtain ⟨y,b,n,off⟩ := q
    have := second_degree p a e b n off
    have := reg x u;have := reg r y;omega
  have := first_degree p a e q;have := reg x u;omega

theorem iso_degree (e : GraphIso G G) (x : V) : deg G (e.toFun x) = deg G x := by
  have f : nbr G (e.toFun x) = e.mapBoard (nbr G x) := by
    funext v
    have q : G.adj (e.toFun x) v ↔ G.adj x (e.invFun v) := by
      constructor
      · intro h;have := e.inv_adj h;rwa [e.left_inv] at this
      intro h;have := e.map_adj h;rwa [e.right_inv] at this
    change (if G.adj (e.toFun x) v then 1 else 0) = if G.adj x (e.invFun v) then 1 else 0
    simp [q]
  unfold deg;rw [f,e.mapBoard_mass]

theorem regular_price (d : Dia G) (reg : Regular G) (c : Connected G) (r : V) :
    piRooted G c r 1 = G.order ∧ piK G c 1 = G.order := by
  have := piRooted_ge_order G c r
  have := piRooted_le_piK G c r 1
  have := piK_le_of_upper G c 1 (regular_win d reg)
  omega

theorem transitive_price (d : Dia G) (r : V) (tr : ∀ x, ∃ e : GraphIso G G, e.toFun x=r)
    (c : Connected G) :
    piRooted G c r 1 = G.order ∧ piK G c 1 = G.order := by
  have same (x : V) : deg G x=deg G r := by
    obtain ⟨e,t⟩ := tr x
    have f := iso_degree e x;rw [t] at f;exact f.symm
  exact regular_price d (fun x y => (same x).trans (same y).symm) c r
end Prepub.Charge
