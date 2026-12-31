import PeakRelay
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenPeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross TenBridge
variable {m a k n : Nat} {A C : V → Prop}

variable {b i j l t s : V}


-- If the common relay is forced, then every nongate neighbor of the
-- selected middle is in the closed neighborhood of its spent feeder.
theorem nearby (h : High G r B) (p : Packed G B) (full : Full G r B)
    (diam : ∀ v, Within G v) (a : Hot F B y) (d : Donor F B y i x)
    (k : Lost F B y l) (xl : ¬ G.adj x l)
    (vy : G.adj v y) (vr : ¬ G.adj v r) : N G l v := by
  apply Classical.byContradiction; intro far
  have s := AtGate.wall h.exp p a
  have b := d.free a
  have nv : v ≠ r := fun e => a.1.2.1 (e ▸ G.symm vy)
  have vp := still a (full v nv vr) (diff vy) (fun f => far (.inl (lost_one h.exp p a f k)))
  have xv : x ≠ v := fun q => first s (by decide) (by omega : 2 ≤ rem F B y x) (q ▸ vy)
  have nox : ¬ G.adj x v := fun e =>
    no_way s (by decide) b (d.out a) (.inr ⟨v,e,vy,vp⟩)
  let R := leftOver (rem F B y) (single v 1)
  have l1 : leBoard (single v 1) (rem F B y) := by
    intro t; by_cases e : t=v <;> simp [single,e,vp]
  have eq : addBoard (single v 1) R = rem F B y := split_eq l1
  have join {W : Board V} (le : leBoard W R) :
      leBoard (addBoard (single v 1) W) (rem F B y) := by
    rw [←eq]
    exact fun t => Nat.add_le_add_left (le t) _
  have wall : Stop G R v 4 := by
    intro W l m _ win
    apply AtGate.short_four h.exp p a (join l) (by rw [mass_add,mass_single]; omega)
    exact move_one (k:=1) vy (delivers_plus (i:=1) (j:=1) (lone v 1) win)
  have bx : 3 ≤ R x := by simp [R,leftOver,single,xv,b]
  have nx (t : V) (xt : G.adj x t) : 1 ≤ R t := by
    have nt : t ≠ y := fun e => first s (by decide) (by omega : 2 ≤ rem F B y x) (e ▸ xt)
    have tv : t ≠ v := fun e => nox (e ▸ xt)
    have pos := still a (p x d.large t xt) nt (fun f => xl ((lost_one h.exp p a f k) ▸ xt))
    simpa [R,leftOver,single,tv] using pos
  obtain ⟨w,wv,zero,q⟩ := route (by decide : 4 ≤ 4) (diam v) xv wall bx
    (fun t e f => by have := nx t e; omega)
  have empty : rem F B y w = 0 := by simpa [R,leftOver,single,diff wv] using zero
  obtain ⟨W,le,m,hit,_⟩ := q.play bx (by intro e; subst w; omega)
  have sub : leBoard W (rem F B y) := fun t => Nat.le_trans (le t) (Nat.sub_le _ _)
  have ny : w ≠ y := fun e => AtGate.short_four h.exp p a sub (by omega) (e ▸ hit)
  have nr : w ≠ r := fun e => vr (e ▸ G.symm wv)
  have gate : G.adj w r := by
    apply Classical.byContradiction; intro ng
    have lost : Lost F B y w := Classical.byContradiction fun n => by
      have := still a (full w nr ng) ny n; omega
    exact far (.inr ((lost_one h.exp p a lost k) ▸ wv))
  obtain ⟨c,E,t,f⟩ := AtGate.shot_win h.exp p a
  have two : Delivers G (shot F B y) y 2 := ⟨E,t,by omega⟩
  have other := move_one (k:=1) (G.symm wv)
    (delivers_plus (i:=1) (j:=1) (move_one (k:=1) (G.symm vy) two) (lone v 1))
  have ok : leBoard (addBoard (addBoard (shot F B y) (single v 1)) W) B := by
    intro u
    have := join le u; have := shot_le F B y u
    unfold rem at *; unfold addBoard at *; omega
  have := h _ ok (near_two gate (delivers_plus (i:=1) (j:=1) other hit))
  rw [mass_add,mass_add,mass_single] at this; omega

def Close (G : Graph V) (y l : V) :=
  y ≠ l ∧ ∃ b, ∀ v, N G y v → v ≠ b → N G l v

theorem close_at (h : High G r B) (p : Packed G B) (full : Full G r B)
    (diam : ∀ v, Within G v) (a : Hot F B y) (d : Donor F B y i x)
    (k : Lost F B y l) (pin : Pin G l x z u)
    (one : ∀ b, G.adj y b → G.adj b r → b = F.z y) : Close G y l := by
  have xl : ¬ G.adj x l := fun e => (diff pin.xx) (pin.left x (.inl rfl) (.inr e)).symm
  refine ⟨Ne.symm (diff k.1.edge),F.z y,?_⟩
  rintro v (e|e) n
  · subst v; exact .inr k.1.edge
  exact nearby h p full diam a d k xl (G.symm e) (fun g => n (one v e g))

theorem close_map (e : GraphIso G G) (h : Close G y l) :
    Close G (e.toFun y) (e.toFun l) := by
  obtain ⟨ne,b,f⟩ := h
  refine ⟨fun a => ne (by have := congrArg e.invFun a; simpa only [e.left_inv] using this),e.toFun b,?_⟩
  intro v a nv
  have j : e.invFun v ≠ b := by
    intro eq; apply nv; rw [←eq,e.right_inv]
  have k : N G y (e.invFun v) := by
    rcases a with eq|edge
    · subst v; exact .inl (e.left_inv y)
    have := e.inv_adj edge
    rw [e.left_inv] at this
    exact .inr this
  rcases f _ k j with eq|edge
  · exact .inl (by rw [←eq,e.right_inv])
  exact .inr (by have := e.map_adj edge; rwa [e.right_inv] at this)

theorem close_everywhere (tr : TransitiveAt G r) (h : Close G y l) (u : V) :
    ∃ t, Close G u t := by
  obtain ⟨e,f⟩ := tr y
  obtain ⟨d,g⟩ := tr u
  have s := close_map e h
  rw [f,← g] at s
  have q := close_map d.symm s
  change Close G (d.invFun (d.toFun u)) _ at q
  rw [d.left_inv] at q
  exact ⟨_,q⟩

end TenPeak
#print axioms TenPeak.nearby
#print axioms TenPeak.close_everywhere
