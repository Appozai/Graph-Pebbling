import SevenSixSplit
import SevenOneTarget

/-! # `CoreSix` is the case of two centres, or of one centre and one extra pair -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Two even sites `e`, `f` serve all donor pairs, and both are needed. -/
structure TwoCentres (G : Graph V) (r : V) (B : Board V) (e f : V) : Prop where
  ne : e ≠ f
  er : e ≠ r
  fr : f ≠ r
  ee : B e % 2 = 0
  ef : B f % 2 = 0
  one : ∃ x, 2 ≤ B x ∧ G.adj x e
  two : ∃ x, 2 ≤ B x ∧ G.adj x f
  only : ∀ x w, 2 ≤ B x → G.adj x w → B w % 2 = 0 → w = e ∨ w = f
  pile : ∀ x, 2 ≤ B x → B x % 2 = 0 → x = e ∨ x = f

/-- All pairs but the single pair of `x0` sit on odd sites next to `e` and next to no other even site. -/
structure OneCentre (G : Graph V) (r : V) (B : Board V) (e x0 : V) : Prop where
  er : e ≠ r
  ee : B e % 2 = 0
  pair : 2 ≤ B x0 ∧ B x0 ≤ 3
  other : ∃ w, w ≠ e ∧ w ≠ r ∧ Serves G B x0 w
  near : ∀ x, x ≠ x0 → 2 ≤ B x → B x % 2 = 1 ∧ G.adj x e
  only : ∀ x w, x ≠ x0 → 2 ≤ B x → G.adj x w → B w % 2 = 0 → w = e

/-- A loss of `CoreSix`, with what is used from it here. -/
structure SixLoss (G : Graph V) (c : Connected G) (r : V) (A B : Board V) : Prop where
  s : Short G r A B (piRooted G c r 1)
  price : piRooted G c r 1 = G.order
  massB : mass G B = G.order + 7
  massA : mass G A + 7 = G.order
  six : pairSum G B = 6
  five : evenCount G B = 5
  one : ∀ v, A v ≤ 1
  spread : ∀ x, ∃ v, 2 ≤ B v ∧ v ≠ x
  off : ∀ x, 2 ≤ B x → ¬ G.adj x r

theorem sixLoss_of_left (c : Connected G) {A B : Board V} (L : Left G c r A B) (six : pairSum G B = 6)
    (none : pairSum G A = 0) (five : evenCount G B = 5) (spread : ∀ x, ∃ v, 2 ≤ B v ∧ v ≠ x)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : SixLoss G c r A B := by
  have pn := L.price
  have tot := L.total
  have ev := evenCount_add_oddCount G B
  have eB := mass_eq_two_pairSum_add_odd G B
  have s := short_of_loss c (by omega) bad (by omega)
  have fail : ¬ Delivers G B r 2 := fun q => bad (solves1 q)
  refine ⟨s,pn,by omega,by omega,six,five,?_,spread,fun x px a => pair_off_root s.up (by omega) fail px a⟩
  intro v
  have : halfFloor A v ≤ pairSum G A := le_total_of_mem (f := halfFloor A) (G.complete v)
  have e : halfFloor A v = A v / 2 := rfl
  omega

theorem halves_two {B : Board V} (six : pairSum G B = 6) (x x' : V) (h : B x / 2 = 1) (h' : B x' / 2 = 1) :
    ∃ y, y ≠ x ∧ y ≠ x' ∧ 1 ≤ B y / 2 := by
  apply Classical.byContradiction
  intro no
  have le : mass G (halfFloor B) ≤ mass G (addBoard (single x 1) (single x' 1)) := total_le_total (fun v _ => by
    unfold halfFloor addBoard single
    by_cases e : v = x
    · subst e; rw [if_pos rfl]; omega
    by_cases e' : v = x'
    · subst e'; rw [if_pos rfl]; omega
    have : ¬ 1 ≤ B v / 2 := fun q => no ⟨v,e,e',q⟩
    omega)
  rw [mass_add,mass_single,mass_single] at le
  have : mass G (halfFloor B) = pairSum G B := rfl
  omega

/-- **The split.** A six-pair loss has two centres, or one centre and one extra pair. -/
theorem SixLoss.split {c : Connected G} {A B : Board V} (L : SixLoss G c r A B) (d : Within G r)
    (hk : IsKConnected G 2) : (∃ e f, TwoCentres G r B e f) ∨ (∃ e x0, OneCentre G r B e x0) := by
  have fail : ¬ Delivers G B r 2 := fun q => L.s.bad (solves1 q)
  have ev := evenCount_add_oddCount G B
  have eB := mass_eq_two_pairSum_add_odd G B
  have pn := L.price; have mB := L.massB; have mA := L.massA; have six := L.six; have five := L.five
  have br := L.s.br
  have need : ∀ x, 2 ≤ B x → ∃ y, G.adj x y ∧ B y % 2 = 0 := fun x px =>
    fill_needed L.s.up L.s.bad L.s.size px
  have noR : ∀ x, ¬ Serves G B x r := by
    intro x h
    rcases h.2.2 with e | a
    · have := h.1; rw [e,br] at this; omega
    · exact L.off x h.1 a
  have pos : ∀ x w, Serves G B x w → 1 ≤ B x / 2 := fun x w h => by have := h.1; omega
  have self : ∀ x, 2 ≤ B x → B x % 2 = 0 → Serves G B x x := fun x px e => ⟨px,e,Or.inl rfl⟩
  have star : ¬ ∃ e, ∀ x w, Serves G B x w → w = e := by
    rintro ⟨e,h⟩
    have near : ∀ x, 2 ≤ B x → G.adj x e := fun x px => by
      obtain ⟨y,a,ey⟩ := need x px
      rw [← h x y ⟨px,ey,Or.inr a⟩]; exact a
    obtain ⟨x,px,_⟩ := L.spread r
    obtain ⟨x',px',n⟩ := L.spread x
    have e0 : B e = 0 := by
      apply Classical.byContradiction
      intro nz
      obtain ⟨y,a,ey⟩ := need x px
      have ee : B e % 2 = 0 := by rw [← h x y ⟨px,ey,Or.inr a⟩]; exact ey
      exact G.irrefl e (near e (by omega))
    have t : Star G r B e := ⟨fun q => L.off x px (q ▸ near x px),e0,near,
      fun x w px a ew => h x w ⟨px,ew,Or.inr a⟩⟩
    exact n (t.single L.s L.one (by omega) px px')
  have two : ∀ x, ∃ x', x' ≠ x ∧ 1 ≤ B x' / 2 := fun x => by
    obtain ⟨v,pv,n⟩ := L.spread x; exact ⟨v,n,by omega⟩
  rcases serve_split (N:=Serves G B) (b:=fun x => B x / 2) r
      (fun x1 x2 x3 w1 w2 w3 a1 a2 a3 n12 n13 n23 m12 m13 m23 m =>
        no_three c d hk fail (by omega) (by omega) a1 a2 a3 n12 n13 n23
          (fun e => by have := m12 e; omega) (fun e => by have := m13 e; omega)
          (fun e => by have := m23 e; omega) (fun e e' => by have := m e e'; omega))
      (fun x h => by obtain ⟨y,a,ey⟩ := need x (by omega); exact ⟨y,by omega,ey,Or.inr a⟩)
      pos two (fun x x' h h' => halves_two six x x' h h') star with
    ⟨e,f,ne,⟨x,hx⟩,⟨x',hx'⟩,all⟩ | ⟨e,x0,b0,⟨x,xn,hx⟩,⟨w,wn,hw⟩,all⟩
  · left
    have only : ∀ x w, 2 ≤ B x → G.adj x w → B w % 2 = 0 → w = e ∨ w = f :=
      fun x w px a ew => all x w ⟨px,ew,Or.inr a⟩
    have near : ∀ {x w u}, Serves G B x w → (w = e ∧ u = f ∨ w = f ∧ u = e) → ∃ x, 2 ≤ B x ∧ G.adj x w := by
      intro x w u h wu
      rcases h.2.2 with i | a
      · -- an even pile `w`; if nothing is next to it, everything else is a star at `u`
        apply Classical.byContradiction
        intro no
        have pw : 2 ≤ B w := by rw [← i]; exact h.1
        have toU : ∀ y, 2 ≤ B y → G.adj y u := by
          intro y py
          obtain ⟨z,a,ez⟩ := need y py
          have zw : z ≠ w := fun q => no ⟨y,py,q ▸ a⟩
          have : z = u := by
            rcases only y z py a ez with q | q <;> rcases wu with ⟨s,t⟩ | ⟨s,t⟩
            · exact absurd (q.trans s.symm) zw
            · exact q.trans t.symm
            · exact q.trans t.symm
            · exact absurd (q.trans s.symm) zw
          rw [← this]; exact a
        have u0 : B u = 0 := by
          apply Classical.byContradiction
          intro nz
          have eu : B u % 2 = 0 := by
            obtain ⟨z,a,ez⟩ := need w pw
            rcases wu with ⟨s,t⟩ | ⟨s,t⟩
            · rw [t]; exact hx'.2.1
            · rw [t]; exact hx.2.1
          exact G.irrefl u (toU u (by omega))
        have t : Star G r B u := by
          refine ⟨fun q => L.off w pw (q ▸ toU w pw),u0,toU,fun y z py a ez => ?_⟩
          have zw : z ≠ w := fun q => no ⟨y,py,q ▸ a⟩
          rcases only y z py a ez with q | q <;> rcases wu with ⟨s,t⟩ | ⟨s,t⟩
          · exact absurd (q.trans s.symm) zw
          · exact q.trans t.symm
          · exact q.trans t.symm
          · exact absurd (q.trans s.symm) zw
        obtain ⟨x',px',n⟩ := L.spread w
        exact n (t.single L.s L.one (by omega) pw px')
      · exact ⟨x,h.1,a⟩
    exact ⟨e,f,ne,fun q => noR x (q ▸ hx),fun q => noR x' (q ▸ hx'),hx.2.1,hx'.2.1,
      near hx (Or.inl ⟨rfl,rfl⟩),near hx' (Or.inr ⟨rfl,rfl⟩),only,fun y py ey => all y y (self y py ey)⟩
  · right
    have adjE : ∀ y, y ≠ x0 → 2 ≤ B y → G.adj y e := fun y n py => by
      obtain ⟨z,a,ez⟩ := need y py
      rw [← all y z n ⟨py,ez,Or.inr a⟩]; exact a
    refine ⟨e,x0,fun q => noR x (q ▸ hx),hx.2.1,by omega,⟨w,wn,fun q => noR x0 (q ▸ hw),hw⟩,?_,
      fun y z n py a ez => all y z n ⟨py,ez,Or.inr a⟩⟩
    intro y n py
    refine ⟨?_,adjE y n py⟩
    apply Classical.byContradiction
    intro ev
    have := all y y n (self y py (by omega))
    have a := adjE y n py
    rw [← this] at a
    exact G.irrefl y a

/-- Intermediate reduction of `CoreSix`. -/
def CoreCentres : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → ∀ A B : Board V, SixLoss G c r A B →
      ((∃ e f, TwoCentres G r B e f) ∨ (∃ e x0, OneCentre G r B e x0)) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem coreSix_of_centres (h : CoreCentres) : CoreSix := by
  intro V _ G c r d k below A B L six none five spread far sat
  have l := sixLoss_of_left c L six none five spread sat.1
  exact h V G c r d k below A B l (l.split d k) far sat

theorem coreCentres_of_six (h : CoreSix) : CoreCentres := by
  intro V _ G c r d k below A B l _ far sat
  have none : pairSum G A = 0 := total_zero_of_all_zero (fun v _ => by have := l.one v; omega)
  have six := l.six
  have mA := l.massA; have mB := l.massB
  refine h V G c r d k below A B ⟨l.price,by omega,Or.inr ⟨six,none,l.five⟩,fun q => by omega,?_⟩
    six none l.five l.spread far sat
  intro _ x _ uniq
  obtain ⟨v,pv,n⟩ := l.spread x
  exact absurd (uniq v pv) n

/-- **`CoreSix` is exactly the case of two centres, or one centre and one extra pair.** -/
theorem coreSix_iff_centres : CoreSix ↔ CoreCentres := ⟨coreCentres_of_six,coreSix_of_centres⟩
end Seven
#print axioms Seven.SixLoss.split
#print axioms Seven.coreSix_iff_centres
