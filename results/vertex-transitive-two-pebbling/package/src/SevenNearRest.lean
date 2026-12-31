import SevenTriEnd
import SevenFarTwoClosed

/-! # What `three_three` leaves of `NearLeft`
    `ThreeSplit`: three donor units next to `e` and three others next to `f`, on separate odd sites. `NearRest` is `NearLeft` with this excluded for two different
    doors. `nearLeft_iff_rest`: nothing else is lost. `goal_iff_rest`: `Goal` is `NearRest` and `ManyTight`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B D : Board V}


/-- Three units next to each centre, on separate odd sites. -/
def ThreeSplit (G : Graph V) (B : Board V) (e f : V) : Prop :=
  ∃ τ η : V → Nat, (∀ v, 2 * τ v + 2 * η v ≤ B v) ∧ (∀ v, τ v ≠ 0 → G.adj v e ∧ B v % 2 = 1) ∧ (∀ v, η v ≠ 0 → G.adj v f ∧ B v % 2 = 1) ∧
    total G.verts τ = 3 ∧ total G.verts η = 3 ∧ ∀ v, τ v = 0 ∨ η v = 0

/-- Five even sites, five names: every other site is odd. -/
theorem near_odd (five : evenCount G B = 5) {e f w w' : V} (br : B r % 2 = 0) (be : B e % 2 = 0) (bf : B f % 2 = 0) (bw : B w % 2 = 0) (bw' : B w' % 2 = 0)
    (er : e ≠ r) (fr : f ≠ r) (wr : w ≠ r) (wr' : w' ≠ r) (ef : e ≠ f) (ew : e ≠ w) (ew' : e ≠ w') (fw : f ≠ w) (fw' : f ≠ w') (ww : w ≠ w') :
    ∀ v, Op r [e,f,w,w'] v → B v % 2 = 1 := fun v h => Classical.byContradiction fun no => by
  have hv := h.2
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hv
  have ev : B v % 2 = 0 := by omega
  have s : sites G (fun v => B v % 2 = 0) = 5 := by
    rw [← five]; unfold sites evenCount; exact total_congr fun v _ => by split <;> rfl
  have a1 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) br
  have a2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0 ∧ v ≠ r) (a:=e) ⟨be,er⟩
  have a3 := sites_drop (G:=G) (p:=fun v => (B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=f) ⟨⟨bf,fr⟩,ef.symm⟩
  have a4 := sites_drop (G:=G) (p:=fun v => ((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) (a:=w) ⟨⟨⟨bw,wr⟩,ew.symm⟩,fw.symm⟩
  have a5 := sites_drop (G:=G) (p:=fun v => (((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) (a:=w') ⟨⟨⟨⟨bw',wr'⟩,ew'.symm⟩,fw'.symm⟩,ww.symm⟩
  have a6 := sites_drop (G:=G) (p:=fun v => ((((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) ∧ v ≠ w') (a:=v) ⟨⟨⟨⟨⟨ev,h.1⟩,hv.1⟩,hv.2.1⟩,hv.2.2.1⟩,hv.2.2.2⟩
  omega

/-- **A loss with two near centres and two doors has no 3-3 split.** -/
theorem SixLoss.no_three_split {c : Connected G} (L : SixLoss G c r A B) (k : IsKConnected G 2) {e f w w' : V} (C : TwoCentres G r B e f)
    (er : ¬ G.adj e r) (fr : ¬ G.adj f r) (ew : G.adj e w) (wr : G.adj w r) (bw : B w = 0) (fw' : G.adj f w') (wr' : G.adj w' r) (bw' : B w' = 0) (ww : w ≠ w') :
    ¬ ThreeSplit G B e f := fun ⟨τ,η,units,te,yf,tt,ty,priv⟩ => by
  have ew0 : e ≠ w := adj_ne ew
  have fw0 : f ≠ w' := adj_ne fw'
  have ew1 : e ≠ w' := fun q => er (q ▸ wr')
  have fw1 : f ≠ w := fun q => fr (q ▸ wr)
  have odd := near_odd L.five (by rw [L.s.br]) C.ee C.ef (by rw [bw]) (by rw [bw']) C.er C.fr (adj_ne wr) (adj_ne wr') C.ne ew0 ew1 fw1 fw0 ww
  have op : ∀ v, B v % 2 = 1 → Op r [e,f,w,w'] v := fun v h => by
    have b := L.s.br; have := C.ee; have := C.ef
    refine ⟨fun q => by rw [q,b] at h; omega,fun q => ?_⟩
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at q
    rcases q with q | q | q | q <;> subst q <;> omega
  exact Tri.three_three (G:=G) (r:=r) (A:=A) (B:=B) (e:=e) (f:=f) (w:=w) (w':=w') (τ:=τ) (η:=η)
    ⟨k,L.price ▸ L.s.up,L.s.bad,C.er,C.fr,adj_ne wr,adj_ne wr',C.ne,ew0,ew1,fw1,fw0,ww,ew,wr,fw',wr',odd,units,
      fun v h => ⟨(te v h).1,op v (te v h).2⟩,fun v h => ⟨(yf v h).1,op v (yf v h).2⟩,tt,ty,priv⟩

/-- Intermediate branch predicate: `NearLeft` without the 3-3 split at two different doors. -/
def NearRest : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * piRooted G c r 1 → FewWin G c r A B → SixLoss G c r A B →
      ∀ e f w w', TwoCentres G r B e f → Close G r e → Close G r f → Heavy G B e → Heavy G B f → ¬ G.adj e r → ¬ G.adj f r →
        G.adj e w → G.adj w r → B w = 0 → G.adj f w' → G.adj w' r → B w' = 0 →
        ¬ (A w = 1 ∧ A w' = 1) → (w = w' → B e = 0 ∧ B f = 0 ∧ A w = 0) →
        (w ≠ w' → ∀ x q, 2 ≤ B x → B x % 2 = 1 → x ≠ q → (A w = 1 ∨ 4 ≤ remWeight G A B e w x) →
          (A w' = 1 ∨ 4 ≤ remWeight G A B f w' x) →
          (∀ v, B v % 2 = 1 → A v = 0 → (G.adj v r ∨ G.adj v w ∨ G.adj v w') → v = q) →
          ¬ (¬ G.adj q r ∨ ¬ ∃ u, (B u % 2 = 1 ∧ u ≠ q) ∧ (u = x ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ q) u x) ∧ G.adj u q)) →
        (w ≠ w' → ¬ ThreeSplit G B e f) →
        ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem nearLeft_iff_rest : NearLeft ↔ NearRest :=
  ⟨fun h V _ G c r d k below A B m few L e f w w' C ce cf he hf er fr ew wr bw fw' wr' bw' a b g _ =>
      h V G c r d k below A B m few L e f w w' C ce cf he hf er fr ew wr bw fw' wr' bw' a b g,
    fun h V _ G c r d k below A B m few L e f w w' C ce cf he hf er fr ew wr bw fw' wr' bw' a b g =>
      h V G c r d k below A B m few L e f w w' C ce cf he hf er fr ew wr bw fw' wr' bw' a b g fun ww =>
        L.no_three_split k C er fr ew wr bw fw' wr' bw' ww⟩

theorem goal_iff_rest : Goal ↔ NearRest ∧ ManyTight := by
  rw [← nearLeft_iff_rest]; exact goal_iff_two
end Seven
#print axioms Seven.SixLoss.no_three_split
#print axioms Seven.goal_iff_rest
