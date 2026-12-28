import SevenSharedTail
import SevenSharedThree

/-! # `NearLeft` is closed
    `fifth_site`: with one door there is a fifth even site. `SixLoss.no_shared_door`: a loss with six pairs and two near centres has no shared door either.
    `nearRest_holds`, `nearLeft_holds`: the two open statements about near centres hold. `goal_iff_tight`: `Goal` is `ManyTight`. -/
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

theorem fifth_site (five : evenCount G B = 5) {e f w : V} (br : B r % 2 = 0) (be : B e % 2 = 0) (bf : B f % 2 = 0) (bw : B w % 2 = 0)
    (er : e ≠ r) (fr : f ≠ r) (wr : w ≠ r) (ef : e ≠ f) (ew : e ≠ w) (fw : f ≠ w) : ∃ u, B u % 2 = 0 ∧ u ≠ r ∧ u ≠ e ∧ u ≠ f ∧ u ≠ w := by
  apply Classical.byContradiction; intro no
  have s : sites G (fun v => B v % 2 = 0) = 5 := by
    rw [← five]; unfold sites evenCount; exact total_congr fun v _ => by split <;> rfl
  have a1 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) br
  have a2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0 ∧ v ≠ r) (a:=e) ⟨be,er⟩
  have a3 := sites_drop (G:=G) (p:=fun v => (B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=f) ⟨⟨bf,fr⟩,ef.symm⟩
  have a4 := sites_drop (G:=G) (p:=fun v => ((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) (a:=w) ⟨⟨⟨bw,wr⟩,ew.symm⟩,fw.symm⟩
  have a5 : sites G (fun v => (((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) = 0 := by
    classical
    unfold sites
    exact total_zero_of_all_zero fun v _ => if_neg fun h => no ⟨v,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
  omega

open Classical in
/-- **A loss with six pairs and two near centres has no shared door.** -/
theorem SixLoss.no_shared_door {c : Connected G} (L : SixLoss G c r A B) {e f w : V} (C : TwoCentres G r B e f) (he : Heavy G B e) (hf : Heavy G B f)
    (er : ¬ G.adj e r) (fr : ¬ G.adj f r) (ew : G.adj e w) (fw : G.adj f w) (wr : G.adj w r) (be : B e = 0) (bf : B f = 0) (bw : B w = 0) (aw : A w = 0) : False := by
  have ne1 := adj_ne ew; have ne2 := adj_ne fw; have wr' := adj_ne wr
  obtain ⟨u,bu,ur,ue,uf,uw⟩ := fifth_site (G:=G) L.five (by rw [L.s.br]) C.ee C.ef (by rw [bw]) C.er C.fr wr' C.ne ne1 ne2
  have N : Nm r e f w u := ⟨C.er,C.fr,wr',ur,C.ne,ne1,ue.symm,ne2,uf.symm,uw.symm⟩
  have N' : Nm r f e w u := ⟨C.fr,C.er,wr',ur,C.ne.symm,ne2,uf.symm,ne1,ue.symm,uw.symm⟩
  have odd := near_odd L.five (by rw [L.s.br]) C.ee C.ef (by rw [bw]) bu N.er N.fr N.wr N.zr N.ef N.ew N.ez N.fw N.fz N.wz
  have six : total G.verts (fun v => B v / 2) = 6 := L.six
  have site : ∀ v, B v / 2 ≠ 0 → (Op r [e,f,w,u] v ∧ ¬ G.adj v w ∧ ¬ G.adj v u ∧ ¬ G.adj v r) ∧ (G.adj v e ∨ G.adj v f) := fun v h => by
    have two : 2 ≤ B v := by omega
    have ve : v ≠ e := fun q => by rw [q,be] at h; omega
    have vf : v ≠ f := fun q => by rw [q,bf] at h; omega
    have vu : v ≠ u := fun q => (C.pile v two (q ▸ bu)).elim ve vf
    refine ⟨⟨Nm.iff.2 ⟨fun q => ?_,ve,vf,fun q => ?_,vu⟩,fun q => ?_,fun q => ?_,L.off v two⟩,((sixLoss_pair_near_centre L C two).resolve_left ve).resolve_left vf⟩
    · rw [q,L.s.br] at h; omega
    · rw [q,bw] at h; omega
    · exact (C.only v w two q (by rw [bw])).elim (fun k => ne1 k.symm) fun k => ne2 k.symm
    · exact (C.only v u two q bu).elim ue uf
  have zero : sites G (fun v => A v = 0 ∧ v ≠ r) ≤ 6 := Nat.le_of_eq (near_hole_eq L).2
  obtain ⟨τ,σ,sum,te,sf,cases'⟩ := split_units (G:=G) (u:=fun v => B v / 2) (P:=fun v => G.adj v e) (Q:=fun v => G.adj v f)
    (fun v h => (site v h).2) six (he.units (by omega)) (hf.units (by omega))
  have away : ∀ x, τ x + σ x ≠ 0 → Op r [e,f,w,u] x ∧ ¬ G.adj x w ∧ ¬ G.adj x u ∧ ¬ G.adj x r := fun x h => (site x (by rw [← sum x]; exact h)).1
  have bad : Bq G r A e f w u 0 0 0 0 0 (fun v => τ v + σ v) (fun _ => False) := St.into L.s.bad (fun v o => by
      have h1 := sum v; have h2 := odd v o; exact ⟨by omega,fun _ => by omega⟩) fun v o => by
    have : ct e f w u 0 0 0 0 0 v = 0 := by unfold ct; repeat (first | rfl | split)
    rw [this]; exact Nat.zero_le _
  have spread : ∀ x, ∃ v, τ v + σ v ≠ 0 ∧ v ≠ x := fun x => by
    obtain ⟨v,h,vx⟩ := L.spread x
    exact ⟨v,by have := sum v; omega,vx⟩
  have up := L.price ▸ L.s.up
  rcases cases' with ⟨tt,ts⟩ | ⟨tt,ts⟩ | ⟨tt,ts,priv⟩
  · exact DoorFour.false (G:=G) (r:=r) (A:=A) (e:=e) (f:=f) (w:=w) (u:=u) (τ:=τ) (σ:=σ) ⟨N,up,ew,fw,wr,away,L.s.ar,aw,zero,bad,te,sf,tt,ts,spread⟩
  · refine DoorFour.false (G:=G) (r:=r) (A:=A) (e:=f) (f:=e) (w:=w) (u:=u) (τ:=σ) (σ:=τ) ⟨N',up,fw,ew,wr,fun x h => ?_,L.s.ar,aw,zero,?_,sf,te,ts,tt,fun x => ?_⟩
    · have := away x (by omega); exact ⟨op_swap.2 this.1,this.2⟩
    · refine St.into bad (fun v o => ?_) (fun v o => ?_)
      · rw [St.on (op_swap.1 o) id]; exact ⟨by omega,fun _ => by omega⟩
      · have : ct f e w u 0 0 0 0 0 v = 0 := by unfold ct; repeat (first | rfl | split)
        rw [this]; exact Nat.zero_le _
    · obtain ⟨v,h,vx⟩ := spread x; exact ⟨v,by omega,vx⟩
  · exact DoorThree.false (G:=G) (r:=r) (A:=A) (e:=e) (f:=f) (w:=w) (u:=u) (τ:=τ) (σ:=σ) ⟨N,up,ew,fw,wr,away,L.s.ar,aw,zero,bad,te,sf,tt,ts,priv⟩

/-- **`NearRest` holds.** -/
theorem nearRest_holds : NearRest := fun V _ G c r d k below A B m few L e f w w' C ce cf he hf er fr ew wr bw fw' wr' bw' _ same _ _ _ => by
  have ww : w = w' := L.two_doors k C ce cf he hf er fr ew wr bw fw' wr' bw'
  obtain ⟨be,bf,aw⟩ := same ww
  exact L.no_shared_door C he hf er fr ew (ww ▸ fw') wr be bf bw aw

/-- **`NearLeft` holds.** -/
theorem nearLeft_holds : NearLeft := nearLeft_iff_rest.2 nearRest_holds

/-- **Intermediate reduction of the goal.** -/
theorem goal_iff_tight : Goal ↔ ManyTight := goal_iff_rest.trans ⟨fun h => h.2,fun h => ⟨nearRest_holds,h⟩⟩
end Seven
#print axioms Seven.nearLeft_holds
#print axioms Seven.goal_iff_tight
