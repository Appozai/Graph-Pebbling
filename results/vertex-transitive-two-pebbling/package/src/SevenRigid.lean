import SevenTen
import SevenResidual

/-! # Eight or more pairs are settled
    `leafSeparate`: the case of eight or more pairs in `SevenResidual` holds. So `LossCore` is equivalent to its
    case of seven pairs, and `Goal` follows from that case and `CoreSix`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- Hubs and doors, where the door depends on the hub only. -/
theorem hub_door_canon {C : Board V} (d : Within G r) (sh : PileShape G r C) : ∃ q, HubDoor G r C q ∧
    ∀ x y, 2 ≤ C x → 2 ≤ C y → (q x).1 = (q y).1 → (q x).2 = (q y).2 := by
  classical
  let dr : V → V := fun u => if h : ∃ w, G.adj u w ∧ G.adj w r then Classical.choose h else r
  have hd : ∀ u, (∃ w, G.adj u w ∧ G.adj w r) → G.adj u (dr u) ∧ G.adj (dr u) r := fun u h => by
    simp only [dr,dif_pos h]; exact Classical.choose_spec h
  have ex : ∀ x, ∃ u : V, 2 ≤ C x → G.adj x u ∧ C u = 1 ∧ G.adj u (dr u) ∧ Exit G r C (dr u) := by
    intro x
    by_cases h : 2 ≤ C x
    · obtain ⟨o,_,s⟩ := sh x h
      obtain ⟨u,a,m⟩ := outer_nbr d o
      obtain ⟨b,c⟩ := hd u m.2.2
      exact ⟨u,fun _ => ⟨a,(s u a m).1,b,c,(s u a m).2 _ b c⟩⟩
    · exact ⟨r,fun h' => absurd h' h⟩
  refine ⟨fun x => (Classical.choose (ex x),dr (Classical.choose (ex x))),
    ⟨fun x => Classical.choose_spec (ex x)⟩,fun x y _ _ e => ?_⟩
  exact congrArg dr e

/-- The hub of a full group is the hub of any of its piles. -/
theorem HubDoor.full_at {C : Board V} {q : V → V × V} (H : HubDoor G r C q) (co : Costly G r C) {w x : V}
    (two : mass G (load C q w) = 2) (cx : 2 ≤ C x) (xw : (q x).2 = w) :
    FullAt G r C (fun x => 2 * load C q w x) (q x).1 w := by
  obtain ⟨_,hh,hw,door⟩ := H.pick x cx
  have near : ∀ y, 1 ≤ load C q w y → G.adj y (q x).1 := fun y hy => by
    obtain ⟨a,b⟩ := load_at hy
    exact H.same co b cx (a.trans xw.symm) ▸ (H.pick y b).1
  exact ⟨xw ▸ door,xw ▸ hw,hh,by rw [mass_double]; omega,fun v => by show 2 * _ % 2 = 0; omega,
    load_le,fun y hy => near y (by have : 1 ≤ 2 * load C q w y := hy; omega),gather_pairs 2 _ two near⟩

/-- Joined sites give a path of occupied sites. -/
theorem comp_path {C : Board V} {u t : V} (c : Comp G C u t) :
    ∃ l, PathList G u t l ∧ l.Nodup ∧ ∀ v ∈ l, C v ≠ 0 := by
  obtain ⟨l,p,nd,on⟩ := c.path
  exact ⟨l,p,nd,fun v h => by have := (on v h).left; omega⟩

/-- **The stage of a rigid board**, given that full groups are not joined. -/
theorem stage_of {C : Board V} (d : Within G r) (all : Priced G r C) (root : C r = 0) (co : Costly G r C)
    (ff : FillFree G C) (fail : ¬ Delivers G C r 2)
    (sep : ∀ (A B : Board V) (h w h' w' : V), FullAt G r C A h w → FullAt G r C B h' w' →
      (∀ x, A x + B x ≤ C x) → ¬ Comp G C h h') : ∃ q hb, Stage G r C q hb := by
  classical
  obtain ⟨q,H,can⟩ := hub_door_canon d (pile_shape d co ff)
  let hb : V → V := fun w => if h : ∃ x, 2 ≤ C x ∧ (q x).2 = w then (q (Classical.choose h)).1 else w
  have hub : ∀ w x, 2 ≤ C x → (q x).2 = w → (q x).1 = hb w := fun w x p e => by
    have h : ∃ x, 2 ≤ C x ∧ (q x).2 = w := ⟨x,p,e⟩
    have cs := Classical.choose_spec h
    simp only [hb,dif_pos h]
    exact H.same co p cs.1 (e.trans cs.2.symm)
  have full : ∀ w, Fu G C q w → FullAt G r C (fun x => 2 * load C q w x) (hb w) w := by
    intro w f
    have m : mass G (load C q w) = 2 := f
    obtain ⟨x,hx⟩ := some_site (G := G) (U := load C q w) (by omega)
    obtain ⟨xw,cx⟩ := load_at hx
    rw [← hub w x cx xw]; exact H.full_at co m cx xw
  refine ⟨q,hb,⟨all,root,ff.1,fail,H,can,H.few co,full,fun w x _ => hub w x,fun i j fi fj ne c => ?_⟩⟩
  refine sep _ _ _ _ _ _ (full i fi) (full j fj) (fun x => ?_) c
  show 2 * load C q i x + 2 * load C q j x ≤ C x
  by_cases a : (q x).2 = i
  · have : ¬ (q x).2 = j := fun e => ne (a.symm.trans e)
    simp only [load,if_pos a,if_neg this]; omega
  · simp only [load,if_neg a]
    by_cases b : (q x).2 = j
    · simp only [if_pos b]; omega
    · simp only [if_neg b]; omega

/-- The even sites are the root and the empty sites. -/
theorem even_empty {C : Board V} (root : C r = 0) (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) :
    evenCount G C = sites G (fun v => v ≠ r ∧ C v = 0) + 1 := by
  classical
  have a := sites_drop (G := G) (p := fun v => C v % 2 = 0) (a := r) (by rw [root])
  have b : evenCount G C = sites G (fun v => C v % 2 = 0) := by
    unfold evenCount sites
    exact total_congr fun v _ => by by_cases h : C v % 2 = 0 <;> simp [h]
  have c : sites G (fun v => C v % 2 = 0 ∧ v ≠ r) = sites G (fun v => v ≠ r ∧ C v = 0) :=
    Nat.le_antisymm (sites_mono fun v ⟨x,y⟩ => ⟨y,by have := odd v; omega⟩)
      (sites_mono fun v ⟨x,y⟩ => ⟨by rw [y],x⟩)
  omega

/-- **The case of eight or more pairs.** -/
theorem leafSeparate : LeafSeparate := by
  intro V _ G r c d k C eight root all cost ff sh lo hi _ sat
  have fail : ¬ Delivers G C r 2 := sat.1
  have co : Costly G r C := fun W a b => by have := cost W a b; omega
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v h => by have := ff.1 v; omega
  have last : ∀ {u t : V} {l : List V}, PathList G u t l → t ∈ l := by
    intro u t l p
    induction p with
    | one => simp
    | cons _ _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨q,hb,s⟩ := stage_of d all root co ff fail fun A B h w h' w' a b le cc => by
    obtain ⟨l,path,nd,odd⟩ := comp_path cc
    obtain ⟨l1,e1⟩ := path.head
    refine no_joined d all root cost ff fail eight a.four b.four a.even b.even a.two b.two a.hw a.door.1
      b.hw b.door.1 path (by rw [e1]; simp) (last path) nd (fun h => odd r h root) fun x => ?_
    have s := le x
    have ea := a.even x; have eb := b.even x
    by_cases c : x ∈ l
    · have := odd x c; have := zero x
      have o : sg l x ≤ 1 := List.nodup_iff_count.1 nd x
      simp only [addBoard]; omega
    · have := sg_zero c; simp only [addBoard]; omega
  have e := even_empty (G := G) root ff.1
  have f := few_empty all root zero
  have f' : sites G (fun v => C v = 0 ∧ v ≠ r) = sites G (fun v => v ≠ r ∧ C v = 0) :=
    Nat.le_antisymm (sites_mono fun v h => ⟨h.2,h.1⟩) (sites_mono fun v h => ⟨h.2,h.1⟩)
  exact s.none (k := pairSum G C - 2 - sites G (fun v => v ≠ r ∧ C v = 0)) (by omega) (by omega) (by omega) k d

/-- `LossCore` is its case of seven pairs. -/
theorem lossCore_iff_seven : LossCore ↔ LeafSeven :=
  lossCore_iff.trans ⟨fun h => h.1,fun h => ⟨h,leafSeparate⟩⟩

/-- **Two reduced statements**, seven pairs and six donor pairs. -/
theorem goal_of_two (seven : LeafSeven) (six : CoreSix) : Goal := goal_of_leaves seven leafSeparate six
end Seven
#print axioms Seven.leafSeparate
#print axioms Seven.goal_of_two
