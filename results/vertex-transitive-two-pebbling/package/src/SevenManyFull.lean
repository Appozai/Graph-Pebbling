import SevenNoJoined

/-! # Many full groups, in different components
    `many_full`: let `C` be a counterexample as in `LossCore` with eight or more pairs and no pile next to an
    even site, and let `N` be the number of empty sites other than the root and not next to it. Then `C`
    contains at least `N + 2` full groups at different doors. They are pairwise disjoint, and no two of their
    hubs are joined by odd sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- A full group: two pairs `A` next to the hub `h`, and a door `w` behind it. -/
structure FullAt (G : Graph V) (r : V) (C A : Board V) (h w : V) : Prop where
  door : Exit G r C w
  hw : G.adj h w
  hub : C h = 1
  four : mass G A = 4
  even : ∀ v, A v % 2 = 0
  le : leBoard A C
  near : ∀ x, 1 ≤ A x → G.adj x h
  two : Delivers G A h 2

/-- A hub and a door for every pile. -/
structure HubDoor (G : Graph V) (r : V) (C : Board V) (q : V → V × V) : Prop where
  pick : ∀ x, 2 ≤ C x → G.adj x (q x).1 ∧ C (q x).1 = 1 ∧ G.adj (q x).1 (q x).2 ∧ Exit G r C (q x).2

theorem hub_door {C : Board V} (d : Within G r) (sh : PileShape G r C) : ∃ q, HubDoor G r C q := by
  classical
  have ex : ∀ x, ∃ q : V × V, 2 ≤ C x → G.adj x q.1 ∧ C q.1 = 1 ∧ G.adj q.1 q.2 ∧ Exit G r C q.2 := by
    intro x
    by_cases h : 2 ≤ C x
    · obtain ⟨o,_,s⟩ := sh x h
      obtain ⟨u,a,m⟩ := outer_nbr d o
      obtain ⟨w,b,c⟩ := m.2.2
      exact ⟨(u,w),fun _ => ⟨a,(s u a m).1,b,c,(s u a m).2 w b c⟩⟩
    · exact ⟨(r,r),fun h' => absurd h' h⟩
  exact ⟨fun x => Classical.choose (ex x),⟨fun x => Classical.choose_spec (ex x)⟩⟩

/-- Piles with the same door have the same hub. -/
theorem HubDoor.same {C : Board V} {q : V → V × V} (H : HubDoor G r C q) (co : Costly G r C) {x y : V}
    (cx : 2 ≤ C x) (cy : 2 ≤ C y) (e : (q x).2 = (q y).2) : (q x).1 = (q y).1 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨xh,hh,hw,door⟩ := H.pick x cx
  obtain ⟨yh,hh',hw',_⟩ := H.pick y cy
  rw [← e] at hw'
  have one : ∀ {t : V}, G.adj t (q t).1 → G.adj (q t).1 (q x).2 →
      Delivers G (addBoard (single t 2) (single (q t).1 1)) (q x).2 1 := fun a b =>
    move_one (k := 1) b (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone _ 2)) (lone _ 1))
  have win := near_two door.1 (delivers_plus (i := 1) (j := 1) (one xh hw) (one yh hw'))
  have xy : x ≠ y := fun e => ne (by rw [e])
  have c := co _ (fun t => by
    by_cases e1 : t = x
    · have n1 : ¬ t = (q x).1 := fun e => by rw [← e,e1] at hh; omega
      have n2 : ¬ t = (q y).1 := fun e => by rw [← e,e1] at hh'; omega
      have n3 : ¬ t = y := fun e => xy (e1.symm.trans e)
      simp only [addBoard,single,if_neg n1,if_neg n2,if_neg n3,if_pos e1]; rw [e1]; omega
    · by_cases e2 : t = y
      · have n1 : ¬ t = (q x).1 := fun e => by rw [← e,e2] at hh; omega
        have n2 : ¬ t = (q y).1 := fun e => by rw [← e,e2] at hh'; omega
        simp only [addBoard,single,if_neg n1,if_neg n2,if_neg e1,if_pos e2]; rw [e2]; omega
      · by_cases e3 : t = (q x).1
        · have n2 : ¬ t = (q y).1 := fun e => ne (e3.symm.trans e)
          simp only [addBoard,single,if_neg n2,if_neg e1,if_neg e2,if_pos e3]; rw [e3]; omega
        · by_cases e4 : t = (q y).1
          · simp only [addBoard,single,if_neg e1,if_neg e2,if_neg e3,if_pos e4]; rw [e4]; omega
          · simp only [addBoard,single,if_neg e1,if_neg e2,if_neg e3,if_neg e4]; omega) win
  rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single] at c; omega

/-- The pairs sent to the door `w`. -/
def load (C : Board V) (q : V → V × V) (w : V) : Board V := fun x => if (q x).2 = w then C x / 2 else 0

theorem load_at {C : Board V} {q : V → V × V} {w x : V} (h : 1 ≤ load C q w x) :
    (q x).2 = w ∧ 2 ≤ C x := by
  by_cases c : (q x).2 = w
  · simp only [load,if_pos c] at h; exact ⟨c,by omega⟩
  · simp only [load,if_neg c] at h; omega

theorem load_le {C : Board V} {q : V → V × V} {w : V} (x : V) : 2 * load C q w x ≤ C x := by
  by_cases c : (q x).2 = w
  · simp only [load,if_pos c]; omega
  · simp only [load,if_neg c]; omega

theorem some_site {U : Board V} (h : 1 ≤ mass G U) : ∃ x, 1 ≤ U x := by
  apply Classical.byContradiction
  intro no
  have z : U = sg [] := by
    funext x
    have : ¬ 1 ≤ U x := fun h => no ⟨x,h⟩
    simp only [sg,List.count_nil]; omega
  rw [z,mass_sg] at h; simp at h

theorem mass_double (U : Board V) : mass G (fun y => 2 * U y) = 2 * mass G U := by
  have e : (fun y => 2 * U y) = addBoard U U := by funext y; simp only [addBoard]; omega
  rw [e,mass_add]; omega

/-- A door gets at most two pairs. -/
theorem HubDoor.few {C : Board V} {q : V → V × V} (H : HubDoor G r C q) (co : Costly G r C) (w : V) :
    mass G (load C q w) ≤ 2 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨U,le,three,min⟩ := minimal_board (G := G) (fun U => 3 ≤ mass G U) _ (load C q w) rfl (by omega)
  obtain ⟨x,hx⟩ := some_site (G := G) (U := U) (by omega)
  have m3 : mass G U = 3 := by
    have := min x hx; have := mass_drop (G := G) hx; omega
  have info : ∀ y, 1 ≤ U y → (q y).2 = w ∧ 2 ≤ C y := fun y hy => load_at (Nat.le_trans hy (le y))
  obtain ⟨xw,cx⟩ := info x hx
  obtain ⟨_,hh,hw,door⟩ := H.pick x cx
  have g := gather_pairs (G := G) (h := (q x).1) 3 U m3 (fun y hy => by
    obtain ⟨a,b⟩ := info y hy
    exact H.same co b cx (a.trans xw.symm) ▸ (H.pick y b).1)
  have win := near_two door.1 (move_one (k := 2) hw (delivers_plus (i := 3) (j := 1) g (lone (q x).1 1)))
  have c := co _ (fun y => by
    have a := load_le (C := C) (q := q) (w := w) y; have b := le y
    by_cases e : y = (q x).1
    · have z : U y = 0 := by
        apply Classical.byContradiction
        intro n
        have := (info y (by omega)).2; rw [e] at this; omega
      subst e; simp only [addBoard,single,if_true]; omega
    · simp only [addBoard,single,if_neg e]; omega) win
  rw [mass_add,mass_single,mass_double] at c; omega

/-- A door that gets two pairs has a full group behind it. -/
theorem HubDoor.full {C : Board V} {q : V → V × V} (H : HubDoor G r C q) (co : Costly G r C) {w : V}
    (two : mass G (load C q w) = 2) : ∃ h, FullAt G r C (fun x => 2 * load C q w x) h w := by
  obtain ⟨x,hx⟩ := some_site (G := G) (U := load C q w) (by omega)
  obtain ⟨xw,cx⟩ := load_at hx
  obtain ⟨_,hh,hw,door⟩ := H.pick x cx
  have near : ∀ y, 1 ≤ load C q w y → G.adj y (q x).1 := fun y hy => by
    obtain ⟨a,b⟩ := load_at hy
    exact H.same co b cx (a.trans xw.symm) ▸ (H.pick y b).1
  exact ⟨(q x).1,xw ▸ door,xw ▸ hw,hh,by rw [mass_double]; omega,fun v => by show 2 * _ % 2 = 0; omega,
    load_le,fun y hy => near y (by have : 1 ≤ 2 * load C q w y := hy; omega),gather_pairs 2 _ two near⟩

theorem filter_length (p : V → Prop) [DecidablePred p] : ∀ L : List V,
    (L.filter fun v => decide (p v)).length = total L fun v => if p v then 1 else 0
  | [] => rfl
  | x :: L => by
    by_cases h : p x
    · simp [List.filter_cons,h,total,filter_length p L]; omega
    · simp [List.filter_cons,h,total,filter_length p L]

/-- **Full groups outnumber the other empty sites by two.** -/
theorem many_full {C : Board V} (d : Within G r) (all : Priced G r C) (root : C r = 0)
    (cost : ∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W) (ff : FillFree G C)
    (fail : ¬ Delivers G C r 2) (eight : 8 ≤ pairSum G C) :
    ∃ (L : List V) (A : V → Board V) (h : V → V), L.Nodup ∧
      sites G (fun v => (C v = 0 ∧ v ≠ r) ∧ ¬ G.adj v r) + 2 ≤ L.length ∧
      (∀ w ∈ L, FullAt G r C (A w) (h w) w) ∧
      (∀ w ∈ L, ∀ w' ∈ L, w ≠ w' → ∀ x, A w x + A w' x ≤ C x) ∧
      ∀ w ∈ L, ∀ w' ∈ L, w ≠ w' → ∀ l, PathList G (h w) (h w') l → l.Nodup → ¬ ∀ v ∈ l, C v ≠ 0 := by
  classical
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v h => by have := ff.1 v; omega
  have co : Costly G r C := fun W a b => by have := cost W a b; omega
  obtain ⟨q,H⟩ := hub_door d (pile_shape d co ff)
  let p : V → Prop := fun w => mass G (load C q w) = 2
  let A : V → Board V := fun w x => 2 * load C q w x
  have ex : ∀ w, ∃ h, p w → FullAt G r C (A w) h w := fun w => by
    by_cases c : p w
    · obtain ⟨h,f⟩ := H.full co c; exact ⟨h,fun _ => f⟩
    · exact ⟨r,fun c' => absurd c' c⟩
  let h : V → V := fun w => Classical.choose (ex w)
  have hh : ∀ w, p w → FullAt G r C (A w) (h w) w := fun w => Classical.choose_spec (ex w)
  have mem : ∀ {w}, w ∈ G.verts.filter (fun v => decide (p v)) → p w := fun m => by
    have := (List.mem_filter.1 m).2; exact of_decide_eq_true this
  have disj : ∀ w w', w ≠ w' → ∀ x, A w x + A w' x ≤ C x := by
    intro w w' ne x
    show 2 * load C q w x + 2 * load C q w' x ≤ C x
    by_cases c : (q x).2 = w
    · have : ¬ (q x).2 = w' := fun e => ne (c.symm.trans e)
      simp only [load,if_pos c,if_neg this]; omega
    · simp only [load,if_neg c]
      by_cases c' : (q x).2 = w'
      · simp only [if_pos c']; omega
      · simp only [if_neg c']; omega
  refine ⟨_,A,h,G.nodup.filter _,?_,fun w m => hh w (mem m),fun w _ w' _ ne => disj w w' ne,?_⟩
  · -- count pairs by doors
    rw [filter_length p]
    have sum := total_sort (G := G) (fun x => C x / 2) (fun x => (q x).2) G.verts
    have bound : pairSum G C ≤ sites G (Exit G r C) + total G.verts (fun w => if p w then 1 else 0) := by
      unfold pairSum sites
      rw [sum,← total_add]
      refine total_le_total fun w _ => ?_
      have a := H.few co w
      show mass G (load C q w) ≤ _
      by_cases c : p w
      · have e : mass G (load C q w) = 2 := c
        rw [if_pos c,if_pos (hh w c).door]; omega
      · have : ¬ mass G (load C q w) = 2 := c
        rw [if_neg c]
        by_cases one : 1 ≤ mass G (load C q w)
        · obtain ⟨x,hx⟩ := some_site one
          obtain ⟨xw,cx⟩ := load_at hx
          rw [if_pos (xw ▸ (H.pick x cx).2.2.2)]; omega
        · omega
    have split' : sites G (Exit G r C) + sites G (fun v => (C v = 0 ∧ v ≠ r) ∧ ¬ G.adj v r) =
        sites G (fun v => C v = 0 ∧ v ≠ r) := by
      unfold sites
      rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases a : G.adj v r
      · have : v ≠ r := fun e => G.irrefl _ (e ▸ a)
        simp [Exit,a,this]
      · simp [Exit,a]
    have := few_empty all root zero
    omega
  · intro w m w' m' ne l path nd odd
    have a := hh w (mem m)
    have b := hh w' (mem m')
    obtain ⟨l1,e1⟩ := path.head
    have last : ∀ {u t : V} {l : List V}, PathList G u t l → t ∈ l := by
      intro u t l p
      induction p with
      | one => simp
      | cons _ _ ih => exact List.mem_cons_of_mem _ ih
    refine no_joined d all root cost ff fail eight a.four b.four a.even b.even a.two b.two a.hw a.door.1
      b.hw b.door.1 path (by rw [e1]; simp) (last path) nd (fun h => odd r h root) (fun x => ?_)
    have s := disj w w' ne x
    have ea := a.even x; have eb := b.even x
    by_cases c : x ∈ l
    · have := odd x c; have := zero x
      have o : sg l x ≤ 1 := List.nodup_iff_count.1 nd x
      simp only [addBoard]; omega
    · have := sg_zero c; simp only [addBoard]; omega
end Seven
#print axioms Seven.many_full
