import SevenWideSmall

/-! # Counting pairs against empty root neighbours, in one copy
    In a fill-free board without a win of seven pebbles, every empty neighbour of the root serves
    at most two pairs. So `f ≤ 2(e-1)`, with `e` the number of even sites, root included. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- No win of seven pebbles or fewer. -/
def Dear (G : Graph V) (r : V) (C : Board V) : Prop :=
  ∀ W, leBoard W C → Solves G W r → 8 ≤ mass G W

/-- Piles are at distance three, their middle neighbours carry one pebble, and the root neighbours
    behind those are empty. -/
theorem dear_shape {C : Board V} (co : Dear G r C) (r0 : C r = 0)
    (ff : ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1) {x : V} (pile : 2 ≤ C x) :
    Outer G r x ∧ ∀ u, G.adj x u → Mid G r u → C u = 1 ∧
      ∀ w, G.adj u w → G.adj w r → C w = 0 := by
  have out : ∀ x, 2 ≤ C x → Outer G r x := by
    intro x pile
    refine ⟨fun e => by rw [e] at pile; omega,fun a => ?_,?_⟩
    · have od := ff x r pile a
      omega
    · rintro ⟨w,a,b⟩
      have od := ff x w pile a
      have ne : x ≠ w := fun e => G.irrefl _ (e ▸ a)
      have h := co _ (two_le (i := 2) (j := 1) ne pile (by omega))
        (near_two b (delivers_plus (move_one (k := 1) a (lone x 2)) (lone w 1)))
      rw [mass_add,mass_single,mass_single] at h; omega
  have ox := out x pile
  refine ⟨ox,fun u a m => ?_⟩
  have od := ff x u pile a
  have cu : C u = 1 := by
    apply Classical.byContradiction
    intro k
    obtain ⟨w,h⟩ := m.2.2
    exact (out u (by omega)).2.2 ⟨w,h⟩
  refine ⟨cu,fun w b c => ?_⟩
  apply Classical.byContradiction
  intro k
  have ne : x ≠ u := fun e => G.irrefl _ (e ▸ a)
  have xw : x ≠ w := fun e => ox.2.1 (e ▸ c)
  have uw : u ≠ w := fun e => G.irrefl _ (e ▸ b)
  have le : leBoard (addBoard (addBoard (single x 2) (single u 1)) (single w 1)) C := by
    intro v
    by_cases e : v = w
    · subst e
      simp only [addBoard,single,if_neg (Ne.symm xw),if_neg (Ne.symm uw),if_true]; omega
    · have := two_le (C := C) (i := 2) (j := 1) ne pile (by omega) v
      simp only [addBoard,single,if_neg e] at this ⊢; omega
  have h := co _ le (near_two c (delivers_plus (move_one (k := 1) b
    (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone x 2)) (lone u 1))) (lone w 1)))
  rw [mass_add,mass_add,mass_single,mass_single,mass_single] at h; omega

namespace TokenFrame
variable (F : TokenFrame G r) {C : Board V}

/-- A host is a middle site that receives a pair. -/
theorem host_pile {u : V} (h : 1 ≤ F.got C u) : ∃ x, Outer G r x ∧ F.a x = u ∧ 2 ≤ C x := by
  classical
  apply Classical.byContradiction
  intro no
  have z : F.got C u = 0 := by
    unfold got
    refine total_zero_of_all_zero fun x _ => ?_
    by_cases p : Outer G r x ∧ F.a x = u
    · rw [if_pos p]
      have : C x < 2 := Nat.lt_of_not_ge fun q => no ⟨x,p.1,p.2,q⟩
      omega
    · rw [if_neg p]
  omega

theorem got_le_two (co : Dear G r C) (r0 : C r = 0)
    (ff : ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1) (u : V) : F.got C u ≤ 2 := by
  classical
  apply Classical.byContradiction
  intro big
  obtain ⟨x,ox,au,pile⟩ := F.host_pile (C := C) (u := u) (by omega)
  have fr := F.outer x ox
  rw [au] at fr
  obtain ⟨_,sh⟩ := dear_shape co r0 ff pile
  have cu := (sh u fr.1 fr.2).1
  let D : Board V := less C u 1
  have gd : F.got D u = F.got C u := by
    unfold got
    refine total_congr fun v _ => ?_
    by_cases p : Outer G r v ∧ F.a v = u
    · have vu : v ≠ u := fun e => not_outer_of_mid fr.2 (e ▸ p.1)
      simp only [if_pos p,D,less,if_neg vu]
    · simp only [if_neg p]
  have rd : 3 ≤ F.rest D u := by rw [F.rest_mid D fr.2,gd]; omega
  obtain ⟨W,le,m,_,E,w,g⟩ := F.gather D fr.2 rd
  have m' := F.mid u fr.2
  have h := co (addBoard W (single u 1)) (fun v => by
      have := le v
      by_cases e : v = u
      · subst e; simp only [D,less,if_true] at this; simp only [addBoard,single,if_true]; omega
      · simp only [D,less,if_neg e] at this; simp only [addBoard,single,if_neg e]; omega)
    (near_two m'.2 (move_one (k := 2) m'.1
      (delivers_plus (i := 3) (j := 1) ⟨E,w,g⟩ (lone u 1))))
  rw [mass_add,mass_single] at h; omega

/-- Different hosts have different reserved root neighbours. -/
theorem host_inj (co : Dear G r C) (r0 : C r = 0)
    (ff : ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1) {u u' : V} (h : 1 ≤ F.got C u)
    (h' : 1 ≤ F.got C u') (e : F.z u = F.z u') : u = u' := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,ox,au,pile⟩ := F.host_pile h
  obtain ⟨x',ox',au',pile'⟩ := F.host_pile h'
  have fr := F.outer x ox
  have fr' := F.outer x' ox'
  rw [au] at fr
  rw [au'] at fr'
  have cu := ((dear_shape co r0 ff pile).2 u fr.1 fr.2).1
  have cu' := ((dear_shape co r0 ff pile').2 u' fr'.1 fr'.2).1
  have xx : x ≠ x' := fun q => ne (au.symm.trans ((congrArg F.a q).trans au'))
  have xu : x ≠ u := fun q => not_outer_of_mid fr.2 (q ▸ ox)
  have xu' : x ≠ u' := fun q => not_outer_of_mid fr'.2 (q ▸ ox)
  have x'u : x' ≠ u := fun q => not_outer_of_mid fr.2 (q ▸ ox')
  have x'u' : x' ≠ u' := fun q => not_outer_of_mid fr'.2 (q ▸ ox')
  have m := F.mid u fr.2
  have m' := F.mid u' fr'.2
  have le : leBoard (addBoard (addBoard (single x 2) (single u 1))
      (addBoard (single x' 2) (single u' 1))) C := by
    intro v
    have a := two_le (C := C) (i := 2) (j := 1) xu pile (by omega) v
    have b := two_le (C := C) (i := 2) (j := 1) x'u' pile' (by omega) v
    by_cases p : v = x
    · subst p
      simp only [addBoard,single,if_neg xx,if_neg xu'] at a b ⊢; omega
    · by_cases q : v = u
      · subst q
        simp only [addBoard,single,if_neg (Ne.symm x'u),if_neg ne] at a b ⊢; omega
      · simp only [addBoard,single,if_neg p,if_neg q] at a b ⊢; omega
  have w1 := move_one (k := 1) m.1
    (delivers_plus (i := 1) (j := 1) (move_one (k := 1) fr.1 (lone x 2)) (lone u 1))
  have w2 := move_one (k := 1) m'.1
    (delivers_plus (i := 1) (j := 1) (move_one (k := 1) fr'.1 (lone x' 2)) (lone u' 1))
  rw [← e] at w2
  have k := co _ le (near_two m.2 (delivers_plus w1 w2))
  rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single] at k; omega
end TokenFrame

/-- **Pair count.** -/
theorem pairs_le_voids (d : Within G r) {C : Board V} (co : Dear G r C) (r0 : C r = 0)
    (ff : ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1) :
    pairSum G C + 2 ≤ 2 * evenCount G C := by
  classical
  obtain ⟨F⟩ := exists_frame d
  have s1 : pairSum G C = total G.verts fun u => F.got C u := by
    have a := total_sum_fiber G.verts G.verts G.nodup F.a (fun x => C x / 2)
      (fun x => Outer G r x) (fun x _ _ => G.complete (F.a x))
    have b : pairSum G C = total G.verts fun x => if Outer G r x then C x / 2 else 0 := by
      unfold pairSum
      refine total_congr fun x _ => ?_
      by_cases o : Outer G r x
      · rw [if_pos o]
      · rw [if_neg o]
        have : C x < 2 := Nat.lt_of_not_ge fun p => o (dear_shape co r0 ff p).1
        omega
    rw [b,← a]
    rfl
  have s2 : (total G.verts fun u => F.got C u) ≤
      2 * total G.verts fun u => if 1 ≤ F.got C u then 1 else 0 := by
    rw [← total_scale_left]
    refine total_le_total fun u _ => ?_
    have := F.got_le_two co r0 ff u
    by_cases h : 1 ≤ F.got C u
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have s3 := count_le_of_inj (G := G) (fun u => 1 ≤ F.got C u) (fun w => C w % 2 = 0 ∧ w ≠ r) F.z
    (fun u h => by
      obtain ⟨x,ox,au,pile⟩ := F.host_pile h
      have fr := F.outer x ox
      rw [au] at fr
      have m := F.mid u fr.2
      have z := ((dear_shape co r0 ff pile).2 u fr.1 fr.2).2 _ m.1 m.2
      exact ⟨by omega,fun e => G.irrefl _ (e ▸ m.2)⟩)
    (fun u u' h h' e => F.host_inj co r0 ff h h' e)
  have s4 : evenCount G C = (total G.verts fun w => if C w % 2 = 0 ∧ w ≠ r then 1 else 0) + 1 := by
    have one := total_ite_eq G.nodup (G.complete r) 1
    refine Eq.trans ?_ (congrArg
      ((total G.verts fun w => if C w % 2 = 0 ∧ w ≠ r then 1 else 0) + ·) one)
    show _ = _ + _
    rw [← total_add]
    unfold evenCount
    refine total_congr fun w _ => ?_
    by_cases e : w = r
    · subst e; simp [r0]
    · by_cases h : C w % 2 = 0 <;> simp [e,h]
  omega

/-- **Fill-free boards.** With surplus `s` and `f+s ≥ 7`, a fill-free board that fails two has
    `f ≥ 2(p-n)+2s+2`. -/
theorem fill_free_pairs (c : Connected G) (d : Within G r) {C : Board V} {s : Nat}
    (ff : ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1)
    (half : oddCount G C + pairSum G C = piRooted G c r 1 + s) (size : 7 ≤ pairSum G C + s)
    (no : ¬ Delivers G C r 2) :
    2 * piRooted G c r 1 + 2 * s + 2 ≤ pairSum G C + 2 * G.order := by
  have up := (piRooted_spec G c r 1).1
  have e := mass_eq_two_pairSum_add_odd G C
  have dear : Dear G r C := by
    intro W le win
    have := light up le win no
    omega
  have r0 : C r = 0 := by
    apply Classical.byContradiction
    intro h
    have := dear (single r 1) (fun v => by by_cases e : v = r <;> simp [single,e]; omega) (lone r 1)
    rw [mass_single] at this; omega
  have a := pairs_le_voids d dear r0 ff
  have b := evenCount_add_oddCount G C
  omega

/-- Intermediate branch predicate: Seven pairs, surplus one, price `n` or `n+1`. -/
def LeanSeven : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → piRooted G c r 1 ≤ G.order + 1 → ∀ C : Board V,
      pairSum G C = 7 → oddCount G C + pairSum G C = piRooted G c r 1 + 1 → Delivers G C r 2

/-- Intermediate branch predicate: Six pairs, surplus two, price `n`, fill free, exactly three even nonroot sites. -/
def LeanSix : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → piRooted G c r 1 = G.order → ∀ C : Board V,
      pairSum G C = 6 → oddCount G C + pairSum G C = piRooted G c r 1 + 2 → evenCount G C = 4 →
      (∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1) → Delivers G C r 2

theorem two_iff_seven_and_six : LeanTwo ↔ LeanSeven ∧ LeanSix := by
  constructor
  · intro h
    constructor
    · intro V _ G c r d k pn C f q
      apply Classical.byContradiction
      intro no
      have ev := evens_ge_three c d k (by omega) no
      have s := evenCount_add_oddCount G C
      have n := piRooted_ge_order G c r
      exact no (h V G c r d k C (by omega) ev (by omega))
    · intro V _ G c r d k pn C f q ev _
      exact h V G c r d k C (by omega) (by omega) (by omega)
  · rintro ⟨seven,six⟩ V _ G c r d k C shape _ _
    apply Classical.byContradiction
    intro no
    have n := piRooted_ge_order G c r
    have s := evenCount_add_oddCount G C
    obtain ⟨E,m,w,f,o,ff⟩ := fill (G := G) C
    have noE := fails_after w no
    have ev := evens_ge_three (C := E) c d k (by omega) noE
    have sE := evenCount_add_oddCount G E
    rcases shape with ⟨a,b,e⟩ | ⟨a,b,e⟩
    · by_cases low : piRooted G c r 1 ≤ G.order + 1
      · exact no (seven V G c r d k low C a b)
      · have := fill_free_pairs c d (s := 1) ff (by omega) (by omega) noE
        omega
    · have t := fill_free_pairs c d (s := 2) ff (by omega) (by omega) noE
      have ffC : ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1 := by
        intro x y p q
        apply Classical.byContradiction
        intro z
        obtain ⟨D,u,g,l⟩ := fill_one q p (by omega)
        obtain ⟨D',m',w',f',o',ff'⟩ := fill (G := G) D
        have := fill_free_pairs c d (s := 2) ff' (by omega) (by
          have hh := evens_ge_three (C := D') c d k (by omega)
            (fails_after (reach_trans u w') no)
          have ss := evenCount_add_oddCount G D'
          omega) (fails_after (reach_trans u w') no)
        omega
      exact no (six V G c r d k (by omega) C a b (by omega) ffC)

/-- **The one-copy law, exactly.** -/
theorem lean_iff_seven_six_piles : LeanDense ↔ (LeanSeven ∧ LeanSix) ∧ LeanPiles := by
  rw [lean_iff_two_and_piles,two_iff_seven_and_six]

/-- **`Wide` from the three remaining statements.** -/
theorem wide_of_three (seven : LeanSeven) (six : LeanSix) (piles : LeanPiles) : Wide :=
  wide_of_two_and_piles (two_iff_seven_and_six.2 ⟨seven,six⟩) piles

theorem goal_of_three (seven : LeanSeven) (six : LeanSix) (piles : LeanPiles) (core : Core5) :
    Goal := goal_of_wide_and_core5 (wide_of_three seven six piles) core
end Seven
#print axioms Seven.fill_free_pairs
#print axioms Seven.lean_iff_seven_six_piles
#print axioms Seven.wide_of_three
#print axioms Seven.goal_of_three
