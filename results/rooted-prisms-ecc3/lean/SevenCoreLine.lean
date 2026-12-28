import SevenCoreLane

/-! # The single pile: where its flow goes

`x` carries five or six donor pairs, `y` is its only even neighbour, and the receiver has no pair.
The flow of `A + floor(B/2) + 1_x` sends everything through `y`, and exactly two pebbles leave `y`.
Only two shapes remain: `y` is next to a doubly empty neighbour of the root (`Shape1`), or
`y - u - w - r` with `u` doubly empty and `w = (1,0)` (`Shape2`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

macro "ffin" : tactic => `(tactic| (simp only [*, ne_eq, not_false_eq_true, not_true_eq_false,
  ite_true, ite_false, if_true, if_false, Nat.mul_zero, Nat.add_zero, Nat.zero_add] <;> omega))
macro "fsum" : tactic => `(tactic| simp only [outOf_addArcs,into_addArcs,out_arc,into_arc,
  out_none,into_none])
macro "fsumat" : tactic => `(tactic| simp only [outOf_addArcs,into_addArcs,out_arc,into_arc,
  out_none,into_none] at *)

/-- One pile `x` of five or six donor pairs, its even neighbour `y`, no receiver pair. -/
structure Pile (G : Graph V) (r : V) (A B : Board V) (p : Nat) (x y : V) : Prop where
  s : Short G r A B p
  t : Star G r B y
  one : ∀ v, A v ≤ 1
  lo : 10 ≤ B x
  hi : B x ≤ 13
  uniq : ∀ v, 2 ≤ B v → v = x
  odd : (A x + B x / 2) % 2 = 1

variable {A B : Board V} {p : Nat} {x y w u v : V} {m : Arcs V}

theorem Pile.xr (P : Pile G r A B p x y) : x ≠ r := fun e => by
  have := P.s.br; have := P.lo; rw [e] at this; omega
theorem Pile.xy (P : Pile G r A B p x y) : x ≠ y := fun e => by
  have := P.t.y0; have := P.lo; rw [e] at this; omega
theorem Pile.axy (P : Pile G r A B p x y) : G.adj x y := P.t.near x (by have := P.lo; omega)
theorem Pile.low (P : Pile G r A B p x y) (h : v ≠ x) : B v ≤ 1 :=
  Nat.le_of_not_lt (fun q => h (P.uniq v q))

/-- The even neighbour is not next to the root. -/
theorem Pile.far (P : Pile G r A B p x y) : ¬ G.adj y r := by
  intro a
  have xr := P.xr; have xy := P.xy; have yr := P.t.yr; have y0 := P.t.y0; have lo := P.lo
  have rx := xr.symm; have yx := xy.symm; have ry := yr.symm
  refine P.s.no (m0:=none2) (m1:=addArcs (arc x y 4) (arc y r 2))
    ⟨none_adj,add_adj (arc_adj P.axy) (arc_adj a),none_stop,add_stop (arc_stop rx) (arc_stop ry),
      ?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro v vr
    fsum
    rcases Classical.em (v = x) with h | h
    · subst h; ffin
    rcases Classical.em (v = y) with h' | h'
    · subst h'; ffin
    ffin

theorem out_only {m : Arcs V} {x y : V} (h : ∀ w, 0 < m x w → w = y) : outOf G m x = m x y := by
  have : (fun w => m x w) = fun w => if w = y then m x y else 0 := by
    funext w
    by_cases e : w = y
    · rw [if_pos e,e]
    · rw [if_neg e]; exact Nat.eq_zero_of_not_pos (fun q => e (h w q))
  unfold outOf; rw [this]; exact total_ite_eq G.nodup (G.complete y) _

theorem into_only {m : Arcs V} {x y : V} (h : ∀ b, 0 < m b y → b = x) : into G m y = m x y := by
  have : (fun b => m b y) = fun b => if b = x then m x y else 0 := by
    funext b
    by_cases e : b = x
    · rw [if_pos e,e]
    · rw [if_neg e]; exact Nat.eq_zero_of_not_pos (fun q => e (h b q))
  unfold into; rw [this]; exact total_ite_eq G.nodup (G.complete x) _

/-- The flow of a single pile, up to its second step. -/
structure Lined (G : Graph V) (r : V) (A B : Board V) (x y : V) (m : Arcs V) : Prop where
  f : Near1 G r A B x m
  only : ∀ w, 0 < m x w → w = y
  sole : ∀ v, 0 < into G m v → PathTo m x v
  ox : outOf G m x = m x y
  iy : into G m y = m x y
  tx : 2 * m x y = A x + B x / 2 + 1
  ty : 2 * outOf G m y = A y + m x y
  oy : outOf G m y = 2

theorem Pile.lined (P : Pile G r A B p x y) : ∃ m, Lined G r A B x y m := by
  have lo := P.lo; have hi := P.hi; have yr := P.t.yr; have xy := P.xy
  obtain ⟨m,f⟩ := P.s.flow P.xr
  obtain ⟨only,h⟩ := f.to_star P.s P.t (by omega)
  have sole : ∀ v, 0 < into G m v → PathTo m x v := by
    intro v q
    obtain ⟨u,path,z⟩ := source_of_into f.src q
    rw [P.uniq u (f.source P.one (by omega) path z).1] at path; exact path
  have ix : into G m x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro q; exact PathTo.irrefl f.src (sole x q)
  have ox := out_only (G:=G) only
  have iy : into G m y = m x y := by
    apply into_only
    intro b hb
    apply Classical.byContradiction
    intro bx
    have q : 0 < into G m b := by
      apply Nat.pos_of_ne_zero
      intro z
      exact bx (P.uniq b (f.source P.one (by omega) (.edge hb) z).1)
    rcases (sole b q).via only with e | e
    · rw [e] at hb; exact PathTo.irrefl f.src (.edge hb)
    · exact PathTo.irrefl f.src (e.trans (.edge hb))
  have tx := f.tight P.s
  have le := arc_le (k:=1) h
  have ty : 2 * outOf G m y = A y + m x y := by
    apply Classical.byContradiction
    intro waste
    refine P.s.no (m0:=minus m (arc x y 1)) (m1:=none2) ⟨?_,none_adj,?_,none_stop,?_,?_,?_⟩
    · intro u v q; exact f.adj u v (by unfold minus at q; omega)
    · intro b; have := f.stop b; unfold minus; omega
    · have := f.hit
      have i := into_minus (G:=G) le r
      rw [into_arc,if_neg (Ne.symm yr)] at i
      rw [into_none]; omega
    all_goals
      intro v vr
      have b := f.bal v vr
      have o := out_minus (G:=G) le v
      have i := into_minus (G:=G) le v
      fsum
      rw [out_arc] at o; rw [into_arc] at i
      by_cases e : v = x
      · subst e
        simp only [if_true,if_neg xy] at *; omega
      by_cases e' : v = y
      · subst e'
        have := P.t.y0
        simp only [if_true,if_neg e] at *; omega
      simp only [if_neg e,if_neg e'] at *; omega
  have ax := P.one x; have ay := P.one y; have od := P.odd
  exact ⟨m,f,only,sole,ox,iy,by omega,ty,by omega⟩

/-- **Second step.** From `y` the flow again goes to even sites only. -/
theorem Lined.even (L : Lined G r A B x y m) (P : Pile G r A B p x y) (h : 0 < m y u) :
    B u % 2 = 0 := by
  apply Classical.byContradiction
  intro odd
  have lo := P.lo; have hi := P.hi; have yr := P.t.yr; have xy := P.xy; have xr := P.xr
  have y0 := P.t.y0; have ax := P.one x; have od := P.odd
  have a := L.f.adj y u h
  have ux : u ≠ x := fun e => by
    rw [e] at h; exact PathTo.irrefl L.f.src (.step (show 0 < m x y by have := L.tx; omega) (.edge h))
  have uy : u ≠ y := fun e => by rw [e,y0] at odd; exact odd rfl
  have ur : u ≠ r := fun e => by rw [e] at a; exact P.far a
  have le : ∀ c d, addArcs (arc x y 2) (arc y u 1) c d ≤ m c d := by
    intro c d
    have q := arc_le (k:=2) (m:=m) (u:=x) (w:=y) (by have := L.tx; omega) c d
    have q' := arc_le (k:=1) h c d
    unfold addArcs
    by_cases k : 0 < arc x y 2 c d
    · have : arc y u 1 c d = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro k'
        exact xy ((arc_pos k).1.symm.trans (arc_pos k').1)
      omega
    · omega
  refine P.s.no (m0:=minus m (addArcs (arc x y 2) (arc y u 1)))
    (m1:=addArcs (arc x y 2) (arc y u 1)) ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c d q; exact L.f.adj c d (by unfold minus at q; omega)
  · exact add_adj (arc_adj P.axy) (arc_adj a)
  · intro b; have := L.f.stop b; unfold minus; omega
  · exact add_stop (arc_stop xr.symm) (arc_stop yr.symm)
  · have := L.f.hit
    have i := into_minus (G:=G) le r
    fsumat
    simp only [if_neg yr.symm,if_neg ur.symm] at *
    omega
  all_goals
    intro v vr
    have b := L.f.bal v vr
    have o := out_minus (G:=G) le v
    have i := into_minus (G:=G) le v
    fsum
    simp only [outOf_addArcs,into_addArcs,out_arc,into_arc] at o i
    by_cases e : v = x
    · subst e
      simp only [if_true,if_neg xy,if_neg ux.symm] at *; omega
    by_cases e' : v = y
    · subst e'
      have := L.oy; have := L.iy; have := L.ty
      simp only [if_true,if_neg e,if_neg uy.symm] at *; omega
    by_cases e'' : v = u
    · subst e''
      simp only [if_true,if_neg e,if_neg e'] at *; omega
    simp only [if_neg e,if_neg e',if_neg e''] at *; omega
end Seven
