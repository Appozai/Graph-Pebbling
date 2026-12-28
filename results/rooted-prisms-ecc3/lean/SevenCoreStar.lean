import SevenCoreFlow

/-! # Pile parity and the star of a loss

`Short` is a loss one pebble short of the price. `Near1 z m` is an acyclic winning flow of
`A + floor(B/2)` plus one pebble at `z`. The lemmas say which arcs such a flow may use.
No distance or connectivity hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A losing prism board one pebble short: `|A| + pairs(B) + 1` reaches the price. -/
structure Short (G : Graph V) (r : V) (A B : Board V) (p : Nat) : Prop where
  up : HasRootedUpper G r 1 p
  size : p ≤ mass G A + pairSum G B + 1
  bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)
  ar : A r = 0
  br : B r = 0

/-- An acyclic winning flow of `A + floor(B/2)` with one more pebble at `z`. -/
structure Near1 (G : Graph V) (r : V) (A B : Board V) (z : V) (m : Arcs V) : Prop where
  adj : ∀ a b, 0 < m a b → G.adj a b
  stop : ∀ b, m r b = 0
  hit : 1 ≤ into G m r
  bal : ∀ v, v ≠ r → 2 * outOf G m v ≤ A v + B v / 2 + (if v = z then 1 else 0) + into G m v
  src : Sourced G m

variable {A B : Board V} {p : Nat}

theorem Short.flow (s : Short G r A B p) {z : V} (zr : z ≠ r) : ∃ m, Near1 G r A B z m := by
  have win : Solves G (addBoard (addBoard A (halfFloor B)) (single z 1)) r := by
    apply s.up
    rw [mass_add,mass_add,mass_single]
    have : mass G (halfFloor B) = pairSum G B := rfl
    have := s.size
    omega
  obtain ⟨m,f,src⟩ := sourced_flow win
  refine ⟨m,f.adj,f.stop,?_,?_,src⟩
  · have := f.hit
    simp only [addBoard,halfFloor,single,s.ar,s.br,if_neg (Ne.symm zr)] at this
    omega
  · intro v vr
    have := f.bal v vr
    simp only [addBoard,halfFloor,single] at this
    exact this

theorem Short.no (s : Short G r A B p) {m0 m1 : Arcs V} (b : BiFlow G r A B m0 m1) : False :=
  s.bad (solves_of_biFlow b)

variable {m : Arcs V} {x x' y z w v : V}

/-- The flow spends the extra pebble. -/
theorem Near1.tight (f : Near1 G r A B z m) (s : Short G r A B p) :
    2 * outOf G m z = A z + B z / 2 + 1 + into G m z := by
  apply Classical.byContradiction
  intro ne
  refine s.no (m0:=m) (m1:=fun _ _ => 0) ⟨f.adj,fun _ _ q => absurd q (by omega),f.stop,
    fun _ => rfl,?_,?_,?_⟩
  · have := f.hit; omega
  all_goals
    intro v vr
    have b := f.bal v vr
    have o : outOf G (fun _ _ => 0) v = 0 := no_out (fun _ => rfl)
    have i : into G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    rw [o,i]
    by_cases e : v = z
    · subst e; rw [if_pos rfl] at b; omega
    · rw [if_neg e] at b; omega

/-- **First step.** The extra pebble at a pair site can only leave through even sites. -/
theorem Near1.even (f : Near1 G r A B x m) (s : Short G r A B p) (px : 2 ≤ B x)
    (h : 0 < m x w) : B w % 2 = 0 := by
  apply Classical.byContradiction
  intro odd
  have a := f.adj x w h
  have ne : x ≠ w := fun e => G.irrefl x (by rw [← e] at a; exact a)
  have xr : x ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have wr : w ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have le := arc_le (k:=1) h
  refine s.no (m0:=minus m (arc x w 1)) (m1:=arc x w 1) ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v q; exact f.adj u v (by unfold minus at q; omega)
  · intro u v q; obtain ⟨e,e'⟩ := arc_pos q; rw [e,e']; exact a
  · intro b; have := f.stop b; unfold minus; omega
  · intro b; unfold arc; rw [if_neg (fun e => xr e.1.symm)]
  · have := f.hit
    have i := into_minus (G:=G) le r
    rw [into_arc,if_neg (Ne.symm wr)] at i ⊢
    omega
  all_goals
    intro v vr
    have b := f.bal v vr
    have o := out_minus (G:=G) le v
    have i := into_minus (G:=G) le v
    rw [out_arc] at o ⊢; rw [into_arc] at i ⊢
    by_cases e : v = x
    · subst e
      simp only [if_true,if_neg ne] at *; omega
    by_cases e' : v = w
    · subst e'
      simp only [if_true,if_neg e] at *; omega
    simp only [if_neg e,if_neg e'] at *; omega

/-- **No waste.** Another pair site next to the same even site spends everything it has. -/
theorem Near1.tight_other (f : Near1 G r A B x m) (s : Short G r A B p) (px : 2 ≤ B x)
    (px' : 2 ≤ B x') (ne' : x' ≠ x) (h : 0 < m x y) (a' : G.adj x' y) (yr : y ≠ r) :
    2 * outOf G m x' = A x' + B x' / 2 + into G m x' := by
  apply Classical.byContradiction
  intro waste
  have a := f.adj x y h
  have ne : x ≠ y := fun e => G.irrefl x (by rw [← e] at a; exact a)
  have ney : x' ≠ y := fun e => G.irrefl x' (by rw [← e] at a'; exact a')
  have xr : x ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have xr' : x' ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have le := arc_le (k:=1) h
  refine s.no (m0:=minus m (arc x y 1)) (m1:=addArcs (arc x y 1) (arc x' y 1))
    ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v q; exact f.adj u v (by unfold minus at q; omega)
  · intro u v q
    by_cases k : 0 < arc x y 1 u v
    · obtain ⟨e,e'⟩ := arc_pos k; rw [e,e']; exact a
    · obtain ⟨e,e'⟩ := arc_pos (show 0 < arc x' y 1 u v by unfold addArcs at q; omega)
      rw [e,e']; exact a'
  · intro b; have := f.stop b; unfold minus; omega
  · intro b; unfold addArcs arc; rw [if_neg (fun e => xr e.1.symm),if_neg (fun e => xr' e.1.symm)]
  · have := f.hit
    have i := into_minus (G:=G) le r
    rw [into_addArcs,into_arc,into_arc,if_neg (Ne.symm yr)]
    rw [into_arc,if_neg (Ne.symm yr)] at i
    omega
  all_goals
    intro v vr
    have b := f.bal v vr
    have o := out_minus (G:=G) le v
    have i := into_minus (G:=G) le v
    rw [outOf_addArcs,into_addArcs,out_arc,out_arc,into_arc,into_arc]
    rw [out_arc] at o; rw [into_arc] at i
    by_cases e : v = x
    · subst e
      simp only [if_true,if_neg ne,if_neg (Ne.symm ne')] at *; omega
    by_cases e' : v = y
    · subst e'
      simp only [if_true,if_neg e,if_neg (Ne.symm ney)] at *; omega
    by_cases e'' : v = x'
    · subst e''
      simp only [if_true,if_neg e,if_neg e'] at *; omega
    simp only [if_neg e,if_neg e',if_neg e''] at *; omega

/-- Another site with at least two pairs next to the same even site also leaves only
    through even sites. -/
theorem Near1.even_other (f : Near1 G r A B x m) (s : Short G r A B p) (px : 2 ≤ B x)
    (px' : 4 ≤ B x') (ne' : x' ≠ x) (h : 0 < m x y) (a' : G.adj x' y) (yr : y ≠ r)
    (ey : B y % 2 = 0) (h' : 0 < m x' w) : B w % 2 = 0 := by
  apply Classical.byContradiction
  intro odd
  have a := f.adj x y h
  have b' := f.adj x' w h'
  have ne : x ≠ y := fun e => G.irrefl x (by rw [← e] at a; exact a)
  have ney : x' ≠ y := fun e => G.irrefl x' (by rw [← e] at a'; exact a')
  have new : x' ≠ w := fun e => G.irrefl x' (by rw [← e] at b'; exact b')
  have xr : x ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have xr' : x' ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have wr : w ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have wy : w ≠ y := fun e => by rw [← e] at ey; omega
  have le : ∀ u v, addArcs (arc x y 1) (arc x' w 1) u v ≤ m u v := by
    intro u v
    have q := arc_le (k:=1) h u v
    have q' := arc_le (k:=1) h' u v
    unfold addArcs
    by_cases k : 0 < arc x y 1 u v
    · have : arc x' w 1 u v = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro k'
        exact ne' ((arc_pos k').1.symm.trans (arc_pos k).1)
      omega
    · omega
  refine s.no (m0:=minus m (addArcs (arc x y 1) (arc x' w 1)))
    (m1:=addArcs (addArcs (arc x y 1) (arc x' w 1)) (arc x' y 1)) ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v q; exact f.adj u v (by unfold minus at q; omega)
  · intro u v q
    by_cases k : 0 < addArcs (arc x y 1) (arc x' w 1) u v
    · exact f.adj u v (by have := le u v; omega)
    · obtain ⟨e,e'⟩ := arc_pos (show 0 < arc x' y 1 u v by unfold addArcs at q k; omega)
      rw [e,e']; exact a'
  · intro b; have := f.stop b; unfold minus; omega
  · intro b; unfold addArcs arc
    rw [if_neg (fun e => xr e.1.symm),if_neg (fun e => xr' e.1.symm),if_neg (fun e => xr' e.1.symm)]
  · have := f.hit
    have i := into_minus (G:=G) le r
    rw [into_addArcs,into_addArcs,into_arc,into_arc,into_arc]
    rw [into_addArcs,into_arc,into_arc] at i
    simp only [if_neg (Ne.symm yr),if_neg (Ne.symm wr)] at *
    omega
  all_goals
    intro v vr
    have b := f.bal v vr
    have o := out_minus (G:=G) le v
    have i := into_minus (G:=G) le v
    simp only [outOf_addArcs,into_addArcs,out_arc,into_arc] at o i ⊢
    by_cases e : v = x
    · subst e
      by_cases xw : v = w
      · subst xw; simp only [if_true,if_neg ne,if_neg (Ne.symm ne')] at *; omega
      · simp only [if_true,if_neg ne,if_neg (Ne.symm ne'),if_neg xw] at *; omega
    by_cases e' : v = y
    · subst e'
      simp only [if_true,if_neg e,if_neg (Ne.symm ney),if_neg (Ne.symm wy)] at *; omega
    by_cases e'' : v = x'
    · subst e''
      simp only [if_true,if_neg e,if_neg e',if_neg new] at *; omega
    by_cases e3 : v = w
    · subst e3
      simp only [if_true,if_neg e,if_neg e',if_neg e''] at *; omega
    simp only [if_neg e,if_neg e',if_neg e'',if_neg e3] at *; omega

/-- **Exchange.** If the extra pebble at `x` is used together with an arrival at `x` that starts
    at another pile next to the target of `x`, the arrival can be sent there directly. -/
theorem Near1.no_arrival (f : Near1 G r A B x m) (s : Short G r A B p) (h : 0 < m x y)
    {u : V} (a' : G.adj u y) (path : PathTo m u x) (yr : y ≠ r) : False := by
  have a := f.adj x y h
  have ne : x ≠ y := fun e => G.irrefl x (by rw [← e] at a; exact a)
  have neu : u ≠ y := fun e => G.irrefl u (by rw [← e] at a'; exact a')
  have ux : u ≠ x := fun e => PathTo.irrefl f.src (by rw [e] at path; exact path)
  have xr : x ≠ r := fun e => by have := f.stop y; rw [← e] at this; omega
  have ur : u ≠ r := fun e => by
    have := path.out_pos (G:=G); rw [e,no_out f.stop] at this; omega
  obtain ⟨l,L,le⟩ := lane_of_path f.src f.adj path
  have lxy : l x y = 0 := by
    have := le_out (G:=G) l x y; rw [L.stop] at this; omega
  have le' : ∀ a b, addArcs l (arc x y 1) a b ≤ m a b := by
    intro c d
    unfold addArcs arc
    have := le c d
    by_cases e : c = x ∧ d = y
    · rw [if_pos e,e.1,e.2,lxy]; omega
    · rw [if_neg e]; omega
  refine s.no (m0:=addArcs (minus m (addArcs l (arc x y 1))) (arc u y 1)) (m1:=fun _ _ => 0)
    ⟨?_,fun _ _ q => absurd q (by omega),?_,fun _ => rfl,?_,?_,?_⟩
  · intro c d q
    by_cases k : 0 < arc u y 1 c d
    · obtain ⟨e,e'⟩ := arc_pos k; rw [e,e']; exact a'
    · exact f.adj c d (by unfold addArcs minus at q; omega)
  · intro b; have := f.stop b; unfold addArcs minus arc; rw [if_neg (fun e => ur e.1.symm)]; omega
  · have := f.hit
    have i := into_minus (G:=G) le' r
    have q := L.bal r
    have q' : outOf G l r = 0 := no_out (fun b => by have := le r b; have := f.stop b; omega)
    simp only [into_addArcs,into_arc,if_neg (Ne.symm yr),if_neg (Ne.symm xr),if_neg (Ne.symm ur)] at *
    omega
  all_goals
    intro v vr
    have b := f.bal v vr
    have o := out_minus (G:=G) le' v
    have i := into_minus (G:=G) le' v
    have q := L.bal v
    have o0 : outOf G (fun _ _ => 0) v = 0 := no_out (fun _ => rfl)
    have i0 : into G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    rw [o0,i0]
    simp only [outOf_addArcs,into_addArcs,out_arc,into_arc] at o i ⊢
    by_cases e : v = x
    · subst e
      have := L.stop
      simp only [if_true,if_neg ne,if_neg (Ne.symm ux)] at *; omega
    by_cases e' : v = y
    · subst e'
      simp only [if_true,if_neg e,if_neg (Ne.symm neu)] at *; omega
    by_cases e'' : v = u
    · subst e''
      simp only [if_true,if_neg e,if_neg e'] at *; omega
    simp only [if_neg e,if_neg e',if_neg e''] at *; omega
end Seven
