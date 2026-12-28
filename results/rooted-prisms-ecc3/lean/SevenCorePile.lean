import SevenCoreStar

/-! # One pile

In a loss one pebble short whose receiver has no pair, if all donor pairs sit next to one common
even site then they sit on one site, and `A + floor(B/2)` is odd there. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Every arrival in an acyclic flow comes from a source. -/
theorem source_of_into {m : Arcs V} (src : Sourced G m) {v : V} (h : 0 < into G m v) :
    ∃ u, PathTo m u v ∧ into G m u = 0 := by
  classical
  obtain ⟨b,hb⟩ := of_into h
  obtain ⟨a,c,q,z⟩ := src (upFlow m v) (upFlow_le m v) ⟨b,v,by unfold upFlow; rw [if_pos (Or.inl rfl)]; exact hb⟩
  refine ⟨a,?_,upFlow_source_is_source q z⟩
  unfold upFlow at q
  by_cases e : c = v ∨ PathTo m c v
  · rw [if_pos e] at q
    rcases e with e | e
    · rw [← e]; exact .edge q
    · exact .step q e
  · rw [if_neg e] at q; omega

/-- A path from a site with a single target passes the target. -/
theorem PathTo.via {m : Arcs V} {u b y : V} (h : PathTo m u b) (only : ∀ w, 0 < m u w → w = y) :
    b = y ∨ PathTo m y b := by
  cases h with
  | edge q => exact Or.inl (only _ q)
  | step q t => rw [only _ q] at t; exact Or.inr t

/-- All donor pairs sit next to `y`, which is empty in the donor, and to no other even site. -/
structure Star (G : Graph V) (r : V) (B : Board V) (y : V) : Prop where
  yr : y ≠ r
  y0 : B y = 0
  near : ∀ x, 2 ≤ B x → G.adj x y
  only : ∀ x w, 2 ≤ B x → G.adj x w → B w % 2 = 0 → w = y

variable {A B : Board V} {p : Nat} {m : Arcs V} {x x' y z w v u : V}

theorem Near1.to_star (f : Near1 G r A B x m) (s : Short G r A B p) (t : Star G r B y)
    (px : 2 ≤ B x) : (∀ w, 0 < m x w → w = y) ∧ 0 < m x y := by
  have only : ∀ w, 0 < m x w → w = y := fun w h => t.only x w px (f.adj x w h) (f.even s px h)
  refine ⟨only,?_⟩
  obtain ⟨b,hb⟩ := of_out (G:=G) (m:=m) (a:=x) (by have := f.tight s; omega)
  rw [← only b hb]; exact hb

/-- With no receiver pair, sources of the flow are donor pair sites. -/
theorem Near1.source (f : Near1 G r A B x m) (one : ∀ v, A v ≤ 1) (px : 2 ≤ B x)
    (h : PathTo m u v) (z : into G m u = 0) : 2 ≤ B u ∧ (u ≠ x → 2 ≤ A u + B u / 2) := by
  have o := h.out_pos (G:=G)
  have ur : u ≠ r := fun e => by rw [e,no_out f.stop] at o; omega
  have b := f.bal u ur
  have := one u
  by_cases e : u = x
  · rw [e]; exact ⟨px,fun q => absurd rfl q⟩
  · rw [if_neg e] at b; exact ⟨by omega,fun _ => by omega⟩

theorem Star.odd (t : Star G r B y) (s : Short G r A B p) (one : ∀ v, A v ≤ 1)
    (px : 2 ≤ B x) : (A x + B x / 2) % 2 = 1 := by
  have xr : x ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  obtain ⟨m,f⟩ := s.flow xr
  obtain ⟨_,h⟩ := f.to_star s t px
  have z : into G m x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro q
    obtain ⟨u,path,zero⟩ := source_of_into f.src q
    exact f.no_arrival s h (t.near u (f.source one px path zero).1) path t.yr
  have := f.tight s
  omega

theorem Star.small (t : Star G r B y) (s : Short G r A B p) (one : ∀ v, A v ≤ 1)
    (px : 2 ≤ B x) (px' : 2 ≤ B x') (ne : x' ≠ x) : B x' < 4 := by
  apply Nat.lt_of_not_ge
  intro big
  have xr : x ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  obtain ⟨m,f⟩ := s.flow xr
  obtain ⟨only,h⟩ := f.to_star s t px
  have ti := f.tight_other s px px' ne h (t.near x' px') t.yr
  have od := t.odd s one px'
  obtain ⟨u,path,zero⟩ := source_of_into f.src (v:=x') (by omega)
  have ey : B y % 2 = 0 := by rw [t.y0]
  have uonly : ∀ w, 0 < m u w → w = y := by
    by_cases e : u = x
    · rw [e]; exact only
    obtain ⟨pu,lu⟩ := f.source one px path zero
    have := t.odd s one pu
    have := lu e
    have := one u
    intro w hw
    exact t.only u w pu (f.adj u w hw)
      (f.even_other s px (by omega) e h (t.near u pu) t.yr ey hw)
  have back : PathTo m y x' := by
    rcases path.via uonly with e | e
    · rw [e,t.y0] at px'; omega
    · exact e
  obtain ⟨b,hb⟩ := of_out (G:=G) (m:=m) (a:=x') (by omega)
  have : b = y := t.only x' b px' (f.adj x' b hb)
    (f.even_other s px big ne h (t.near x' px') t.yr ey hb)
  rw [this] at hb
  exact PathTo.irrefl f.src (back.trans (.edge hb))

/-- **One pile.** -/
theorem Star.single (t : Star G r B y) (s : Short G r A B p) (one : ∀ v, A v ≤ 1)
    (big : 2 * p ≤ mass G A + mass G B) (px : 2 ≤ B x) (px' : 2 ≤ B x') : x' = x := by
  apply Classical.byContradiction
  intro ne
  have less : ∀ v, 2 ≤ B v → B v < 4 := by
    intro v pv
    by_cases e : v = x
    · rw [e]; exact t.small s one px' px (Ne.symm ne)
    · exact t.small s one px pv e
  have low : ∀ v, addBoard A (halfFloor B) v ≤ ones r v := by
    intro v
    have a := one v
    unfold addBoard halfFloor ones
    by_cases e : v = r
    · rw [e,s.ar,s.br]; simp
    rw [if_neg e]
    by_cases pv : 2 ≤ B v
    · have := less v pv; have := t.odd s one pv; omega
    · omega
  refine s.bad (full s.up ?_ big)
  intro v vr
  apply Classical.byContradiction
  intro no
  have lt := total_lt (xs:=G.verts) (fun v _ => low v) (G.complete v) (by
    unfold addBoard halfFloor ones; rw [if_neg vr]; omega)
  have e1 : total G.verts (addBoard A (halfFloor B)) = mass G A + pairSum G B := mass_add G A _
  have e2 := mass_ones (G:=G) (r:=r)
  have e3 := order_le s.up
  have := s.size
  have e4 : total G.verts (ones r) = mass G (ones r) := rfl
  omega
end Seven
