import SevenCoreMain

/-! # The unspent pair

If a winning flow of `A + floor(B/2)` plus one pebble at `z` leaves a donor pair at `x`, and odd
donor sites join `x` to `z`, then that pair brings the extra pebble. So in a loss every such pile
is spent. With one pile this makes every odd site reached from the pile occupied in both layers.
No bound on the number of pairs, no distance or connectivity hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
variable {A B : Board V} {p : Nat} {m : Arcs V} {x z u v : V}

/-- **Unspent pair.** -/
theorem Near1.spent (f : Near1 G r A B z m) (s : Short G r A B p) (px : 2 ≤ B x) (xz : x ≠ z)
    (oz : B z % 2 = 1) (way : Way G (fun c => B c % 2 = 1) z x) :
    A x + B x / 2 + into G m x ≤ 2 * outOf G m x := by
  apply Classical.byContradiction
  intro spare
  have br := s.br
  have xr : x ≠ r := fun e => by rw [e,br] at px; omega
  have zr : z ≠ r := fun e => by rw [e,br] at oz; omega
  obtain ⟨l,L⟩ := way.lane xz
  have le := L.ends xz; have ls := L.start; have lt := L.stop
  refine s.no (m0:=m) (m1:=l) ⟨f.adj,L.adj,f.stop,
    L.stop_row xr.symm (fun q => by rw [br] at q; omega),?_,?_,?_⟩
  · have := f.hit; omega
  all_goals
    intro c cr
    have b := f.bal c cr
    by_cases cx : c = x
    · subst cx; rw [if_neg xz] at b; omega
    by_cases cz : c = z
    · subst cz; rw [if_pos rfl] at b; omega
    rw [if_neg cz] at b
    have q := L.mid cx cz
    by_cases o : 0 < outOf G l c
    · have := q.2.2 o; omega
    · omega

/-- With one donor pile and no receiver pair, nothing arrives at the pile. -/
theorem Near1.lone (f : Near1 G r A B z m) (one : ∀ v, A v ≤ 1) (uniq : ∀ v, 2 ≤ B v → v = x)
    (h : z = x ∨ A z + B z / 2 = 0) : into G m x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro q
  obtain ⟨u,path,zero⟩ := source_of_into f.src q
  have o := path.out_pos (G:=G)
  have ur : u ≠ r := fun e => by rw [e,no_out f.stop] at o; omega
  have b := f.bal u ur
  have a := one u
  have ux : u ≠ x := fun e => PathTo.irrefl f.src (by rw [e] at path; exact path)
  have low : ¬ 2 ≤ B u := fun q => ux (uniq u q)
  by_cases e : u = z
  · rw [if_pos e] at b
    rcases h with h | h
    · exact ux (e.trans h)
    · rw [← e] at h; omega
  · rw [if_neg e] at b; omega

/-- **One pile.** `A + floor(B/2)` is odd on it. -/
theorem lone_odd (s : Short G r A B p) (one : ∀ v, A v ≤ 1) (uniq : ∀ v, 2 ≤ B v → v = x)
    (px : 2 ≤ B x) : (A x + B x / 2) % 2 = 1 := by
  have xr : x ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  obtain ⟨m,f⟩ := s.flow xr
  have := f.lone one uniq (Or.inl rfl)
  have := f.tight s
  omega

/-- **One pile.** Every odd site reached from it along odd donor sites is occupied in both layers. -/
theorem lone_full (s : Short G r A B p) (one : ∀ v, A v ≤ 1) (uniq : ∀ v, 2 ≤ B v → v = x)
    (px : 2 ≤ B x) (xz : x ≠ z) (oz : B z % 2 = 1)
    (way : Way G (fun c => B c % 2 = 1) z x) : A z = 1 ∧ B z = 1 := by
  have low : ¬ 2 ≤ B z := fun q => xz (uniq z q).symm
  refine ⟨?_,by omega⟩
  apply Classical.byContradiction
  intro no
  have a := one z
  have xr : x ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  have zr : z ≠ r := fun e => by have := s.br; rw [← e] at this; omega
  obtain ⟨m,f⟩ := s.flow zr
  have i := f.lone one uniq (Or.inr (by omega))
  have q := f.spent s px xz oz way
  have b := f.bal x xr
  rw [if_neg xz] at b
  have := lone_odd s one uniq px
  omega

/-- In a smallest counterexample such sites are not next to the root. -/
theorem lone_far (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (s : Short G r A B (piRooted G c r 1)) (one : ∀ v, A v ≤ 1) (uniq : ∀ v, 2 ≤ B v → v = x)
    (px : 2 ≤ B x) (xz : x ≠ z) (oz : B z % 2 = 1)
    (way : Way G (fun c => B c % 2 = 1) z x) : ¬ G.adj z r := by
  intro a
  have q := lone_full s one uniq px xz oz way
  have := minimal_D1_sum_le_one d hk below big s.bad a
  omega
end Seven
#print axioms Seven.Near1.spent
#print axioms Seven.lone_odd
#print axioms Seven.lone_full
#print axioms Seven.lone_far
