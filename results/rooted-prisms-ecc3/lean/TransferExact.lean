import TransferStep
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.CrossingCut
variable {V : Type} [DecidableEq V] {G : Graph V} {B E T : Board V} {x y : V} {k : Nat}
set_option maxHeartbeats 1600000

omit [DecidableEq V] in
theorem prepend (m : ZeroLossStep G B E) {F : Board V} (p : ZeroLossReach G E F) :
    ZeroLossReach G B F := by
  induction p with
  | refl => exact .tail (.refl _) m
  | tail _ s ih => exact .tail ih s

theorem realize (h : Fits G B T k) : Supplied G B T k := by
  induction hn : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases more : ∃ x, T x < halfFloor B x
    · obtain ⟨x,p⟩ := more
      by_cases active : ∃ c : Cut G, Tight B T k c ∧ c.a x = false
      · obtain ⟨D,s,v⟩ := advance h p active
        have i := step_mass _ (zeroLossStep_is_step s)
        obtain ⟨F,Z,path,l,w⟩ := ih _ (show mass G D < n by omega) v rfl
        exact ⟨F,Z,prepend s path,l,w⟩
      obtain ⟨D,sub,i,v⟩ := discard h p active
      obtain ⟨F,Z,path,l,w⟩ := ih _ (show mass G D < n by omega) v rfl
      obtain ⟨U,a,q⟩ := ZeroLift.lift sub path
      refine ⟨U,Z,a,l,?_⟩
      intro j
      exact Nat.le_trans (w j) (Nat.add_le_add_right (Nat.div_le_div_right (q j)) _)
    let Z := fun i => T i - halfFloor B i
    have e : addBoard (halfFloor B) Z = T := by
      funext i
      have : ¬ T i < halfFloor B i := fun q => more ⟨i,q⟩
      unfold addBoard Z; omega
    have m := mass_add G (halfFloor B) Z
    rw [e] at m
    have b := all_sites h
    exact ⟨B,Z,.refl _,by omega,by rw [e]; exact leBoard_refl _⟩

/-- Exact integer min-max test, allowing k freely positioned extra units. -/
theorem exact_test : Supplied G B T k ↔ Fits G B T k := ⟨necessary,realize⟩

theorem exact_zero :
    (∃ E, ZeroLossReach G B E ∧ leBoard T (halfFloor E)) ↔
      ∀ c : Cut G, load c T ≤ bound c B := by
  constructor
  · rintro ⟨D,w,l⟩ c
    have a := load_mono c l
    have b := limit w c
    unfold bound at *
    omega
  intro h
  obtain ⟨D,Z,w,l,a⟩ := realize (k:=0) h
  refine ⟨D,w,?_⟩
  intro z
  have i := a z
  have q := le_total_of_mem (f:=Z) (G.complete z)
  unfold addBoard at i
  unfold mass at l
  omega

/-- If k is the least extra allocation, k is attained by a single cut. -/
theorem optimum (h : Supplied G B T k)
    (m : ∀ l, l < k → ¬ Supplied G B T l) :
    ∃ c : Cut G, Tight B T k c := by
  by_cases z : k = 0
  · subst k
    have a : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
    exact ⟨⟨fun _ => true,fun _ => true,by simp⟩,
      by simp [Tight,load,bound,part,outside,mid,a]⟩
  apply Classical.byContradiction
  intro no
  apply m (k-1) (by omega)
  apply realize
  intro c
  have t := necessary h c
  have r : load c T ≠ bound c B + k := fun e => no ⟨c,e⟩
  omega

def need (A W : Board V) : Board V := fun i => W i - A i

theorem receiver (r : V) (A B : Board V) :
    ZeroLift.Wins G r A B ↔
    ∃ W, Solves G W r ∧ ∀ c : Cut G, load c (need A W) ≤ bound c B := by
  constructor
  · rintro ⟨D,path,hit⟩
    refine ⟨_,hit,exact_zero.mp ⟨D,path,?_⟩⟩
    intro x; unfold need addBoard; omega
  rintro ⟨W,s,ok⟩
  obtain ⟨D,w,l⟩ := exact_zero.mpr ok
  refine ⟨D,w,solves_mono _ ?_ s⟩
  intro x
  have a := l x
  unfold need at a
  unfold addBoard; omega

end Prepub.CrossingCut
