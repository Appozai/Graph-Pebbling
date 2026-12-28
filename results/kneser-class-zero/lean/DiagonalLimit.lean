import DiagonalTwo
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

open Prepub.Charge

theorem swap_step {p q : V × W} (e : (Strong G H).adj p q) :
    (Strong H G).adj p.swap q.swap := by
  rcases e with (⟨x,y⟩|⟨x,y⟩)|⟨x,y⟩
  · exact .inl (.inr ⟨x,y⟩)
  · exact .inl (.inl ⟨x,y⟩)
  exact .inr ⟨y,x⟩

def swap (G : Graph V) (H : Graph W) : GraphIso (Strong G H) (Strong H G) :=
  ⟨Prod.swap,Prod.swap,fun _ => rfl,fun _ => rfl,swap_step,swap_step⟩

theorem commute (g : Connected G) (b : Connected H) (r : V) (s : W) (k : Nat) :
    piRooted (Strong G H) (sc g b) (r,s) k ≤ piRooted (Strong H G) (sc b g) (s,r) k := by
  apply piRooted_le_of_upper
  intro D u
  let e := swap G H
  have t := (piRooted_spec _ (sc b g) (s,r) k).1 (e.mapBoard D) (by rw [e.mapBoard_mass];exact u)
  have m := e.symm.map_delivers t
  have eq : e.symm.mapBoard (e.mapBoard D) = D := rfl
  rw [eq] at m;exact m

theorem hub (x : V) (a : ∀ v, Near G v x) (r : V) : Meet G r :=
  fun u v => ⟨x,a u,a v,reverse (a r)⟩

theorem defect (h : ¬ Meet G r) :
    ∃ x y, ∀ z, Near G x z → Near G y z → ¬Near G z r := by
  apply Classical.byContradiction; intro no
  refine h (fun x y => ?_)
  apply Classical.byContradiction;intro n
  exact no ⟨x,y,fun z a b c => n ⟨z,a,b,c⟩⟩

theorem necessary (g : Connected G) (b : Connected H) (ng : 2 ≤ G.order) (mh : 2 ≤ H.order)
    (bad : piK G g 1 * piK H b 1 < piK (Strong G H) (sc g b) 1) :
    (¬ Dia G ∨ ¬ Dia H) ∧
    ∃ r s, piK G g 1 * piK H b 1 < piRooted (Strong G H) (sc g b) (r,s) 1 ∧
      (∃ x y, ∀ z, Near G x z → Near G y z → ¬ Near G z r) ∧
      (∃ i j, ∀ u, Near H i u → Near H j u → ¬ Near H u s) := by
  obtain ⟨⟨r,s⟩,D,m,l⟩ := (piK_spec _ (sc g b) 1).2 (by omega)
  have loss := piRooted_gt_of_fail _ (sc g b) (r,s) 1 l
  have p := piRooted_le_piK G g r 1
  have q := piRooted_le_piK H b s 1
  have v := Nat.mul_le_mul p q
  have w := Nat.mul_le_mul (piRooted_ge_order G g r) (piRooted_ge_order H b s)
  refine ⟨?_,r,s,by omega,defect ?_,defect ?_⟩
  · by_cases a : Dia G
    · exact .inr fun d => by have := (small_diameter g b ng mh a d r s).1;omega
    exact .inl a
  · intro h;have := rooted_product g b h s;omega
  intro h
  have c := commute g b r s 1
  have d := rooted_product b g h r
  rw [Nat.mul_comm] at d;omega
end Prepub.Diagonal
