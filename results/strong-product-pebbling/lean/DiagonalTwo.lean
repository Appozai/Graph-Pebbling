import DiagonalStack
import NeighbourBypass
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

open Prepub.Charge
theorem witness (d : Dia G) (x y : V) : ∃ z, Near G x z ∧ Near G y z := by
  by_cases e : Near G x y
  · exact ⟨y,e,.inl rfl⟩
  obtain ⟨z,l,t⟩ := d x y (fun u => e (.inl u)) (fun u => e (.inr u))
  exact ⟨z,.inr l,.inr t⟩

theorem coord (e : (Strong G H).adj (x,i) (y,j)) : Near G x y ∧ Near H i j := by
  rcases e with (⟨u,v⟩|⟨u,v⟩)|⟨u,v⟩
  · exact ⟨.inl u,.inr v⟩
  · exact ⟨.inr v,.inl u⟩
  exact ⟨.inr u,.inr v⟩

theorem common {z : V} (e : ¬ Near G x y) (a : Near G x z) (b : Near G y z) :
    Common G x y z :=
  ⟨a.resolve_left (fun q => e (q.symm ▸ reverse b)),
    b.resolve_left (fun q => e (q.symm ▸ a))⟩

theorem twice (a : Dia G) (b : Dia H) : Dia (Strong G H) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ p q
  obtain ⟨u,g,f⟩ := witness a x y
  obtain ⟨v,t,k⟩ := witness b i j
  have z := common (fun e => e.elim p q) (lift_near g t) (lift_near f k)
  exact ⟨(u,v),z⟩

theorem alternate (g : Connected G) (n : 2 ≤ G.order) (x y : V) (h : Near G x y) :
    ∃ z, z ≠ x ∧ Near G x z ∧ Near G y z := by
  rcases h with rfl|e
  · have u : ∃ y, x ≠ y := by
      apply Classical.byContradiction;intro no
      have t : leBoard (fun _ => 1) (single x 1) := by
        intro v;have : x=v := Classical.byContradiction (fun z => no ⟨v,z⟩)
        simp [single,this]
      have m := mass_mono G t
      rw [mass_single] at m
      simp only [mass,total_const,Nat.mul_one] at m
      unfold Graph.order at n;omega
    obtain ⟨z,nz⟩ := u
    obtain ⟨_,w⟩ := g x z
    cases w with
    | refl => exact False.elim (nz rfl)
    | @step _ v _ _ q _ =>
      exact ⟨v,by intro e;subst v;exact G.irrefl _ q,.inr q,.inr q⟩
  exact ⟨y,by intro t;subst y;exact G.irrefl _ e,.inr e,.inl rfl⟩

theorem bypass (g : Connected G) (b : Connected H) (ng : 2 ≤ G.order) (mh : 2 ≤ H.order)
    (a : Dia G) (d : Dia H) (r : V) (s : W) : Bypass (Strong G H) (r,s) := by
  rintro ⟨x,i⟩ ne no narrow
  have far : ¬ Near (Strong G H) (r,s) (x,i) :=
    fun e => (reverse e).elim ne no
  obtain ⟨u,l,t⟩ := witness a r x
  obtain ⟨v,c,f⟩ := witness d s i
  have gx : ¬ Near G r x := by
    intro q
    obtain ⟨y,n,k,w⟩ := alternate g ng r x q
    exact narrow ⟨(y,v),(r,v),fun m => n (congrArg Prod.fst m),
      common far (lift_near k c) (lift_near w f),
      common far (lift_near (.inl rfl) c) (lift_near (reverse q) f)⟩
  have hi : ¬ Near H s i := by
    intro q
    obtain ⟨j,n,k,w⟩ := alternate b mh s i q
    exact narrow ⟨(u,j),(u,s),fun m => n (congrArg Prod.snd m),
      common far (lift_near l k) (lift_near t w),
      common far (lift_near l (.inl rfl)) (lift_near t (reverse q))⟩
  obtain ⟨ru,xu⟩ := common gx l t
  obtain ⟨sv,iv⟩ := common hi c f
  refine ⟨(u,i),(x,v),?_,.inl (.inr ⟨rfl,xu⟩),.inl (.inl ⟨rfl,iv⟩),?_,?_,
    fun e => hi (coord e).2,fun e => gx (coord e).1,?_,?_⟩
  · intro q;have p : u=x := congrArg Prod.fst q;subst u;exact G.irrefl _ xu
  · exact fun q => hi (.inl (congrArg Prod.snd q.symm))
  · exact fun q => gx (.inl (congrArg Prod.fst q.symm))
  · exact ⟨(r,v),⟨.inl (.inl ⟨rfl,sv⟩),.inr ⟨G.symm ru,iv⟩⟩,
      fun e => gx (reverse (coord e).1)⟩
  exact ⟨(u,s),⟨.inl (.inr ⟨rfl,ru⟩),.inr ⟨xu,H.symm sv⟩⟩,
    fun e => hi (reverse (coord e).2)⟩

theorem small_diameter (g : Connected G) (b : Connected H) (ng : 2 ≤ G.order) (mh : 2 ≤ H.order)
    (a : Dia G) (d : Dia H) (r : V) (s : W) :
    piK (Strong G H) (sc g b) 1 = G.order*H.order ∧
    piRooted (Strong G H) (sc g b) (r,s) 1 = G.order*H.order := by
  have u : HasGlobalKUpper (Strong G H) 1 (Strong G H).order := by
    rintro ⟨x,i⟩ D w
    exact win (twice a d) (bypass g b ng mh a d x i) w
  have z := piK_le_of_upper _ (sc g b) 1 u
  have y := piRooted_ge_order _ (sc g b) (r,s)
  have := piRooted_le_piK _ (sc g b) (r,s) 1
  rw [size] at z y
  constructor <;> omega
end Prepub.Diagonal
