import BridgeSets
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

variable (sz : A.order=2*k+s) (lo : 1 ≤ s) (hi : s < k) (two : 2 ≤ s) (odd : k=2*s+1)

include K sz lo hi two odd in
theorem boundary_upper (r : V) : HasRootedUpper G r 1 G.order := by
  obtain ⟨T,e⟩ := marking K sz lo hi two odd r
  obtain ⟨v,a⟩ := first K sz hi r
  let M : Bridges T := {
    linkAt := together K r
    d := mass G (partners K r v)
    pos := positive K sz hi a
    sym := reversePair K
    row := fun _ t => regular K t a
    valid := fun t => ⟨t.1,t.2.1,e _ _ t⟩
    via := passage K r
    free := middleFree K sz lo hi odd
    rev := reflect K
    cross := middlePath K sz lo hi odd
    narrow := otherUnique K
    cover := middleCover K sz odd
  }
  exact bridge_price M

theorem mark_paths {L : Rooms G r} (T : Marks L) (x : V) : ∃ n, WalkLen G x r n := by
  have last {g y} (a : inside L g y) : ∃ n, WalkLen G y r n := by
    rcases a with ⟨b,rfl⟩|t
    · exact ⟨1,.step (G.symm b) (.refl _)⟩
    obtain ⟨b,c,_⟩ := L.valid t
    exact ⟨2,.step c (.step (G.symm b) (.refl _))⟩
  by_cases t : x=r
  · subst x;exact ⟨0,.refl _⟩
  by_cases q : ∃ g, inside L g x
  · obtain ⟨g,b⟩ := q;exact last b
  obtain ⟨g,_,_,u,_⟩ := T.twice x ⟨t,fun i v => q ⟨i,v⟩⟩
  obtain ⟨_,_,y,f,w⟩ := T.valid u
  obtain ⟨n,l⟩ := last f
  exact ⟨n+1,.step w l⟩

include K in
theorem border (bound : 5*k ≤ 2*A.order+1) (pos : 1 ≤ k) (except : k ≠ 3 ∨ A.order ≠ 7) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ r, HasExactRootedPrice G r 1 G.order := by
  by_cases u : 5*k ≤ 2*A.order
  · exact five_halves K u pos
  by_cases dense : 3*k ≤ A.order+1
  · exact kneser_order K dense pos
  let t := A.order-2*k
  have sz' : A.order=2*k+t := by unfold t;omega
  have lo' : 1 ≤ t := by unfold t;omega
  have hi' : t < k := by omega
  have two' : 2 ≤ t := by omega
  have odd' : k=2*t+1 := by omega
  have c : Connected G := by
    intro x r
    obtain ⟨T,_⟩ := marking K sz' lo' hi' two' odd' r
    exact mark_paths T x
  have upper : HasUpperPrice G G.order := by
    intro r;exact boundary_upper K sz' lo' hi' two' odd' r
  have exactAt (r : V) : piRooted G c r 1=G.order ∧ piK G c 1=G.order := by
    have := piRooted_ge_order G c r
    have := piRooted_le_piK G c r 1
    have := piK_le_of_upper G c 1 upper
    omega
  have o : mass A (fun _ => 1)=A.order := by unfold Graph.order mass;rw [total_const,Nat.mul_one]
  obtain ⟨B,l,m⟩ := trim_board A (fun _ => 1) k (by omega)
  obtain ⟨v,_⟩ := K.full B l m
  refine ⟨c,?_,?_⟩
  · rw [←(exactAt v).2];exact piK_spec G c 1
  intro r;rw [←(exactAt r).1];exact piRooted_spec G c r 1
end Prepub.Paired
