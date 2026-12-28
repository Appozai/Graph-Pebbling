import PairedSwap
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

variable (sz : A.order=2*k+s) (lo : 1 ≤ s) (hi : s < k) (wide : k ≤ 2*s)

include K sz hi in
theorem first (r : V) : ∃ g,G.adj r g := by
  have c := outside K r r
  have : mass A (outer K r r)=0 := total_zero_of_all_zero (by intro i _;simp [outer])
  obtain ⟨B,u,m⟩ := trim_board A (available K r r) k (by omega)
  obtain ⟨g,_,a,_⟩ := realize K u m
  exact ⟨g,a⟩

include sz hi in
theorem positive (a : G.adj r g) : 0 < mass G (partners K r g) := by
  obtain ⟨D,b,m⟩ := trim_board A (K.set g) s (by rw [K.size];omega)
  obtain ⟨h,c,d⟩ := gate_of K sz (r:=r) (D:=D) (by
    intro i;have := (K.edge _ _).mp a i;have := K.bit g i;have := b i;dsimp;omega) m
  have j : together K r g h := by
    refine ⟨a,c,?_⟩
    intro i;have := b i;have := congrFun d i;unfold available at this;omega
  have t := le_total_of_mem (f:=partners K r g) (G.complete h)
  change partners K r g h ≤ mass G _ at t
  rw [show partners K r g h=1 by simp [partners,j]] at t;omega

include wide in
theorem mixing (r : V) : Nonempty (Mix (rooms K sz lo hi r)) := by
  obtain ⟨g,a⟩ := first K sz hi r
  refine ⟨⟨partners K r,mass G (partners K r g),positive K sz hi a,?_,
    fun _ e => regular K e a,?_⟩⟩
  · intro i j
    have e : together K r i j ↔ together K r j i := ⟨reversePair K,reversePair K⟩
    simp [partners,e]
  intro i j u
  have q : together K r i j := by
    apply Classical.byContradiction;intro t;exact u (by simp [partners,t])
  exact ⟨q.1,q.2.1,link K sz lo hi wide q⟩

theorem path_of_routes {L : Rooms G r} (w : Serving L) (x : V) :
    ∃ n, WalkLen G x r n := by
  by_cases p : x=r
  · subst x;exact ⟨0,.refl _⟩
  rcases w x p with ⟨g,⟨a,d⟩|t⟩|⟨g,_,_,⟨a,_,b|⟨y,_,_,u,_,q,_⟩⟩,_⟩
  · subst x;exact ⟨1,.step (G.symm a) (.refl _)⟩
  · obtain ⟨a,b,_⟩ := L.valid t
    exact ⟨2,.step b (.step (G.symm a) (.refl _))⟩
  · exact ⟨2,.step b (.step (G.symm a) (.refl _))⟩
  exact ⟨3,.step q (.step (L.valid u).2.1 (.step (G.symm a) (.refl _)))⟩

include K in
theorem five_halves (bound : 5*k ≤ 2*A.order) (pos : 1 ≤ k) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ r, HasExactRootedPrice G r 1 G.order := by
  by_cases u : 3*k ≤ A.order+1
  · exact kneser_order K u pos
  let t := A.order-2*k
  have sz' : A.order=2*k+t := by unfold t;omega
  have lo' : 1 ≤ t := by omega
  have hi' : t < k := by omega
  have wide' : k ≤ 2*t := by omega
  have route := routes K sz' lo' hi' wide'
  have c : Connected G := fun x r => path_of_routes (route r) x
  have upper : HasUpperPrice G G.order := by
    intro r
    obtain ⟨M⟩ := mixing K sz' lo' hi' wide' r
    exact paired_price M (route r)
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
