import BridgeRange
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

variable {y : V} {d : Nat}

theorem step_interval (r : V) (q : G.adj x y) :
    k ≤ mass A (outer K r x)+mass A (outer K r y) ∧
    mass A (outer K r x)+mass A (outer K r y)+k ≤ A.order := by
  have sub : leBoard (addBoard (K.set x) (K.set y))
      (addBoard (addBoard (outer K r x) (outer K r y)) (K.set r)) := by
    intro i;have := (K.edge _ _).mp q i;unfold addBoard outer;omega
  have e := mass_mono A sub;rw [mass_add,mass_add,mass_add,K.size,K.size,K.size] at e
  have l : leBoard (outer K r y) (available K r x) := by
    intro i;have := (K.edge _ _).mp q i;have := K.bit y i;unfold outer available;omega
  have := mass_mono A l;have := outside K r x;omega

theorem short_walk (w : WalkLen G x r d) (m : d ≤ 3) :
    (d=0 → mass A (outer K r x)=0) ∧
    (d=1 → k ≤ mass A (outer K r x)) ∧
    (d=2 → mass A (outer K r x)+2*k ≤ A.order) ∧
    (d=3 → 3*k ≤ A.order + mass A (outer K r x)) := by
  induction w with
  | refl v =>
    have : mass A (outer K v v)=0 := total_zero_of_all_zero (by intro i _;simp [outer])
    omega
  | @step u v a n e _ ih =>
    have := ih (by omega);have := step_interval K a e;omega

theorem shell (r : V) (j : Nat) (small : j ≤ k) (enough : k+j ≤ A.order) :
    ∃ x,mass A (outer K r x)=j := by
  have h := outside K r r
  have : mass A (outer K r r)=0 := total_zero_of_all_zero (by intro i _;simp [outer])
  obtain ⟨B,b,e⟩ := trim_board A (available K r r) j (by omega)
  obtain ⟨D,u,t⟩ := trim_board A (K.set r) (k-j) (by rw [K.size];omega)
  have l (i) : addBoard B D i ≤ 1 := by
    have := u i;have := K.bit r i;have := b i;unfold available at this;unfold addBoard;omega
  obtain ⟨x,a⟩ := K.full _ l (by rw [mass_add,e,t];omega)
  have o : outer K r x=B := by
    funext i;unfold outer;rw [a];unfold addBoard
    have := u i;have := b i;unfold available at this;omega
  exact ⟨x,by rw [o,e]⟩

include K in
theorem radius_bound (big : 2*k ≤ A.order) (near : ∀ x, ∃ d, d ≤ 3 ∧ WalkLen G x r d) :
    5*k ≤ 2*A.order+1 := by
  apply Nat.le_of_not_gt;intro t
  let j := A.order-2*k+1
  obtain ⟨x,u⟩ := shell K r j (by unfold j;omega) (by unfold j;omega)
  obtain ⟨n,m,w⟩ := near x
  have := short_walk K w m
  unfold j at u;omega

include K in
theorem radius_three (pos : 1 ≤ k) (near : ∀ x, ∃ d, d ≤ 3 ∧ WalkLen G x r d) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ x, HasExactRootedPrice G x 1 G.order := by
  by_cases b : 2*k ≤ A.order
  · exact kneser_three K (radius_bound K b near) pos
  have same (x : V) : x=r := by
    obtain ⟨_,_,w⟩ := near x
    cases w with
    | refl => rfl
    | step a _ => have := step_interval K r a;omega
  have c : Connected G := by intro x y;rw [same x,same y];exact ⟨0,.refl _⟩
  have up : HasUpperPrice G G.order := by
    intro x C m
    have le : 1 ≤ G.order := by
      have t := le_total_of_mem (f:=fun _ => 1) (G.complete x)
      simpa [Graph.order,total_const] using t
    have e : mass G C=C x := by
      have eq : C=single x (C x) := by
        funext i;rw [(same i).trans (same x).symm];simp [single]
      exact (congrArg (mass G) eq).trans (mass_single G x _)
    exact ⟨C,.refl _,by omega⟩
  have exactAt (x : V) : piRooted G c x 1=G.order ∧ piK G c 1=G.order := by
    have := piRooted_ge_order G c x
    have := piRooted_le_piK G c x 1
    have := piK_le_of_upper G c 1 up
    omega
  refine ⟨c,?_,?_⟩
  · rw [←(exactAt r).2];exact piK_spec G c 1
  intro x;rw [←(exactAt x).1];exact piRooted_spec G c x 1

include K in
theorem diameter_three (pos : 1 ≤ k) (dia : HasDiam G d) (lim : d ≤ 3) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ x, HasExactRootedPrice G x 1 G.order := by
  obtain ⟨r,_,_⟩ := dia.2
  apply radius_three K (r:=r) pos
  intro x;obtain ⟨n,m,w⟩ := dia.1 x r
  exact ⟨n,by omega,w⟩
end Prepub.Paired
