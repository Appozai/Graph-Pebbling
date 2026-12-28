import ClonePrice
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Clone
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D : Board V}
    {U W : Board (Option V)} {k t : Nat}

variable [DecidableEq V]

def split (x : V) (D : Board V) : Board (Option V) := extend (decAt D x) 1

theorem preserve (G : Graph V) (rep : 2 ≤ D x) :
    mass (graph G x) (split x D) = mass G D := by
  unfold split; rw [weigh]
  have := mass_decAt G (B:=D) (v:=x) (by omega); omega

theorem increase (G : Graph V) (rep : 2 ≤ D x) :
    supportSize (graph G x) (split x D) = supportSize G D + 1 := by
  have m : marks (split x D) = extend (marks (decAt D x)) 1 := by
    funext i; cases i <;> rfl
  rw [← marks_count,m,weigh,marks_count]
  have a : supportSize G (decAt D x) = supportSize G D := credit_repeat G true rep
  omega

omit [DecidableEq V] in
theorem more (G : Graph V) (x : V) : (graph G x).order = G.order + 1 := by
  simp [Graph.order,graph]

theorem price_down (h : Connected G) (rep : 2 ≤ D x) :
    piDist G h D ≤ piDist (graph G x) (connected h x) (split x D) := by
  apply piDist_le_of_upper
  intro C money
  have w := (piDist_spec _ (connected h x) (split x D)).1 (extend C 0)
    (by rw [weigh]; omega)
  have a := project w
  rw [show addBoard (decAt D x) (single x 1) = D by
    funext i; by_cases e:i=x <;> simp [addBoard,single,decAt,e] <;> omega] at a
  exact a

/-- Every demand has a 0-1 realization at unchanged mass, without
    decreasing its distributed price. At fixed demand mass
    the gap to the strong bound can only increase under this splitting. -/
theorem distinct_realization :
    ∀ {V : Type} [DecidableEq V] {G : Graph V} (h : Connected G) (D : Board V),
      2 ≤ G.order → 0 < mass G D →
      ∃ (W : Type) (_ : DecidableEq W) (H : Graph W) (g : Connected H) (E : Board W),
        (∀ i, E i ≤ 1) ∧ mass H E = mass G D ∧
        H.order + supportSize G D = G.order + mass G D ∧
        piDist G h D ≤ piDist H g E ∧
        piK H g (mass H E) + supportSize G D ≤ piK G h (mass G D) + mass G D := by
  intro V inst G h D ord pos
  induction size : mass G D - supportSize G D using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases a : ∀ i, D i ≤ 1
    · have m : mass G D = supportSize G D := by
        rw [← marks_count]
        apply total_congr; intro i _
        have := a i; simp [marks]; split <;> omega
      exact ⟨V,inst,G,h,D,a,rfl,by omega,Nat.le_refl _,by omega⟩
    obtain ⟨x,r⟩ : ∃ x, 2 ≤ D x := by
      apply Classical.byContradiction; intro no
      exact a (fun i => Nat.le_of_not_gt fun p => no ⟨i,p⟩)
    have m := preserve G r
    have s := increase G r
    have o := more G x
    have l := (TargetSaving.size _ _ (show 0 < mass (graph G x) (split x D) by omega)).2.2
    obtain ⟨W,i,H,g,E,b,c,d,e,f⟩ := ih _ (show mass (graph G x) (split x D) -
      supportSize (graph G x) (split x D) < n by omega)
      (connected h x) (split x D) (by omega) (by omega) rfl
    have q := price h ord x (mass G D)
    rw [m] at f
    exact ⟨W,i,H,g,E,b,c.trans m,by omega,Nat.le_trans (price_down h r) e,by omega⟩

end Prepub.Clone
