import StackSeparator
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.Stack
open scoped Classical
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x : V} {k t m : Nat}

/-- Paper D's connectivity convention, with no appeal to a chosen minimum cut. -/
def Connectivity (G : Graph V) (k : Nat) :=
  IsKConnected G k ∧ ¬IsKConnected G (k+1)

theorem exists_connectivity (ord : 2 ≤ G.order) : ∃ k,Connectivity G k := by
  have z : IsKConnected G 0 := ⟨by omega,fun _ h => False.elim (by omega)⟩
  have aux (n : Nat) (h : ¬IsKConnected G n) : ∃ k,Connectivity G k := by
    induction n with
    | zero => exact False.elim (h z)
    | succ n ih =>
      by_cases v : IsKConnected G n
      · exact ⟨n,v,h⟩
      exact ih v
  exact aux G.order (fun h => by have := h.1;omega)

theorem optimal_cut (gap : Gap G) (conn : Connectivity G k) :
    ∃ c : Cut G, ∃ r, splits c r ∧ (removed c).length=k := by
  apply Classical.byContradiction;intro no
  apply conn.2;apply (connected_iff gap _).mpr
  intro c r s;have := lower_cut conn.1 c s
  have : (removed c).length≠k := fun e => no ⟨c,r,s,e⟩
  omega

def price (n k t : Nat) := max (n+2*t-2) (n+4*t-k-2)

/-- The lower bound needs no common-neighbour hypothesis. -/
theorem universal_lower (con : Connected G) (ord : 2 ≤ G.order) (gap : Gap G)
    (conn : Connectivity G k) (pos : 1 ≤ t) : price G.order k t ≤ piK G con t := by
  obtain ⟨c,r,⟨⟨x,a⟩,b⟩,l⟩ := optimal_cut gap conn
  have := partition c;have := sep_lower con c a b pos
  have := piK_ge_n_add_2t_sub_2 G con ord t pos
  unfold price;omega

theorem connected_upper (con : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (conn : IsKConnected G k) (pos : 1 ≤ t) : piK G con t ≤ price G.order k t := by
  apply (global_iff con ord sh pos _).mpr
  unfold price;refine ⟨by omega,?_⟩
  intro c r s;have := lower_cut conn c s;have := partition c;omega

theorem exact_stack (con : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (gap : Gap G) (conn : Connectivity G k) (pos : 1 ≤ t) :
    piK G con t = max (G.order+2*t-2) (G.order+4*t-k-2) :=
  Nat.le_antisymm (connected_upper con ord sh conn.1 pos) (universal_lower con ord gap conn pos)

theorem all_stacks (con : Connected G) (ord : 2 ≤ G.order) (sh : Shared G) (gap : Gap G) :
    ∃ k, Connectivity G k ∧ ∀ t,1 ≤ t →
      piK G con t = max (G.order+2*t-2) (G.order+4*t-k-2) := by
  obtain ⟨k,h⟩ := exists_connectivity ord
  exact ⟨k,h,fun _ q => exact_stack con ord sh gap h q⟩

theorem complete_price (con : Connected G) (ord : 2 ≤ G.order) (full : ¬Gap G)
    (pos : 1 ≤ t) : piK G con t=G.order+2*t-2 := by
  have sh : Shared G := by
    intro y x _ h _
    exact False.elim (full ⟨x,y,fun e => h (.inl e),fun e => h (.inr e)⟩)
  apply Nat.le_antisymm _ (piK_ge_n_add_2t_sub_2 G con ord t pos)
  apply (global_iff con ord sh pos _).mpr
  exact ⟨by omega,fun c r s => False.elim (complete_no_cut full c r s)⟩

theorem rooted_exact (con : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (pos : 1 ≤ t) (low : ∀ c : Cut G, splits c r → k ≤ (removed c).length)
    (wit : ∃ c : Cut G, splits c r ∧ (removed c).length=k) :
    piRooted G con r t = price G.order k t := by
  unfold price;apply Nat.le_antisymm
  · apply (root_iff con ord sh r pos _).mpr
    refine ⟨by omega,?_⟩
    intro c s;have := low c s;have := partition c;omega
  obtain ⟨c,⟨⟨x,a⟩,b⟩,p⟩ := wit
  have := sep_root con c a b pos
  have := piRooted_ge_n_add_2t_sub_2 G con ord r t pos
  have := partition c;omega

theorem exact_demand_bound (con : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (gap : Gap G) (conn : Connectivity G k) (D : Board V) (pos : 1 ≤ mass G D) :
    piDist G con D + supportSize G D ≤ price G.order k (mass G D) + 1 := by
  have u := strong_target con ord sh D pos
  rw [exact_stack con ord sh gap conn pos] at u;exact u
end Prepub.Stack
