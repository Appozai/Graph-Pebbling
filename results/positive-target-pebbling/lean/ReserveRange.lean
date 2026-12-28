import PairStrong
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

/-- k real outputs at y and t-k unspent pairs in the permitted region. -/
def Hold (G : Graph V) (C : Board V) (F : V → Bool) (y : V) (t k : Nat) : Prop :=
  ∃ B R : Board V, leBoard (addBoard B (scale 2 R)) C ∧ Delivers G B y k ∧
    mass G R + k = t ∧ ∀ i, 0 < R i → F i = true

def other (F : V → Bool) (i : V) := !(F i)

/-- Every allocation between two endpoints can be made. Only the endpoint
    bounds, not the allocation attaining one endpoint, are reused. -/
def Interval (G : Graph V) (C A : Board V) (F : V → Bool) (y : V) (t : Nat) :=
  ∃ l u : Nat, l ≤ part G (other F) (pairs C) ∧ t ≤ u + mass G A ∧ u ≤ t ∧ l ≤ u ∧
    ∀ k, l ≤ k → k ≤ u → Hold G C F y t k

omit [DecidableEq V] in
theorem pair_start (a : C y = 0) (win : Solves G C y) : ∃ x, 2 ≤ C x := by
  obtain ⟨E,r,s⟩ := win
  suffices q : C = E ∨ ∃ x, 2 ≤ C x by
    rcases q with rfl | k
    · omega
    exact k
  clear s
  induction r with
  | refl => exact .inl rfl
  | tail h e ih =>
    right
    rcases ih with rfl|a
    · obtain ⟨u,_,_,b,_⟩ := e; exact ⟨u,b⟩
    exact a

omit [DecidableEq V] in
theorem part_smaller (G : Graph V) (F : V → Bool) (s : leBoard U C) :
    part G F (pairs (minus C U)) + part G F (pairs U) ≤ part G F (pairs C) := by
  unfold part mass
  rw [←total_add]
  apply total_le_total; intro i _
  have := s i
  cases h : F i <;> simp [pairs,minus] <;> omega

omit [DecidableEq V] in
theorem part_pair (G : Graph V) (p : 2 ≤ U x) (z : F x = false) :
    1 ≤ part G (other F) (pairs U) := by
  apply Nat.le_trans _ (le_total_of_mem (f:=fun i => if other F i then pairs U i else 0)
      (G.complete x))
  simp [other,z,pairs]; omega

theorem Hold.send (a : Hold G (minus C U) F y t k) (sub : leBoard U C)
    (s : Solves G U y) : Hold G C F y (t+1) (k+1) := by
  obtain ⟨B,R,m,d,j,g⟩ := a
  refine ⟨addBoard B U,R,?_,(delivers_split G _ y k 1).mpr
    ⟨_,_,leBoard_refl _,d,s⟩,by omega,g⟩
  intro i
  have := m i
  have := sub i
  simp only [minus,addBoard] at *; omega

theorem Hold.keep (a : Hold G (minus C U) F y t k) (sub : leBoard U C)
    (p : 2 ≤ U x) (fx : F x = true) : Hold G C F y (t+1) k := by
  obtain ⟨B,R,m,d,j,g⟩ := a
  refine ⟨B,addBoard R (single x 1),?_,d,by rw [mass_add,mass_single]; omega,?_⟩
  · intro i
    have := m i
    have := sub i
    by_cases e : i=x
    · subst i; simp [scale,minus,addBoard,single] at *; omega
    simp [scale,minus,addBoard,single,e] at *; omega
  intro i b
  by_cases e : i=x
  · exact e.symm ▸ fx
  exact g i (by simpa [addBoard,single,e] using b)

theorem extend (sub : leBoard U C) (ins : leBoard B A)
    (prev : Interval G (minus C U) (minus A B) F y t)
    (p : 2 ≤ U x)
    (near : F x = false → Near G x y)
    (real : mass G B = 0 → Solves G U y) :
    Interval G C A F y (t+1) := by
  obtain ⟨l,u,lo,hi,sz,ord,q⟩ := prev
  have sm := part_smaller G (other F) sub
  have eq := minus_mass G ins
  cases fx : F x with
  | false =>
    have := part_pair G p fx
    have win := delivers_iff_coversDist_single.mpr
      (coversDist_mono G (B:=U) (by
        intro i; by_cases e : i=x <;> simp [single,e,p]) (one_pair (near fx)))
    refine ⟨l+1,u+1,by omega,by omega,by omega,by omega,?_⟩
    intro k a b; cases k
    · omega
    exact (q _ (by omega) (by omega)).send sub win
  | true =>
    by_cases z : mass G B = 0
    · refine ⟨l,u+1,by omega,by omega,by omega,by omega,?_⟩
      intro k a b
      by_cases h : k ≤ u
      · exact (q k a h).keep sub p fx
      rw [show k=u+1 by omega]
      exact (q u ord (Nat.le_refl _)).send sub (real z)
    refine ⟨l,u,by omega,by omega,by omega,ord,?_⟩
    exact fun k a b => (q k a b).keep sub p fx

end Prepub.Reserve
