import TargetFirst
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {x y z : V}
    {k m t : Nat} {C D : Board V}

def guard (n Q : Nat) := 3*n*Q+Q

omit [DecidableEq V] in
theorem block_size (h : Connected G) (diam : HasDiam G m) (x y : V) :
    ∃ b, 0 < b ∧ b * cost h x y = 2^m := by
  refine ⟨2^(m - d h x y),Nat.one_le_two_pow,?_⟩
  rw [cost,←Nat.pow_add,Nat.sub_add_cancel (bounded h diam x y)]

theorem drop_units (h : Connected G)
    (big : 3*G.order*cost h x y + k*cost h x y ≤ C x)
    (win : Delivers G C y t) :
    Delivers G (minus C (single x (k*cost h x y))) y (t-k) := by
  induction k generalizing C t with
  | zero =>
    rw [show minus C (single x (0 * cost h x y)) = C by funext i; simp [minus,single]]
    exact win
  | succ k ih =>
    rw [Nat.succ_mul k] at big ⊢
    have p := cost_pos h x y
    have a := Table.drop_distant (metric h x y)
      (show 3*G.order*cost h x y < C x + G.order by omega) win
    change Delivers G (minus C (single x (cost h x y))) y (t-1) at a
    have r := ih (C:=minus C (single x (cost h x y))) (by simp [minus,single]; omega) a
    rw [show minus (minus C (single x (cost h x y))) (single x (k*cost h x y)) =
        minus C (single x (k*cost h x y + cost h x y)) by
      funext i; by_cases e : i=x <;> simp [minus,single,e] <;> omega] at r
    rwa [show t-k.succ=t-1-k by omega]

theorem drop_block (h : Connected G) (diam : HasDiam G m)
    (eq : k*cost h x y = 2^m)
    (big : guard G.order (2^m) ≤ C x)
    (win : Delivers G C y t) :
    Delivers G (minus C (single x (2^m))) y (t-k) := by
  have b : cost h x y ≤ 2^m := Nat.pow_le_pow_right (by decide) (bounded h diam x y)
  have r := drop_units (k:=k) h (x:=x) (by
    rw [eq]; exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _) big) win
  rwa [eq] at r

theorem exchange_stack (h : Connected G) (diam : HasDiam G m)
    (cheap : cost h z y ≤ cost h x y)
    (big : guard G.order (2^m) ≤ C x)
    (win : Delivers G C y t) :
    Delivers G (addBoard (minus C (single x (2^m))) (single z (2^m))) y t := by
  obtain ⟨k,_,eq⟩ := block_size h diam x y
  have b := drop_block h diam eq big win
  have a : Delivers G (single z (2^m)) y k := by
    apply delivers_iff_coversDist_single.mpr
    apply from_pile h _ z
    rw [single_bill]; simpa [single,eq] using Nat.mul_le_mul_left k cheap
  obtain ⟨E,r,e⟩ := (delivers_split G _ y (t-k) k).mpr
    ⟨_,_,leBoard_refl _,b,a⟩
  exact ⟨E,r,by omega⟩

/-- Transport an entire block in a solution for any distributed demand.
    The receiving source need only dominate the sending source pointwise
    on the demanded sites. -/
theorem exchange_list (h : Connected G) (diam : HasDiam G m)
    (cheap : ∀ y, 0 < D y → cost h z y ≤ cost h x y)
    (L : List V) (sites : ∀ y, 0 < D y → y ∈ L)
    (big : L.length * guard G.order (2^m) + 2^m ≤ C x)
    (win : CoversDist G C D) :
    CoversDist G (addBoard (minus C (single x (2^m))) (single z (2^m))) D := by
  induction L generalizing C D with
  | nil =>
    refine ⟨_,.refl _,fun y => ?_⟩
    have : D y = 0 := Nat.eq_zero_of_not_pos fun p => by simpa using sites y p
    omega
  | cons y L ih =>
    rw [List.length_cons,Nat.succ_mul] at big
    by_cases pos : 0 < D y
    · obtain ⟨R,e,sub,_⟩ := take_pile G (B:=D) (x:=y) (Nat.le_refl (D y))
      rw [e] at win ⊢
      obtain ⟨A,B,s,a,b⟩ := (coversDist_split G _ _ _).mp win
      have less : leBoard B C := fun v => Nat.le_trans (Nat.le_add_left ..) (s v)
      have r : leBoard A (minus C B) := by
        intro v; have := s v; unfold addBoard at this; unfold minus; omega
      have g : 2^m ≤ guard G.order (2^m) := Nat.le_add_left ..
      apply (coversDist_split G _ _ _).mpr
      by_cases large : guard G.order (2^m) ≤ B x
      · refine ⟨A,_,?_,a,delivers_iff_coversDist_single.mp
          (exchange_stack h diam (cheap y pos) large (delivers_iff_coversDist_single.mpr b))⟩
        intro v; have := s v
        by_cases i : v=x
        · subst v; simp only [addBoard,minus,single,↓reduceIte] at *; omega
        simp only [addBoard,minus,single,i,↓reduceIte] at *; omega
      have c := ih (D:=R) (C:=minus C B) (fun u p => cheap _ (Nat.lt_of_lt_of_le p (sub u)))
        (by
          intro u p
          rcases List.mem_cons.mp (sites u (Nat.lt_of_lt_of_le p (sub u))) with rfl|q
          · have := congrFun e u; simp [addBoard,single] at this; omega
          exact q) (by unfold minus; omega) (coversDist_mono G r a)
      refine ⟨_,B,?_,c,b⟩
      intro v; have := less v
      by_cases i : v=x
      · subst v
        simp only [addBoard,minus,single,↓reduceIte]; omega
      simp only [addBoard,minus,single,i,↓reduceIte]; omega
    exact ih cheap (by
      intro u p
      rcases List.mem_cons.mp (sites u p) with rfl|q
      · contradiction
      exact q) (by omega) win

end Prepub.Demand
