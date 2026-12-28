import MixedCosts
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {x y : V} {m b t : Nat}
    {C D E : Board V}

/-- These conditions are inherited under arbitrary increases at x. -/
structure Prepared (h : Connected G) (m : Nat) (C D : Board V) (x : V) : Prop where
  deep : G.order * guard G.order (2^m) ≤ C x
  agree : ∀ z, G.order*2^m ≤ C z → ∀ y, 0 < D y → cost h z y = cost h x y

omit [DecidableEq V] in
theorem guard_le (n Q : Nat) : n*Q ≤ guard n Q :=
  Nat.le_trans (Nat.mul_le_mul_right Q (show n ≤ 3*n by omega)) (Nat.le_add_right ..)

theorem Prepared.add {h : Connected G} (p : Prepared h m C D x) (k : Nat) :
    Prepared h m (addBoard C (single x k)) D x := by
  refine ⟨Nat.le_trans p.deep (Nat.le_add_right ..),?_⟩
  intro z l
  by_cases e : z=x
  · subst z; exact fun _ _ => rfl
  exact p.agree _ (by simpa [addBoard,single,e] using l)

/-- One full block can be cancelled against a specified destination, even
    when the block at x actually contributed to a different destination. -/
theorem reverse_block (h : Connected G) (diam : HasDiam G m)
    (p : Prepared h m C D x)
    (sites : ∀ v, 0 < E v → 0 < D v) (pos : 0 < D y)
    (many : G.order * guard G.order (2^m) < E y)
    (eq : b*cost h x y = 2^m)
    (win : CoversDist G (addBoard C (single x (2^m))) (addBoard E (single y b))) :
    CoversDist G C E := by
  obtain ⟨A,B,s,a,w⟩ := (coversDist_split G _ (single y (E y+b))
    (minus E (single y (E y)))).mp (by
      rw [show addBoard (single y (E y+b)) (minus E (single y (E y))) =
          addBoard E (single y b) by
        funext i; by_cases e : i=y <;> simp [single,minus,addBoard,e]]; exact win)
  have l : G.order * guard G.order (2^m) < mass G A := by
    obtain ⟨F,r,g⟩ := delivers_iff_coversDist_single.mpr a
    have := Nat.le_trans (le_total_of_mem (f:=F) (G.complete y)) (reach_mass_le G r)
    omega
  obtain ⟨z,_,u⟩ := exists_ge_of_total_gt G.verts A _ l
  have agree (v : V) (d : 0 < D v) : cost h z v = cost h x v := by
    by_cases e : z=x
    · subst z; rfl
    have l := s z
    simp [addBoard,single,e] at l
    exact p.agree z (Nat.le_trans (guard_le ..) (by omega)) v d
  have q : 2^m ≤ A z := Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_lt u)
  have r := drop_block h diam (x:=z) (y:=y) (k:=b) (by rw [agree _ pos]; exact eq)
    (Nat.le_of_lt u) (delivers_iff_coversDist_single.mpr a)
  rw [Nat.add_sub_cancel] at r
  have g := coversDist_add G (delivers_iff_coversDist_single.mp r) w
  rw [show addBoard (single y (E y)) (minus E (single y (E y))) = E by
    funext i; by_cases e : i=y <;> simp [single,minus,addBoard,e]] at g
  have sub : leBoard (addBoard (minus A (single z (2^m))) B)
      (minus (addBoard C (single x (2^m))) (single z (2^m))) := by
    intro i; have := s i
    by_cases e : i=z
    · subst i; simp only [minus,addBoard,single,↓reduceIte] at *; omega
    simp only [minus,addBoard,single,e,↓reduceIte] at *; omega
  let R := minus (addBoard C (single x (2^m))) (single z (2^m))
  have f : CoversDist G R E := coversDist_mono G sub g
  by_cases e : z=x
  · have a : R = C := by
      funext i; simp [R,addBoard,minus,e]
    rwa [a] at f
  have big : G.verts.length*guard G.order (2^m)+2^m ≤ R x := by
    simpa [R,addBoard,minus,single,Ne.symm e,Graph.order] using Nat.add_le_add_right p.deep (2^m)
  have ex := exchange_list h diam (z:=z) (fun v h => Nat.le_of_eq (agree _ (sites v h)))
    G.verts (fun v _ => G.complete v) big f
  have subR : leBoard (addBoard (minus R (single x (2^m))) (single z (2^m))) C := by
    intro i
    by_cases j : i=z
    · subst i
      have := s z; simp [addBoard,single,e] at this
      simp [R,addBoard,minus,single,e]; omega
    simp [R,addBoard,minus,single,j]
  exact coversDist_mono G subR ex

end Prepub.Demand
