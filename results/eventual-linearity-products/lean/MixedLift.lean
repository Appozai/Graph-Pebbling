import MixedShift
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {x y : V} {m t : Nat}
    {C D E F : Board V}

omit [DecidableEq V] in
theorem bill_sum (G : Graph V) (c : V → V → Nat) (A B : Board V) (x : V) :
    bill G c (addBoard A B) x = bill G c A x + bill G c B x := by
  unfold bill mass addBoard
  simp only [Nat.add_mul,total_add]

/-- Pad one extra unit to a full block using only a shortest path. -/
theorem reverse_unit (h : Connected G) (diam : HasDiam G m)
    (p : Prepared h m C D x)
    (sites : ∀ v, 0 < E v → 0 < D v) (pos : 0 < D y)
    (many : G.order * guard G.order (2^m) < E y)
    (win : CoversDist G (addBoard C (single x (cost h x y))) (addBoard E (single y 1))) :
    CoversDist G C E := by
  obtain ⟨b,positive,eq⟩ := block_size h diam x y
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le positive
  have more : CoversDist G (single x (a*cost h x y)) (single y a) :=
    from_pile h _ x _ (by rw [single_bill]; simp [single])
  apply reverse_block h diam p sites pos many eq
  rw [Nat.add_mul,Nat.one_mul] at eq
  have z := coversDist_add G win more
  rw [show addBoard (addBoard C (single x (cost h x y))) (single x (a*cost h x y)) =
      addBoard C (single x (2^m)) by
      funext i; by_cases e : i=x <;> simp [addBoard,single,e,Nat.add_assoc,eq],
      show addBoard (addBoard E (single y 1)) (single y a) =
      addBoard E (single y (1+a)) by
      funext i; by_cases e : i=y <;> simp [addBoard,single,e,Nat.add_assoc]] at z
  exact z

/-- All additional demand vectors on the same sites work with one fixed
    losing board. No divisibility condition on the multiplicities remains. -/
theorem extend_any (h : Connected G) (diam : HasDiam G m)
    (p : Prepared h m C D x)
    (sites : ∀ v, 0 < E v → 0 < D v)
    (many : ∀ v, 0 < D v → G.order * guard G.order (2^m) < E v)
    (loss : ¬ CoversDist G C E)
    (extra : ∀ v, 0 < F v → 0 < D v) :
    ¬ CoversDist G (addBoard C (single x (bill G (cost h) F x))) (addBoard E F) := by
  induction n : mass G F using Nat.strongRecOn generalizing F with
  | ind n ih =>
    by_cases z : mass G F = 0
    · have a : F = fun _ => 0 := funext fun i => total_eq_zero_iff.mp z i (G.complete i)
      have e : bill G (cost h) F x = 0 := by rw [a]; simp [bill,mass,total_const]
      rw [e,show addBoard C (single x 0) = C by funext i; simp [addBoard,single],
        show addBoard E F = E by funext i; simp [a,addBoard]]
      exact loss
    obtain ⟨y,pos⟩ := positive_site (G:=G) (B:=F) (by omega)
    obtain ⟨R,e,s,b⟩ := take_pile G (B:=F) (x:=y) (a:=1) pos
    have rs (u : V) (q : 0 < R u) := extra u (Nat.lt_of_lt_of_le q (s u))
    have bad := ih (mass G R) (by omega) rs rfl
    intro w
    apply bad
    have d := extra y pos
    apply reverse_unit h diam (p.add (bill G (cost h) R x)) _ d
      (Nat.lt_of_lt_of_le (many y d) (Nat.le_add_right ..))
    · rw [e,bill_add_one] at w
      rw [show addBoard (addBoard C (single x (bill G (cost h) R x))) (single x (cost h x y)) =
          addBoard C (single x (bill G (cost h) R x + cost h x y)) by
          funext i; by_cases u : i=x <;> simp [addBoard,single,u,Nat.add_assoc],
          show addBoard (addBoard E R) (single y 1) = addBoard E (addBoard R (single y 1)) by
          funext i; simp [addBoard,Nat.add_assoc]]
      exact w
    · intro i b
      by_cases v : 0 < E i
      · exact sites _ v
      exact rs i (by unfold addBoard at b; omega)

end Prepub.Demand
