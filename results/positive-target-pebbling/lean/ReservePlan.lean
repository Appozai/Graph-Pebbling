import ReserveShift
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {P : Board V}

/-- Complete a partial one-pair assignment with any number of requests
    at one unrestricted target. The stack may use marked sites as relays. -/
theorem finish_plan (off : P y = 0) (empty : ∀ i, 0 < E i → P i = 0)
    (pay : CoversDist G (scale 2 P) E) (eq : mass G P = mass G E)
    (extra : Extra E A) (clear : A y = 0)
    (win : Delivers G (addBoard (addBoard C A) (scale 2 P)) y (mass G E + k)) :
    CoversDist G (addBoard C (scale 2 P)) (addBoard E (single y k)) := by
  induction size : mass G E + k using Nat.strongRecOn generalizing E k P C A with
  | ind n ih =>
    by_cases z : k = 0
    · subst k
      rw [show addBoard E (single y 0) = E by funext i; simp [single,addBoard]]
      exact coversDist_mono G (fun _ => Nat.le_add_left ..) pay
    cases n with
    | zero => omega
    | succ n =>
      rw [show mass G E + k = n+1 by omega] at win
      obtain ⟨U,M,v,s,m,h,l,d⟩ := divert off extra clear win (by omega)
      have em : Extra E (minus A M) := fun i =>
        ⟨Nat.le_trans (Nat.sub_le ..) (extra i).1,
          fun q => (extra i).2 (Nat.lt_of_lt_of_le q (Nat.sub_le ..))⟩
      have cl : minus A M y = 0 := by simp [minus,clear]
      rcases h with rfl|p
      · have a : mass G E + (k-1) = n := by omega
        rw [←a] at d
        have j := ih _ (by omega) off empty pay eq em cl d a
        have r := coversDist_add G j (delivers_iff_coversDist_single.mp l)
        rw [show addBoard (addBoard (minus C U) (scale 2 P)) U = addBoard C (scale 2 P) by
          funext i; have := s i; simp only [addBoard,minus]; omega,
          show addBoard (addBoard E (single v (k-1))) (single v 1) = addBoard E (single v k) by
            funext i; by_cases g:i=v <;> simp [addBoard,single,g] <;> omega] at r
        exact r
      have vpos := (extra v).2 (Nat.lt_of_lt_of_le p (m v))
      obtain ⟨Q,sub,count,del⟩ := drop_assigned empty pay eq vpos
      have a : mass G (decAt E v) + k = n := by have := mass_decAt G vpos; omega
      have g : Extra (decAt E v) (minus A M) := by
        intro i
        refine ⟨(em i).1,fun u => ?_⟩
        by_cases e : i=v
        · subst i; have := (extra v).1; unfold minus at u; omega
        simpa [decAt,e] using (em i).2 u
      have e : ∀ i, 0 < decAt E v i → Q i = 0 := by
        intro i j
        have r : 0 < E i := by by_cases b:i=v <;> simp [decAt,b] at * <;> omega
        exact Nat.eq_zero_of_le_zero (Nat.le_trans (sub i) (Nat.le_of_eq (empty i r)))
      let R := addBoard (minus C U) (scale 2 (minus P Q))
      have dw : Delivers G (addBoard (addBoard R (minus A M)) (scale 2 Q)) y
          (mass G (decAt E v) + k) := by
        rw [a]; apply delivers_mono G _ d
        intro i; have := sub i; simp only [R,addBoard,scale,minus]; omega
      have j := ih _ (by omega) (Nat.eq_zero_of_le_zero
        (Nat.le_trans (sub _) (Nat.le_of_eq off))) e del count g cl dw a
      have r := coversDist_add G j (delivers_iff_coversDist_single.mp l)
      rw [show addBoard (addBoard R (scale 2 Q)) U = addBoard C (scale 2 P) by
        funext i; have := sub i; have := s i; simp only [R,addBoard,scale,minus]; omega,
        show addBoard (addBoard (decAt E v) (single y k)) (single v 1) = addBoard E (single y k) by
          funext i; have := refund vpos i; simp only [addBoard]; omega] at r
      exact r

theorem except_one (h : Connected G) (hy : 0 < D y)
    (empty : ∀ i, 0 < D i → C i = 0)
    (budget : piRooted G h y (mass G D)+1 ≤ mass G C + supportSize G D)
    (sum : D = addBoard E (single y k))
    (sub : leBoard P (pairs C)) (eq : mass G P = mass G E)
    (pay : CoversDist G (scale 2 P) E) : CoversDist G C D := by
  let A := decAt (marks D) y
  have ex : Extra E A := by
    intro i
    by_cases q : i=y
    · simp [A,decAt,q,marks,hy]
    have e := congrFun sum i
    simp [single,addBoard,q] at e
    simp [A,decAt,marks,q,e]; split <;> omega
  have zero (i : V) (p : 0 < D i) : P i = 0 := by
    have := sub i; simp [pairs,empty i p] at this; exact this
  have two : leBoard (scale 2 P) C :=
    fun i => Nat.le_trans (Nat.mul_le_mul_left 2 (sub i)) (available C i)
  have eqC := subtract two
  have m := mass_decAt G (B:=marks D) (v:=y) (by simp [marks,hy])
  rw [marks_count] at m
  have win := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by
    rw [mass_add]; unfold A; omega)
  have n : mass G D = mass G E + k := by
    have := congrArg (mass G) sum; rwa [mass_add,mass_single] at this
  have l := finish_plan (C:=minus C (scale 2 P)) (k:=k) (zero y hy)
    (fun i p => zero i (by have := congrFun sum i; unfold addBoard at this; omega))
    pay eq ex (by simp [A,decAt,marks,hy]) (by
      rw [←n]; apply delivers_mono G _ win
      intro i; have := congrFun eqC i; simp only [addBoard] at *; omega)
  rw [eqC,←sum] at l; exact l

end Prepub.Reserve
