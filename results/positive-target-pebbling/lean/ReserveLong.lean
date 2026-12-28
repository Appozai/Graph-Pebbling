import ReserveTransfer
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {Q L : Board V}

/-- If the only source of unmatched pairs has no gate to y, stack there.
    While y still has demand the surviving marks belong to real requests.
    After its last unit, use the first move away from a neighbor of x. -/
theorem long_play (ok : Sole G D x y) (hy : 0 < D y) (de : leBoard (addBoard L E) D)
    (gap : ¬ Near G x y) (none : ¬ Together G y x x)
    (far : ∀ i, 0 < E i → ¬ Near G x i)
    (eq : mass G Q = mass G L) (pay : CoversDist G (scale 2 Q) L)
    (off : ∀ i, 0 < D i → Q i = 0)
    (zero : C y = 0) (cl : A y = 0)
    (thin : ∀ i, A i ≤ 1) (apart : ∀ i, 0 < A i → C i = 0)
    (ex : 0 < E y → Extra (addBoard L E) A)
    (out : ∀ i, i ≠ x → pairs C i = Q i)
    (bound : part G (nx G x) A ≤ Q x)
    (win : Delivers G (addBoard C A) y (mass G Q + mass G E)) :
    CoversDist G C (addBoard L E) := by
  induction n : mass G E using Nat.strongRecOn generalizing L E C A with
  | ind n ih =>
    by_cases many : ∃ w, 0 < E w ∧ w ≠ y
    · obtain ⟨w,p,pn⟩ := many
      have m : 0 < mass G E := Nat.lt_of_lt_of_le p (le_total_of_mem (G.complete _))
      have step : mass G Q + mass G E = mass G Q + (mass G E - 1) + 1 := by omega
      rw [step] at win
      obtain ⟨U,M,f⟩ := extract (off _ hy) out bound win
      obtain ⟨B,H,v,a,b,g,s,d,j,r⟩ :=
        free_turn f ⟨w,p,pn⟩ ok hy de gap none far eq pay off zero cl thin apart ex
      have de' : leBoard (addBoard B H) D := by
        intro i
        have := congrFun d i; have := de i; unfold addBoard at *; omega
      have z : part G (nx G x) (minus A M) ≤ Q x := by
        apply Nat.le_trans _ bound; apply mass_mono; intro i
        cases h : nx G x i <;> simp [h,minus]
      have rem := f.rest
      rw [show mass G E - 1 = mass G H by omega] at rem
      have l := ih _ (by omega) de' (fun i u => far i (Nat.lt_of_lt_of_le u (s i)))
        a b (by simp [minus,zero]) (by simp [cl])
        (fun i => Nat.le_trans (Nat.sub_le ..) (thin i))
        (fun i u => by simp [minus,apart i (Nat.lt_of_lt_of_le u (Nat.sub_le ..))])
        r f.kept z rem rfl
      have solved := coversDist_add G l (delivers_iff_coversDist_single.mp j)
      rw [subtract f.stock,d] at solved
      exact solved
    have sub := relock out thin apart zero cl win
    have two : leBoard (scale 2 Q) C :=
      fun i => Nat.le_trans (Nat.mul_le_mul_left 2 (sub i)) (available C i)
    have e : E = single y (E y) := by
      funext i
      by_cases a : i=y
      · simp [a,single]
      simp [a,single,Nat.eq_zero_of_not_pos (show ¬ 0 < E i from fun h => many ⟨i,h,a⟩)]
    by_cases p : 0 < E y
    · have marks : Extra L A := by
        intro i
        refine ⟨thin i,fun q => ?_⟩
        have t := (ex p i).2 q
        have h : i ≠ y := by rintro rfl; omega
        rw [e] at t; simpa [single,h,addBoard] using t
      have g := subtract two
      have sol := finish_plan (C:=minus C (scale 2 Q)) (k:=E y) (off y hy)
        (fun i u => off i (Nat.lt_of_lt_of_le u (Nat.le_trans (Nat.le_add_right ..) (de i))))
        pay eq marks cl (by
          rw [eq,e,mass_single] at win
          apply delivers_mono G _ win
          intro i; have := congrFun g i; simp only [addBoard] at *; omega)
      rw [g] at sol
      rw [e]; exact sol
    have j : addBoard L E = L := by
      rw [e]; funext i; simp [single,addBoard,Nat.eq_zero_of_not_pos p]
    rw [j]; exact coversDist_mono G two pay

end Prepub.Reserve
