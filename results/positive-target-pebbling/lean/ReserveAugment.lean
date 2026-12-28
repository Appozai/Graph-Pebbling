import ReserveEdge
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {Q L R : Board V}
open scoped Classical

noncomputable def nx (G : Graph V) (x i : V) : Bool := decide (Near G x i)

theorem inherits_best (best : Best G Q L R E)
    (a : Q = addBoard B (single z 1)) (b : L = addBoard U (single y 1)) (e : Near G z y) :
    Best G B U R E := by
  intro T W F H p q r s
  apply best _ _ F H _ _ _ (add_direct s e)
  · rw [a]; funext i; have := congrFun p i; simp only [addBoard] at *; omega
  · rw [b]; funext i; have := congrFun q i; simp only [addBoard] at *; omega
  rw [mass_add,mass_add,mass_single,mass_single,r]

/-- Each neighbor of x that is already matched must be served by x itself.
    Any other choice yields an augmenting path of length three. -/
theorem saturated (best : Best G Q L R E) (eq : mass G Q = mass G L)
    (play : CoversDist G (scale 2 Q) L) (off : ∀ i, 0 < L i → Q i = 0)
    (p : 0 < R x) (a : Sole G D x y) (su : leBoard E D)
    (pos : 0 < E y) (b : ∃ w, 0 < E w ∧ w ≠ y) :
    part G (nx G x) L ≤ Q x := by
  induction n : mass G L using Nat.strongRecOn generalizing Q L with
  | ind n ih =>
    by_cases z : part G (nx G x) L = 0
    · omega
    obtain ⟨y,u⟩ := positive_site (G:=G) (B:=fun i => if nx G x i then L i else 0)
      (Nat.pos_of_ne_zero z)
    have py : 0 < L y := by split at u <;> omega
    have g : nx G x y = true := by cases e : nx G x y <;> simp [e] at u ⊢
    have h : Near G x y := by simpa [nx] using g
    obtain ⟨v,T,s,e,sub,m,w⟩ := take_edge off play eq py
    have same : v = x := by
      apply Classical.byContradiction; intro ne
      obtain ⟨i,j,c⟩ := choice_of_two a su pos b (fun _ q => best_far best eq play p q) ne
      have alt := add_direct (add_direct w h) c
      have r := best _ _ (decAt R x) (decAt E i) (by
        rw [s]; funext k; have := refund p k; simp only [addBoard]; omega)
        (by funext k; have := refund py k; have := refund j k; simp only [addBoard]; omega)
        (by simp only [mass_add,mass_single,m]) alt
      have := mass_decAt G j; omega
    subst v
    have sm := mass_decAt G py
    have next := inherits_best best s (restore py).symm e
    have q := ih _ (by omega) next m w (by
      intro i l
      have t : 0 < L i := by by_cases d : i=y <;> simp [decAt,d] at * <;> omega
      exact Nat.eq_zero_of_le_zero (Nat.le_trans (sub i) (Nat.le_of_eq (off i t)))) rfl
    have j := part_dec G (nx G x) py
    simp only [g,↓reduceIte] at j
    rw [s]; simp only [addBoard,single,↓reduceIte]; omega

end Prepub.Reserve
