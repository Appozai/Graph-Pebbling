import ReserveTurn
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {M Q L : Board V}

def Transfer (G : Graph V) (Q L E U A : Board V) (y : V) :=
  ∃ B H v, mass G Q = mass G B ∧ CoversDist G (scale 2 Q) B ∧
    mass G H + 1 = mass G E ∧ leBoard H E ∧
    addBoard (addBoard B H) (single v 1) = addBoard L E ∧
    Solves G U v ∧ (0 < H y → Extra (addBoard B H) A)

theorem free_turn (f : Free G x y C A Q U M t)
    (many : ∃ w, 0 < E w ∧ w ≠ y)
    (ok : Sole G D x y) (hy : 0 < D y) (de : leBoard (addBoard L E) D)
    (gap : ¬ Near G x y) (none : ¬ Together G y x x)
    (far : ∀ i, 0 < E i → ¬ Near G x i)
    (eq : mass G Q = mass G L) (pay : CoversDist G (scale 2 Q) L)
    (off : ∀ i, 0 < D i → Q i = 0)
    (zero : C y = 0) (cl : A y = 0)
    (thin : ∀ i, A i ≤ 1) (apart : ∀ i, 0 < A i → C i = 0)
    (ex : 0 < E y → Extra (addBoard L E) A) :
    Transfer G Q L E U (minus A M) y := by
  have sub : leBoard E D := fun i => Nat.le_trans (Nat.le_add_left ..) (de i)
  have less (i : V) : leBoard (decAt E i) E := by
    intro j; by_cases e:j=i <;> simp [decAt,e]
  have taken (v : V) (p : 0 < M v) (B H : Board V)
      (e : addBoard (addBoard B H) (single v 1) = addBoard L E)
      (a : Extra (addBoard L E) A) : Extra (addBoard B H) (minus A M) := by
    intro i
    refine ⟨Nat.le_trans (Nat.sub_le ..) (thin i),fun q => ?_⟩
    have g := (a i).2 (Nat.lt_of_lt_of_le q (Nat.sub_le ..))
    have n : i ≠ v := by
      rintro rfl; have := thin i; unfold minus at q; omega
    have := congrFun e i
    simp [n,single,addBoard] at this; unfold addBoard at *; omega
  obtain ⟨w,hw,ne⟩ := many
  by_cases u : 0 < E y
  · have a := ex u
    rcases first_payment f cl a with win|⟨v,p,win⟩
    · refine ⟨L,decAt E y,y,eq,pay,mass_decAt G u,less _,?_,win,?_⟩
      · funext i; have := refund u i; simp only [addBoard]; omega
      intro _ i
      refine ⟨Nat.le_trans (Nat.sub_le ..) (thin i),fun r => ?_⟩
      have g := (a i).2 (Nat.lt_of_lt_of_le r (Nat.sub_le ..))
      have n : i ≠ y := by rintro rfl; simp [minus,cl] at r
      simpa [decAt,n,addBoard] using g
    by_cases d : 0 < E v
    · have e : addBoard (addBoard L (decAt E v)) (single v 1) = addBoard L E := by
        funext i; have := refund d i; simp only [addBoard]; omega
      exact ⟨L,_,v,eq,pay,mass_decAt G d,less _,e,win,fun _ => taken v p _ _ e a⟩
    have lv : 0 < L v := by
      have g := (a v).2 (Nat.lt_of_lt_of_le p (f.marks v)); unfold addBoard at g; omega
    obtain ⟨z,T,s,g,_,m,b⟩ := take_edge (fun i r => off i
      (Nat.lt_of_lt_of_le r (Nat.le_trans (Nat.le_add_right ..) (de i)))) pay eq lv
    have zx : z ≠ x := by
      rintro rfl; have := f.remote v g; omega
    obtain ⟨i,pi,r⟩ := choice_of_two ok sub u ⟨w,hw,ne⟩ far zx
    let B := addBoard (decAt L v) (single i 1)
    have e : addBoard (addBoard B (decAt E i)) (single v 1) = addBoard L E := by
      funext j; have := refund lv j; have := refund pi j; simp only [B,addBoard]; omega
    refine ⟨B,_,v,?_,?_,mass_decAt G pi,less _,e,win,fun _ => taken v p _ _ e a⟩
    · rw [s,mass_add,mass_add,mass_single,mass_single,m]
    rw [s]; exact add_direct b r
  have tr : Solves G U w := by
    apply pivot f gap none (Nat.eq_zero_of_le_zero (Nat.le_trans (f.stock _) (Nat.le_of_eq zero)))
      (Nat.eq_zero_of_le_zero (Nat.le_trans (f.marks _) (Nat.le_of_eq cl)))
    · intro i g
      by_cases p : 0 < M i
      · have := apart i (Nat.lt_of_lt_of_le p (f.marks i))
        have := f.stock i; have := f.marks i; have := thin i; unfold addBoard; omega
      have := f.few i g; unfold addBoard; omega
    intro v g r; apply Classical.byContradiction; intro j
    exact g (ok v w (Nat.lt_of_lt_of_le hw (sub w)) ne (far _ hw) j r)
  refine ⟨L,decAt E w,w,eq,pay,mass_decAt G hw,less _,?_,tr,?_⟩
  · funext i; have := refund hw i; simp only [addBoard]; omega
  exact fun p => False.elim (u (Nat.lt_of_lt_of_le p (less _ _)))

end Prepub.Reserve
