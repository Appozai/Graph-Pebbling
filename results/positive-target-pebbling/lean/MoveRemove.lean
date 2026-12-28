import MoveTrail
open GraphPebbling.Core
namespace Prepub.Table
open Prepub.Demand
variable {V : Type} {G : Graph V} {C A B D : Board V} {F : Moves V}
  {v x y : V} {q k t : Nat} [DecidableEq V]

/-- One inserted pebble can participate in only one of the final deliveries. -/
theorem drop_one (w : Delivers G (addBoard B (single v 1)) y t) :
    Delivers G B y (t-1) := by
  induction t generalizing B with
  | zero => exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨X,Y,s,l,r⟩ := (delivers_split G _ y 1 t).mp (by rw [Nat.add_comm]; exact w)
    rw [Nat.succ_sub_one]
    by_cases a : leBoard Y B
    · exact delivers_mono G a r
    by_cases t0 : t = 0
    · subst t; exact ⟨_,.refl _,Nat.zero_le _⟩
    have c : leBoard X B := by
      intro i
      by_cases h : i = v
      · subst i
        apply Nat.le_of_not_gt
        intro bad
        apply a
        intro j; have := s j
        by_cases b : j = v
        · subst j; simp [single,addBoard] at this; omega
        simp [single,addBoard,b] at this; omega
      have := s i; simp [single,addBoard,h] at this; omega
    have b : leBoard Y (addBoard (minus B X) (single v 1)) := by
      intro i; have := s i; simp only [addBoard,minus] at *; omega
    have p := ih (delivers_mono G b r)
    rw [show t=1+(t-1) by omega]
    exact (delivers_split G _ _ _ _).mpr
      ⟨X,minus B X,fun i => by have := c i; simp only [addBoard,minus]; omega,l,p⟩

/-- Reserve a full group at one real source without changing the extra stock A. -/
def Strip (G : Graph V) (q : Nat) (C A : Board V) (y : V) (t : Nat) :=
  ∃ x, q ≤ C x ∧ Delivers G (addBoard (minus C (single x q)) A) y (t-1)

theorem trail_remove (l : Legal G F) (p : Pays G F (addBoard C A) (single y t))
    (a : Trail G F C q v k)
    (spare : 2*out G F v + single y t v + k ≤ addBoard C A v + inp G F v + 1) :
    Strip G q C A y t := by
  obtain ⟨x,P,h,s,_,e⟩ := a
  refine ⟨x,h,drop_one (v:=v) ?_⟩
  apply delivers_iff_coversDist_single.mpr
  apply execute (legal_cut l P)
  intro i
  have o := out_cut G s i
  have j := inp_cut G s i
  have r := p i
  have b := e i
  by_cases g : i = v
  · subst i
    simp only [addBoard,single,minus,↓reduceIte] at b spare ⊢
    omega
  simp only [addBoard,single,minus,g,↓reduceIte] at b r ⊢
  omega

theorem strip_peel (h : 0 < t) (a : Strip G q C A y t) : Peel G q C A y t := by
  obtain ⟨x,s,r⟩ := a
  have e : scale q (single x 1) = single x q := by
    funext z; by_cases b : z=x <;> simp [scale,single,b]
  refine ⟨1,single x 1,by decide,h,mass_single _ _ _,?_,by rw [e]; exact r⟩
  rw [e]
  intro i; by_cases b : i=x <;> simp [single,b,s]

theorem no_single (l : Legal G F) (p : Pays G F (addBoard C A) (single y t))
    (bad : ¬ Strip G q C A y t) (a : Trail G F C q v k) :
    addBoard C A v + inp G F v + 1 < 2*out G F v + single y t v + k :=
  Nat.lt_of_not_ge fun h => bad (trail_remove l p a h)

end Prepub.Table
