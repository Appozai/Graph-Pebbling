import VicinalOrder
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

variable [DecidableEq V]

def Flexible (G : Graph V) (C D : Board V) (y : V) :=
  ∀ U, leBoard U C → Solves G U y → ∀ z, 0 < D z → Solves G U z

/-- Unmarked payments are assigned after the other payments. A
    payment diverted to a mark reserves that unit before recursion. -/
theorem flexible_play (f : Flexible G C D y) (extra : Extra D A)
    (clear : A y = 0) (room : t ≤ mass G D)
    (win : Delivers G (addBoard C A) y t) :
    ∃ B, leBoard B D ∧ mass G B = t ∧ CoversDist G C B := by
  induction t generalizing C D A with
  | zero => exact ⟨fun _ => 0,fun _ => Nat.zero_le _,total_zero_of_all_zero (fun _ _ => rfl),
      C,.refl _,fun _ => Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G _ y 1 t).mp (by rw [Nat.add_comm]; exact win)
    let U := realPart C L
    let M := minus L U
    have su : leBoard U C := real_sub _ _
    have sm : leBoard M A := by
      intro i; have := s i; simp only [M,U,realPart,minus,addBoard] at *; omega
    have e : L = addBoard U M := by
      funext i; simp only [M,U,realPart,minus,addBoard]; omega
    have rem : leBoard R (addBoard (minus C U) (minus A M)) := by
      intro i; have := s i; rw [e] at this; unfold addBoard minus at *; omega
    have g : Flexible G (minus C U) D y := fun _ h => f _
      (fun i => Nat.le_trans (h i) (Nat.sub_le ..))
    have cl : minus A M y = 0 := by simp [minus,clear]
    have ex : Extra D (minus A M) := fun i => ⟨Nat.le_trans (Nat.sub_le ..) (extra i).1,
      fun q => (extra i).2 (Nat.lt_of_lt_of_le q (Nat.sub_le ..))⟩
    obtain ⟨B,W,j⟩ := l
    rw [e] at W
    have thin : Extra M M := fun i => ⟨Nat.le_trans (sm i) (extra i).1,id⟩
    have combine (T : Board V) (v : V) (m : mass G T = t)
        (a : CoversDist G (minus C U) T) (b : Solves G U v)
        (d : leBoard (addBoard T (single v 1)) D) :
        ∃ H, leBoard H D ∧ mass G H = t+1 ∧ CoversDist G C H := by
      have q := coversDist_add G a (delivers_iff_coversDist_single.mp b)
      rw [subtract su] at q
      exact ⟨_,d,by rw [mass_add,mass_single,m],q⟩
    rcases first_hit thin W with ⟨v,p,h⟩|⟨F,a,rfl⟩
    · have dv := (extra v).2 (Nat.lt_of_lt_of_le p (sm v))
      have sub : leBoard (decAt D v) D := by
        intro i; by_cases q:i=v <;> simp [decAt,q]
      have g' : Flexible G (minus C U) (decAt D v) y :=
        fun T a b i w => g T a b i (Nat.lt_of_lt_of_le w (sub i))
      have ex' : Extra (decAt D v) (minus A M) := by
        intro i
        refine ⟨(ex i).1,fun pr => ?_⟩
        have ne : i ≠ v := by
          rintro rfl; have := (extra i).1; unfold minus at pr; omega
        simpa [decAt,ne] using (ex i).2 pr
      obtain ⟨T,d,m,q⟩ := ih g' ex' cl (by have := mass_decAt G dv; omega) (delivers_mono G rem r)
      apply combine T v m q h
      intro i; exact Nat.le_trans (Nat.add_le_add_right (d i) _) (Nat.le_of_eq (refund dv i))
    obtain ⟨T,d,m,q⟩ := ih g ex cl (by omega) (delivers_mono G rem r)
    obtain ⟨v,p⟩ := positive_site (G:=G) (B:=minus D T) (by have := minus_mass G d; omega)
    have zero : M y = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (sm y) (by omega))
    have b := f U su ⟨_,a,by simpa [addBoard,zero] using j⟩ v
      (Nat.lt_of_lt_of_le p (Nat.sub_le ..))
    apply combine T v m q b
    intro i
    by_cases n : i=v
    · subst i; simp [addBoard,single]; unfold minus at p; omega
    simp [addBoard,single,n,d i]

theorem flexible_cover (h : Connected G) (hy : 0 < D y)
    (budget : piRooted G h y (mass G D) + 1 ≤ mass G C + supportSize G D)
    (f : Flexible G C D y) : CoversDist G C D := by
  let A := decAt (marks D) y
  have a : Extra D A := by
    intro i
    by_cases e:i=y
    · simp [A,decAt,e,marks,hy]
    simp [A,decAt,e,marks]; split <;> omega
  have m := mass_decAt G (B:=marks D) (v:=y) (by simp [marks,hy])
  rw [marks_count] at m
  have w := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by
    rw [mass_add]; unfold A; omega)
  obtain ⟨B,s,n,q⟩ := flexible_play f a (by simp [A,decAt,marks,hy]) (Nat.le_refl _) w
  have e : B = D := by
    have z : mass G (minus D B) = 0 := by have := minus_mass G s; omega
    funext i; have := total_eq_zero_iff.mp z i (G.complete i)
    have := s i; unfold minus at *; omega
  rwa [e] at q

end Prepub.Vicinal
