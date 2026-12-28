import VicinalShift
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

variable [DecidableEq V]

theorem gather (empty : ∀ i, 0 < D i → C i = 0)
    (ok : ∀ i, 0 < D i → Below G i y)
    (pay : CoversDist G C D) : Delivers G C y (mass G D) := by
  induction n : mass G D using Nat.strongRecOn generalizing D C with
  | ind n ih =>
    by_cases z : mass G D = 0
    · exact ⟨_,.refl _,by omega⟩
    obtain ⟨v,p⟩ := positive_site (G:=G) (B:=D) (by omega)
    obtain ⟨E,r,s,m⟩ := take_pile G (B:=D) (x:=v) (a:=1) p
    rw [r] at pay
    obtain ⟨A,B,q,w,h⟩ := (coversDist_split G _ _ _).mp pay
    have sub (i : V) (a : 0 < E i) := Nat.lt_of_lt_of_le a (s i)
    have a := ih _ (by omega) (C:=A) (D:=E) (by
      intro i b; have := empty i (sub i b); have := q i; unfold addBoard at *; omega)
      (fun i b => ok i (sub i b)) w rfl
    have one := redirect (ok _ p) (C:=B)
      (by have := empty _ p; have := q v; unfold addBoard at *; omega)
      (delivers_iff_coversDist_single.mpr h)
    rw [←n,m]
    exact (delivers_split G _ _ _ _).mpr ⟨A,B,q,a,one⟩

theorem local_lower (h : Connected G) (p : 0 < D y) (out : D z = 0)
    (near : ∀ i, 0 < D i → Near G i y)
    (ok : ∀ i, 0 < D i → Below G i y) :
    piRooted G h y (mass G D) + 1 ≤ piDist G h D + supportSize G D := by
  have pos : 0 < mass G D := Nat.lt_of_lt_of_le p (le_total_of_mem (G.complete y))
  obtain ⟨C,m,bad,zero,thin⟩ :=
    normalize h pos (show z ≠ y by rintro rfl; omega)
  let A := decAt (marks D) y
  have b : ∀ i, 0 < D i → C i = A i := by
    intro i r
    by_cases e:i=y
    · simp [A,decAt,marks,e,p,zero]
    have le := thin i (show i ≠ z by rintro rfl; omega) ((near i r).resolve_left e)
    have q : 0 < C i := by
      apply Nat.pos_of_ne_zero; intro n
      exact bad (ignore_one n e (ok i r)
        ((piRooted_spec G h y (mass G D)).1 (addBoard C (single i 1))
          (by rw [mass_add,mass_single]; omega)))
    simp [A,decAt,e,marks,r]; omega
  have sub : leBoard A C := by
    intro i
    by_cases r : 0 < D i
    · exact Nat.le_of_eq (b i r).symm
    simp [A,decAt,marks,r]; split <;> simp
  have ns : ¬ CoversDist G (minus C A) D := by
    intro pay
    apply bad; apply delivers_mono G (show leBoard (minus C A) C from fun _ => Nat.sub_le ..)
    exact gather (fun i r => by simp [minus,b i r]) ok pay
  have q := piDist_gt_of_fail G h D ns
  have := minus_mass G sub
  have k := mass_decAt G (B:=marks D) (v:=y) (by simp [marks,p])
  rw [marks_count] at k
  unfold A at *; omega

end Prepub.Vicinal
