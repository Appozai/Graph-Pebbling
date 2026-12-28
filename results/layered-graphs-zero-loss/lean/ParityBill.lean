import ParityLabels
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Parity
set_option maxHeartbeats 1600000
variable {D m l : Nat} {s : Fin (D-3) → Nat}
variable {xs : List (Fin m)} {i : Fin m}

theorem tagged (hi : i ∈ xs) (h : i.val < l) (ys : List (V s m l)) :
    (ys.map (tag xs)).count (some i) =
    ys.count (tri i 0) + ys.count (tri i 1) + ys.count (tri i 2) + ys.count (.bot1 ⟨i.val,h⟩) := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    rw [List.map_cons,List.count_cons,ih]
    cases a with
    | v0 | vx | up | mid => simp [Blocks.compare,tri,tag]
    | bot3 j u =>
      by_cases e : j=i
      · subst j
        have hu : u=0 ∨ u=1 ∨ u=2 := by omega
        rcases hu with rfl|rfl|rfl <;>
          simp [tri,tag,hi] <;> omega
      simp [Blocks.compare,tri,tag,e]
    | bot1 j =>
      by_cases e : j.val = i.val
      · have r : j = ⟨i.val,h⟩ := Fin.ext e
        subst j
        simp [tri,tag,i.isLt,hi]; omega
      have n : j ≠ ⟨i.val,h⟩ := fun a => e (congrArg Fin.val a)
      simp only [List.count_cons,Blocks.compare,tri,tag]
      split
      · rename_i u
        have a : (⟨j.val,u⟩ : Fin m) ≠ i := fun b => e (congrArg Fin.val b)
        simp [a,n]
      simp [n]

theorem odd_formula (h : i.val < l) (B : Board (V s m l)) :
    (row B i).odd = B (.mid (left l i))%2 + (B (tri i 0)%2+B (tri i 1)%2+B (tri i 2)%2) +
      B (.mid (right m ⟨i.val,h⟩))%2 + B (.bot1 ⟨i.val,h⟩)%2 := by
  unfold Row.odd; rw [odd_tri]
  have e : grpOdds B (right m ⟨i.val,h⟩) = B (.bot1 ⟨i.val,h⟩)%2 := by
    unfold grpOdds groupVerts
    rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    simp
  simp [row,sing,bit,h,e]

theorem gain (h : i.val < l) (B : Board (V s m l)) (par : (row B i).odd%2=1) :
    (row B i).improved = 1 := by
  have pp : (row B i).paired = true := by simp [row,h]
  let x := row B i
  have a := (gamma x.hw x.hv x.ho x.hb x.ht x.hu).1
  apply ite_eq_left
  refine ⟨pp,?_⟩
  change x.odd%2 = 1 at par
  change bill x.w x.t x.o x.v x.u x.b ≤ 7
  unfold bill at *; unfold Row.odd at par; omega

theorem row_gain (hi : i ∈ xs) (h : i.val < l) (B C : Board (V s m l))
    (src dst : List (V s m l)) (fixed : ∀ j, C (.mid j) = B (.mid j))
    (bal : ∀ x, C x + src.count x = B x + dst.count x)
    (par : ((row B i).odd + (src.map (tag xs)).count (some i) +
      (dst.map (tag xs)).count (some i))%2=1) :
    (row C i).improved=1 := by
  apply gain h
  rw [odd_formula h, fixed, fixed]
  rw [odd_formula h,tagged hi h,tagged hi h] at par
  have a := bal (tri i 0)
  have b := bal (tri i 1)
  have c := bal (tri i 2)
  have d := bal (.bot1 ⟨i.val,h⟩)
  omega
end Parity
