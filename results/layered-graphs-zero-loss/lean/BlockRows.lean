import BlockActivation
import BlockPlan
import DonorPack
open GraphPebbling.Core GraphPebbling.PaperD
namespace Blocks
open BlockCost
set_option maxHeartbeats 1100000
variable {D m l : Nat} {s : Fin (D-3) → Nat}
abbrev V {D : Nat} (s : Fin (D-3) → Nat) (m l : Nat) := LambdaVert D s m l
abbrev G {D : Nat} (s : Fin (D-3) → Nat) (m l : Nat) := LambdaTTF D s m l
abbrev ids (m : Nat) := List.finRange m
abbrev left (l : Nat) (i : Fin m) : Fin (m+l) := ⟨i.val,by omega⟩
abbrev right (m : Nat) (i : Fin l) : Fin (m+l) := ⟨m+i.val,by omega⟩
def together (m l : Nat) (f : Fin (m+l) → Nat) (i : Fin m) :=
  f (left l i) + (if h : i.val < l then f (right m ⟨i.val,h⟩) else 0)

theorem sum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs <;> simp_all
private theorem total_finRange_add (a b : Nat) (f : Fin (a + b) → Nat) :
    total (List.finRange (a + b)) f =
    total (List.finRange a) (fun x => f ⟨x.val, by omega⟩) +
    total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hL : total (List.finRange ((a + b) + 1)) f =
        total (List.finRange (a + b)) (fun x => f x.castSucc) + f (Fin.last (a + b)) := by
      rw [List.finRange_succ_last, total_append, sum_map, total_cons, total_nil, Nat.add_zero]
    have hR : total (List.finRange (b + 1)) (fun x => f ⟨a + x.val, by omega⟩) =
        total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) + f ⟨a + b, by omega⟩ := by
      rw [List.finRange_succ_last, total_append, sum_map, total_cons, total_nil]
      simp only [Nat.add_zero]
      congr 1
    change total (List.finRange ((a + b) + 1)) f = _
    rw [hL, ih (fun x => f x.castSucc), hR]
    have h1 : total (List.finRange a) (fun x : Fin a => f (⟨x.val, by omega⟩ : Fin (a + b)).castSucc) =
        total (List.finRange a) (fun x : Fin a => f ⟨x.val, by omega⟩) :=
      total_congr (fun _ _ => rfl)
    have h2 : total (List.finRange b) (fun x : Fin b => f (⟨a + x.val, by omega⟩ : Fin (a + b)).castSucc) =
        total (List.finRange b) (fun x : Fin b => f ⟨a + x.val, by omega⟩) :=
      total_congr (fun _ _ => rfl)
    have h3 : f (Fin.last (a + b)) = f ⟨a + b, by omega⟩ := rfl
    rw [h1, h2, h3]; omega

theorem pack (hl : l ≤ m) (f : Fin (m+l) → Nat) :
    total (ids (m+l)) f = total (ids m) (together m l f) := by
  unfold ids together
  rw [total_finRange_add,total_add,Donor.extend_sum hl (fun j => f (right m j))]

variable (B : Board (V s m l))
abbrev bit (j : Fin (m+l)) := B (.mid j) % 2
abbrev topHalf (j : Fin (m+l)) := grpPairs B j + grpOdds B j
abbrev sing {α : Type} [Inhabited α] (i : Fin m) (f : Fin (m+l) → α) :=
  if h : i.val < l then f (right m ⟨i.val,h⟩) else default

theorem triple_os (i : Fin m) : grpOdds B (left l i) ≤ 3 := by
  have e : (groupVerts (D:=D) (s:=s) (r3:=m) (r1:=l) (left l i)).length = 3 := by
    unfold groupVerts; rw [dite_eq_left i.isLt]; simp
  apply Nat.le_trans _ (Nat.le_of_eq e)
  have h := total_le_total (xs:=groupVerts (left l i)) (f:=fun x => B x%2) (g:=fun _ => 1)
    (by intro x _; omega)
  rwa [total_const,Nat.mul_one] at h

theorem single_os (i : Fin l) : grpOdds B (right m i) ≤ 1 := by
  unfold grpOdds groupVerts
  rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
  simp only [total_cons,total_nil]; omega

def row (i : Fin m) : Row where
  w := bit B (left l i)
  t := topHalf B (left l i)
  o := grpOdds B (left l i)
  v := sing i (bit B)
  u := sing i (topHalf B)
  b := sing i (grpOdds B)
  paired := decide (i.val < l)
  hw := by unfold bit; omega
  hv := by unfold sing; split; unfold bit; omega; exact Nat.zero_le _
  ho := triple_os B i
  hb := by unfold sing; split; exact single_os B _; exact Nat.zero_le _
  ht := by unfold topHalf; omega
  hu := by unfold sing; split; unfold topHalf; omega; exact Nat.le_refl _
  absent := by intro h; simp at h; simp [sing,Nat.not_lt.mpr h]

def rows := (ids m).map (row B)
@[simp] theorem length_rows : (rows B).length = m := by simp [rows,ids]

theorem row_odd (hl : l ≤ m) :
    total (rows B) Row.odd =
      total (ids (m+l)) (bit B) + total (ids (m+l)) (grpOdds B) := by
  unfold rows
  rw [sum_map,pack hl,pack hl,←total_add]
  apply total_congr
  intro i _
  simp only [Row.odd,row,sing,together]
  split <;> change _ + _ + _ + _ = _ <;> simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

theorem raw (F : Board (V s m l)) :
    mass (G s m l) F =
      F .v0 + total (ids (D-3)) (upMass F) +
      total (ids (m+l)) (fun i => F (.mid i)) +
      total (ids (m+l)) (fun i => total (groupVerts i) F) + F .vx := by
  unfold mass G upMass ids
  rw [lambda_total_eq,←total_bot_eq_sum_groups]
  simp only [Nat.add_assoc]

theorem mass_eq (hl : l ≤ m) :
    mass (G s m l) B = B .v0 + total (ids (D-3)) (upMass B) +
      2*midPairs B + total (rows B) Row.odd + 2*botPool B + B .vx%2 := by
  have mi : total (ids (m+l)) (fun i => B (.mid i)) =
      2*midPairs B + total (ids (m+l)) (bit B) := by
    unfold midPairs ids bit
    rw [←total_scale_left,←total_add]; apply total_congr; intro i _; omega
  have bo : total (ids (m+l)) (fun i => total (groupVerts i) B) =
      2*total (ids (m+l)) (grpPairs B) + total (ids (m+l)) (grpOdds B) := by
    rw [←total_scale_left,←total_add]
    apply total_congr; intro i _
    unfold grpPairs grpOdds
    rw [←total_scale_left,←total_add]; apply total_congr; intro x _; omega
  rw [raw,mi,bo,row_odd B hl]
  unfold ids botPool; omega

theorem ceil_eq (hl : l ≤ m) :
    ceilHalfMass (G s m l) B = (B .v0 + 1)/2 +
      total (ids (D-3)) (fun j => upPairs B j + upOdds B j) +
      midPairs B + total (rows B) Row.odd + botPool B + B .vx%2 := by
  let F := fun x => (B x+1)/2
  change mass (G s m l) F = _
  have up : upMass F = fun j => upPairs B j + upOdds B j := by
    funext j; unfold upMass upPairs upOdds F
    rw [←total_add]; apply total_congr; intro x _; omega
  have mi : total (ids (m+l)) (fun i => F (.mid i)) =
      midPairs B + total (ids (m+l)) (bit B) := by
    unfold midPairs ids bit F
    rw [←total_add]; apply total_congr; intro i _; omega
  have bo : total (ids (m+l)) (fun i => total (groupVerts i) F) =
      total (ids (m+l)) (grpPairs B) + total (ids (m+l)) (grpOdds B) := by
    rw [←total_add]
    apply total_congr; intro i _
    unfold grpPairs grpOdds F
    rw [←total_add]; apply total_congr; intro x _; omega
  rw [raw,up,mi,bo,row_odd B hl]
  unfold ids botPool F; omega
end Blocks
