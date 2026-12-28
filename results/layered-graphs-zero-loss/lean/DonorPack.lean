import DonorBlock
open GraphPebbling.Core GraphPebbling.PaperD
namespace Donor
set_option maxHeartbeats 1600000
local infixl:65 " ⊞ " => addBoard
variable {D m l : Nat} {s : Fin (D-3) → Nat}
abbrev V {D : Nat} (s : Fin (D-3) → Nat) (m l : Nat) := LambdaVert D s m l
abbrev mark (S : V s m l → Bool) (x : V s m l) := if S x then 1 else 0

def hits (S : V s m l → Bool) (i : Fin m) :=
  total (List.finRange 3) (fun t => mark S (.bot3 i t)) +
    (if h : i.val < l then mark S (.bot1 ⟨i.val,h⟩) else 0)

theorem hits_le (S : V s m l → Bool) (i : Fin m) : hits S i ≤ 4 := by
  have a : total (List.finRange 3) (fun t => mark S (.bot3 i t)) ≤
      total (List.finRange 3) (fun _ => 1) := by
    apply total_le_total; intro t _; unfold mark; split <;> decide
  rw [total_const,List.length_finRange] at a
  unfold hits; split
  · unfold mark at *; split <;> omega
  omega

theorem extend_sum (hl : l ≤ m) (f : Fin l → Nat) :
    total (List.finRange m) (fun i => if h : i.val < l then f ⟨i.val,h⟩ else 0) =
      total (List.finRange l) f := by
  induction hl with
  | refl =>
    apply total_congr; intro i _
    rw [dite_eq_left i.isLt]
  | @step n hn ih =>
    rw [List.finRange_succ_last,total_append,total_cons,total_nil]
    have a : ∀ {α β : Type} (t : List α) (g : α → β) (F : β → Nat),
        total (t.map g) F = total t (fun j => F (g j)) := by
      intro α β t g F
      induction t <;> simp_all only [List.map_nil,List.map_cons,total_cons,total_nil]
    rw [a]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.not_lt.mpr hn,↓reduceDIte,Nat.add_zero]
    exact ih

theorem hit_sum (hl : l ≤ m) (S : V s m l → Bool) :
    total (List.finRange m) (hits S) = botSetSize S := by
  unfold hits botSetSize
  rw [total_add,extend_sum hl (fun j => mark S (.bot1 j))]
  exact total_bot_eq_sum_groups (mark S)

def part (S : V s m l → Bool) (i : Fin m) : Board (V s m l) :=
  let B := lambdaBqS 0 S
  single .vx (2*(5-hits S i)) ⊞ single (.bot3 i 0) (B (.bot3 i 0)) ⊞
    single (.bot3 i 1) (B (.bot3 i 1)) ⊞ single (.bot3 i 2) (B (.bot3 i 2)) ⊞
    (if h : i.val < l then single (.bot1 ⟨i.val,h⟩) (B (.bot1 ⟨i.val,h⟩)) else fun _ => 0)

theorem play (S : V s m l → Bool) (i : Fin m) {z : V s m l}
    (e : ∀ j, (LambdaTTF D s m l).adj (.mid j) z) :
    Reach (LambdaTTF D s m l) (part S i) (single z 2) := by
  let j : Fin (m+l) := ⟨i.val,by omega⟩
  let B := lambdaBqS 0 S
  have g (t : Fin 3) : (LambdaTTF D s m l).adj (.bot3 i t) (.mid j) := decide_eq_true rfl
  have v (t : Fin 3) : (LambdaTTF D s m l).adj .vx (.bot3 i t) := rfl
  have u (t : Fin 3) : B (.bot3 i t) ≤ 2 := by simp only [B,lambdaBqS]; split <;> decide
  have r (t : Fin 3) : B (.bot3 i t) = mark S (.bot3 i t) + 1 := by
    simp only [B,mark,lambdaBqS]; split <;> decide
  have three : List.finRange 3 = [0,1,2] := rfl
  by_cases a : i.val < l
  · let d : Fin l := ⟨i.val,a⟩
    let k : Fin (m+l) := ⟨m+d.val,by omega⟩
    have b : B (.bot1 d) ≤ 2 := by simp only [B,lambdaBqS]; split <;> decide
    have c : B (.bot1 d) = mark S (.bot1 d) + 1 := by simp only [B,mark,lambdaBqS]; split <;> decide
    have h := joint (e j) (e k) (g 0) (g 1) (by rfl : (LambdaTTF D s m l).adj (.bot3 i 2) (.bot1 d))
      (decide_eq_true rfl) (v 0) (v 1) (v 2) (by rfl) _ _ _ _ (u 0) (u 1) (u 2) b
    have he : 5-hits S i = 9-(B (.bot3 i 0)+B (.bot3 i 1)+B (.bot3 i 2)+B (.bot1 d)) := by
      simp only [hits,three,total_cons,total_nil,a,↓reduceDIte,r,c,d]; omega
    unfold part
    simp only [he,a,↓reduceDIte]
    exact h
  have h := solo (e j) (g 0) (g 1) (g 2) (v 0) (v 1) (v 2) _ _ _ (u 0) (u 1) (u 2)
  have he : 5-hits S i = 8-(B (.bot3 i 0)+B (.bot3 i 1)+B (.bot3 i 2)) := by
    simp only [hits,three,total_cons,total_nil,a,↓reduceDIte,r]; omega
  unfold part
  simp only [he,a,↓reduceDIte]
  exact h

theorem within (hl : l ≤ m) (S : V s m l → Bool) (q : Nat) (capacity : 5*m ≤ q+botSetSize S) :
    leBoard (fun x => total (List.finRange m) (fun i => part S i x)) (lambdaBqS q S) := by
  intro x
  change total (List.finRange m) (fun i => part S i x) ≤ _
  have splitone (i : Fin m) (x : V s m l) :
      (if h : i.val < l then single (.bot1 ⟨i.val,h⟩) (lambdaBqS 0 S (.bot1 ⟨i.val,h⟩))
        else (fun _ => 0 : Board (V s m l))) x =
      (if h : i.val < l then single (.bot1 ⟨i.val,h⟩) (lambdaBqS 0 S (.bot1 ⟨i.val,h⟩)) x else 0) := by
    split <;> rfl
  cases x with
  | vx =>
    have eq : total (List.finRange m) (fun i => part S i .vx + 2*hits S i) =
        total (List.finRange m) (fun _ => 10) := by
      apply total_congr
      intro i _
      have := hits_le S i
      simp [part,addBoard,splitone,single]; omega
    rw [total_add,total_scale_left,hit_sum hl,total_const,List.length_finRange] at eq
    simp only [lambdaBqS]; omega
  | bot3 j t =>
    have eq : total (List.finRange m) (fun i => part S i (.bot3 j t)) =
        total (List.finRange m) (fun i => if i=j then lambdaBqS q S (.bot3 j t) else 0) := by
      apply total_congr
      intro i _
      by_cases h : i=j
      · subst i
        have a : t=0 ∨ t=1 ∨ t=2 := by omega
        rcases a with rfl | rfl | rfl <;> simp only [part,addBoard,splitone] <;> simp [single,lambdaBqS]
      simp [part,addBoard,splitone,single,h,Ne.symm h]
    rw [eq,total_ite_eq (List.nodup_finRange _) (List.mem_finRange _)]; exact Nat.le_refl _
  | bot1 j =>
    let a : Fin m := ⟨j.val,by omega⟩
    have eq : total (List.finRange m) (fun i => part S i (.bot1 j)) =
        total (List.finRange m) (fun i => if i=a then lambdaBqS q S (.bot1 j) else 0) := by
      apply total_congr
      intro i _
      by_cases h : i=a
      · subst i; simp [part,addBoard,single,a,j.isLt,lambdaBqS]
      simp [part,addBoard,splitone,single,h]
      intro ht he
      have e := congrArg Fin.val he
      exact False.elim (h (Fin.ext e.symm))
    rw [eq,total_ite_eq (List.nodup_finRange _) (List.mem_finRange _)]; exact Nat.le_refl _
  | _ =>
    apply Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero ?_)) (Nat.zero_le _)
    intro i _
    simp [part,addBoard,splitone,single]
end Donor
