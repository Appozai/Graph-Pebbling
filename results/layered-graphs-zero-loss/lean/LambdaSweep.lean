import LambdaSeparator
import LayerMoves
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace StdAll
set_option maxHeartbeats 1300000
variable {D : Nat}

theorem order (hD : 4 ≤ D) : (G D).order = 8*m D := by
  rw [lambdaStd_order D hD,show 8*m D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,
    Nat.sub_add_cancel (by omega : 3 ≤ D)]

abbrev upper (D : Nat) : List (V D) := upperLayersUpTo (D-3) (Nat.le_refl _)
abbrev groups (i : I D) : List (V D) := groupVerts i
abbrev ids (D : Nat) := List.finRange (m D+m D)
def low (C : Board (V D)) :=
  total (ids D) (fun i => C (.mid i) + total (groups i) C) + C .vx

theorem sum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    total (l.map g) f = total l (fun i => f (g i)) := by
  induction l <;> simp_all

theorem sum_prefix (C : Board (V D)) (k : Nat) (hk : k ≤ D-3) :
    total (upperLayersUpTo k hk) C = C .v0 +
      total (List.finRange k) (fun i =>
       total (List.finRange (stdWidths D ⟨i.val,by omega⟩))
         (fun t => C (.up ⟨i.val,by omega⟩ t))) := by
  induction k with
  | zero => simp [upperLayersUpTo]
  | succ k ih =>
    rw [upperLayersUpTo,total_append,ih,List.finRange_succ_last]
    simp only [upperLayerVerts,total_append,sum_map,total_cons,total_nil,Nat.add_zero,Nat.add_assoc]
    rfl

theorem split_mass (C : Board (V D)) : mass (G D) C = total (upper D) C + low C := by
  unfold mass G LambdaStd LambdaCanon low ids groups upper
  rw [lambda_total_eq,sum_prefix,total_add,←total_bot_eq_sum_groups]
  simp only [Nat.add_assoc]

theorem low_add (A B : Board (V D)) : low (addBoard A B) = low A + low B := by
  unfold low addBoard
  simp only [total_add]
  omega

theorem size_low : low (fun _ : V D => 1) = 6*m D+1 := by
  unfold low groups ids
  rw [total_add,←total_bot_eq_sum_groups (fun _ : V D => 1)]
  simp only [total_const,List.length_finRange]
  omega

theorem load_val (C : Board (V D)) (l : List (V D)) (x : V D) :
    load C l x = total l (fun y => single x (C x) y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : x=a
    · subst a; simp [load,addBoard,ih,single]
    simp [load,addBoard,ih,single,h,Ne.symm h]

theorem append_rev (C : Board (V D)) (l t : List (V D)) :
    load C (l ++ t) = addBoard (load C t) (load C l) := by
  funext x; simp only [load_val,total_append,addBoard,Nat.add_comm]

theorem step_bound {M w q a b : Nat} (hw : 1 ≤ w) (ha : a ≤ w)
    (h : M+1 ≤ w*(q+1)) :
    M + (2*b+a) + 1 ≤ w*2*(sends a b q+1) := by
  have hb := Nat.mul_le_mul_right b hw
  rw [Nat.one_mul] at hb
  rcases sends_cases a b q with ⟨_,e⟩ | ⟨_,e⟩
  · rw [e]; simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w 2] at *
    omega
  · have hq := Nat.mul_le_mul_left w (show q+a ≤ 2*((q+a)/2)+1 by omega)
    have aa := Nat.mul_le_mul_right a hw
    rw [e]; simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_left_comm w 2] at *
    omega

theorem sweep (C : Board (V D)) (k : Nat) (hk : k ≤ D-3)
    (t : List (V D)) (join : ∀ u ∈ upperLayerVerts k hk, ∀ v ∈ t, (G D).adj u v) :
    ∃ y, Aim (G D) (load C (upperLayersUpTo k hk)) t y ∧
      total (upperLayersUpTo k hk) C + 1 ≤ 2^(k+1)*(y+1) := by
  induction k generalizing t with
  | zero =>
    have h : load C (upperLayersUpTo 0 hk) = single .v0 (C .v0) := by
      funext x; simp [upperLayersUpTo,load,addBoard]
    rw [h]
    exact ⟨_,aim_site _ (join .v0 (by simp [upperLayerVerts])) _,by simp [upperLayersUpTo]; omega⟩
  | succ k ih =>
    let l : List (V D) := upperLayerVerts (k+1) hk
    have len : l.length = 2^(k+1) := by
      let j : Fin (D-3) := ⟨k,by omega⟩
      exact (List.length_map (f:=fun x => (LambdaVert.up j x : V D)) (as:=List.finRange (stdWidths D j))).trans List.length_finRange
    have pos : 1 ≤ 2^(k+1) := Nat.two_pow_pos _
    have ne : l ≠ [] := fun e => by simp [e] at len; omega
    have adj : ∀ u ∈ upperLayerVerts k (by omega), ∀ v ∈ l, (G D).adj u v := by
      intro u hu v hv
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      apply touches; left
      cases k with
      | zero => simp [upperLayerVerts] at hu; subst u; rfl
      | succ k => obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu; rfl
    obtain ⟨q,hq,hm⟩ := ih (by omega) l adj
    have ha : odds C l ≤ 2^(k+1) := by
      have hl : total l (fun _ => 1) = 2^(k+1) := by simp [total_const,len]
      rw [←hl]; exact total_le_total (by intro x _; omega)
    rw [upperLayersUpTo,append_rev,total_append,Nat.pow_succ _ (k+1)]
    refine ⟨_,dispatch_layer C ne join hq,?_⟩
    rw [LayerMoves.count C l]
    exact step_bound pos ha hm
end StdAll
