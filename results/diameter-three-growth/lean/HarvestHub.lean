import Harvest
open GraphPebbling.Core
namespace TriGrowth.Small
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {k : Nat} {B C D : Board (TkVert k)} {x y t : TkVert k} {m n : Nat}

theorem gather_z (C : Board (TkVert k)) :
    Delivers (TkGraph k) (back C) .z (Z C) := by
  let B : Board (TkVert k) := fun v => if v=.z then 0 else back C v
  apply (delivers_split _ _ _ _ _).mpr
  refine ⟨single .z (C .z),B,?_,⟨_,.refl _,by simp [single]⟩,?_⟩
  · intro v;cases v <;> simp [B,back,addBoard,single]
  apply packed;intro i
  exact via B i (.u i) .z rfl (by simp [box]) (.inr True.intro)

theorem gather_u (C : Board (TkVert k)) (j : Fin k) :
    Delivers (TkGraph k) (back C) (.u j) (uj C j) := by
  let B : Board (TkVert k) := fun v => if v=.u j ∨ v=.x j then 0 else C v
  have e : Z B+rows C j/2=Z C := by
    have h : (fun i => rows C i/2)=(fun i => rows B i/2 +
        (if i=j then rows C j/2 else 0)) := by
      funext i;by_cases n : i=j
      · subst i;simp [B,rows]
      simp [B,rows,n]
    unfold Z;rw [h,total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)]
    simp [B,Nat.add_assoc]
  have t := move_half (gather_z B) (y:=.u j) True.intro
  let E : Board (TkVert k) := addBoard (single (.x j) (2*(C (.x j)/2))) (single (.u j) (C (.u j)))
  have d : Delivers (TkGraph k) E (.u j) (rows C j) := by
    have r := reach_add_right (TkGraph k) (single (.u j) (C (.u j)))
      (reach_edge_push (TkGraph k) (u:=.x j) (v:=.u j) rfl (C (.x j)/2))
    exact ⟨_,r,by simp [rows,single,addBoard,Nat.add_comm]⟩
  rw [uj,show Z C-rows C j/2=Z B by omega]
  apply (delivers_split _ _ _ _ _).mpr
  refine ⟨_,_,?_,t,d⟩
  intro v;cases v <;> simp [E,B,single,addBoard,back] <;> split <;> subst_vars <;> omega

theorem stock_line (C : Board (TkVert k)) (j : Fin k) :
    Delivers (TkGraph k) C (.u j) (gj C j / 2 + uj C j) :=
  merge (move_half (gather_g C j) (y:=.u j) rfl) (gather_u C j)

theorem rim_line (C : Board (TkVert k)) (j : Fin k) :
    Delivers (TkGraph k) C (.u j) (gj C j / 2 + wj C j / 2) :=
  merge (move_half (gather_g C j) (y:=.u j) rfl) (move_half (gather_w C j) (y:=.u j) rfl)

theorem gate_bound (fail : ¬ Solves (TkGraph k) C t) (j : Fin k)
    (n : TkVert.g j=t ∨ (TkGraph k).adj (.g j) t) :
    C (.g j) + uj C j/2 ≤ 1 ∧ C (.g j)+wj C j/4 ≤ 1 := by
  have u := near_cap fail n (merge (here (front C) (.g j))
    (move_half (gather_u C j) (y:=.g j) rfl))
  have w := near_cap fail n (merge (here (front C) (.g j))
    (move_half (move_half (gather_w C j) (y:=.u j) rfl) (y:=.g j) rfl))
  simp only [front] at u w;omega

theorem u_sum (C : Board (TkVert k)) (j : Fin k) : rows C j / 2 ≤ Z C := by
  have h := le_total_of_mem (f:=fun i => rows C i/2) (List.mem_finRange j)
  change rows C j / 2 ≤ total _ _ at h;unfold Z;omega
end TriGrowth.Small
