import ThreeGraph
open GraphPebbling.Core
namespace TriGrowth
set_option maxHeartbeats 4000000
variable {k : Nat}

def amount (C : Board (TkVert k)) (i : Fin k) :=
  2*C (.g i)+C (.u i)+C (.x i)/2+C (.w i)
def value (C : Board (TkVert k)) (i : Fin k) := score (amount C i) (C (.w i))
def potential (C : Board (TkVert k)) :=
  3*C .a + C .z + total (List.finRange k) (value C)

theorem shift {a b w v : Nat} (le : a ≤ b) (hw : w ≤ v) :
    score a v ≤ score b w := by
  by_cases h : a < b
  · exact less h
  have e : a = b := by omega
  subst b
  unfold score; split <;> split <;> omega

theorem local_cost {a b w v : Nat}
    (h : (b < a) ∨ (b ≤ a ∧ w ≤ v)) :
    score b v ≤ score a w := by
  rcases h with h|⟨h,e⟩
  · exact less h
  · exact shift h e

theorem step {C B : Board (TkVert k)} (m : Step (TkGraph k) C B) :
    potential B ≤ potential C := by
  obtain ⟨x,y,e,_,src,dst,oth⟩ := m
  unfold potential
  cases x with
  | a =>
    cases y with
    | a =>
      contradiction
    | z =>
      contradiction
    | g j =>
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l + (if l = j then 2 else 0) := by
        by_cases hj : l = j
        · subst l
          have hu := oth (.u j) (by simp) (by simp)
          have hw := oth (.w j) (by simp) (by simp)
          have hx := oth (.x j) (by simp) (by simp)
          simp only [ite_true]
          have ha : amount B j = amount C j + 2 := by unfold amount; omega
          unfold value
          rw [ha,hw]
          exact two |>.2
        have hg := oth (.g l) (by simp) (by simp [hj])
        have hu := oth (.u l) (by simp) (by simp)
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx,hj]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      simp only [total_add] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)] at h
      omega
    | u j =>
      contradiction
    | w j =>
      contradiction
    | x j =>
      contradiction
  | z =>
    cases y with
    | a =>
      contradiction
    | z =>
      contradiction
    | g j =>
      contradiction
    | u j =>
      have ha := oth .a (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l + (if l = j then 2 else 0) := by
        by_cases hj : l = j
        · subst l
          have hg := oth (.g j) (by simp) (by simp)
          have hw := oth (.w j) (by simp) (by simp)
          have hx := oth (.x j) (by simp) (by simp)
          simp only [ite_true]
          have ha : amount B j = amount C j + 1 := by unfold amount; omega
          unfold value
          rw [ha,hw]
          exact inc
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp) (by simp [hj])
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx,hj]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      simp only [total_add] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)] at h
      omega
    | w j =>
      contradiction
    | x j =>
      contradiction
  | g i =>
    cases y with
    | a =>
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l + (if l = i then 3 else 0) ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hu := oth (.u i) (by simp) (by simp)
          have hw := oth (.w i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          simp only [ite_true]
          have ha : amount C i = amount B i + 4 := by unfold amount; omega
          unfold value
          rw [ha,hw]
          exact four (by unfold amount; omega)
        have hg := oth (.g l) (by simp [hi]) (by simp)
        have hu := oth (.u l) (by simp) (by simp)
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx,hi]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      simp only [total_add] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)] at h
      omega
    | z =>
      contradiction
    | g j =>
      change i ≠ j at e
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l + (if l = i then 3 else 0) ≤ value C l + (if l = j then 2 else 0) := by
        by_cases hi : l = i
        · subst l
          have hu := oth (.u i) (by simp) (by simp)
          have hw := oth (.w i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          simp only [ite_true,ite_eq_right e,Nat.add_zero]
          have ha : amount C i = amount B i + 4 := by unfold amount; omega
          unfold value
          rw [ha,hw]
          exact four (by unfold amount; omega)
        by_cases hj : l = j
        · subst l
          have hu := oth (.u j) (by simp) (by simp)
          have hw := oth (.w j) (by simp) (by simp)
          have hx := oth (.x j) (by simp) (by simp)
          simp only [ite_true,ite_eq_right (Ne.symm e),Nat.add_zero]
          have ha : amount B j = amount C j + 2 := by unfold amount; omega
          unfold value
          rw [ha,hw]
          exact two |>.2
        have hg := oth (.g l) (by simp [hi]) (by simp [hj])
        have hu := oth (.u l) (by simp) (by simp)
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx,hi,hj]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      simp only [total_add] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)] at h
      omega
    | u j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hw := oth (.w i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp [hi]) (by simp)
        have hu := oth (.u l) (by simp) (by simp [hi])
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
    | w j =>
      contradiction
    | x j =>
      contradiction
  | u i =>
    cases y with
    | a =>
      contradiction
    | z =>
      have ha := oth .a (by simp) (by simp)
      have part (l : Fin k) : value B l + (if l = i then 1 else 0) ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hw := oth (.w i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          simp only [ite_true]
          have ha : amount C i = amount B i + 2 := by unfold amount; omega
          unfold value
          rw [ha,hw]
          exact two |>.1
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp [hi]) (by simp)
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx,hi]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      simp only [total_add] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)] at h
      omega
    | g j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hw := oth (.w i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp) (by simp [hi])
        have hu := oth (.u l) (by simp [hi]) (by simp)
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
    | u j =>
      contradiction
    | w j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp [hi]) (by simp)
        have hw := oth (.w l) (by simp) (by simp [hi])
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
    | x j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hw := oth (.w i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp [hi]) (by simp)
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp) (by simp [hi])
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
  | w i =>
    cases y with
    | a =>
      contradiction
    | z =>
      contradiction
    | g j =>
      contradiction
    | u j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp) (by simp [hi])
        have hw := oth (.w l) (by simp [hi]) (by simp)
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
    | w j =>
      change i ≠ j at e
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l + (if l = i then 1 else 0) ≤ value C l + (if l = j then 1 else 0) := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hu := oth (.u i) (by simp) (by simp)
          have hx := oth (.x i) (by simp) (by simp)
          simp only [ite_true,ite_eq_right e,Nat.add_zero]
          have ha : amount C i = amount B i + 2 := by unfold amount; omega
          unfold value
          rw [ha,← src]
          exact twow
        by_cases hj : l = j
        · subst l
          have hg := oth (.g j) (by simp) (by simp)
          have hu := oth (.u j) (by simp) (by simp)
          have hx := oth (.x j) (by simp) (by simp)
          simp only [ite_true,ite_eq_right (Ne.symm e),Nat.add_zero]
          have ha : amount B j = amount C j + 1 := by unfold amount; omega
          unfold value
          rw [ha,dst]
          exact incw
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp) (by simp)
        have hw := oth (.w l) (by simp [hi]) (by simp [hj])
        have hx := oth (.x l) (by simp) (by simp)
        simp [value,amount,hg,hu,hw,hx,hi,hj]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      simp only [total_add] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)] at h
      rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)] at h
      omega
    | x j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hu := oth (.u i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp) (by simp)
        have hw := oth (.w l) (by simp [hi]) (by simp)
        have hx := oth (.x l) (by simp) (by simp [hi])
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
  | x i =>
    cases y with
    | a =>
      contradiction
    | z =>
      contradiction
    | g j =>
      contradiction
    | u j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hw := oth (.w i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp) (by simp [hi])
        have hw := oth (.w l) (by simp) (by simp)
        have hx := oth (.x l) (by simp [hi]) (by simp)
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
    | w j =>
      change i = j at e
      subst j
      have ha := oth .a (by simp) (by simp)
      have hz := oth .z (by simp) (by simp)
      have part (l : Fin k) : value B l ≤ value C l := by
        by_cases hi : l = i
        · subst l
          have hg := oth (.g i) (by simp) (by simp)
          have hu := oth (.u i) (by simp) (by simp)
          apply local_cost; unfold amount; omega
        have hg := oth (.g l) (by simp) (by simp)
        have hu := oth (.u l) (by simp) (by simp)
        have hw := oth (.w l) (by simp) (by simp [hi])
        have hx := oth (.x l) (by simp [hi]) (by simp)
        simp [value,amount,hg,hu,hw,hx]
      have h := total_le_total (xs:=List.finRange k) (fun l _ => part l)
      omega
    | x j =>
      contradiction

theorem bounded {B : Board (TkVert k)} (play : Reach (TkGraph k) (tkInitBoard k) B) :
    3*B .a ≤ k := by
  have ini : potential (tkInitBoard k) = k := by
    have he : value (tkInitBoard k) = fun _ => 1 := by
      funext i; simp [value,amount,score,tkInitBoard]
    unfold potential
    rw [he]
    simp [total_const,tkInitBoard]
  have h : potential B ≤ k := by
    induction play with
    | refl => exact Nat.le_of_eq ini
    | tail _ m ih => exact Nat.le_trans (step m) ih
  unfold potential at h
  omega

theorem lower (hk : 1 ≤ k) : 7*k < piK (TkGraph k) (connected hk) (k/3+1) := by
  have fail : ¬ Delivers (TkGraph k) (tkInitBoard k) .a (k/3+1) := by
    rintro ⟨B,r,h⟩
    have := bounded r
    omega
  have := piK_gt_of_fail _ (connected hk) _ fail
  rwa [tkInitBoard_mass] at this
end TriGrowth
