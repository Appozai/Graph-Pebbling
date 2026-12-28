import ThreeGraph
import Splitting

open GraphPebbling.Core
namespace TriGrowth
set_option maxHeartbeats 1800000
variable {k : Nat}

def box (C : Board (TkVert k)) (i : Fin k) : Board (TkVert k)
  | .g j => if j = i then C (.g j) else 0
  | .u j => if j = i then C (.u j) else 0
  | .w j => if j = i then C (.w j) else 0
  | .x j => if j = i then C (.x j) else 0
  | _ => 0

theorem packed {C : Board (TkVert k)} {y : TkVert k} {f : Fin k → Nat}
    (one : ∀ i, Delivers (TkGraph k) (box C i) y (f i)) :
    Delivers (TkGraph k) C y (total (List.finRange k) f) := by
  have all (l : List (Fin k)) :
      Delivers (TkGraph k) (fun v => total l (fun i => box C i v)) y (total l f) := by
    induction l with
    | nil => exact ⟨_,.refl _,Nat.zero_le _⟩
    | cons i l ih =>
      exact (delivers_split _ _ y (f i) (total l f)).mpr ⟨_,_,leBoard_refl _,one i,ih⟩
  apply delivers_mono _ _ (all (List.finRange k))
  intro v
  cases v with
  | a | z => simp [box,total_const]
  | g j | u j | w j | x j =>
    simp only [box,eq_comm (a:=j)]
    rw [total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)]; exact Nat.le_refl _

theorem inward {B : Board (TkVert k)} {u v : TkVert k}
    (e : u = v ∨ (TkGraph k).adj u v) {n : Nat} (h : 2*n ≤ B u) :
    Delivers (TkGraph k) B v n := by
  rcases e with rfl | e
  · exact ⟨_,.refl _,by omega⟩
  exact delivers_of_walkLen _ (WalkLen.step e (.refl _)) (by rw [Nat.mul_comm]; exact h)

theorem via (C : Board (TkVert k)) (i : Fin k) (u y : TkVert k)
    (he : (TkGraph k).adj (.x i) u) (hu : box C i u = C u)
    (e : u = y ∨ (TkGraph k).adj u y) :
    Delivers (TkGraph k) (box C i) y ((C u + C (.x i)/2)/2) := by
  let n := C (.x i)/2
  have ne : TkVert.x i ≠ u := by intro h; rw [← h] at he; exact (TkGraph k).irrefl _ he
  have extra := reach_add_right (TkGraph k) (single u (C u)) (reach_edge_push _ he n)
  have le : leBoard (addBoard (single (.x i) (2*n)) (single u (C u))) (box C i) := by
    intro v
    by_cases h : v = .x i
    · subst v; simp [addBoard,single,ne,box,n]; omega
    by_cases eq : v = u
    · subst v; simp [addBoard,single,h,hu]
    simp [addBoard,single,h,eq]
  obtain ⟨A,r,l⟩ := reach_mono (TkGraph k) le extra
  have a := l u
  simp [addBoard,single,n] at a
  obtain ⟨E,s,b⟩ := inward (B:=A) (n:=(C u + C (.x i)/2)/2) e (by omega)
  exact ⟨E,reach_trans r s,b⟩

theorem cap (hk : 1 ≤ k) {C : Board (TkVert k)} {t : TkVert k}
    (fail : ¬ Solves (TkGraph k) C t) {y : TkVert k} {n : Nat}
    (del : Delivers (TkGraph k) C y n) : n ≤ 7 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨d,hd,hw⟩ := walk hk y t
  have hl : 2^d ≤ 8 := Nat.pow_le_pow_right (n:=2) (by decide) hd
  obtain ⟨A,r,a⟩ := del
  obtain ⟨B,s,b⟩ := delivers_of_walkLen (TkGraph k) (B:=A) (k:=1) hw (by omega)
  exact fail ⟨B,reach_trans r s,b⟩

theorem mass_eq (C : Board (TkVert k)) :
    mass (TkGraph k) C = C .a + C .z + total (List.finRange k)
      (fun i => C (.g i)+C (.u i)+C (.w i)+C (.x i)) := by
  have h (f : Fin k → TkVert k) (l : List (Fin k)) :
      total (l.map f) C = total l (fun i => C (f i)) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  unfold mass TkGraph allTkVerts
  simp only [total_append,h,total_cons,total_nil,total_add]
  omega

/-- The three collections below are alternative plays, each starting from C.
The same x pile is explicitly tested twice. -/
theorem upper (hk : 1 ≤ k) : piK (TkGraph k) (connected hk) 1 ≤ 4*k+57 := by
  apply piK_le_of_upper
  intro t C hm
  apply Classical.byContradiction
  intro fail
  let L := List.finRange k
  let g (i : Fin k) := C (.g i)/2
  let u (i : Fin k) := (C (.u i)+C (.x i)/2)/2
  let w (i : Fin k) := (C (.w i)+C (.x i)/2)/2
  have a : C .a ≤ 7 := cap hk fail (y:=.a) ⟨_,.refl _,Nat.le_refl _⟩
  have z : C .z ≤ 7 := cap hk fail (y:=.z) ⟨_,.refl _,Nat.le_refl _⟩
  have hg : total L g ≤ 7 := by
    apply cap hk fail (y:=.a)
    apply packed
    intro i
    apply inward (k:=k) (u:=.g i) (v:=.a) (.inr True.intro)
    simp [box,g]; omega
  have hu : total L u ≤ 7 := by
    apply cap hk fail (y:=.z)
    exact packed fun i => via C i (.u i) .z rfl (by simp [box]) (.inr True.intro)
  let j : Fin k := ⟨0,hk⟩
  have hw : total L w ≤ 7 := by
    apply cap hk fail (y:=.w j)
    apply packed
    intro i
    apply via C i (.w i) (.w j) rfl (by simp [box])
    by_cases e : i = j
    · exact .inl (by rw [e])
    · exact .inr e
  have sum : total L (fun i => C (.g i)+C (.u i)+C (.w i)+C (.x i)) ≤
      total L (fun i => 4+2*g i+2*u i+2*w i) := by
    apply total_le_total
    intro i _
    unfold g u w
    omega
  simp only [total_add,total_const,total_scale_left,L,List.length_finRange] at sum
  rw [mass_eq] at hm
  unfold L at hg hu hw
  simp only [total_add] at hm
  omega
end TriGrowth
