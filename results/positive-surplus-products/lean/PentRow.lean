import TwoFarProducts
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.TwoFar
namespace Prepub.Cycle
set_option maxHeartbeats 1500000
abbrev I := Fin 5
abbrev R := Board I
abbrev M := Board (I × I)
abbrev box := Cart pent pent
abbrev m (X : R) := mass pent X
abbrev pairs (X : R) := pairSum pent X
abbrev o (X : R) := oddCount pent X
abbrev plus := @addBoard I
abbrev half := @halfBoard I

def vec {α : Type} (a b c d e : α) (i : I) : α :=
  if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e

theorem five (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
theorem total5 (B : R) : m B = B 0+B 1+B 2+B 3+B 4 := by
  change B 0+(B 1+(B 2+(B 3+(B 4+0))))=_; omega
theorem parity (B : R) : m B = 2*pairs B+o B := mass_eq_two_pairSum_add_odd pent B
theorem odds (B : R) : o B ≤ 5 ∧ o B ≤ 4+B 0 := by
  have h := parity B
  have f : pairs B=B 0/2+(B 1/2+(B 2/2+(B 3/2+(B 4/2+0)))) := rfl
  have l := total5 B
  omega
theorem edge10 : pent.adj 1 0 := by simp [pent,arc]
theorem edge21 : pent.adj 2 1 := by simp [pent,arc]
theorem edge23 : pent.adj 2 3 := by simp [pent,arc]
theorem edge34 : pent.adj 3 4 := by simp [pent,arc]
theorem edge40 : pent.adj 4 0 := by simp [pent,arc]

theorem linear (t : Nat) (B : R) (l : 4*t+1 ≤ m B) : Delivers pent B 0 t := by
  induction t generalizing B with
  | zero => exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ t ih =>
    by_cases e : t=0
    · subst t; exact pent_partner.up B l
    have big : B 0≥1 ∨ B 1≥2 ∨ B 2≥4 ∨ B 3≥4 ∨ B 4≥2 := by
      have := total5 B; omega
    have one (i : I) (n : Nat) (w : WalkLen pent i 0 n) (b : 2^n≤B i)
        (a : 2^n≤4) : Delivers pent B 0 (t+1) := by
      let S := single i (1*2^n)
      let L := fun j => B j-S j
      have eq : addBoard L S=B := by
        funext j; by_cases z : j=i <;> simp [L,S,single,addBoard,z] <;> omega
      have h := mass_add pent L S
      rw [eq,show mass pent S = 1*2^n from mass_single _ _ _] at h
      change m B=m L+_ at h
      exact (delivers_split pent B 0 t 1).mpr
        ⟨L,S,by rw [eq]; exact leBoard_refl _,ih L (by omega),
          _,reach_walk_push pent w 1,by simp [single]⟩
    rcases big with i|i|i|i|i
    · exact one 0 0 (.refl _) i (by decide)
    · exact one 1 1 (.step edge10 (.refl _)) i (by decide)
    · exact one 2 2 (.step edge21 (.step edge10 (.refl _))) i (by decide)
    · exact one 3 2 (.step edge34 (.step edge40 (.refl _))) i (by decide)
    exact one 4 1 (.step edge40 (.refl _)) i (by decide)

def val (B : R) := max (max (B 0) ((m B+3*B 0-1)/4)) (if m B ≥ pairs B+6 then 2 else 0)

theorem score (B : R) :
    B 0 ≤ val B ∧ m B+3*B 0 ≤ 4*val B+4 ∧ (val B≤1 → m B≤pairs B+5) := by
  unfold val; split <;> omega

theorem gives (B : R) : Delivers pent B 0 (val B) := by
  by_cases z : val B≤B 0
  · exact ⟨_,.refl _,z⟩
  by_cases j : 4*val B+1 ≤ m B+3*B 0
  · let L := fun i => B i-single 0 (B 0) i
    have e : addBoard (single 0 (B 0)) L=B := by
      funext i; by_cases t : i=0 <;> simp [addBoard,single,L,t]
    have h := mass_add pent (single 0 (B 0)) L
    rw [e,mass_single] at h
    change m B=_+m L at h
    conv => rhs; rw [show val B=B 0+(val B-B 0) by omega]
    exact (delivers_split pent B 0 _ _).mpr ⟨_,_,by rw [e]; exact leBoard_refl _,
      ⟨_,.refl _,by simp [single]⟩,linear _ L (by omega)⟩
  have eq : val B=2 ∧ pairs B+6≤m B := by
    have zz : (m B+3*B 0-1)/4 < val B := by omega
    have h : val B = (if m B ≥ pairs B+6 then 2 else 0) := by
      apply Nat.max_eq_right
      have i : max (B 0) ((m B+3*B 0-1)/4) < val B := by omega
      unfold val at i; omega
    split at h <;> omega
  rw [eq.1]
  apply pent_partner.odd B
  have k := parity B
  change 2*5+1 ≤ m B + o B; omega

theorem half_m (B : R) : m (half B) = pairs B := mass_halfBoard pent B
theorem add_m (B D : R) : m (plus B D) = m B+m D := mass_add pent _ _
theorem plus0 (B D : R) : plus B D 0 = B 0+D 0 := rfl
theorem half0 (B : R) : half B 0=B 0/2 := rfl
end Prepub.Cycle
