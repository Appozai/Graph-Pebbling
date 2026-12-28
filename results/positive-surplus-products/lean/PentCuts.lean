import PentBox
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.TwoFar
namespace Prepub.Cycle
set_option maxHeartbeats 1400000
variable {A B C D E : R} {i k : Nat}

theorem save (C : R) (k i : Nat) (p : i ≤ C 0) (a : i+5 ≤ k) (l : k ≤ m C) :
    ∃ T, Ready C T ∧ k ≤ m (rest C T) ∧ i ≤ rest C T 0 ∧ m C ≤ 2*m T+k+1 := by
  let S : R := single 0 i
  let X := fun j => C j-S j
  have eq : plus X S=C := by
    funext j; by_cases e : j=0 <;> simp [X,S,plus,addBoard,single,e] <;> omega
  have hx := add_m X S
  rw [eq,show m S=i from mass_single _ _ _] at hx
  have := parity X
  have := odds X
  obtain ⟨T,h,r⟩ := trim_board pent (half X) ((m C-k)/2)
    (show _ ≤ m (half X) by rw [half_m]; omega)
  change m T=_ at r
  have lim (j) := Nat.le_trans (Nat.mul_le_mul_left 2 (h j)) (ready X j)
  have t : Ready C T := by
    intro j; exact Nat.le_trans (lim j) (Nat.sub_le _ _)
  have := rest_m _ _ t
  refine ⟨T,t,by omega,?_,by omega⟩
  have u := lim 0
  simp [X,S,single] at u; unfold rest; omega

theorem Bad.root (h : Bad A B C D E) : m A ≤ 4 ∧ A 0 = 0 := by
  have := h.cap.1; have := score A; omega

theorem Bad.gate (h : Bad A B C D E) :
    B 0≤1 ∧ m B+3*B 0≤8 ∧ m B≤pairs B+5 := by
  have := h.cap.2.2.1
  have s := score B
  exact ⟨by omega,by omega,s.2.2 (by omega)⟩

theorem Bad.near (h : Bad A B C D E) : m A+m B≤9 := by
  have f := (h.step10 (ready B)).root
  rw [add_m,half_m] at f
  have := h.gate; omega

theorem Bad.star (h : Bad A B C D E) : m A+m B+m E≤14 := by
  have f := (h.step10 (ready B)).flip.near
  rw [add_m,half_m] at f
  have := h.gate; omega

theorem Bad.far_mass (h : Bad A B C D E) :
    m A+m B+m C+m D+m E+ m A+m B+m E ≤ 36+C 0+D 0 := by
  have f := ((h.step21 (ready C)).flip.step21 (ready D)).star
  simp only [add_m,half_m] at f
  have := parity C; have := parity D; have := odds C; have := odds D
  omega

theorem Bad.farther (h : Bad A B C D E) : m C+3*C 0≤16 := by
  have := h.cap.2.2.1; have := score C; omega

theorem Bad.occupied (h : Bad A B C D E) (l : 1≤B 0) : m B+m C≤10 := by
  have f := (h.step21 (ready C)).gate
  rw [add_m,half_m,plus0] at f
  have := h.cap.2.2.1; have := score B
  have k := (score C).2.2 (by omega)
  omega

theorem Bad.barrier (h : Bad A B C D E) (l : 1≤B 0) :
    m A+m B+m C+m D+m E≤19+o D := by
  have u := (h.flip.step23 (ready D)).flip.occupied l
  have v := (h.flip.step21 (ready D)).near
  simp only [add_m,half_m] at u v
  have := parity D; omega

theorem Bad.empty_gate (h : Bad A B C D E) (l : 25≤m A+m B+m C+m D+m E) :
    B 0=0 := by
  have := odds D
  by_cases e : 1≤B 0
  · have := h.barrier e; omega
  omega

theorem Bad.pile (h : Bad A B C D E) (l : 25≤m A+m B+m C+m D+m E)
    (z : D 0=0) : C 0≤1 := by
  apply Nat.le_of_not_gt; intro b
  have k : Ready C (single 0 1) := by
    intro i; by_cases a : i=0 <;> simp [single,a] <;> omega
  have f := (h.step21 k).barrier (by rw [plus0]; simp [single])
  have u := rest_m _ _ k
  rw [add_m] at f
  have : m (single 0 1)=1 := mass_single _ _ _
  have := odds D; omega

theorem Bad.axis (h : Bad A B C D E) (l : 25≤m A+m B+m C+m D+m E) :
    A 0+B 0+C 0+D 0+E 0≤3 := by
  have := h.cap.2.1
  have := score A; have := score B; have := score C; have := score D; have := score E
  by_cases w : A 0+B 0+C 0+D 0+E 0≤3
  · exact w
  have v (X : R) (t : val X≤X 0) : m X ≤ X 0+4 := by
    have := score X; omega
  have := v A (by omega); have := v B (by omega); have := v C (by omega)
  have := v D (by omega); have := v E (by omega)
  omega

theorem Bad.same (h : Bad A B C D E) (k : 9 ≤ m C+3*C 0) : m B≤4 := by
  have := score C; have := score B; have := h.cap.2.2.1; omega

theorem Bad.other (h : Bad A B C D E) (k : 9 ≤ m C+3*C 0) :
    m E≤4 ∨ m D≤4 := by
  have := score C; have := score D; have := score E; have := h.cap.2.2.2
  omega

theorem Bad.opposite (h : Bad A B C D E) (k : 9 ≤ m C+3*C 0) :
    m D+3*D 0 ≤12 := by
  have := score C; have := score D; have := h.cap.2.1; omega

theorem Bad.triple (h : Bad A B C D E) (k : 13 ≤ m C+3*C 0) :
    m D+3*D 0≤8 ∧ m C+3*C 0+m D≤21 := by
  have := score C; have := score D; have := h.cap.2.1
  have f := (h.flip.step23 (ready D)).flip.farther
  rw [add_m,half_m,plus0] at f
  have := (score D).2.2 (by omega); omega
end Prepub.Cycle
