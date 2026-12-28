import PentCuts
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.TwoFar
namespace Prepub.Cycle
set_option maxHeartbeats 1600000
variable {A B C D E : R} {i : Nat}

theorem Bad.keep (h : Bad A B C D E) (k : 9 ≤ m C+3*C 0) :
    (5≤m E → 2*m D+m E≤14) ∧ (m E≤4 → m D+2*m E≤14) := by
  constructor
  · intro u
    obtain ⟨T,t,l,_,p⟩ := save E 5 0 (by omega) (by decide) u
    have v := (h.flip.step12 t).flip.other k
    rw [add_m] at v
    omega
  intro u
  by_cases d : 5≤m D
  · obtain ⟨T,t,l,_,p⟩ := save D 5 0 (by omega) (by decide) d
    have v := (h.flip.step21 t).flip.other k
    rw [add_m] at v
    omega
  omega

theorem Bad.heavy (h : Bad A B C D E) (p : i ≤ C 0) (z : i≤1)
    (u : 9 ≤ m C+3*i) :
    2*m B+m C+3*i≤18 ∧ m C+3*i+2*m D+6*D 0≤34 ∧
    (5≤m E → m C+3*i+2*m D+m E≤24) ∧
    (m E≤4 → m C+3*i+2*m D+4*m E≤38) := by
  obtain ⟨T,t,l,j,r⟩ := save C (9-3*i) i p (by omega) (by omega)
  have g : 9≤m (rest C T)+3*rest C T 0 := by omega
  have v := (h.step21 t).same g
  have w := (h.step23 t).opposite g
  have y := (h.step23 t).keep g
  simp only [add_m,plus0] at v w y
  exact ⟨by omega,by omega,fun b => by have := y.1 b; omega,fun b => by have := y.2 b; omega⟩

theorem Bad.big (h : Bad A B C D E) (p : i ≤ C 0) (z : i≤1)
    (u : 13 ≤ m C+3*i) :
    m C+3*i+m D≤21 ∧ m C+3*i+2*m D+6*D 0≤30 := by
  obtain ⟨T,t,l,j,r⟩ := save C (13-3*i) i p (by omega) (by omega)
  have v := h.triple (by omega)
  have w := ((h.step23 t).triple (by omega)).1
  rw [add_m,plus0] at w
  omega

theorem Bad.bound (h : Bad A B C D E) : 2*m B+m C ≤ 20+C 0 := by
  have u := (h.step21 (ready C)).gate
  rw [add_m,half_m] at u
  have := parity C; have := odds C
  omega

/-- Linear constraints from the two different directions of transfer.
    The second far row contributes at least half its mass minus its odd sites. -/
structure Side (b c d e i j : Nat) : Prop where
  gate : b≤8
  far : c+3*i≤16
  base : 2*c+d+4*b ≤ 44+2*i+j
  loaded : 22+j≤2*c+d+6*i → 2*c+d+4*b+6*i≤40+j
  strong : 9≤c+3*i → 2*b+c+3*i≤18 ∧ c+3*i+2*d+6*j≤34 ∧
    (5≤e → c+3*i+2*d+e≤24) ∧ (e≤4 → c+3*i+2*d+4*e≤38)
  top : 13≤c+3*i → c+3*i+d≤21 ∧ c+3*i+2*d+6*j≤30

theorem Bad.side (h : Bad A B C D E) (i : C 0≤1) (j : D 0≤1) :
    Side (m B) (m C) (m D) (m E) (C 0) (D 0) := by
  have l := (h.flip.step23 (ready D)).flip
  have u := l.bound
  have t := parity D; have := odds D
  rw [add_m,half_m,plus0,half0] at u
  refine ⟨by have := h.gate; omega,h.farther,by omega,?_,h.heavy (Nat.le_refl _) i,
    h.big (Nat.le_refl _) i⟩
  intro k
  have f : C 0 ≤ plus C (half D) 0 := by rw [plus0]; omega
  have v := (l.heavy f i (by rw [add_m,half_m]; omega)).1
  rw [add_m,half_m] at v
  omega

end Prepub.Cycle
