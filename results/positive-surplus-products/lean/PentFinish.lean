import PentSides
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.TwoFar
namespace Prepub.Cycle
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {A B C D E : R} {b c d e : Nat}

theorem Bad.cross (h : Bad A B C D E) (k : 9≤m C+3*C 0) (d : 1≤D 0) :
    m E≤4 := by
  have := h.cap.2.2.2; have := score D; have := score C; have := score E; omega

theorem Bad.both (h : Bad A B C D E) (i : 1≤C 0) (j : 1≤D 0)
    (tot : 22≤m B+m C+m D+m E) (far : 11≤m C+m D) : False := by
  have bd : 6≤m C → m E≤4 ∧ 2*m B+m C≤15 ∧ m C+2*m D+4*m E≤35 ∧ m C+2*m D≤25 := by
    intro k
    have v := h.cross (by omega) j
    obtain ⟨l,u,_,r⟩ := h.heavy i (by decide) (by omega)
    have := r v; omega
  have be : 6≤m D → m B≤4 ∧ 2*m E+m D≤15 ∧ m D+2*m C+4*m B≤35 ∧ m D+2*m C≤25 := by
    intro k
    have v := h.flip.cross (by omega) i
    obtain ⟨l,u,_,r⟩ := h.flip.heavy j (by decide) (by omega)
    have := r v; omega
  have f : 10≤m C → m C+2*m D≤21 := by
    intro k; have := h.big i (by decide) (by omega); omega
  have g : 10≤m D → m D+2*m C≤21 := by
    intro k; have := h.flip.big j (by decide) (by omega); omega
  have := h.farther
  have := h.flip.farther
  omega

theorem Bad.sparse (h : Bad A B C D E) (l : 25≤m A+m B+m C+m D+m E)
    (a : m A≤3) : A 0+B 0+C 0+D 0+E 0≤1 := by
  have := h.axis l
  have := h.root
  have := h.empty_gate l
  have := h.flip.empty_gate (by omega)
  by_cases z : D 0=0
  · have := h.pile l z; omega
  by_cases w : C 0=0
  · have := h.flip.pile (by omega) w; omega
  have := h.far_mass
  exact (h.both (by omega) (by omega) (by omega) (by omega)).elim

theorem marked (u : Side b c d e 1 0) (v : Side e d c b 0 1)
    (w : 9≤d → b≤4) (t : 24≤b+c+d+e) (f : 13≤c+d) : False := by
  obtain ⟨_,_,_,a,h,j⟩ := u
  obtain ⟨_,_,p,q,k,l⟩ := v
  omega

theorem unmarked (u : Side b c d e 0 0) (v : Side e d c b 0 0)
    (t : 25≤b+c+d+e) (f : 14≤c+d) : False := by
  obtain ⟨_,_,p,a,h,j⟩ := u
  obtain ⟨_,_,s,q,k,l⟩ := v
  by_cases z : 13≤b+c <;> omega
end Prepub.Cycle
