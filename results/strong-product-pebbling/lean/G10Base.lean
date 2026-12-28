import G10Diam3Refutation
import FreeSites
open GraphPebbling.Core Prepub.GateSharp

namespace Prepub.Returned
abbrev X := Fin 10
abbrev g := G10_diam3
abbrev conn := G10_diam3_connected
noncomputable abbrev P (r : X) := piRooted g conn r 1

/-- The starting board has seven at 6 and one each at 4,7,8,9.
    The very same four extras work for every positive stack size. -/
theorem g10_lower {t : Nat} (ht : 0 < t) : 8*t + 4 ≤ piRooted g conn 0 t := by
  let w := (Vec10.mk 8 4 4 2 4 2 1 4 2 4).get
  let A := (Vec10.mk 0 0 0 0 1 0 0 1 1 1).get
  have e : ∀ u v, g.adj u v → w v ≤ if A u = 0 then 2 * w u else w u := by
    unfold A w g; decide
  have b : ∀ v, A v ≤ 1 := by unfold A; decide
  have pr := FreeSites.price (A:=A) (w:=w) (x:=6) (r:=0) (t:=t)
    conn rfl rfl b e (Nat.mul_pos ht (by change 0 < 8; decide))
  change t * 8 + 4 ≤ _ at pr
  rwa [Nat.mul_comm] at pr

theorem cases10 {Q : X → Prop} (i : X)
    (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4)
    (h5 : Q 5) (h6 : Q 6) (h7 : Q 7) (h8 : Q 8) (h9 : Q 9) : Q i := by
  have v : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
  rcases v with a|a|a|a|a|a|a|a|a|a
  all_goals first
    | exact (Fin.ext a : i = 0) ▸ h0
    | exact (Fin.ext a : i = 1) ▸ h1
    | exact (Fin.ext a : i = 2) ▸ h2
    | exact (Fin.ext a : i = 3) ▸ h3
    | exact (Fin.ext a : i = 4) ▸ h4
    | exact (Fin.ext a : i = 5) ▸ h5
    | exact (Fin.ext a : i = 6) ▸ h6
    | exact (Fin.ext a : i = 7) ▸ h7
    | exact (Fin.ext a : i = 8) ▸ h8
    | exact (Fin.ext a : i = 9) ▸ h9

variable {C : Board X} {r : X}

/-- A legal payment with specified initial resources is forbidden on a losing board. -/
theorem excluded (loss : ¬ Solves g C r) (w : Vec10) (cmds : List PebCmd10)
    (valid : cmds.all validCmd10 = true) (hit : 1 ≤ (runProg10 cmds w).get r)
    (h0 : w.v0 ≤ C 0) (h1 : w.v1 ≤ C 1) (h2 : w.v2 ≤ C 2) (h3 : w.v3 ≤ C 3)
    (h4 : w.v4 ≤ C 4) (h5 : w.v5 ≤ C 5) (h6 : w.v6 ≤ C 6) (h7 : w.v7 ≤ C 7)
    (h8 : w.v8 ≤ C 8) (h9 : w.v9 ≤ C 9) : False :=
  loss (solves_mono g (A:=w.get)
    (fun i => cases10 (Q:=fun v => w.get v ≤ C v) i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    ⟨_,runProg10_reach cmds valid w,hit⟩)

/-- Ends a branch once its entire box has mass at most eleven. -/
theorem small {a b c d e f i j k l : Nat}
    (h0 : C 0 ≤ a) (h1 : C 1 ≤ b) (h2 : C 2 ≤ c) (h3 : C 3 ≤ d)
    (h4 : C 4 ≤ e) (h5 : C 5 ≤ f) (h6 : C 6 ≤ i) (h7 : C 7 ≤ j)
    (h8 : C 8 ≤ k) (h9 : C 9 ≤ l)
    (lo : a+b+c+d+e+f+i+j+k+l ≤ 11) : mass g C ≤ 11 := by
  have eq : mass g C = C 0 + C 1 + C 2 + C 3 + C 4 + C 5 + C 6 + C 7 + C 8 + C 9 := by
    unfold mass g G10_diam3; simp only [total_cons,total_nil]; omega
  omega

theorem dichotomy {a b : Nat} {T : Prop} (lower : a + 1 ≤ b → T)
    (upper : b ≤ a → T) : T := by
  by_cases h : b ≤ a
  · exact upper h
  exact lower (by omega)
end Prepub.Returned
