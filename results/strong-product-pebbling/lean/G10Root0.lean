-- Machine-generated proof module. Every decision is checked by the Lean kernel.
import G10Base
open GraphPebbling.Core Prepub.GateSharp
namespace Prepub.Returned.Root0
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {C : Board X}

private theorem cut0 (bad : ¬ Solves g C 0) {T : Prop}
    (lo0 : C 0 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 0) (fun h0 =>
  False.elim (excluded bad ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ []
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo0

private theorem cut1 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  False.elim (excluded bad ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo1

private theorem cut2 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2

private theorem cut3 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 0, 0, 4, 0, 0, 0, 0, 0, 0⟩ [.pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3

private theorem cut4 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4

private theorem cut5 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 4, 0, 0, 0, 0⟩ [.pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5

private theorem cut6 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 8, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6

private theorem cut7 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 8, 0, 0⟩ [.pushOne 7 4, .pushOne 7 4, .pushOne 7 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7

private theorem cut8 (bad : ¬ Solves g C 0) {T : Prop}
    (lo8 : C 8 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 8, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8

private theorem cut9 (bad : ¬ Solves g C 0) {T : Prop}
    (lo9 : C 9 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 8⟩ [.pushOne 9 4, .pushOne 9 4, .pushOne 9 4, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9

private theorem cut10 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 0, 0, 2, 2⟩ [.pushOne 9 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo5) lo3

private theorem cut11 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 2, 2, 2⟩ [.pushOne 9 5, .pushOne 8 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 h8 h9)
    ) lo9) lo8) lo7) lo5

private theorem cut12 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 8 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 h8 h9)
    ) lo9) lo8) lo7) lo6

private theorem cut13 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 0 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 1, 0, 0, 0, 0, 2⟩ [.pushOne 9 4, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo1

private theorem cut14 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 0, 0, 2, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo2

private theorem cut15 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2⟩ [.pushOne 9 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo4

private theorem cut16 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 4⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 8 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 h9)
    ) lo9) lo8) lo7

private theorem cut17 (bad : ¬ Solves g C 0) {T : Prop}
    (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 4, 4⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8

private theorem cut18 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 0 → T) (lo9 : C 9 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=5) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 6⟩ [.pushOne 9 4, .pushOne 9 4, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4

private theorem cut19 (bad : ¬ Solves g C 0) {T : Prop}
    (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=5) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 6⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 9 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8

private theorem cut20 (bad : ¬ Solves g C 0) {T : Prop}
    (lo8 : C 8 ≤ 5 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 6, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8

private theorem cut21 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 3 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 4, 0, 4⟩ [.pushOne 9 4, .pushOne 9 4, .pushOne 7 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7

private theorem cut22 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=5) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 6⟩ [.pushOne 9 4, .pushOne 9 4, .pushOne 9 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7

private theorem cut23 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 0 → T) (lo7 : C 7 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=5) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 1, 0, 0, 6, 0, 0⟩ [.pushOne 7 4, .pushOne 7 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4

private theorem cut24 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 5 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=5) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 6, 0, 2⟩ [.pushOne 9 4, .pushOne 7 4, .pushOne 7 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7

private theorem cut25 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 3 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 4, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 7 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7

private theorem cut26 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 2, 4, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 8 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 h9)
    ) lo9) lo8) lo7

private theorem cut27 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 2, 6, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7

private theorem cut28 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 4, 2, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 7 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 h9)
    ) lo9) lo8) lo7

private theorem cut29 (bad : ¬ Solves g C 0) {T : Prop}
    (lo7 : C 7 ≤ 5 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=5) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 6, 2, 0⟩ [.pushOne 8 3, .pushOne 7 3, .pushOne 7 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7

private theorem cut30 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 0 → T) (lo7 : C 7 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 1, 0, 0, 4, 0, 2⟩ [.pushOne 9 4, .pushOne 7 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo4

private theorem cut31 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 4⟩ [.pushOne 9 4, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4

private theorem cut32 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 0, 0, 0, 0, 2⟩ [.pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4

private theorem cut33 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=2) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 0, 4, 3⟩ [.pushOne 9 4, .pushOne 8 3, .pushOne 8 3, .pushOne 3 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo4

private theorem cut34 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo8 : C 8 ≤ 5 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 0, 6, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo4

private theorem cut35 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 0, 0, 0, 4, 1⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo4

private theorem cut36 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo7 : C 7 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 0, 0, 1, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo4

private theorem cut37 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 4, 0, 0⟩ [.pushOne 7 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4

private theorem cut38 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 0, 0, 2, 0, 0⟩ [.pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4

private theorem cut39 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 2 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=2) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 3, 4, 0⟩ [.pushOne 7 4, .pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo4

private theorem cut40 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 0, 2, 0, 2⟩ [.pushOne 9 3, .pushOne 7 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo2

private theorem cut41 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 4⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo2

private theorem cut42 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 0, 4, 0, 0⟩ [.pushOne 7 3, .pushOne 7 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo2

private theorem cut43 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 0, 2, 2, 0⟩ [.pushOne 8 3, .pushOne 7 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo2

private theorem cut44 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo2

private theorem cut45 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 0, 0, 0, 2, 0, 2⟩ [.pushOne 9 4, .pushOne 7 4, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo1

private theorem cut46 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 4⟩ [.pushOne 9 4, .pushOne 9 4, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo1

private theorem cut47 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 0, 0, 0, 4, 0, 0⟩ [.pushOne 7 4, .pushOne 7 4, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo1

private theorem cut48 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 1, 0, 0, 2, 0, 0⟩ [.pushOne 7 4, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo1

private theorem cut49 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 2, 0, 0, 0, 0, 0⟩ [.pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1

private theorem cut50 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 1, 0, 0, 0, 4, 1⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 9, .pushOne 9 4, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo4) lo1

private theorem cut51 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 0, 2, 4⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 9 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6

private theorem cut52 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 0, 0, 4⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 9 3, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6

private theorem cut53 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=5) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 6⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 9 3, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6

private theorem cut54 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 5 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 6, 0, 0, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6

private theorem cut55 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo6 : C 6 ≤ 3 → T) (lo9 : C 9 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 4, 0, 0, 3⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 9 4, .pushOne 5 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo4

private theorem cut56 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo6 : C 6 ≤ 5 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 6, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 5, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo4

private theorem cut57 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo6 : C 6 ≤ 3 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 0, 4, 0, 0, 1⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo4

private theorem cut58 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 0, 4, 1, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo4

private theorem cut59 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 0, 4, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut60 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 0, 4, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6

private theorem cut61 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=2) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 2, 0, 2, 3⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 4 9, .pushOne 9 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6) lo4

private theorem cut62 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 2, 0, 4, 1⟩ [.pushOne 4 9, .pushOne 9 5, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6) lo4

private theorem cut63 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 6 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=6) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 0, 7, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut64 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 2 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=2) (b:=C 6) (fun h6 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 3, 0, 6, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut65 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 0, 2, 2⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 9 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6

private theorem cut66 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 4, 0, 2, 1⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 4 9, .pushOne 9 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6) lo4

private theorem cut67 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 6 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=6) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 7, 0, 2, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut68 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 5 → T) (lo8 : C 8 ≤ 2 → T) : T :=
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 6, 0, 3, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut69 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 2, 0, 0, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo2

private theorem cut70 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo2

private theorem cut71 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 2 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 2, 0, 3, 0⟩ [.pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo2

private theorem cut72 (bad : ¬ Solves g C 0) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 1, 0, 0, 1, 0, 4, 0, 0, 1⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 9, .pushOne 9 4, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo4) lo1

private theorem cut73 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 2, 0, 4⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 9 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo6

private theorem cut74 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 4, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 7 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6

private theorem cut75 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 4, 0, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 7 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo6

private theorem cut76 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=5) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 6, 0, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 7 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6

private theorem cut77 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 2, 0, 2⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 9 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo6

private theorem cut78 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 5 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 6, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6

private theorem cut79 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 4, 3, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 7 4, .pushOne 5 7, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo4

private theorem cut80 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 0, 2, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo2

private theorem cut81 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 2, 4, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo6

private theorem cut82 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 4, 2, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 8 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo6

private theorem cut83 (bad : ¬ Solves g C 0) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 2, 2, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo6

private theorem cut84 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 2 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 2, 3, 2, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 8 3, .pushOne 4 7, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) h6 h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo6) lo4

private theorem cut85 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 0, 2, 2⟩ [.pushOne 6 5, .pushOne 9 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6) lo5

private theorem cut86 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 1, 0, 0, 0, 2⟩ [.pushOne 9 5, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5) lo2

private theorem cut87 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo5

private theorem cut88 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo9 : C 9 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=5) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 6⟩ [.pushOne 9 5, .pushOne 9 3, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5

private theorem cut89 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 0, 2, 4⟩ [.pushOne 9 5, .pushOne 9 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo5

private theorem cut90 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 0, 4, 2⟩ [.pushOne 9 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo5

private theorem cut91 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 1, 0, 6, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut92 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 0, 0, 4⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5

private theorem cut93 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 2 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 3, 0, 0, 0, 2⟩ [.pushOne 9 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5

private theorem cut94 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo5

private theorem cut95 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 2 → T) (lo6 : C 6 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 3, 1, 0, 2, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut96 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo2

private theorem cut97 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 2, 0, 0, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo5

private theorem cut98 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 0, 0, 4⟩ [.pushOne 6 5, .pushOne 9 3, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo5

private theorem cut99 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 6, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5

private theorem cut100 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 4, 0, 0, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo5

private theorem cut101 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5

private theorem cut102 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 2 → T) (lo6 : C 6 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 3, 2, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5

private theorem cut103 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 1, 2, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo2

private theorem cut104 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 0, 4, 0⟩ [.pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut105 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 4 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=4) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 5, 0, 2, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut106 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 2 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 4, 0, 3, 0⟩ [.pushOne 6 5, .pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut107 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 1, 2, 0, 0, 1⟩ [.pushOne 6 5, .pushOne 5 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 h5 h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo5) lo4

private theorem cut108 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo5 : C 5 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 2, 0, 0, 0, 1⟩ [.pushOne 5 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5) lo4

private theorem cut109 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 2, 0, 3, 0⟩ [.pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut110 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 2 → T) (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 3, 2, 0, 1, 0, 0⟩ [.pushOne 5 7, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5) lo4

private theorem cut111 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 2, 0, 2⟩ [.pushOne 6 5, .pushOne 9 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo6) lo5

private theorem cut112 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 2, 0, 2⟩ [.pushOne 9 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo5

private theorem cut113 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 2, 0, 4⟩ [.pushOne 9 5, .pushOne 9 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo5

private theorem cut114 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=5) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 6, 0, 0⟩ [.pushOne 7 5, .pushOne 7 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5

private theorem cut115 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 4, 0, 2⟩ [.pushOne 9 5, .pushOne 7 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo5

private theorem cut116 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 4, 0, 0⟩ [.pushOne 7 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5

private theorem cut117 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 2 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 3, 0, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5

private theorem cut118 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 1, 0, 0, 1, 0, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5) lo2

private theorem cut119 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 2, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo5

private theorem cut120 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 4, 0, 0⟩ [.pushOne 6 5, .pushOne 7 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo5

private theorem cut121 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 4, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 5 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo5

private theorem cut122 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 2, 2, 0⟩ [.pushOne 6 5, .pushOne 8 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo6) lo5

private theorem cut123 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 2, 2, 0⟩ [.pushOne 8 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo5

private theorem cut124 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 2, 4, 0⟩ [.pushOne 7 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo5

private theorem cut125 (bad : ¬ Solves g C 0) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 0, 4, 2, 0⟩ [.pushOne 7 5, .pushOne 8 3, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo5

private theorem cut126 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 2, 2, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 h9)
    ) lo9) lo8) lo7) lo3

private theorem cut127 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 2, 0, 2, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6) lo3

private theorem cut128 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo3 : C 3 ≤ 0 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo3) lo2

private theorem cut129 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 0, 2, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo3

private theorem cut130 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo9 : C 9 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=5) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 6⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 9 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo3

private theorem cut131 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 0, 2, 4⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo3

private theorem cut132 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 0, 6, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3

private theorem cut133 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 0, 4, 2⟩ [.pushOne 9 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo3

private theorem cut134 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 0, 0, 4⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo3

private theorem cut135 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3

private theorem cut136 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 2 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 3, 0, 0, 0, 0, 2, 0⟩ [.pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3

private theorem cut137 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo3 : C 3 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 1, 1, 0, 0, 0, 0, 2, 0⟩ [.pushOne 8 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3) lo2

private theorem cut138 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo3 : C 3 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 0, 1, 2, 0, 0, 0, 0, 0, 0⟩ [.pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo2

private theorem cut139 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo3

private theorem cut140 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 2, 0, 0, 4⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo3

private theorem cut141 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 4, 0, 0, 2⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo3

private theorem cut142 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 5 → T) (lo8 : C 8 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 6, 0, 1, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 6 8, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut143 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo3

private theorem cut144 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo4 : C 4 ≤ 2 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 3, 0, 0, 0, 0, 1⟩ [.pushOne 3 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo3

private theorem cut145 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 4, 0, 2, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut146 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 4 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=4) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 2, 0, 5, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut147 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 2 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=2) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 3, 0, 4, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut148 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo4 : C 4 ≤ 2 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 3, 0, 0, 0, 2, 1⟩ [.pushOne 8 3, .pushOne 3 9, .pushOne 9 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo4) lo3

private theorem cut149 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 2, 0, 3, 0⟩ [.pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut150 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo4 : C 4 ≤ 2 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 3, 0, 0, 1, 0, 0⟩ [.pushOne 3 7, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo3

private theorem cut151 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 2, 2, 0, 2⟩ [.pushOne 9 5, .pushOne 6 5, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo6) lo3

private theorem cut152 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 2, 0, 2⟩ [.pushOne 9 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo3

private theorem cut153 (bad : ¬ Solves g C 0) {T : Prop}
    (lo4 : C 4 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 1, 0, 0, 2, 0, 4⟩ [.pushOne 9 4, .pushOne 9 4, .pushOne 7 4, .pushOne 4 1, .pushOne 4 1, .pushOne 1 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo4

private theorem cut154 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo7 : C 7 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=5) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 6, 0, 0⟩ [.pushOne 7 3, .pushOne 7 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo3

private theorem cut155 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 4, 0, 0⟩ [.pushOne 7 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo3

private theorem cut156 (bad : ¬ Solves g C 0) {T : Prop}
    (lo2 : C 2 ≤ 0 → T) (lo3 : C 3 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 1, 1, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo3) lo2

private theorem cut157 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 2, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo3

private theorem cut158 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 2, 4, 0, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo3

private theorem cut159 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 4, 2, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo3

private theorem cut160 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 2, 2, 2, 0⟩ [.pushOne 7 5, .pushOne 6 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo6) lo3

private theorem cut161 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 2, 2, 0⟩ [.pushOne 8 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo3

private theorem cut162 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 2, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo3

private theorem cut163 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo7 : C 7 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 4, 2, 0⟩ [.pushOne 8 3, .pushOne 7 3, .pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo3

private theorem cut164 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 0, 2, 0, 2⟩ [.pushOne 9 5, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo5) lo3

private theorem cut165 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 2, 0, 0, 2⟩ [.pushOne 6 5, .pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo5) lo3

private theorem cut166 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 2, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5) lo3

private theorem cut167 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 2 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 3, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo3

private theorem cut168 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo3

private theorem cut169 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 1, 2, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo3

private theorem cut170 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 4, 0, 1, 0⟩ [.pushOne 6 5, .pushOne 6 8, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5) lo3

private theorem cut171 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 2, 2, 0, 0⟩ [.pushOne 6 5, .pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo5) lo3

private theorem cut172 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 2, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5) lo3

private theorem cut173 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 2 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 3, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 3 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo3

private theorem cut174 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 0, 2, 2, 0⟩ [.pushOne 7 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo5) lo3

private theorem cut175 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 2, 0, 2, 0⟩ [.pushOne 6 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5) lo3

private theorem cut176 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 2, 0, 0, 2, 0⟩ [.pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo5) lo3

private theorem cut177 (bad : ¬ Solves g C 0) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 1, 0, 4, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 8 3, .pushOne 5 2, .pushOne 3 2, .pushOne 2 0]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5) lo3

private theorem box0 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut19 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box1 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut18 bad
    (fun h4 => box0 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box2 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box3 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut17 bad
    (fun h8 => box1 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box2 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box4 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut22 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box5 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut18 bad
    (fun h4 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box6 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut24 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box7 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box6 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box8 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box5 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box7 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box9 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut26 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box10 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box11 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box10 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box12 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut28 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box13 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut29 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box14 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut24 bad
    (fun h7 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box13 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box15 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box16 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box14 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box15 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box17 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box11 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box16 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box18 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut16 bad
    (fun h7 => box3 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box8 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box17 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box19 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut33 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box20 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut34 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box21 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box19 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box20 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box22 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box23 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h4 => box20 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box22 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box24 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box21 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box25 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box3 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box24 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box26 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box13 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box27 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box10 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box26 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box28 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut39 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box29 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => box20 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box28 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box30 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box29 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box31 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box27 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box30 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box32 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut15 bad
    (fun h4 => box18 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box25 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box31 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box33 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box34 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box35 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut15 bad
    (fun h4 => box8 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box33 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box34 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box36 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut41 bad
    (fun h2 => box33 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box37 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut42 bad
    (fun h2 => box34 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box38 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut40 bad
    (fun h2 => box35 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box36 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box37 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box39 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box40 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut43 bad
    (fun h2 => box31 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box37 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box41 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut14 bad
    (fun h2 => box32 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box38 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box40 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box42 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box43 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut17 bad
    (fun h8 => box0 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box42 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box44 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box6 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box45 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut26 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box46 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box47 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box45 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box46 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box48 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box47 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box14 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box49 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut16 bad
    (fun h7 => box43 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box44 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box48 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box50 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box51 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box43 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box50 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box52 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box46 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box13 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box53 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box54 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box52 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box53 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box55 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut45 bad
    (fun h1 => box49 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box51 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box54 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box56 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut45 bad
    (fun h1 => box44 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box57 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut41 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box58 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut42 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box59 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut40 bad
    (fun h2 => box56 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box60 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box61 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut43 bad
    (fun h2 => box54 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box62 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut14 bad
    (fun h2 => box55 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box59 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box61 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box63 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut50 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box64 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box65 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box64 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box66 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box40 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box61 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box65 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box67 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box41 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box62 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box66 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box68 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut53 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box69 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut18 bad
    (fun h4 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box70 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box71 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut52 bad
    (fun h6 => box69 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box70 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box72 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut55 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box73 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut56 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box74 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box72 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box73 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box75 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut58 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box76 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => box73 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box75 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box77 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box74 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box78 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box71 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box77 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box79 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut61 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box80 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut62 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box81 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut60 bad
    (fun h6 => box19 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box79 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box80 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box82 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 2) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut34 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box83 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h6 => box82 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box80 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box84 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut63 bad
    (fun h6 => box20 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box83 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box85 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box81 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box84 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box86 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 2) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box87 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 2) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => box82 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box86 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box88 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box89 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => box80 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box88 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box90 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h6 => box87 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box89 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box91 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut63 bad
    (fun h6 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box90 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box92 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box91 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box93 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut66 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box94 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut65 bad
    (fun h6 => box79 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box72 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box93 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box95 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 2) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut56 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box96 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut68 bad
    (fun h6 => box93 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box95 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box97 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h6 => box96 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box73 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box98 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box94 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box97 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box99 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut58 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box100 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => box93 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box99 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box101 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 2) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut58 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box102 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 2) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => box95 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box101 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box103 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut68 bad
    (fun h6 => box100 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box102 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box104 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h6 => box103 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box105 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box98 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box104 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box106 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut59 bad
    (fun h6 => box92 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box105 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box107 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut51 bad
    (fun h6 => box25 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box106 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box108 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box109 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut69 bad
    (fun h2 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box36 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box108 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box110 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut59 bad
    (fun h6 => box91 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box104 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box111 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut71 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box112 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => box104 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box111 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box113 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => box110 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box112 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box114 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut14 bad
    (fun h2 => box107 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box109 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box113 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box115 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box116 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut52 bad
    (fun h6 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box115 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box117 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box118 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box116 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box117 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box119 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut60 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box120 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box121 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut63 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => box120 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box122 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box119 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box121 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box123 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut65 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box124 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut68 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box125 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h6 => box124 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box126 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box123 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box127 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut59 bad
    (fun h6 => box122 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box126 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box128 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut51 bad
    (fun h6 => box51 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box118 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box127 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box129 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box130 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut69 bad
    (fun h2 => box118 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box129 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box131 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut59 bad
    (fun h6 => box121 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box132 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box133 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => box131 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box132 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box134 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut14 bad
    (fun h2 => box128 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box130 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box133 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box135 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 2) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut50 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box136 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut50 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box137 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h6 => box135 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box136 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box138 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut63 bad
    (fun h6 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box137 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box139 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut72 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box140 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 2) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut72 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box141 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut68 bad
    (fun h6 => box139 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box140 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box142 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut72 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box143 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h6 => box141 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box144 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut59 bad
    (fun h6 => box138 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box143 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box145 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => box143 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box146 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => box144 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box145 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box147 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box113 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box146 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box148 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box114 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box134 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box147 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box149 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut75 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box150 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut76 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box151 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut24 bad
    (fun h7 => box149 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box152 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => box149 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box153 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box151 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box152 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box154 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut77 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box155 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box156 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box154 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box155 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box157 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box153 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box156 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box158 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut73 bad
    (fun h6 => box8 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box71 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box157 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box159 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box160 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box159 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box155 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box161 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut79 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box162 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box161 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box73 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box163 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box162 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box164 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box160 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box163 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box165 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut15 bad
    (fun h4 => box158 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box164 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box166 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut80 bad
    (fun h2 => box164 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box37 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box108 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box167 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut40 bad
    (fun h2 => box165 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box109 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box166 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box168 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut77 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box169 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box170 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box168 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box169 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box171 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box151 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box170 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box172 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut73 bad
    (fun h6 => box44 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box116 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box173 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box169 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box174 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box175 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box173 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box174 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box176 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut45 bad
    (fun h1 => box172 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box118 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box175 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box177 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut80 bad
    (fun h2 => box175 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box129 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box178 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut40 bad
    (fun h2 => box176 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box130 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box177 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box179 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box180 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box108 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box179 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box181 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box166 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box177 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box180 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box182 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box167 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box178 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box181 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box183 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut82 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box184 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut29 bad
    (fun h7 => box183 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box185 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut82 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box186 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box184 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box185 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box187 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut83 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box188 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut68 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box189 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h6 => box188 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box190 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box187 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box189 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box191 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box186 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box190 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box192 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut84 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box193 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut83 bad
    (fun h6 => box192 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box93 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box161 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box194 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box193 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box97 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box195 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box194 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box104 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box196 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box191 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box195 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box197 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut81 bad
    (fun h6 => box31 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box110 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box196 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box198 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut43 bad
    (fun h2 => box197 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box113 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box166 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box199 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut83 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box200 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box201 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box199 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box200 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box202 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box184 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box201 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box203 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut83 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box204 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box203 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box205 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box202 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box204 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box206 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut81 bad
    (fun h6 => box54 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box131 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box205 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box207 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut43 bad
    (fun h2 => box206 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box133 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box177 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box208 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box198 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box207 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box147 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box209 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut12 bad
    (fun h6 => box67 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box148 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box182 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box208 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box210 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 5) : mass g C ≤ 11 :=
  cut89 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box211 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => box1 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box210 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box212 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut90 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box213 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut91 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box214 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box212 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box213 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box215 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut17 bad
    (fun h8 => box211 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box214 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box216 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut90 bad
    (fun h5 => box19 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box217 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut34 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box218 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut91 bad
    (fun h5 => box20 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box217 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box219 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box216 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box218 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box220 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box221 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h4 => box217 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box220 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box222 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box223 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut91 bad
    (fun h5 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box221 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box222 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box224 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box219 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box223 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box225 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box215 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box224 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box226 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box227 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box226 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box228 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut93 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box229 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut92 bad
    (fun h5 => box227 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box228 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box230 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut95 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box231 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut94 bad
    (fun h5 => box223 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box230 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box232 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut87 bad
    (fun h5 => box225 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box229 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box231 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box233 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => box0 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box234 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box235 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut17 bad
    (fun h8 => box233 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box234 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box236 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut90 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box237 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut91 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box238 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h8 => box236 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box237 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box239 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box235 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box238 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box240 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut92 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box241 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box240 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box242 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut94 bad
    (fun h5 => box237 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box243 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut87 bad
    (fun h5 => box239 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box241 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box242 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box244 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut50 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box245 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut91 bad
    (fun h5 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box244 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box246 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut94 bad
    (fun h5 => box245 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box247 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box231 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box246 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box248 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box232 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box243 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box247 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box249 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut14 bad
    (fun h2 => box25 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box36 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box250 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut14 bad
    (fun h2 => box51 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box251 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box249 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box250 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box65 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box252 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => box223 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box253 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => box245 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box254 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box252 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box253 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box255 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut96 bad
    (fun h2 => box247 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box254 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box256 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut86 bad
    (fun h2 => box248 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box251 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box255 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box257 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 5) : mass g C ≤ 11 :=
  cut98 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box258 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => box69 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box257 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box259 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut100 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box260 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box70 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box259 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box261 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut52 bad
    (fun h6 => box258 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box260 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box262 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut100 bad
    (fun h5 => box72 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box263 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box74 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box262 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box264 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box265 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box264 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box266 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box263 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box265 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box267 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box261 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box266 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box268 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut102 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box269 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut101 bad
    (fun h5 => box265 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box268 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box270 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut97 bad
    (fun h5 => box267 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box229 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box269 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box271 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box272 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box115 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box273 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut52 bad
    (fun h6 => box271 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box272 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box274 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut100 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box275 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box117 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box274 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box276 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box273 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box275 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box277 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box278 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut101 bad
    (fun h5 => box277 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box279 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut97 bad
    (fun h5 => box276 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box241 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box278 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box280 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box281 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut101 bad
    (fun h5 => box280 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box282 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box269 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box281 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box283 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box270 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box279 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box282 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box284 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box109 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box130 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box180 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box285 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut96 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box286 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut103 bad
    (fun h2 => box282 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box180 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box285 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box287 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut86 bad
    (fun h2 => box283 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box284 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box286 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box288 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box110 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box144 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box289 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 4) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box290 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut107 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box291 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 4) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 2) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box292 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 4) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut106 bad
    (fun h5 => box289 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box290 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box291 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box293 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut105 bad
    (fun h5 => box100 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box292 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box264 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box294 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box104 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box293 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box295 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 2) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut109 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box296 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 2) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut110 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box297 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 2) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut108 bad
    (fun h4 => box295 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box290 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box296 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box298 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut102 bad
    (fun h5 => box297 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box230 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box299 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut101 bad
    (fun h5 => box294 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box298 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box300 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 4) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut106 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box301 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut105 bad
    (fun h5 => box139 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box300 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box302 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box143 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box301 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box303 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 2) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut109 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box304 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut102 bad
    (fun h5 => box303 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box305 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut101 bad
    (fun h5 => box302 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box304 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box306 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box299 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box305 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box307 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut104 bad
    (fun h5 => box288 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box247 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box306 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box308 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut103 bad
    (fun h2 => box307 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box147 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box255 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box309 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut85 bad
    (fun h5 => box148 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box256 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box287 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box308 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box310 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 5) : mass g C ≤ 11 :=
  cut113 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box311 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => box5 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box310 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box312 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut115 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box313 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => box7 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box312 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box314 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box311 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box313 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box315 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box316 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box315 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box317 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut15 bad
    (fun h4 => box314 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box227 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box316 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box318 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut117 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box319 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut116 bad
    (fun h5 => box316 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box318 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box320 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut112 bad
    (fun h5 => box317 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box229 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box319 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box321 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box322 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => box6 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box323 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box321 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box322 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box324 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut116 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box325 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut112 bad
    (fun h5 => box323 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box240 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box324 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box326 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box324 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box327 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut45 bad
    (fun h1 => box325 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box241 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box326 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box328 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box319 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box326 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box329 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box320 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box327 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box328 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box330 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box37 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box331 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box38 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box59 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box330 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box332 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut118 bad
    (fun h2 => box328 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box330 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box285 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box333 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut86 bad
    (fun h2 => box329 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box331 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box332 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box334 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut120 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box335 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => box159 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box334 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box336 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut121 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box337 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box155 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box336 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box338 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box335 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box337 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box339 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut121 bad
    (fun h5 => box161 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box340 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box162 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box339 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box341 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box340 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box265 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box342 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box338 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box341 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box343 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut119 bad
    (fun h5 => box342 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box319 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box269 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box344 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box345 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box169 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box346 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box344 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box345 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box347 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut121 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box348 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box174 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box347 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box349 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box346 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box348 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box350 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut119 bad
    (fun h5 => box349 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box326 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box278 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box351 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box343 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box350 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box282 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box352 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut118 bad
    (fun h2 => box351 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box181 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box286 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box353 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut111 bad
    (fun h5 => box182 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box333 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box287 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box352 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box354 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut124 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box355 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => box213 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box354 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box356 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut125 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box357 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => box26 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box356 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box358 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box355 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box357 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box359 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut124 bad
    (fun h5 => box28 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box360 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => box218 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box359 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box361 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box360 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box223 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box362 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box358 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box361 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box363 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut123 bad
    (fun h5 => box362 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box231 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box319 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box364 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box365 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => box13 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box366 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box364 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box365 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box367 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut124 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box368 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h7 => box237 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box367 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box369 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box366 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box368 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box370 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut123 bad
    (fun h5 => box369 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box242 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box326 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box371 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box363 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box370 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box247 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box372 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut118 bad
    (fun h2 => box371 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box66 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box255 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box373 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut122 bad
    (fun h5 => box208 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box372 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box308 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box352 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box374 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut11 bad
    (fun h5 => box209 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box309 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box353 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box373 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box375 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut130 bad
    (fun h3 => box0 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box376 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 5) : mass g C ≤ 11 :=
  cut131 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box377 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut18 bad
    (fun h4 => box375 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box376 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box378 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut133 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box379 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box2 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box378 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box380 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut17 bad
    (fun h8 => box377 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box379 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box381 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut133 bad
    (fun h3 => box19 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box382 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box21 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box381 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box383 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box384 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box383 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box385 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box382 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box384 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box386 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box380 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box385 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box387 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut18 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box388 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut134 bad
    (fun h3 => box387 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box389 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box390 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box388 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box389 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box391 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut136 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box392 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut135 bad
    (fun h3 => box384 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box391 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box393 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut129 bad
    (fun h3 => box386 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box390 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box392 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box394 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box42 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box395 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut17 bad
    (fun h8 => box375 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box394 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box396 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut133 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box397 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box50 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box396 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box398 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box395 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box397 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box399 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut134 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box400 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box399 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box401 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box402 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut135 bad
    (fun h3 => box401 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box403 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut129 bad
    (fun h3 => box398 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box400 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box402 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box404 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box405 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut135 bad
    (fun h3 => box404 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box406 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box392 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box405 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box407 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box393 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box403 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box406 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box408 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut138 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box409 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut137 bad
    (fun h2 => box406 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box65 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box408 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box410 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut128 bad
    (fun h2 => box407 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box251 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box409 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box411 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut130 bad
    (fun h3 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box412 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 5) : mass g C ≤ 11 :=
  cut140 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box413 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut18 bad
    (fun h4 => box411 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box412 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box414 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut141 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box415 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut142 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box416 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box414 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box415 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box417 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut52 bad
    (fun h6 => box413 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box416 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box418 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut141 bad
    (fun h3 => box72 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box419 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut56 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box420 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut142 bad
    (fun h3 => box73 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => box419 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box421 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box418 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box420 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box422 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut142 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box423 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut142 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box424 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut58 bad
    (fun h4 => box422 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box423 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box425 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => box420 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box424 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box426 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box421 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box425 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box427 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box417 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box426 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box428 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut144 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box429 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut143 bad
    (fun h3 => box425 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box428 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box430 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut139 bad
    (fun h3 => box427 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box390 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box429 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box431 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box432 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut52 bad
    (fun h6 => box411 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box431 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box433 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut141 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box434 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut142 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box435 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h6 => box433 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box434 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box436 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box432 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box435 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box437 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut143 bad
    (fun h3 => box434 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box438 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut139 bad
    (fun h3 => box436 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box400 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box437 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box439 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut72 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box440 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut142 bad
    (fun h3 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => box439 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box441 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut143 bad
    (fun h3 => box440 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box442 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box429 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box441 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box443 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box430 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box438 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box442 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box444 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => box425 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box445 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h2 => box440 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box446 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box444 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box445 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box447 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut138 bad
    (fun h2 => box442 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box446 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box448 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut128 bad
    (fun h2 => box443 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box284 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box447 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box449 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 4) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut147 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box450 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 4) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut147 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box451 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut148 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box452 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 4) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => box449 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box450 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box451 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box453 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut146 bad
    (fun h3 => box89 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box383 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box452 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box454 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box91 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box453 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box455 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 2) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut149 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box456 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 2) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut150 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box457 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 2) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut144 bad
    (fun h3 => box451 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box455 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box456 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box458 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut136 bad
    (fun h3 => box457 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box428 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box459 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut135 bad
    (fun h3 => box454 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box458 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box460 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 4) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut147 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box461 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut146 bad
    (fun h3 => box136 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => box460 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box462 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box138 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box461 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box463 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 2) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut149 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box464 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut136 bad
    (fun h3 => box463 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box465 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut135 bad
    (fun h3 => box462 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box464 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box466 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box459 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box465 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box467 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut145 bad
    (fun h3 => box288 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box466 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box442 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box468 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut137 bad
    (fun h2 => box467 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box147 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box447 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box469 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut127 bad
    (fun h3 => box148 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box410 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box448 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box468 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box470 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut130 bad
    (fun h3 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box471 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 5) : mass g C ≤ 11 :=
  cut153 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box472 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut18 bad
    (fun h4 => box470 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box471 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box473 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut154 bad
    (fun h3 => box6 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box474 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box475 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box473 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box474 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box476 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box472 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box475 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box477 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box478 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut155 bad
    (fun h3 => box477 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box479 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut152 bad
    (fun h3 => box476 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box388 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box478 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box480 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box481 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box478 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box480 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box482 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut15 bad
    (fun h4 => box479 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box390 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box481 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box483 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box470 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box473 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box484 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut155 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box485 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut152 bad
    (fun h3 => box483 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box399 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box484 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box486 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box484 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box487 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut45 bad
    (fun h1 => box485 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box400 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box486 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box488 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box481 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box486 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box489 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box482 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box487 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box488 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box490 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut156 bad
    (fun h2 => box488 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box330 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box408 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box491 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut128 bad
    (fun h2 => box489 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box331 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box490 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box492 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut154 bad
    (fun h3 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box493 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut158 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box494 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box492 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box493 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box495 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut159 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box496 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box495 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box415 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box497 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box494 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box496 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box498 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut159 bad
    (fun h3 => box161 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box499 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box498 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box420 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box500 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box499 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box425 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box501 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box497 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box500 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box502 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut157 bad
    (fun h3 => box501 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box481 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box429 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box503 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box504 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut74 bad
    (fun h6 => box492 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box503 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box505 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut159 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box506 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h6 => box505 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box434 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box507 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box504 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box506 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box508 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut157 bad
    (fun h3 => box507 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box486 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box437 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box509 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box502 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box508 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box442 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box510 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut156 bad
    (fun h2 => box509 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box181 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box447 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box511 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut151 bad
    (fun h3 => box182 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box491 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box448 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box510 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box512 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut162 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box513 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box10 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box512 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box514 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut154 bad
    (fun h3 => box13 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box515 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 5) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut163 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box516 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box514 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box515 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box517 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box513 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box516 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box518 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut162 bad
    (fun h3 => box28 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box519 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box29 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box518 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box520 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box519 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box384 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box521 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box517 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box520 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box522 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut161 bad
    (fun h3 => box521 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box392 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box481 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box523 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box46 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box524 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h7 => box523 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box514 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box525 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut162 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box526 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box53 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box525 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box527 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box524 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box526 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box528 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut161 bad
    (fun h3 => box527 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box402 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box486 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box529 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box522 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box528 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box406 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box530 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut137 bad
    (fun h2 => box529 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box66 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box490 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box531 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut160 bad
    (fun h3 => box208 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box530 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box468 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box510 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box532 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut126 bad
    (fun h3 => box209 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box469 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box511 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box531 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box533 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => box387 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box534 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut134 bad
    (fun h3 => box533 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box535 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut167 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box536 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => box535 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box537 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => box534 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box536 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box538 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut168 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box539 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut166 bad
    (fun h3 => box229 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box537 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box538 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box540 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut88 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box541 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut134 bad
    (fun h3 => box540 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box542 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut46 bad
    (fun h1 => box541 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box543 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut166 bad
    (fun h3 => box241 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box542 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box544 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut168 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box545 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box538 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box544 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box546 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box539 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box543 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box545 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box547 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box390 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box400 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box548 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut13 bad
    (fun h1 => box36 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box549 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut128 bad
    (fun h2 => box547 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box548 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box408 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box550 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box551 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut138 bad
    (fun h2 => box550 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box552 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut96 bad
    (fun h2 => box545 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box551 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box553 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut86 bad
    (fun h2 => box546 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box549 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box552 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box554 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut170 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box555 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut58 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box556 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h4 => box554 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box555 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box557 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box425 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box556 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box558 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 2) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut108 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box559 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut102 bad
    (fun h5 => box558 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box560 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut101 bad
    (fun h5 => box557 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box559 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box561 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut170 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box562 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut99 bad
    (fun h5 => box440 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box561 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box563 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut102 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box564 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut101 bad
    (fun h5 => box562 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box563 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box565 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box560 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box564 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box566 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut169 bad
    (fun h3 => box565 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box442 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box545 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box567 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut103 bad
    (fun h2 => box566 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box447 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box552 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box568 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut165 bad
    (fun h3 => box287 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box448 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box553 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box567 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box569 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => box477 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box570 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut155 bad
    (fun h3 => box569 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box571 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut173 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box572 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut38 bad
    (fun h4 => box571 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box573 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut37 bad
    (fun h4 => box570 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box572 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box574 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut172 bad
    (fun h3 => box319 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box573 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box538 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box575 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut114 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box576 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut155 bad
    (fun h3 => box575 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box577 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h1 => box576 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box578 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut172 bad
    (fun h3 => box326 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box577 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box579 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h1 => box574 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box578 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box545 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box580 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut118 bad
    (fun h2 => box579 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box490 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box552 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box581 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut171 bad
    (fun h3 => box352 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box510 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box580 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box567 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box582 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut164 bad
    (fun h3 => box353 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box511 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box568 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box581 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box583 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 2) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut177 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box584 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box585 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h4 => box583 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box584 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box586 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box223 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box585 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box587 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 2) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut144 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box588 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut136 bad
    (fun h3 => box587 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box589 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut135 bad
    (fun h3 => box586 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box588 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box590 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut177 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box591 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut132 bad
    (fun h3 => box245 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box590 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box592 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut136 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box593 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut135 bad
    (fun h3 => box591 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box592 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box594 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut49 bad
    (fun h1 => box589 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box593 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box595 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut176 bad
    (fun h3 => box247 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box594 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box545 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box596 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut137 bad
    (fun h2 => box595 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box255 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box552 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box597 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut175 bad
    (fun h3 => box308 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box468 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box596 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box567 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box598 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut174 bad
    (fun h3 => box373 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box531 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box597 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box581 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box599 (bad : ¬ Solves g C 0)
    (h0 : C 0 ≤ 0) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 7) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 7) : mass g C ≤ 11 :=
  cut10 bad
    (fun h3 => box374 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box532 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box582 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box598 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem upper : P 0 ≤ 12 := by
  apply piRooted_le_of_upper
  intro C big
  apply Classical.byContradiction
  intro bad
  have bound : mass g C ≤ 11 :=
    cut0 bad (fun h0 =>
    cut1 bad (fun h1 =>
    cut2 bad (fun h2 =>
    cut3 bad (fun h3 =>
    cut4 bad (fun h4 =>
    cut5 bad (fun h5 =>
    cut6 bad (fun h6 =>
    cut7 bad (fun h7 =>
    cut8 bad (fun h8 =>
    cut9 bad (fun h9 =>
    box599 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9))))))))))
  omega
end Prepub.Returned.Root0
