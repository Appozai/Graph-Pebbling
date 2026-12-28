-- Machine-generated proof module. Every decision is checked by the Lean kernel.
import G10Base
open GraphPebbling.Core Prepub.GateSharp
namespace Prepub.Returned.Root4
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {C : Board X}

private theorem cut0 (bad : ¬ Solves g C 4) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 0 1, .pushOne 0 1, .pushOne 1 4]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo0

private theorem cut1 (bad : ¬ Solves g C 4) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  False.elim (excluded bad ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo1

private theorem cut2 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨0, 0, 4, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 1, .pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2

private theorem cut3 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 0, 0, 4, 0, 0, 0, 0, 0, 0⟩ [.pushOne 3 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3

private theorem cut4 (bad : ¬ Solves g C 4) {T : Prop}
    (lo4 : C 4 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ []
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4

private theorem cut5 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 4, 0, 0, 0, 0⟩ [.pushOne 5 7, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5

private theorem cut6 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 8, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6

private theorem cut7 (bad : ¬ Solves g C 4) {T : Prop}
    (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7

private theorem cut8 (bad : ¬ Solves g C 4) {T : Prop}
    (lo8 : C 8 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 8, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8

private theorem cut9 (bad : ¬ Solves g C 4) {T : Prop}
    (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9

private theorem cut10 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 1, 2, 0, 2, 0⟩ [.pushOne 6 5, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5) lo3

private theorem cut11 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 0, 0, 1⟩ [.pushOne 6 5, .pushOne 5 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6) lo5

private theorem cut12 (bad : ¬ Solves g C 4) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo2 : C 2 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨0, 1, 2, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo1

private theorem cut13 (bad : ¬ Solves g C 4) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨2, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 1, .pushOne 0 1, .pushOne 1 4]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo0

private theorem cut14 (bad : ¬ Solves g C 4) {T : Prop}
    (lo8 : C 8 ≤ 3 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 4, 1⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8

private theorem cut15 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 0, 0, 1⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo6

private theorem cut16 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 0, 0, 0, 2, 1⟩ [.pushOne 8 3, .pushOne 2 3, .pushOne 3 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo2

private theorem cut17 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 1, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6

private theorem cut18 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 2 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=2) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 3, 0, 0, 0, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 2 1, .pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo2

private theorem cut19 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 6 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=6) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 7, 0, 2, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut20 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo6 : C 6 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 0, 6, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 2 5, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo2

private theorem cut21 (bad : ¬ Solves g C 4) {T : Prop}
    (lo7 : C 7 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 1, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7

private theorem cut22 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 4, 0, 4, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut23 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 2 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=2) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 3, 0, 0, 0, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 2 1, .pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo2

private theorem cut24 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 6 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=6) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 0, 7, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 3 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut25 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 0, 0, 0, 6, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 2 3, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo2

private theorem cut26 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 2 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 0, 3, 1⟩ [.pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 3 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo6

private theorem cut27 (bad : ¬ Solves g C 4) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 0, 0, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 2 1, .pushOne 0 1, .pushOne 1 4]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo2) lo0

private theorem cut28 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 5 → T) (lo8 : C 8 ≤ 2 → T) : T :=
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  dichotomy (a:=2) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 6, 0, 3, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut29 (bad : ¬ Solves g C 4) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 0, 0, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 2 1, .pushOne 0 1, .pushOne 1 4]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo2) lo0

private theorem cut30 (bad : ¬ Solves g C 4) {T : Prop}
    (lo6 : C 6 ≤ 2 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=2) (b:=C 6) (fun h6 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 3, 0, 6, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6

private theorem cut31 (bad : ¬ Solves g C 4) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  False.elim (excluded bad ⟨2, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 0 1, .pushOne 1 4]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo1) lo0

private theorem cut32 (bad : ¬ Solves g C 4) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo2 : C 2 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 1, 1, 0, 0, 0, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 2, .pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo2) lo1

private theorem cut33 (bad : ¬ Solves g C 4) {T : Prop}
    (lo1 : C 1 ≤ 0 → T) (lo2 : C 2 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 1, 1, 0, 0, 0, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 2, .pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo2) lo1

private theorem cut34 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 0, 0, 1⟩ [.pushOne 5 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5

private theorem cut35 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 1, 0, 6, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut36 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 1, 0, 0⟩ [.pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5

private theorem cut37 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo5

private theorem cut38 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 1, 0, 0⟩ [.pushOne 6 5, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo5

private theorem cut39 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 2, 0, 4, 0⟩ [.pushOne 6 5, .pushOne 8 3, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut40 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5

private theorem cut41 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 6, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5

private theorem cut42 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 1, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 2 5, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo2

private theorem cut43 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 2 → T) (lo6 : C 6 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 3, 2, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 5 7, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5

private theorem cut44 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 2 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 3, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 2, .pushOne 2 1, .pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo2

private theorem cut45 (bad : ¬ Solves g C 4) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 4 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=4) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 5, 0, 2, 0⟩ [.pushOne 8 6, .pushOne 6 5, .pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 5 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo5

private theorem cut46 (bad : ¬ Solves g C 4) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 2, .pushOne 2 1, .pushOne 0 1, .pushOne 1 4]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo2) lo0

private theorem cut47 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 0, 2, 1⟩ [.pushOne 8 3, .pushOne 3 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 h9)
    ) lo9) lo8) lo3

private theorem cut48 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 0, 0, 1⟩ [.pushOne 3 9, .pushOne 9 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo3

private theorem cut49 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 5 → T) (lo8 : C 8 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=5) (b:=C 6) (fun h6 =>
  dichotomy (a:=0) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 6, 0, 1, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 6 8, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut50 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 1, 0, 0⟩ [.pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo3

private theorem cut51 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo6 : C 6 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 4, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo3

private theorem cut52 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo7 : C 7 ≤ 0 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 1, 2, 0⟩ [.pushOne 8 3, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 (Nat.zero_le _))
    ) lo8) lo7) lo3

private theorem cut53 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 3 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 4, 0, 2, 0⟩ [.pushOne 6 5, .pushOne 6 5, .pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut54 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3

private theorem cut55 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo8 : C 8 ≤ 5 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=5) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 0, 6, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3

private theorem cut56 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo3 : C 3 ≤ 0 → T) (lo8 : C 8 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 2, 1, 0, 0, 0, 0, 4, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 3 7, .pushOne 2 3, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3) lo2

private theorem cut57 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 2 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 3, 0, 0, 0, 0, 2, 0⟩ [.pushOne 8 3, .pushOne 3 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo3

private theorem cut58 (bad : ¬ Solves g C 4) {T : Prop}
    (lo2 : C 2 ≤ 2 → T) (lo3 : C 3 ≤ 1 → T) : T :=
  dichotomy (a:=2) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 0, 3, 2, 0, 0, 0, 0, 0, 0⟩ [.pushOne 3 2, .pushOne 2 1, .pushOne 2 1, .pushOne 1 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo2

private theorem cut59 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) (lo8 : C 8 ≤ 4 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  dichotomy (a:=4) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 2, 0, 5, 0⟩ [.pushOne 8 3, .pushOne 8 3, .pushOne 6 8, .pushOne 8 3, .pushOne 3 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo6) lo3

private theorem cut60 (bad : ¬ Solves g C 4) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo3 : C 3 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨2, 0, 1, 2, 0, 0, 0, 0, 0, 0⟩ [.pushOne 3 2, .pushOne 2 1, .pushOne 0 1, .pushOne 1 4]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo2) lo0

private theorem cut61 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo3

private theorem cut62 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) (lo8 : C 8 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 2, 0, 0, 2, 0⟩ [.pushOne 8 3, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8) lo5) lo3

private theorem cut63 (bad : ¬ Solves g C 4) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 1, 2, 0, 0, 0⟩ [.pushOne 6 5, .pushOne 5 7, .pushOne 3 7, .pushOne 7 4]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo3

private theorem box0 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut16 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box1 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut20 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box2 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut19 bad
    (fun h6 => box1 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box3 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut18 bad
    (fun h2 => box2 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box4 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut17 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box3 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box5 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut15 bad
    (fun h6 => box0 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box6 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut25 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box7 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => box6 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box8 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut23 bad
    (fun h2 => box7 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box9 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut22 bad
    (fun h6 => box8 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box3 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box10 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box11 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h8 => box5 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box10 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box12 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut26 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box13 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut28 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box14 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box13 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box15 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box16 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut19 bad
    (fun h6 => box14 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box15 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box17 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut17 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box16 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box18 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut15 bad
    (fun h6 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box17 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box19 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut29 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box20 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut30 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box21 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut29 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box20 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box22 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h6 => box19 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box21 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box23 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut22 bad
    (fun h6 => box22 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box16 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box24 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box17 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box25 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h8 => box18 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box24 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box26 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box11 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box25 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box27 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 6) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut32 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box28 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut19 bad
    (fun h6 => box27 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box29 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut17 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box28 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box30 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut15 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box29 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box31 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 6) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut33 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box32 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => box31 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box33 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut22 bad
    (fun h6 => box32 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box28 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box34 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box33 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box29 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box35 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h8 => box30 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box34 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box36 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box35 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box25 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box37 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box26 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box36 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box38 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut25 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box39 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut23 bad
    (fun h2 => box38 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box40 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box41 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box40 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box42 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut35 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box43 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut29 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box42 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box44 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box43 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box45 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box44 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box46 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box41 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box45 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box47 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut33 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box48 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut21 bad
    (fun h7 => box47 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box49 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box48 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box50 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box49 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box45 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box51 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box46 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box50 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box52 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box40 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box44 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box53 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box48 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box44 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box54 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box52 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box53 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box55 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut37 bad
    (fun h5 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box56 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut37 bad
    (fun h5 => box43 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box57 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box55 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box56 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box58 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut37 bad
    (fun h5 => box47 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box59 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box56 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box60 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box59 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box61 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h5 => box54 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box62 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut34 bad
    (fun h5 => box51 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box61 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box63 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box10 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box24 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box64 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box34 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box24 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box65 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box64 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box66 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box67 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box33 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box68 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box66 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box67 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box69 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut42 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box70 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut18 bad
    (fun h2 => box69 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box71 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h5 => box3 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box70 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box72 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 2) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut44 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box73 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut43 bad
    (fun h5 => box72 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box74 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut40 bad
    (fun h5 => box71 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box73 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box75 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut45 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box76 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box75 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box77 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h5 => box16 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box78 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 2) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut46 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box79 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut43 bad
    (fun h5 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box80 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut40 bad
    (fun h5 => box77 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box79 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box81 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box74 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box80 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box82 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut32 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box83 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h5 => box28 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box82 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box84 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut43 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box85 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut40 bad
    (fun h5 => box83 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box84 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box86 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box80 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box87 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box81 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box86 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box88 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut39 bad
    (fun h5 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box87 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box89 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut38 bad
    (fun h5 => box65 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box61 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box88 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box90 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut11 bad
    (fun h5 => box37 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box62 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box89 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box91 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut20 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box92 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut18 bad
    (fun h2 => box91 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box93 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut17 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box92 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box94 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut15 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box93 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box95 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut49 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box96 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box95 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box97 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut17 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box96 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box98 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut15 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box97 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box99 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box94 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box98 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box100 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut32 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box101 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut17 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box100 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box102 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut15 bad
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box101 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box103 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box102 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box98 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box104 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box99 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box103 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box105 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box93 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box97 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box106 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box101 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box97 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box107 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box105 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box106 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box108 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut51 bad
    (fun h3 => box92 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box109 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut51 bad
    (fun h3 => box96 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box110 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box108 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box109 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box111 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut51 bad
    (fun h3 => box100 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box112 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box111 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box109 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box113 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box110 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box112 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box114 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut50 bad
    (fun h3 => box107 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box113 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box115 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h3 => box104 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box114 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box116 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 2) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut56 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box117 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut23 bad
    (fun h2 => box116 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box118 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut55 bad
    (fun h3 => box8 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box117 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box119 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 2) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut58 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box120 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut57 bad
    (fun h3 => box119 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box121 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut54 bad
    (fun h3 => box118 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box120 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box122 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut59 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box123 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut29 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box122 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box124 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut55 bad
    (fun h3 => box22 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box123 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box125 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 2) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut60 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box126 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut57 bad
    (fun h3 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box127 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut54 bad
    (fun h3 => box124 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box126 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box128 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box121 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box127 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box129 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut33 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box130 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut55 bad
    (fun h3 => box32 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box129 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box131 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut57 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box132 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut54 bad
    (fun h3 => box130 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box131 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box133 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box132 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box127 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box134 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box128 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box133 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box135 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut53 bad
    (fun h3 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box134 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box113 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box136 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut52 bad
    (fun h3 => box65 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box135 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box114 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box137 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h3 => box37 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box115 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box136 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box138 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box139 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box138 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box140 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box141 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box142 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box141 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box143 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut50 bad
    (fun h3 => box140 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box144 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h3 => box139 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box143 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box145 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box146 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut61 bad
    (fun h3 => box145 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box141 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box147 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut61 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box148 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => box147 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box149 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box146 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box148 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box150 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h5 => box143 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box149 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box151 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut34 bad
    (fun h5 => box144 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box152 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut23 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box153 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut55 bad
    (fun h3 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box152 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box154 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut57 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box155 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut54 bad
    (fun h3 => box153 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box154 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box156 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 5) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut29 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box157 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut55 bad
    (fun h3 => box43 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box156 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box158 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 3) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut57 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box159 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut54 bad
    (fun h3 => box157 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box158 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box160 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box155 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box159 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box161 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut55 bad
    (fun h3 => box47 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box162 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut54 bad
    (fun h3 => box161 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box163 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box162 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box159 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box164 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box160 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box163 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box165 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut62 bad
    (fun h3 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box164 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box149 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box166 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut52 bad
    (fun h3 => box61 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box165 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box167 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut47 bad
    (fun h3 => box62 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box151 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box166 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box168 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut18 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box169 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h5 => box92 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box168 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box170 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut43 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box171 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut40 bad
    (fun h5 => box169 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box170 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box172 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 5) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box173 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h5 => box96 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box172 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box174 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 3) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut43 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box175 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut40 bad
    (fun h5 => box173 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box174 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box176 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 0) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut13 bad
    (fun h0 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box175 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box177 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h5 => box100 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box178 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut40 bad
    (fun h5 => box177 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box179 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h0 => box178 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box175 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box180 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut12 bad
    (fun h1 => box176 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box179 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box181 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut63 bad
    (fun h3 => box180 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box113 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box149 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box182 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut38 bad
    (fun h5 => box114 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box181 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box183 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 1) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut11 bad
    (fun h5 => box115 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box151 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box182 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box184 (bad : ¬ Solves g C 4)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 3) (h4 : C 4 ≤ 0) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 7) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 7) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut10 bad
    (fun h3 => box90 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box137 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box167 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h8 => box183 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem upper : P 4 ≤ 12 := by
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
    box184 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9))))))))))
  omega
end Prepub.Returned.Root4
