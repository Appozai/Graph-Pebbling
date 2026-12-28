-- Machine-generated proof module. Every decision is checked by the Lean kernel.
import G10Base
open GraphPebbling.Core Prepub.GateSharp
namespace Prepub.Returned.Root8
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {C : Board X}

private theorem cut0 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 0) (fun h0 =>
  False.elim (excluded bad ⟨8, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo0

private theorem cut1 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 1) (fun h1 =>
  False.elim (excluded bad ⟨0, 8, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo1

private theorem cut2 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨0, 0, 4, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 3, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2

private theorem cut3 (bad : ¬ Solves g C 8) {T : Prop}
    (lo3 : C 3 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 0, 0, 2, 0, 0, 0, 0, 0, 0⟩ [.pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3

private theorem cut4 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 7 → T) : T :=
  dichotomy (a:=7) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 8, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4

private theorem cut5 (bad : ¬ Solves g C 8) {T : Prop}
    (lo5 : C 5 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 4, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 5 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5

private theorem cut6 (bad : ¬ Solves g C 8) {T : Prop}
    (lo6 : C 6 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩ [.pushOne 6 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6

private theorem cut7 (bad : ¬ Solves g C 8) {T : Prop}
    (lo7 : C 7 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 4, 0, 0⟩ [.pushOne 7 3, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7

private theorem cut8 (bad : ¬ Solves g C 8) {T : Prop}
    (lo8 : C 8 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 8) (fun h8 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩ []
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h8 (Nat.zero_le _))
    ) lo8

private theorem cut9 (bad : ¬ Solves g C 8) {T : Prop}
    (lo9 : C 9 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩ [.pushOne 9 3, .pushOne 9 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9

private theorem cut10 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 2, 1, 0, 2, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo2) lo1

private theorem cut11 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 2, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo2) lo0

private theorem cut12 (bad : ¬ Solves g C 8) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 2, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo3

private theorem cut13 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 1, 0, 2⟩ [.pushOne 9 3, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo4

private theorem cut14 (bad : ¬ Solves g C 8) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo6 : C 6 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 1, 0, 0, 0⟩ [.pushOne 5 6, .pushOne 6 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5

private theorem cut15 (bad : ¬ Solves g C 8) {T : Prop}
    (lo7 : C 7 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2⟩ [.pushOne 9 3, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7

private theorem cut16 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo2

private theorem cut17 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo2

private theorem cut18 (bad : ¬ Solves g C 8) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 5 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5

private theorem cut19 (bad : ¬ Solves g C 8) {T : Prop}
    (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 2, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 5 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5

private theorem cut20 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo5 : C 5 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 2, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 5 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo5) lo4

private theorem cut21 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 2, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo2

private theorem cut22 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 4, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4

private theorem cut23 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 5 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=5) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 6, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4

private theorem cut24 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 3 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 4, 1, 1, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 5, .pushOne 5 6, .pushOne 6 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo4

private theorem cut25 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo2

private theorem cut26 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo2

private theorem cut27 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 3 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 4, 2, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 5 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo4

private theorem cut28 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo5 : C 5 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 2, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 5 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 h5 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo5) lo4

private theorem cut29 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 2, 0, 2, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo2

private theorem cut30 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 3 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4

private theorem cut31 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=2) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 3, 0, 0⟩ [.pushOne 7 3, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4

private theorem cut32 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 3 → T) (lo7 : C 7 ≤ 0 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 4, 0, 0, 1, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) h9)
    ) lo9) lo7) lo4

private theorem cut33 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 5 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=5) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 6, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4

private theorem cut34 (bad : ¬ Solves g C 8) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo3

private theorem cut35 (bad : ¬ Solves g C 8) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo3

private theorem cut36 (bad : ¬ Solves g C 8) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo3

private theorem cut37 (bad : ¬ Solves g C 8) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 2, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo3

private theorem cut38 (bad : ¬ Solves g C 8) {T : Prop}
    (lo2 : C 2 ≤ 1 → T) (lo3 : C 3 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 0, 2, 1, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo2

private theorem cut39 (bad : ¬ Solves g C 8) {T : Prop}
    (lo3 : C 3 ≤ 0 → T) (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 0, 0, 1, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h3 h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo3

private theorem cut40 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo0

private theorem cut41 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩ [.pushOne 0 2, .pushOne 0 2, .pushOne 2 5, .pushOne 5 6, .pushOne 6 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo0

private theorem cut42 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 5 → T) (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 0 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=5) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨6, 1, 0, 0, 1, 0, 0, 0, 0, 1⟩ [.pushOne 0 1, .pushOne 1 4, .pushOne 4 9, .pushOne 9 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo1) lo0

private theorem cut43 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo0

private theorem cut44 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo0

private theorem cut45 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 2, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo0

private theorem cut46 (bad : ¬ Solves g C 8) {T : Prop}
    (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=2) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 3⟩ [.pushOne 9 3, .pushOne 4 9, .pushOne 9 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4

private theorem cut47 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=5) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨2, 1, 0, 0, 6, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 4 1, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1) lo0

private theorem cut48 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo0

private theorem cut49 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 5 → T) (lo1 : C 1 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) : T :=
  dichotomy (a:=5) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨6, 1, 0, 0, 2, 0, 0, 0, 0, 0⟩ [.pushOne 4 1, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1) lo0

private theorem cut50 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨4, 0, 0, 0, 2, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo0

private theorem cut51 (bad : ¬ Solves g C 8) {T : Prop}
    (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 0, 0, 0, 0, 1, 1, 2, 0, 0⟩ [.pushOne 7 5, .pushOne 5 6, .pushOne 6 8]
    (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo6) lo5

private theorem cut52 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo3 : C 3 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨4, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ [.pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo0

private theorem cut53 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo3 : C 3 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨2, 0, 1, 1, 0, 0, 0, 0, 0, 0⟩ [.pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo2) lo0

private theorem cut54 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo2) lo0

private theorem cut55 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo2) lo0

private theorem cut56 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo2) lo0

private theorem cut57 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo2 : C 2 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨4, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo0

private theorem cut58 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=2) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨2, 0, 3, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 3, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo0

private theorem cut59 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 5 → T) (lo2 : C 2 ≤ 0 → T) : T :=
  dichotomy (a:=5) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨6, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 0 2, .pushOne 2 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo0

private theorem cut60 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 2, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo2) lo0

private theorem cut61 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨2, 0, 1, 0, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 (Nat.zero_le _) h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo2) lo0

private theorem cut62 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨2, 2, 0, 0, 2, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo1) lo0

private theorem cut63 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 4, 0, 0, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo1

private theorem cut64 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 4, 0, 0, 0, 1, 1, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 1 2, .pushOne 2 5, .pushOne 5 6, .pushOne 6 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo1

private theorem cut65 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 5 → T) (lo4 : C 4 ≤ 0 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=5) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 6, 0, 0, 1, 0, 0, 0, 0, 1⟩ [.pushOne 1 4, .pushOne 4 9, .pushOne 9 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo1

private theorem cut66 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 4, 0, 0, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo1

private theorem cut67 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 4, 0, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo1

private theorem cut68 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo4 : C 4 ≤ 1 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 4, 0, 0, 2, 0, 0, 0, 0, 1⟩ [.pushOne 4 9, .pushOne 9 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo1

private theorem cut69 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo4 : C 4 ≤ 6 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=6) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 2, 0, 0, 7, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 4 7, .pushOne 1 4, .pushOne 4 7, .pushOne 7 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1

private theorem cut70 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 4, 0, 0, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1

private theorem cut71 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 6 → T) (lo4 : C 4 ≤ 1 → T) : T :=
  dichotomy (a:=6) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 7, 0, 0, 2, 0, 0, 0, 0, 0⟩ [.pushOne 4 1, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1

private theorem cut72 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 4, 0, 0, 2, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo1

private theorem cut73 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo3 : C 3 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 4, 0, 1, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo1

private theorem cut74 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo3 : C 3 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨2, 2, 0, 1, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo1) lo0

private theorem cut75 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨2, 2, 0, 0, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo1) lo0

private theorem cut76 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨2, 2, 0, 0, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo1) lo0

private theorem cut77 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨2, 2, 0, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo1) lo0

private theorem cut78 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo1 : C 1 ≤ 3 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  False.elim (excluded bad ⟨4, 4, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo1) lo0

private theorem cut79 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 5 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=5) (b:=C 1) (fun h1 =>
  False.elim (excluded bad ⟨2, 6, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo1) lo0

private theorem cut80 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 3 → T) (lo4 : C 4 ≤ 0 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨2, 4, 0, 0, 1, 0, 0, 0, 0, 1⟩ [.pushOne 1 4, .pushOne 4 9, .pushOne 9 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo1) lo0

private theorem cut81 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 5 → T) (lo1 : C 1 ≤ 1 → T) : T :=
  dichotomy (a:=5) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  False.elim (excluded bad ⟨6, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo1) lo0

private theorem cut82 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo1 : C 1 ≤ 1 → T) (lo4 : C 4 ≤ 0 → T) (lo9 : C 9 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨4, 2, 0, 0, 1, 0, 0, 0, 0, 1⟩ [.pushOne 1 4, .pushOne 4 9, .pushOne 9 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo4) lo1) lo0

private theorem cut83 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨2, 2, 0, 0, 2, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo1) lo0

private theorem cut84 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨2, 2, 0, 0, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1) lo0

private theorem cut85 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 4 → T) (lo4 : C 4 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=4) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨2, 5, 0, 0, 2, 0, 0, 0, 0, 0⟩ [.pushOne 4 1, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1) lo0

private theorem cut86 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo1 : C 1 ≤ 1 → T) (lo4 : C 4 ≤ 2 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=2) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨4, 2, 0, 0, 3, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 1 4, .pushOne 4 7, .pushOne 7 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo1) lo0

private theorem cut87 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo3 : C 3 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 3) (fun h3 =>
  False.elim (excluded bad ⟨0, 2, 1, 1, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo3) lo2) lo1

private theorem cut88 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo9 : C 9 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 9) (fun h9 =>
  False.elim (excluded bad ⟨0, 2, 1, 0, 0, 0, 0, 0, 0, 2⟩ [.pushOne 9 3, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h9)
    ) lo9) lo2) lo1

private theorem cut89 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo7 : C 7 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 2, 1, 0, 0, 0, 0, 2, 0, 0⟩ [.pushOne 7 3, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo2) lo1

private theorem cut90 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 5) (fun h5 =>
  False.elim (excluded bad ⟨0, 2, 1, 0, 0, 2, 0, 0, 0, 0⟩ [.pushOne 5 3, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo5) lo2) lo1

private theorem cut91 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 1 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨2, 2, 2, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo1) lo0

private theorem cut92 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 3 → T) (lo2 : C 2 ≤ 1 → T) : T :=
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=1) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨0, 4, 2, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo1

private theorem cut93 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 2 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=2) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨0, 2, 3, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 2 3, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo1

private theorem cut94 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 5 → T) (lo2 : C 2 ≤ 0 → T) : T :=
  dichotomy (a:=5) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨0, 6, 1, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 2 3, .pushOne 1 2, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo1

private theorem cut95 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo5 : C 5 ≤ 0 → T) (lo6 : C 6 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=0) (b:=C 5) (fun h5 =>
  dichotomy (a:=0) (b:=C 6) (fun h6 =>
  False.elim (excluded bad ⟨0, 2, 1, 0, 0, 1, 1, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 2 5, .pushOne 5 6, .pushOne 6 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) (Nat.zero_le _) h5 h6 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo6) lo5) lo2) lo1

private theorem cut96 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 1 → T) (lo1 : C 1 ≤ 3 → T) (lo2 : C 2 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 0) (fun h0 =>
  dichotomy (a:=3) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨2, 4, 1, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 2 3, .pushOne 1 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo1) lo0

private theorem cut97 (bad : ¬ Solves g C 8) {T : Prop}
    (lo0 : C 0 ≤ 3 → T) (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) : T :=
  dichotomy (a:=3) (b:=C 0) (fun h0 =>
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  False.elim (excluded bad ⟨4, 2, 1, 0, 0, 0, 0, 0, 0, 0⟩ [.pushOne 1 2, .pushOne 2 3, .pushOne 0 2, .pushOne 0 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) h0 h1 h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo2) lo1) lo0

private theorem cut98 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo4 : C 4 ≤ 1 → T) (lo7 : C 7 ≤ 0 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=1) (b:=C 4) (fun h4 =>
  dichotomy (a:=0) (b:=C 7) (fun h7 =>
  False.elim (excluded bad ⟨0, 2, 1, 0, 2, 0, 0, 1, 0, 0⟩ [.pushOne 4 7, .pushOne 7 3, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _))
    ) lo7) lo4) lo2) lo1

private theorem cut99 (bad : ¬ Solves g C 8) {T : Prop}
    (lo1 : C 1 ≤ 1 → T) (lo2 : C 2 ≤ 0 → T) (lo4 : C 4 ≤ 3 → T) : T :=
  dichotomy (a:=1) (b:=C 1) (fun h1 =>
  dichotomy (a:=0) (b:=C 2) (fun h2 =>
  dichotomy (a:=3) (b:=C 4) (fun h4 =>
  False.elim (excluded bad ⟨0, 2, 1, 0, 4, 0, 0, 0, 0, 0⟩ [.pushOne 4 7, .pushOne 4 7, .pushOne 7 3, .pushOne 1 2, .pushOne 2 3, .pushOne 3 8]
    (by decide) (by decide) (Nat.zero_le _) h1 h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ) lo4) lo2) lo1

private theorem box0 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut16 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box1 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut17 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box2 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut15 bad
    (fun h7 => box0 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box1 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box3 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut18 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box4 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut19 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box5 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut15 bad
    (fun h7 => box3 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box6 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box2 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box5 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box7 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut18 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box8 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => box7 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box9 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box10 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box11 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut22 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box10 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box12 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut25 bad
    (fun h2 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box13 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut21 bad
    (fun h2 => box11 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box14 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box15 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut25 bad
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box16 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut26 bad
    (fun h2 => box14 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box15 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box17 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box16 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box18 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h4 => box8 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box13 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box17 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box19 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box1 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box20 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box21 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 5) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box22 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut33 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box23 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box21 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box22 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box24 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => box20 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box23 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box25 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h2 => box10 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box26 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut29 bad
    (fun h2 => box24 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box1 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box25 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box27 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box28 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box27 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box29 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut25 bad
    (fun h2 => box27 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box30 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut26 bad
    (fun h2 => box28 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box29 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box31 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box25 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box30 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box32 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut28 bad
    (fun h4 => box19 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box26 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box31 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box33 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut13 bad
    (fun h4 => box6 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box18 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box32 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box34 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box1 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box35 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut34 bad
    (fun h3 => box2 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box34 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box36 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box37 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box4 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box36 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box38 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut34 bad
    (fun h3 => box5 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box37 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box39 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box35 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box38 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box40 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut19 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box41 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => box40 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box42 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box22 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box43 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut29 bad
    (fun h2 => box42 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box44 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut28 bad
    (fun h4 => box41 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box43 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box17 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box45 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box46 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box40 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box47 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box45 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box46 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box48 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut39 bad
    (fun h3 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box49 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut38 bad
    (fun h2 => box48 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box50 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut39 bad
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box51 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut38 bad
    (fun h2 => box50 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box15 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box52 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => box16 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box51 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box53 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box49 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box52 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box54 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut37 bad
    (fun h3 => box44 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box47 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box53 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box55 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut12 bad
    (fun h3 => box33 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box54 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box56 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut42 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box57 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut42 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box58 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box56 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box59 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut40 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box60 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut43 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box61 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut15 bad
    (fun h7 => box59 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box62 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut40 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box63 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box64 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut18 bad
    (fun h5 => box62 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box65 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut43 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box66 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut19 bad
    (fun h5 => box65 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box67 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut15 bad
    (fun h7 => box64 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box66 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box68 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box61 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box67 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box69 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box70 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut40 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box69 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box71 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut40 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box72 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box73 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut18 bad
    (fun h5 => box71 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box72 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box74 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box70 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box73 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box75 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut46 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box76 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 5) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box77 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut47 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box78 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut47 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box79 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box77 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box80 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box79 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box81 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut22 bad
    (fun h4 => box75 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box80 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box82 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut49 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box83 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut49 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box84 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box82 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box83 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box85 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut48 bad
    (fun h0 => box79 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box84 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box86 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut45 bad
    (fun h0 => box81 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box70 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box87 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut44 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box83 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box88 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut48 bad
    (fun h0 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box83 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box89 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h4 => box87 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box88 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box90 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box89 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box91 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h4 => box74 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box86 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box90 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box92 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box66 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box93 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 2) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut51 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box94 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box93 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box95 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 5) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box96 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 5) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box76 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box95 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box97 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut33 bad
    (fun h4 => box95 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box79 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box98 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box96 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box97 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box99 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => box94 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box98 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box100 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut45 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box82 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box101 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut45 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box83 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box102 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box100 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box101 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box103 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h0 => box80 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box102 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box104 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut50 bad
    (fun h0 => box99 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box103 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box105 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut44 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box101 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box106 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box107 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut48 bad
    (fun h0 => box106 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box101 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box108 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h4 => box105 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box107 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box109 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box103 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box108 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box110 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut28 bad
    (fun h4 => box92 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box104 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box109 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box111 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut13 bad
    (fun h4 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box91 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box110 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box112 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut52 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box113 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box60 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box112 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box114 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut34 bad
    (fun h3 => box61 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box113 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box115 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut52 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box57 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box116 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box115 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box117 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box66 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box116 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box118 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut34 bad
    (fun h3 => box67 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box117 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box119 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box114 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box118 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box120 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box121 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut43 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box120 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box122 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut43 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box123 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut44 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box124 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut19 bad
    (fun h5 => box122 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box123 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box125 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box121 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box124 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box126 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box127 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => box126 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box97 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box128 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut50 bad
    (fun h0 => box127 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box121 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box129 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut28 bad
    (fun h4 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box128 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box90 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box130 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut52 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box120 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box131 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box121 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box130 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box132 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut52 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box133 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => box123 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box132 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box134 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box124 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box133 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box135 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box131 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box134 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box136 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut52 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box84 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box137 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut39 bad
    (fun h3 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box136 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box138 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut52 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box83 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box139 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut39 bad
    (fun h3 => box88 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box138 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box140 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => box89 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box139 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box141 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box137 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box140 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box142 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut37 bad
    (fun h3 => box129 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box135 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box141 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box143 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut12 bad
    (fun h3 => box111 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box119 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box144 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box145 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box63 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box146 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut58 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box147 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box148 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut59 bad
    (fun h0 => box147 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box149 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut57 bad
    (fun h0 => box146 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box148 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box150 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut56 bad
    (fun h0 => box144 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box145 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box149 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box151 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut55 bad
    (fun h0 => box19 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box92 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box152 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut54 bad
    (fun h0 => box6 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box151 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box153 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut53 bad
    (fun h0 => box39 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box119 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box152 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box154 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box120 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box123 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box155 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut59 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box120 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box156 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut57 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box155 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box157 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut56 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box154 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box156 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box158 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut55 bad
    (fun h0 => box41 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box157 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box159 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut53 bad
    (fun h0 => box47 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box135 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box158 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box160 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut58 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box161 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box162 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut59 bad
    (fun h0 => box161 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box84 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box163 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut57 bad
    (fun h0 => box160 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box162 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box164 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut61 bad
    (fun h0 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box163 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box165 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut56 bad
    (fun h0 => box17 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box90 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box164 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box166 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut53 bad
    (fun h0 => box53 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box141 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box165 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box167 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut60 bad
    (fun h0 => box54 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box159 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box166 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box168 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut11 bad
    (fun h0 => box55 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box143 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box153 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box167 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box169 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut65 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box170 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut65 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box171 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box169 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box170 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box172 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut63 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box173 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut66 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box174 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut15 bad
    (fun h7 => box172 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box173 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box175 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut63 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box170 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box176 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box170 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box177 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut18 bad
    (fun h5 => box175 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box176 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box178 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut66 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box170 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box179 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut19 bad
    (fun h5 => box178 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box176 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box180 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut15 bad
    (fun h7 => box177 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box179 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box181 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box174 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box180 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box182 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box183 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut63 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box182 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box184 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut63 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box185 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box186 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut18 bad
    (fun h5 => box184 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box185 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box187 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box183 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box186 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box188 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut46 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box189 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 5) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box190 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 6) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box191 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut69 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => box190 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box192 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box189 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box191 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box193 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut22 bad
    (fun h4 => box188 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box192 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box194 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 6) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box195 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut71 bad
    (fun h1 => box194 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box196 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut70 bad
    (fun h1 => box191 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box195 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box197 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut68 bad
    (fun h1 => box193 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box183 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box196 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box198 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut71 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box199 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut67 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box198 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box200 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut69 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box201 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut70 bad
    (fun h1 => box200 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box198 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box202 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut27 bad
    (fun h4 => box199 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box201 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box203 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box196 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box202 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box204 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut20 bad
    (fun h4 => box187 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box197 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box203 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box205 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box173 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box179 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box206 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 2) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut51 bad
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box207 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box206 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box208 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 5) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box209 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 5) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut32 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box189 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box208 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box210 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut33 bad
    (fun h4 => box208 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box191 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box211 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => box209 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box210 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box212 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => box207 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box211 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box213 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 6) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut68 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box214 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 6) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut68 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box215 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 6) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box213 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box214 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box216 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut71 bad
    (fun h1 => box215 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box182 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box217 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h1 => box192 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box216 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box218 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut72 bad
    (fun h1 => box212 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box173 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box217 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box219 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut71 bad
    (fun h1 => box214 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box220 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut67 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box219 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box221 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut23 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => box200 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box222 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut70 bad
    (fun h1 => box221 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box219 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box223 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut27 bad
    (fun h4 => box220 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box222 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box224 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box217 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box223 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box225 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut28 bad
    (fun h4 => box205 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box218 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box224 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box226 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut13 bad
    (fun h4 => box181 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box204 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box225 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box227 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut73 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box228 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box173 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box227 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box229 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut34 bad
    (fun h3 => box174 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box228 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box230 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut73 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box170 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box231 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => box176 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box230 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box232 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box179 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box231 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box233 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut34 bad
    (fun h3 => box180 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box232 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box234 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box229 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box233 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box235 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box236 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut66 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => box235 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box237 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut66 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box238 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut67 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box239 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut19 bad
    (fun h5 => box237 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box238 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box240 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box236 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box239 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box241 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut31 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h7 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box242 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut30 bad
    (fun h4 => box241 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box210 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box243 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut72 bad
    (fun h1 => box242 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box236 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box196 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box244 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut28 bad
    (fun h4 => box240 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box243 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box203 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box245 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut73 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box235 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box246 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box236 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box245 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box247 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut73 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box248 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => box238 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box247 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box249 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut35 bad
    (fun h3 => box239 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box248 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box250 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box246 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box249 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box251 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut73 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box195 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box252 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut39 bad
    (fun h3 => box196 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box251 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box253 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut73 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h3 => box198 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box254 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut39 bad
    (fun h3 => box201 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box253 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box255 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut36 bad
    (fun h3 => box202 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box254 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box256 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box252 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box255 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box257 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut37 bad
    (fun h3 => box244 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box250 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box256 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box258 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut12 bad
    (fun h3 => box226 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box234 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box257 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box259 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box176 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box260 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut80 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box261 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut80 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box262 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box260 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box261 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box263 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut79 bad
    (fun h0 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box262 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box264 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut82 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box265 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut82 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h9 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box266 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box264 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box265 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box267 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut81 bad
    (fun h0 => box266 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box58 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box268 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h0 => box263 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box267 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box269 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut77 bad
    (fun h0 => box259 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box145 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box268 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box270 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut76 bad
    (fun h0 => box205 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box92 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box269 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box271 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut75 bad
    (fun h0 => box181 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box68 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box270 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box272 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut74 bad
    (fun h0 => box234 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box119 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box271 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box273 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut14 bad
    (fun h5 => box235 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box238 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box274 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box275 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut79 bad
    (fun h0 => box235 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box274 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box276 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box277 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut81 bad
    (fun h0 => box276 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box120 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box278 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut78 bad
    (fun h0 => box275 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box277 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box279 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut77 bad
    (fun h0 => box273 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box154 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box278 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box280 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut76 bad
    (fun h0 => box240 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box125 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box279 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box281 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut74 bad
    (fun h0 => box250 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box135 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box280 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box282 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut85 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box283 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut85 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box284 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box282 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box283 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box285 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut79 bad
    (fun h0 => box195 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box284 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box286 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut86 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box287 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut86 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box288 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box286 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box287 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box289 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut81 bad
    (fun h0 => box288 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box84 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box290 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut78 bad
    (fun h0 => box285 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box289 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box291 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut84 bad
    (fun h0 => box196 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box85 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box290 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box292 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut77 bad
    (fun h0 => box203 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box90 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box291 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box293 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut74 bad
    (fun h0 => box256 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box141 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box292 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box294 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut83 bad
    (fun h0 => box257 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box142 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box281 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box293 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box295 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 0) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut62 bad
    (fun h0 => box258 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box143 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box272 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box294 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box296 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut93 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box297 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box298 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut94 bad
    (fun h1 => box297 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box171 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box299 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut92 bad
    (fun h1 => box296 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box298 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box300 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut95 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box301 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut96 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box260 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box302 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut96 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box261 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box303 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => box300 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box301 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box302 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box304 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut94 bad
    (fun h1 => box303 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box263 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box305 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut97 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box264 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box306 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut97 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box265 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box307 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => box300 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box305 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box306 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box308 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut59 bad
    (fun h0 => box307 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box267 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box309 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut78 bad
    (fun h0 => box304 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box308 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box310 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut91 bad
    (fun h0 => box299 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box149 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box309 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box311 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut90 bad
    (fun h1 => box150 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box269 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box310 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box312 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 1) : mass g C ≤ 11 :=
  cut89 bad
    (fun h1 => box151 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box270 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box311 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box313 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut88 bad
    (fun h1 => box152 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box271 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box312 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box314 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut87 bad
    (fun h1 => box153 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box272 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box313 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box315 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut94 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box235 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box316 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut92 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box315 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box317 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut96 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box318 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut96 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box319 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box317 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box318 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box320 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut94 bad
    (fun h1 => box319 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box275 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box321 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut97 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box322 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut97 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box323 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box321 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box322 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box324 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut59 bad
    (fun h0 => box323 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box277 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box325 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut78 bad
    (fun h0 => box320 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box324 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box326 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut91 bad
    (fun h0 => box316 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box156 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box325 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box327 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 1) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut90 bad
    (fun h1 => box157 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box279 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box326 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box328 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut89 bad
    (fun h1 => box158 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box280 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box327 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box329 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 1) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut87 bad
    (fun h1 => box159 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box281 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box328 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box330 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut93 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box331 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box332 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut94 bad
    (fun h1 => box331 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box195 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box333 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut92 bad
    (fun h1 => box330 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box332 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box334 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut99 bad
    (fun h1 => box12 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box196 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box333 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box335 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 6) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut99 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box336 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 6) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut99 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box337 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 6) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box335 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box336 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box338 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut69 bad
    (fun h1 => box9 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box337 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box339 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 1) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut70 bad
    (fun h1 => box338 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box332 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box340 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut61 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box77 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box341 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut61 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box78 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box342 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut24 bad
    (fun h4 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => box340 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box341 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box343 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 1) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut48 bad
    (fun h0 => box342 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box162 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box344 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut95 bad
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h5 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h6 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))

private theorem box345 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut96 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box282 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box346 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut96 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box283 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box347 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 5) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut64 bad
    (fun h1 => box344 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box345 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box346 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box348 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 3) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut94 bad
    (fun h1 => box347 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box285 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box349 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 0) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut97 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box286 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box350 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 0) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut97 bad
    (fun h0 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h1 => small h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide))
    (fun h2 => box287 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box351 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 5) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut41 bad
    (fun h0 => box344 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box349 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h6 => box350 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box352 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 3) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut59 bad
    (fun h0 => box351 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box289 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box353 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 3) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut78 bad
    (fun h0 => box348 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box352 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box354 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 1) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut84 bad
    (fun h0 => box339 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box343 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box353 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box355 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 1) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut91 bad
    (fun h0 => box334 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h1 => box164 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box354 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box356 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 0) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut90 bad
    (fun h1 => box165 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box292 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h5 => box355 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box357 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 0) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut87 bad
    (fun h1 => box166 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box293 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h3 => box356 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box358 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 0) : mass g C ≤ 11 :=
  cut98 bad
    (fun h1 => box167 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box294 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box329 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h7 => box357 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem box359 (bad : ¬ Solves g C 8)
    (h0 : C 0 ≤ 7) (h1 : C 1 ≤ 7) (h2 : C 2 ≤ 3) (h3 : C 3 ≤ 1) (h4 : C 4 ≤ 7) (h5 : C 5 ≤ 3) (h6 : C 6 ≤ 1) (h7 : C 7 ≤ 3) (h8 : C 8 ≤ 0) (h9 : C 9 ≤ 3) : mass g C ≤ 11 :=
  cut10 bad
    (fun h1 => box168 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h2 => box295 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h4 => box314 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (fun h9 => box358 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem upper : P 8 ≤ 12 := by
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
    box359 bad h0 h1 h2 h3 h4 h5 h6 h7 h8 h9))))))))))
  omega
end Prepub.Returned.Root8
