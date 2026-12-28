import GateBands
open GraphPebbling.Core
namespace Prepub.K94.Packing
set_option maxHeartbeats 70000000
set_option maxRecDepth 6000
abbrev Idx := Fin 5
def chart (i : Idx) : Board Pt :=
  match i with
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => w4
def hub (i : Idx) : Pt :=
  match i with
  | 0 => 125
  | 1 => 124
  | 2 => 119
  | 3 => 104
  | 4 => 69
def bridge (x : Pt) (j : Idx) : Pt :=
  match x.val with
  | 1 => (match j with | 0 => 0 | 1 => 123 | 2 => 118 | 3 => 103 | 4 => 68)
  | 2 => (match j with | 0 => 0 | 1 => 122 | 2 => 117 | 3 => 102 | 4 => 67)
  | 3 => (match j with | 0 => 0 | 1 => 121 | 2 => 116 | 3 => 101 | 4 => 66)
  | 4 => (match j with | 0 => 0 | 1 => 120 | 2 => 115 | 3 => 100 | 4 => 65)
  | 5 => (match j with | 0 => 123 | 1 => 0 | 2 => 114 | 3 => 99 | 4 => 64)
  | 6 => (match j with | 0 => 122 | 1 => 0 | 2 => 113 | 3 => 98 | 4 => 63)
  | 7 => (match j with | 0 => 121 | 1 => 0 | 2 => 112 | 3 => 97 | 4 => 62)
  | 8 => (match j with | 0 => 120 | 1 => 0 | 2 => 111 | 3 => 96 | 4 => 61)
  | 15 => (match j with | 0 => 118 | 1 => 114 | 2 => 0 | 3 => 89 | 4 => 54)
  | 16 => (match j with | 0 => 117 | 1 => 113 | 2 => 0 | 3 => 88 | 4 => 53)
  | 17 => (match j with | 0 => 116 | 1 => 112 | 2 => 0 | 3 => 87 | 4 => 52)
  | 18 => (match j with | 0 => 115 | 1 => 111 | 2 => 0 | 3 => 86 | 4 => 51)
  | 35 => (match j with | 0 => 103 | 1 => 99 | 2 => 89 | 3 => 0 | 4 => 34)
  | 36 => (match j with | 0 => 102 | 1 => 98 | 2 => 88 | 3 => 0 | 4 => 33)
  | 37 => (match j with | 0 => 101 | 1 => 97 | 2 => 87 | 3 => 0 | 4 => 32)
  | 38 => (match j with | 0 => 100 | 1 => 96 | 2 => 86 | 3 => 0 | 4 => 31)
  | 70 => (match j with | 0 => 68 | 1 => 64 | 2 => 54 | 3 => 34 | 4 => 0)
  | 71 => (match j with | 0 => 67 | 1 => 63 | 2 => 53 | 3 => 33 | 4 => 0)
  | 72 => (match j with | 0 => 66 | 1 => 62 | 2 => 52 | 3 => 32 | 4 => 0)
  | 73 => (match j with | 0 => 65 | 1 => 61 | 2 => 51 | 3 => 31 | 4 => 0)
  | _ => 0
theorem cross : ∀ i j : Idx, i ≠ j → ∀ x, chart i x=8 →
    chart j x=0 ∧ chart i (bridge x j)=4 ∧ chart j (bridge x j)=4 ∧ disj x (bridge x j) := by
  unfold disj; decide
theorem sizes : ∀ i : Idx, chart i (hub i)=16 ∧ ∀ x,
    (chart i x < 4 ∨ chart i x=4 ∨ chart i x=8 ∨ (chart i x=16 ∧ x=hub i)) ∧
    (0 < chart i x → chart i x < 4 → net x=7) := by decide
theorem no_three : ∀ x, ∀ i : Idx, chart i x=4 → ∀ j, i ≠ j → chart j x=4 →
    ∀ k, i ≠ k → j ≠ k → chart k x=0 := by decide
theorem ok (i : Idx) : Certified (chart i) := by
  match i with
  | 0 => exact ok0
  | 1 => exact ok1
  | 2 => exact ok2
  | 3 => exact ok3
  | 4 => exact ok4
end Prepub.K94.Packing
