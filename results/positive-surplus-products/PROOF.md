# Proof Map — *Positive-Surplus Products and Restricted Pebbling Schedules*

This guide maps every theorem, proposition, lemma, and corollary in [main.tex](main.tex) ([main.pdf](main.pdf)) to its Core Lean 4.34.1 declaration, exact integer certificate set, or written proof, and to the standalone verifier [verify.py](verify.py).

## Toolchain and dual-audit Lean layout

All Lean sources in `lean/` are zero-Mathlib Core Lean 4.34.1 (47 `.lean` files total, pinned in the root `SOURCES.sha256`). Two strictly separated audit entry points are provided:

1. **`lean/PaperNAudit.lean`** (44 existing verified Core Lean source modules + audit entry = 45 files): rectangular-grid three-stage schedules, two-nonneighbor root price and 17-code irreducibility classification, weak-cover product reduction, unrestricted pentagon square price, and rooted/global two-nonneighbor product bounds.
2. **`lean/PaperNExtAudit.lean`** (`HarvestN.lean` + audit entry = 2 files): basic rounded-half odd-harvest law at radius at most two (`PaperN.harvest`).

Reproduction commands (from this paper directory):

```sh
python3 -B verify.py
python3 ../../verify.py --paper N   # Full Core + Extension audits (47 modules)
```

> **Replay status:** Fresh Core Lean 4.34.1 compilation, axiom inspection, and `leanchecker --fresh` kernel replay **PASSED** via `../../verify.py --paper N` for both `PaperNAudit` (45 modules, 16 `#print axioms` targets) and `PaperNExtAudit` (2 modules, 1 `#print axioms` target), with every audited declaration strictly within `{propext, Classical.choice, Quot.sound}`.

## Theorem-to-evidence map

| Manuscript item | Lean module and declaration | Audit entry | Written proof / Python check |
|---|---|---|---|
| **Theorem 1** (Three-stage grid corner, VHV or HVH) | `GridBudget.lean`, `GridMoves.lean`, `GridSchedule.lean` · `Prepub.Grid.valid_stage`, `Prepub.Grid.corner` | `PaperNAudit` | Section 2 |
| **Theorem 2** (Arm selection, arbitrary-target & global three-stage grids) | `ArmSelection.lean`, `ArmTransfer.lean` · `Prepub.Grid.two_arms`, `select_product`, `all_targets`, `global_three` | `PaperNAudit` | Section 2 |
| **Theorem 3** (Exact two-nonneighbor root price) | `TwoFarCapacity.lean`, `TwoFarCount.lean`, `TwoFarArithmetic.lean`, `TwoFarPrice.lean` · `Prepub.TwoFar.price` | `PaperNAudit` | Section 3 |
| **Theorem 4** (17 irreducible two-nonneighbor codes & unbounded peeling) | `TwoFarCores.lean` · `Prepub.TwoFar.seventeen`, `Prepub.TwoFar.reduce_all` | `PaperNAudit` | Section 3; `verify.py` (17/17 codes) |
| **Theorem 5** (Two-nonneighbor product equivalence to C₅ square) | `FourFar.lean`, `GateCover.lean`, `GateCopies.lean`, `GateLeaf.lean`, `Pentagonal.lean`, `TwoFarProducts.lean` · `Prepub.TwoFar.reduction`, `Prepub.TwoFar.iff_square` | `PaperNAudit` | Section 3 |
| **Theorem 6** (Pentagon square price 25 & rooted/global two-nonneighbor products) | `PentRow.lean`, `PentBox.lean`, `PentCuts.lean`, `PentSides.lean`, `PentFinish.lean`, `PentSquare.lean` · `Prepub.Cycle.square25`, `pent_square_exact`; `Prepub.TwoFar.small_products`, `rooted`, `global_product` | `PaperNAudit` | Section 4 |
| **Proposition 7** (Restricted VHV or HVH reading of C₅ square proof) | Inspects `PentBox.lean`, `PentCuts.lean`, `PentSides.lean`, `PentFinish.lean`, `PentSquare.lean` | Written reading | Section 4 |
| **Theorem 9** (Basic rounded-half odd-harvest law at radius ≤ 2) | `HarvestN.lean` · `PaperN.harvest` | `PaperNExtAudit` | Section 5 |
| **Theorem 10** (Sharp odd-harvest gap under no first-layer separator) | — | Written | Section 5; `verify.py` (756 stocks across C₄, C₅, Q₆ + P₃ sharpness) |
| **Theorem 12** (Universal three-stage VHV dominator inequality) | — | Written | Section 6 |
| **Corollary 13** (Unconditional ecc ≤ 2 closures: both > 0, (0, ≥ 2), ecc ≤ 1) | — | Written | Section 6 |
| **Theorem 14** (Active-row VHV master theorem, incl. conditional (0, 1)) | — | Written | Section 6 |
| **Proposition 15** (28-pebble separation witness on C₄ × Q₆) | — | Exact replay | Section 6; `verify.py` (HV, VH fail; reordered 14-move VHV wins) |
| **Lemma 16** (Odd-cycle affine split inequalities) | — | Written | Section 7 |
| **Theorem 17** (Five odd tori: C₅×C₇, C₅×C₉, C₇×C₇, C₇×C₉, C₉×C₉) | — | Exact integer certs | Section 7; `verify.py` (37/37 certs in `certs/`) |

## Independent Python verification summary (`verify.py`)

- `lean/` inventory: 47/47 Lean source files present (SHA-256 digests pinned in root `SOURCES.sha256`).
- `certs/CERTS.sha256`: 37/37 odd-torus JSON certificates match.
- Odd-torus exact integer certificate checker (standard library only, no solver dependency): 37/37 certificates pass (2,523 leaves, 1,500 branches, 6/6 negative-control certificates rejected):
  - `C₅ □ C₇` (mass 55, VHV or VH): 17 certs, 1,264 leaves, 707 branches.
  - `C₅ □ C₉` (mass 105, VHV or VH): 17 certs, 26 leaves, 3 branches.
  - `C₇ □ C₇` (mass 121, HV or VH): 1 cert, 1,231 leaves, 790 branches.
  - `C₇ □ C₉` (mass 231, HV or VH): 1 cert, 1 leaf, 0 branches.
  - `C₉ □ C₉` (mass 441, HV or VH): 1 cert, 1 leaf, 0 branches.
- `C₅` losing-profile exhaustiveness: 17 canonical dihedral profiles cover all 29 exact losing vectors.
- `C₄ □ Q₆` 28-pebble witness (`Q₆` = six-vertex chorded pyramid, not path `P₆`): exact prices `π(C₄, 0) = 4` and `π(Q₆, 0) = 7`; `HV` row harvests `(0, 0, 3, 0)` lose on `C₄`; `VH` column harvests `(0, 0, 0, 3, 0, 2)` lose on `Q₆`; reordered 14-move `VHV` sequence (transfer `(2, 3) → (1, 3)` first, leaving 9 at `(2, 3)`, then 11 row moves, then 2 target-column moves) legally reaches `(0, 0)` with final mass 14.
- Two-nonneighbor codes: 17/17 irreducible codes match exact excess check.
- `U2-2CONN` small-graph check: 756/756 non-root stocks up to mass 6 pass across `C₄`, `C₅`, and `Q₆`; `P₃` counterexample `(0, 0, 3)` confirms sharpness of the no-first-layer-separator hypothesis.
