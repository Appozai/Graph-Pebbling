# Cartesian squares violating Graham’s pebbling inequality

[PDF](main.pdf) · [TeX](main.tex) · [Checked statements](verification/CheckAllB.lean) · [All seven papers](../../README.md) · [Proof guide](PROOF.md)

Weighted incidence systems and explicit square examples.

From the collection root, run `python3 verify.py --paper B` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper B` for a temporary manuscript build.

The supplementary command `python3 verification/verify_certificates.py --test-negative-controls` checks the arithmetic and five negative controls. The original `bash verification/verify_all.sh` checks the base incidence proof and semantic bridge. Use the collection command above for the extended formal results.
