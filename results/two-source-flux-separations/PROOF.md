# Paper L2 — Theorem-to-Lean Proof Map

Every main mathematical theorem in *Two-Source Delivery, Flux Interchange, Adaptive Weights, and Sharp Target Separations* (`main.tex`) is formalized in Lean 4.37.1 with Mathlib v4.37.1 over `SimpleGraph`, audited via `#print axioms` in `package/src/PaperL2Audit.lean` (zero `sorry`, zero custom axioms, zero `native_decide`).

| Paper reference | Result summary | Lean declaration(s) | Module (`package/src/`) |
|---|---|---|---|
| Lemma 1 (`lem:tight-pairs`) | Tight remote delivery mass $\ge 4k$ and linkage equality | `PaperL2.Crossing.sources_tight`, `PaperL2.Crossing.tight_eq` | `Crossing.lean` |
| Theorem 2 (`thm:crossing`) | $(4m+2)$-vertex crossing graph $G_{\times}(m)$: separate $m$ deliveries, every split fails, gap $\ge 2m$ | `PaperL2.Crossing.card_point`, `PaperL2.Crossing.crossing_connected`, `PaperL2.Crossing.crossing_stock_mass`, `PaperL2.Crossing.crossing_separately`, `PaperL2.Crossing.crossing_no_split`, `PaperL2.Crossing.crossing_price_gap` | `Crossing.lean` |
| Lemma 3 (`lem:frontier`) | Exact two-source Pareto frontier equivalence (single, stacked-2, mixed) | `PaperL2.exact_one`, `PaperL2.exact_two`, `PaperL2.exact_mixed` | `Core.lean` |
| Common remainder (cited Paper L) | Two-source remainder obstruction and common farthest vertex | `PaperL2.remainder_miss`, `PaperL2.residue_loss`, `PaperL2.pair_loss`, `PaperL2.common_far` | `Core.lean` |
| Free-singleton potential | Rooted price lower bound with simultaneous free singletons | `PaperL2.free_sites_price`, `PaperL2.free_sites_gap` | `Core.lean` |
| Marked redirection | Zero-mark-penalty weighted and unit redirection | `PaperL2.hit_count_load`, `PaperL2.redirect_real`, `PaperL2.redirect_unit` | `Core.lean` |
| Theorem 4 (`thm:g15`) | 15-vertex graph $G_{15}$: exact price $32t+13$ ($t\ge 1$), $(24,46)$ wins 2 vs.\ $(24,14)$ fails 1 | `PaperL2.TwoPiles.G15_exact`, `PaperL2.TwoPiles.G15_connected`, `PaperL2.TwoPiles.G15_both_distances`, `PaperL2.TwoPiles.G15_extract_fails`, `PaperL2.TwoPiles.G15_exact_all`, `PaperL2.TwoPiles.G15_lower_global`, `PaperL2.TwoPiles.G15_exchange_cost` | `TwoPiles.lean` |
| Lemma 5 (`lem:flux-sandwich`) | Directed cut flux-balance sandwich inequality | `PaperL2.Flux.cut_track`, `PaperL2.Flux.sandwich` | `Flux.lean` |
| Theorem 6 (`thm:flux-meet`) | Geodesic cone bounds, first meeting, exact $2^k\mid a$, residue gap | `PaperL2.Flux.two_sources`, `PaperL2.Flux.first_meet`, `PaperL2.Flux.exact_split`, `PaperL2.Flux.gap_mod` | `Flux.lean` |
| Theorem 7 (`thm:interchange`) | Sharp $\delta=2$ interchangeability, rooted/global Strong Target windows, failure dichotomy | `PaperL2.Flux.exact_interchange`, `PaperL2.Flux.near_exact_interchange`, `PaperL2.Flux.pair_strong_target`, `PaperL2.Flux.pair_strong_global`, `PaperL2.Flux.pair_strong_failure` | `Flux.lean` |
| Theorem 8 (`thm:g12`) | 12-vertex graph $G_{12}$ showing $\delta=2$ sharpness at $(4,6)$ | `PaperL2.Flux.G12_exact`, `PaperL2.Flux.G12_connected`, `PaperL2.Flux.delta_two_sharp` | `Flux.lean` |
| Lemma 9 (`lem:shield`) | Adaptive two-weight shielding lemma | `PaperL2.Adaptive.outside`, `PaperL2.Adaptive.shield_hit`, `PaperL2.Adaptive.shield_joint` | `Adaptive.lean` |
| Theorem 10 (`thm:exchange`) | Escape lemma and dyadic exchange theorem | `PaperL2.Adaptive.escape`, `PaperL2.Adaptive.route`, `PaperL2.Adaptive.exchange` | `Adaptive.lean` |
| Corollary 11 (`cor:force`) | Support-discounted dyadic forcing | `PaperL2.Adaptive.marked`, `PaperL2.Adaptive.force` | `Adaptive.lean` |
| Theorem 12 (`thm:separated`) | No-diameter opposite-set bound $t2^m+s(C)+s(D)\le \pi_t(G)+2$ | `PaperL2.Adaptive.separated_price`, `PaperL2.Adaptive.close_pair` | `Adaptive.lean` |
| Theorem 13 (`thm:halves`) | Single halves, paired halves, power-of-two residue elimination | `PaperL2.Adaptive.single_halves`, `PaperL2.Adaptive.marked_meeting`, `PaperL2.Adaptive.halves`, `PaperL2.Adaptive.allocate`, `PaperL2.Adaptive.half_test`, `PaperL2.Adaptive.rescue`, `PaperL2.Adaptive.power_tail` | `Adaptive.lean` |
| Single-source & interval | Single-source Strong Target, shortest relay, interval forcing | `PaperL2.Adaptive.single_source_strong_target`, `PaperL2.Adaptive.shortest_relay_solves`, `PaperL2.Adaptive.interval` | `Adaptive.lean` |
| Theorem 14 (`thm:g19`) | $G_{19}$: $R_1=39$, $R_t=32t+5$ ($t\ge 2$), double-sided replay, $\pi_t(G_{19})\ge 32t+8$, universal distribution & Strong Target on $\{17,18\}$ | `PaperL2.Separations.G19_exact`, `PaperL2.Separations.G19_connected`, `PaperL2.Separations.G19_diam_and_sources`, `PaperL2.Separations.G19_double_sided_replay`, `PaperL2.Separations.G19_price_one_exact`, `PaperL2.Separations.G19_price_comparison_false`, `PaperL2.Separations.G19_global_lower`, `PaperL2.Separations.G19_redirect`, `PaperL2.Separations.G19_stack_distributes`, `PaperL2.Separations.G19_pair_strong` | `Separations.lean` |
| Theorem 15 (`thm:menus`) | Abstract menus at $Q=8,16,32$, flux checks, $d=4$ and $d=5$ exclusions | `PaperL2.Separations.abstract_Q8`, `PaperL2.Separations.near16`, `PaperL2.Separations.prices16`, `PaperL2.Separations.impossible16`, `PaperL2.Separations.rules32`, `PaperL2.Separations.flux32`, `PaperL2.Separations.near32`, `PaperL2.Separations.prices32`, `PaperL2.Separations.impossible32` | `Separations.lean` |

## External / Written-Only Items

- **436-vertex diameter-12 fixed-stock witness** (end of Section 6): reproducible Python-checked certificate bundled in `package/supplement/` (`price-frontier.json`, `win2.json`, `win3.json`, `validate.py`: 436 vertices, 512 edges, diameter 12, joining the hub to the 73 old vertices other than the two sources, unclipped closure over 9,414,658 ordered pairs on oriented edges, two legal move replays of 9,644 and 9,501 moves, mixed failure at $(3632,6014)$). Not formalized in Lean 4.37.1.
- **Graph realizability of other abstract $Q=32$ mixed-above-pure menus**: open. (The specific pair $A_{32}, B_{32}$ is impossible in every unweighted simple graph, because its pure minima $32 = 2^5$ force distance $5$, where Theorem 10(b) rules out both menus.)

## Toolchain & Verification

- **Lean toolchain:** `leanprover/lean4:v4.37.1` + Mathlib `v4.37.1` (pinned in `package/lean-toolchain` and `package/lake-manifest.json`).
- **Build & replay:** `python3 package/verify.py` (passes with assertions enabled; rejects `python3 -O`). All 7 Lean modules compile cleanly and the 89 selected declarations listed in `PaperL2Audit.lean` use strictly `{propext, Classical.choice, Quot.sound}`. Exact kernel replay and standalone supplement verification commands (run from the paper folder):
  ```sh
  (cd package && lake build PaperL2Audit && lake env leanchecker --fresh -v PaperL2Audit)
  python3 package/supplement/validate.py
  ```
