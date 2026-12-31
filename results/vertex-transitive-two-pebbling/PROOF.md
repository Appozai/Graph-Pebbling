# Proof Map: Vertex-Transitive Two-Pebbling at Large Order and Small Diameter

**Status of the universal problem:** Universal vertex-transitive two-pebbling (`Cut.Target`) remains **OPEN**. Every result below is a partial closure, structural constraint, or exact computational witness.

## 1. Conventions and Core Predicates

All formalized statements live in the standalone, Mathlib-free Core Lean 4.34.1 package `package/src/` (515 modules, 683 directed import edges, acyclic DAG, pinned in `package/SOURCES.sha256`).

| Mathematical notation | Lean identifier | Definition / meaning |
|---|---|---|
| $G = (V, E)$, order $n = \|V\|$ | `Graph V`, `G.order` | Finite simple undirected graph (`PebblingCore.lean`) |
| Board $B$, mass $\|B\|$ | `Board V`, `mass G B` | Nonnegative integer pebbles per vertex (`PebblingCore.lean`) |
| Support size $\|\supp(B)\|$ | `supportSize G B` | Number of vertices with $B(v) > 0$ (`PebblingCore.lean`) |
| Empty sites $z(B) = n - \|\supp(B)\|$ | `zeroCount G B` | Number of vertices with $B(v) = 0$ (`PaperD_TwoPebbling.lean`) |
| Global price $\pi(G)$ | `piK G c 1` | $\max_r \pi(G, r)$ (`PebblingCore.lean`) |
| Price excess $x = \pi(G) - n$ | `piK G c 1 - G.order` | Nonnegative for connected graphs (`Chain.order_le`) |
| Global 2PP | `HasGlobal2PP G c` | $\forall r\, B,\; 2\pi(G)+1 \le \|B\|+\|\supp(B)\| \implies \text{Delivers } G\, B\, r\, 2$ (`PaperD_TwoPebbling.lean`) |
| Universal VT 2PP | `Cut.Target` | Every finite connected VT graph satisfies `HasGlobal2PP` (`CutAudit.lean`) |
| Closed neighborhood $\|N[r]\| = \deg(r)+1$ | `TenAtoms.width G r` | `width ≤ 9` means $\deg(G) \le 8$; `width ≥ 10` means $\deg(G) \ge 9$ (`TenAtoms.lean`) |
| Eccentricity $\le 3$ | `Within G r` | Equivalent to $\diam(G) \le 3$ for VT graphs (`PrismBase.lean`, `EccTwo.lean`) |
| Vertex-connectivity $\ge k$ | `IsKConnected G k` | $n > k$ and deleting $< k$ vertices leaves $G$ connected (`PaperD_TwoPebbling.lean`) |
| Vertex-transitivity at $r$ | `TransitiveAt G r` | $\forall x,\; \exists \phi \in \Aut(G),\; \phi(x) = r$ (`EccTwo.lean`) |
| Packed board | `TenNext.Packed G B` | Every neighbor of a vertex with $B(v) \ge 3$ is occupied (`TenFork.lean`) |

## 2. Formalized Theorems (Core Lean 4.34.1, Zero Mathlib)

### 2.1 Diameter at most three (`Hop.lean`, `Rows.lean`, `Triple.lean`, `Twice.lean`, `Close.lean`, `NineOut.lean`)
- `Hop.degree_nine`: Connected VT, $\diam(G) \le 3$, $\deg(G) \ge 9$ (`10 ≤ TenAtoms.width G r`) $\implies$ `HasGlobal2PP G c`.
- `Hop.nine`: Connected VT, $\diam(G) \le 3$, $\kappa(G) + x \ge 9$ $\implies$ `HasGlobal2PP G c`.
- `NineOut.board`: Connected VT, $\diam(G) \le 3$, no additional $\kappa$-connectivity assumption; every packed failing board has $z(B) + x \le 9$.
- `NineOut.three`: Connected VT, $\diam(G) \le 3$; any failure of global 2PP satisfies $\deg(G) \le 8$, $n \le 457$ (Moore bound $1 + 8 + 8\cdot 7 + 8\cdot 7^2$), and $\kappa(G) + x \le 8$. Supersedes the earlier degree-9 Moore bound $658$.
- `NineOut.frontier`: Equivalence of `Cut.Target` with its restriction to `NineOut.Left`.

### 2.2 Thin cuts (`Shell.lean`, `Wall.lean`, `Thin.lean`, `CutLink.lean`)
- `Cut.menger`: Finite Menger theorem for vertex-disjoint directed routes (`CutLink.lean`).
- `Shell.flow`: Pairs walk along odd-occupied sites without loss; only empty neighbors of $r$ require two pairs to meet.
- `Wall.board`: Any connected graph (any diameter); every failing board induces $X \ni r$ with $|\Rim(X)| \le 1 + |X \cap N(r) \cap Z| + |\Rim(X) \setminus N(r) \cap Z|$ and $|\Rim(X)| + 2x + 1 \le 2\sum_{v \in \Far(X)} \lfloor B(v)/2 \rfloor$.
- `Thin.counts`: Consequence $|\Rim(X)| \le z(B)$ and $|\Rim(X) \cap N(r)| \le |X \cap N(r)| + 1$.
- `Thin.closed`: Connected VT, $\diam(G) \le 3$; no $(x,9,4)$-narrow and no $(x,5,16)$-narrow cut around $r$ $\implies$ `HasGlobal2PP G c`.
- `Thin.closed_every`: Connected VT, $\diam(G) \le D$; no $(x,4^D-2,2^{D+1})$-narrow cut around $r$ $\implies$ `HasGlobal2PP G c`.
- `Thin.frontier`: Equivalence of `Cut.Target` with its restriction to `Thin.Left`.

*Non-Lean scope observation:* Taking $X = V \setminus N[v]$ for $v$ at distance $\ge 3$ shows the thin-cut condition is vacuous for $\deg(G) \le 5$ at $D=3, x=0$ (as $(0,5,16)$-narrow; the crown $K_{5,5}-M$ has no $(0,9,4)$-narrow set), and for $\deg(G)+2x+1 \le 2^{D+1}$ at $D \ge 3$ when $\diam(G) \ge 3$.

### 2.3 Large order at arbitrary diameter (`Steep.lean`, `Swell.lean`, `Ride.lean`, `Heap.lean`, `Flow.lean`, `Aim.lean`)
- `Steep.steep`: Connected VT, $\diam(G) \le D$ ($D \ge 2$), $|B_j(r)| \ge 2^{16j+8}$ for $1 \le j$ with $2j \le D$ and $|B_j(r)| \ge 2^{12D}$ for $D < 2j \le 2D$ $\implies$ `HasGlobal2PP G c`.
- `Steep.large`: Connected VT, $\diam(G) \le D$ ($D \ge 1$), $n \ge 2^{24D}$ $\implies$ `HasGlobal2PP G c`. Improves `Swell.large` ($2^{74D}$) and lowers the four-formula closed-form benchmark starting at $D = 14$ (in the enlarged benchmark including `Grow.by_order`, the first improvement occurs at $D = 31$).
- `Steep.frontier`: Equivalence of `Cut.Target` with its restriction to `Steep.Left`.

### 2.4 Averaging, crowding, and fixed-diameter bounds (`Law.lean`, `LawMain.lean`, `Inward.lean`, `Near.lean`, `OrbitMain.lean`)
All entries below assume connected VT graphs with $\diam(G) \le D$ (and $D \ge 1$ for `Inward.half`, `Inward.by_half`, `Inward.half_degree`, `Orbit.wide`).
- `Law.price_window`: $n \le \pi(G) \le n + 4^D$.
- `Law.few_holes`: Failing board satisfies $z(B) + 2x + 1 < 2\cdot 4^D$.
- `Law.degree`: $\deg(G) \ge 3\cdot 4^D - 3 \implies$ `HasGlobal2PP G c`.
- `Inward.half`, `Inward.by_half`, `Inward.half_degree`: ($D \ge 1$) Failing board satisfies $z(B) + x + 2 \le 4^D$; $\kappa(G) + x \ge 4^D - 1$ or $2\deg(G)+7 \ge 3\cdot 4^D \implies$ `HasGlobal2PP G c`.
- `Inward.crowded_root`, `Inward.dear_graph`: Crowding inequality at root and excess-only closure.
- `Orbit.wide`: ($D \ge 1$) $\deg(G) \ge (4(D+1)^2 + 3(D+1))2^{D+1} \implies$ `HasGlobal2PP G c`.

### 2.5 Few-pile reductions (`Few.lean`, `Sparse.lean`)
- `Few.piles`, `Few.three`: Connected graph, $\diam(G) \le D$ ($D \ge 1$); failing board with $z(B)+x+2 > 2^D$ satisfies $2(z(B)+x)+1 \le \operatorname{piles}(B)\cdot (2^D-2)$ and has $\ge 3$ piles.
- `Sparse.one`, `Sparse.two`: Connectivity/excess thresholds forcing $\ge 2$ and $\ge 3$ piles.
- `Sparse.deg_four`, `Sparse.deg_seven`: For connected VT graphs with $\diam(G)\le 3$ and boards meeting the 2PP threshold ($2\pi(G)+1\le |B|+|\supp(B)|$) that fail delivery, $\deg(G)\ge 4$ forces $\ge 2$ piles and $\deg(G)\ge 7$ forces $\ge 4$ piles.
- `Sparse.leaf_four`, `Sparse.leaf_seven`: Equivalences of global 2PP in those degree classes ($\diam(G)\le 3$, $\deg(G)\ge 4$ resp.\ $\ge 7$) with the fixed-graph sparse-reduction implication (`Thin w m`: for each fixed graph $G$ in the class, if $G$ has a failing board meeting the 2PP threshold, then that same graph $G$ has a failing board with $\le 1$ resp.\ $\le 3$ piles, possibly at another root).
- Cubic diameter-3 table (Section 7.2, p. 7, and Table 3, p. 8): `verify.py` checks empty-root losing boards directly; occupied-root bounds follow from the $\pi+n$ cap.

## 3. Standalone Computations (`package/verify.py`, NOT Lean)

1. **Package integrity:** Verifies `lean-toolchain` (`leanprover/lean4:v4.34.1`), all 517 SHA-256 digests in `SOURCES.sha256` (515 modules, `lean-toolchain`, and `verify.py`), complete acyclic import closure (515 modules, 683 directed edges), zero Mathlib imports, and zero non-comment `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`extern`/`partial`.
2. **Necessity of symmetry (`verify_non_vt_cubic10`):** Checks the 10-vertex, 3-regular, 3-connected non-VT graph $G_{10}$ (edges `0-1 2-3 3-4 0-5 1-5 0-6 2-6 1-7 4-7 4-8 6-8 7-8 2-9 3-9 5-9`): diameter 3, 6 automorphisms, 3 orbits `{0,2,8}`, `{1,3,4,5,7,9}`, `{6}`, exact rooted price 10 at all 10 roots, and score-21 failing board `(0,0,1,5,6,0,0,1,1,1)` at root 0 (plus orbit-0 images at roots 2 and 8).
3. **Degree 3 at diameter 3 (`verify_cubic_vt_d3`):** Exhaustive BFS-canonical enumeration across orders 6–22 (Moore bound 22) produces exactly 7 connected VT cubic graphs of diameter 3 (orders 8, 10, 10, 12, 12, 12, 14) and verifies exact rooted prices and 2PP by branch-and-bound on every one.
4. **$C_9$ one-pile refutation (`verify_c9_one_pile_refutation`):** Confirms exact price $\pi(C_9) = 21$ (max allowed losing score $2\pi(C_9)=42$, winning threshold $43$), max one-pile losing score 38, and explicit two-pile losing board `(0,0,0,1,26,7,1,0,0)` of score 39.
5. **Moore & frontier exponent table (`verify_bounds_tables`):** Confirms $457$ (vs $658$), exact integer tenth-power upper-bound checks on all 13 checkpoints $D = 4,\dots,5000$ (equality allowed), $D=14$ as the first improvement from $2^{24D}$ in the four-formula comparison, and $D=31$ with `Grow.by_order` checked over $1 \le k \le D$.

## 4. Open Frontier

- **Diameter exactly $3$** (diameter $\le 2$ is closed by `EccTwo.diameter_two`; degree $2$ at diameter $3$ is $C_6, C_7$): Degrees $4 \le \deg(G) \le 8$, order $n \le 457$, $\kappa(G) + \pi(G) - n \le 8$ (thin-cut cases only for $d=6,7,8$; all $d=4,5$). Degree 8 is not closed here.
- **Diameter $\ge 4$:** Order $n < 2^{24D}$ outside the closed degree, connectivity, ratio, and thin-cut thresholds.
- **Universal question:** `Cut.Target` remains open.
