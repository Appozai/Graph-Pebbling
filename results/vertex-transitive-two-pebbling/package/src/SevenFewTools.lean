import SevenNearShut
import SevenFewFill

/-! # Universal toolkit: exact-mass `FewWin`, sharp two-layer gates, odd-hub / stack / C-site eliminations, and local `8+`-pair control
    All lemmas below hold on every finite graph (only `goal_of_exact_least` and `price_gates_sharp` / `two_layer_gates` use the price).
    1. **Exact-mass measure & `FewWin` suite:** `prism_mono`, `trim_two`, `goal_of_exact_least` (gives `mass A + mass B = 2p` together with
       `FewWin`), `few_fill_BB`, `few_fill_AB`, `few_fill_A_AA`, `few_fill_A_BB`, `few_fill_A_AB`, `few_even_B_to_A`, `few_even_B_to_B`,
       `few_even_A_to_A`, `few_even_A_to_B`, `few_plus_one_of_hop_B`, `few_plus_one_of_bare_B`, `few_no_fill_if_slack`.
    2. **Sharp two-layer gate engine:** `price_gates_sharp` (`G.order + 6 ≤ p + |gates|`, giving `≥ 6` at `p = n` even for `s = 2`, and `≥ 5` at
       `p = n + 1`), and `two_layer_gates` (asymmetric separation with arbitrary `T0` containing `r` at zero gate cost, `S_K`, and `S_R ⊆ S_K`).
    3. **Free-hole-proof, odd-hub, stack-aware & C-site gate eliminations:** `odd_walk_in`, `no_root_solid`, `no_K_inter_R_sol`, `centre_root_solid`,
       `unit_to_hub_door`, `unit_to_half_door`, `unit_to_csite_door`, `centre_to_door`, `centre_to_half_door`, `centre_to_csite_door`.
    4. **Local `8+`-pair control:** `heavy_to_neighbor`, `two_heavy_feed_K`, `pair_and_heavy_feed_K`, `two_groups_one_centre`.
    5. **Menger stack cut & donor-root exclusion:** `stack_door_cut`, `pairs_door_cut`, `root_B_of_hole_way`, `four_pairs_with_root_B`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-! ## 1. Monotonicity, exact-mass measure, and `FewWin` trades -/

/-- Monotonicity on the prism via `biFlow_iff`. -/
theorem prism_mono {A A' B B' : Board V} (hA : ∀ v, A v ≤ A' v) (hB : ∀ v, B v ≤ B' v)
    (h : Solves (Cart G K2Graph) (two A B) (r,0)) : Solves (Cart G K2Graph) (two A' B') (r,0) := by
  obtain ⟨m0,m1,F⟩ := biFlow_iff.1 h
  exact biFlow_iff.2 ⟨m0,m1,F.adj0,F.adj1,F.stop0,F.stop1,
    by have := F.hit; have := hA r; have := hB r; omega,
    fun v vr => by have := F.bal0 v vr; have := hA v; have := hB v; omega,
    fun v vr => by have := F.bal1 v vr; have := hA v; have := hB v; omega⟩

/-- Trim a two-layer board down to any target mass `k ≤ mass A + mass B`. -/
theorem trim_two (A B : Board V) {k : Nat} (hk : k ≤ mass G A + mass G B) :
    ∃ A' B' : Board V, (∀ v, A' v ≤ A v) ∧ (∀ v, B' v ≤ B v) ∧ mass G A' + mass G B' = k := by
  by_cases h : k ≤ mass G A
  · obtain ⟨A',leA,mA⟩ := trim_board G A k h
    refine ⟨A',fun _ => 0,leA,fun _ => Nat.zero_le _,?_⟩
    have z : mass G (fun _ : V => 0) = 0 := total_zero_of_all_zero fun _ _ => rfl
    omega
  · obtain ⟨B',leB,mB⟩ := trim_board G B (k - mass G A) (by omega)
    exact ⟨A,B',fun _ => Nat.le_refl _,leB,by omega⟩

/-- `LeastLeft` with exact mass `2p`, via lexicographic `(mass, pairSum)` in `goal_of_measure`. -/
def ExactLeastLeft : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * piRooted G c r 1 → FewWin G c r A B →
      (SixLoss G c r A B ∨
        (piRooted G c r 1 + 1 ≤ oddCount G B + pairSum G B ∧ oddCount G B + pairSum G B ≤ G.order + 2 ∧
          8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ∧
          Costly G r (addBoard B (halfFloor A)) ∧
          oddCount G B + pairSum G B + 1 ≤ G.order + sites G (Rich G r (addBoard B (halfFloor A))))) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

/-- **Exact-mass reduction.** A minimal counterexample has exact mass `2p` and `FewWin`. -/
theorem goal_of_exact_least (h : ExactLeastLeft) : Goal := by
  let μ : ∀ (V : Type) [DecidableEq V], Graph V → Board V → Board V → Nat :=
    fun V _ G A B => (mass G A + mass G B) * (mass G A + mass G B + 1) + (pairSum G B + pairSum G A)
  refine goal_of_measure μ (fun V _ G H x A B => by simp only [μ]; rw [x.mass A,x.mass B,x.pairSum B,x.pairSum A]) ?_
  intro V _ G c r d k below A B big ih sat
  have lex_lt : ∀ A' B' : Board V, mass G A' + mass G B' < mass G A + mass G B → μ V G A' B' < μ V G A B := by
    intro A' B' hlt
    let m1 := mass G A' + mass G B'
    let m2 := mass G A + mass G B
    have p1 : pairSum G B' + pairSum G A' ≤ m1 := by
      have ea := mass_eq_two_pairSum_add_odd G A'
      have eb := mass_eq_two_pairSum_add_odd G B'
      dsimp only [m1]; omega
    have hexp : (m1 + 1) * (m1 + 2) = m1 * (m1 + 1) + m1 + (m1 + 2) := by
      calc (m1 + 1) * (m1 + 2)
          = m1 * (m1 + 2) + 1 * (m1 + 2) := Nat.add_mul m1 1 (m1 + 2)
        _ = m1 * ((m1 + 1) + 1) + (m1 + 2) := by rw [Nat.one_mul]
        _ = (m1 * (m1 + 1) + m1 * 1) + (m1 + 2) := by rw [Nat.mul_add]
        _ = m1 * (m1 + 1) + m1 + (m1 + 2) := by rw [Nat.mul_one]
    have h12 : m1 + 1 ≤ m2 := by dsimp only [m1,m2]; omega
    have hmul : (m1 + 1) * (m1 + 2) ≤ m2 * (m2 + 1) := Nat.mul_le_mul h12 (by omega)
    dsimp only [μ]
    change m1 * (m1 + 1) + (pairSum G B' + pairSum G A') < m2 * (m2 + 1) + (pairSum G B + pairSum G A)
    omega
  have exact_m : mass G A + mass G B = 2 * piRooted G c r 1 := by
    apply Classical.byContradiction; intro ne
    obtain ⟨A',B',leA,leB,m'⟩ := trim_two (G:=G) A B big
    exact sat.1 (prism_mono leA leB (ih A' B' (by omega) (lex_lt A' B' (by omega))))
  have few : FewWin G c r A B := by
    intro A' B' big' lt'
    obtain ⟨A'',B'',leA,leB,m''⟩ := trim_two (G:=G) A' B' big'
    have pa : pairSum G A'' ≤ pairSum G A' := total_le_total fun v _ => Nat.div_le_div_right (leA v)
    have pb : pairSum G B'' ≤ pairSum G B' := total_le_total fun v _ => Nat.div_le_div_right (leB v)
    refine prism_mono leA leB (ih A'' B'' (by omega) ?_)
    dsimp only [μ]
    rw [m'',exact_m]
    omega
  refine h V G c r d k below A B exact_m few ?_ sat
  have gap := gap_pos (piRooted_spec G c r 1).1 sat.1 big
  by_cases small : pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ≤ 7
  · obtain ⟨a1,a2,a3,a4,_,_⟩ := core_of_defect c d k big sat.1 small
    have L := left_of_loss c d k below big sat.1 a1 a2 a3 a4
    rcases L.split with ⟨five,_,_⟩ | ⟨six,none,five⟩
    · exact (core6_shape1 c d k L five sat.1).elim
    · refine .inl (sixLoss_of_left c L six none five (fun x => ?_) sat.1)
      apply Classical.byContradiction; intro no
      exact six_needs_two_piles (x:=x) d k below L sat.1 six (fun v q => Classical.byContradiction fun ne => no ⟨v,q,ne⟩)
  · obtain ⟨co,n⟩ := loss_rich c d big (by omega) sat.1
    exact .inr ⟨gap,loss_slack c d k big (by omega) sat.1,by omega,co,n⟩

/-! ### Arithmetic helpers for single-site updates -/

theorem mass_inc (X : Board V) (u : V) :
    mass G (fun z => X z + if z = u then 1 else 0) = mass G X + 1 := by
  have h : (fun z => X z + if z = u then 1 else 0) = addBoard X (single u 1) := by
    funext z; simp only [addBoard,single]
  rw [h,mass_add,mass_single]

theorem mass_dec (X : Board V) {x : V} {k : Nat} (hx : k ≤ X x) :
    mass G (fun z => if z = x then X z - k else X z) + k = mass G X := by
  have h : X = addBoard (fun z => if z = x then X z - k else X z) (single x k) := by
    funext z; simp only [addBoard,single]
    by_cases e : z = x
    · subst e; rw [if_pos rfl,if_pos rfl]; omega
    · rw [if_neg e,if_neg e]; omega
  have m := congrArg (mass G) h
  rw [mass_add,mass_single] at m; omega

theorem pairSum_inc_even (X : Board V) {u : V} (hu : X u % 2 = 0) :
    pairSum G (fun z => X z + if z = u then 1 else 0) = pairSum G X := by
  refine total_congr fun z _ => ?_
  show (X z + if z = u then 1 else 0) / 2 = X z / 2
  by_cases e : z = u
  · subst e; rw [if_pos rfl]; omega
  · rw [if_neg e]; omega

theorem pairSum_dec2 (X : Board V) {x : V} (px : 2 ≤ X x) :
    pairSum G (fun z => if z = x then X z - 2 else X z) + 1 = pairSum G X := by
  have one : total G.verts (fun z => if z = x then 1 else 0) = 1 := mass_single G x 1
  have h : total G.verts (fun z => (if z = x then X z - 2 else X z) / 2 + if z = x then 1 else 0) =
      total G.verts (fun z => X z / 2) := total_congr fun z _ => by
    by_cases e : z = x
    · subst e; rw [if_pos rfl,if_pos rfl]; omega
    · rw [if_neg e,if_neg e]; omega
  rw [total_add,one] at h; exact h

theorem pairSum_dec1_even (X : Board V) {x : V} (px : 2 ≤ X x) (ex : X x % 2 = 0) :
    pairSum G (fun z => if z = x then X z - 1 else X z) + 1 = pairSum G X := by
  have one : total G.verts (fun z => if z = x then 1 else 0) = 1 := mass_single G x 1
  have h : total G.verts (fun z => (if z = x then X z - 1 else X z) / 2 + if z = x then 1 else 0) =
      total G.verts (fun z => X z / 2) := total_congr fun z _ => by
    by_cases e : z = x
    · subst e; rw [if_pos rfl,if_pos rfl]; omega
    · rw [if_neg e,if_neg e]; omega
  rw [total_add,one] at h; exact h

/-! ### Complete `FewWin` trade suite -/

/-- Trade a donor pair `x` for two donor pebbles on two distinct `B`-even sites `u, v ≠ x`. -/
theorem few_fill_BB {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x u v : V} (px : 2 ≤ B x) (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x) (hu : B u % 2 = 0) (hv : B v % 2 = 0) :
    Solves (Cart G K2Graph) (two A (fun z => (if z = x then B z - 2 else B z) + (if z = u then 1 else 0) + if z = v then 1 else 0)) (r,0) := by
  let B1 : Board V := fun z => if z = x then B z - 2 else B z
  let B2 : Board V := fun z => B1 z + if z = u then 1 else 0
  let B3 : Board V := fun z => B2 z + if z = v then 1 else 0
  have m1 : mass G B1 + 2 = mass G B := mass_dec (G:=G) B px
  have m2 : mass G B2 = mass G B1 + 1 := mass_inc (G:=G) B1 u
  have m3 : mass G B3 = mass G B2 + 1 := mass_inc (G:=G) B2 v
  have p1 : pairSum G B1 + 1 = pairSum G B := pairSum_dec2 (G:=G) B px
  have p2 : pairSum G B2 = pairSum G B1 := pairSum_inc_even (G:=G) B1 (u:=u) (by simp only [B1,if_neg ux]; exact hu)
  have p3 : pairSum G B3 = pairSum G B2 := pairSum_inc_even (G:=G) B2 (u:=v) (by simp only [B2,B1,if_neg vx,if_neg uv.symm]; omega)
  exact few A B3 (by omega) (by omega)

/-- Trade a donor pair `x` for one `A`-pebble on `A`-even `u` and one `B`-pebble on `B`-even `v ≠ x`.
    Allows `u = v` (filling a void `(0,0) → (1,1)`) and `u = x` (crossing a bare pair + `+1` on `B v`). -/
theorem few_fill_AB {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x u v : V} (px : 2 ≤ B x) (hu : A u % 2 = 0) (hv : B v % 2 = 0) (vx : v ≠ x) :
    Solves (Cart G K2Graph) (two (fun z => A z + if z = u then 1 else 0)
      (fun z => (if z = x then B z - 2 else B z) + if z = v then 1 else 0)) (r,0) := by
  let A1 : Board V := fun z => A z + if z = u then 1 else 0
  let B1 : Board V := fun z => if z = x then B z - 2 else B z
  let B2 : Board V := fun z => B1 z + if z = v then 1 else 0
  have mA : mass G A1 = mass G A + 1 := mass_inc (G:=G) A u
  have m1 : mass G B1 + 2 = mass G B := mass_dec (G:=G) B px
  have m2 : mass G B2 = mass G B1 + 1 := mass_inc (G:=G) B1 v
  have pA : pairSum G A1 = pairSum G A := pairSum_inc_even (G:=G) A hu
  have p1 : pairSum G B1 + 1 = pairSum G B := pairSum_dec2 (G:=G) B px
  have p2 : pairSum G B2 = pairSum G B1 := pairSum_inc_even (G:=G) B1 (u:=v) (by simp only [B1,if_neg vx]; exact hv)
  exact few A1 B2 (by omega) (by omega)

/-- Trade a root-layer pair `x` (`j > 0`) for two `A`-pebbles on `A`-even `u ≠ v` (`u, v ≠ x`). -/
theorem few_fill_A_AA {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x u v : V} (px : 2 ≤ A x) (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x) (hu : A u % 2 = 0) (hv : A v % 2 = 0) :
    Solves (Cart G K2Graph) (two (fun z => (if z = x then A z - 2 else A z) + (if z = u then 1 else 0) + if z = v then 1 else 0) B) (r,0) := by
  let A1 : Board V := fun z => if z = x then A z - 2 else A z
  let A2 : Board V := fun z => A1 z + if z = u then 1 else 0
  let A3 : Board V := fun z => A2 z + if z = v then 1 else 0
  have m1 : mass G A1 + 2 = mass G A := mass_dec (G:=G) A px
  have m2 : mass G A2 = mass G A1 + 1 := mass_inc (G:=G) A1 u
  have m3 : mass G A3 = mass G A2 + 1 := mass_inc (G:=G) A2 v
  have p1 : pairSum G A1 + 1 = pairSum G A := pairSum_dec2 (G:=G) A px
  have p2 : pairSum G A2 = pairSum G A1 := pairSum_inc_even (G:=G) A1 (u:=u) (by simp only [A1,if_neg ux]; exact hu)
  have p3 : pairSum G A3 = pairSum G A2 := pairSum_inc_even (G:=G) A2 (u:=v) (by simp only [A2,A1,if_neg vx,if_neg uv.symm]; omega)
  exact few A3 B (by omega) (by omega)

/-- Trade a root-layer pair `x` (`j > 0`) for two `B`-pebbles on `B`-even `u ≠ v`. -/
theorem few_fill_A_BB {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x u v : V} (px : 2 ≤ A x) (uv : u ≠ v) (hu : B u % 2 = 0) (hv : B v % 2 = 0) :
    Solves (Cart G K2Graph) (two (fun z => if z = x then A z - 2 else A z)
      (fun z => B z + (if z = u then 1 else 0) + if z = v then 1 else 0)) (r,0) := by
  let A1 : Board V := fun z => if z = x then A z - 2 else A z
  let B1 : Board V := fun z => B z + if z = u then 1 else 0
  let B2 : Board V := fun z => B1 z + if z = v then 1 else 0
  have mA : mass G A1 + 2 = mass G A := mass_dec (G:=G) A px
  have m1 : mass G B1 = mass G B + 1 := mass_inc (G:=G) B u
  have m2 : mass G B2 = mass G B1 + 1 := mass_inc (G:=G) B1 v
  have pA : pairSum G A1 + 1 = pairSum G A := pairSum_dec2 (G:=G) A px
  have p1 : pairSum G B1 = pairSum G B := pairSum_inc_even (G:=G) B hu
  have p2 : pairSum G B2 = pairSum G B1 := pairSum_inc_even (G:=G) B1 (u:=v) (by simp only [B1,if_neg uv.symm]; omega)
  exact few A1 B2 (by omega) (by omega)

/-- Trade a root-layer pair `x` (`j > 0`) for one `A`-pebble on `A`-even `u ≠ x` and one `B`-pebble on `B`-even `v`. -/
theorem few_fill_A_AB {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x u v : V} (px : 2 ≤ A x) (ux : u ≠ x) (hu : A u % 2 = 0) (hv : B v % 2 = 0) :
    Solves (Cart G K2Graph) (two (fun z => (if z = x then A z - 2 else A z) + if z = u then 1 else 0)
      (fun z => B z + if z = v then 1 else 0)) (r,0) := by
  let A1 : Board V := fun z => if z = x then A z - 2 else A z
  let A2 : Board V := fun z => A1 z + if z = u then 1 else 0
  let B1 : Board V := fun z => B z + if z = v then 1 else 0
  have m1 : mass G A1 + 2 = mass G A := mass_dec (G:=G) A px
  have m2 : mass G A2 = mass G A1 + 1 := mass_inc (G:=G) A1 u
  have mB : mass G B1 = mass G B + 1 := mass_inc (G:=G) B v
  have p1 : pairSum G A1 + 1 = pairSum G A := pairSum_dec2 (G:=G) A px
  have p2 : pairSum G A2 = pairSum G A1 := pairSum_inc_even (G:=G) A1 (u:=u) (by simp only [A1,if_neg ux]; exact hu)
  have pB : pairSum G B1 = pairSum G B := pairSum_inc_even (G:=G) B hv
  exact few A2 B1 (by omega) (by omega)

/-- Trade 1 pebble from an even donor pile `B x ≥ 2` to any `A`-even site `u` (including `u = x`). -/
theorem few_even_B_to_A {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x u : V} (px : 2 ≤ B x) (ex : B x % 2 = 0) (hu : A u % 2 = 0) :
    Solves (Cart G K2Graph) (two (fun z => A z + if z = u then 1 else 0) (fun z => if z = x then B z - 1 else B z)) (r,0) := by
  let A1 : Board V := fun z => A z + if z = u then 1 else 0
  let B1 : Board V := fun z => if z = x then B z - 1 else B z
  have mA : mass G A1 = mass G A + 1 := mass_inc (G:=G) A u
  have mB : mass G B1 + 1 = mass G B := mass_dec (G:=G) B (k:=1) (by omega : 1 ≤ B x)
  have pA : pairSum G A1 = pairSum G A := pairSum_inc_even (G:=G) A hu
  have pB : pairSum G B1 + 1 = pairSum G B := pairSum_dec1_even (G:=G) B px ex
  exact few A1 B1 (by omega) (by omega)

/-- Trade 1 pebble from an even donor pile `B x ≥ 2` to any `B`-even site `v ≠ x` (including `v = r`). -/
theorem few_even_B_to_B {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x v : V} (px : 2 ≤ B x) (ex : B x % 2 = 0) (vx : v ≠ x) (hv : B v % 2 = 0) :
    Solves (Cart G K2Graph) (two A (fun z => (if z = x then B z - 1 else B z) + if z = v then 1 else 0)) (r,0) := by
  let B1 : Board V := fun z => if z = x then B z - 1 else B z
  let B2 : Board V := fun z => B1 z + if z = v then 1 else 0
  have m1 : mass G B1 + 1 = mass G B := mass_dec (G:=G) B (k:=1) (by omega : 1 ≤ B x)
  have m2 : mass G B2 = mass G B1 + 1 := mass_inc (G:=G) B1 v
  have p1 : pairSum G B1 + 1 = pairSum G B := pairSum_dec1_even (G:=G) B px ex
  have p2 : pairSum G B2 = pairSum G B1 := pairSum_inc_even (G:=G) B1 (u:=v) (by simp only [B1,if_neg vx]; exact hv)
  exact few A B2 (by omega) (by omega)

/-- Trade 1 pebble from an even root pile `A x ≥ 2` to any `A`-even site `u ≠ x`. -/
theorem few_even_A_to_A {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x u : V} (px : 2 ≤ A x) (ex : A x % 2 = 0) (ux : u ≠ x) (hu : A u % 2 = 0) :
    Solves (Cart G K2Graph) (two (fun z => (if z = x then A z - 1 else A z) + if z = u then 1 else 0) B) (r,0) := by
  let A1 : Board V := fun z => if z = x then A z - 1 else A z
  let A2 : Board V := fun z => A1 z + if z = u then 1 else 0
  have m1 : mass G A1 + 1 = mass G A := mass_dec (G:=G) A (k:=1) (by omega : 1 ≤ A x)
  have m2 : mass G A2 = mass G A1 + 1 := mass_inc (G:=G) A1 u
  have p1 : pairSum G A1 + 1 = pairSum G A := pairSum_dec1_even (G:=G) A px ex
  have p2 : pairSum G A2 = pairSum G A1 := pairSum_inc_even (G:=G) A1 (u:=u) (by simp only [A1,if_neg ux]; exact hu)
  exact few A2 B (by omega) (by omega)

/-- Trade 1 pebble from an even root pile `A x ≥ 2` to any `B`-even site `v` (including `v = x` and `v = r`). -/
theorem few_even_A_to_B {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x v : V} (px : 2 ≤ A x) (ex : A x % 2 = 0) (hv : B v % 2 = 0) :
    Solves (Cart G K2Graph) (two (fun z => if z = x then A z - 1 else A z) (fun z => B z + if z = v then 1 else 0)) (r,0) := by
  let A1 : Board V := fun z => if z = x then A z - 1 else A z
  let B1 : Board V := fun z => B z + if z = v then 1 else 0
  have mA : mass G A1 + 1 = mass G A := mass_dec (G:=G) A (k:=1) (by omega : 1 ≤ A x)
  have mB : mass G B1 = mass G B + 1 := mass_inc (G:=G) B v
  have pA : pairSum G A1 + 1 = pairSum G A := pairSum_dec1_even (G:=G) A px ex
  have pB : pairSum G B1 = pairSum G B := pairSum_inc_even (G:=G) B hv
  exact few A1 B1 (by omega) (by omega)

/-- If a donor pair `x` touches a `B`-even site `y`, then adding 1 pebble to ANY `A`-even site `u`
    (or ANY `B`-even site `v ∉ {x, y}`) makes `(A, B)` win! -/
theorem few_plus_one_of_hop_B {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x y : V} (px : 2 ≤ B x) (xy : G.adj x y) (ey : B y % 2 = 0) :
    (∀ u, A u % 2 = 0 → Solves (Cart G K2Graph) (two (fun z => A z + if z = u then 1 else 0) B) (r,0)) ∧
    (∀ v, v ≠ x → v ≠ y → B v % 2 = 0 → Solves (Cart G K2Graph) (two A (fun z => B z + if z = v then 1 else 0)) (r,0)) := by
  have ne : x ≠ y := adj_ne xy
  refine ⟨fun u hu => hop1 xy px (prism_mono (fun _ => Nat.le_refl _) (fun z => ?_) (few_fill_AB big few px hu ey ne.symm)),
    fun v vx vy hv => hop1 xy (by simp only [if_neg vx.symm]; omega) (prism_mono (fun _ => Nat.le_refl _) (fun z => ?_)
      (few_fill_BB big few px vy.symm ne.symm vx ey hv))⟩
  · by_cases zx : z = x
    · subst zx; simp only [hop,if_true,if_neg ne]; omega
    · by_cases zy : z = y
      · subst zy; simp only [hop,if_neg zx,if_true]; omega
      · simp only [hop,if_neg zx,if_neg zy]; omega
  · by_cases zx : z = x
    · subst zx; simp only [hop,if_true,if_neg ne,if_neg vx.symm]; omega
    · by_cases zy : z = y
      · subst zy; simp only [hop,if_neg zx,if_true,if_neg vy.symm]; omega
      · simp only [hop,if_neg zx,if_neg zy]; omega

/-- If `x` is a bare (or `A`-even) donor pair, then adding 1 pebble to ANY `A`-even `u ≠ x`
    (or ANY `B`-even `v ≠ x`) makes `(A, B)` win! -/
theorem few_plus_one_of_bare_B {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x : V} (px : 2 ≤ B x) (ex : A x % 2 = 0) :
    (∀ u, u ≠ x → A u % 2 = 0 → Solves (Cart G K2Graph) (two (fun z => A z + if z = u then 1 else 0) B) (r,0)) ∧
    (∀ v, v ≠ x → B v % 2 = 0 → Solves (Cart G K2Graph) (two A (fun z => B z + if z = v then 1 else 0)) (r,0)) := by
  refine ⟨fun u ux hu => lift1 (v:=x) px (prism_mono (fun z => ?_) (fun z => ?_) (few_fill big few px ux.symm ex hu)),
    fun v vx hv => lift1 (v:=x) (by simp only [if_neg vx.symm]; omega) (prism_mono (fun z => ?_) (fun z => ?_)
      (few_fill_AB big few px ex hv vx))⟩
  · by_cases zx : z = x
    · subst zx; simp only [addBoard,single,if_true,if_neg ux.symm]; omega
    · simp only [addBoard,single,if_neg zx]; omega
  · simp only [less]; exact Nat.le_refl _
  · simp only [addBoard,single]; exact Nat.le_refl _
  · by_cases zx : z = x
    · subst zx; simp only [less,if_true,if_neg vx.symm]; omega
    · simp only [less,if_neg zx]; omega

/-- If a losing `FewWin` board has ANY slack pebble (`2p + 1 ≤ mass A + mass B`), then BOTH layers are
    `FillFree` with no even piles and no bare/cross-even pairs. -/
theorem few_no_fill_if_slack {c : Connected G} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (slack : 2 * piRooted G c r 1 + 1 ≤ mass G A + mass G B) (few : FewWin G c r A B) :
    (∀ x, 2 ≤ B x → B x % 2 = 1) ∧ (∀ x, 2 ≤ A x → A x % 2 = 1) ∧
    (∀ x, 2 ≤ B x → A x % 2 = 1) ∧ (∀ x, 2 ≤ A x → B x % 2 = 1) ∧
    (∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1) ∧ (∀ x y, 2 ≤ A x → G.adj x y → A y % 2 = 1) := by
  refine ⟨fun x px => Classical.byContradiction fun o => bad ?_,
    fun x px => Classical.byContradiction fun o => bad ?_,
    fun x px => Classical.byContradiction fun o => bad ?_,
    fun x px => Classical.byContradiction fun o => bad ?_,
    fun x y px xy => Classical.byContradiction fun o => bad ?_,
    fun x y px xy => Classical.byContradiction fun o => bad ?_⟩
  · let B1 : Board V := fun z => if z = x then B z - 1 else B z
    have mB : mass G B1 + 1 = mass G B := mass_dec (G:=G) B (x:=x) (k:=1) (by omega)
    have pB : pairSum G B1 + 1 = pairSum G B := pairSum_dec1_even (G:=G) B px (by omega)
    exact prism_mono (fun _ => Nat.le_refl _) (fun z => by dsimp only [B1]; split <;> omega) (few A B1 (by omega) (by omega))
  · let A1 : Board V := fun z => if z = x then A z - 1 else A z
    have mA : mass G A1 + 1 = mass G A := mass_dec (G:=G) A (x:=x) (k:=1) (by omega)
    have pA : pairSum G A1 + 1 = pairSum G A := pairSum_dec1_even (G:=G) A px (by omega)
    exact prism_mono (fun z => by dsimp only [A1]; split <;> omega) (fun _ => Nat.le_refl _) (few A1 B (by omega) (by omega))
  · let A1 : Board V := fun z => A z + if z = x then 1 else 0
    let B1 : Board V := fun z => if z = x then B z - 2 else B z
    have mA : mass G A1 = mass G A + 1 := mass_inc (G:=G) A x
    have mB : mass G B1 + 2 = mass G B := mass_dec (G:=G) B px
    have pA : pairSum G A1 = pairSum G A := pairSum_inc_even (G:=G) A (by omega)
    have pB : pairSum G B1 + 1 = pairSum G B := pairSum_dec2 (G:=G) B px
    exact lift1 px (prism_mono (fun z => by simp only [A1,addBoard,single]; exact Nat.le_refl _)
      (fun z => by simp only [B1,less]; exact Nat.le_refl _) (few A1 B1 (by omega) (by omega)))
  · let A1 : Board V := fun z => if z = x then A z - 2 else A z
    let B1 : Board V := fun z => B z + if z = x then 1 else 0
    have mA : mass G A1 + 2 = mass G A := mass_dec (G:=G) A px
    have mB : mass G B1 = mass G B + 1 := mass_inc (G:=G) B x
    have pA : pairSum G A1 + 1 = pairSum G A := pairSum_dec2 (G:=G) A px
    have pB : pairSum G B1 = pairSum G B := pairSum_inc_even (G:=G) B (by omega)
    exact lift0 px (prism_mono (fun z => by simp only [A1,less]; exact Nat.le_refl _)
      (fun z => by simp only [B1,addBoard,single]; exact Nat.le_refl _) (few A1 B1 (by omega) (by omega)))
  · have ne := adj_ne xy
    let B1 : Board V := fun z => if z = x then B z - 2 else B z
    let B2 : Board V := fun z => B1 z + if z = y then 1 else 0
    have m1 : mass G B1 + 2 = mass G B := mass_dec (G:=G) B px
    have m2 : mass G B2 = mass G B1 + 1 := mass_inc (G:=G) B1 y
    have p1 : pairSum G B1 + 1 = pairSum G B := pairSum_dec2 (G:=G) B px
    have p2 : pairSum G B2 = pairSum G B1 := pairSum_inc_even (G:=G) B1 (u:=y) (by simp only [B1,if_neg ne.symm]; omega)
    refine hop1 xy px (prism_mono (fun _ => Nat.le_refl _) (fun z => ?_) (few A B2 (by omega) (by omega)))
    by_cases zx : z = x
    · subst zx; simp only [hop,B2,B1,if_true,if_neg ne]; omega
    · by_cases zy : z = y
      · subst zy; simp only [hop,B2,B1,if_neg zx,if_true]; omega
      · simp only [hop,B2,B1,if_neg zx,if_neg zy]; omega
  · have ne := adj_ne xy
    let A1 : Board V := fun z => if z = x then A z - 2 else A z
    let A2 : Board V := fun z => A1 z + if z = y then 1 else 0
    have m1 : mass G A1 + 2 = mass G A := mass_dec (G:=G) A px
    have m2 : mass G A2 = mass G A1 + 1 := mass_inc (G:=G) A1 y
    have p1 : pairSum G A1 + 1 = pairSum G A := pairSum_dec2 (G:=G) A px
    have p2 : pairSum G A2 = pairSum G A1 := pairSum_inc_even (G:=G) A1 (u:=y) (by simp only [A1,if_neg ne.symm]; omega)
    refine hop0 xy px (prism_mono (fun z => ?_) (fun _ => Nat.le_refl _) (few A2 B (by omega) (by omega)))
    by_cases zx : z = x
    · subst zx; simp only [hop,A2,A1,if_true,if_neg ne]; omega
    · by_cases zy : z = y
      · subst zy; simp only [hop,A2,A1,if_neg zx,if_true]; omega
      · simp only [hop,A2,A1,if_neg zx,if_neg zy]; omega

/-! ## 2. Sharp two-layer gate law and universal asymmetric separation -/

open Classical in
/-- **Sharp gate law.** Directly from `two_layers` + `up`: `G.order + 6 ≤ p + |gates|`.
    Gives `≥ 6` gates at `p = n` (even when `s = 2`!) and `≥ 5` gates at `p = n + 1`. -/
theorem price_gates_sharp {p : Nat} (up : HasRootedUpper G r 1 p) (k : V → Nat) (kr : k r = 0) {x : V} (kx : k x = 1)
    (one : ∀ u v, G.adj u v → k u = 1 → k v = 1 ∨ k v = 2)
    (mid : ∀ u v, G.adj u v → k u = 2 ∨ k u = 3 → k v = 1 ∨ k v = 2 ∨ k v = 3 ∨ k v = 4) (cap : ∀ v, k v ≤ 4) :
    G.order + 6 ≤ p + sites G (fun v => k v = 2 ∨ k v = 4) := by
  apply Classical.byContradiction; intro few
  have rx : r ≠ x := fun e => by rw [e] at kr; omega
  let Y : V → Prop := fun v => v = r ∨ k v = 2 ∨ k v = 4
  have sY : sites G Y = 1 + sites G (fun v => k v = 2 ∨ k v = 4) := by
    rw [sites_drop (p := Y) (a := r) (Or.inl rfl)]
    congr 1
    exact Nat.le_antisymm (sites_mono fun v h => h.1.resolve_left h.2)
      (sites_mono fun v h => ⟨Or.inr h,fun e => by rw [e] at h; omega⟩)
  let L : Board V := fun v => (if Y v then 0 else 1) + if v = x then 6 else 0
  have oneL : ∀ l : List V, total l (fun _ => 1) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [total,List.length_cons] at *; omega
  have mL : mass G L + sites G Y = G.order + 6 := by
    have hsplit : total G.verts (fun v => if Y v then 0 else 1) + sites G Y = G.order := by
      unfold sites; rw [← total_add,show G.order = total G.verts (fun _ => 1) from (oneL G.verts).symm]
      refine total_congr fun v _ => ?_
      by_cases h : Y v <;> simp [h]
    unfold mass L
    rw [total_add,total_ite_eq G.nodup (G.complete x) 6]
    omega
  have win : Solves G L r := up L (by omega)
  refine two_layers k kr ?_ one mid cap (fun v h => ?_) ?_ win
  · simp only [L,Y,if_pos (Or.inl rfl),if_neg rx]; rfl
  · have vx : v ≠ x := fun e => by rw [e] at h; omega
    simp only [L,if_neg vx]; split <;> omega
  · have t3 : total G.verts (fun v => if v = x then 3 else 0) = 3 := total_ite_eq G.nodup (G.complete x) 3
    rw [← t3]
    refine total_le_total fun v _ => ?_
    by_cases e : v = x
    · subst e
      have nY : ¬ Y v := fun h => by rcases h with h | h; exact rx h.symm; omega
      simp only [L,gateWorth,kx,if_neg nY,if_true]; omega
    · simp only [L,if_neg e,Nat.add_zero]
      by_cases y : Y v
      · rw [if_pos y]; unfold gateWorth; split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · have a : k v ≠ 2 := fun h => y (.inr (.inl h))
        have b : k v ≠ 4 := fun h => y (.inr (.inr h))
        rw [if_neg y]; simp only [gateWorth,if_neg a,if_neg b]; split <;> (try split) <;> omega

open Classical in
/-- **Universal asymmetric two-layer separation.**
    `T0` (`T0 r`) is the zero-cost target set (e.g. `{r}` or `{r} ∪ unused_doors`).
    `S_K` is the component medium around `x` (can pass through internal free holes!), and `S_R ⊆ S_K` is the root-side
    medium (e.g. solid odd sites). Only sites outside `S_K ∪ T0` touching `K`, and sites outside `S_R ∪ T0 ∪ K` touching
    `T0 ∪ R`, enter the gate count. -/
theorem two_layer_gates {p : Nat} (up : HasRootedUpper G r 1 p)
    (T0 S_K S_R : V → Prop) (hTr : T0 r)
    (hdis : ∀ v, T0 v → ¬ S_K v) (hsub : ∀ v, S_R v → S_K v) {x : V} (hx : S_K x)
    (no_K_T0 : ∀ u v, S_K u → (u = x ∨ Way G S_K u x) → G.adj u v → ¬ T0 v)
    (no_K_R : ∀ u, S_K u → (u = x ∨ Way G S_K u x) → S_R u → ∀ t, T0 t → ¬ Way G S_R t u)
    (no_G1_T0R : ∀ z v, ¬ S_K z → ¬ T0 z →
      (∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) →
      (T0 v ∨ (S_R v ∧ ∃ t, T0 t ∧ Way G S_R t v)) → ¬ G.adj z v) :
    G.order + 6 ≤ p + sites G (fun z =>
      (¬ S_K z ∧ ¬ T0 z ∧ ∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) ∨
      (¬ S_R z ∧ ¬ T0 z ∧ ¬ (S_K z ∧ (z = x ∨ Way G S_K z x)) ∧
        ∃ v, (T0 v ∨ (S_R v ∧ ∃ t, T0 t ∧ Way G S_R t v)) ∧ G.adj z v)) := by
  let K : V → Prop := fun v => S_K v ∧ (v = x ∨ Way G S_K v x)
  let R : V → Prop := fun v => S_R v ∧ ∃ t, T0 t ∧ Way G S_R t v
  let G1 : V → Prop := fun z => ¬ S_K z ∧ ¬ T0 z ∧ ∃ u, K u ∧ G.adj u z
  let G2 : V → Prop := fun z => ¬ S_R z ∧ ¬ T0 z ∧ ¬ K z ∧ ¬ G1 z ∧ ∃ v, (T0 v ∨ R v) ∧ G.adj z v
  let k : V → Nat := fun v => if T0 v ∨ R v then 0 else if K v then 1 else if G1 v then 2 else if G2 v then 4 else 3
  have kr : k r = 0 := if_pos (.inl hTr)
  have kx : k x = 1 := by
    have n0 : ¬ (T0 x ∨ R x) := fun h => h.elim (fun q => hdis x q hx) fun ⟨sr,t,ht,w⟩ => no_K_R x hx (.inl rfl) sr t ht w
    simp only [k,if_neg n0,if_pos (show K x from ⟨hx,.inl rfl⟩)]
  have cap : ∀ v, k v ≤ 4 := fun v => by
    simp only [k]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have k_eq_0 : ∀ {v}, k v = 0 → T0 v ∨ R v := fun {v} h => by
    apply Classical.byContradiction; intro no
    simp only [k,if_neg no] at h
    split at h <;> (try split at h) <;> (try split at h) <;> omega
  have k_eq_1 : ∀ {v}, k v = 1 → K v := fun {v} h => by
    apply Classical.byContradiction; intro no
    simp only [k,if_neg no] at h
    split at h <;> (try split at h) <;> (try split at h) <;> omega
  have k_eq_2 : ∀ {v}, k v = 2 → G1 v := fun {v} h => by
    apply Classical.byContradiction; intro no
    simp only [k,if_neg no] at h
    split at h <;> (try split at h) <;> (try split at h) <;> omega
  have k_eq_4 : ∀ {v}, k v = 4 → G2 v := fun {v} h => by
    apply Classical.byContradiction; intro no
    simp only [k,if_neg no] at h
    split at h <;> (try split at h) <;> (try split at h) <;> omega
  have k_eq_3 : ∀ {v}, k v = 3 → ¬ T0 v ∧ ¬ R v ∧ ¬ K v ∧ ¬ G1 v ∧ ¬ G2 v := fun {v} h => by
    have a0 : ¬ (T0 v ∨ R v) := fun q => by simp only [k,if_pos q] at h; omega
    have a1 : ¬ K v := fun q => by simp only [k,if_neg a0,if_pos q] at h; omega
    have a2 : ¬ G1 v := fun q => by simp only [k,if_neg a0,if_neg a1,if_pos q] at h; omega
    have a4 : ¬ G2 v := fun q => by simp only [k,if_neg a0,if_neg a1,if_neg a2,if_pos q] at h; omega
    exact ⟨fun q => a0 (.inl q),fun q => a0 (.inr q),a1,a2,a4⟩
  have hG := price_gates_sharp up k kr kx (fun u v uv h => by
    have ku := k_eq_1 h
    have nv0 : ¬ T0 v := no_K_T0 u v ku.1 ku.2 uv
    have out : Way G S_K v x := ku.2.elim (fun q => .edge (q ▸ uv)) fun w => w.snoc ku.1 uv
    by_cases sv : S_K v
    · have kv : K v := ⟨sv,.inr out⟩
      have nRv : ¬ R v := fun ⟨sr,t,ht,w⟩ => no_K_R v sv (.inr out) sr t ht w
      exact .inl (by simp only [k,if_neg (fun q : T0 v ∨ R v => q.elim nv0 nRv),if_pos kv])
    · have nRv : ¬ R v := fun ⟨sr,_⟩ => sv (hsub v sr)
      have nKv : ¬ K v := fun q => sv q.1
      have g1v : G1 v := ⟨sv,nv0,u,ku,uv⟩
      exact .inr (by simp only [k,if_neg (fun q : T0 v ∨ R v => q.elim nv0 nRv),if_neg nKv,if_pos g1v])) (fun u v uv h => by
    have n0 : k v ≠ 0 := fun z => by
      have hv := k_eq_0 z
      rcases h with h2 | h3
      · have g1u := k_eq_2 h2
        obtain ⟨u',ku',uu'⟩ := g1u.2.2
        exact no_G1_T0R u v g1u.1 g1u.2.1 ⟨u',ku'.1,ku'.2,uu'⟩ hv uv
      · obtain ⟨a1,a2,a3,a4,a5⟩ := k_eq_3 h3
        by_cases sru : S_R u
        · apply a2; refine ⟨sru,?_⟩
          rcases hv with tv | ⟨srv,t,ht,w⟩
          · exact ⟨v,tv,.edge uv⟩
          · exact ⟨t,ht,.step uv srv w⟩
        · exact a5 ⟨sru,a1,a3,a4,v,hv,uv⟩
    have := cap v; omega) cap
  have hle : sites G (fun v => k v = 2 ∨ k v = 4) ≤ sites G (fun z =>
      (¬ S_K z ∧ ¬ T0 z ∧ ∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) ∨
      (¬ S_R z ∧ ¬ T0 z ∧ ¬ (S_K z ∧ (z = x ∨ Way G S_K z x)) ∧
        ∃ v, (T0 v ∨ (S_R v ∧ ∃ t, T0 t ∧ Way G S_R t v)) ∧ G.adj z v)) := sites_mono fun z h => by
    rcases h with h2 | h4
    · have g1 := k_eq_2 h2
      obtain ⟨u',ku',uu'⟩ := g1.2.2
      exact .inl ⟨g1.1,g1.2.1,u',ku'.1,ku'.2,uu'⟩
    · have g2 := k_eq_4 h4
      exact .inr ⟨g2.1,g2.2.1,g2.2.2.1,g2.2.2.2.2⟩
  omega

/-! ## 3. Free-hole-proof, odd-hub, stack-aware, and C-site gate eliminations -/

open Classical in
/-- `odd_walk` restricted to any subset `S` of odd donor sites (`P v → S v ∧ v ≠ x ∧ v ≠ q`). -/
theorem odd_walk_in (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {S : V → Prop}
    (hS : ∀ v, S v → B v % 2 = 1) {x q : V} (xq : x ≠ q) (px : 2 ≤ B x) (w : Way G S q x) :
    ∃ P : V → Prop, (∀ v, P v → S v ∧ v ≠ x ∧ v ≠ q) ∧
      ¬ Solves (Cart G K2Graph) (two A (fun v => if v = x then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v)) (r,0) := by
  obtain ⟨l,W⟩ := w.lane xq
  have xr : x ≠ r := fun h => by rw [h,br] at px; omega
  have ro : outOf G l r = 0 := Nat.eq_zero_of_not_pos fun h =>
    (W.on r h).elim (fun k => xr k.symm) fun k => by have := hS r k; omega
  obtain ⟨P,hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ v ≠ x ∧ v ≠ q ∧ 0 < outOf G l v := ⟨_,fun _ => Iff.rfl⟩
  refine ⟨P,fun v h => ⟨(W.on v ((hP v).1 h).2.2).resolve_left ((hP v).1 h).1,((hP v).1 h).1,((hP v).1 h).2.1⟩,fun win => bad ?_⟩
  obtain ⟨m0,m1,F⟩ := biFlow_iff.1 win
  have key : ∀ v, (if v = x then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v)
      + 2 * outOf G l v ≤ B v + into G l v := fun v => by
    have b := W.bal v
    have o := W.one v
    by_cases vx : v = x
    · subst vx; rw [if_pos rfl,if_neg xq] at b; rw [if_pos rfl]; omega
    · by_cases vq : v = q
      · subst vq; have z := W.stop; rw [if_pos rfl,if_neg vx] at b; rw [if_neg vx,if_pos rfl]; omega
      · rw [if_neg vq,if_neg vx] at b
        by_cases h : 0 < outOf G l v
        · have odd : B v % 2 = 1 := hS v ((W.on v h).resolve_left vx)
          rw [if_neg vx,if_neg vq,if_pos ((hP v).2 ⟨vx,vq,h⟩)]; omega
        · rw [if_neg vx,if_neg vq,if_neg (fun k => h ((hP v).1 k).2.2)]; omega
  refine biFlow_iff.2 ⟨m0,addArcs m1 l,F.adj0,fun a b h => ?_,F.stop0,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩
  · by_cases h1 : 0 < m1 a b
    · exact F.adj1 a b h1
    · exact W.adj a b (by simp only [addArcs] at h; omega)
  · have := F.stop1 b; have := le_out (G:=G) l r b; simp only [addArcs]; omega
  · have h := F.hit; have k := key r; rw [into_addArcs]; omega
  · have h := F.bal0 v vr; have k := key v; have o := W.one v; have b := W.bal v; rw [into_addArcs,outOf_addArcs]; omega
  · have h := F.bal1 v vr; have k := key v; rw [into_addArcs,outOf_addArcs]; omega

/-- **Free-hole-proof `no_root`.** No pair has an odd way (passing through arbitrary free holes!) to a solid neighbor of `r`. -/
theorem no_root_solid (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    (off : ∀ v, 2 ≤ B v → ¬ G.adj v r) {x z : V} (px : 2 ≤ B x) (zr : G.adj z r)
    (oz : B z % 2 = 1) (az : 1 ≤ A z) (w : x = z ∨ Way G (fun v => B v % 2 = 1) z x) : False := by
  rcases w with rfl | w
  · exact off x px zr
  · have nz : ¬ 2 ≤ B z := fun h => off z h zr
    have xz : x ≠ z := fun q => nz (q ▸ px)
    obtain ⟨_,_,lost⟩ := odd_walk bad br xz px w
    refine cross_loss lost zr (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm xz),if_pos rfl]; omega) (root_wins ?_)
    rw [if_pos rfl]; omega

/-- **No free hole links `K` to `R_sol`.** No pair has an odd way to any solid site with a solid odd way to `r`. -/
theorem no_K_inter_R_sol (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    (off : ∀ v, 2 ≤ B v → ¬ G.adj v r) {x y : V} (px : 2 ≤ B x) (oy : B y % 2 = 1) (ay : 1 ≤ A y)
    (wK : x = y ∨ Way G (fun v => B v % 2 = 1) y x)
    (wR : Way G (fun v => B v % 2 = 1 ∧ 1 ≤ A v) r y) : False := by
  cases wR.rev with
  | edge h => exact no_root_solid bad br off px (G.symm h) oy ay wK
  | @step _ z h sz w' =>
    have w'O : Way G (fun v => B v % 2 = 1) z y := w'.rev.mono fun _ s => s.1
    rcases wK with rfl | wK
    · exact no_root_solid bad br off px (G.symm h) sz.1 sz.2 (.inr w'O)
    · exact no_root_solid bad br off px (G.symm h) sz.1 sz.2 (.inr ((wK.append oy w'O).mono fun _ q => q.elim id id))

open Classical in
/-- **Free-hole-proof `centre_root` for even centres AND odd hubs.** -/
theorem centre_root_solid (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    (off : ∀ v, 2 ≤ B v → ¬ G.adj v r) {e y : V} {T : V → Prop}
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ y)
    (four : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (ey : G.adj e y) (oy : B y % 2 = 1) (ay : 1 ≤ A y)
    (ne_e : ∀ v, B v % 2 = 1 → 1 ≤ A v → Way G (fun u => B u % 2 = 1 ∧ 1 ≤ A u) r v → v ≠ e)
    (w : Way G (fun u => B u % 2 = 1 ∧ 1 ≤ A u) r y) : False := by
  have noPair : ∀ v, B v % 2 = 1 → 1 ≤ A v → Way G (fun u => B u % 2 = 1 ∧ 1 ≤ A u) r v → B v = 1 := fun v o a q =>
    Classical.byContradiction fun h => no_K_inter_R_sol bad br off (by omega) o a (.inl rfl) q
  have c := cross_loss bad ey hT four
  have yr : y ≠ r := fun q => by rw [q,br] at oy; omega
  have free : ∀ v, B v % 2 = 1 → 1 ≤ A v → Way G (fun u => B u % 2 = 1 ∧ 1 ≤ A u) r v → ¬ (v = e ∨ T v) := fun v o a q h =>
    h.elim (ne_e v o a q) fun t => by have := noPair v o a q; have := (hT v t).1; omega
  obtain ⟨_,_,_,lost⟩ := walk_loss c yr (by rw [if_neg (free y oy ay w),if_pos rfl]; omega)
    (S:=fun v => (B v % 2 = 1 ∧ 1 ≤ A v) ∧ Way G (fun u => B u % 2 = 1 ∧ 1 ≤ A u) r v)
    (fun v h => by rw [if_neg (free v h.1.1 h.1.2 h.2)]; omega) (way_self w)
  exact lost (root_wins (by rw [if_pos rfl]; omega))

open Classical in
/-- **Odd-hub and stack-aware `unit_to_door`.**
    Works for BOTH even centres AND odd hubs `f` (the walk avoids `f`), passes through arbitrary free holes,
    and keeps a stack's remaining weight `A x + (B x - 2) / 2` when `4 ≤ B x`. -/
theorem unit_to_hub_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {f g z x : V} {F : V → Prop}
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r)
    (zg : G.adj z g) (hA : 1 ≤ A z) (oz : B z % 2 = 1) (zf : z ≠ f) (xz : x ≠ z)
    (px : 2 ≤ B x) (xf : x ≠ f)
    (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ f) z x)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ z ∧ (t = x → 4 ≤ B x))
    (four : 4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0)) : False := by
  obtain ⟨P,hP,lost⟩ := odd_walk_in bad br (fun _ h => h.1) xz px w
  have rz : r ≠ z := fun q => by rw [← q,br] at oz; omega
  have rx : r ≠ x := fun q => by rw [← q,br] at px; omega
  have c := cross_loss lost zg (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm xz),if_pos rfl]; omega)
  let A1 : Board V := fun v => (if v = z then 0 else A v) + if v = g then 1 else 0
  let B1 : Board V := fun v => if v = z then 0 else if v = x then B v - 2 else if P v then B v - 1 else B v
  have c' : ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) := fun w => c (prism_mono
    (fun v => by dsimp only [A1]; by_cases vz : v = z <;> simp [vz])
    (fun v => by dsimp only [B1]; by_cases vz : v = z <;> simp [vz]) w)
  have law : 2 * A1 f + B1 f + 4 * min 1 (A1 g) + nearby G A1 B1 f g ≤ 7 :=
    load_law c' (by simp [B1,rz,rx,br]) fr fg gr
  have nf : ¬ P f := fun h => (hP f h).1.2 rfl
  have fg' : f ≠ g := adj_ne fg
  have hAf : A1 f = A f := by simp only [A1,if_neg zf.symm,if_neg fg',Nat.add_zero]
  have hAg : 1 ≤ A1 g := by simp only [A1,if_true]; omega
  have hmin : min 1 (A1 g) = 1 := Nat.min_eq_left hAg
  have hBf : B1 f = B f := by simp only [B1,if_neg zf.symm,if_neg xf.symm,if_neg nf]
  have sum : total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0) ≤
      nearby G A1 B1 f g := total_le_total fun t _ => by
    by_cases h : F t
    · have y := hF t h
      have hAt : A1 t = A t := by simp only [A1,if_neg y.2.2.2.1,if_neg y.2.2.1,Nat.add_zero]
      rw [if_pos h]
      by_cases tx : t = x
      · subst tx
        have b4 := y.2.2.2.2 rfl
        have hBt : B1 t = B t - 2 := by simp only [B1,if_neg y.2.2.2.1,if_true]
        rw [if_pos rfl,hAt,hBt,if_pos (show 2 ≤ B t - 2 ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩)]; omega
      · rw [if_neg tx,hAt]
        by_cases p : P t
        · have ot := (hP t p).1.1
          have hBt : B1 t = B t - 1 := by simp only [B1,if_neg y.2.2.2.1,if_neg tx,if_pos p]
          rw [hBt,if_pos (show 2 ≤ B t - 1 ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩)]; omega
        · have hBt : B1 t = B t := by simp only [B1,if_neg y.2.2.2.1,if_neg tx,if_neg p]
          rw [hBt,if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ g from ⟨y.1,y.2.1,y.2.2.1⟩)]; omega
    · rw [if_neg h]; exact Nat.zero_le _
  rw [hAf,hBf,hmin] at law
  omega

open Classical in
/-- **No pair reaches a solid neighbor of any half-door (`load ≥ 2`) or C-site door (`1 ≤ A g`).** -/
theorem unit_to_half_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {g z x : V} {F : V → Prop}
    (gr : G.adj g r) (zg : G.adj z g) (hA : 1 ≤ A z) (oz : B z % 2 = 1) (xz : x ≠ z)
    (px : 2 ≤ B x) (xg : x ≠ g)
    (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ g) z x)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t g ∧ t ≠ r ∧ t ≠ z ∧ (t = x → 4 ≤ B x))
    (load2 : 2 ≤ 2 * A g + B g + total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0)) : False := by
  obtain ⟨P,hP,lost⟩ := odd_walk_in bad br (fun _ h => h.1) xz px w
  have rz : r ≠ z := fun q => by rw [← q,br] at oz; omega
  have rx : r ≠ x := fun q => by rw [← q,br] at px; omega
  have zg' : z ≠ g := adj_ne zg
  have ng : ¬ P g := fun h => (hP g h).1.2 rfl
  have c := cross_loss lost zg (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm xz),if_pos rfl]; omega)
  let A1 : Board V := fun v => (if v = z then 0 else A v) + if v = g then 1 else 0
  let B1 : Board V := fun v => if v = z then 0 else if v = x then B v - 2 else if P v then B v - 1 else B v
  have c' : ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) := fun w => c (prism_mono
    (fun v => by dsimp only [A1]; by_cases vz : v = z <;> simp [vz])
    (fun v => by dsimp only [B1]; by_cases vz : v = z <;> simp [vz]) w)
  have law : 2 * A1 g + B1 g + nearby G A1 B1 g r ≤ 3 := door_law c' (by simp [B1,rz,rx,br]) gr
  have hAg : A1 g = A g + 1 := by simp only [A1,if_neg zg'.symm,if_true]
  have hBg : B1 g = B g := by simp only [B1,if_neg zg'.symm,if_neg xg.symm,if_neg ng]
  have sum : total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0) ≤
      nearby G A1 B1 g r := total_le_total fun t _ => by
    by_cases h : F t
    · have y := hF t h
      have tg : t ≠ g := adj_ne y.2.1
      have hAt : A1 t = A t := by simp only [A1,if_neg y.2.2.2.1,if_neg tg,Nat.add_zero]
      rw [if_pos h]
      by_cases tx : t = x
      · subst tx
        have b4 := y.2.2.2.2 rfl
        have hBt : B1 t = B t - 2 := by simp only [B1,if_neg y.2.2.2.1,if_true]
        rw [if_pos rfl,hAt,hBt,if_pos (show 2 ≤ B t - 2 ∧ G.adj t g ∧ t ≠ r from ⟨by omega,y.2.1,y.2.2.1⟩)]; omega
      · rw [if_neg tx,hAt]
        by_cases p : P t
        · have ot := (hP t p).1.1
          have hBt : B1 t = B t - 1 := by simp only [B1,if_neg y.2.2.2.1,if_neg tx,if_pos p]
          rw [hBt,if_pos (show 2 ≤ B t - 1 ∧ G.adj t g ∧ t ≠ r from ⟨by omega,y.2.1,y.2.2.1⟩)]; omega
        · have hBt : B1 t = B t := by simp only [B1,if_neg y.2.2.2.1,if_neg tx,if_neg p]
          rw [hBt,if_pos (show 2 ≤ B t ∧ G.adj t g ∧ t ≠ r from ⟨y.1,y.2.1,y.2.2.1⟩)]; omega
    · rw [if_neg h]; exact Nat.zero_le _
  rw [hAg,hBg] at law
  omega

/-- **A C-site door (`1 ≤ A g, g ∼ r`) blocks every pair from reaching its solid neighbors, with zero weight needed at any centre.** -/
theorem unit_to_csite_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {g z x : V} (gr : G.adj g r) (hg : 1 ≤ A g) (zg : G.adj z g) (hA : 1 ≤ A z) (oz : B z % 2 = 1)
    (xz : x ≠ z) (px : 2 ≤ B x) (xg : x ≠ g) (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ g) z x) : False :=
  unit_to_half_door bad br (F:=fun _ => False) gr zg hA oz xz px xg w (fun _ h => h.elim) (by omega)

open Classical in
/-- **Unified `centre_root` + `shared_door` + non-adjacent doors.**
    A weight-≥4 group `(e, T)` has no solid way (even length 1!) to the door `g` of a disjoint weight-≥4 group `(f, F)`. -/
theorem centre_to_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e f g y : V} {T F : V → Prop}
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r) (ef : e ≠ f) (eg : e ≠ g)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ y ∧ t ≠ f ∧ t ≠ g ∧ ¬ F t)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ e)
    (four_e : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (four_f : 4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + B t / 2 else 0))
    (ey : G.adj e y)
    (way : y = g ∨ (y ≠ g ∧ 1 ≤ A y ∧ y ≠ f ∧ ¬ F y ∧
      Way G (fun v => 1 ≤ A v ∧ v ≠ e ∧ ¬ T v ∧ v ≠ f ∧ ¬ F v ∧ v ≠ g) g y)) : False := by
  have c := cross_loss bad ey (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four_e
  have nf : ¬ (f = e ∨ T f) := fun h => h.elim (fun q => ef q.symm) fun h => (hT f h).2.2.2.1 rfl
  have fg' : f ≠ g := adj_ne fg
  rcases way with rfl | ⟨yg,ay,yf,nFy,w⟩
  · let A1 : Board V := fun v => (if v = e ∨ T v then 0 else A v) + if v = y then 1 else 0
    let B1 : Board V := fun v => if v = e ∨ T v then 0 else B v
    have law : 2 * A1 f + B1 f + 4 * min 1 (A1 y) + nearby G A1 B1 f y ≤ 7 := load_law c (by simp [br]) fr fg gr
    have hAf : A1 f = A f := by simp only [A1,if_neg nf,if_neg fg',Nat.add_zero]
    have hBf : B1 f = B f := by simp only [B1,if_neg nf]
    have hAy : 1 ≤ A1 y := by simp only [A1,if_true]; omega
    have hmin : min 1 (A1 y) = 1 := Nat.min_eq_left hAy
    have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A1 B1 f y :=
      total_le_total fun t _ => by
        by_cases h : F t
        · have z := hF t h
          have nt : ¬ (t = e ∨ T t) := fun q => q.elim z.2.2.2 fun q => (hT t q).2.2.2.2.2 h
          have hAt : A1 t = A t := by simp only [A1,if_neg nt,if_neg z.2.2.1,Nat.add_zero]
          have hBt : B1 t = B t := by simp only [B1,if_neg nt]
          rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ y from ⟨z.1,z.2.1,z.2.2.1⟩)]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    rw [hAf,hBf,hmin] at law
    omega
  · have ye : y ≠ e := (adj_ne ey).symm
    have nTy : ¬ T y := fun h => (hT y h).2.2.1 rfl
    obtain ⟨P,hP,_,lost⟩ := walk_loss c yg (by rw [if_neg (fun q => q.elim ye nTy),if_pos rfl]; omega)
      (S:=fun v => 1 ≤ A v ∧ v ≠ e ∧ ¬ T v ∧ v ≠ f ∧ ¬ F v ∧ v ≠ g)
      (fun v h => by rw [if_neg (fun q => q.elim h.2.1 h.2.2.1)]; omega) w
    let A2 : Board V := fun v => (if P v then 0 else (if v = e ∨ T v then 0 else A v) + if v = y then 1 else 0) + if v = g then 1 else 0
    let B2 : Board V := fun v => if v = e ∨ T v then 0 else B v
    have law : 2 * A2 f + B2 f + 4 * min 1 (A2 g) + nearby G A2 B2 f g ≤ 7 := load_law lost (by simp [br]) fr fg gr
    have nPf : ¬ P f := fun h => (hP f h).elim yf.symm fun s => s.2.2.2.1 rfl
    have hAf : A2 f = A f := by simp only [A2,if_neg nPf,if_neg nf,if_neg yf.symm,if_neg fg',Nat.add_zero]
    have hBf : B2 f = B f := by simp only [B2,if_neg nf]
    have hAg : 1 ≤ A2 g := by simp only [A2,if_true]; omega
    have hmin : min 1 (A2 g) = 1 := Nat.min_eq_left hAg
    have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A2 B2 f g :=
      total_le_total fun t _ => by
        by_cases h : F t
        · have z := hF t h
          have nt : ¬ (t = e ∨ T t) := fun q => q.elim z.2.2.2 fun q => (hT t q).2.2.2.2.2 h
          have ty : t ≠ y := fun q => nFy (q ▸ h)
          have nPt : ¬ P t := fun q => (hP t q).elim ty fun s => s.2.2.2.2.1 h
          have hAt : A2 t = A t := by simp only [A2,if_neg nPt,if_neg nt,if_neg ty,if_neg z.2.2.1,Nat.add_zero]
          have hBt : B2 t = B t := by simp only [B2,if_neg nt]
          rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ g from ⟨z.1,z.2.1,z.2.2.1⟩)]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    rw [hAf,hBf,hmin] at law
    omega

open Classical in
/-- A weight-≥4 group `(e, T)` has no solid way to any half-door `g` (`load ≥ 2`) or C-site door (`1 ≤ A g`). -/
theorem centre_to_half_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e g y : V} {T F : V → Prop}
    (gr : G.adj g r) (eg : e ≠ g)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ y ∧ t ≠ g ∧ ¬ F t)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t g ∧ t ≠ r ∧ t ≠ e)
    (four_e : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (load2 : 2 ≤ 2 * A g + B g + total G.verts (fun t => if F t then A t + B t / 2 else 0))
    (ey : G.adj e y)
    (way : y = g ∨ (y ≠ g ∧ 1 ≤ A y ∧ ¬ F y ∧
      Way G (fun v => 1 ≤ A v ∧ v ≠ e ∧ ¬ T v ∧ ¬ F v ∧ v ≠ g) g y)) : False := by
  have c := cross_loss bad ey (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four_e
  have ng : ¬ (g = e ∨ T g) := fun h => h.elim (fun q => eg q.symm) fun h => (hT g h).2.2.2.1 rfl
  rcases way with rfl | ⟨yg,ay,nFy,w⟩
  · let A1 : Board V := fun v => (if v = e ∨ T v then 0 else A v) + if v = y then 1 else 0
    let B1 : Board V := fun v => if v = e ∨ T v then 0 else B v
    have law : 2 * A1 y + B1 y + nearby G A1 B1 y r ≤ 3 := door_law c (by simp [br]) gr
    have hAy : A1 y = A y + 1 := by simp only [A1,if_neg ng,if_true]
    have hBy : B1 y = B y := by simp only [B1,if_neg ng]
    have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A1 B1 y r :=
      total_le_total fun t _ => by
        by_cases h : F t
        · have z := hF t h
          have nt : ¬ (t = e ∨ T t) := fun q => q.elim z.2.2.2 fun q => (hT t q).2.2.2.2 h
          have ty : t ≠ y := adj_ne z.2.1
          have hAt : A1 t = A t := by simp only [A1,if_neg nt,if_neg ty,Nat.add_zero]
          have hBt : B1 t = B t := by simp only [B1,if_neg nt]
          rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B t ∧ G.adj t y ∧ t ≠ r from ⟨z.1,z.2.1,z.2.2.1⟩)]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    rw [hAy,hBy] at law
    omega
  · have ye : y ≠ e := (adj_ne ey).symm
    have nTy : ¬ T y := fun h => (hT y h).2.2.1 rfl
    obtain ⟨P,hP,nPg,lost⟩ := walk_loss c yg (by rw [if_neg (fun q => q.elim ye nTy),if_pos rfl]; omega)
      (S:=fun v => 1 ≤ A v ∧ v ≠ e ∧ ¬ T v ∧ ¬ F v ∧ v ≠ g)
      (fun v h => by rw [if_neg (fun q => q.elim h.2.1 h.2.2.1)]; omega) w
    let A2 : Board V := fun v => (if P v then 0 else (if v = e ∨ T v then 0 else A v) + if v = y then 1 else 0) + if v = g then 1 else 0
    let B2 : Board V := fun v => if v = e ∨ T v then 0 else B v
    have law : 2 * A2 g + B2 g + nearby G A2 B2 g r ≤ 3 := door_law lost (by simp [br]) gr
    have hAg : A2 g = A g + 1 := by simp only [A2,if_neg nPg,if_neg ng,if_neg yg.symm,if_true,Nat.add_zero]
    have hBg : B2 g = B g := by simp only [B2,if_neg ng]
    have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A2 B2 g r :=
      total_le_total fun t _ => by
        by_cases h : F t
        · have z := hF t h
          have nt : ¬ (t = e ∨ T t) := fun q => q.elim z.2.2.2 fun q => (hT t q).2.2.2.2 h
          have tg : t ≠ g := adj_ne z.2.1
          have ty : t ≠ y := fun q => nFy (q ▸ h)
          have nPt : ¬ P t := fun q => (hP t q).elim ty fun s => s.2.2.2.1 h
          have hAt : A2 t = A t := by simp only [A2,if_neg nPt,if_neg nt,if_neg ty,if_neg tg,Nat.add_zero]
          have hBt : B2 t = B t := by simp only [B2,if_neg nt]
          rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B t ∧ G.adj t g ∧ t ≠ r from ⟨z.1,z.2.1,z.2.2.1⟩)]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    rw [hAg,hBg] at law
    omega

open Classical in
/-- A weight-≥4 group `(e, T)` has no solid way to a C-site door `g` (`1 ≤ A g, g ∼ r`). -/
theorem centre_to_csite_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e g y : V} {T : V → Prop} (gr : G.adj g r) (hg : 1 ≤ A g) (eg : e ≠ g)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ y ∧ t ≠ g)
    (four_e : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (ey : G.adj e y)
    (way : y = g ∨ (y ≠ g ∧ 1 ≤ A y ∧ Way G (fun v => 1 ≤ A v ∧ v ≠ e ∧ ¬ T v ∧ v ≠ g) g y)) : False :=
  centre_to_half_door bad br (F:=fun _ => False) gr eg
    (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1,(hT t h).2.2.2,fun q => q⟩)
    (fun _ h => h.elim) four_e (by omega) ey
    (way.elim .inl fun ⟨a,b,w⟩ => .inr ⟨a,b,fun q => q,w.mono fun _ s => ⟨s.1,s.2.1,s.2.2.1,fun q => q,s.2.2.2⟩⟩)

/-! ## 4. Local `8+`-pair control: feeding a weight-≥6 centre/hub -/

open Classical in
/-- A heavy donor sub-board `W` delivering 2 to `y` relays 1 donor pebble to any neighbor `z ∼ y`. -/
theorem heavy_to_neighbor (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {W : Board V} {y z : V}
    (le : leBoard W B) (d : Delivers G W y 2) (yz : G.adj y z) :
    ¬ Solves (Cart G K2Graph) (two A (fun v => (B v - W v) + if v = z then 1 else 0)) (r,0) := by
  obtain ⟨E,p,one⟩ := pass_one yz d
  obtain ⟨X,x,x1,_⟩ := reach_lift_fibre G K2Graph 1 p (two (fun _ => 0) W) (two_one _ _)
  have h := relay (R:=two A (fun v => B v - W v)) (t:=(z,1)) (fun ⟨v,i⟩ => ?_)
    ⟨X,x,by have := congrFun x1 z; simp only [fibre] at this; rw [this]; exact one⟩ bad
  · have eq : addBoard (two A (fun v => B v - W v)) (single (z,1) 1) =
        two A (fun v => (B v - W v) + if v = z then 1 else 0) := by
      funext ⟨v,i⟩
      by_cases i0 : i = 0
      · subst i0; simp [Seven.two,addBoard,single]
      · have i1 : i = 1 := by omega
        subst i1; by_cases vz : v = z <;> simp [Seven.two,addBoard,single,vz]
    rwa [← eq]
  · have := le v
    by_cases i0 : i = 0 <;> simp [Seven.two,i0] <;> omega

open Classical in
/-- **A weight-≥6 centre/hub cannot be fed by TWO disjoint heavy/weight-≥4 centres.**
    Runs the donor `odd_walk_in` from `y2` FIRST (preserving all weights on `F0` and `T1`!), then `cross_loss` + `walk_loss`
    from `y1` SECOND, boosting `e0`'s weight by `+2` (`6 + 2 = 8 > 7`). -/
theorem two_heavy_feed_K (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e0 w0 x x' y1 z1 y2 z2 : V} {F0 T1 : V → Prop} {W2 : Board V}
    (e0r : e0 ≠ r) (e0w : G.adj e0 w0) (w0r : G.adj w0 r)
    (hF0 : ∀ t, F0 t → 2 ≤ B t ∧ G.adj t e0 ∧ t ≠ w0) (Fx : F0 x) (ox : B x % 2 = 1) (Fx' : F0 x')
    (six : 6 ≤ 2 * A e0 + B e0 + 4 * min 1 (A w0) + total G.verts (fun t => if F0 t then A t + B t / 2 else 0))
    (le2 : leBoard W2 B) (d2 : Delivers G W2 y2 2) (yz2 : G.adj y2 z2)
    (w2_e0 : W2 e0 = 0) (w2_F0 : ∀ t, F0 t → W2 t = 0) (w2_z2 : W2 z2 = 0) (oz2 : B z2 % 2 = 1)
    (z2_e0 : z2 ≠ e0) (z2_w0 : z2 ≠ w0)
    (y1_e0 : y1 ≠ e0) (y1_w0 : y1 ≠ w0) (y1_F0 : ¬ F0 y1) (y1_z2 : y1 ≠ z2) (w2_y1 : W2 y1 = 0)
    (hT1 : ∀ t, T1 t → 2 ≤ B t ∧ G.adj t y1 ∧ t ≠ z1 ∧ t ≠ e0 ∧ t ≠ w0 ∧ ¬ F0 t ∧ W2 t = 0)
    (four1 : 4 ≤ 2 * A y1 + B y1 + total G.verts (fun t => if T1 t then A t + B t / 2 else 0))
    (yz1 : G.adj y1 z1)
    (way2 : z2 = x ∨ (z2 ≠ x ∧ ∃ S2 : V → Prop,
      (∀ v, S2 v → B v % 2 = 1 ∧ W2 v = 0 ∧ v ≠ e0 ∧ v ≠ w0 ∧ v ≠ y1) ∧ Way G S2 x z2))
    (way1 : z1 = x' ∨ (z1 ≠ x' ∧ 1 ≤ A z1 ∧ z1 ≠ e0 ∧ z1 ≠ w0 ∧ ¬ F0 z1 ∧
      Way G (fun v => 1 ≤ A v ∧ v ≠ y1 ∧ ¬ T1 v ∧ v ≠ e0 ∧ v ≠ w0 ∧ ¬ F0 v) x' z1)) : False := by
  -- Stage 1: Layer 1 feed from `y2` to `x`, preserving all weights on `F0`, `y1`, and `T1`
  have stage1 : ∃ B1 : Board V, ¬ Solves (Cart G K2Graph) (two A B1) (r,0) ∧ B1 r = 0 ∧ B1 e0 = B e0 ∧ B1 y1 = B y1 ∧
      (∀ t, F0 t → 2 ≤ B1 t ∧ B t / 2 + (if t = x then 1 else 0) ≤ B1 t / 2) ∧
      (∀ t, T1 t → 2 ≤ B1 t ∧ B t / 2 ≤ B1 t / 2) := by
    have l0 := heavy_to_neighbor bad le2 d2 yz2
    let B0 : Board V := fun v => (B v - W2 v) + if v = z2 then 1 else 0
    have z2r : z2 ≠ r := fun q => by rw [q,br] at oz2; omega
    have b0r : B0 r = 0 := by simp only [B0,br,if_neg z2r.symm]; omega
    rcases way2 with rfl | ⟨z2x,S2,hS2,w2⟩
    · refine ⟨B0,l0,b0r,by simp only [B0,w2_e0,if_neg z2_e0.symm]; omega,
        by simp only [B0,w2_y1,if_neg y1_z2]; omega,fun t ht => ?_,fun t ht => ?_⟩
      · have wt := w2_F0 t ht; have bt := (hF0 t ht).1
        by_cases tx : t = z2
        · subst tx; simp only [B0,wt,if_true]; omega
        · simp only [B0,wt,if_neg tx]; omega
      · have wt := (hT1 t ht).2.2.2.2.2.2; have bt := (hT1 t ht).1
        simp only [B0,wt]; split <;> omega
    · have b0_z2 : 2 ≤ B0 z2 := by simp only [B0,w2_z2,if_true]; omega
      obtain ⟨P2,hP2,l1⟩ := odd_walk_in l0 b0r (S:=fun v => S2 v ∧ v ≠ z2) (fun v h => by
        have s := hS2 v h.1; simp only [B0,s.2.1,if_neg h.2]; omega) z2x b0_z2 w2.simple
      have x_e0 : x ≠ e0 := adj_ne (hF0 x Fx).2.1
      have x_y1 : x ≠ y1 := fun q => y1_F0 (q ▸ Fx)
      have nP_e0 : ¬ P2 e0 := fun h => (hP2 e0 h).1.1 |> fun s => (hS2 e0 s).2.2.1 rfl
      have nP_y1 : ¬ P2 y1 := fun h => (hP2 y1 h).1.1 |> fun s => (hS2 y1 s).2.2.2.2 rfl
      have nP_r : ¬ P2 r := fun h => by have := (hS2 r (hP2 r h).1.1).1; omega
      have xr : x ≠ r := fun q => by rw [q,br] at ox; omega
      refine ⟨_,l1,by simp only [if_neg z2r.symm,if_neg xr.symm,if_neg nP_r,br]; omega,
        by simp only [if_neg z2_e0.symm,if_neg x_e0.symm,if_neg nP_e0,B0,w2_e0]; omega,
        by simp only [if_neg y1_z2,if_neg x_y1.symm,if_neg nP_y1,B0,w2_y1]; omega,fun t ht => ?_,fun t ht => ?_⟩
      · have wt := w2_F0 t ht; have bt := (hF0 t ht).1
        by_cases tz : t = z2
        · subst tz; rw [if_pos rfl,if_neg z2x]; simp only [B0,wt,if_true]; omega
        · by_cases tx : t = x
          · subst tx; rw [if_neg tz,if_pos rfl,if_pos rfl]; simp only [B0,wt,if_neg tz]; omega
          · rw [if_neg tz,if_neg tx,if_neg tx]
            by_cases pt : P2 t
            · have ot := (hS2 t (hP2 t pt).1.1).1
              rw [if_pos pt]; simp only [B0,wt,if_neg tz]; omega
            · rw [if_neg pt]; simp only [B0,wt,if_neg tz]; omega
      · have wt := (hT1 t ht).2.2.2.2.2.2; have bt := (hT1 t ht).1
        have tx : t ≠ x := fun q => (hT1 t ht).2.2.2.2.2.1 (q ▸ Fx)
        by_cases tz : t = z2
        · subst tz; rw [if_pos rfl]; simp only [B0,wt,if_true]; omega
        · rw [if_neg tz,if_neg tx]
          by_cases pt : P2 t
          · have ot := (hS2 t (hP2 t pt).1.1).1
            rw [if_pos pt]; simp only [B0,wt,if_neg tz]; omega
          · rw [if_neg pt]; simp only [B0,wt,if_neg tz]; omega
  obtain ⟨B1,l1,b1r,b1_e0,b1_y1,b1_F0,b1_T1⟩ := stage1
  -- Stage 2: Layer 0 feed from `y1` to `x'`, then `load_law` at `e0`
  have four1' : 4 ≤ 2 * A y1 + B1 y1 + total G.verts (fun t => if T1 t then A t + B1 t / 2 else 0) := by
    have leT : total G.verts (fun t => if T1 t then A t + B t / 2 else 0) ≤
        total G.verts (fun t => if T1 t then A t + B1 t / 2 else 0) := total_le_total fun t _ => by
      by_cases h : T1 t
      · rw [if_pos h,if_pos h]; have := (b1_T1 t h).2; omega
      · rw [if_neg h]; exact Nat.zero_le _
    omega
  have l2 := cross_loss l1 yz1 (T:=T1) (fun t h => ⟨(b1_T1 t h).1,(hT1 t h).2.1,(hT1 t h).2.2.1⟩) four1'
  have ne0 : ¬ (e0 = y1 ∨ T1 e0) := fun h => h.elim y1_e0.symm fun q => (hT1 e0 q).2.2.2.1 rfl
  have nw0 : ¬ (w0 = y1 ∨ T1 w0) := fun h => h.elim y1_w0.symm fun q => (hT1 w0 q).2.2.2.2.1 rfl
  have gainF : total G.verts (fun t => (if F0 t then A t + B t / 2 else 0) + (if t = x then 1 else 0) + if t = x' then 1 else 0) =
      total G.verts (fun t => if F0 t then A t + B t / 2 else 0) + 2 := by
    rw [total_add,total_add,total_ite_eq G.nodup (G.complete x) 1,total_ite_eq G.nodup (G.complete x') 1]
  rcases way1 with rfl | ⟨z1x',az1,z1_e0,z1_w0,z1_F0,w1⟩
  · let A2 : Board V := fun v => (if v = y1 ∨ T1 v then 0 else A v) + if v = z1 then 1 else 0
    let B2 : Board V := fun v => if v = y1 ∨ T1 v then 0 else B1 v
    have law : 2 * A2 e0 + B2 e0 + 4 * min 1 (A2 w0) + nearby G A2 B2 e0 w0 ≤ 7 :=
      load_law l2 (by simp [b1r]) e0r e0w w0r
    have z1e : e0 ≠ z1 := (adj_ne (hF0 z1 Fx').2.1).symm
    have z1w : w0 ≠ z1 := (hF0 z1 Fx').2.2.symm
    have hAe0 : A2 e0 = A e0 := by simp only [A2,if_neg ne0,if_neg z1e,Nat.add_zero]
    have hBe0 : B2 e0 = B e0 := by simp only [B2,if_neg ne0,b1_e0]
    have hAw0 : A2 w0 = A w0 := by simp only [A2,if_neg nw0,if_neg z1w,Nat.add_zero]
    have sum : total G.verts (fun t => (if F0 t then A t + B t / 2 else 0) + (if t = x then 1 else 0) + if t = z1 then 1 else 0) ≤
        nearby G A2 B2 e0 w0 := total_le_total fun t _ => by
      by_cases h : F0 t
      · have nt : ¬ (t = y1 ∨ T1 t) := fun q => q.elim (fun k => y1_F0 (k ▸ h)) fun k => (hT1 t k).2.2.2.2.2.1 h
        have b1 := b1_F0 t h; have f0 := hF0 t h
        have hAt : A2 t = A t + if t = z1 then 1 else 0 := by simp only [A2,if_neg nt]
        have hBt : B2 t = B1 t := by simp only [B2,if_neg nt]
        rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B1 t ∧ G.adj t e0 ∧ t ≠ w0 from ⟨b1.1,f0.2.1,f0.2.2⟩)]
        omega
      · have tx : t ≠ x := fun q => h (q ▸ Fx)
        have tz : t ≠ z1 := fun q => h (q ▸ Fx')
        rw [if_neg h,if_neg tx,if_neg tz]; exact Nat.zero_le _
    rw [hAe0,hBe0,hAw0] at law
    omega
  · have z1y1 : z1 ≠ y1 := (adj_ne yz1).symm
    have nTz1 : ¬ T1 z1 := fun h => (hT1 z1 h).2.2.1 rfl
    obtain ⟨P1,hP1,_,l3⟩ := walk_loss l2 z1x' (by rw [if_neg (fun q => q.elim z1y1 nTz1),if_pos rfl]; omega)
      (S:=fun v => 1 ≤ A v ∧ v ≠ y1 ∧ ¬ T1 v ∧ v ≠ e0 ∧ v ≠ w0 ∧ ¬ F0 v)
      (fun v h => by rw [if_neg (fun q => q.elim h.2.1 h.2.2.1)]; omega) w1
    let A3 : Board V := fun v => (if P1 v then 0 else (if v = y1 ∨ T1 v then 0 else A v) + if v = z1 then 1 else 0) + if v = x' then 1 else 0
    let B3 : Board V := fun v => if v = y1 ∨ T1 v then 0 else B1 v
    have law : 2 * A3 e0 + B3 e0 + 4 * min 1 (A3 w0) + nearby G A3 B3 e0 w0 ≤ 7 :=
      load_law l3 (by simp [b1r]) e0r e0w w0r
    have nPe0 : ¬ P1 e0 := fun h => (hP1 e0 h).elim z1_e0.symm fun s => s.2.2.2.1 rfl
    have nPw0 : ¬ P1 w0 := fun h => (hP1 w0 h).elim z1_w0.symm fun s => s.2.2.2.2.1 rfl
    have x'e0 : e0 ≠ x' := (adj_ne (hF0 x' Fx').2.1).symm
    have x'w0 : w0 ≠ x' := (hF0 x' Fx').2.2.symm
    have hAe0 : A3 e0 = A e0 := by simp only [A3,if_neg nPe0,if_neg ne0,if_neg z1_e0.symm,if_neg x'e0,Nat.add_zero]
    have hBe0 : B3 e0 = B e0 := by simp only [B3,if_neg ne0,b1_e0]
    have hAw0 : A3 w0 = A w0 := by simp only [A3,if_neg nPw0,if_neg nw0,if_neg z1_w0.symm,if_neg x'w0,Nat.add_zero]
    have sum : total G.verts (fun t => (if F0 t then A t + B t / 2 else 0) + (if t = x then 1 else 0) + if t = x' then 1 else 0) ≤
        nearby G A3 B3 e0 w0 := total_le_total fun t _ => by
      by_cases h : F0 t
      · have nt : ¬ (t = y1 ∨ T1 t) := fun q => q.elim (fun k => y1_F0 (k ▸ h)) fun k => (hT1 t k).2.2.2.2.2.1 h
        have tz1 : t ≠ z1 := fun q => z1_F0 (q ▸ h)
        have nPt : ¬ P1 t := fun q => (hP1 t q).elim tz1 fun s => s.2.2.2.2.2 h
        have b1 := b1_F0 t h; have f0 := hF0 t h
        have hAt : A3 t = A t + if t = x' then 1 else 0 := by simp only [A3,if_neg nPt,if_neg nt,if_neg tz1,Nat.add_zero]
        have hBt : B3 t = B1 t := by simp only [B3,if_neg nt]
        rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B1 t ∧ G.adj t e0 ∧ t ≠ w0 from ⟨b1.1,f0.2.1,f0.2.2⟩)]
        omega
      · have tx : t ≠ x := fun q => h (q ▸ Fx)
        have tx' : t ≠ x' := fun q => h (q ▸ Fx')
        rw [if_neg h,if_neg tx,if_neg tx']; exact Nat.zero_le _
    rw [hAe0,hBe0,hAw0] at law
    omega

open Classical in
/-- **A weight-≥6 centre/hub cannot be fed by a plain pair in `K \ F0` AND a heavy centre `y2`.** -/
theorem pair_and_heavy_feed_K (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e0 w0 x x' p y2 z2 : V} {F0 : V → Prop} {W2 : Board V}
    (e0r : e0 ≠ r) (e0w : G.adj e0 w0) (w0r : G.adj w0 r)
    (hF0 : ∀ t, F0 t → 2 ≤ B t ∧ G.adj t e0 ∧ t ≠ w0) (Fx : F0 x) (ox : B x % 2 = 1) (Fx' : F0 x')
    (six : 6 ≤ 2 * A e0 + B e0 + 4 * min 1 (A w0) + total G.verts (fun t => if F0 t then A t + B t / 2 else 0))
    (le2 : leBoard W2 B) (d2 : Delivers G W2 y2 2) (yz2 : G.adj y2 z2)
    (w2_e0 : W2 e0 = 0) (w2_F0 : ∀ t, F0 t → W2 t = 0) (w2_z2 : W2 z2 = 0) (oz2 : B z2 % 2 = 1)
    (z2_e0 : z2 ≠ e0) (z2_w0 : z2 ≠ w0)
    (ap : 1 ≤ A p) (bp : 2 ≤ B p) (op : B p % 2 = 1) (w2_p : W2 p = 0) (p_e0 : p ≠ e0) (p_w0 : p ≠ w0) (p_F0 : ¬ F0 p)
    (way2 : z2 = x ∨ (z2 ≠ x ∧ ∃ S2 : V → Prop,
      (∀ v, S2 v → B v % 2 = 1 ∧ W2 v = 0 ∧ v ≠ e0 ∧ v ≠ w0) ∧ Way G S2 x z2))
    (way1 : Way G (fun v => 1 ≤ A v ∧ v ≠ e0 ∧ v ≠ w0 ∧ ¬ F0 v) x' p) : False := by
  have stage1 : ∃ B1 : Board V, ¬ Solves (Cart G K2Graph) (two A B1) (r,0) ∧ B1 r = 0 ∧ B1 e0 = B e0 ∧ 2 ≤ B1 p ∧
      ∀ t, F0 t → 2 ≤ B1 t ∧ B t / 2 + (if t = x then 1 else 0) ≤ B1 t / 2 := by
    have l0 := heavy_to_neighbor bad le2 d2 yz2
    let B0 : Board V := fun v => (B v - W2 v) + if v = z2 then 1 else 0
    have z2r : z2 ≠ r := fun q => by rw [q,br] at oz2; omega
    have b0r : B0 r = 0 := by simp only [B0,br,if_neg z2r.symm]; omega
    rcases way2 with rfl | ⟨z2x,S2,hS2,w2⟩
    · refine ⟨B0,l0,b0r,by simp only [B0,w2_e0,if_neg z2_e0.symm]; omega,
        by simp only [B0,w2_p]; split <;> omega,fun t ht => ?_⟩
      have wt := w2_F0 t ht; have bt := (hF0 t ht).1
      by_cases tx : t = z2
      · subst tx; simp only [B0,wt,if_true]; omega
      · simp only [B0,wt,if_neg tx]; omega
    · have b0_z2 : 2 ≤ B0 z2 := by simp only [B0,w2_z2,if_true]; omega
      obtain ⟨P2,hP2,l1⟩ := odd_walk_in l0 b0r (S:=fun v => S2 v ∧ v ≠ z2) (fun v h => by
        have s := hS2 v h.1; simp only [B0,s.2.1,if_neg h.2]; omega) z2x b0_z2 w2.simple
      have x_e0 : x ≠ e0 := adj_ne (hF0 x Fx).2.1
      have nP_e0 : ¬ P2 e0 := fun h => (hS2 e0 (hP2 e0 h).1.1).2.2.1 rfl
      have nP_r : ¬ P2 r := fun h => by have := (hS2 r (hP2 r h).1.1).1; omega
      have xr : x ≠ r := fun q => by rw [q,br] at ox; omega
      have px' : p ≠ x := fun q => p_F0 (q ▸ Fx)
      refine ⟨_,l1,by simp only [if_neg z2r.symm,if_neg xr.symm,if_neg nP_r,br]; omega,
        by simp only [if_neg z2_e0.symm,if_neg x_e0.symm,if_neg nP_e0,B0,w2_e0]; omega,
        ?_,fun t ht => ?_⟩
      · by_cases pz : p = z2
        · subst pz; rw [if_pos rfl]; simp only [B0,w2_p,if_true]; omega
        · rw [if_neg pz,if_neg px']; split <;> (simp only [B0,w2_p,if_neg pz]; omega)
      · have wt := w2_F0 t ht; have bt := (hF0 t ht).1
        by_cases tz : t = z2
        · subst tz; rw [if_pos rfl,if_neg z2x]; simp only [B0,wt,if_true]; omega
        · by_cases tx : t = x
          · subst tx; rw [if_neg tz,if_pos rfl,if_pos rfl]; simp only [B0,wt,if_neg tz]; omega
          · rw [if_neg tz,if_neg tx,if_neg tx]
            by_cases pt : P2 t
            · have ot := (hS2 t (hP2 t pt).1.1).1
              rw [if_pos pt]; simp only [B0,wt,if_neg tz]; omega
            · rw [if_neg pt]; simp only [B0,wt,if_neg tz]; omega
  obtain ⟨B1,l1,b1r,b1_e0,b1p,b1_F0⟩ := stage1
  have l2 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single p 1)) (less B1 p 2)) (r,0) := fun h => l1 (lift1 b1p h)
  have px' : p ≠ x' := fun q => p_F0 (q ▸ Fx')
  obtain ⟨P1,hP1,_,l3⟩ := walk_loss l2 px' (by simp only [addBoard,single,if_true]; omega)
    (S:=fun v => 1 ≤ A v ∧ v ≠ e0 ∧ v ≠ w0 ∧ ¬ F0 v)
    (fun v h => by simp only [addBoard,single]; omega) way1
  have pr : p ≠ r := fun q => by rw [q,br] at op; omega
  let A3 : Board V := fun v => (if P1 v then 0 else addBoard A (single p 1) v) + if v = x' then 1 else 0
  let B3 : Board V := less B1 p 2
  have law : 2 * A3 e0 + B3 e0 + 4 * min 1 (A3 w0) + nearby G A3 B3 e0 w0 ≤ 7 :=
    load_law l3 (by simp only [B3,less,if_neg pr.symm,b1r]) e0r e0w w0r
  have nPe0 : ¬ P1 e0 := fun h => (hP1 e0 h).elim p_e0.symm fun s => s.2.1 rfl
  have nPw0 : ¬ P1 w0 := fun h => (hP1 w0 h).elim p_w0.symm fun s => s.2.2.1 rfl
  have x'e0 : e0 ≠ x' := (adj_ne (hF0 x' Fx').2.1).symm
  have x'w0 : w0 ≠ x' := (hF0 x' Fx').2.2.symm
  have hAe0 : A3 e0 = A e0 := by simp only [A3,if_neg nPe0,addBoard,single,if_neg p_e0.symm,if_neg x'e0,Nat.add_zero]
  have hBe0 : B3 e0 = B e0 := by simp only [B3,less,if_neg p_e0.symm,b1_e0]
  have hAw0 : A3 w0 = A w0 := by simp only [A3,if_neg nPw0,addBoard,single,if_neg p_w0.symm,if_neg x'w0,Nat.add_zero]
  have gainF : total G.verts (fun t => (if F0 t then A t + B t / 2 else 0) + (if t = x then 1 else 0) + if t = x' then 1 else 0) =
      total G.verts (fun t => if F0 t then A t + B t / 2 else 0) + 2 := by
    rw [total_add,total_add,total_ite_eq G.nodup (G.complete x) 1,total_ite_eq G.nodup (G.complete x') 1]
  have sum : total G.verts (fun t => (if F0 t then A t + B t / 2 else 0) + (if t = x then 1 else 0) + if t = x' then 1 else 0) ≤
      nearby G A3 B3 e0 w0 := total_le_total fun t _ => by
    by_cases h : F0 t
    · have tp : t ≠ p := fun q => p_F0 (q ▸ h)
      have nPt : ¬ P1 t := fun q => (hP1 t q).elim tp fun s => s.2.2.2 h
      have b1 := b1_F0 t h; have f0 := hF0 t h
      have hAt : A3 t = A t + if t = x' then 1 else 0 := by simp only [A3,if_neg nPt,addBoard,single,if_neg tp,Nat.add_zero]
      have hBt : B3 t = B1 t := by simp only [B3,less,if_neg tp]
      rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B1 t ∧ G.adj t e0 ∧ t ≠ w0 from ⟨b1.1,f0.2.1,f0.2.2⟩)]
      omega
    · have tx : t ≠ x := fun q => h (q ▸ Fx)
      have tx' : t ≠ x' := fun q => h (q ▸ Fx')
      rw [if_neg h,if_neg tx,if_neg tx']; exact Nat.zero_le _
  rw [hAe0,hBe0,hAw0] at law
  omega

open Classical in
/-- **Two disjoint pairs cannot both send `A`-pebbles onto the same weight-≥4 centre `y`.** -/
theorem two_groups_one_centre (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {y w x1 z1 x2 z2 : V} {F S1 S2 : V → Prop}
    (yr : y ≠ r) (yw : G.adj y w) (wr : G.adj w r)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t y ∧ t ≠ w ∧ t ≠ x1 ∧ t ≠ z1 ∧ t ≠ x2 ∧ t ≠ z2)
    (four : 4 ≤ 2 * A y + B y + 4 * min 1 (A w) + total G.verts (fun t => if F t then A t + B t / 2 else 0))
    (z1y : G.adj z1 y) (az1 : 1 ≤ A z1) (oz1 : B z1 % 2 = 1) (x1z1 : x1 ≠ z1) (px1 : 2 ≤ B x1) (x1y : x1 ≠ y) (x1w : x1 ≠ w) (z1w : z1 ≠ w)
    (hS1 : ∀ v, S1 v → B v % 2 = 1 ∧ v ≠ y ∧ v ≠ w ∧ v ≠ x2 ∧ v ≠ z2 ∧ ¬ S2 v) (w1 : Way G S1 z1 x1)
    (z2y : G.adj z2 y) (az2 : 1 ≤ A z2) (oz2 : B z2 % 2 = 1) (x2z2 : x2 ≠ z2) (px2 : 2 ≤ B x2) (x2y : x2 ≠ y) (x2w : x2 ≠ w) (z2w : z2 ≠ w)
    (hS2 : ∀ v, S2 v → B v % 2 = 1 ∧ v ≠ y ∧ v ≠ w ∧ v ≠ x1 ∧ v ≠ z1) (w2 : Way G S2 z2 x2)
    (n12 : x1 ≠ x2) (nz12 : z1 ≠ z2) (nx1z2 : x1 ≠ z2) (nx2z1 : x2 ≠ z1) : False := by
  have z1y' : z1 ≠ y := adj_ne z1y
  have z2y' : z2 ≠ y := adj_ne z2y
  have yw' : y ≠ w := adj_ne yw
  obtain ⟨P1,hP1,l1⟩ := odd_walk_in bad br (fun v h => (hS1 v h).1) x1z1 px1 w1
  have c1 := cross_loss l1 z1y (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm x1z1),if_pos rfl]; omega)
  let A1 : Board V := fun v => (if v = z1 then 0 else A v) + if v = y then 1 else 0
  let B1 : Board V := fun v => if v = z1 then 0 else if v = x1 then B v - 2 else if P1 v then B v - 1 else B v
  have c1' : ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) := fun w => c1 (prism_mono
    (fun v => by dsimp only [A1]; by_cases vz : v = z1 <;> simp [vz])
    (fun v => by dsimp only [B1]; by_cases vz : v = z1 <;> simp [vz]) w)
  have b1r : B1 r = 0 := by
    have rz1 : r ≠ z1 := fun q => by rw [← q,br] at oz1; omega
    have rx1 : r ≠ x1 := fun q => by rw [← q,br] at px1; omega
    simp [B1,rz1,rx1,br]
  have b1_at : ∀ v, v ≠ x1 → v ≠ z1 → ¬ P1 v → B1 v = B v := fun v a b c => by simp [B1,a,b,c]
  have nP1_x2 : ¬ P1 x2 := fun h => (hS1 x2 (hP1 x2 h).1).2.2.2.1 rfl
  have nP1_z2 : ¬ P1 z2 := fun h => (hS1 z2 (hP1 z2 h).1).2.2.2.2.1 rfl
  have nP1_y : ¬ P1 y := fun h => (hS1 y (hP1 y h).1).2.1 rfl
  have nP1_S2 : ∀ v, S2 v → ¬ P1 v := fun v sv h => (hS1 v (hP1 v h).1).2.2.2.2.2 sv
  obtain ⟨P2,hP2,l2⟩ := odd_walk_in (A:=A1) (B:=B1) c1' b1r (S:=S2)
    (fun v sv => by rw [b1_at v (hS2 v sv).2.2.2.1 (hS2 v sv).2.2.2.2 (nP1_S2 v sv)]; exact (hS2 v sv).1)
    x2z2 (by rw [b1_at x2 n12.symm nx2z1 nP1_x2]; exact px2) w2
  have c2 := cross_loss l2 z2y (T:=fun _ => False) (fun _ h => h.elim) (by
    rw [if_neg (Ne.symm x2z2),if_pos rfl,b1_at z2 nx1z2.symm nz12.symm nP1_z2]
    simp only [A1,if_neg nz12.symm,if_neg z2y']; omega)
  have rz2 : r ≠ z2 := fun q => by rw [← q,br] at oz2; omega
  have rx2 : r ≠ x2 := fun q => by rw [← q,br] at px2; omega
  let A2 : Board V := fun v => (if v = z2 then 0 else A1 v) + if v = y then 1 else 0
  let B2 : Board V := fun v => if v = z2 then 0 else if v = x2 then B1 v - 2 else if P2 v then B1 v - 1 else B1 v
  have c2' : ¬ Solves (Cart G K2Graph) (two A2 B2) (r,0) := fun w => c2 (prism_mono
    (fun v => by dsimp only [A2]; by_cases vz : v = z2 <;> simp [vz])
    (fun v => by dsimp only [B2]; by_cases vz : v = z2 <;> simp [vz]) w)
  have law : 2 * A2 y + B2 y + 4 * min 1 (A2 w) + nearby G A2 B2 y w ≤ 7 :=
    load_law c2' (by simp [B2,rz2,rx2,b1r]) yr yw wr
  have nP2_y : ¬ P2 y := fun h => (hS2 y (hP2 y h).1).2.1 rfl
  have hAy : A2 y = A y + 2 := by simp only [A2,A1,if_neg z2y'.symm,if_neg z1y'.symm,if_true]
  have hBy : B2 y = B y := by
    simp only [B2,if_neg z2y'.symm,if_neg x2y.symm,if_neg nP2_y]
    exact b1_at y x1y.symm z1y'.symm nP1_y
  have hAw : A2 w = A w := by
    simp only [A2,A1,if_neg z2w.symm,if_neg z1w.symm,if_neg yw'.symm,Nat.add_zero]
  have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A2 B2 y w :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have f := hF t h
        have ty : t ≠ y := adj_ne f.2.1
        have hAt : A2 t = A t := by
          simp only [A2,A1,if_neg f.2.2.2.2.2.2,if_neg f.2.2.2.2.1,if_neg ty,Nat.add_zero]
        have b1_ge : 2 ≤ B1 t ∧ B t / 2 ≤ B1 t / 2 := by
          simp only [B1,if_neg f.2.2.2.2.1,if_neg f.2.2.2.1]
          by_cases p1 : P1 t
          · have ot := (hS1 t (hP1 t p1).1).1; rw [if_pos p1]; omega
          · rw [if_neg p1]; omega
        by_cases p2 : P2 t
        · have ot := (hS2 t (hP2 t p2).1).1
          have eq1 : B1 t = B t := b1_at t f.2.2.2.1 f.2.2.2.2.1 (nP1_S2 t (hP2 t p2).1)
          have hBt : B2 t = B t - 1 := by
            simp only [B2,if_neg f.2.2.2.2.2.2,if_neg f.2.2.2.2.2.1,if_pos p2,eq1]
          rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B t - 1 ∧ G.adj t y ∧ t ≠ w from ⟨by omega,f.2.1,f.2.2.1⟩)]; omega
        · have hBt : B2 t = B1 t := by
            simp only [B2,if_neg f.2.2.2.2.2.2,if_neg f.2.2.2.2.2.1,if_neg p2]
          rw [if_pos h,hAt,hBt,if_pos (show 2 ≤ B1 t ∧ G.adj t y ∧ t ≠ w from ⟨b1_ge.1,f.2.1,f.2.2.1⟩)]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  rw [hAy,hBy,hAw] at law
  omega

/-! ## 5. Menger stack/pair door cut and donor-root exclusion -/

/-- A `Way` starting inside a cut `R` and ending outside `R` exits `R` at a boundary site of `S`. -/
theorem way_exits_cut {S R : V → Prop} {w : V} (nw : ¬ R w) (nadj : ∀ u, R u → ¬ G.adj u w) :
    ∀ {a : V}, R a → Way G S w a → ∃ u, ¬ R u ∧ S u ∧ ∃ v, R v ∧ G.adj v u := by
  intro a ra p
  induction p with
  | edge h => exact (nadj _ ra h).elim
  | @step a c ac sc _ ih =>
    by_cases rc : R c
    · exact ih rc
    · exact ⟨c,rc,sc,a,ra,ac⟩

open Classical in
/-- Core `solves_of_biFlow` execution of a value-2 unit-capacity flow into a door `w ∼ r`. -/
theorem menger_door_win {w : V} (wr : G.adj w r)
    {S Pass : V → Prop} {sup : V → Nat}
    (hS : ∀ v, S v → 1 ≤ B v ∧ v ≠ w ∧ v ≠ r ∧ (G.adj v w → 1 ≤ A v))
    (hsup : ∀ v, sup v ≤ B v / 2) (hsup_w : sup w = 0) (hsup_r : sup r = 0)
    (hsup_nw : ∀ v, 0 < sup v → ¬ G.adj v w)
    (hPass : ∀ v, Pass v → S v ∧ sup v = 0)
    {m : Arcs V} (madj : ∀ a b, 0 < m a b → G.adj a b) (mstop : ∀ b, m w b = 0)
    (inw : into G m w = 2)
    (mbal : ∀ v, v ≠ w → outOf G m v ≤ sup v + into G m v ∧ (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have wr' : w ≠ r := adj_ne wr
  have mstop_r : ∀ b, m r b = 0 := by
    have hb := mbal r wr'.symm
    have nPr : ¬ Pass r := fun h => (hS r (hPass r h).1).2.2.1 rfl
    have o0 : outOf G m r = 0 := by have := hb.1; have := hb.2.2 nPr; omega
    intro b; have := le_out (G:=G) m r b; omega
  let m1 : Arcs V := fun a b => if b = w then 0 else m a b
  let m0 : Arcs V := addArcs (fun a b => if b = w then m a b else 0) (copies 1 w r)
  have hout_w : ∀ v, outOf G (fun a b => if b = w then m a b else 0) v = m v w := fun v => by
    unfold outOf
    have := total_ite_eq G.nodup (G.complete w) (m v w)
    rw [← this]; exact total_congr fun b _ => by by_cases h : b = w <;> simp [h]
  have hout0 : ∀ v, outOf G m0 v = m v w + if v = w then 1 else 0 := fun v => by
    simp only [m0]; rw [outOf_addArcs,hout_w,out_copies]
  have hout1 : ∀ v, outOf G m1 v + m v w = outOf G m v := fun v => by
    have h : outOf G m1 v + outOf G (fun a b => if b = w then m a b else 0) v = outOf G m v := by
      unfold outOf; rw [← total_add]
      exact total_congr fun b _ => by by_cases h : b = w <;> simp [m1,h]
    rw [hout_w] at h; exact h
  have hin0 : ∀ v, into G m0 v = (if v = w then into G m w else 0) + if v = r then 1 else 0 := fun v => by
    simp only [m0]; rw [into_addArcs,into_copies]; congr 1
    by_cases h : v = w
    · subst h; rw [if_pos rfl]; exact total_congr fun a _ => by simp
    · rw [if_neg h]; exact total_zero_of_all_zero fun a _ => by simp [h]
  have hin1 : ∀ v, into G m1 v = if v = w then 0 else into G m v := fun v => by
    by_cases h : v = w
    · subst h; rw [if_pos rfl]; exact total_zero_of_all_zero fun a _ => by simp [m1]
    · rw [if_neg h]; exact total_congr fun a _ => by simp [m1,h]
  refine solves_of_biFlow (m0:=m0) (m1:=m1) ⟨fun a b h => ?_,fun a b h => ?_,fun b => ?_,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩
  · by_cases q : 0 < copies 1 w r a b
    · exact copies_adj wr q
    · have : 0 < (if b = w then m a b else 0) := by simp only [m0,addArcs] at h; omega
      split at this
      · exact madj a b this
      · omega
  · simp only [m1] at h; split at h
    · omega
    · exact madj a b h
  · simp only [m0,addArcs,copies_stop wr']; split <;> simp [mstop_r]
  · simp only [m1]; split <;> simp [mstop_r]
  · rw [hin0 r,if_pos rfl]; omega
  all_goals
    rw [hout0 v,hin0 v,hin1 v,if_neg vr]
    by_cases vw : v = w
    · subst vw
      have hmw : m v v = 0 := mstop v
      have ho : outOf G m v = 0 := total_zero_of_all_zero fun b _ => mstop b
      have ho1 := hout1 v
      simp only [if_true,inw]; omega
    · simp only [if_neg vw]
      obtain ⟨b1,b2,b3⟩ := mbal v vw
      have ho1 := hout1 v
      by_cases hp : Pass v
      · have sv := (hPass v hp).1
        have sup0 := (hPass v hp).2
        have in1 := b2 hp
        have hbv := (hS v sv).1
        by_cases m0w : m v w = 0
        · omega
        · have avw := madj v w (by omega)
          have hav := (hS v sv).2.2.2 avw
          have lm := le_out (G:=G) m v w
          omega
      · have in0 := b3 hp
        have hsupv := hsup v
        have m0w : m v w = 0 := Nat.eq_zero_of_not_pos fun q =>
          hsup_nw v (by have := le_out (G:=G) m v w; omega) (madj v w q)
        omega

open Classical in
/-- **Stack door cut.** Any stack `4 ≤ B x` has a SINGLE cut vertex `c ≠ x` separating `x` from `w ∼ r` inside `S`.
    Putting `c` in layer 2 adds at most 1 gate! -/
theorem stack_door_cut (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {x w : V} (px : 4 ≤ B x) (wr : G.adj w r) (nxw : ¬ G.adj x w) (xw : x ≠ w)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ B v ∧ v ≠ w ∧ v ≠ r ∧ (G.adj v w → 1 ≤ A v)) :
    ∃ c, c ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ c) w x := by
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  rcases vertex_menger_supply (G:=G) (single x 2) (fun v => S v ∧ v ≠ x) (fun v => v = w) 2
      (fun v hv => by subst hv; simp [single,xw.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
  · have inw : into G m w = 2 := by
      have eq : (total G.verts fun v => if v = w then into G m w else 0) = 2 :=
        (total_congr fun v _ => by by_cases h : v = w <;> simp [h]).trans mhit
      rwa [total_ite_eq G.nodup (G.complete w)] at eq
    exfalso; refine bad (menger_door_win wr hS (fun v => ?_) (by simp [single,xw.symm]) (by simp [single,xr.symm])
      (fun v hv => ?_) (fun v hv => ⟨hv.1,by simp [single,hv.2]⟩) madj (fun b => mstop w rfl b) inw mbal)
    · simp only [single]; split
      · next e => subst e; omega
      · exact Nat.zero_le _
    · simp only [single] at hv; split at hv
      · next e => subst e; exact nxw
      · omega
  · have rx : R x := by
      apply Classical.byContradiction; intro nrx
      have ge2 : 2 ≤ total G.verts (fun v => if ¬ R v then single x 2 v else 0) := by
        have h := le_total_of_mem (f:=fun v => if ¬ R v then single x 2 v else 0) (G.complete x)
        simp only [if_pos nrx,single,if_true] at h; exact h
      omega
    let C_cut : V → Prop := fun w => ¬ R w ∧ (S w ∧ w ≠ x) ∧ ∃ u, R u ∧ G.adj u w
    have hcard : card G C_cut ≤ 1 := by
      change card G (fun w => ¬ R w ∧ (S w ∧ w ≠ x) ∧ ∃ u, R u ∧ G.adj u w) ≤ 1; omega
    by_cases some : ∃ c, C_cut c
    · obtain ⟨c,hc⟩ := some
      refine ⟨c,hc.2.1.2,fun p => ?_⟩
      obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
      have ux : u ≠ x := fun q => nru (q ▸ rx)
      have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,ux⟩,v,rv,vu⟩
      omega
    · refine ⟨w,xw.symm,fun p => ?_⟩
      obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
      have ux : u ≠ x := fun q => nru (q ▸ rx)
      exact some ⟨u,nru,⟨su,ux⟩,v,rv,vu⟩

open Classical in
/-- **Two-pair door cut.** Any two distinct pairs `x1 ≠ x2` have a single vertex `c` separating one of them from `w ∼ r` inside `S`. -/
theorem pairs_door_cut (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {x1 x2 w : V} (n12 : x1 ≠ x2) (p1 : 2 ≤ B x1) (p2 : 2 ≤ B x2) (wr : G.adj w r)
    (n1w : ¬ G.adj x1 w) (n2w : ¬ G.adj x2 w) (x1w : x1 ≠ w) (x2w : x2 ≠ w)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ B v ∧ v ≠ w ∧ v ≠ r ∧ (G.adj v w → 1 ≤ A v)) :
    ∃ c, (c ≠ x1 ∧ ¬ Way G (fun v => S v ∧ v ≠ c) w x1) ∨ (c ≠ x2 ∧ ¬ Way G (fun v => S v ∧ v ≠ c) w x2) := by
  have x1r : x1 ≠ r := fun q => by rw [q,br] at p1; omega
  have x2r : x2 ≠ r := fun q => by rw [q,br] at p2; omega
  let sup : V → Nat := addBoard (single x1 1) (single x2 1)
  rcases vertex_menger_supply (G:=G) sup (fun v => S v ∧ v ≠ x1 ∧ v ≠ x2) (fun v => v = w) 2
      (fun v hv => by subst hv; simp [sup,addBoard,single,x1w.symm,x2w.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
  · have inw : into G m w = 2 := by
      have eq : (total G.verts fun v => if v = w then into G m w else 0) = 2 :=
        (total_congr fun v _ => by by_cases h : v = w <;> simp [h]).trans mhit
      rwa [total_ite_eq G.nodup (G.complete w)] at eq
    exfalso; refine bad (menger_door_win wr hS (fun v => ?_) (by simp [sup,addBoard,single,x1w.symm,x2w.symm])
      (by simp [sup,addBoard,single,x1r.symm,x2r.symm]) (fun v hv => ?_)
      (fun v hv => ⟨hv.1,by simp [sup,addBoard,single,hv.2.1,hv.2.2]⟩) madj (fun b => mstop w rfl b) inw mbal)
    · simp only [sup,addBoard,single]
      by_cases e1 : v = x1
      · subst e1; rw [if_pos rfl,if_neg n12]; omega
      · by_cases e2 : v = x2
        · subst e2; rw [if_neg e1,if_pos rfl]; omega
        · rw [if_neg e1,if_neg e2]; omega
    · simp only [sup,addBoard,single] at hv
      by_cases e1 : v = x1
      · subst e1; exact n1w
      · by_cases e2 : v = x2
        · subst e2; exact n2w
        · rw [if_neg e1,if_neg e2] at hv; omega
  · let C_cut : V → Prop := fun w => ¬ R w ∧ (S w ∧ w ≠ x1 ∧ w ≠ x2) ∧ ∃ u, R u ∧ G.adj u w
    have sup_at : ∀ z, ¬ R z → 1 ≤ sup z → 1 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun z nrz hz => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete z)
      rw [if_pos nrz] at h; omega
    have sup_both : ¬ R x1 → ¬ R x2 → 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nr1 nr2 => by
      have le : total G.verts (fun v => (if v = x1 then 1 else 0) + if v = x2 then 1 else 0) ≤
          total G.verts (fun v => if ¬ R v then sup v else 0) := total_le_total fun v _ => by
        by_cases e1 : v = x1
        · subst e1; simp only [if_pos nr1,if_true,if_neg n12,sup,addBoard,single]; omega
        · by_cases e2 : v = x2
          · subst e2; simp only [if_pos nr2,if_true,if_neg e1,sup,addBoard,single]; omega
          · rw [if_neg e1,if_neg e2]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete x1) 1,total_ite_eq G.nodup (G.complete x2) 1] at le
      exact le
    by_cases r1 : R x1
    · by_cases r2 : R x2
      · have hcard : card G C_cut ≤ 1 := by
          change card G (fun w => ¬ R w ∧ (S w ∧ w ≠ x1 ∧ w ≠ x2) ∧ ∃ u, R u ∧ G.adj u w) ≤ 1; omega
        by_cases some : ∃ c, C_cut c
        · obtain ⟨c,hc⟩ := some
          refine ⟨c,.inl ⟨hc.2.1.2.1,fun p => ?_⟩⟩
          obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
          have u1 : u ≠ x1 := fun q => nru (q ▸ r1)
          have u2 : u ≠ x2 := fun q => nru (q ▸ r2)
          have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,u1,u2⟩,v,rv,vu⟩
          omega
        · refine ⟨w,.inl ⟨x1w.symm,fun p => ?_⟩⟩
          obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
          exact some ⟨u,nru,⟨su,fun q => nru (q ▸ r1),fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
      · have ge1 := sup_at x2 r2 (by simp only [sup,addBoard,single,if_true]; omega)
        have hcard0 : card G C_cut = 0 := by
          change card G (fun w => ¬ R w ∧ (S w ∧ w ≠ x1 ∧ w ≠ x2) ∧ ∃ u, R u ∧ G.adj u w) = 0; omega
        refine ⟨x2,.inl ⟨n12.symm,fun p => ?_⟩⟩
        obtain ⟨u,nru,⟨su,u2⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
        have u1 : u ≠ x1 := fun q => nru (q ▸ r1)
        have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,u1,u2⟩,v,rv,vu⟩
        omega
    · have r2 : R x2 := Classical.byContradiction fun nr2 => by have := sup_both r1 nr2; omega
      have ge1 := sup_at x1 r1 (by simp only [sup,addBoard,single,if_true]; omega)
      have hcard0 : card G C_cut = 0 := by
        change card G (fun w => ¬ R w ∧ (S w ∧ w ≠ x1 ∧ w ≠ x2) ∧ ∃ u, R u ∧ G.adj u w) = 0; omega
      refine ⟨x1,.inr ⟨n12,fun p => ?_⟩⟩
      obtain ⟨u,nru,⟨su,u1⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r2 p
      have u2 : u ≠ x2 := fun q => nru (q ▸ r2)
      have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,u1,u2⟩,v,rv,vu⟩
      omega

open Classical in
/-- An odd way from a pair `x` to an odd neighbor `q ∼ r` produces a losing board with `B' r = 1`
    without reducing `B t / 2` on any other site `t ≠ x, q`. -/
theorem root_B_of_hole_way (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1) {x q : V} (xq : x ≠ q) (px : 2 ≤ B x)
    (qr : G.adj q r) (oq : B q % 2 = 1) (w : Way G S q x) :
    ∃ B' : Board V, ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧ 1 ≤ B' r ∧
      ∀ v, v ≠ x → v ≠ q → v ≠ r → B v / 2 ≤ B' v / 2 := by
  obtain ⟨P,hP,l1⟩ := odd_walk_in bad br hS xq px w
  let B1 : Board V := fun v => if v = x then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v
  have b1q : 2 ≤ B1 q := by simp only [B1,if_neg xq.symm,if_true]; omega
  have l2 : ¬ Solves (Cart G K2Graph) (two A (hop B1 q r)) (r,0) := fun h => l1 (hop1 qr b1q h)
  have qr' : q ≠ r := adj_ne qr
  refine ⟨hop B1 q r,l2,by simp only [hop,if_neg qr'.symm,if_true]; omega,fun v vx vq vr => ?_⟩
  simp only [hop,if_neg vq,if_neg vr,B1,if_neg vx]
  by_cases pv : P v
  · have ov := hS v (hP v pv).1; rw [if_pos pv]; omega
  · rw [if_neg pv]; exact Nat.le_refl _

open Classical in
/-- **With `1 ≤ B r`, no pair `x ≠ r` has an odd way (avoiding `r`) to any odd neighbor `q ∼ r`.**
    Combined with `root_B_of_hole_way`, forbids two disjoint odd ways to root-adjacent holes. -/
theorem no_hole_way_with_root_B (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br1 : 1 ≤ B r)
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ v ≠ r) {x q : V} (xr : x ≠ r) (xq : x ≠ q) (px : 2 ≤ B x)
    (qr : G.adj q r) (oq : B q % 2 = 1) (w : Way G S q x) : False := by
  obtain ⟨l,W⟩ := w.lane xq
  have ro : outOf G l r = 0 := Nat.eq_zero_of_not_pos fun h =>
    (W.on r h).elim (fun k => xr k.symm) fun k => (hS r k).2 rfl
  have qr' : q ≠ r := adj_ne qr
  refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=addArcs l (copies 1 q r))
    ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
  · by_cases h1 : 0 < l a b
    · exact W.adj a b h1
    · refine copies_adj (n:=1) qr ?_
      simp only [addArcs] at h; omega
  · have lr : l r b = 0 := by have := le_out (G:=G) l r b; omega
    simp only [addArcs,lr,copies_stop qr']
  · simp only [into_blank,into_addArcs,into_copies,if_true]; omega
  all_goals
    simp only [out_blank,into_blank,outOf_addArcs,into_addArcs,out_copies,into_copies,if_neg vr]
    have b := W.bal v
    have o := W.one v
    by_cases vx : v = x
    · subst vx; rw [if_pos rfl,if_neg xq] at b; rw [if_neg xq]; omega
    · by_cases vq : v = q
      · subst vq; have z := W.stop; rw [if_pos rfl,if_neg vx] at b; rw [if_pos rfl]; omega
      · rw [if_neg vq,if_neg vx] at b; rw [if_neg vq]
        by_cases h : 0 < outOf G l v
        · have odd : B v % 2 = 1 := (hS v ((W.on v h).resolve_left vx)).1
          omega
        · omega

open Classical in
/-- **With `1 ≤ B r`, no centre `e` with a door `w ∼ r` holds 4 donor pairs (even all bare or stacked!).**
    Rules out root-adjacent holes reached from away-pairs in the one-far-centre case. -/
theorem four_pairs_with_root_B (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br1 : 1 ≤ B r)
    {e w : V} {F : V → Prop} (er : e ≠ r) (ew : G.adj e w) (wr : G.adj w r)
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ w ∧ t ≠ r)
    (four : 4 ≤ B e / 2 + total G.verts (fun t => if F t then B t / 2 else 0)) : False := by
  let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 else 0
  let m1 : Arcs V := addArcs mF (addArcs (copies 2 e w) (copies 1 w r))
  have outF : ∀ v, outOf G mF v = if F v then B v / 2 else 0 := fun v => by
    by_cases h : F v
    · rw [if_pos h]
      have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 else 0 := by funext b; simp only [mF,h,true_and]
      unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp only [mF,h,false_and,if_false]
  have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 else 0) :=
    total_congr fun t _ => by by_cases h : F t <;> simp [mF,h]
  have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
    total_zero_of_all_zero fun a _ => by simp only [mF,ve,and_false,if_false]
  have Fe : ¬ F e := fun h => G.irrefl e (hF e h).1
  have Fw : ¬ F w := fun h => (hF w h).2.1 rfl
  have Fr : ¬ F r := fun h => (hF r h).2.2 rfl
  have ew' : e ≠ w := adj_ne ew
  have wr' : w ≠ r := adj_ne wr
  refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),fun a b h => ?_,
    fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
  · by_cases q1 : 0 < mF a b
    · have : F a ∧ b = e := by
        simp only [mF] at q1
        split at q1
        · assumption
        · omega
      rw [this.2]; exact (hF a this.1).1
    · by_cases q2 : 0 < copies 2 e w a b
      · exact copies_adj ew q2
      · refine copies_adj (n:=1) wr ?_
        simp only [m1,addArcs] at h; omega
  · have zF : mF r b = 0 := by simp only [mF,Fr,false_and,if_false]
    simp only [m1,addArcs,zF,copies_stop er,copies_stop wr']
  · simp only [into_blank,m1,into_addArcs,into_copies,if_true]; omega
  all_goals
    simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
    by_cases ve : v = e
    · subst ve; simp only [inFe,if_neg Fe,if_true,if_neg ew',if_neg er]; omega
    · by_cases vw : v = w
      · subst vw; simp only [inFne v ve,if_neg Fw,if_neg ve,if_true,if_neg wr']; omega
      · simp only [inFne v ve,if_neg ve,if_neg vw,if_neg vr]; split <;> omega
end Seven
#print axioms Seven.goal_of_exact_least
#print axioms Seven.few_fill_BB
#print axioms Seven.few_fill_AB
#print axioms Seven.few_fill_A_AA
#print axioms Seven.few_fill_A_BB
#print axioms Seven.few_fill_A_AB
#print axioms Seven.few_even_B_to_A
#print axioms Seven.few_even_B_to_B
#print axioms Seven.few_even_A_to_A
#print axioms Seven.few_even_A_to_B
#print axioms Seven.few_plus_one_of_hop_B
#print axioms Seven.few_plus_one_of_bare_B
#print axioms Seven.few_no_fill_if_slack
#print axioms Seven.price_gates_sharp
#print axioms Seven.two_layer_gates
#print axioms Seven.odd_walk_in
#print axioms Seven.no_root_solid
#print axioms Seven.no_K_inter_R_sol
#print axioms Seven.centre_root_solid
#print axioms Seven.unit_to_hub_door
#print axioms Seven.unit_to_half_door
#print axioms Seven.unit_to_csite_door
#print axioms Seven.centre_to_door
#print axioms Seven.centre_to_half_door
#print axioms Seven.centre_to_csite_door
#print axioms Seven.heavy_to_neighbor
#print axioms Seven.two_heavy_feed_K
#print axioms Seven.pair_and_heavy_feed_K
#print axioms Seven.two_groups_one_centre
#print axioms Seven.stack_door_cut
#print axioms Seven.pairs_door_cut
#print axioms Seven.root_B_of_hole_way
#print axioms Seven.no_hole_way_with_root_B
#print axioms Seven.four_pairs_with_root_B
