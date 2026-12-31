import SevenReady
import SevenFill
import SevenBound

/-! Unified flow-parity, cross-donor amplification, cut-survival, and parity-annihilation
    `ZeroLift.Wins` theorems bridging `SevenSurplus`/`SevenReady` with `SevenFull`/`SevenVoid`/`SevenBound`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Flow Execution and Acyclic Source-Parity Theorems (all finite graphs) -/

/-- Exact converse to `SevenFlow.sourced_flow`: every circulation-free flow executes to a win. -/
theorem flow_solves {W : Board V} {m : Arcs V} (f : Flow G r W m) (src : Sourced G m) :
    Solves G W r := by
  have aux : ∀ (k : Nat) (W : Board V) (m : Arcs V), size G m = k →
      Flow G r W m → Sourced G m → Solves G W r := by
    intro k
    induction k with
    | zero =>
      intro W m e f _
      have none : ∀ a, outOf G m a = 0 := fun a => (total_eq_zero_iff.mp e) a (G.complete a)
      have inr : into G m r = 0 := by
        apply Classical.byContradiction; intro h
        obtain ⟨a, ha⟩ := of_into (Nat.pos_of_ne_zero h)
        have := none a; have := le_out (G:=G) m a r; omega
      exact ⟨W, .refl _, by have := f.hit; omega⟩
    | succ k ih =>
      intro W m e f src
      by_cases wr : 1 ≤ W r
      · exact ⟨W, .refl _, wr⟩
      have hitr : 0 < into G m r := by have := f.hit; omega
      obtain ⟨a0, ha0⟩ := of_into hitr
      obtain ⟨v, w, pos, root⟩ := src m (fun _ _ => Nat.le_refl _) ⟨a0, r, ha0⟩
      have vr : v ≠ r := fun q => by subst q; have := f.stop w; omega
      have adj : G.adj v w := f.adj v w pos
      have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
      have balv := f.bal v vr
      have ov : 0 < outOf G m v := Nat.lt_of_lt_of_le pos (le_out m v w)
      have wv2 : 2 ≤ W v := by omega
      have eq := put_take pos
      have le : ∀ a b, take m v w a b ≤ m a b := fun _ _ => Nat.sub_le _ _
      have hout : ∀ x, outOf G m x = outOf G (take m v w) x + if x = v then 1 else 0 := fun x => by
        have := out_put (G:=G) (take m v w) v w x; rwa [eq] at this
      have hin : ∀ x, into G m x = into G (take m v w) x + if x = w then 1 else 0 := fun x => by
        have := into_put (G:=G) (take m v w) v w x; rwa [eq] at this
      have sz : size G (take m v w) = k := by
        have := size_put (G:=G) (take m v w) v w; rw [eq, e] at this; omega
      have f' : Flow G r (hop W v w) (take m v w) := by
        refine ⟨fun a b h => f.adj a b (Nat.lt_of_lt_of_le h (le a b)),
                fun b => by have := f.stop b; have := le r b; omega, ?_, ?_⟩
        · have hir := hin r; have hhit := f.hit
          by_cases rw_eq : r = w
          · subst rw_eq; simp only [hop, if_neg vr.symm, if_true]; omega
          · simp only [hop, if_neg vr.symm, if_neg rw_eq]
            rw [if_neg rw_eq] at hir; omega
        · intro x xr
          have hox := hout x; have hix := hin x; have hbx := f.bal x xr
          by_cases xv : x = v
          · subst xv; simp only [hop, if_true]; rw [if_pos rfl] at hox; rw [if_neg vw] at hix; omega
          by_cases xw : x = w
          · subst xw; simp only [hop, if_neg xv, if_true]; rw [if_neg xv] at hox; rw [if_pos rfl] at hix; omega
          · simp only [hop, if_neg xv, if_neg xw]; rw [if_neg xv] at hox; rw [if_neg xw] at hix; omega
      have src' : Sourced G (take m v w) :=
        fun m' hm' => src m' (fun a b => Nat.le_trans (hm' a b) (le a b))
      exact Solves.of_step (hop_step adj wv2) (ih (hop W v w) (take m v w) sz f' src')
  exact aux _ W m rfl f src

/-- **Universal Source Parity Drop:** Every winning board `W` with `W r = 0` has a source `x ≠ r`
    with `2 ≤ W x` such that whenever `W x` is odd, `W - 1_x` already solves `r`. -/
theorem exists_source_drop {W : Board V} (h : Solves G W r) (wr : W r = 0) :
    ∃ x, x ≠ r ∧ 2 ≤ W x ∧ (W x % 2 = 1 → Solves G (less W x 1) r) := by
  obtain ⟨m, f, src⟩ := sourced_flow h
  have hitr : 0 < into G m r := by have := f.hit; omega
  obtain ⟨a0, ha0⟩ := of_into hitr
  obtain ⟨x, y, pos, root⟩ := src m (fun _ _ => Nat.le_refl _) ⟨a0, r, ha0⟩
  have xr : x ≠ r := fun q => by subst q; have := f.stop y; omega
  have ox : 0 < outOf G m x := Nat.lt_of_lt_of_le pos (le_out m x y)
  have bx := f.bal x xr
  refine ⟨x, xr, by omega, fun hodd => ?_⟩
  apply flow_solves (m := m) _ src
  refine ⟨f.adj, f.stop, ?_, ?_⟩
  · have := f.hit; simp only [less, if_neg xr.symm]; omega
  · intro v vr
    have bv := f.bal v vr
    by_cases vx : v = x
    · subst vx; simp only [less, if_true]; omega
    · simp only [less, if_neg vx]; exact bv

/-- **All-Pairs-Odd Drop:** If every vertex with `2 ≤ W x` has `W x` odd, then some pair site
    can drop a pebble and still solve `r`. -/
theorem all_pairs_odd_drop {W : Board V} (h : Solves G W r) (wr : W r = 0)
    (hodd : ∀ x, 2 ≤ W x → W x % 2 = 1) :
    ∃ x, x ≠ r ∧ 2 ≤ W x ∧ Solves G (less W x 1) r := by
  obtain ⟨x, xr, hx2, hdrop⟩ := exists_source_drop h wr
  exact ⟨x, xr, hx2, hdrop (hodd x hx2)⟩

/-- **Even-Target Source Theorem:** One pebble short of `p`, adding `1` at any even site `v ≠ r`
    forces a source `x ≠ v` with `2 ≤ L x`, which either wins upon transferring `x → v`
    or has `L x` even. -/
theorem even_target_source_drop {p : Nat} {L : Board V} (up : HasRootedUpper G r 1 p)
    (hsize : p ≤ mass G L + 1) (lr : L r = 0) (lose : ¬ Solves G L r)
    {v : V} (vr : v ≠ r) (heven : L v % 2 = 0) :
    ∃ x, x ≠ r ∧ x ≠ v ∧ 2 ≤ L x ∧
      (L x % 2 = 0 ∨ Solves G (addBoard (less L x 1) (single v 1)) r) := by
  let W := addBoard L (single v 1)
  have hWwin : Solves G W r := by
    apply up; rw [mass_add, mass_single]; omega
  have hWr : W r = 0 := by simp [W, addBoard, single, vr.symm, lr]
  obtain ⟨x, xr, hx2, hdrop⟩ := exists_source_drop hWwin hWr
  have hxv : x ≠ v := by
    intro q; subst q
    have hWodd : W x % 2 = 1 := by simp [W, addBoard, single]; omega
    have hs := hdrop hWodd
    have heq : less W x 1 = L := by
      funext u; simp only [W, less, addBoard, single]
      by_cases ux : u = x
      · subst ux; simp
      · simp [ux]
    rw [heq] at hs
    exact lose hs
  have hWx : W x = L x := by simp [W, addBoard, single, hxv]
  refine ⟨x, xr, hxv, by omega, ?_⟩
  by_cases hLx : L x % 2 = 0
  · exact Or.inl hLx
  · right
    have hs := hdrop (by omega)
    have heq : less W x 1 = addBoard (less L x 1) (single v 1) := by
      funext u; simp only [W, less, addBoard, single]
      by_cases ux : u = x
      · subst ux; simp [hxv]
      by_cases uv : u = v
      · subst uv; simp [ux]
      · simp [ux, uv]
    rwa [heq] at hs

/-- If a board `L` of mass `≥ p - 1` (`L r = 0`) has a unique pair site `x₀` (`2 ≤ L x₀`)
    and `L x₀` is even, then `L` ALREADY solves `(G, r)`! -/
theorem unique_even_pile_wins {p : Nat} {L : Board V} (up : HasRootedUpper G r 1 p)
    (hsize : p ≤ mass G L + 1) (lr : L r = 0)
    {x₀ : V} (hx02 : 2 ≤ L x₀) (huniq : ∀ u, u ≠ x₀ → L u ≤ 1) (heven : L x₀ % 2 = 0) :
    Solves G L r := by
  have hx0r : x₀ ≠ r := fun h => by subst h; omega
  apply Classical.byContradiction; intro lose
  obtain ⟨x, _, hxx0, hx2, _⟩ := even_target_source_drop up hsize lr lose hx0r heven
  have := huniq x hxx0; omega

/-- If a losing board `L` of mass `≥ p - 1` (`L r = 0`) has a unique pair site `x₀` (`2 ≤ L x₀`),
    then `L x₀` is odd and moving `1` pebble from `x₀` to ANY even site `v ≠ r` (`L v % 2 = 0`)
    solves `(G, r)`! -/
theorem unique_odd_pile_move_wins {p : Nat} {L : Board V} (up : HasRootedUpper G r 1 p)
    (hsize : p ≤ mass G L + 1) (lr : L r = 0) (lose : ¬ Solves G L r)
    {x₀ : V} (hx02 : 2 ≤ L x₀) (huniq : ∀ u, u ≠ x₀ → L u ≤ 1) :
    L x₀ % 2 = 1 ∧ ∀ v, v ≠ r → L v % 2 = 0 →
      Solves G (addBoard (less L x₀ 1) (single v 1)) r := by
  have hodd : L x₀ % 2 = 1 := by
    apply Classical.byContradiction; intro hev
    exact lose (unique_even_pile_wins up hsize lr hx02 huniq (by omega))
  refine ⟨hodd, fun v vr hvev => ?_⟩
  obtain ⟨x, _, hxv, hx2, hcase⟩ := even_target_source_drop up hsize lr lose vr hvev
  have hxx0 : x = x₀ := by
    apply Classical.byContradiction; intro hne
    have := huniq x hne; omega
  subst hxx0
  rcases hcase with hev | hwin
  · omega
  · exact hwin

/-! ## 2. Universal Cut-Survival Theorem (all finite graphs) -/

/-- For any odd-deletion mask `S` and pair selection `F`, if `P(B) + |S ∩ O(B)| ≤ 2|F| + s`,
    then `1_{O(B) \ S} + 2F` solves `(G, r)`. -/
theorem cut_survives {p s : Nat} {B F : Board V} (up : HasRootedUpper G r 1 p)
    (sur : p + s ≤ oddCount G B + pairSum G B) (S : V → Bool)
    (enough : pairSum G B + total G.verts (fun v => if S v ∧ B v % 2 = 1 then 1 else 0) ≤
      2 * mass G F + s) :
    Solves G (addBoard (fun v => if S v then 0 else B v % 2) (fun v => 2 * F v)) r := by
  apply up
  rw [mass_add]
  have hodd : oddCount G B =
      total G.verts (fun v => if S v then 0 else B v % 2) +
      total G.verts (fun v => if S v ∧ B v % 2 = 1 then 1 else 0) := by
    rw [← total_add]
    have h1 : oddCount G B = total G.verts (fun v => B v % 2) := by
      unfold oddCount; rw [filter_len_eq_total_prop]
      exact total_congr fun v _ => by by_cases h : B v % 2 = 1 <;> simp [h] <;> omega
    rw [h1]
    exact total_congr fun v _ => by cases S v <;> by_cases h : B v % 2 = 1 <;> simp [h] <;> omega
  have h2 : mass G (fun v => 2 * F v) = 2 * mass G F := total_const_mul G.verts 2 F
  unfold mass at *; omega

/-! ## 3. Cross-Donor Amplification & 2-Connected Ecc-3 Corollaries -/

theorem reach_loss_left {A A' B : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (hr : Reach G A A') :
    ¬ Solves (Cart G K2Graph) (two A' B) (r, 0) := by
  intro hwin
  obtain ⟨X, hx, hx0, hx1⟩ := reach_lift_fibre G K2Graph 0 hr (two A B) (two_zero A B)
  have hsame : X = two A' B := by
    rw [← layers X, hx0, hx1 1 (by decide), two_one]
  rw [hsame] at hx
  obtain ⟨Z, hz, hzr⟩ := hwin
  exact bad ⟨Z, reach_trans hx hz, hzr⟩

/-- **Cross-Donor Amplification:** For ANY `A'` reachable from `A`, `B + ⌊A'/2⌋` fails 2-delivery
    and every winning sub-board `W ≤ B + ⌊A'/2⌋` has cost `> P(B) + P(A') + s`. -/
theorem reach_drop_fails {A A' B : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (hr : Reach G A A') :
    ¬ Delivers G (addBoard B (halfFloor A')) r 2 :=
  drop_fails (reach_loss_left bad hr)

theorem reach_pairs_bound {p s : Nat} {A A' B W : Board V} (up : HasRootedUpper G r 1 p)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (hr : Reach G A A')
    (gap : p + s ≤ oddCount G B + pairSum G B)
    (le : leBoard W (addBoard B (halfFloor A'))) (win : Solves G W r) :
    pairSum G B + pairSum G A' + s < mass G W :=
  pairs_bound up (reach_loss_left bad hr) gap le win

/-- Adding `1` at an even site of `B` raises `ceilHalfMass` by `1`. -/
theorem ceilHalfMass_add_single_even {B : Board V} {v : V} (heven : B v % 2 = 0) :
    ceilHalfMass G (addBoard B (single v 1)) = ceilHalfMass G B + 1 := by
  unfold ceilHalfMass
  have h1 : total G.verts (fun u => if u = v then 1 else 0) = 1 :=
    total_ite_eq G.nodup (G.complete v) 1
  rw [← h1, ← total_add]
  apply total_congr; intro u _
  by_cases huv : u = v
  · subst huv; simp only [addBoard, single, if_true]; omega
  · simp only [addBoard, single, if_neg huv]; omega

/-- Adding `2` at ANY site of `B` raises `ceilHalfMass` by `1`. -/
theorem ceilHalfMass_add_single_two {B : Board V} {v : V} :
    ceilHalfMass G (addBoard B (single v 2)) = ceilHalfMass G B + 1 := by
  unfold ceilHalfMass
  have h1 : total G.verts (fun u => if u = v then 1 else 0) = 1 :=
    total_ite_eq G.nodup (G.complete v) 1
  rw [← h1, ← total_add]
  apply total_congr; intro u _
  by_cases huv : u = v
  · subst huv; simp only [addBoard, single, if_true]; omega
  · simp only [addBoard, single, if_neg huv]; omega

/-- On any 2-connected ecc-3 graph, if `B` has a win of cost `≤ 8` and `s ≥ 1`,
    then `A` CANNOT deliver `2` to ANY even site of `B` (so `A v ≤ 1` on every even site of `B`). -/
theorem receiver_no_pair_on_even (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B W : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (sur : piRooted G c r 1 + 1 ≤ ceilHalfMass G B)
    (leW : leBoard W B) (hW8 : mass G W ≤ 8) (hWwin : Solves G W r)
    {v : V} (heven : B v % 2 = 0) :
    ¬ Delivers G A v 2 := by
  intro hdel
  obtain ⟨A', hrA, hAv⟩ := hdel
  let B' := addBoard B (single v 1)
  have hle' : leBoard B' (addBoard B (halfFloor A')) := fun u => by
    unfold B' addBoard single halfFloor
    by_cases huv : u = v
    · subst huv; simp only [if_true]; omega
    · simp only [if_neg huv]; omega
  have hfail : ¬ Delivers G B' r 2 := fun h =>
    reach_drop_fails bad hrA (delivers_mono G hle' h)
  have hceil' : piRooted G c r 1 + 2 ≤ ceilHalfMass G B' := by
    rw [ceilHalfMass_add_single_even heven]; omega
  have ht' : IsOdd2PPFailure G r (piRooted G c r 1) B' :=
    ⟨hfail, (odd2PP_threshold_iff G (piRooted G c r 1) B').mpr (by omega)⟩
  have hs2 : 2 ≤ halfDeficit G (piRooted G c r 1) B' := by
    unfold halfDeficit; omega
  have hleWB' : leBoard W B' := fun u => Nat.le_trans (leW u) (by unfold B' addBoard; omega)
  exact no_cheap_surplus_two c d k ht' hs2 W hleWB' hW8 hWwin

/-- Under the same hypotheses (`B` has a win of cost `≤ 8`), `A` CANNOT deliver `4` to ANY vertex! -/
theorem receiver_no_four (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B W : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (sur : piRooted G c r 1 + 1 ≤ ceilHalfMass G B)
    (leW : leBoard W B) (hW8 : mass G W ≤ 8) (hWwin : Solves G W r) (v : V) :
    ¬ Delivers G A v 4 := by
  intro hdel
  obtain ⟨A', hrA, hAv⟩ := hdel
  let B' := addBoard B (single v 2)
  have hle' : leBoard B' (addBoard B (halfFloor A')) := fun u => by
    unfold B' addBoard single halfFloor
    by_cases huv : u = v
    · subst huv; simp only [if_true]; omega
    · simp only [if_neg huv]; omega
  have hfail : ¬ Delivers G B' r 2 := fun h =>
    reach_drop_fails bad hrA (delivers_mono G hle' h)
  have hceil' : piRooted G c r 1 + 2 ≤ ceilHalfMass G B' := by
    rw [ceilHalfMass_add_single_two]; omega
  have ht' : IsOdd2PPFailure G r (piRooted G c r 1) B' :=
    ⟨hfail, (odd2PP_threshold_iff G (piRooted G c r 1) B').mpr (by omega)⟩
  have hs2 : 2 ≤ halfDeficit G (piRooted G c r 1) B' := by
    unfold halfDeficit; omega
  have hleWB' : leBoard W B' := fun u => Nat.le_trans (leW u) (by unfold B' addBoard; omega)
  exact no_cheap_surplus_two c d k ht' hs2 W hleWB' hW8 hWwin

/-- If `6 ≤ P(B)` and `B` has a win of cost `≤ 8`, then `A` is completely frozen (`≤ 1` everywhere,
    even after arbitrary play in Layer 0). -/
theorem receiver_zero_one_of_six_pairs {p : Nat} {A B W : Board V}
    (up : HasRootedUpper G r 1 p) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (gap : p + 1 ≤ oddCount G B + pairSum G B)
    (h6 : 6 ≤ pairSum G B) (leW : leBoard W B) (hW8 : mass G W ≤ 8) (hWwin : Solves G W r)
    {A' : Board V} (hrA : Reach G A A') :
    ∀ v, A' v ≤ 1 := by
  have hle' : leBoard W (addBoard B (halfFloor A')) := fun u =>
    Nat.le_trans (leW u) (by unfold addBoard; omega)
  have hbd := reach_pairs_bound up bad hrA gap hle' hWwin
  have hp0 : pairSum G A' = 0 := by omega
  intro v
  have hle := le_total_of_mem (f := fun u => A' u / 2) (G.complete v)
  unfold pairSum at hp0; omega

/-- Universal site-sum caps in any losing prism board `(A, B)` of mass `≥ 2p`:
    `A v + B v ≤ 2^(dist+1) - 1`, and at distance `≤ 3` in fact `A v + B v ≤ 14`! -/
theorem site_sum_cap {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {v : V} {dist : Nat} (hw : WalkLen G v r dist) :
    A v + B v < 2 * 2 ^ dist := by
  apply Nat.lt_of_not_ge; intro hge
  by_cases ha : 2 ^ dist ≤ A v
  · have hwin : Solves G A r := delivers_of_walkLen G hw (by omega)
    exact receiver_avoids_ready bad (Or.inl rfl) hwin
  by_cases hb : 2 * 2 ^ dist ≤ B v
  · have h2 : Delivers G B r 2 := delivers_of_walkLen G hw (by omega)
    have h2' : Delivers G (fibre (two A B) 1) r 2 := by rwa [two_one]
    exact bad (PrismObstruction.cross h2')
  · have hsw : 2 ^ dist ≤ addBoard A (halfFloor B) v := by
      unfold addBoard halfFloor; omega
    exact sweep_loses bad (delivers_of_walkLen G hw (by omega))

theorem site_sum_cap_ecc3 {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (big : 2 * p ≤ mass G A + mass G B)
    {v : V} {dist : Nat} (hd : dist ≤ 3) (hw : WalkLen G v r dist) :
    A v + B v ≤ 14 := by
  have hpow : 2 ^ dist ≤ 8 := by
    rcases (show dist = 0 ∨ dist = 1 ∨ dist = 2 ∨ dist = 3 by omega) with h | h | h | h <;> simp [h]
  have hlt := site_sum_cap bad hw
  apply Nat.le_of_not_gt; intro hgt
  have heq : A v + B v = 15 := by omega
  by_cases ha : 1 ≤ A v
  · have hsw : 8 ≤ addBoard A (halfFloor B) v := by unfold addBoard halfFloor; omega
    exact sweep_loses bad (delivers_of_walkLen G hw (by omega))
  · have hb15 : B v = 15 := by omega
    have hgap := gap_pos up bad big
    have hwin8 : Solves G (single v 8) r := delivers_of_walkLen G hw (by simp [single]; omega)
    have hle : leBoard (single v 8) (addBoard B (halfFloor A)) := fun u => by
      unfold single addBoard; split
      · next q => subst q; omega
      · exact Nat.zero_le _
    have hbd := pairs_bound up bad hgap hle hwin8
    have hm8 : mass G (single v 8) = 8 := mass_single G v 8
    have hp7 : 7 ≤ pairSum G B := by
      have := le_total_of_mem (f := fun u => B u / 2) (G.complete v)
      unfold pairSum; omega
    omega

/-! ## 4. Zero-Loss Path Transfer and Single-Pile Parity-Annihilation (`ZeroLift.Wins`) -/

/-- A list of vertices forming an adjacent path in `G`. -/
def AdjPath (G : Graph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.adj a b ∧ AdjPath G (b :: rest)

theorem zeroLossReach_prepend {B E F : Board V} (s : ZeroLossStep G B E) (h : ZeroLossReach G E F) :
    ZeroLossReach G B F := by
  induction h with
  | refl => exact .tail (.refl _) s
  | tail _ t ih => exact .tail ih t

/-- Moving a pair along a simple path of odd sites `xs` starting from `x₀` (`2 ≤ E x₀`)
    achieves the exact single-unit transfer `⌊E'/2⌋ = ⌊E/2⌋ - 1_{x₀} + 1_{last}` via `ZeroLossReach`. -/
theorem zeroLoss_path_transfer :
    ∀ (xs : List V) (E : Board V) (x₀ : V) (hne : xs ≠ []),
      xs.Nodup → x₀ ∉ xs → 2 ≤ E x₀ →
      G.adj x₀ (xs.head hne) →
      AdjPath G xs →
      (∀ u ∈ xs, E u % 2 = 1) →
      ∃ E', ZeroLossReach G E E' ∧
        halfFloor E' = addBoard (less (halfFloor E) x₀ 1) (single (xs.getLast hne) 1)
  | [], _, _, hne, _, _, _, _, _, _ => (hne rfl).elim
  | [y], E, x₀, _, _, hx0not, hx02, hadj, _, hodd => by
    have hne : x₀ ≠ y := fun h => hx0not (by simp [h])
    have hyodd : E y % 2 = 1 := hodd y (by simp)
    let E' : Board V := fun u => if u = x₀ then E x₀ - 2 else if u = y then E y + 1 else E u
    have hst : ZeroLossStep G E E' :=
      ⟨x₀, y, hadj, hx02, hyodd, by simp [E']; omega, by simp [E', hne.symm],
        fun u h1 h2 => by simp [E', h1, h2]⟩
    refine ⟨E', .tail (.refl _) hst, ?_⟩
    funext u; simp only [E', halfFloor, addBoard, less, single, List.getLast_singleton]
    by_cases h1 : u = x₀
    · subst h1; simp [hne]; omega
    by_cases h2 : u = y
    · subst h2; simp [h1]; omega
    simp [h1, h2]
  | y :: z :: rest, E, x₀, _, hnodup, hx0not, hx02, hadj, hchain, hodd => by
    have hne : x₀ ≠ y := fun h => hx0not (by simp [h])
    have hyodd : E y % 2 = 1 := hodd y (by simp)
    let E1 : Board V := fun u => if u = x₀ then E x₀ - 2 else if u = y then E y + 1 else E u
    have hst : ZeroLossStep G E E1 :=
      ⟨x₀, y, hadj, hx02, hyodd, by simp [E1]; omega, by simp [E1, hne.symm],
        fun u h1 h2 => by simp [E1, h1, h2]⟩
    have hnd_tail : (z :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    have hy_not_tail : y ∉ z :: rest := (List.nodup_cons.mp hnodup).1
    have hx0_not_tail : x₀ ∉ z :: rest := fun h => hx0not (List.mem_cons_of_mem _ h)
    have hy2 : 2 ≤ E1 y := by simp [E1, hne.symm]; omega
    have hchain_yz : G.adj y z ∧ AdjPath G (z :: rest) := hchain
    have hodd_tail : ∀ u ∈ z :: rest, E1 u % 2 = 1 := by
      intro u hu
      have hux0 : u ≠ x₀ := fun h => hx0_not_tail (h ▸ hu)
      have huy : u ≠ y := fun h => hy_not_tail (h ▸ hu)
      simp only [E1, if_neg hux0, if_neg huy]
      exact hodd u (List.mem_cons_of_mem _ hu)
    obtain ⟨E', hr', hhalf'⟩ := zeroLoss_path_transfer (z :: rest) E1 y (List.cons_ne_nil _ _)
      hnd_tail hy_not_tail hy2 hchain_yz.1 hchain_yz.2 hodd_tail
    refine ⟨E', zeroLossReach_prepend hst hr', ?_⟩
    rw [hhalf']
    have hlast : (y :: z :: rest).getLast (List.cons_ne_nil _ _) =
        (z :: rest).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
    rw [hlast]
    funext u
    have hy_ne_last : y ≠ (z :: rest).getLast (List.cons_ne_nil _ _) :=
      fun h => hy_not_tail (h ▸ List.getLast_mem _)
    have hx0_ne_last : x₀ ≠ (z :: rest).getLast (List.cons_ne_nil _ _) :=
      fun h => hx0_not_tail (h ▸ List.getLast_mem _)
    simp only [E1, halfFloor, addBoard, less, single]
    by_cases h1 : u = x₀
    · subst h1; simp [hne, hx0_ne_last]; omega
    by_cases h2 : u = y
    · subst h2; simp [h1, hy_ne_last]; omega
    by_cases h3 : u = (z :: rest).getLast (List.cons_ne_nil _ _)
    · subst h3; simp [h1, h2]
    simp [h1, h2, h3]

/-- **Universal Single-Pile Parity-Annihilation Theorem:**
    On ANY graph `G`, if `|A| + P(B) = p - 1`, `B` has all pairs on a single site `x₀`,
    `A ≤ 1` everywhere, and `x₀` reaches at least ONE odd site `v` of `B` with `A v = 0`
    via a path inside `O(B)`, then `ZeroLift.Wins G r A B` (and hence the prism wins)! -/
theorem single_pile_odd_zero_wins {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (hsize : p ≤ mass G A + pairSum G B + 1) (ar : A r = 0) (br : B r = 0)
    {x₀ : V} (hx02 : 2 ≤ B x₀) (hsingle : ∀ u, u ≠ x₀ → B u ≤ 1) (ha1 : ∀ u, A u ≤ 1)
    {xs : List V} (hne : xs ≠ []) (hnodup : xs.Nodup) (hx0not : x₀ ∉ xs)
    (hadj : G.adj x₀ (xs.head hne)) (hchain : AdjPath G xs)
    (hodd : ∀ u ∈ xs, B u % 2 = 1) (ha0 : A (xs.getLast hne) = 0) :
    ZeroLift.Wins G r A B := by
  let L := addBoard A (halfFloor B)
  have hLsize : p ≤ mass G L + 1 := by
    rw [mass_add]; exact hsize
  have hLr : L r = 0 := by simp [L, addBoard, halfFloor, ar, br]
  have hx0r : x₀ ≠ r := fun h => by subst h; omega
  have hLuniq : ∀ u, u ≠ x₀ → L u ≤ 1 := fun u hu => by
    have := hsingle u hu; have := ha1 u; simp [L, addBoard, halfFloor]; omega
  by_cases hwin0 : Solves G L r
  · exact ⟨B, .refl _, hwin0⟩
  · have hLodd : L x₀ % 2 = 1 := by
      apply Classical.byContradiction; intro hev
      obtain ⟨x, _, hxx0, hx2, _⟩ :=
        even_target_source_drop up hLsize hLr hwin0 hx0r (by omega)
      have := hLuniq x hxx0; omega
    let v := xs.getLast hne
    have hvr : v ≠ r := fun h => by
      have := hodd v (List.getLast_mem hne); rw [h, br] at this; omega
    have hvx0 : v ≠ x₀ := fun h => hx0not (h ▸ List.getLast_mem hne)
    have hLv0 : L v = 0 := by
      have hBv := hsingle v hvx0
      have hAv : A v = 0 := ha0
      simp only [L, addBoard, halfFloor]; omega
    obtain ⟨x, _, hxv, hx2, hcase⟩ :=
      even_target_source_drop up hLsize hLr hwin0 hvr (by omega)
    have hxx0 : x = x₀ := by
      apply Classical.byContradiction; intro hne'
      have := hLuniq x hne'; omega
    subst hxx0
    have hwin1 : Solves G (addBoard (less L x 1) (single v 1)) r := by
      rcases hcase with hev | hw
      · omega
      · exact hw
    obtain ⟨E', hr', hhalf'⟩ := zeroLoss_path_transfer xs B x hne hnodup hx0not hx02 hadj hchain hodd
    refine ⟨E', hr', ?_⟩
    have heq : addBoard A (halfFloor E') = addBoard (less L x 1) (single v 1) := by
      rw [hhalf']
      funext u; simp only [L, addBoard, less, single, halfFloor]
      by_cases h1 : u = x
      · subst u
        have h1v : x ≠ v := hvx0.symm
        change A x + ((if x = x then B x / 2 - 1 else B x / 2) + if x = v then 1 else 0) =
          (if x = x then A x + B x / 2 - 1 else A x + B x / 2) + if x = v then 1 else 0
        simp only [if_true, if_neg h1v]; omega
      · change A u + ((if u = x then B u / 2 - 1 else B u / 2) + if u = v then 1 else 0) =
          (if u = x then A u + B u / 2 - 1 else A u + B u / 2) + if u = v then 1 else 0
        simp only [if_neg h1]; omega
    rwa [heq]

/-! ## 5. Arithmetic Core for Void-Bypass and Layer-Switching (`Even-Batch` & `Switchable`) -/

/-- **Even-Batch Lemma:** Any vertex with `M₀ + M₁ ≥ 2 * (2 * q) + 1` (or `out ≥ 2 * q`)
    can always send `2 * q` pebbles in EVEN layer counts `(2a, 2b)` (allowing at most one
    cross move between layers if `a₀, b₀` are both odd). -/
theorem even_batch_exists {M0 M1 q r : Nat} (h : 2 * (2 * q + r) + 1 ≤ M0 + M1) :
    (∃ a b, 2 * a + 2 * b = 2 * q ∧ 4 * a ≤ M0 ∧ 4 * b ≤ M1 ∧
      2 * r ≤ (M0 - 4 * a) / 2 * 2 + (M1 - 4 * b) / 2 * 2) ∨
    (2 ≤ M1 ∧ ∃ a b, 2 * a + 2 * b = 2 * q ∧ 4 * a ≤ M0 + 1 ∧ 4 * b ≤ M1 - 2 ∧
      r ≤ (M0 + 1 - 4 * a) / 2 + (M1 - 2 - 4 * b) / 2) ∨
    (2 ≤ M0 ∧ ∃ a b, 2 * a + 2 * b = 2 * q ∧ 4 * a ≤ M0 - 2 ∧ 4 * b ≤ M1 + 1 ∧
      r ≤ (M0 - 2 - 4 * a) / 2 + (M1 + 1 - 4 * b) / 2) := by
  let a0 := M0 / 2
  let b0 := M1 / 2
  have hsum : 2 * q + r ≤ a0 + b0 := by omega
  by_cases hge : q ≤ a0 / 2 + b0 / 2
  · left
    let a := min q (a0 / 2)
    let b := q - a
    refine ⟨a, b, by omega, by omega, by omega, ?_⟩
    omega
  · -- The ONLY way `a0 / 2 + b0 / 2 < q` with `2*q + r ≤ a0 + b0` is:
    -- `r = 0`, `a0 + b0 = 2*q`, and `a0, b0` are BOTH odd (so `a0 ≥ 1, b0 ≥ 1`).
    have hr0 : r = 0 := by omega
    have htot : a0 + b0 = 2 * q := by omega
    have haodd : a0 % 2 = 1 := by omega
    have hbodd : b0 % 2 = 1 := by omega
    by_cases hm0 : M0 % 2 = 1
    · right; left
      refine ⟨by omega, (a0 + 1) / 2, (b0 - 1) / 2, by omega, by omega, by omega, by omega⟩
    · right; right
      refine ⟨by omega, (a0 - 1) / 2, (b0 + 1) / 2, by omega, by omega, by omega, by omega⟩

/-- **Switchable-Vertex Lemma:** Any vertex with `M₀ ≥ 1`, `M₁ ≥ 1`, and `2 * k + 1 ≤ M₀ + M₁`
    (`k ≥ 1`) can fire its next pebble in EITHER Layer 0 OR Layer 1 while retaining `k - 1` pairs. -/
theorem switchable_choose_zero {M0 M1 k : Nat} (hk : 1 ≤ k) (h0 : 1 ≤ M0)
    (hsum : 2 * k + 1 ≤ M0 + M1) :
    (2 ≤ M0 ∧ k - 1 ≤ (M0 - 2) / 2 + M1 / 2) ∨
    (M0 = 1 ∧ 2 ≤ M1 ∧ k - 1 ≤ (M1 - 2) / 2) := by
  by_cases h2 : 2 ≤ M0
  · left; exact ⟨h2, by omega⟩
  · right; exact ⟨by omega, by omega, by omega⟩

/-- **Double-Slack Switching Lemma:** Any vertex with `2 * k + 2 ≤ M₀ + M₁` (`k ≥ 1`) can fire
    in Layer 0 EVEN IF `M₀ = 0` (via at most two cross moves), retaining `k - 1` pairs. -/
theorem double_slack_choose_zero {M0 M1 k : Nat} (hk : 1 ≤ k) (hsum : 2 * k + 2 ≤ M0 + M1) :
    (2 ≤ M0 ∧ k - 1 ≤ (M0 - 2) / 2 + M1 / 2) ∨
    (M0 = 1 ∧ 2 ≤ M1 ∧ k - 1 ≤ (M1 - 2) / 2) ∨
    (M0 = 0 ∧ 4 ≤ M1 ∧ k - 1 ≤ (M1 - 4) / 2) := by
  by_cases h2 : 2 ≤ M0
  · left; exact ⟨h2, by omega⟩
  by_cases h1 : M0 = 1
  · right; left; exact ⟨h1, by omega, by omega⟩
  · right; right; exact ⟨by omega, by omega, by omega⟩

end Seven
