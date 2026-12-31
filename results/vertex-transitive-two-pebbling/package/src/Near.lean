import Inward
import Cheap
/- One law for every diameter: on a losing threshold board the first pebble cannot come by inward moves once the empty sites
plus the price excess pass 2^D. So the empty sites crowd the root, and there are fewer than 4^D of them. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Law Sym
namespace Inward
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r v : V} {D : Nat} {B : Board V}

theorem zero_total (G : Graph V) (B : Board V) : (total G.verts fun u => if B u = 0 then 1 else 0) = zeroCount G B := by
  have go : ∀ xs : List V, (total xs fun u => if B u = 0 then 1 else 0) = (xs.filter fun v => decide (B v = 0)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      show (if B x = 0 then 1 else 0) + total xs _ = _
      rw [ih]
      by_cases h : B x = 0 <;> simp [h]; omega
  exact go G.verts

/-- What `v` holds after settling. -/
theorem settle_sum (c : Connected G) (v : V) (le : ∀ x, dst c v x ≤ D) (B : Board V) :
    ∃ E, In c v B E ∧ wt G c D v B + 2 ^ D ≤ 2 ^ D * E v + shade c D v := by
  obtain ⟨E, i, one⟩ := settle c v B
  refine ⟨E, i, ?_⟩
  rw [← i.weight le]
  have vv : dst c v v = 0 := Nat.le_zero.mp ((Prepub.Demand.metric c v v).2 _ (.refl _))
  have p : (total G.verts fun x => E x * 2 ^ (D - dst c v x) + if x = v then 2 ^ D else 0) ≤
      total G.verts fun x => (if x = v then 2 ^ D * E v else 0) + 2 ^ (D - dst c v x) := by
    refine total_le_total fun x _ => ?_
    by_cases h : x = v
    · subst h; simp [vv, Nat.mul_comm]
    · have := Nat.mul_le_mul_right (2 ^ (D - dst c v x)) (one x h)
      simp only [h, ite_false]; omega
  rw [total_add, total_add, total_ite_eq G.nodup (G.complete v), total_ite_eq G.nodup (G.complete v)] at p
  exact p

/-- **Gain cap.** If `2^(D+d)` is less than (empty sites) + (price excess) + 2, a vertex at distance `d` gathers less than `2^d`. -/
theorem gain (c : Connected G) (le : ∀ x y, dst c x y ≤ D) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (v : V) (big : 2 ^ dst c r v * 2 ^ D < zeroCount G B + (piK G c 1 - G.order) + 2) :
    wt G c D v B + 2 * 2 ^ D ≤ 2 ^ D * 2 ^ dst c r v + shade c D v := by
  obtain ⟨E, i, s⟩ := settle_sum c v (le v) B
  have few : E v + 1 ≤ 2 ^ dst c r v := Nat.lt_of_not_le fun h => by
    obtain ⟨W, wl, ⟨F, a, f⟩, m⟩ := i.cheap (le v) h
    obtain ⟨F', b, f'⟩ := delivers_of_walkLen G (k := 1) (B := F)
      (GraphPebbling.Core.walkLen_symm (Prepub.Demand.metric c r v).1) (show 1 * 2 ^ dst c r v ≤ F v by omega)
    have := Cheap.dear c sc bad wl ⟨F', reach_trans a b, f'⟩
    omega
  have := Nat.mul_le_mul_left (2 ^ D) few
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- Weight of the empty sites seen from `v`. -/
noncomputable def gap (c : Connected G) (D : Nat) (v : V) (B : Board V) : Nat :=
  total G.verts fun u => if B u = 0 then 2 ^ (D - dst c v u) else 0

/-- **The crowding law.** Near the root, the empty sites weigh more than two each on average. -/
theorem crowding (c : Connected G) (le : ∀ x y, dst c x y ≤ D) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (v : V) (big : 2 ^ dst c r v * 2 ^ D < zeroCount G B + (piK G c 1 - G.order) + 2) :
    2 * zeroCount G B + 2 * (piK G c 1 - G.order) + 1 + 2 * 2 ^ D ≤ gap c D v B + 2 ^ D * 2 ^ dst c r v := by
  have g := gain c le sc bad v big
  have p : (total G.verts fun u => B u + 2 ^ (D - dst c v u) + if B u = 0 then 1 else 0) ≤
      total G.verts fun u => B u * 2 ^ (D - dst c v u) + 1 + if B u = 0 then 2 ^ (D - dst c v u) else 0 := by
    refine total_le_total fun u _ => ?_
    have m1 : 1 ≤ 2 ^ (D - dst c v u) := Nat.pow_pos (by decide)
    generalize 2 ^ (D - dst c v u) = m at m1 ⊢
    by_cases h : B u = 0
    · simp [h]; omega
    · simp only [h, ite_false, Nat.add_zero]
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp m1)
      rw [hb, hq, Nat.succ_mul_succ]; omega
  rw [total_add, total_add, total_add, total_add, total_const] at p
  have z := zero_total G B
  rw [z] at p
  have s := support_zero_sum G B
  have o := Chain.order_le G c r
  have e : G.verts.length = G.order := rfl
  change mass G B + shade c D v + zeroCount G B ≤ wt G c D v B + G.verts.length * 1 + gap c D v B at p
  omega

/-- At the root. -/
theorem crowded_root (c : Connected G) (le : ∀ x y, dst c x y ≤ D) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (big : 2 ^ D < zeroCount G B + (piK G c 1 - G.order) + 2) :
    2 * zeroCount G B + 2 * (piK G c 1 - G.order) + 1 + 2 ^ D ≤ gap c D r B := by
  have rr : dst c r r = 0 := Nat.le_zero.mp ((Prepub.Demand.metric c r r).2 _ (.refl _))
  have := crowding c le sc bad r (by rw [rr]; omega)
  rw [rr] at this; omega

/-- Summing the gain caps over all vertices. -/
theorem spread_each (c : Connected G) (tr : TransitiveAt G r) (cap : V → Nat)
    (each : ∀ v, wt G c D v B + 2 * 2 ^ D ≤ 2 ^ D * cap v + shade c D v) :
    shade c D r * mass G B + 2 * (G.order * 2 ^ D) ≤ 2 ^ D * total G.verts cap + G.order * shade c D r := by
  have all := total_le_total (xs := G.verts) fun v _ => (by
    have b : shade c D v = shade c D r := same c tr (fun k => 2 ^ (D - k)) v
    have := each v; rw [b] at this; exact this : wt G c D v B + 2 * 2 ^ D ≤ 2 ^ D * cap v + shade c D r)
  unfold wt at all
  rw [total_add, total_add, total_const, total_const, total_scale_left,
    swap (fun (v u : V) => B u * 2 ^ (D - dst c v u))] at all
  have e : (total G.verts fun u => total G.verts fun v => B u * 2 ^ (D - dst c v u)) = shade c D r * mass G B := by
    unfold mass; rw [← total_scale_left]
    refine total_congr fun u _ => ?_
    rw [total_scale_left, Nat.mul_comm]
    refine congrArg (· * B u) (Eq.trans (total_congr fun v _ => ?_) (same c tr (fun k => 2 ^ (D - k)) u))
    rw [dst_symm]
  rw [e] at all
  have o : G.verts.length = G.order := rfl
  rw [o] at all
  rw [show 2 * (G.order * 2 ^ D) = G.order * (2 * 2 ^ D) by ac_rfl]
  exact all

/-- **Half the empty sites.** A losing board has (empty sites) + (price excess) + 2 at most `4^D`. -/
theorem half (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    zeroCount G B + (piK G c 1 - G.order) + 2 ≤ 4 ^ D := by
  apply Nat.le_of_not_lt; intro big
  have a := spread_each c tr (fun v => 2 ^ dst c r v) fun v => gain c le sc bad v (Nat.lt_of_le_of_lt (by
    rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le r v))) big)
  change _ ≤ 2 ^ D * reach c r + _ at a
  have ra := ratio_four c le r
  unfold Ratio at ra
  have p : 0 < G.order * 2 ^ D := Nat.mul_pos (order_pos G r) (Nat.pow_pos (by decide))
  have f : shade c D r * mass G B < shade c D r * (4 ^ D + G.order) := by
    rw [Nat.mul_add, Nat.mul_comm _ (4 ^ D), Nat.mul_comm _ G.order]; omega
  have := Nat.lt_of_mul_lt_mul_left f
  have s := support_zero_sum G B
  have o := Chain.order_le G c r
  omega

/-- Connectivity plus price excess at least `4^D - 1` forces two-pebbling. -/
theorem by_half (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) {k : Nat} (conn : IsKConnected G k)
    (big : 4 ^ D ≤ k + (piK G c 1 - G.order) + 1) : HasGlobal2PP G c := by
  refine (one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => ?_
  have a := half c tr le sc bad
  have z := (TenNext.ordinary_holes c conn sc bad).1
  omega

/-- **Every diameter: `2 * degree + 7 ≥ 3 * 4^D` forces two-pebbling.** Half of `Law.degree`. -/
theorem half_degree (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (deg : 3 * 4 ^ D ≤ 2 * TenAtoms.width G r + 5) : HasGlobal2PP G c := by
  have w := TenNext.width_le_order G r
  have four : 4 ≤ 4 ^ D := Nat.pow_le_pow_right (by decide : 0 < 4) D1
  exact by_half c tr le (TenAtoms.connected_of_width c tr (k := 4 ^ D - 1) (by omega) (by omega)) (by omega)

/-- Weight above two of the sites other than the root. -/
noncomputable def near (c : Connected G) (D : Nat) (r : V) : Nat :=
  total G.verts fun u => if u = r then 0 else 2 ^ (D - dst c r u) - 2

/-- **Dear graphs.** If the price exceeds the order by at least `2^D - 2` and by enough to cover the near weight,
two-pebbling holds. Every diameter, no degree or order condition. -/
theorem dear_graph (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (conn : IsKConnected G 1) (x1 : 2 ^ D ≤ piK G c 1 - G.order + 2) (x2 : near c D r ≤ 2 * (piK G c 1 - G.order) + 2) :
    HasGlobal2PP G c := by
  refine (one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => ?_
  have z := (TenNext.ordinary_holes c conn sc bad).1
  have a := crowded_root c le sc bad (by omega)
  have rr : dst c r r = 0 := Nat.le_zero.mp ((Prepub.Demand.metric c r r).2 _ (.refl _))
  have two : 2 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 0 < 2) D1
  have p : gap c D r B ≤ total G.verts fun u => (2 * (if B u = 0 then 1 else 0) + (if u = r then 2 ^ D - 2 else 0)) +
      (if u = r then 0 else 2 ^ (D - dst c r u) - 2) := by
    refine total_le_total fun u _ => ?_
    by_cases h : u = r
    · subst h; by_cases k : B u = 0 <;> simp [k, rr]; omega
    · by_cases k : B u = 0 <;> simp [k, h]; omega
  rw [total_add, total_add, total_scale_left, total_ite_eq G.nodup (G.complete r)] at p
  have ze := zero_total G B
  rw [ze] at p
  change _ ≤ _ + near c D r at p
  omega
/-- **Diameter three.** With at least `7 - (price excess)` empty sites, a losing board has
`2 * (empty neighbours of the root) ≥ (empty sites at distance three) + 2 * (price excess) + 3`. -/
theorem three_board (c : Connected G) (le : ∀ x y, dst c x y ≤ 3) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (big : 7 ≤ zeroCount G B + (piK G c 1 - G.order)) :
    (total G.verts fun u => if B u = 0 ∧ dst c r u = 3 then 1 else 0) + 2 * (piK G c 1 - G.order) + 3 ≤
      2 * total G.verts fun u => if B u = 0 ∧ dst c r u = 1 then 1 else 0 := by
  have a := crowded_root c le sc bad (by omega)
  have rr : dst c r r = 0 := Nat.le_zero.mp ((Prepub.Demand.metric c r r).2 _ (.refl _))
  have p : (total G.verts fun u => (if B u = 0 then 2 ^ (3 - dst c r u) else 0) + if B u = 0 ∧ dst c r u = 3 then 1 else 0) ≤
      total G.verts fun u => (2 * (if B u = 0 then 1 else 0) + (if u = r then 6 else 0)) +
        2 * (if B u = 0 ∧ dst c r u = 1 then 1 else 0) := by
    refine total_le_total fun u _ => ?_
    have d3 := le r u
    by_cases k : B u = 0
    · by_cases h : u = r
      · subst h; simp [k, rr]
      · have d0 : dst c r u ≠ 0 := fun e => h (dst_zero c e)
        obtain e | e | e : dst c r u = 1 ∨ dst c r u = 2 ∨ dst c r u = 3 := by omega
        all_goals simp [k, h, e]
    · simp [k]
  rw [total_add, total_add, total_add, total_scale_left, total_scale_left, total_ite_eq G.nodup (G.complete r), zero_total] at p
  change gap c 3 r B + _ ≤ _ at p
  omega

/-- **Diameter three, dear graphs.** Price at least order + 6 and at least order + degree - 1 forces two-pebbling. -/
theorem three_dear (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ 3) (conn : IsKConnected G 1)
    (x1 : G.order + 6 ≤ piK G c 1)
    (x2 : G.order + (total G.verts fun u => if dst c r u = 1 then 1 else 0) ≤ piK G c 1 + 1) : HasGlobal2PP G c := by
  refine dear_graph c tr le (by omega) conn (by omega) ?_
  have p : near c 3 r ≤ total G.verts fun u => 2 * (if dst c r u = 1 then 1 else 0) := by
    refine total_le_total fun u _ => ?_
    have d3 := le r u
    by_cases h : u = r
    · simp [h]
    · have d0 : dst c r u ≠ 0 := fun e => h (dst_zero c e)
      obtain e | e | e : dst c r u = 1 ∨ dst c r u = 2 ∨ dst c r u = 3 := by omega
      all_goals simp [h, e]
  rw [total_scale_left] at p
  omega
end Inward
#print axioms Inward.three_board
#print axioms Inward.three_dear
#print axioms Inward.crowding
#print axioms Inward.half
#print axioms Inward.by_half
#print axioms Inward.half_degree
#print axioms Inward.dear_graph
