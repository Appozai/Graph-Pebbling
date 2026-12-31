import Few
/- **Failing boards with one or two piles.** Pushing pebbles from large piles into empty neighbours never creates a pile,
so few-pile failures may be taken packed. There the price, a parity gain and connectivity rule them out. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Law Sym TenNext TenAtoms
namespace Sparse
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r q : V} {D k m : Nat} {B C W : Board V}

/-- Number of piles. -/
noncomputable def pls (G : Graph V) (B : Board V) : Nat := sites G fun v => 2 ≤ B v

/-- A failing threshold board can be packed without creating piles. -/
theorem packed (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    ∃ C, 2 * piK G c 1 + 1 ≤ mass G C + supportSize G C ∧ ¬ Delivers G C r 2 ∧ Packed G C ∧ pls G C ≤ pls G B := by
  induction hn : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases ok : Packed G B
    · exact ⟨B, sc, bad, ok, Nat.le_refl _⟩
    obtain ⟨x, t⟩ := Classical.not_forall.mp ok
    have big : 3 ≤ B x := Classical.byContradiction (fun h => t fun u => (h u).elim)
    obtain ⟨y, u⟩ := Classical.not_forall.mp (show ¬ ∀ y, G.adj x y → 1 ≤ B y from fun h => t fun _ => h)
    have e : G.adj x y := Classical.byContradiction fun h => u fun a => (h a).elim
    have ne : x ≠ y := fun a => G.irrefl _ (a ▸ e)
    have z : B y = 0 := Nat.eq_zero_of_not_pos (fun h => u fun _ => h)
    obtain ⟨C, l, a, b, o⟩ := EccTwo.push e (B := B) (by omega)
    have mm := step_mass G l
    have s : supportSize G B + 1 = supportSize G C := by
      rw [← mass_single G y 1, support_count, support_count]
      unfold mass; rw [← total_add]
      apply total_congr
      intro v _
      by_cases i : v = x
      · subst v; simp [single, ne, show 0 < C x by omega, show 0 < B x by omega]
      by_cases j : v = y
      · subst v; simp [single, z, show C y = 1 by omega]
      simp [single, j, o v i j]
    have fewer : pls G C ≤ pls G B := sites_mono fun v h => by
      by_cases i : v = x
      · subst i; omega
      by_cases j : v = y
      · subst j; omega
      rw [← o v i j]; exact h
    obtain ⟨E, h1, h2, h3, h4⟩ := ih _ (show mass G C < n by omega) (B := C) (by omega)
      (fun ⟨E, h, w⟩ => bad ⟨E, reach_head l h, w⟩) rfl
    exact ⟨E, h1, h2, h3, Nat.le_trans h4 fewer⟩

/-- Pebbles above one per occupied site are carried by the piles. -/
theorem big_pile (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (low : ∀ q, B q ≤ m + 1) : 2 * (zeroCount G B + (piK G c 1 - G.order)) + 1 ≤ pls G B * m := by
  classical
  have each : ∀ v, B v ≤ (if 0 < B v then 1 else 0) + (if 2 ≤ B v then 1 else 0) * m := fun v => by
    have a := low v
    by_cases k : 2 ≤ B v
    · rw [ite_eq_left k, ite_eq_left (by omega)]; omega
    · rw [ite_eq_right k]; split <;> omega
  have t := total_le_total (xs := G.verts) fun v _ => each v
  rw [total_add, scale_right] at t
  have s := support_zero_sum G B
  have o : ∀ v : V, G.order ≤ piK G c 1 := fun v => Chain.order_le G c v
  have sup : supportSize G B = total G.verts fun v => if 0 < B v then 1 else 0 := support_count G B
  have e : pls G B = total G.verts fun v => if 2 ≤ B v then 1 else 0 := by
    unfold pls sites; exact total_congr fun v _ => by by_cases k : 2 ≤ B v <;> simp [k]
  have mb : mass G B = total G.verts B := rfl
  by_cases ne : Nonempty V
  · obtain ⟨v⟩ := ne
    have := o v
    rw [e]; omega
  · have em : G.verts = [] := by
      cases h : G.verts with
      | nil => rfl
      | cons x _ => exact (ne ⟨x⟩).elim
    have z1 : mass G B = 0 := by rw [mb, em]; rfl
    have z2 : supportSize G B = 0 := by rw [sup, em]; rfl
    omega

/-- A large packed pile delivers one pebble through an occupied neighbour, saving one pebble. -/
theorem near_pile (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (p : Packed G B) (three : 3 ≤ B q) (big : 2 ^ dst c q r ≤ B q + 2) :
    ∃ u, u ≠ q ∧ leBoard (addBoard (single q (2 ^ dst c q r - 2)) (single u 1)) B ∧
      Solves G (addBoard (single q (2 ^ dst c q r - 2)) (single u 1)) r ∧ 2 ≤ 2 ^ dst c q r := by
  have root := root_empty c sc bad
  have w := (Prepub.Demand.metric c q r).1
  change WalkLen G q r (dst c q r) at w
  revert big w
  generalize dst c q r = l
  intro big w
  cases w with
  | refl => omega
  | @step _ u _ d e w =>
    have ne : u ≠ q := fun i => G.irrefl q (i ▸ e)
    have pos : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
    have dbl : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    refine ⟨u, ne, fun v => ?_, ?_, by omega⟩
    · by_cases i : v = q
      · subst i; simp [addBoard, single, Ne.symm ne]; omega
      by_cases j : v = u
      · subst j; simpa [addBoard, single, i] using p q three v e
      simp [addBoard, single, i, j]
    · rw [dbl, show 2 * 2 ^ d - 2 = 2 * (2 ^ d - 1) by omega]
      obtain ⟨E, h, f⟩ := delivers_plus (move_one (k := 2 ^ d - 1) e (Seven.lone q _)) (Seven.lone u 1)
      obtain ⟨F, h', f'⟩ := delivers_of_walkLen G (B := E) (k := 1) w (by omega)
      exact ⟨F, reach_trans h h', f'⟩

/-- So on a packed failing board every pile is small, or the empty sites are few. -/
theorem pile_cap (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (p : Packed G B) (three : 3 ≤ B q) (big : 2 ^ dst c q r ≤ B q + 2) :
    zeroCount G B + (piK G c 1 - G.order) + 3 ≤ 2 ^ dst c q r := by
  obtain ⟨u, _, le, win, two⟩ := near_pile c sc bad p three big
  have a := Cheap.dear c sc bad le win
  rw [mass_add, mass_single, mass_single] at a
  omega

theorem zero_pos (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    1 ≤ zeroCount G B := by
  have root := root_empty c sc bad
  rw [Cut.zeros, ← sites_eq (G := G) r]
  exact sites_mono fun v h => h ▸ root

/-- **Two piles.** With connectivity `k` and `2^D ≤ k + x + 2`, every failing board has at least three piles. -/
theorem two (c : Connected G) (conn : IsKConnected G k) (le : ∀ x y, dst c x y ≤ D)
    (high : 2 ^ D ≤ k + (piK G c 1 - G.order) + 2)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) : 3 ≤ pls G B := by
  apply Nat.le_of_not_lt; intro few
  obtain ⟨C, s, f, p, l⟩ := packed c sc bad
  have z := (ordinary_holes c conn s f).1
  have z1 := zero_pos c s f
  apply Classical.byContradiction; intro _
  let t := zeroCount G C + (piK G c 1 - G.order)
  have ex : ∃ q, t + 2 ≤ C q := Classical.byContradiction fun no => by
    have a := big_pile (m := t) c s fun q => Nat.le_of_not_lt fun h => no ⟨q, h⟩
    have b := Nat.mul_le_mul_right t (show pls G C ≤ 2 by omega)
    change 2 * t + 1 ≤ _ at a
    omega
  obtain ⟨q, h⟩ := ex
  have pw : 2 ^ dst c q r ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (le q r)
  have a := pile_cap (q := q) c s f p (by omega) (by omega)
  omega

/-- **Many piles.** In the same range the number of piles times `2^D - 4` exceeds twice `k + x`. -/
theorem many (c : Connected G) (conn : IsKConnected G k) (le : ∀ x y, dst c x y ≤ D) (D3 : 3 ≤ D)
    (high : 2 ^ D ≤ k + (piK G c 1 - G.order) + 2)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    2 * (k + (piK G c 1 - G.order)) + 1 ≤ pls G B * (2 ^ D - 4) := by
  obtain ⟨C, s, f, p, l⟩ := packed c sc bad
  have z := (ordinary_holes c conn s f).1
  have eight : 8 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 0 < 2) D3
  have low : ∀ q, C q ≤ (2 ^ D - 4) + 1 := fun q => Nat.le_of_not_lt fun h => by
    have pw : 2 ^ dst c q r ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (le q r)
    have a := pile_cap (q := q) c s f p (by omega) (by omega)
    omega
  have a := big_pile c s low
  have b := Nat.mul_le_mul_right (2 ^ D - 4) l
  omega

/-! ### One pile -/

/-- With at most one pile, two piles are the same site. -/
theorem pile_unique (one : pls G B ≤ 1) {a b : V} (ha : 2 ≤ B a) (hb : 2 ≤ B b) : a = b := by
  apply Classical.byContradiction; intro ne
  have s := sites_apart (G := G) (p := fun v => v = a) (q := fun v => v = b) fun v i j => ne (i.symm.trans j)
  rw [sites_eq, sites_eq] at s
  have t : sites G (fun v => v = a ∨ v = b) ≤ pls G B := sites_mono fun v h => by
    rcases h with h | h
    · exact h ▸ ha
    · exact h ▸ hb
  omega

/-- Without piles no move is possible. -/
theorem frozen (flat : ∀ v, B v ≤ 1) (h : Reach G B C) : C = B := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨u, _, _, two, _⟩ := s
    rw [ih] at two
    exact absurd (flat u) (by omega)

/-- Mass of a one-pile board. -/
theorem mass_one (one : pls G B ≤ 1) (hq : 2 ≤ B q) : mass G B + 1 = supportSize G B + B q := by
  have h : ∀ v, B v + single q 1 v = (if 0 < B v then 1 else 0) + single q (B q) v := fun v => by
    by_cases i : v = q
    · subst i; rw [ite_eq_left (by omega : 0 < B v)]; simp [single]; omega
    · have : ¬ 2 ≤ B v := fun h => i (pile_unique one h hq)
      simp only [single, ite_eq_right i]; split <;> omega
  have t := total_congr (xs := G.verts) fun v _ => h v
  rw [total_add, total_add] at t
  have a : total G.verts (single q 1) = 1 := mass_single G q 1
  have b : total G.verts (single q (B q)) = B q := mass_single G q (B q)
  rw [a, b] at t
  rw [support_count]; exact t

/-- **Parity gain.** A packed failing board with one pile satisfies `z + x + 4 ≤ 2^D`. -/
theorem one_packed (c : Connected G) (le : ∀ x y, dst c x y ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (p : Packed G B) (one : pls G B ≤ 1) : zeroCount G B + (piK G c 1 - G.order) + 4 ≤ 2 ^ D := by
  classical
  have z1 := zero_pos c sc bad
  let t := zeroCount G B + (piK G c 1 - G.order)
  have ex : ∃ q, 2 * t + 2 ≤ B q := Classical.byContradiction fun no => by
    have a := big_pile (m := 2 * t) c sc fun q => Nat.le_of_not_lt fun h => no ⟨q, h⟩
    have b := Nat.mul_le_mul_right (2 * t) one
    change 2 * t + 1 ≤ _ at a
    omega
  obtain ⟨q, h⟩ := ex
  apply Nat.le_of_not_lt; intro big
  have pw : 2 ^ dst c q r ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (le q r)
  obtain ⟨u, ne, lw, win, two⟩ := near_pile (q := q) c sc bad p (by omega) (by omega)
  have cap := pile_cap (q := q) c sc bad p (by omega) (by omega)
  have a := TenBridge.shortfall c bad lw win
  rw [mass_add, mass_single, mass_single] at a
  have b := piRooted_le_piK G c r 1
  have s := support_zero_sum G B
  have o := Chain.order_le G c r
  have mo := mass_one one (q := q) (by omega)
  have root := root_empty c sc bad
  have even : B q % 2 = 0 := by omega
  have evp : 2 ^ dst c q r % 2 = 0 := by
    cases hd : dst c q r with
    | zero => rw [hd] at two; omega
    | succ n => rw [Nat.pow_succ]; omega
  have blk : 1 ≤ sites G (TenBridge.Blocked G r (TenBridge.leftOver B
      (addBoard (single q (2 ^ dst c q r - 2)) (single u 1)))) := by
    refine Nat.le_trans (Nat.le_of_eq (sites_eq (G := G) q).symm) (sites_mono fun v i => ?_)
    subst i
    refine ⟨fun i => by subst i; omega, ?_, ?_⟩
    · simp [TenBridge.leftOver, addBoard, single, Ne.symm ne]; omega
    · rintro ⟨E, h, f⟩
      have flat : ∀ w, TenBridge.clearPile (TenBridge.leftOver B
          (addBoard (single v (2 ^ dst c v r - 2)) (single u 1))) v w ≤ 1 := fun w => by
        by_cases i : w = v
        · simp [TenBridge.clearPile, i]
        · have : ¬ 2 ≤ B w := fun h => i (pile_unique one h (by omega))
          simp only [TenBridge.clearPile, ite_eq_right i, TenBridge.leftOver]; omega
      rw [frozen flat h] at f
      simp [TenBridge.clearPile] at f
  omega

/-- Sites joined to `r` by at most `n` steps through occupied sites. -/
def Near (G : Graph V) (B : Board V) (r : V) : Nat → V → Prop
  | 0, v => v = r
  | n + 1, v => Near G B r n v ∨ (1 ≤ B v ∧ ∃ a, G.adj v a ∧ Near G B r n a)

/-- An occupied route carries a pebble for one pair at its start and one pebble at each site on it. -/
theorem carry : ∀ n, ∀ v, v ≠ r → Near G B r n v →
    ∃ W, Solves G W r ∧ W v ≤ 2 ∧ (∀ x, x ≠ v → W x ≤ 1) ∧ ∀ x, x ≠ v → 1 ≤ W x → 1 ≤ B x ∧ Near G B r n x
  | 0, v, ne, h => (ne h).elim
  | n + 1, v, ne, h => by
    by_cases old : Near G B r n v
    · obtain ⟨W, a, b, d, e⟩ := carry n v ne old
      exact ⟨W, a, b, d, fun x i j => ⟨(e x i j).1, .inl (e x i j).2⟩⟩
    rcases h with h | ⟨_, a, va, na⟩
    · exact (old h).elim
    by_cases ar : a = r
    · subst ar
      refine ⟨single v 2, near_two va (Seven.lone v 2), by simp [single], fun x i => by simp [single, i], fun x i j => ?_⟩
      simp [single, i] at j
    have av : a ≠ v := fun i => old (i ▸ na)
    obtain ⟨W, win, w2, w1, ws⟩ := carry n a ar na
    have wv : W v = 0 := Nat.eq_zero_of_not_pos fun h => old (ws v (Ne.symm av) h).2
    have occ : 1 ≤ W a → 1 ≤ B a := fun _ => by
      cases n with
      | zero => exact (ar na).elim
      | succ n =>
        clear w2 w1 ws win wv old
        induction n with
        | zero =>
          rcases na with i | i
          · exact (ar i).elim
          · exact i.1
        | succ n ih =>
          rcases na with i | i
          · exact ih i
          · exact i.1
    let U : Board V := fun x => if x = v then 2 else if x = a then W a - 1 else W x
    refine ⟨U, ?_, by simp [U], fun x i => ?_, fun x i j => ?_⟩
    · obtain ⟨X, st, x1, x2, x3⟩ := EccTwo.push va (B := U) (by simp [U])
      have cov : leBoard W X := fun x => by
        by_cases i : x = v
        · rw [i, wv]; omega
        by_cases j : x = a
        · subst j
          have : U x = W x - 1 := by simp [U, i]
          omega
        · rw [x3 x i j]; simp [U, i, j]
      obtain ⟨E, h, f⟩ := delivers_mono G cov win
      exact ⟨E, reach_head st h, f⟩
    · by_cases j : x = a
      · subst j; simp [U, i]; omega
      · simpa [U, i, j] using w1 x j
    · by_cases l : x = a
      · subst l
        have : U x = W x - 1 := by simp [U, i]
        exact ⟨occ (by omega), .inl na⟩
      · have : U x = W x := by simp [U, i, l]
        have h := ws x l (by omega)
        exact ⟨h.1, .inl h.2⟩

theorem near_mono {n : Nat} {v : V} (h : Near G B r 0 v) : Near G B r n v := by
  induction n with
  | zero => exact h
  | succ n ih => exact .inl ih

/-- A walk avoiding the empty sites other than `r`. -/
theorem near_walk {S : List V} (occ : ∀ v, v ∉ S → v ≠ r → 1 ≤ B v) {u w : V} (h : WalkAvoid G S u w) (e : w = r) :
    ∃ n, Near G B r n u := by
  induction h with
  | refl => exact ⟨0, e⟩
  | @step u v w a b _ ih =>
    obtain ⟨n, i⟩ := ih e
    by_cases j : u = r
    · exact ⟨0, j⟩
    · exact ⟨n + 1, .inr ⟨occ u a j, v, b, i⟩⟩

/-- **Open road.** If the empty sites number at most the connectivity, a one-pile failing board has `2 (z + x) < 2^D`. -/
theorem road (c : Connected G) (conn : IsKConnected G k) (le : ∀ x y, dst c x y ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (one : pls G B ≤ 1) (open' : zeroCount G B ≤ k) : 2 * (zeroCount G B + (piK G c 1 - G.order)) < 2 ^ D := by
  classical
  have z1 := zero_pos c sc bad
  have root := root_empty c sc bad
  let t := zeroCount G B + (piK G c 1 - G.order)
  have ex : ∃ q, 2 * t + 2 ≤ B q := Classical.byContradiction fun no => by
    have a := big_pile (m := 2 * t) c sc fun q => Nat.le_of_not_lt fun h => no ⟨q, h⟩
    have b := Nat.mul_le_mul_right (2 * t) one
    change 2 * t + 1 ≤ _ at a
    omega
  obtain ⟨q, h⟩ := ex
  have qr : q ≠ r := fun i => by subst i; omega
  let S : List V := (G.verts.filter fun v => decide (B v = 0)).erase r
  have len : S.length < k := by
    have m : r ∈ G.verts.filter fun v => decide (B v = 0) := List.mem_filter.mpr ⟨G.complete r, decide_eq_true root⟩
    have e := List.length_erase_of_mem m
    have : zeroCount G B = (G.verts.filter fun v => decide (B v = 0)).length := rfl
    change ((G.verts.filter fun v => decide (B v = 0)).erase r).length < k
    omega
  have nd : (G.verts.filter fun v => decide (B v = 0)).Nodup := nodup_filter _ G.nodup
  have rS : r ∉ S := fun h => (nd.mem_erase_iff.mp h).1 rfl
  have qS : q ∉ S := fun h => by
    have := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase h)).2
    omega
  have occ : ∀ v, v ∉ S → v ≠ r → 1 ≤ B v := fun v a b => Nat.pos_of_ne_zero fun z =>
    a (nd.mem_erase_iff.mpr ⟨b, List.mem_filter.mpr ⟨G.complete v, decide_eq_true z⟩⟩)
  obtain ⟨n, near⟩ := near_walk occ (conn.2 S len q r qS rS) rfl
  obtain ⟨W, win, w2, w1, ws⟩ := carry n q qr near
  have lw : leBoard W B := fun v => by
    by_cases i : v = q
    · subst i; omega
    · have a := w1 v i
      by_cases j : 1 ≤ W v
      · have := (ws v i j).1; omega
      · omega
  apply Nat.lt_of_not_le; intro big
  have pw : 2 ^ dst c q r ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (le q r)
  refine TenBridge.residual_loss bad lw win (delivers_of_walkLen G (k := 1) (Prepub.Demand.metric c q r).1 ?_)
  change 1 * 2 ^ dst c q r ≤ B q - W q
  omega

/-- **One pile.** For diameter bound `D ≥ 3` and connectivity `k` with `2^D ≤ k + x + 4`, a failing board has at least two piles. -/
theorem one (c : Connected G) (conn : IsKConnected G k) (le : ∀ x y, dst c x y ≤ D) (D3 : 3 ≤ D)
    (high : 2 ^ D ≤ k + (piK G c 1 - G.order) + 4)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) : 2 ≤ pls G B := by
  apply Nat.le_of_not_lt; intro few
  obtain ⟨C, s, f, p, l⟩ := packed c sc bad
  have z := (ordinary_holes c conn s f).1
  have eight : 8 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 0 < 2) D3
  have a := one_packed c le s f p (by omega)
  have b := road c conn le s f (by omega) (by omega)
  omega

/-- Any connected graph with distances at most `D`: a failing board with at most two piles gives a packed one
with at most two piles and `z + x + 3 ≤ 2^D`; with one pile, `z + x + 4 ≤ 2^D`. -/
theorem small_case (c : Connected G) (le : ∀ x y, dst c x y ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) (few : pls G B ≤ 2) :
    ∃ C, 2 * piK G c 1 + 1 ≤ mass G C + supportSize G C ∧ ¬ Delivers G C r 2 ∧ Packed G C ∧ pls G C ≤ pls G B ∧
      zeroCount G C + (piK G c 1 - G.order) + 3 ≤ 2 ^ D ∧
      (pls G C ≤ 1 → zeroCount G C + (piK G c 1 - G.order) + 4 ≤ 2 ^ D) := by
  obtain ⟨C, s, f, p, l⟩ := packed c sc bad
  refine ⟨C, s, f, p, l, ?_, one_packed c le s f p⟩
  have z1 := zero_pos c s f
  let t := zeroCount G C + (piK G c 1 - G.order)
  obtain ⟨q, h⟩ : ∃ q, t + 2 ≤ C q := Classical.byContradiction fun no => by
    have a := big_pile (m := t) c s fun q => Nat.le_of_not_lt fun h => no ⟨q, h⟩
    have b := Nat.mul_le_mul_right t (show pls G C ≤ 2 by omega)
    change 2 * t + 1 ≤ _ at a
    omega
  have pw : 2 ^ dst c q r ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (le q r)
  apply Nat.le_of_not_lt; intro big
  have a := pile_cap (q := q) c s f p (by omega) (by omega)
  omega

/-! ### Vertex-transitive graphs of diameter at most three -/

/-- Degree at least four: no failing board has at most one pile. -/
theorem deg_four (c : Connected G) (tr : TransitiveAt G q) (le : ∀ x y, dst c x y ≤ 3) (deg : 5 ≤ width G q)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) : 2 ≤ pls G B :=
  one c (connected_of_width (k := 4) c tr (Nat.le_trans deg (width_le_order G q)) (by omega)) le (by decide) (by omega) sc bad

/-- Degree at least seven: every failing board has at least four piles. -/
theorem deg_seven (c : Connected G) (tr : TransitiveAt G q) (le : ∀ x y, dst c x y ≤ 3) (deg : 8 ≤ width G q)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) : 4 ≤ pls G B := by
  have a := many c (connected_of_width (k := 6) c tr (by have := width_le_order G q; omega) (by omega)) le (by decide)
    (by omega) sc bad
  omega

/-- The class: connected, vertex-transitive, diameter at most three, closed neighbourhoods of size at least `w`. -/
def Class (w : Nat) {V : Type} [DecidableEq V] (G : Graph V) (c : Connected G) : Prop :=
  (∀ r, TransitiveAt G r) ∧ (∀ x y, dst c x y ≤ 3) ∧ ∀ r, w ≤ width G r

/-- Sparse-reduction implication for a class with pile bound `m`: a graph with a failing board has one with at most `m` piles. -/
def Thin (w m : Nat) : Prop := ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G), Class w G c →
  ∀ (r : V) (B : Board V), 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B → ¬ Delivers G B r 2 →
    ∃ (s : V) (C : Board V), 2 * piK G c 1 + 1 ≤ mass G C + supportSize G C ∧ ¬ Delivers G C s 2 ∧ pls G C ≤ m

/-- **Degree at least four reduces to the one-pile sparse-reduction implication at diameter three.** -/
theorem leaf_four : Thin 5 1 ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G), Class 5 G c → HasGlobal2PP G c := by
  refine ⟨fun h V _ G c l r B sc => Classical.byContradiction fun bad => ?_, fun h V _ G c l r B sc bad => (bad (h V G c l r B sc)).elim⟩
  obtain ⟨s, C, sc', bad', few⟩ := h V G c l r B sc bad
  have := deg_four c (l.1 s) l.2.1 (l.2.2 s) sc' bad'
  omega

/-- **Degree at least seven reduces to the three-pile sparse-reduction implication at diameter three.** -/
theorem leaf_seven : Thin 8 3 ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G), Class 8 G c → HasGlobal2PP G c := by
  refine ⟨fun h V _ G c l r B sc => Classical.byContradiction fun bad => ?_, fun h V _ G c l r B sc bad => (bad (h V G c l r B sc)).elim⟩
  obtain ⟨s, C, sc', bad', few⟩ := h V G c l r B sc bad
  have := deg_seven c (l.1 s) l.2.1 (l.2.2 s) sc' bad'
  omega
end Sparse
#print axioms Sparse.two
#print axioms Sparse.small_case
#print axioms Sparse.many
#print axioms Sparse.one
#print axioms Sparse.deg_four
#print axioms Sparse.deg_seven
#print axioms Sparse.leaf_four
#print axioms Sparse.leaf_seven
