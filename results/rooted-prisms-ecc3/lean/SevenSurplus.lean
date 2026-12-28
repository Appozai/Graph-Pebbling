import SevenLock

/-! Surplus bounds, ecc-3 downward-push credit inequality, the exact Block Lemma,
    and the universal elimination of cheap winning sub-boards at surplus >= 2
    on 2-connected graphs of rooted eccentricity at most 3. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 0. Small Core Helpers -/

omit [DecidableEq V] in
theorem total_const_mul (l : List V) (c : Nat) (f : V → Nat) :
    total l (fun v => c * f v) = c * total l f := by
  induction l with
  | nil => simp [total_nil]
  | cons x xs ih => simp [total_cons, ih, Nat.mul_add]

omit [DecidableEq V] in
theorem delivers_of_ge {B : Board V} {t : V} {k₁ k₂ : Nat}
    (h : Delivers G B t k₁) (hle : k₂ ≤ k₁) : Delivers G B t k₂ := by
  obtain ⟨E, hr, hk⟩ := h
  exact ⟨E, hr, Nat.le_trans hle hk⟩

/-! ## 1. Universal Surplus and Sub-Pair Bounds (all graphs) -/

omit [DecidableEq V] in
/-- Generalization of `few_pairs`: at surplus `s` (`p + s ≤ o(B) + P(B)`), every winning
    sub-board of a donor failing 2-delivery has mass at least `P(B) + s + 1`. -/
theorem win_ge_pairs_add_surplus {p s : Nat} {B W : Board V}
    (up : HasRootedUpper G r 1 p) (fail : ¬ Delivers G B r 2)
    (sur : p + s ≤ oddCount G B + pairSum G B)
    (le : leBoard W B) (win : Solves G W r) :
    pairSum G B + s + 1 ≤ mass G W := by
  have hlt := light up le win fail
  have hmass := mass_eq_two_pairSum_add_odd G B
  omega

omit [DecidableEq V] in
/-- Any sub-multiset of pairs `F` with `2 * |F| + s ≥ P(B)` already solves `(G, r)`
    together with the odd pebbles of `B`. -/
theorem subpairs_solve {p s : Nat} {B F : Board V}
    (up : HasRootedUpper G r 1 p)
    (sur : p + s ≤ oddCount G B + pairSum G B)
    (enough : pairSum G B ≤ 2 * mass G F + s) :
    Solves G (addBoard (fun v => B v % 2) (fun v => 2 * F v)) r := by
  apply up
  rw [mass_add]
  have hodd : mass G (fun v => B v % 2) = oddCount G B := by
    unfold mass oddCount
    rw [filter_len_eq_total_prop]
    apply total_congr
    intro v _
    by_cases h : B v % 2 = 1 <;> simp [h] <;> omega
  have h2 : mass G (fun v => 2 * F v) = 2 * mass G F := by
    unfold mass
    exact total_const_mul G.verts 2 F
  omega

omit [DecidableEq V] in
/-- When `F ≤ ⌊B/2⌋` has `2 * |F| ≤ P(B) - s + 1`, any winning sub-board `W` inside
    `1_O + 2F` must draw at least `2s` pebbles beyond `2F` (hence at least `2s` odd pebbles). -/
theorem subpairs_odd_usage {p s : Nat} {B F W : Board V}
    (up : HasRootedUpper G r 1 p) (fail : ¬ Delivers G B r 2)
    (sur : p + s ≤ oddCount G B + pairSum G B)
    (leF : leBoard F (halfFloor B))
    (leW : leBoard W (addBoard (fun v => B v % 2) (fun v => 2 * F v)))
    (win : Solves G W r)
    (smallF : 2 * mass G F + s ≤ pairSum G B + 1) :
    2 * mass G F + 2 * s ≤ mass G W ∧
    2 * s ≤ mass G (fun v => W v - 2 * F v) := by
  have leWB : leBoard W B := fun v => by
    have h1 : W v ≤ B v % 2 + 2 * F v := leW v
    have h2 : F v ≤ B v / 2 := leF v
    omega
  have hw := win_ge_pairs_add_surplus up fail sur leWB win
  have hsub : mass G W ≤ mass G (fun v => W v - 2 * F v) + 2 * mass G F := by
    have h2 : mass G (fun v => 2 * F v) = 2 * mass G F := total_const_mul G.verts 2 F
    rw [← h2, ← mass_add]
    apply mass_mono
    intro v
    change W v ≤ (W v - 2 * F v) + 2 * F v
    omega
  exact ⟨by omega, by omega⟩

/-! ## 2. Basic Graph / Total Helpers for Layer Accounting -/

/-- Count of vertices in `G` with even pebble count in `B`. -/
def evenCount (G : Graph V) (B : Board V) : Nat :=
  total G.verts (fun v => if B v % 2 = 0 then 1 else 0)

omit [DecidableEq V] in
theorem evenCount_eq (G : Graph V) (B : Board V) :
    evenCount G B = zeroCount G B + evenPileCount G B := by
  unfold evenCount zeroCount evenPileCount
  rw [filter_len_eq_total_prop, filter_len_eq_total_prop, ← total_add]
  apply total_congr
  intro v _
  by_cases h0 : B v = 0
  · simp [h0]
  by_cases he : B v % 2 = 0
  · have h2 : 2 ≤ B v := by omega
    simp [h0, he, h2]
  · simp [h0, he]

omit [DecidableEq V] in
theorem evenCount_add_oddCount (G : Graph V) (B : Board V) :
    evenCount G B + oddCount G B = G.order := by
  rw [evenCount_eq]
  have := odd_zero_evenPile_sum G B
  omega

omit [DecidableEq V] in
theorem total_sum_fiber {α : Type} [DecidableEq α] (l : List V) (m : List α)
    (hm : m.Nodup) (f : V → α) (w : V → Nat) (P : V → Prop) [DecidablePred P]
    (hmem : ∀ v, v ∈ l → P v → f v ∈ m) :
    total m (fun a => total l (fun v => if P v ∧ f v = a then w v else 0)) =
    total l (fun v => if P v then w v else 0) := by
  induction l with
  | nil =>
    simp only [total_nil]
    exact total_zero_of_all_zero fun _ _ => rfl
  | cons x xs ih =>
    simp only [total_cons]
    have h1 : total m (fun a => (if P x ∧ f x = a then w x else 0) +
        total xs (fun v => if P v ∧ f v = a then w v else 0)) =
        total m (fun a => if P x ∧ f x = a then w x else 0) +
        total m (fun a => total xs (fun v => if P v ∧ f v = a then w v else 0)) :=
      total_add m _ _
    rw [h1, ih (fun v hv hp => hmem v (List.mem_cons_of_mem _ hv) hp)]
    congr 1
    by_cases hp : P x
    · have hx : f x ∈ m := hmem x List.mem_cons_self hp
      have hcon : total m (fun a => if P x ∧ f x = a then w x else 0) =
          total m (fun a => if a = f x then w x else 0) :=
        total_congr fun a _ => by by_cases h : a = f x <;> simp [hp, h, Eq.comm]
      rw [hcon, total_ite_eq hm hx (w x)]
      simp [hp]
    · simp [hp]
      exact total_zero_of_all_zero fun _ _ => rfl

/-- Injectivity bound on `G.verts`: if `g` maps `{v : P v}` injectively into `{u : Q u}`,
    then `#{v : P v} ≤ #{u : Q u}`. -/
theorem count_le_of_inj (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (g : V → V) (hQ : ∀ v, P v → Q (g v))
    (hinj : ∀ v₁ v₂, P v₁ → P v₂ → g v₁ = g v₂ → v₁ = v₂) :
    total G.verts (fun v => if P v then 1 else 0) ≤
    total G.verts (fun u => if Q u then 1 else 0) := by
  rw [← total_sum_fiber G.verts G.verts G.nodup g (fun _ => 1) P (fun v _ _ => G.complete (g v))]
  apply total_le_total
  intro u _
  by_cases hqu : Q u
  · simp only [hqu, ↓reduceIte]
    by_cases hex : ∃ v, P v ∧ g v = u
    · obtain ⟨v₀, hp0, hg0⟩ := hex
      have hle : total G.verts (fun v => if P v ∧ g v = u then 1 else 0) ≤
          total G.verts (fun v => if v = v₀ then 1 else 0) := by
        apply total_le_total
        intro v _
        by_cases h : P v ∧ g v = u
        · have veq : v = v₀ := hinj v v₀ h.1 hp0 (h.2.trans hg0.symm)
          subst veq
          simp only [↓reduceIte, h.1, h.2, and_self, Nat.le_refl]
        · simp [h]
      rw [total_ite_eq G.nodup (G.complete v₀) 1] at hle
      exact hle
    · have hz : total G.verts (fun v => if P v ∧ g v = u then 1 else 0) = 0 :=
        total_zero_of_all_zero fun v _ => by
          by_cases h : P v ∧ g v = u
          · exact (hex ⟨v, h⟩).elim
          · simp [h]
      omega
  · simp only [hqu, ↓reduceIte]
    have hz : total G.verts (fun v => if P v ∧ g v = u then 1 else 0) = 0 :=
      total_zero_of_all_zero fun v _ => by
        by_cases h : P v ∧ g v = u
        · exact (hqu (h.2 ▸ hQ v h.1)).elim
        · simp [h]
    omega

/-! ## 3. Downward Push Delivery & Exact Ecc-3 Credit Inequality -/

/-- Pushing a list of disjoint vertex boards together. -/
theorem delivers_sum_list (l : List V) (hnd : l.Nodup)
    (F : V → Board V) (k : V → Nat) (t : V)
    (hdel : ∀ v, v ∈ l → Delivers G (F v) t (k v)) :
    Delivers G (fun u => total l (fun v => F v u)) t (total l k) := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0, .refl _, by simp⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have h1 := hdel x List.mem_cons_self
    have h2 := ih hnd.2 (fun v hv => hdel v (List.mem_cons_of_mem _ hv))
    have hsum := plus h1 h2
    have heqB : addBoard (F x) (fun u => total xs (fun v => F v u)) =
        (fun u => total (x :: xs) (fun v => F v u)) := by
      funext u; simp [addBoard, total_cons]
    have heqK : k x + total xs k = total (x :: xs) k := by simp [total_cons]
    rwa [heqB, heqK] at hsum

/-- Sum of `B x / 2` pushed from `D_3` vertices assigned to `a` under `p3`. -/
def recv3 (G : Graph V) (L : Levels G r) (B : Board V) (p3 : V → V) (a : V) : Nat :=
  total G.verts (fun x => if L.d x = 3 ∧ p3 x = a then B x / 2 else 0)

/-- Content of a `D_2` vertex `a` after receiving pairs from `D_3`. -/
def content (G : Graph V) (L : Levels G r) (B : Board V) (p3 : V → V) (a : V) : Nat :=
  B a + recv3 G L B p3 a

/-- Sum of `content a / 2` pushed from `D_2` vertices assigned to `u` under `p2`. -/
def recv2 (G : Graph V) (L : Levels G r) (B : Board V) (p3 p2 : V → V) (u : V) : Nat :=
  total G.verts (fun a => if L.d a = 2 ∧ p2 a = u then content G L B p3 a / 2 else 0)

/-- Pushing pairs from `D_3` to `a` (plus `B a`) delivers `content a` to `a` using only `a`
    and its assigned `D_3` vertices. -/
theorem delivers_content (L : Levels G r) (B : Board V) (p3 : V → V)
    (hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2)
    {a : V} :
    Delivers G
      (addBoard (single a (B a))
        (fun v => if L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0))
      a (content G L B p3 a) := by
  have hrecv : Delivers G
      (fun v => total G.verts (fun x =>
        (if L.d x = 3 ∧ p3 x = a then single x (2 * (B x / 2)) else fun _ => 0) v))
      a (recv3 G L B p3 a) := by
    unfold recv3
    refine delivers_sum_list G.verts G.nodup
      (fun x => if L.d x = 3 ∧ p3 x = a then single x (2 * (B x / 2)) else fun _ => 0)
      (fun x => if L.d x = 3 ∧ p3 x = a then B x / 2 else 0) a ?_
    intro x _
    by_cases h : L.d x = 3 ∧ p3 x = a
    · simp only [h, and_self, ↓reduceIte]
      have hadj : G.adj x a := h.2 ▸ (hp3 x h.1).1
      exact parcel hadj (B x / 2)
    · simp only [h, ↓reduceIte]
      exact ⟨fun _ => 0, .refl _, Nat.zero_le _⟩
  have heq : (fun v => total G.verts (fun x =>
      (if L.d x = 3 ∧ p3 x = a then single x (2 * (B x / 2)) else fun _ => 0) v)) =
      (fun v => if L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0) := by
    funext v
    have hcon : total G.verts (fun x =>
        (if L.d x = 3 ∧ p3 x = a then single x (2 * (B x / 2)) else fun _ => 0) v) =
        total G.verts (fun x => if x = v then (if L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0) else 0) := by
      apply total_congr
      intro x _
      by_cases hxv : x = v
      · subst hxv
        by_cases h : L.d x = 3 ∧ p3 x = a <;> simp [h, single]
      · by_cases h : L.d x = 3 ∧ p3 x = a <;> simp [h, hxv, single, Ne.symm hxv]
    rw [hcon, total_ite_eq G.nodup (G.complete v)]
  rw [heq] at hrecv
  exact plus (self (B a)) hrecv

/-- Full downward push from `D_3 → D_2 → D_1 → r` delivers `∑_{u ∈ D_1} (B u + recv2 u) / 2` to `r`. -/
theorem delivers_downward_push (L : Levels G r) (B : Board V) (p3 p2 : V → V)
    (hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2)
    (hp2 : ∀ a, L.d a = 2 → G.adj a (p2 a) ∧ L.d (p2 a) = 1) :
    Delivers G B r
      (total G.verts (fun u => if L.d u = 1 then (B u + recv2 G L B p3 p2 u) / 2 else 0)) := by
  let block2 : V → Board V := fun a =>
    if L.d a = 2 then
      addBoard (single a (B a))
        (fun v => if L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0)
    else fun _ => 0
  let block1 : V → Board V := fun u =>
    if L.d u = 1 then
      addBoard (single u (B u))
        (fun v => total G.verts (fun a => if L.d a = 2 ∧ p2 a = u then block2 a v else 0))
    else fun _ => 0
  have hdel1 : ∀ u, u ∈ G.verts →
      Delivers G (block1 u) r (if L.d u = 1 then (B u + recv2 G L B p3 p2 u) / 2 else 0) := by
    intro u _
    by_cases hu : L.d u = 1
    · simp only [block1, hu, ↓reduceIte]
      have hru : G.adj u r := by
        have hw := L.walks u
        rw [hu] at hw
        cases hw with
        | step adj rest =>
          cases rest with
          | refl => exact adj
      have hsub : Delivers G
          (fun v => total G.verts (fun a =>
            (if L.d a = 2 ∧ p2 a = u then block2 a else fun _ => 0) v))
          u (recv2 G L B p3 p2 u) := by
        unfold recv2
        refine delivers_sum_list G.verts G.nodup
          (fun a => if L.d a = 2 ∧ p2 a = u then block2 a else fun _ => 0)
          (fun a => if L.d a = 2 ∧ p2 a = u then content G L B p3 a / 2 else 0) u ?_
        intro a _
        by_cases ha : L.d a = 2 ∧ p2 a = u
        · simp only [ha, ↓reduceIte, block2]
          have hadj : G.adj a u := ha.2 ▸ (hp2 a ha.1).1
          have hsend := send (delivers_content L B p3 hp3 (a := a)) hadj (k := content G L B p3 a / 2) (by omega)
          simpa [ha] using hsend
        · simp only [ha, ↓reduceIte]
          exact ⟨fun _ => 0, .refl _, Nat.zero_le _⟩
      have hcon : (fun v => total G.verts (fun a =>
          if L.d a = 2 ∧ p2 a = u then block2 a v else 0)) =
          (fun v => total G.verts (fun a =>
            (if L.d a = 2 ∧ p2 a = u then block2 a else fun _ => 0) v)) := by
        funext v; apply total_congr; intro a _; split <;> rfl
      rw [hcon]
      exact send (plus (self (B u)) hsub) hru (by omega)
    · simp only [block1, hu, ↓reduceIte]
      exact ⟨fun _ => 0, .refl _, Nat.zero_le _⟩
  have hall := delivers_sum_list G.verts G.nodup block1
    (fun u => if L.d u = 1 then (B u + recv2 G L B p3 p2 u) / 2 else 0) r hdel1
  refine delivers_mono G ?_ hall
  intro v
  dsimp only
  by_cases hd1 : L.d v = 1
  · have hcon : total G.verts (fun u => block1 u v) = total G.verts (fun u => if u = v then B v else 0) := by
      apply total_congr
      intro u _
      by_cases huv : u = v
      · subst u
        have hz : total G.verts (fun a => if L.d a = 2 ∧ p2 a = v then block2 a v else 0) = 0 :=
          total_zero_of_all_zero fun a _ => by
            by_cases ha : L.d a = 2 ∧ p2 a = v
            · have hne : v ≠ a := fun h => by subst h; omega
              simp [ha, block2, addBoard, single, hne, hd1]
            · simp [ha]
        simp [block1, hd1, addBoard, single, hz]
      · by_cases hu : L.d u = 1
        · have hz : total G.verts (fun a => if L.d a = 2 ∧ p2 a = u then block2 a v else 0) = 0 :=
            total_zero_of_all_zero fun a _ => by
              by_cases ha : L.d a = 2 ∧ p2 a = u
              · have hne : v ≠ a := fun h => by subst h; omega
                simp [ha, block2, addBoard, single, hne, hd1]
              · simp [ha]
          simp [block1, hu, huv, addBoard, single, Ne.symm huv, hz]
        · simp [block1, hu, huv]
    rw [hcon, total_ite_eq G.nodup (G.complete v)]
    exact Nat.le_refl _
  by_cases hd2 : L.d v = 2
  · have hcon : total G.verts (fun u => block1 u v) =
        total G.verts (fun u => if u = p2 v then B v else 0) := by
      apply total_congr
      intro u _
      by_cases hu : L.d u = 1
      · have hne : v ≠ u := fun h => by subst h; omega
        have hinner : total G.verts (fun a => if L.d a = 2 ∧ p2 a = u then block2 a v else 0) =
            total G.verts (fun a => if a = v then (if p2 v = u then B v else 0) else 0) := by
          apply total_congr
          intro a _
          by_cases hav : a = v
          · subst a; simp [hd2, block2, addBoard, single]
          · by_cases ha : L.d a = 2 ∧ p2 a = u
            · simp [ha, hav, block2, addBoard, single, Ne.symm hav, hd2]
            · simp [ha, hav]
        unfold block1
        simp only [hu, ↓reduceIte, addBoard, single, hne, Nat.zero_add]
        rw [hinner, total_ite_eq G.nodup (G.complete v)]
        by_cases hup : u = p2 v
        · subst u; simp
        · simp [hup, Ne.symm hup]
      · have hup : u ≠ p2 v := fun h => hu (h ▸ (hp2 v hd2).2)
        simp [block1, hu, hup]
    rw [hcon, total_ite_eq G.nodup (G.complete (p2 v))]
    exact Nat.le_refl _
  by_cases hd3 : L.d v = 3
  · have hcon : total G.verts (fun u => block1 u v) =
        total G.verts (fun u => if u = p2 (p3 v) then 2 * (B v / 2) else 0) := by
      apply total_congr
      intro u _
      by_cases hu : L.d u = 1
      · have hne : v ≠ u := fun h => by subst h; omega
        have hinner : total G.verts (fun a => if L.d a = 2 ∧ p2 a = u then block2 a v else 0) =
            total G.verts (fun a => if a = p3 v then (if p2 (p3 v) = u then 2 * (B v / 2) else 0) else 0) := by
          apply total_congr
          intro a _
          by_cases hap : a = p3 v
          · subst a
            have ha2 : L.d (p3 v) = 2 := (hp3 v hd3).2
            have hnev : v ≠ p3 v := fun h => by rw [h] at hd3; omega
            simp [ha2, block2, addBoard, single, hnev, hd3]
          · by_cases ha : L.d a = 2 ∧ p2 a = u
            · have hnev : v ≠ a := fun h => by subst h; omega
              simp [ha, hap, block2, addBoard, single, hnev, hd3, Ne.symm hap]
            · simp [ha, hap]
        unfold block1
        simp only [hu, ↓reduceIte, addBoard, single, hne, Nat.zero_add]
        rw [hinner, total_ite_eq G.nodup (G.complete (p3 v))]
        by_cases hup : u = p2 (p3 v)
        · subst u; simp
        · simp [hup, Ne.symm hup]
      · have hup : u ≠ p2 (p3 v) := fun h => hu (h ▸ (hp2 (p3 v) (hp3 v hd3).2).2)
        simp [block1, hu, hup]
    rw [hcon, total_ite_eq G.nodup (G.complete (p2 (p3 v)))]
    omega
  · have hz : total G.verts (fun u => block1 u v) = 0 :=
      total_zero_of_all_zero fun u _ => by
        by_cases hu : L.d u = 1
        · have hne : v ≠ u := fun h => by subst h; omega
          have hinner : total G.verts (fun a => if L.d a = 2 ∧ p2 a = u then block2 a v else 0) = 0 :=
            total_zero_of_all_zero fun a _ => by
              by_cases ha : L.d a = 2 ∧ p2 a = u
              · have hnea : v ≠ a := fun h => by subst h; omega
                simp [ha, block2, addBoard, single, hnea, hd3]
              · simp [ha]
          simp [block1, hu, addBoard, single, hne, hinner]
        · simp [block1, hu]
    rw [hz]; exact Nat.zero_le _

/-- Exact ecc-3 downward-push credit inequality. -/
theorem credit_ecc3 (L : Levels G r) (B : Board V)
    (h1 : ∀ u, L.d u = 1 → B u ≤ 1)
    (fail : ¬ Delivers G B r 2)
    (p3 p2 : V → V)
    (hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2)
    (hp2 : ∀ a, L.d a = 2 → G.adj a (p2 a) ∧ L.d (p2 a) = 1) :
    2 * total G.verts (fun a => if L.d a = 2 then B a / 2 else 0) +
      total G.verts (fun x => if L.d x = 3 then B x / 2 else 0) +
      2 * total G.verts (fun u => if L.d u = 1 ∧ B u = 1 ∧ recv2 G L B p3 p2 u % 2 = 1 then 1 else 0) +
      total G.verts (fun a => if L.d a = 2 ∧ B a % 2 = 1 ∧ recv3 G L B p3 a % 2 = 1 then 1 else 0) ≤
    4 + 2 * total G.verts (fun u => if L.d u = 1 ∧ B u = 0 ∧ recv2 G L B p3 p2 u % 2 = 1 then 1 else 0) +
      total G.verts (fun a => if L.d a = 2 ∧ B a % 2 = 0 ∧ recv3 G L B p3 a % 2 = 1 then 1 else 0) := by
  have hdel := delivers_downward_push L B p3 p2 hp3 hp2
  have hle1 : total G.verts (fun u => if L.d u = 1 then (B u + recv2 G L B p3 p2 u) / 2 else 0) ≤ 1 := by
    apply Nat.le_of_not_gt
    intro hgt
    exact fail (delivers_of_ge hdel hgt)
  have hstep1 :
      total G.verts (fun u => if L.d u = 1 then recv2 G L B p3 p2 u else 0) +
        total G.verts (fun u => if L.d u = 1 ∧ B u = 1 ∧ recv2 G L B p3 p2 u % 2 = 1 then 1 else 0) =
      2 * total G.verts (fun u => if L.d u = 1 then (B u + recv2 G L B p3 p2 u) / 2 else 0) +
        total G.verts (fun u => if L.d u = 1 ∧ B u = 0 ∧ recv2 G L B p3 p2 u % 2 = 1 then 1 else 0) := by
    rw [← total_const_mul, ← total_add, ← total_add]
    apply total_congr
    intro u _
    by_cases hu : L.d u = 1
    · have hbu := h1 u hu
      have h01 : B u = 0 ∨ B u = 1 := by omega
      rcases h01 with hb | hb <;> simp [hu, hb] <;> split <;> omega
    · simp [hu]
  have hfiber2 :
      total G.verts (fun u => if L.d u = 1 then recv2 G L B p3 p2 u else 0) =
      total G.verts (fun a => if L.d a = 2 then content G L B p3 a / 2 else 0) := by
    have hcon : total G.verts (fun u => if L.d u = 1 then recv2 G L B p3 p2 u else 0) =
        total G.verts (fun u => recv2 G L B p3 p2 u) := by
      apply total_congr
      intro u _
      by_cases hu : L.d u = 1
      · simp [hu]
      · simp only [hu, ↓reduceIte, recv2]
        symm
        exact total_zero_of_all_zero fun a _ => by
          by_cases ha : L.d a = 2 ∧ p2 a = u
          · exact (hu (ha.2 ▸ (hp2 a ha.1).2)).elim
          · simp [ha]
    rw [hcon]
    exact total_sum_fiber G.verts G.verts G.nodup p2 (fun a => content G L B p3 a / 2)
      (fun a => L.d a = 2) (fun a _ _ => G.complete (p2 a))
  have hstep2 :
      2 * total G.verts (fun a => if L.d a = 2 then B a / 2 else 0) +
        total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) +
        total G.verts (fun a => if L.d a = 2 ∧ B a % 2 = 1 ∧ recv3 G L B p3 a % 2 = 1 then 1 else 0) =
      2 * total G.verts (fun a => if L.d a = 2 then content G L B p3 a / 2 else 0) +
        total G.verts (fun a => if L.d a = 2 ∧ B a % 2 = 0 ∧ recv3 G L B p3 a % 2 = 1 then 1 else 0) := by
    rw [← total_const_mul, ← total_const_mul, ← total_add, ← total_add, ← total_add]
    apply total_congr
    intro a _
    by_cases ha : L.d a = 2
    · simp only [ha, ↓reduceIte, true_and, content]
      rcases (show B a % 2 = 0 ∨ B a % 2 = 1 by omega) with hb | hb <;>
        rcases (show recv3 G L B p3 a % 2 = 0 ∨ recv3 G L B p3 a % 2 = 1 by omega) with hr | hr <;>
        simp [hb, hr] <;> omega
    · simp [ha]
  have hfiber3 :
      total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) =
      total G.verts (fun x => if L.d x = 3 then B x / 2 else 0) := by
    have hcon : total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) =
        total G.verts (fun a => recv3 G L B p3 a) := by
      apply total_congr
      intro a _
      by_cases ha : L.d a = 2
      · simp [ha]
      · simp only [ha, ↓reduceIte, recv3]
        symm
        exact total_zero_of_all_zero fun x _ => by
          by_cases hx : L.d x = 3 ∧ p3 x = a
          · exact (ha (hx.2 ▸ (hp3 x hx.1).2)).elim
          · simp [hx]
    rw [hcon]
    exact total_sum_fiber G.verts G.verts G.nodup p3 (fun x => B x / 2)
      (fun x => L.d x = 3) (fun x _ _ => G.complete (p3 x))
  omega

/-! ## 4. Exact Block Lemma (ecc ≤ 3, no win of cost ≤ 8) -/

/-- Extracting a sub-board of at most `2 * k` pebbles from `D_3` neighbors of `a` to deliver `k` to `a`. -/
theorem extract_from_d3 (L : Levels G r) (B : Board V) (p3 : V → V)
    (hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2)
    (a : V) (k : Nat) (hk : k ≤ recv3 G L B p3 a) :
    ∃ D : Board V, leBoard D (fun v => if L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0) ∧
      mass G D = 2 * k ∧ Delivers G D a k := by
  have haux : ∀ (l : List V), l.Nodup →
      ∀ m, m ≤ total l (fun x => if L.d x = 3 ∧ p3 x = a then B x / 2 else 0) →
      ∃ D : Board V,
        (∀ v, D v ≤ if v ∈ l ∧ L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0) ∧
        mass G D = 2 * m ∧ Delivers G D a m := by
    intro l
    induction l with
    | nil =>
      intro _ m hm0
      simp only [total_nil] at hm0
      have : m = 0 := by omega
      subst this
      refine ⟨fun _ => 0, fun _ => Nat.zero_le _, total_zero_of_all_zero fun _ _ => rfl,
        ⟨fun _ => 0, .refl _, Nat.zero_le _⟩⟩
    | cons x xs ih =>
      intro hnd m hm0
      rw [List.nodup_cons] at hnd
      simp only [total_cons] at hm0
      by_cases hx : L.d x = 3 ∧ p3 x = a
      · rw [if_pos hx] at hm0
        let c := min m (B x / 2)
        have hc1 : c ≤ m := Nat.min_le_left _ _
        have hc2 : c ≤ B x / 2 := Nat.min_le_right _ _
        have hrem : m - c ≤ total xs (fun x => if L.d x = 3 ∧ p3 x = a then B x / 2 else 0) := by
          dsimp only [c]
          by_cases hle : m ≤ B x / 2
          · rw [Nat.min_eq_left hle]; omega
          · rw [Nat.min_eq_right (by omega)]; omega
        obtain ⟨D', hle', hmass', hdel'⟩ := ih hnd.2 (m - c) hrem
        refine ⟨addBoard (single x (2 * c)) D', ?_, ?_, ?_⟩
        · intro v
          have hv := hle' v
          by_cases hvx : v = x
          · subst hvx
            simp only [hnd.1, false_and, ↓reduceIte] at hv
            simp only [addBoard, single, ↓reduceIte, List.mem_cons_self, hx, and_self]
            omega
          · simp only [addBoard, single, hvx, ↓reduceIte, Nat.zero_add]
            refine Nat.le_trans hv ?_
            by_cases hvm : v ∈ xs ∧ L.d v = 3 ∧ p3 v = a
            · simp [hvm, List.mem_cons_of_mem _ hvm.1]
            · simp [hvm]
        · rw [mass_add, mass_single, hmass']; omega
        · have hadj : G.adj x a := hx.2 ▸ (hp3 x hx.1).1
          have h := plus (parcel hadj c) hdel'
          rwa [show c + (m - c) = m by omega] at h
      · rw [if_neg hx, Nat.zero_add] at hm0
        obtain ⟨D', hle', hmass', hdel'⟩ := ih hnd.2 m hm0
        refine ⟨D', ?_, hmass', hdel'⟩
        intro v
        refine Nat.le_trans (hle' v) ?_
        by_cases hvm : v ∈ xs ∧ L.d v = 3 ∧ p3 v = a
        · simp [hvm, List.mem_cons_of_mem _ hvm.1]
        · simp [hvm]
  obtain ⟨D, hle, hmass, hdel⟩ := haux G.verts G.nodup k hk
  refine ⟨D, fun v => ?_, hmass, hdel⟩
  have := hle v
  simpa [G.complete v] using this

/-- Pushing at most `t` pebbles onto `a ∈ D_2` (where `t ≤ content a`) using at most
    `2 * t - min t (B a)` pebbles from `{a}` and its assigned `D_3` vertices. -/
theorem deliver_to_d2_cost (L : Levels G r) (B : Board V) (p3 : V → V)
    (hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2)
    {a : V} {t : Nat} (ht : t ≤ content G L B p3 a) :
    ∃ W : Board V,
      leBoard W (addBoard (single a (B a))
        (fun v => if L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0)) ∧
      mass G W = 2 * t - min t (B a) ∧
      Delivers G W a t := by
  let useA := min t (B a)
  let need3 := t - useA
  have hneed : need3 ≤ recv3 G L B p3 a := by unfold content at ht; omega
  obtain ⟨D, hleD, hmassD, hdelD⟩ := extract_from_d3 L B p3 hp3 a need3 hneed
  refine ⟨addBoard (single a useA) D, ?_, ?_, ?_⟩
  · intro v
    have hv : D v ≤ if L.d v = 3 ∧ p3 v = a then 2 * (B v / 2) else 0 := hleD v
    by_cases hva : v = a
    · subst v
      simp only [addBoard, single, ↓reduceIte]
      have : useA ≤ B a := Nat.min_le_right t (B a)
      omega
    · simp only [addBoard, single, hva, ↓reduceIte, Nat.zero_add]
      exact hv
  · rw [mass_add, mass_single, hmassD]; omega
  · have h := plus (self (H:=G) (t:=a) useA) hdelD
    rwa [show useA + need3 = t by omega] at h

/-- A special block in the Block Lemma: `a ∈ D_2` with `content a = 3` and `B a ≤ 1`. -/
abbrev IsSpecial (G : Graph V) (L : Levels G r) (B : Board V) (p3 : V → V) (a : V) : Prop :=
  L.d a = 2 ∧ content G L B p3 a = 3 ∧ B a ≤ 1

/-- **Exact Block Lemma** (formalized with free-even slack):
    If `ecc ≤ 3`, `B r = 0`, `B ≤ 1` on `D_1`, and `B` has no winning sub-board of cost `≤ 8`,
    then for any downward assignment `p3 : D_3 → D_2`:
    1. `content a ≤ 3` for all `a ∈ D_2`.
    2. Every `a ∈ D_2` with `2 ≤ content a` has all its `D_1`-neighbors empty.
    3. No two distinct `a₁, a₂ ∈ D_2` with `2 ≤ content` share a `D_1`-neighbor.
    4. Exact counting inequality with free-even slack. -/
theorem block_lemma (L : Levels G r) (B : Board V)
    (h0 : B r = 0) (h1 : ∀ u, L.d u = 1 → B u ≤ 1)
    (noCheap : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r)
    (p3 : V → V) (hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2) :
    (∀ a, L.d a = 2 → content G L B p3 a ≤ 3) ∧
    (∀ a b, L.d a = 2 → 2 ≤ content G L B p3 a → G.adj a b → L.d b = 1 → B b = 0) ∧
    (∀ a₁ a₂ b, L.d a₁ = 2 → L.d a₂ = 2 → a₁ ≠ a₂ →
      2 ≤ content G L B p3 a₁ → 2 ≤ content G L B p3 a₂ →
      G.adj a₁ b → G.adj a₂ b → L.d b = 1 → False) ∧
    pairSum G B + 1 +
      total G.verts (fun v => if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0) +
      total G.verts (fun v => if L.d v = 1 ∧ B v % 2 = 0 then 1 else 0) ≤
    evenCount G B +
      total G.verts (fun a => if L.d a = 2 ∧ 2 ≤ content G L B p3 a then 1 else 0) +
      total G.verts (fun a => if IsSpecial G L B p3 a then 1 else 0) := by
  have hD1adj : ∀ b, L.d b = 1 → G.adj b r := by
    intro b hb
    have hw := L.walks b; rw [hb] at hw
    cases hw with | step adj rest => cases rest with | refl => exact adj
  have hcap : ∀ a, L.d a = 2 → content G L B p3 a ≤ 3 := by
    intro a ha
    apply Nat.le_of_not_gt; intro hgt
    obtain ⟨W, hle, hmass, hdel⟩ := deliver_to_d2_cost L B p3 hp3 (a := a) (t := 4) (by omega)
    obtain ⟨b, hab, hb1⟩ := L.down a (by omega)
    have hwin : Solves G W r := send (send hdel hab (k := 2) (by omega)) (hD1adj b (by omega)) (k := 1) (by omega)
    have hleB : leBoard W B := fun v => by
      have hv := hle v
      by_cases hva : v = a
      · subst hva; simp [addBoard, single, ha] at hv; exact hv
      · simp [addBoard, single, hva] at hv; split at hv <;> omega
    exact noCheap W hleB (by omega) hwin
  have hempty : ∀ a b, L.d a = 2 → 2 ≤ content G L B p3 a → G.adj a b → L.d b = 1 → B b = 0 := by
    intro a b ha hc hab hb1
    apply Classical.byContradiction; intro hnz
    obtain ⟨W, hle, hmass, hdel⟩ := deliver_to_d2_cost L B p3 hp3 (a := a) (t := 2) hc
    have hwin : Solves G (addBoard W (single b 1)) r :=
      send (plus (send hdel hab (k := 1) (by omega)) (self 1)) (hD1adj b hb1) (k := 1) (by omega)
    have hleB : leBoard (addBoard W (single b 1)) B := fun v => by
      have hv := hle v
      by_cases hvb : v = b
      · subst hvb
        have hba : v ≠ a := fun h => by subst h; omega
        simp [addBoard, single, hba, hb1] at hv ⊢; omega
      · by_cases hva : v = a
        · subst hva; simp [addBoard, single, hvb, ha] at hv ⊢; exact hv
        · simp [addBoard, single, hvb, hva] at hv ⊢; split at hv <;> omega
    have hm : mass G (addBoard W (single b 1)) ≤ 5 := by
      rw [mass_add, mass_single]; omega
    exact noCheap _ hleB (by omega) hwin
  have hpriv : ∀ a₁ a₂ b, L.d a₁ = 2 → L.d a₂ = 2 → a₁ ≠ a₂ →
      2 ≤ content G L B p3 a₁ → 2 ≤ content G L B p3 a₂ →
      G.adj a₁ b → G.adj a₂ b → L.d b = 1 → False := by
    intro a₁ a₂ b ha₁ ha₂ hne hc₁ hc₂ h1b h2b hb1
    obtain ⟨W₁, hle₁, hm₁, hdel₁⟩ := deliver_to_d2_cost L B p3 hp3 (a := a₁) (t := 2) hc₁
    obtain ⟨W₂, hle₂, hm₂, hdel₂⟩ := deliver_to_d2_cost L B p3 hp3 (a := a₂) (t := 2) hc₂
    have hwin : Solves G (addBoard W₁ W₂) r :=
      send (plus (send hdel₁ h1b (k := 1) (by omega)) (send hdel₂ h2b (k := 1) (by omega)))
        (hD1adj b hb1) (k := 1) (by omega)
    have hleB : leBoard (addBoard W₁ W₂) B := fun v => by
      have hv1 := hle₁ v; have hv2 := hle₂ v
      unfold addBoard at hv1 hv2 ⊢
      by_cases h1v : v = a₁
      · subst h1v
        simp only [single, ↓reduceIte, hne, ha₁, show (2 : Nat) ≠ 3 by decide, false_and] at hv1 hv2
        omega
      by_cases h2v : v = a₂
      · subst h2v
        simp only [single, ↓reduceIte, Ne.symm hne, ha₂, show (2 : Nat) ≠ 3 by decide, false_and] at hv1 hv2
        omega
      simp only [single, h1v, h2v, ↓reduceIte, Nat.zero_add] at hv1 hv2
      by_cases h3 : L.d v = 3
      · by_cases hp1 : p3 v = a₁
        · have hp2 : p3 v ≠ a₂ := fun h => hne (hp1.symm.trans h)
          rw [if_pos ⟨h3, hp1⟩] at hv1; rw [if_neg (fun h => hp2 h.2)] at hv2; omega
        · by_cases hp2 : p3 v = a₂
          · rw [if_neg (fun h => hp1 h.2)] at hv1; rw [if_pos ⟨h3, hp2⟩] at hv2; omega
          · rw [if_neg (fun h => hp1 h.2)] at hv1; rw [if_neg (fun h => hp2 h.2)] at hv2; omega
      · rw [if_neg (fun h => h3 h.1)] at hv1; rw [if_neg (fun h => h3 h.1)] at hv2; omega
    have hm : mass G (addBoard W₁ W₂) ≤ 8 := by rw [mass_add]; omega
    exact noCheap _ hleB hm hwin
  refine ⟨hcap, hempty, hpriv, ?_⟩
  have hex2 : ∀ a, L.d a = 2 → ∃ u, G.adj a u ∧ L.d u = 1 := fun a ha => by
    obtain ⟨u, hau, hdu⟩ := L.down a (by omega)
    exact ⟨u, hau, by omega⟩
  classical
  let p2 : V → V := fun a => if h : L.d a = 2 then Classical.choose (hex2 a h) else r
  have hp2 : ∀ a, L.d a = 2 → G.adj a (p2 a) ∧ L.d (p2 a) = 1 := fun a ha => by
    simp only [p2, ha, ↓reduceDIte]; exact Classical.choose_spec (hex2 a ha)
  have hact_le_e1 :
      total G.verts (fun a => if L.d a = 2 ∧ 2 ≤ content G L B p3 a then 1 else 0) ≤
      total G.verts (fun u => if L.d u = 1 ∧ B u % 2 = 0 then 1 else 0) := by
    refine count_le_of_inj (fun a => L.d a = 2 ∧ 2 ≤ content G L B p3 a)
      (fun u => L.d u = 1 ∧ B u % 2 = 0) p2 ?_ ?_
    · intro a ⟨ha2, hca⟩
      obtain ⟨hadj, hd1⟩ := hp2 a ha2
      exact ⟨hd1, by rw [hempty a (p2 a) ha2 hca hadj hd1]⟩
    · intro a₁ a₂ ⟨ha₁, hc₁⟩ ⟨ha₂, hc₂⟩ heq
      apply Classical.byContradiction; intro hne
      obtain ⟨h1b, hd1⟩ := hp2 a₁ ha₁
      obtain ⟨h2b, _⟩ := hp2 a₂ ha₂
      exact hpriv a₁ a₂ (p2 a₁) ha₁ ha₂ hne hc₁ hc₂ h1b (heq ▸ h2b) hd1
  have hd0_eq : ∀ v, L.d v = 0 → v = r := by
    intro v hv
    have hw := L.walks v; rw [hv] at hw
    cases hw with | refl => rfl
  have heven_split :
      evenCount G B =
      1 + total G.verts (fun v => if L.d v = 1 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0) := by
    have hr : total G.verts (fun v => if L.d v = 0 ∧ B v % 2 = 0 then 1 else 0) = 1 := by
      have hcon : total G.verts (fun v => if L.d v = 0 ∧ B v % 2 = 0 then 1 else 0) =
          total G.verts (fun v => if v = r then 1 else 0) := by
        apply total_congr; intro v _
        by_cases hvr : v = r
        · subst hvr; simp [L.zero, h0]
        · have : L.d v ≠ 0 := fun h => hvr (hd0_eq v h)
          simp [hvr, this]
      rw [hcon, total_ite_eq G.nodup (G.complete r) 1]
    have hsplit0 : evenCount G B =
        total G.verts (fun v => if L.d v = 0 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 1 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0) := by
      unfold evenCount
      rw [← total_add, ← total_add, ← total_add]
      apply total_congr; intro v _
      have hbv := L.bound v
      have hcases : L.d v = 0 ∨ L.d v = 1 ∨ L.d v = 2 ∨ L.d v = 3 := by omega
      rcases hcases with hd | hd | hd | hd <;> by_cases he : B v % 2 = 0 <;> simp [hd, he]
    omega
  have hpair_split :
      pairSum G B =
      total G.verts (fun a => if L.d a = 2 then B a / 2 else 0) +
      total G.verts (fun x => if L.d x = 3 then B x / 2 else 0) := by
    unfold pairSum
    rw [← total_add]
    apply total_congr; intro v _
    have hbv := L.bound v
    have hcases : L.d v = 0 ∨ L.d v = 1 ∨ L.d v = 2 ∨ L.d v = 3 := by omega
    rcases hcases with hd | hd | hd | hd
    · have : v = r := hd0_eq v hd; subst this; simp [hd, h0]
    · have := h1 v hd; simp [hd]; omega
    · simp [hd]
    · simp [hd]
  have hfiber3 :
      total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) =
      total G.verts (fun x => if L.d x = 3 then B x / 2 else 0) := by
    have hcon : total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) =
        total G.verts (fun a => recv3 G L B p3 a) := by
      apply total_congr; intro a _
      by_cases ha : L.d a = 2
      · simp [ha]
      · simp only [ha, ↓reduceIte, recv3]; symm
        exact total_zero_of_all_zero fun x _ => by
          by_cases hx : L.d x = 3 ∧ p3 x = a
          · exact (ha (hx.2 ▸ (hp3 x hx.1).2)).elim
          · simp [hx]
    rw [hcon]
    exact total_sum_fiber G.verts G.verts G.nodup p3 (fun x => B x / 2)
      (fun x => L.d x = 3) (fun x _ _ => G.complete (p3 x))
  have hpt :
      total G.verts (fun a => if L.d a = 2 then B a / 2 else 0) +
      total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) ≤
      total G.verts (fun a => if L.d a = 2 ∧ B a % 2 = 0 then 1 else 0) +
      total G.verts (fun a => if L.d a = 2 ∧ 2 ≤ content G L B p3 a then 1 else 0) +
      total G.verts (fun a => if IsSpecial G L B p3 a then 1 else 0) := by
    rw [← total_add, ← total_add, ← total_add]
    apply total_le_total
    intro a _
    by_cases ha : L.d a = 2
    · have hc := hcap a ha
      simp only [ha, ↓reduceIte, true_and, IsSpecial, content] at hc ⊢
      by_cases he : B a % 2 = 0 <;> by_cases h2 : 2 ≤ B a + recv3 G L B p3 a <;>
        by_cases hsp : B a + recv3 G L B p3 a = 3 ∧ B a ≤ 1 <;>
        simp [he, h2, hsp] <;> omega
    · simp [ha, IsSpecial]
  omega

/-- Corollary of `block_lemma` for tight donors: at least `δ + s + 1 + evenAt3` special blocks! -/
theorem block_count_tight {p : Nat} (L : Levels G r) (B : Board V)
    (hord : G.order ≤ p)
    (h0 : B r = 0) (h1 : ∀ u, L.d u = 1 → B u ≤ 1)
    (htight : 2 * p + 1 ≤ mass G B + oddCount G B)
    (noCheap : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r)
    (p3 : V → V) (hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2) :
    (p - G.order) + halfDeficit G p B + 1 +
      total G.verts (fun v => if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0) ≤
    total G.verts (fun a => if IsSpecial G L B p3 a then 1 else 0) := by
  have hbl := block_lemma L B h0 h1 noCheap p3 hp3
  have hid := (exact_pair_and_mass_identities G p B htight).1
  have hev := evenCount_eq G B
  have hex2 : ∀ a, L.d a = 2 → ∃ u, G.adj a u ∧ L.d u = 1 := fun a ha => by
    obtain ⟨u, hau, hdu⟩ := L.down a (by omega)
    exact ⟨u, hau, by omega⟩
  classical
  let p2 : V → V := fun a => if h : L.d a = 2 then Classical.choose (hex2 a h) else r
  have hp2 : ∀ a, L.d a = 2 → G.adj a (p2 a) ∧ L.d (p2 a) = 1 := fun a ha => by
    simp only [p2, ha, ↓reduceDIte]; exact Classical.choose_spec (hex2 a ha)
  have hact_le_e1 :
      total G.verts (fun a => if L.d a = 2 ∧ 2 ≤ content G L B p3 a then 1 else 0) ≤
      total G.verts (fun u => if L.d u = 1 ∧ B u % 2 = 0 then 1 else 0) := by
    refine count_le_of_inj (fun a => L.d a = 2 ∧ 2 ≤ content G L B p3 a)
      (fun u => L.d u = 1 ∧ B u % 2 = 0) p2 ?_ ?_
    · intro a ⟨ha2, hca⟩
      obtain ⟨hadj, hd1⟩ := hp2 a ha2
      have h0b := hbl.2.1 a (p2 a) ha2 hca hadj hd1
      exact ⟨hd1, by omega⟩
    · intro a₁ a₂ ⟨ha₁, hc₁⟩ ⟨ha₂, hc₂⟩ heq
      apply Classical.byContradiction; intro hne
      obtain ⟨h1b, hd1⟩ := hp2 a₁ ha₁
      obtain ⟨h2b, _⟩ := hp2 a₂ ha₂
      exact hbl.2.2.1 a₁ a₂ (p2 a₁) ha₁ ha₂ hne hc₁ hc₂ h1b (heq ▸ h2b) hd1
  omega

/-! ## 5. Unified 2-Connectivity Path-Routing Lemma & `no_cheap_surplus_two` -/

/-- Simple path predicate on a list of vertices. -/
def IsSimplePath (G : Graph V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.adj u v ∧ u ∉ (v :: rest) ∧ IsSimplePath G (v :: rest)

omit [DecidableEq V] in
theorem IsSimplePath.nodup {P : List V} (h : IsSimplePath G P) : P.Nodup := by
  induction P with
  | nil => exact False.elim h
  | cons u rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons v tl =>
      obtain ⟨_, hnot, htail⟩ := h
      exact List.nodup_cons.mpr ⟨hnot, ih htail⟩

/-- Extract a simple path from `WalkAvoid`. -/
theorem walkAvoid_to_simple {S : List V} {u t : V} (hw : WalkAvoid G S u t) :
    ∃ P : List V, IsSimplePath G P ∧ P.head? = some u ∧ P.getLast? = some t ∧
      ∀ v, v ∈ P → v ∉ S := by
  induction hw with
  | @refl u hu =>
    refine ⟨[u], trivial, rfl, rfl, fun v hv => ?_⟩
    simp only [List.mem_singleton] at hv
    exact hv ▸ hu
  | @step u v w hu hadj hvw ih =>
    obtain ⟨P, hsp, hhd, hlast, hav⟩ := ih
    by_cases hum : u ∈ P
    · have hdrop : ∀ (Q : List V), IsSimplePath G Q → Q.getLast? = some w →
          (∀ z, z ∈ Q → z ∉ S) → u ∈ Q →
          ∃ R : List V, IsSimplePath G R ∧ R.head? = some u ∧ R.getLast? = some w ∧
            ∀ z, z ∈ R → z ∉ S := by
        intro Q
        induction Q with
        | nil => intro _ _ _ h; cases h
        | cons x tl ihQ =>
          intro hspQ hlastQ havQ hmemQ
          rcases List.mem_cons.mp hmemQ with hux | htl
          · subst hux; exact ⟨u :: tl, hspQ, rfl, hlastQ, havQ⟩
          · cases tl with
            | nil => cases htl
            | cons y tl' =>
              exact ihQ hspQ.2.2 (by simpa using hlastQ)
                (fun z hz => havQ z (List.mem_cons_of_mem _ hz)) htl
      exact hdrop P hsp hlast hav hum
    · cases P with
      | nil => cases hhd
      | cons y tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        refine ⟨u :: y :: tl, ⟨hadj, hum, hsp⟩, rfl, by simpa using hlast, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | htl
        · exact hu
        · exact hav z htl

/-- Internal odd pebbles of a path `P` (excluding endpoints `u` and `t`). -/
def pathOdd (P : List V) (u t : V) : Board V :=
  fun v => if v ∈ P ∧ v ≠ u ∧ v ≠ t then 1 else 0

/-- Pushing a pair along a simple path with 1 pebble on every internal vertex delivers 1 to the end. -/
theorem path_delivers {P : List V} {u t : V} (hsp : IsSimplePath G P)
    (hhd : P.head? = some u) (hlast : P.getLast? = some t) :
    Delivers G (addBoard (single u 2) (pathOdd P u t)) t 1 := by
  induction P generalizing u with
  | nil => cases hhd
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      refine ⟨_, .refl _, ?_⟩
      change 1 ≤ single a 2 a + pathOdd [a] a a a
      simp only [single, ↓reduceIte]; omega
    | cons b tl =>
      obtain ⟨hab, hanot, hsp'⟩ := hsp
      have hlast' : (b :: tl).getLast? = some t := by simpa using hlast
      have hne_ab : a ≠ b := fun h => hanot (h ▸ List.mem_cons_self)
      by_cases hbt : b = t
      · subst hbt
        refine delivers_mono G ?_ (parcel hab 1)
        intro v; unfold addBoard single; split <;> omega
      · have hih := ih hsp' rfl hlast'
        have hstep : Reach G (addBoard (single a 2) (pathOdd (a :: b :: tl) a t))
            (addBoard (single b 2) (pathOdd (b :: tl) b t)) := by
          have hb_in : b ∈ a :: b :: tl := List.mem_cons_of_mem _ List.mem_cons_self
          have hdecomp : addBoard (single a 2) (pathOdd (a :: b :: tl) a t) =
              addBoard (addBoard (single a (2 * 1)) (single b 1)) (pathOdd (b :: tl) b t) := by
            funext v
            unfold addBoard single pathOdd
            by_cases hva : v = a
            · subst hva; simp [hne_ab, hanot]
            by_cases hvb : v = b
            · subst hvb; simp [Ne.symm hne_ab, hb_in, hbt]
            simp [hva, hvb]
          have htarget : addBoard (addBoard (single b 1) (single b 1)) (pathOdd (b :: tl) b t) =
              addBoard (single b 2) (pathOdd (b :: tl) b t) := by
            funext v
            unfold addBoard single
            by_cases hvb : v = b <;> simp [hvb]
          rw [hdecomp, ← htarget]
          exact reach_add_right G (pathOdd (b :: tl) b t)
            (reach_add_right G (single b 1) (reach_edge_push G hab 1))
        obtain ⟨E, hE, hEt⟩ := hih
        exact ⟨E, reach_trans hstep hE, hEt⟩

/-- Split a simple path `P` at a vertex `w ∈ P`: gives prefix `Q` ending at `w`
    and suffix `R` starting at `w`, both simple paths, with every element of `Q` and `R` in `P`. -/
theorem split_simple_path {P : List V} {u t w : V} (hsp : IsSimplePath G P)
    (hhd : P.head? = some u) (hlast : P.getLast? = some t) (hw : w ∈ P) :
    (∃ Q : List V, IsSimplePath G Q ∧ Q.head? = some u ∧ Q.getLast? = some w ∧
      (∀ v, v ∈ Q → v ∈ P) ∧ (w ≠ t → t ∉ Q)) ∧
    (∃ R : List V, IsSimplePath G R ∧ R.head? = some w ∧ R.getLast? = some t ∧
      (∀ v, v ∈ R → v ∈ P) ∧ (w ≠ u → u ∉ R)) := by
  induction P generalizing u with
  | nil => cases hhd
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨⟨[w], trivial, rfl, rfl, fun _ h => h, fun h => (h rfl).elim⟩,
             ⟨[w], trivial, rfl, rfl, fun _ h => h, fun h => (h rfl).elim⟩⟩
    | cons b tl =>
      obtain ⟨hab, hanot, hsp'⟩ := hsp
      have hlast' : (b :: tl).getLast? = some t := by simpa using hlast
      have hat : a ≠ t := by
        intro h; subst h
        have htmem : a ∈ b :: tl := List.mem_of_getLast? hlast'
        exact hanot htmem
      rcases List.mem_cons.mp hw with hwa | hwtl
      · subst hwa
        refine ⟨⟨[w], trivial, rfl, rfl, fun v hv => by simp at hv; subst hv; exact List.mem_cons_self,
          fun hne hm => by simp at hm; exact hne hm.symm⟩,
          ⟨w :: b :: tl, ⟨hab, hanot, hsp'⟩, rfl, hlast, fun _ h => h, fun h => (h rfl).elim⟩⟩
      · obtain ⟨⟨Q', hspQ, hhdQ, hlastQ, hsubQ, htQ⟩, ⟨R', hspR, hhdR, hlastR, hsubR, _⟩⟩ :=
          ih hsp' rfl hlast' hwtl
        cases Q' with
        | nil => cases hhdQ
        | cons y qtl =>
          simp only [List.head?_cons, Option.some.injEq] at hhdQ
          subst hhdQ
          refine ⟨⟨a :: y :: qtl, ⟨hab, fun hm => hanot (hsubQ a hm), hspQ⟩, rfl,
            by simpa using hlastQ,
            fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hsubQ v hv'),
            fun hwt hm => by
              rcases List.mem_cons.mp hm with hta | hm'
              · exact hat hta.symm
              · exact htQ hwt hm'⟩,
            ⟨R', hspR, hhdR, hlastR, fun v hv => List.mem_cons_of_mem _ (hsubR v hv),
            fun _ hm => hanot (hsubR a hm)⟩⟩

omit [DecidableEq V] in
/-- Convert a simple path into a `WalkAvoid` avoiding any list disjoint from it. -/
theorem simple_to_walkAvoid {P : List V} {S : List V} {u t : V}
    (hsp : IsSimplePath G P) (hhd : P.head? = some u) (hlast : P.getLast? = some t)
    (hdisj : ∀ v, v ∈ P → v ∉ S) : WalkAvoid G S u t := by
  induction P generalizing u with
  | nil => cases hhd
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact .refl (hdisj a List.mem_cons_self)
    | cons b tl =>
      obtain ⟨hab, _, hsp'⟩ := hsp
      exact .step (hdisj a List.mem_cons_self) hab
        (ih hsp' rfl (by simpa using hlast) (fun v hv => hdisj v (List.mem_cons_of_mem _ hv)))

/-- **Unified 2-connectivity path-routing lemma** (closes both `z = 2` and `z = 3` at `s ≥ 2`):
    If `G` is 2-connected, `a ∼ b ∼ r`, every vertex outside `{r, b, a}` is odd in `B`,
    `B a ≤ 1`, and a subset `Q` of neighbors of `a` (outside `{r, b}`) holds `f_a` pairs with
    `B a + f_a ≥ 5` and contains a pair site `x`, then `B` delivers `2` pebbles to `r`. -/
theorem two_paths_deliver (k : IsKConnected G 2) {B : Board V} {a b x : V}
    (Q : V → Bool)
    (hQ : ∀ v, Q v = true → G.adj v a ∧ v ≠ b ∧ v ≠ r)
    (hQx : Q x = true)
    (hbr : G.adj b r) (hab : G.adj a b)
    (har : a ≠ r)
    (hBx : 2 ≤ B x) (hBa : B a ≤ 1)
    (hodd : ∀ v, v ≠ r → v ≠ b → v ≠ a → B v % 2 = 1)
    (hsum : 5 ≤ B a + total G.verts (fun v => if Q v then B v / 2 else 0)) :
    Delivers G B r 2 := by
  have hbr_ne : b ≠ r := ne hbr
  have hab_ne : a ≠ b := ne hab
  obtain ⟨hxa, hxb, hxr⟩ := hQ x hQx
  have hxa_ne : x ≠ a := ne hxa
  let remPairs : Board V := fun v =>
    if Q v then 2 * (B v / 2) - (if v = x then 2 else 0) else 0
  have hrem_del : Delivers G (addBoard (single a (B a)) remPairs) a 4 := by
    have hrem_k : Delivers G
        (fun v => total G.verts (fun u =>
          (if Q u then single u (2 * (B u / 2) - (if u = x then 2 else 0))
           else fun _ => 0) v))
        a (total G.verts (fun u =>
          if Q u then B u / 2 - (if u = x then 1 else 0) else 0)) := by
      refine delivers_sum_list G.verts G.nodup _ _ a ?_
      intro u _
      cases hqu : Q u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => 0, .refl _, Nat.zero_le _⟩
      · simp only [↓reduceIte]
        by_cases hux : u = x
        · subst hux
          have h2 : 2 * (B u / 2 - 1) = 2 * (B u / 2) - 2 := by omega
          simpa [h2] using parcel (hQ u hqu).1 (B u / 2 - 1)
        · simpa [hux] using parcel (hQ u hqu).1 (B u / 2)
    have heq_rem : (fun v => total G.verts (fun u =>
        (if Q u then single u (2 * (B u / 2) - (if u = x then 2 else 0))
         else fun _ => 0) v)) = remPairs := by
      funext v
      have hcon : total G.verts (fun u =>
          (if Q u then single u (2 * (B u / 2) - (if u = x then 2 else 0))
           else fun _ => 0) v) =
          total G.verts (fun u => if u = v then remPairs v else 0) := by
        apply total_congr; intro u _
        by_cases huv : u = v
        · subst huv
          cases hqu : Q u <;> simp [remPairs, hqu, single]
        · cases hqu : Q u <;> simp [hqu, huv, single, Ne.symm huv]
      rw [hcon, total_ite_eq G.nodup (G.complete v)]
    rw [heq_rem] at hrem_k
    have hcnt : total G.verts (fun u =>
        if Q u then B u / 2 - (if u = x then 1 else 0) else 0) + 1 =
        total G.verts (fun u => if Q u then B u / 2 else 0) := by
      have h1 : total G.verts (fun u => if u = x then 1 else 0) = 1 :=
        total_ite_eq G.nodup (G.complete x) 1
      rw [← h1, ← total_add]
      apply total_congr; intro u _
      by_cases hux : u = x
      · subst hux; simp [hQx]; omega
      · simp [hux]
    have hall := plus (self (H:=G) (t:=a) (B a)) hrem_k
    exact delivers_of_ge hall (by omega)
  have hQa_false : Q a = false := by
    cases hqa : Q a
    · rfl
    · exact (G.irrefl a (hQ a hqa).1).elim
  have hQb_false : Q b = false := by
    cases hqb : Q b
    · rfl
    · exact ((hQ b hqb).2.1 rfl).elim
  have hQr_false : Q r = false := by
    cases hqr : Q r
    · rfl
    · exact ((hQ r hqr).2.2 rfl).elim
  have hcase1 : WalkAvoid G [a, b] x r → Delivers G B r 2 := by
    intro hw
    obtain ⟨P, hsp, hhd, hlast, hav⟩ := walkAvoid_to_simple hw
    have hdel1 := path_delivers hsp hhd hlast
    have hdel2 : Delivers G (addBoard (single a (B a)) remPairs) r 1 :=
      send (send hrem_del hab (k := 2) (by omega)) hbr (k := 1) (by omega)
    refine delivers_mono G ?_ (plus hdel1 hdel2)
    intro v
    unfold addBoard single pathOdd remPairs
    by_cases hva : v = a
    · subst v
      have haP : a ∉ P := fun h => hav a h (by simp)
      simp [hxa_ne.symm, haP, hQa_false]
    by_cases hvb : v = b
    · subst v
      have hbP : b ∉ P := fun h => hav b h (by simp)
      simp [hxb.symm, hbP, hva, hQb_false]
    by_cases hvr : v = r
    · subst v
      simp [hxr.symm, hva, hvb, hQr_false]
    have hvo := hodd v hvr hvb hva
    by_cases hvx : v = x
    · subst v; simp [hva, hvb, hvr, hQx]; omega
    · simp only [hvx, hva, hvb, hvr, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
      cases hqv : Q v <;> by_cases hvP : v ∈ P <;> simp [hqv, hvP] <;> omega
  have hw1 : WalkAvoid G [a] x r :=
    k.2 [a] (by simp) x r (by simp [hxa_ne]) (by simp [har.symm])
  have hw2 : WalkAvoid G [b] a r :=
    k.2 [b] (by simp) a r (by simp [hab_ne]) (by simp [hbr_ne.symm])
  obtain ⟨P1, hsp1, hhd1, hlast1, hav1⟩ := walkAvoid_to_simple hw1
  obtain ⟨P2, hsp2, hhd2, hlast2, hav2⟩ := walkAvoid_to_simple hw2
  by_cases hb1 : b ∈ P1
  · obtain ⟨⟨Q1, hspQ, hhdQ, hlastQ, hsubQ, hrQ⟩, _⟩ := split_simple_path hsp1 hhd1 hlast1 hb1
    by_cases hinter : ∃ v, v ∈ Q1 ∧ v ∈ P2
    · obtain ⟨v, hvQ, hvP2⟩ := hinter
      have hva : v ≠ a := fun h => hav1 v (hsubQ v hvQ) (by simp [h])
      have hvb : v ≠ b := fun h => hav2 v hvP2 (by simp [h])
      obtain ⟨⟨Q1', hspQ1, hhdQ1, hlastQ1, hsubQ1, hbQ1⟩, _⟩ := split_simple_path hspQ hhdQ hlastQ hvQ
      obtain ⟨_, ⟨R2, hspR2, hhdR2, hlastR2, hsubR2, haR2⟩⟩ := split_simple_path hsp2 hhd2 hlast2 hvP2
      have wQ1 : WalkAvoid G [a, b] x v :=
        simple_to_walkAvoid hspQ1 hhdQ1 hlastQ1 fun z hz hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact hav1 z (hsubQ z (hsubQ1 z hz)) (by simp)
          · exact hbQ1 hvb hz
      have wR2 : WalkAvoid G [a, b] v r :=
        simple_to_walkAvoid hspR2 hhdR2 hlastR2 fun z hz hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact haR2 hva hz
          · exact hav2 z (hsubR2 z hz) (by simp)
      exact hcase1 (walkAvoid_trans wQ1 wR2)
    · have hQ_del : Delivers G (addBoard (single x 2) (pathOdd Q1 x b)) b 1 :=
        path_delivers hspQ hhdQ hlastQ
      have hP2_del : Delivers G (addBoard (single a 2) (pathOdd P2 a r)) r 1 :=
        path_delivers hsp2 hhd2 hlast2
      obtain ⟨E0, hr0, hE0a⟩ := hrem_del
      obtain ⟨E1, hr1, hE1b⟩ := hQ_del
      have hr01 := reach_add G hr0 hr1
      have hr012 := reach_add_right G (pathOdd P2 a r) hr01
      have hmid_del : Delivers G (addBoard (addBoard E0 E1) (pathOdd P2 a r)) r 2 := by
        have hpart1 : Delivers G (addBoard (single a 2) (single b 1)) r 1 :=
          send (plus (parcel hab 1) (self 1)) hbr (k := 1) (by omega)
        have hboth := plus hpart1 hP2_del
        refine delivers_mono G ?_ hboth
        intro v
        unfold addBoard single
        by_cases hva : v = a
        · subst hva; simp [hab_ne]; omega
        by_cases hvb : v = b
        · subst hvb; simp [hva]; omega
        simp [hva, hvb]
      obtain ⟨E2, hr2, hE2r⟩ := hmid_del
      have hfull : Delivers G
          (addBoard (addBoard (addBoard (single a (B a)) remPairs)
            (addBoard (single x 2) (pathOdd Q1 x b))) (pathOdd P2 a r)) r 2 :=
        ⟨E2, reach_trans hr012 hr2, hE2r⟩
      refine delivers_mono G ?_ hfull
      intro v
      unfold addBoard single remPairs pathOdd
      by_cases hva : v = a
      · subst v
        have haQ : a ∉ Q1 := fun h => hav1 a (hsubQ a h) (by simp)
        simp [hxa_ne.symm, haQ, hQa_false]
      by_cases hvb : v = b
      · subst v
        have hbP2 : b ∉ P2 := fun h => hav2 b h (by simp)
        simp [hxb.symm, hbP2, hva, hQb_false]
      by_cases hvr : v = r
      · subst v
        have hrQ' : r ∉ Q1 := hrQ hbr_ne
        simp [hxr.symm, hrQ', hva, hvb, hQr_false]
      have hvo := hodd v hvr hvb hva
      have hnotboth : ¬ (v ∈ Q1 ∧ v ∈ P2) := fun ⟨h1, h2⟩ => hinter ⟨v, h1, h2⟩
      by_cases hvx : v = x
      · subst v
        have hxP2 : x ∉ P2 := fun h => hnotboth ⟨List.mem_of_head? hhdQ, h⟩
        simp [hva, hvb, hvr, hQx, hxP2]; omega
      · simp only [hvx, hva, hvb, hvr, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
        by_cases h1 : v ∈ Q1 <;> by_cases h2 : v ∈ P2
        · exact (hnotboth ⟨h1, h2⟩).elim
        · cases hqv : Q v <;> simp [h1, h2, hqv] <;> omega
        · cases hqv : Q v <;> simp [h1, h2, hqv] <;> omega
        · cases hqv : Q v <;> simp [h1, h2, hqv] <;> omega
  · exact hcase1 (simple_to_walkAvoid hsp1 hhd1 hlast1 fun z hz hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hav1 z hz (by simp)
      · exact hb1 hz)

/-- **Universal `no_cheap_surplus_two`**:
    On ANY 2-connected graph of rooted eccentricity `≤ 3`, any tight donor with surplus `s ≥ 2`
    (`2 ≤ halfDeficit G p B`) contains NO winning sub-board of cost `≤ 8`! -/
theorem no_cheap_surplus_two (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {B : Board V} (t : IsOdd2PPFailure G r (piRooted G c r 1) B)
    (hs : 2 ≤ halfDeficit G (piRooted G c r 1) B) :
    ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r := by
  let p := piRooted G c r 1
  change 2 ≤ halfDeficit G p B at hs
  have up := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have hp3_str := thm_odd2pp_failure_structure_part3 G c r p (Nat.le_refl p) B t
  have hhole := thm_connectivity_hole_bound G c 2 (by decide) k r p (Nat.le_refl p) B t
  have hid := (exact_pair_and_mass_identities G p B t.2).1
  have hev := evenCount_eq G B
  have hceil : p + halfDeficit G p B ≤ oddCount G B + pairSum G B := by
    have := ceilHalfMass_eq_pairSum_add_odd G B
    have := (odd2PP_threshold_iff G p B).mp t.2
    unfold halfDeficit; omega
  have hminW : ∀ W, leBoard W B → Solves G W r →
      evenCount G B + (p - G.order) + 2 * halfDeficit G p B + 1 ≤ mass G W := by
    intro W hle hwin
    have := win_ge_pairs_add_surplus up t.1 hceil hle hwin
    omega
  by_cases hbig : 9 ≤ evenCount G B + (p - G.order) + 2 * halfDeficit G p B + 1
  · intro W hle hm hwin
    have := hminW W hle hwin; omega
  obtain ⟨L, _, _⟩ := Prepub.Prism.build r d k
  have hd0_eq : ∀ v, L.d v = 0 → v = r := fun v hv => by
    have hw := L.walks v; rw [hv] at hw; cases hw with | refl => rfl
  have hD1adj : ∀ u, L.d u = 1 → G.adj u r := fun u hu => by
    have hw := L.walks u; rw [hu] at hw
    cases hw with | step adj rest => cases rest with | refl => exact adj
  have hB1 : ∀ u, L.d u = 1 → B u ≤ 1 := fun u hu => hp3_str.2.2 u (hD1adj u hu)
  have hBr : B r = 0 := hp3_str.1
  have hev_ge2 : 2 ≤ evenCount G B := by omega
  have hev_le3 : evenCount G B ≤ 3 := by omega
  have hno6 : ∀ W, leBoard W B → mass G W ≤ 6 → ¬ Solves G W r := by
    intro W hle hm hwin
    have := hminW W hle hwin; omega
  have hex3 : ∀ x, L.d x = 3 → ∃ a, G.adj x a ∧ L.d a = 2 := fun x hx => by
    obtain ⟨a, hxa, hda⟩ := L.down x (by omega); exact ⟨a, hxa, by omega⟩
  classical
  let p3 : V → V := fun x => if h : L.d x = 3 then Classical.choose (hex3 x h) else r
  have hp3 : ∀ x, L.d x = 3 → G.adj x (p3 x) ∧ L.d (p3 x) = 2 := fun x hx => by
    simp only [p3, hx, ↓reduceDIte]; exact Classical.choose_spec (hex3 x hx)
  have hno_c2_o1 : ∀ a b, L.d a = 2 → 2 ≤ content G L B p3 a → G.adj a b → L.d b = 1 → B b = 0 := by
    intro a b ha hc hab hb1
    apply Classical.byContradiction; intro hnz
    obtain ⟨W, hle, hm, hdel⟩ := deliver_to_d2_cost L B p3 hp3 (a := a) (t := 2) hc
    have hwin : Solves G (addBoard W (single b 1)) r :=
      send (plus (send hdel hab (k := 1) (by omega)) (self 1)) (hD1adj b hb1) (k := 1) (by omega)
    have hleB : leBoard (addBoard W (single b 1)) B := fun v => by
      have hv := hle v
      by_cases hvb : v = b
      · subst hvb
        have hba : v ≠ a := fun h => by subst h; omega
        simp [addBoard, single, hba, hb1] at hv ⊢; omega
      · by_cases hva : v = a
        · subst hva; simp [addBoard, single, hvb, ha] at hv ⊢; exact hv
        · simp [addBoard, single, hvb, hva] at hv ⊢; split at hv <;> omega
    have hmass : mass G (addBoard W (single b 1)) ≤ 5 := by rw [mass_add, mass_single]; omega
    exact hno6 _ hleB (by omega) hwin
  have hno_share_odd : ∀ a₁ a₂ b, L.d a₁ = 2 → L.d a₂ = 2 → a₁ ≠ a₂ →
      2 ≤ content G L B p3 a₁ → 2 ≤ content G L B p3 a₂ →
      G.adj a₁ b → G.adj a₂ b → L.d b = 1 →
      (1 ≤ B a₁ ∧ 1 ≤ B a₂) ∨ (evenCount G B = 3 ∧ (1 ≤ B a₁ ∨ 1 ≤ B a₂)) → False := by
    intro a₁ a₂ b ha₁ ha₂ hne hc₁ hc₂ h1b h2b hb1 hcond
    obtain ⟨W₁, hle₁, hm₁, hdel₁⟩ := deliver_to_d2_cost L B p3 hp3 (a := a₁) (t := 2) hc₁
    obtain ⟨W₂, hle₂, hm₂, hdel₂⟩ := deliver_to_d2_cost L B p3 hp3 (a := a₂) (t := 2) hc₂
    have hwin : Solves G (addBoard W₁ W₂) r :=
      send (plus (send hdel₁ h1b (k := 1) (by omega)) (send hdel₂ h2b (k := 1) (by omega)))
        (hD1adj b hb1) (k := 1) (by omega)
    have hleB : leBoard (addBoard W₁ W₂) B := fun v => by
      have hv1 := hle₁ v; have hv2 := hle₂ v
      unfold addBoard at hv1 hv2 ⊢
      by_cases h1v : v = a₁
      · subst h1v
        simp only [single, ↓reduceIte, hne, ha₁, show (2 : Nat) ≠ 3 by decide, false_and] at hv1 hv2
        omega
      by_cases h2v : v = a₂
      · subst h2v
        simp only [single, ↓reduceIte, Ne.symm hne, ha₂, show (2 : Nat) ≠ 3 by decide, false_and] at hv1 hv2
        omega
      simp only [single, h1v, h2v, ↓reduceIte, Nat.zero_add] at hv1 hv2
      by_cases h3 : L.d v = 3
      · by_cases hp1 : p3 v = a₁
        · have hp2 : p3 v ≠ a₂ := fun h => hne (hp1.symm.trans h)
          rw [if_pos ⟨h3, hp1⟩] at hv1; rw [if_neg (fun h => hp2 h.2)] at hv2; omega
        · by_cases hp2 : p3 v = a₂
          · rw [if_neg (fun h => hp1 h.2)] at hv1; rw [if_pos ⟨h3, hp2⟩] at hv2; omega
          · rw [if_neg (fun h => hp1 h.2)] at hv1; rw [if_neg (fun h => hp2 h.2)] at hv2; omega
      · rw [if_neg (fun h => h3 h.1)] at hv1; rw [if_neg (fun h => h3 h.1)] at hv2; omega
    have hmw := hminW (addBoard W₁ W₂) hleB hwin
    rw [mass_add] at hmw
    rcases hcond with ⟨h1, h2⟩ | ⟨he3, h12⟩ <;> omega
  have hno_c4 : ∀ a, L.d a = 2 → 4 ≤ content G L B p3 a →
      (2 ≤ B a ∨ (evenCount G B = 3 ∧ 1 ≤ B a)) → False := by
    intro a ha hc hcond
    obtain ⟨W, hle, hm, hdel⟩ := deliver_to_d2_cost L B p3 hp3 (a := a) (t := 4) hc
    obtain ⟨b, hab, hb1⟩ := L.down a (by omega)
    have hwin : Solves G W r :=
      send (send hdel hab (k := 2) (by omega)) (hD1adj b (by omega)) (k := 1) (by omega)
    have hleB : leBoard W B := fun v => by
      have hv := hle v
      by_cases hva : v = a
      · subst hva; simp [addBoard, single, ha] at hv; exact hv
      · simp [addBoard, single, hva] at hv; split at hv <;> omega
    have hmw := hminW W hleB hwin
    rcases hcond with h2 | ⟨he3, h1⟩ <;> omega
  have hpair_d2 : pairSum G B =
      total G.verts (fun a => if L.d a = 2 then B a / 2 + recv3 G L B p3 a else 0) := by
    have hpair_split : pairSum G B =
        total G.verts (fun a => if L.d a = 2 then B a / 2 else 0) +
        total G.verts (fun x => if L.d x = 3 then B x / 2 else 0) := by
      unfold pairSum; rw [← total_add]; apply total_congr; intro v _
      have := L.bound v
      rcases (show L.d v = 0 ∨ L.d v = 1 ∨ L.d v = 2 ∨ L.d v = 3 by omega) with hd | hd | hd | hd
      · have := hd0_eq v hd; subst this; simp [hd, hBr]
      · have := hB1 v hd; simp [hd]; omega
      · simp [hd]
      · simp [hd]
    have hfiber3 : total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) =
        total G.verts (fun x => if L.d x = 3 then B x / 2 else 0) := by
      have hcon : total G.verts (fun a => if L.d a = 2 then recv3 G L B p3 a else 0) =
          total G.verts (fun a => recv3 G L B p3 a) := by
        apply total_congr; intro a _
        by_cases ha : L.d a = 2
        · simp [ha]
        · simp only [ha, ↓reduceIte, recv3]; symm
          exact total_zero_of_all_zero fun x _ => by
            by_cases hx : L.d x = 3 ∧ p3 x = a
            · exact (ha (hx.2 ▸ (hp3 x hx.1).2)).elim
            · simp [hx]
      rw [hcon]
      exact total_sum_fiber G.verts G.verts G.nodup p3 (fun x => B x / 2)
        (fun x => L.d x = 3) (fun x _ _ => G.complete (p3 x))
    rw [hpair_split, ← hfiber3, ← total_add]
    apply total_congr; intro a _; split <;> omega
  have heven_split :
      evenCount G B =
      1 + total G.verts (fun v => if L.d v = 1 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0) := by
    have hr : total G.verts (fun v => if L.d v = 0 ∧ B v % 2 = 0 then 1 else 0) = 1 := by
      have hcon : total G.verts (fun v => if L.d v = 0 ∧ B v % 2 = 0 then 1 else 0) =
          total G.verts (fun v => if v = r then 1 else 0) := by
        apply total_congr; intro v _
        by_cases hvr : v = r
        · subst hvr; simp [L.zero, hBr]
        · have : L.d v ≠ 0 := fun h => hvr (hd0_eq v h)
          simp [hvr, this]
      rw [hcon, total_ite_eq G.nodup (G.complete r) 1]
    have hsplit0 : evenCount G B =
        total G.verts (fun v => if L.d v = 0 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 1 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0) +
        total G.verts (fun v => if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0) := by
      unfold evenCount; rw [← total_add, ← total_add, ← total_add]
      apply total_congr; intro v _
      have := L.bound v
      rcases (show L.d v = 0 ∨ L.d v = 1 ∨ L.d v = 2 ∨ L.d v = 3 by omega) with hd | hd | hd | hd <;>
        by_cases he : B v % 2 = 0 <;> simp [hd, he]
    omega
  let e1 := total G.verts (fun v => if L.d v = 1 ∧ B v % 2 = 0 then 1 else 0)
  let e2 := total G.verts (fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0)
  let e3 := total G.verts (fun v => if L.d v = 3 ∧ B v % 2 = 0 then 1 else 0)
  have he1_bound : e1 ≤ 2 := by omega
  by_cases he1_0 : e1 = 0
  · have hno2 : ∀ a, L.d a = 2 → content G L B p3 a ≤ 1 := by
      intro a ha
      apply Nat.le_of_not_gt; intro hgt
      obtain ⟨b, hab, hb1⟩ := L.down a (by omega)
      have hBb0 := hno_c2_o1 a b ha hgt hab (by omega)
      have hpos : 1 ≤ e1 := by
        have := le_total_of_mem (f := fun v => if L.d v = 1 ∧ B v % 2 = 0 then 1 else 0) (G.complete b)
        simp [show L.d b = 1 by omega, hBb0] at this; exact this
      omega
    have hple : pairSum G B ≤ e2 := by
      rw [hpair_d2]
      apply total_le_total; intro a _
      by_cases ha : L.d a = 2
      · have hc := hno2 a ha
        simp only [ha, ↓reduceIte, true_and, content] at hc ⊢
        by_cases he : B a % 2 = 0 <;> simp [he] <;> omega
      · simp [ha]
    omega
  by_cases he1_2 : e1 = 2
  · have hev3 : evenCount G B = 3 := by omega
    have he2_0 : e2 = 0 := by omega
    have hall_odd2 : ∀ a, L.d a = 2 → B a % 2 = 1 := by
      intro a ha
      apply Classical.byContradiction; intro hne
      have hpos : 1 ≤ e2 := by
        have := le_total_of_mem (f := fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0) (G.complete a)
        simp [ha, show B a % 2 = 0 by omega] at this; exact this
      omega
    have hcap3 : ∀ a, L.d a = 2 → content G L B p3 a ≤ 3 := fun a ha => by
      apply Nat.le_of_not_gt; intro hgt
      have ho := hall_odd2 a ha
      exact hno_c4 a ha hgt (Or.inr ⟨hev3, by omega⟩)
    have hex2 : ∀ a, L.d a = 2 → ∃ u, G.adj a u ∧ L.d u = 1 := fun a ha => by
      obtain ⟨u, hau, hdu⟩ := L.down a (by omega); exact ⟨u, hau, by omega⟩
    let p2 : V → V := fun a => if h : L.d a = 2 then Classical.choose (hex2 a h) else r
    have hp2 : ∀ a, L.d a = 2 → G.adj a (p2 a) ∧ L.d (p2 a) = 1 := fun a ha => by
      simp only [p2, ha, ↓reduceDIte]; exact Classical.choose_spec (hex2 a ha)
    have hact_le : total G.verts (fun a => if L.d a = 2 ∧ 2 ≤ content G L B p3 a then 1 else 0) ≤ e1 := by
      refine count_le_of_inj _ _ p2 ?_ ?_
      · intro a ⟨ha2, hca⟩
        obtain ⟨hadj, hd1⟩ := hp2 a ha2
        exact ⟨hd1, by rw [hno_c2_o1 a (p2 a) ha2 hca hadj hd1]⟩
      · intro a₁ a₂ ⟨ha₁, hc₁⟩ ⟨ha₂, hc₂⟩ heq
        apply Classical.byContradiction; intro hne
        obtain ⟨h1b, hd1⟩ := hp2 a₁ ha₁
        obtain ⟨h2b, _⟩ := hp2 a₂ ha₂
        have ho1 := hall_odd2 a₁ ha₁; have ho2 := hall_odd2 a₂ ha₂
        exact hno_share_odd a₁ a₂ (p2 a₁) ha₁ ha₂ hne hc₁ hc₂ h1b (heq ▸ h2b) hd1
          (Or.inl ⟨by omega, by omega⟩)
    have hple : pairSum G B ≤ 2 * total G.verts (fun a => if L.d a = 2 ∧ 2 ≤ content G L B p3 a then 1 else 0) := by
      rw [hpair_d2, ← total_const_mul]
      apply total_le_total; intro a _
      by_cases ha : L.d a = 2
      · have ho := hall_odd2 a ha; have hc := hcap3 a ha
        simp only [ha, ↓reduceIte, true_and, content] at hc ⊢
        by_cases h2 : 2 ≤ B a + recv3 G L B p3 a <;> simp [h2] <;> omega
      · simp [ha]
    omega
  have he1_1 : e1 = 1 := by omega
  have hex_b : ∃ b, L.d b = 1 ∧ B b = 0 := by
    apply Classical.byContradiction; intro hno
    have hz : e1 = 0 := total_zero_of_all_zero fun v _ => by
      by_cases h : L.d v = 1 ∧ B v % 2 = 0
      · have hle1 := hB1 v h.1
        exact (hno ⟨v, h.1, by omega⟩).elim
      · simp [h]
    omega
  obtain ⟨b, hb1, hBb0⟩ := hex_b
  have hb_uniq : ∀ u, L.d u = 1 → B u = 0 → u = b := by
    intro u hu1 hBu0
    apply Classical.byContradiction; intro hne
    have h2 : 2 ≤ e1 := by
      have hge : total G.verts (fun v => if v = b ∨ v = u then 1 else 0) ≤ e1 := by
        apply total_le_total; intro v _
        by_cases hvb : v = b
        · subst hvb; simp [hb1, hBb0]
        by_cases hvu : v = u
        · subst hvu; simp [hu1, hBu0]
        simp [hvb, hvu]
      have hsum2 : total G.verts (fun v => if v = b ∨ v = u then 1 else 0) = 2 := by
        have hcon : total G.verts (fun v => if v = b ∨ v = u then 1 else 0) =
            total G.verts (fun v => (if v = b then 1 else 0) + (if v = u then 1 else 0)) := by
          apply total_congr; intro v _
          by_cases hvb : v = b
          · subst v; simp [Ne.symm hne]
          by_cases hvu : v = u
          · subst v; simp [hne]
          · simp [hvb, hvu]
        rw [hcon, total_add, total_ite_eq G.nodup (G.complete b) 1, total_ite_eq G.nodup (G.complete u) 1]
      omega
    omega
  have hto_b : ∀ a, L.d a = 2 → 2 ≤ content G L B p3 a → G.adj a b := by
    intro a ha hc
    obtain ⟨u, hau, hu1⟩ := L.down a (by omega)
    have hBu0 := hno_c2_o1 a u ha hc hau (by omega)
    rwa [← hb_uniq u (by omega) hBu0]
  have huniq_a : ∀ a₁ a₂, L.d a₁ = 2 → L.d a₂ = 2 →
      2 ≤ content G L B p3 a₁ → 2 ≤ content G L B p3 a₂ → a₁ = a₂ := by
    intro a₁ a₂ ha₁ ha₂ hc₁ hc₂
    apply Classical.byContradiction; intro hne
    have h1b := hto_b a₁ ha₁ hc₁
    have h2b := hto_b a₂ ha₂ hc₂
    by_cases hev2 : evenCount G B = 2
    · have he2_0 : e2 = 0 := by omega
      have ho : ∀ a, L.d a = 2 → 1 ≤ B a := fun a ha => by
        apply Classical.byContradiction; intro hlt
        have hpos : 1 ≤ e2 := by
          have := le_total_of_mem (f := fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0) (G.complete a)
          simp [ha, show B a = 0 by omega] at this; exact this
        omega
      exact hno_share_odd a₁ a₂ b ha₁ ha₂ hne hc₁ hc₂ h1b h2b hb1
        (Or.inl ⟨ho a₁ ha₁, ho a₂ ha₂⟩)
    · have hev3 : evenCount G B = 3 := by omega
      have he2_le1 : e2 ≤ 1 := by omega
      have hone_odd : 1 ≤ B a₁ ∨ 1 ≤ B a₂ := by
        apply Classical.byContradiction; intro hboth
        have hz1 : B a₁ = 0 := by omega
        have hz2 : B a₂ = 0 := by omega
        have hge : total G.verts (fun v => (if v = a₁ then 1 else 0) + (if v = a₂ then 1 else 0)) ≤ e2 := by
          apply total_le_total; intro v _
          by_cases h1 : v = a₁
          · subst h1; simp [hne, ha₁, hz1]
          by_cases h2 : v = a₂
          · subst h2; simp [h1, ha₂, hz2]
          simp [h1, h2]
        rw [total_add, total_ite_eq G.nodup (G.complete a₁) 1,
            total_ite_eq G.nodup (G.complete a₂) 1] at hge
        omega
      exact hno_share_odd a₁ a₂ b ha₁ ha₂ hne hc₁ hc₂ h1b h2b hb1 (Or.inr ⟨hev3, hone_odd⟩)
  have hex_a0 : ∃ a₀, L.d a₀ = 2 ∧ 2 ≤ content G L B p3 a₀ := by
    apply Classical.byContradiction; intro hno
    have hple : pairSum G B ≤ e2 := by
      rw [hpair_d2]
      apply total_le_total; intro a _
      by_cases ha : L.d a = 2
      · have hlt : content G L B p3 a ≤ 1 := by
          apply Nat.le_of_not_gt; intro hge; exact hno ⟨a, ha, hge⟩
        simp only [ha, ↓reduceIte, true_and, content] at hlt ⊢
        by_cases he : B a % 2 = 0 <;> simp [he] <;> omega
      · simp [ha]
    omega
  obtain ⟨a₀, ha0_2, hc_a0⟩ := hex_a0
  have hBa0_le1 : B a₀ ≤ 1 := by
    apply Nat.le_of_not_gt; intro hge2
    have hc_le3 : content G L B p3 a₀ ≤ 3 := by
      apply Nat.le_of_not_gt; intro hgt; exact hno_c4 a₀ ha0_2 hgt (Or.inl hge2)
    have hple : pairSum G B ≤ 2 + e2 := by
      have h1 : total G.verts (fun a => if a = a₀ then 2 else 0) = 2 :=
        total_ite_eq G.nodup (G.complete a₀) 2
      have hle_tot : pairSum G B ≤
          total G.verts (fun a => if a = a₀ then 2 else 0) + e2 := by
        rw [hpair_d2, ← total_add]
        apply total_le_total; intro a _
        by_cases hva : a = a₀
        · subst a; simp only [ha0_2, ↓reduceIte, content] at hc_le3 ⊢; omega
        · by_cases ha : L.d a = 2
          · have hlt : content G L B p3 a ≤ 1 := by
              apply Nat.le_of_not_gt; intro h2; exact hva (huniq_a a a₀ ha ha0_2 h2 hc_a0)
            simp only [ha, hva, ↓reduceIte, true_and, Nat.zero_add, content] at hlt ⊢
            by_cases he : B a % 2 = 0 <;> simp [he] <;> omega
          · simp [ha, hva]
      omega
    omega
  have hBa0_case : (evenCount G B = 2 ∧ B a₀ = 1) ∨ (evenCount G B = 3 ∧ B a₀ = 0) := by
    by_cases hev2 : evenCount G B = 2
    · have he2_0 : e2 = 0 := by omega
      have hodd0 : B a₀ % 2 = 1 := by
        apply Classical.byContradiction; intro hne
        have hpos : 1 ≤ e2 := by
          have := le_total_of_mem (f := fun v => if L.d v = 2 ∧ B v % 2 = 0 then 1 else 0) (G.complete a₀)
          simp [ha0_2, show B a₀ % 2 = 0 by omega] at this; exact this
        omega
      exact Or.inl ⟨hev2, by omega⟩
    · have hev3 : evenCount G B = 3 := by omega
      by_cases hz : B a₀ = 0
      · exact Or.inr ⟨hev3, hz⟩
      · exfalso
        have hc_le3 : content G L B p3 a₀ ≤ 3 := by
          apply Nat.le_of_not_gt; intro hgt; exact hno_c4 a₀ ha0_2 hgt (Or.inr ⟨hev3, by omega⟩)
        have hple : pairSum G B ≤ 2 + e2 := by
          have h1 : total G.verts (fun a => if a = a₀ then 2 else 0) = 2 :=
            total_ite_eq G.nodup (G.complete a₀) 2
          have hle_tot : pairSum G B ≤
              total G.verts (fun a => if a = a₀ then 2 else 0) + e2 := by
            rw [hpair_d2, ← total_add]
            apply total_le_total; intro a _
            by_cases hva : a = a₀
            · subst a; simp only [ha0_2, ↓reduceIte, content] at hc_le3 ⊢; omega
            · by_cases ha : L.d a = 2
              · have hlt : content G L B p3 a ≤ 1 := by
                  apply Nat.le_of_not_gt; intro h2; exact hva (huniq_a a a₀ ha ha0_2 h2 hc_a0)
                simp only [ha, hva, ↓reduceIte, true_and, Nat.zero_add, content] at hlt ⊢
                by_cases he : B a % 2 = 0 <;> simp [he] <;> omega
              · simp [ha, hva]
          omega
        omega
  have hall_odd : ∀ v, v ≠ r → v ≠ b → v ≠ a₀ → B v % 2 = 1 := by
    intro v hvr hvb hva0
    apply Classical.byContradiction; intro hne
    have hve : B v % 2 = 0 := by omega
    rcases hBa0_case with ⟨hev2, _⟩ | ⟨hev3, hBa0_0⟩
    · have hge3 : 3 ≤ evenCount G B := by
        have hrb : r ≠ b := (ne (hD1adj b hb1)).symm
        have hle : total G.verts (fun u =>
            (if u = r then 1 else 0) + (if u = b then 1 else 0) + (if u = v then 1 else 0)) ≤ evenCount G B := by
          unfold evenCount
          apply total_le_total; intro u _
          by_cases h1 : u = r
          · subst u; simp [hvr.symm, hrb, hBr]
          by_cases h2 : u = b
          · subst u; simp [h1, hvb.symm, hBb0]
          by_cases h3 : u = v
          · subst u; simp [h1, h2, hve]
          simp [h1, h2, h3]
        rw [total_add, total_add,
            total_ite_eq G.nodup (G.complete r) 1,
            total_ite_eq G.nodup (G.complete b) 1,
            total_ite_eq G.nodup (G.complete v) 1] at hle
        exact hle
      omega
    · have hrb : r ≠ b := (ne (hD1adj b hb1)).symm
      have hra0 : r ≠ a₀ := fun h => by subst h; rw [L.zero] at ha0_2; omega
      have hba0 : b ≠ a₀ := fun h => by subst h; omega
      have hge4 : 4 ≤ evenCount G B := by
        have hle : total G.verts (fun u =>
            (if u = r then 1 else 0) + (if u = b then 1 else 0) +
            (if u = a₀ then 1 else 0) + (if u = v then 1 else 0)) ≤ evenCount G B := by
          unfold evenCount
          apply total_le_total; intro u _
          by_cases h1 : u = r
          · subst u; simp [hrb, hra0, hvr.symm, hBr]
          by_cases h2 : u = b
          · subst u; simp [h1, hba0, hvb.symm, hBb0]
          by_cases h3 : u = a₀
          · subst u; simp [h1, h2, hva0.symm, hBa0_0]
          by_cases h4 : u = v
          · subst u; simp [h1, h2, h3, hve]
          simp [h1, h2, h3, h4]
        rw [total_add, total_add, total_add,
            total_ite_eq G.nodup (G.complete r) 1,
            total_ite_eq G.nodup (G.complete b) 1,
            total_ite_eq G.nodup (G.complete a₀) 1,
            total_ite_eq G.nodup (G.complete v) 1] at hle
        exact hle
      omega
  have hall_in_a0 : pairSum G B = recv3 G L B p3 a₀ := by
    rw [hpair_d2]
    have hcon : total G.verts (fun a => if L.d a = 2 then B a / 2 + recv3 G L B p3 a else 0) =
        total G.verts (fun a => if a = a₀ then recv3 G L B p3 a₀ else 0) := by
      apply total_congr; intro a _
      by_cases hva : a = a₀
      · subst hva; simp [ha0_2]; omega
      · by_cases ha : L.d a = 2
        · have hlt : content G L B p3 a ≤ 1 := by
            apply Nat.le_of_not_gt; intro h2; exact hva (huniq_a a a₀ ha ha0_2 h2 hc_a0)
          have har : a ≠ r := fun h => by subst h; rw [L.zero] at ha; omega
          have hab : a ≠ b := fun h => by subst h; omega
          have hodd_a := hall_odd a har hab hva
          simp only [ha, hva, ↓reduceIte, content] at hlt ⊢
          omega
        · simp [ha, hva]
    rw [hcon, total_ite_eq G.nodup (G.complete a₀)]
  have hsum5 : 5 ≤ B a₀ + recv3 G L B p3 a₀ := by
    rcases hBa0_case with ⟨hev2, hBa1⟩ | ⟨hev3, hBa0⟩ <;> omega
  have hex_x : ∃ x, L.d x = 3 ∧ p3 x = a₀ ∧ 2 ≤ B x := by
    apply Classical.byContradiction; intro hno
    have hz : recv3 G L B p3 a₀ = 0 := total_zero_of_all_zero fun v _ => by
      by_cases hv : L.d v = 3 ∧ p3 v = a₀
      · have hlt : B v < 2 := by
          apply Classical.byContradiction; intro hge; exact hno ⟨v, hv.1, hv.2, by omega⟩
        simp [hv]; omega
      · simp [hv]
    omega
  obtain ⟨x, hx3, hpx, hBx⟩ := hex_x
  let Q : V → Bool := fun v => decide (L.d v = 3 ∧ p3 v = a₀)
  have hQ_ok : ∀ v, Q v = true → G.adj v a₀ ∧ v ≠ b ∧ v ≠ r := by
    intro v hv
    simp only [Q, decide_eq_true_eq] at hv
    refine ⟨hv.2 ▸ (hp3 v hv.1).1, fun h => by subst h; omega, fun h => by subst h; rw [L.zero] at hv; omega⟩
  have hQx : Q x = true := by simp [Q, hx3, hpx]
  have hQsum : total G.verts (fun v => if Q v then B v / 2 else 0) = recv3 G L B p3 a₀ := by
    unfold recv3
    apply total_congr; intro v _
    simp [Q]
  have har : a₀ ≠ r := fun h => by subst h; rw [L.zero] at ha0_2; omega
  have h2 := two_paths_deliver k Q hQ_ok hQx (hD1adj b hb1) (hto_b a₀ ha0_2 hc_a0) har hBx hBa0_le1
    hall_odd (by omega)
  exact (t.1 h2).elim

/-- Corollary 1: on any 2-connected ecc-3 graph, a tight donor with `s ≥ 2` satisfies `B x ≤ 7`. -/
theorem pile_cap_of_surplus_two (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {B : Board V} (t : IsOdd2PPFailure G r (piRooted G c r 1) B)
    (hs : 2 ≤ halfDeficit G (piRooted G c r 1) B) :
    ∀ x, B x ≤ 7 := by
  have hno := no_cheap_surplus_two c d k t hs
  intro x
  apply Nat.le_of_not_gt; intro hgt
  obtain ⟨dist, hdist, hwalk⟩ := d x
  have hwin : Solves G (single x 8) r :=
    delivers_of_walkLen G hwalk (by
      simp only [single, ↓reduceIte]
      have : 2 ^ dist ≤ 8 := by
        rcases (show dist = 0 ∨ dist = 1 ∨ dist = 2 ∨ dist = 3 by omega) with h | h | h | h <;> simp [h]
      omega)
  have hle : leBoard (single x 8) B := fun v => by
    unfold single; split
    · next h => subst h; omega
    · exact Nat.zero_le _
  exact hno (single x 8) hle (by rw [mass_single]; exact Nat.le_refl 8) hwin

/-- Corollary 2: every single-pair-site tight donor on a 2-connected ecc-3 graph has surplus `s = 1`! -/
theorem single_pair_site_surplus_one (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {B : Board V} (t : IsOdd2PPFailure G r (piRooted G c r 1) B)
    {x₀ : V} (hsingle : ∀ v, v ≠ x₀ → B v ≤ 1) :
    halfDeficit G (piRooted G c r 1) B = 1 := by
  let p := piRooted G c r 1
  have hceil : p + 1 ≤ ceilHalfMass G B := (odd2PP_threshold_iff G p B).mp t.2
  have hs1 : 1 ≤ halfDeficit G p B := by unfold halfDeficit; omega
  apply Nat.le_antisymm _ hs1
  apply Nat.le_of_not_gt; intro hs2
  have hcap := pile_cap_of_surplus_two c d k t hs2 x₀
  have hp_le3 : pairSum G B ≤ 3 := by
    have hcon : pairSum G B = total G.verts (fun v => if v = x₀ then B x₀ / 2 else 0) := by
      unfold pairSum; apply total_congr; intro v _
      by_cases hv : v = x₀
      · subst hv; simp
      · have := hsingle v hv; simp [hv]; omega
    rw [hcon, total_ite_eq G.nodup (G.complete x₀)]
    omega
  have hhole := thm_connectivity_hole_bound G c 2 (by decide) k r p (Nat.le_refl p) B t
  omega

end Seven
