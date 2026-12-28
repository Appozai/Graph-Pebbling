import SevenBypass

/-! **Switchable Void-Bypass Theorem (all finite graphs):**
    Extends `SevenFull.run` and `SevenBypass` to handle a doubly empty site `y` even when
    incoming arcs into `y` have ODD multiplicity (`1 + 1`), whenever ANY ancestor `x` of `y`
    in the flow is switchable (both layers occupied `1 ≤ A x ∧ 1 ≤ B x`, OR extra slack
    `2 * out(x) + 2 ≤ A x + B x + in(x)`).

    Immediate universal corollaries:
    - `no_switchable_ancestor_two`: in ANY losing prism board with a unique void `y` (even `y ∼ r`),
      NO circulation-free flow of `C ≤ shade` delivering 2 to `r` can have a switchable ancestor
      of `y` (in particular no `D`-site ancestor and no slack `C u < shade u` ancestor).
    - `no_switchable_ancestor_one_D1_A`: if every neighbor of `r` has `1 ≤ A u`, then NO
      circulation-free flow of `C ≤ shade` delivering 1 to `r` can have ANY switchable ancestor
      of `y` (forbidding all `D`-sites and all slack sites upstream of `y`!). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Directed Paths in an Acyclic Flow `m` -/

/-- `PathTo m x y`: there is a nonempty directed path from `x` to `y` in `m`. -/
inductive PathTo (m : Arcs V) : V → V → Prop
  | edge {x y : V} : 0 < m x y → PathTo m x y
  | step {x w y : V} : 0 < m x w → PathTo m w y → PathTo m x y

theorem PathTo.out_pos {m : Arcs V} {x y : V} (p : PathTo m x y) : 0 < outOf G m x := by
  cases p with
  | edge h => exact Nat.lt_of_lt_of_le h (le_out m _ _)
  | step h _ => exact Nat.lt_of_lt_of_le h (le_out m _ _)

theorem PathTo.into_pos {m : Arcs V} {x y : V} (p : PathTo m x y) : 0 < into G m y := by
  induction p with
  | edge h => exact Nat.lt_of_lt_of_le h (le_into m _ _)
  | step _ _ ih => exact ih

theorem PathTo.trans {m : Arcs V} {x w y : V} (p : PathTo m x w) (q : PathTo m w y) :
    PathTo m x y := by
  induction p with
  | edge h => exact .step h q
  | step h _ ih => exact .step h (ih q)

/-- In a circulation-free (`Sourced`) flow, no vertex has a directed path to itself. -/
theorem PathTo.irrefl {m : Arcs V} (src : Sourced G m) {x : V} (p : PathTo m x x) : False := by
  -- Extract the closed sub-flow of all arcs lying on cycles through `x`
  classical
  let m' : Arcs V := fun a b => if (a = x ∨ PathTo m x a) ∧ (b = x ∨ PathTo m b x) then m a b else 0
  have hle : ∀ a b, m' a b ≤ m a b := fun a b => by simp only [m']; split <;> omega
  have hsome : ∃ a b, 0 < m' a b := by
    cases p with
    | edge h =>
      refine ⟨x, x, ?_⟩
      dsimp only [m']; rw [if_pos ⟨Or.inl rfl, Or.inl rfl⟩]; exact h
    | @step _ w _ h q =>
      refine ⟨x, w, ?_⟩
      dsimp only [m']; rw [if_pos ⟨Or.inl rfl, Or.inr q⟩]; exact h
  obtain ⟨a, b, hab, hin0⟩ := src m' hle hsome
  have hcond : (a = x ∨ PathTo m x a) ∧ (b = x ∨ PathTo m b x) := by
    by_cases h : (a = x ∨ PathTo m x a) ∧ (b = x ∨ PathTo m b x)
    · exact h
    · simp [m', h] at hab
  -- Since `a = x` (has incoming arc from `p`) or `PathTo m x a` (has incoming arc), `0 < into G m' a`!
  have hex_in : ∃ u, 0 < m u a ∧ (u = x ∨ PathTo m x u) := by
    rcases hcond.1 with rfl | q
    · -- `a = x`, get the last arc of `p : PathTo m x x`
      have last_of : ∀ {u z : V}, PathTo m u z → ∃ w, 0 < m w z ∧ (w = u ∨ PathTo m u w) := by
        intro u z h
        induction h with
        | edge h => exact ⟨_, h, Or.inl rfl⟩
        | step h _ ih =>
          obtain ⟨w, hwz, hwu⟩ := ih
          exact ⟨w, hwz, Or.inr (by rcases hwu with rfl | q'
                                    · exact .edge h
                                    · exact .step h q')⟩
      exact last_of p
    · -- `PathTo m x a`, get the last arc of `q`
      have last_of : ∀ {u z : V}, PathTo m u z → ∃ w, 0 < m w z ∧ (w = u ∨ PathTo m u w) := by
        intro u z h
        induction h with
        | edge h => exact ⟨_, h, Or.inl rfl⟩
        | step h _ ih =>
          obtain ⟨w, hwz, hwu⟩ := ih
          exact ⟨w, hwz, Or.inr (by rcases hwu with rfl | q'
                                    · exact .edge h
                                    · exact .step h q')⟩
      exact last_of q
  obtain ⟨u, hua, hux⟩ := hex_in
  have hba : a = x ∨ PathTo m a x := by
    rcases hcond.2 with rfl | q
    · exact Or.inr (.edge (by simp only [m', if_pos hcond] at hab; exact hab))
    · exact Or.inr (.step (by simp only [m', if_pos hcond] at hab; exact hab) q)
  have hpos' : 0 < m' u a := by
    dsimp only [m']; rw [if_pos ⟨hux, hba⟩]; exact hua
  have := le_into (G := G) m' u a
  omega

theorem PathTo.mono {m m' : Arcs V} (hle : ∀ a b, m' a b ≤ m a b) {x y : V}
    (p : PathTo m' x y) : PathTo m x y := by
  induction p with
  | edge h => exact .edge (Nat.lt_of_lt_of_le h (hle _ _))
  | step h _ ih => exact .step (Nat.lt_of_lt_of_le h (hle _ _)) ih

/-- Removing an outgoing arc from a source `v ≠ x` preserves every `PathTo m x y`. -/
theorem PathTo.keep {m : Arcs V} {v w x y : V} (root : into G m v = 0)
    (p : PathTo m x y) (hxv : x ≠ v) : PathTo (take m v w) x y := by
  induction p with
  | @edge a b h =>
    have hne : ¬ (a = v ∧ b = w) := fun ⟨h1, _⟩ => hxv h1
    exact .edge (by simp [take, hne]; exact h)
  | @step a c b h _ ih =>
    have hne : ¬ (a = v ∧ c = w) := fun ⟨h1, _⟩ => hxv h1
    have hcv : c ≠ v := fun q => by subst q; have := le_into (G := G) m a c; omega
    exact .step (by simp [take, hne]; exact h) (ih hcv)

/-- A vertex `x` is switchable in `(A, B, m)` if both layers are occupied (with `+1` balance)
    OR it has `+2` slack. -/
def Switchable (G : Graph V) (m : Arcs V) (A B : Board V) (x : V) : Prop :=
  (1 ≤ A x ∧ 1 ≤ B x ∧ 2 * outOf G m x + 1 ≤ A x + B x + into G m x) ∨
  2 * outOf G m x + 2 ≤ A x + B x + into G m x

open Classical in
/-- Sub-flow of all arcs of `m` lying on directed paths to `y`. -/
noncomputable def upFlow (m : Arcs V) (y : V) : Arcs V :=
  fun a b => if b = y ∨ PathTo m b y then m a b else 0

theorem upFlow_le (m : Arcs V) (y : V) (a b : V) : upFlow m y a b ≤ m a b := by
  classical simp only [upFlow]; split <;> omega

theorem upFlow_source_is_source {m : Arcs V} {y v w : V}
    (hpos : 0 < upFlow m y v w) (hroot : into G (upFlow m y) v = 0) :
    into G m v = 0 := by
  classical
  have hcond : w = y ∨ PathTo m w y := by
    by_cases h : w = y ∨ PathTo m w y
    · exact h
    · simp [upFlow, h] at hpos
  have hmw : 0 < m v w := by simp only [upFlow, if_pos hcond] at hpos; exact hpos
  have hpy : PathTo m v y := by
    rcases hcond with rfl | q
    · exact .edge hmw
    · exact .step hmw q
  apply Nat.eq_zero_of_not_pos; intro hin
  obtain ⟨u, huv⟩ := of_into hin
  have hup : 0 < upFlow m y u v := by simp only [upFlow, if_pos (Or.inr hpy)]; exact huv
  have := le_into (G := G) (upFlow m y) u v
  omega

/-- If `x` has `m x y = 1` and NO other outgoing arc on any path to `y`, and `into G m y ≥ 2`,
    then there exists a source `v ≠ x` of `m` with an outgoing arc `v → w` on a path to `y`! -/
theorem exists_other_source_to_y {m : Arcs V} {x y : V} (src : Sourced G m)
    (h2 : 2 ≤ into G m y) (hxy1 : m x y = 1)
    (hno_other : ∀ w, 0 < m x w → w ≠ y → ¬ PathTo m w y) :
    ∃ v w, v ≠ x ∧ v ≠ y ∧ 0 < m v w ∧ into G m v = 0 ∧ (w = y ∨ PathTo m w y) := by
  classical
  let m' := take (upFlow m y) x y
  have hle : ∀ a b, m' a b ≤ m a b := fun a b => Nat.le_trans (Nat.sub_le _ _) (upFlow_le m y a b)
  -- Since `into G m y ≥ 2` and `m x y = 1`, there is some `u ≠ x` with `0 < m u y`!
  have hex_u : ∃ u, u ≠ x ∧ 0 < m u y := by
    apply Classical.byContradiction; intro no
    have heq : into G m y = m x y := by
      unfold into
      have h1 : total G.verts (fun u => m u y) = total G.verts (fun u => if u = x then m x y else 0) :=
        total_congr fun u _ => by
          by_cases hux : u = x
          · subst hux; simp
          · simp [hux]; exact Nat.eq_zero_of_not_pos fun hp => no ⟨u, hux, hp⟩
      rw [h1, total_ite_eq G.nodup (G.complete x)]
    omega
  obtain ⟨u0, hu0x, hu0y⟩ := hex_u
  have hpos0 : 0 < m' u0 y := by
    have hne : ¬ (u0 = x ∧ y = y) := fun h => hu0x h.1
    dsimp only [m', take, upFlow]; rw [if_pos (Or.inl rfl), if_neg hne]; omega
  obtain ⟨v, w, hvw', hroot'⟩ := src m' hle ⟨u0, y, hpos0⟩
  have hvw_up : 0 < upFlow m y v w := Nat.lt_of_lt_of_le hvw' (Nat.sub_le _ _)
  have hcond : w = y ∨ PathTo m w y := by
    by_cases h : w = y ∨ PathTo m w y
    · exact h
    · simp [upFlow, h] at hvw_up
  have hvw : 0 < m v w := Nat.lt_of_lt_of_le hvw' (hle v w)
  have hvy : v ≠ y := fun q => by
    subst q
    rcases hcond with rfl | p
    · exact PathTo.irrefl src (.edge hvw)
    · exact PathTo.irrefl src (.step hvw p)
  have hvx : v ≠ x := by
    intro q; subst q
    by_cases hwy : w = y
    · subst hwy
      dsimp only [m', take, upFlow] at hvw'
      rw [if_pos (Or.inl rfl), if_pos ⟨rfl, rfl⟩] at hvw'; omega
    · rcases hcond with rfl | p
      · exact hwy rfl
      · exact hno_other w hvw hwy p
  have hroot_up : into G (upFlow m y) v = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hin
    obtain ⟨u, huv⟩ := of_into hin
    have hne : ¬ (u = x ∧ v = y) := fun h => hvy h.2
    have hpos' : 0 < m' u v := by
      dsimp only [m', take]; rw [if_neg hne]; omega
    have := le_into (G := G) m' u v
    omega
  exact ⟨v, w, hvx, hvy, hvw, upFlow_source_is_source hvw_up hroot_up, hcond⟩

/-! ## 2. Switchable Void-Bypass Engine (2-Delivery and 1-Delivery) -/

/-- **Switchable Void-Bypass Theorem (2-Delivery, all finite graphs):**
    Let `y ≠ r` be a single void (`A y, B y` initially 0, tracked via general parity) in a
    circulation-free flow `m` delivering 2 pebbles to `r` where every active `v ≠ y` has
    `+1` parity slack (or enough pairs) and `y` has `2 * out(y) ≤ A y + B y + in(y)`.
    If ANY ancestor `x` of `y` in `m` is `Switchable`, then `(two A B)` solves `(r, 0)`! -/
theorem run_switchable_void_two (y : V) (yr : y ≠ r) :
    ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) →
    (∀ b, m r b = 0) →
    Sourced G m →
    (∀ u, u ≠ r → u ≠ y → 0 < into G m u →
      1 ≤ A u + B u ∧ 2 * outOf G m u + 1 ≤ A u + B u + into G m u) →
    (∀ v, 0 < outOf G m v →
      if v = y then 2 * outOf G m y ≤ A y + B y + into G m y
      else outOf G m v ≤ A v / 2 + B v / 2 ∨ 2 * outOf G m v + 1 ≤ A v + B v + into G m v) →
    2 ≤ A r + B r + into G m r →
    ((into G m y = 0 ∧ (outOf G m y ≤ A y / 2 + B y / 2 ∨ 2 * outOf G m y + 1 ≤ A y + B y)) ∨
     ∃ x, PathTo m x y ∧ Switchable G m A B x) →
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  intro k
  induction k with
  | zero =>
    intro A B m e _ _ _ _ _ hit2 _
    have none : ∀ a, outOf G m a = 0 := fun a => (total_eq_zero_iff.mp e) a (G.complete a)
    have inr : into G m r = 0 := by
      apply Nat.eq_zero_of_not_pos; intro h
      obtain ⟨a, ha⟩ := of_into h; have := none a; have := le_out (G := G) m a r; omega
    by_cases ra : 1 ≤ A r
    · exact done0 ra
    · exact done1 (by omega)
  | succ k ih =>
    intro A B m e edge stop src occ cap hit2 inv
    by_cases ra : 1 ≤ A r
    · exact done0 ra
    by_cases rb2 : 2 ≤ B r
    · exact done1 rb2
    -- Case A: `into G m y = 0` and `y` is already resolved -> finish in 1 call to `run_even_void_two`!
    by_cases hdone_y : into G m y = 0 ∧
        (outOf G m y ≤ A y / 2 + B y / 2 ∨ 2 * outOf G m y + 1 ≤ A y + B y)
    · refine run_even_void_two (fun _ => False) (fun h => h) (k + 1) A B m e edge stop src
        (fun _ _ _ h => h.elim) (fun _ h => h.elim) ?_ hit2
      intro v hv
      rw [if_neg (fun h => h)]
      refine ⟨fun ⟨_, _, h⟩ => h.elim, ?_⟩
      by_cases vy : v = y
      · subst vy; rcases hdone_y.2 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
      · have hcv := cap v hv; rw [if_neg vy] at hcv; exact hcv
    -- Otherwise `inv` MUST give a switchable ancestor `x` with `PathTo m x y`!
    have hex_sw : ∃ x, PathTo m x y ∧ Switchable G m A B x := by
      rcases inv with h | h
      · exact (hdone_y h).elim
      · exact h
    obtain ⟨x, hpxy, hswx⟩ := hex_sw
    have hiny_pos : 0 < into G m y := hpxy.into_pos (G := G)
    have hxy : x ≠ y := fun q => PathTo.irrefl src (q ▸ hpxy)
    -- Helper: firing ANY single arc `(v, w)` from a source `v ≠ y` into `A1, B1`
    have step_helper : ∀ (v w : V), v ≠ y → 0 < m v w → into G m v = 0 →
        ∀ A1 B1 : Board V,
        (∀ z, z ≠ v → z ≠ w → A1 z = A z ∧ B1 z = B z) →
        ((A1 w = A w + 1 ∧ B1 w = B w) ∨ (A1 w = A w ∧ B1 w = B w + 1)) →
        (outOf G (take m v w) v ≤ A1 v / 2 + B1 v / 2 ∨
          2 * outOf G (take m v w) v + 1 ≤ A1 v + B1 v) →
        ((into G (take m v w) y = 0 ∧
            (outOf G (take m v w) y ≤ A1 y / 2 + B1 y / 2 ∨
             2 * outOf G (take m v w) y + 1 ≤ A1 y + B1 y)) ∨
         ∃ x', PathTo (take m v w) x' y ∧ Switchable G (take m v w) A1 B1 x') →
        Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
      intro v w hvy hvw hroot A1 B1 hrest hw_upd hv_cap hinv'
      have adj : G.adj v w := edge v w hvw
      have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
      have vr : v ≠ r := fun q => by subst q; have := stop w; omega
      have eq1 := put_take hvw
      let m' := take m v w
      have le : ∀ a b, m' a b ≤ m a b := fun _ _ => Nat.sub_le _ _
      have hout : ∀ z, outOf G m z = outOf G m' z + if z = v then 1 else 0 := fun z => by
        have := out_put (G := G) m' v w z; rwa [eq1] at this
      have hin : ∀ z, into G m z = into G m' z + if z = w then 1 else 0 := fun z => by
        have := into_put (G := G) m' v w z; rwa [eq1] at this
      have hsz : size G m' = k := by
        have := size_put (G := G) m' v w; rw [eq1, e] at this; omega
      refine ih A1 B1 m' hsz (fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b)))
        (fun b => by have := stop b; have := le r b; omega)
        (fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b))) ?_ ?_ ?_ hinv'
      · intro u ur uy hinu'
        have hiu := hin u
        have hou := hout u
        have hinu : 0 < into G m u := by omega
        have hocc_u := occ u ur uy hinu
        by_cases uv : u = v
        · subst u; omega
        have ou_eq : outOf G m u = outOf G m' u := by rw [hou, if_neg uv]; omega
        by_cases uw : u = w
        · subst u; rw [if_pos rfl] at hiu
          rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rw [if_neg uw] at hiu; have := hrest u uv uw; omega
      · intro z hz
        have hoz := hout z; have hiz := hin z
        by_cases zv : z = v
        · subst z; rw [if_neg hvy]
          rcases hv_cap with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Nat.le_trans h1 (Nat.le_add_right _ _))
        have oz_eq : outOf G m z = outOf G m' z := by rw [hoz, if_neg zv]; omega
        have hcz := cap z (by omega)
        by_cases zy : z = y
        · subst z; rw [if_pos rfl] at hcz ⊢
          by_cases yw : y = w
          · subst w; rw [if_pos rfl] at hiz
            rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · rw [if_neg yw] at hiz; have := hrest y hvy.symm yw; omega
        · rw [if_neg zy] at hcz ⊢
          by_cases zw : z = w
          · subst zw; rw [if_pos rfl] at hiz
            rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hcz with h3 | h3
              · left; omega
              · right; omega
            · rcases hcz with h3 | h3
              · left; omega
              · right; omega
          · rw [if_neg zw] at hiz; have := hrest z zv zw
            rcases hcz with h3 | h3
            · left; omega
            · right; omega
      · have hir := hin r
        by_cases rw_eq : r = w
        · subst rw_eq; rw [if_pos rfl] at hir
          rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rw [if_neg rw_eq] at hir; have := hrest r vr.symm rw_eq; omega
    -- Helper: fire a normal arc `(v, w)` from a source `v ≠ x, v ≠ y`, preserving `PathTo x y ∧ Switchable x`!
    have fire_other : ∀ v w, v ≠ x → v ≠ y → 0 < m v w → into G m v = 0 →
        Solves (Cart G K2Graph) (two A B) (r, 0) := by
      intro v w hvx hvy hvw hroot
      have adj : G.adj v w := edge v w hvw
      have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
      have ov_pos : 0 < outOf G m v := Nat.lt_of_lt_of_le hvw (le_out m v w)
      have hcv := cap v ov_pos; rw [if_neg hvy] at hcv
      have hpairs : outOf G m v ≤ A v / 2 + B v / 2 := by
        rcases hcv with h1 | h1 <;> omega
      have hout_v : outOf G m v = outOf G (take m v w) v + 1 := by
        have := out_put (G := G) (take m v w) v w v; rw [put_take hvw] at this; simpa using this
      have hout_x : outOf G (take m v w) x = outOf G m x := by
        have := out_put (G := G) (take m v w) v w x; rw [put_take hvw] at this
        simp [hvx.symm] at this; omega
      have hin_x : into G m x = into G (take m v w) x + if x = w then 1 else 0 := by
        have := into_put (G := G) (take m v w) v w x; rwa [put_take hvw] at this
      have hpxy' : PathTo (take m v w) x y := hpxy.keep hroot hvx.symm
      by_cases ha2 : 2 ≤ A v
      · refine hop0 adj ha2 (step_helper v w hvy hvw hroot (hop A v w) B
          (fun z zv zw => ⟨by simp [hop, zv, zw], rfl⟩) (Or.inl ⟨by simp [hop, vw.symm], rfl⟩)
          (Or.inl (by simp [hop]; omega)) (Or.inr ⟨x, hpxy', ?_⟩))
        rcases hswx with ⟨h1, h2, h3⟩ | h2
        · left
          refine ⟨by simp only [hop, if_neg hvx.symm]; split <;> omega, h2, ?_⟩
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
        · right
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
      · have hb2 : 2 ≤ B v := by omega
        refine hop1 adj hb2 (step_helper v w hvy hvw hroot A (hop B v w)
          (fun z zv zw => ⟨rfl, by simp [hop, zv, zw]⟩) (Or.inr ⟨rfl, by simp [hop, vw.symm]⟩)
          (Or.inl (by simp [hop]; omega)) (Or.inr ⟨x, hpxy', ?_⟩))
        rcases hswx with ⟨h1, h2, h3⟩ | h2
        · left
          refine ⟨h1, by simp only [hop, if_neg hvx.symm]; split <;> omega, ?_⟩
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
        · right
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
    -- Helper: fire `(x, w)` from switchable source `x` in chosen layer `0` (resp. `1`)!
    have fire_x_layer0 : ∀ w, 0 < m x w → into G m x = 0 →
        (∀ A1 B1 : Board V,
          (∀ z, z ≠ x → z ≠ w → A1 z = A z ∧ B1 z = B z) →
          (A1 w = A w + 1 ∧ B1 w = B w) →
          (outOf G (take m x w) x ≤ A1 x / 2 + B1 x / 2) →
          ((into G (take m x w) y = 0 ∧
              (outOf G (take m x w) y ≤ A1 y / 2 + B1 y / 2 ∨
               2 * outOf G (take m x w) y + 1 ≤ A1 y + B1 y)) ∨
           ∃ x', PathTo (take m x w) x' y ∧ Switchable G (take m x w) A1 B1 x')) →
        Solves (Cart G K2Graph) (two A B) (r, 0) := by
      intro w hxw hroot hcont
      have adj : G.adj x w := edge x w hxw
      have xw : x ≠ w := fun q => G.irrefl x (q ▸ adj)
      have ox_pos : 0 < outOf G m x := Nat.lt_of_lt_of_le hxw (le_out m x w)
      have hcx := cap x ox_pos; rw [if_neg hxy] at hcx
      have hout_x : outOf G m x = outOf G (take m x w) x + 1 := by
        have := out_put (G := G) (take m x w) x w x; rw [put_take hxw] at this; simpa using this
      have hpairs : outOf G m x ≤ A x / 2 + B x / 2 := by
        rcases hcx with h1 | h1 <;> omega
      by_cases ha2 : 2 ≤ A x
      · refine hop0 adj ha2 (step_helper x w hxy hxw hroot (hop A x w) B
          (fun z zx zw => ⟨by simp [hop, zx, zw], rfl⟩) (Or.inl ⟨by simp [hop, xw.symm], rfl⟩)
          (Or.inl (by simp [hop]; omega))
          (hcont _ _ (fun z zx zw => ⟨by simp [hop, zx, zw], rfl⟩) ⟨by simp [hop, xw.symm], rfl⟩
            (by simp [hop]; omega)))
      by_cases ha1 : A x = 1
      · have hb2 : 2 ≤ B x := by omega
        refine lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (step_helper x w hxy hxw hroot (hop (addBoard A (single x 1)) x w) (less B x 2)
            (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
            (Or.inl ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩)
            (Or.inl (by simp [hop, addBoard, single, less]; omega))
            (hcont _ _ (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
              ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩
              (by simp [hop, addBoard, single, less]; omega))))
      · -- A x = 0: must come from `+2` slack in `hswx`, so `4 ≤ B x` and cross twice!
        have hb4 : 4 ≤ B x := by rcases hswx with ⟨h1, _⟩ | h2 <;> omega
        have hbal2 : 2 * outOf G m x + 2 ≤ B x := by rcases hswx with ⟨h1, _⟩ | h2 <;> omega
        refine lift1 (v := x) (by omega) (lift1 (v := x) (by simp [less]; omega)
          (hop0 adj (by simp [addBoard, single])
            (step_helper x w hxy hxw hroot
              (hop (addBoard (addBoard A (single x 1)) (single x 1)) x w) (less (less B x 2) x 2)
              (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
              (Or.inl ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩)
              (Or.inl (by simp [hop, addBoard, single, less]; omega))
              (hcont _ _
                (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
                ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩
                (by simp [hop, addBoard, single, less]; omega)))))
    have fire_x_layer1 : ∀ w, 0 < m x w → into G m x = 0 →
        (∀ A1 B1 : Board V,
          (∀ z, z ≠ x → z ≠ w → A1 z = A z ∧ B1 z = B z) →
          (A1 w = A w ∧ B1 w = B w + 1) →
          (outOf G (take m x w) x ≤ A1 x / 2 + B1 x / 2) →
          ((into G (take m x w) y = 0 ∧
              (outOf G (take m x w) y ≤ A1 y / 2 + B1 y / 2 ∨
               2 * outOf G (take m x w) y + 1 ≤ A1 y + B1 y)) ∨
           ∃ x', PathTo (take m x w) x' y ∧ Switchable G (take m x w) A1 B1 x')) →
        Solves (Cart G K2Graph) (two A B) (r, 0) := by
      intro w hxw hroot hcont
      have adj : G.adj x w := edge x w hxw
      have xw : x ≠ w := fun q => G.irrefl x (q ▸ adj)
      have ox_pos : 0 < outOf G m x := Nat.lt_of_lt_of_le hxw (le_out m x w)
      have hcx := cap x ox_pos; rw [if_neg hxy] at hcx
      have hout_x : outOf G m x = outOf G (take m x w) x + 1 := by
        have := out_put (G := G) (take m x w) x w x; rw [put_take hxw] at this; simpa using this
      have hpairs : outOf G m x ≤ A x / 2 + B x / 2 := by
        rcases hcx with h1 | h1 <;> omega
      by_cases hb2 : 2 ≤ B x
      · refine hop1 adj hb2 (step_helper x w hxy hxw hroot A (hop B x w)
          (fun z zx zw => ⟨rfl, by simp [hop, zx, zw]⟩) (Or.inr ⟨rfl, by simp [hop, xw.symm]⟩)
          (Or.inl (by simp [hop]; omega))
          (hcont _ _ (fun z zx zw => ⟨rfl, by simp [hop, zx, zw]⟩) ⟨rfl, by simp [hop, xw.symm]⟩
            (by simp [hop]; omega)))
      by_cases hb1 : B x = 1
      · have ha2 : 2 ≤ A x := by omega
        refine lift0 ha2 (hop1 adj (by simp [addBoard, single]; omega)
          (step_helper x w hxy hxw hroot (less A x 2) (hop (addBoard B (single x 1)) x w)
            (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
            (Or.inr ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩)
            (Or.inl (by simp [hop, addBoard, single, less]; omega))
            (hcont _ _ (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
              ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩
              (by simp [hop, addBoard, single, less]; omega))))
      · have ha4 : 4 ≤ A x := by rcases hswx with ⟨_, h1⟩ | h2 <;> omega
        have hbal2 : 2 * outOf G m x + 2 ≤ A x := by rcases hswx with ⟨_, h1⟩ | h2 <;> omega
        refine lift0 (v := x) (by omega) (lift0 (v := x) (by simp [less]; omega)
          (hop1 adj (by simp [addBoard, single])
            (step_helper x w hxy hxw hroot
              (less (less A x 2) x 2) (hop (addBoard (addBoard B (single x 1)) (single x 1)) x w)
              (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
              (Or.inr ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩)
              (Or.inl (by simp [hop, addBoard, single, less]; omega))
              (hcont _ _
                (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
                ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩
                (by simp [hop, addBoard, single, less]; omega)))))
    -- Now pick the next move using our clean case split!
    -- Case 1: `into G m x > 0` -> find a source `v` of `upFlow m x` (`v ≠ x`, `v ≠ y`) and fire it!
    by_cases hinx : 0 < into G m x
    · obtain ⟨u, hux⟩ := of_into hinx
      have hpos_up : 0 < upFlow m x u x := by
        classical dsimp only [upFlow]; rw [if_pos (Or.inl rfl)]; exact hux
      obtain ⟨v, w, hvw_up, hroot_up⟩ := src (upFlow m x) (upFlow_le m x) ⟨u, x, hpos_up⟩
      have hroot : into G m v = 0 := upFlow_source_is_source hvw_up hroot_up
      have hvw : 0 < m v w := Nat.lt_of_lt_of_le hvw_up (upFlow_le m x v w)
      have hvx : v ≠ x := fun q => by subst v; omega
      have hvy : v ≠ y := fun q => by
        subst v
        have hcond : w = x ∨ PathTo m w x := by
          classical by_cases h : w = x ∨ PathTo m w x
          · exact h
          · simp [upFlow, h] at hvw_up
        have hpyx : PathTo m y x := by
          rcases hcond with rfl | p
          · exact .edge hvw
          · exact .step hvw p
        exact PathTo.irrefl src (hpyx.trans hpxy)
      exact fire_other v w hvx hvy hvw hroot
    -- So `into G m x = 0`: `x` IS A SOURCE!
    have hroot_x : into G m x = 0 := by omega
    -- Case 2: `x` has an outgoing arc `(x, w)` with `w ≠ y` and `PathTo m w y` -> pass switchability to `w`!
    by_cases hpass : ∃ w, 0 < m x w ∧ w ≠ y ∧ PathTo m w y
    · obtain ⟨w, hxw, hwy, hpwy⟩ := hpass
      have hwr : w ≠ r := fun q => by
        subst w; have := hpwy.out_pos (G := G)
        obtain ⟨b, hb⟩ := of_out this; have := stop b; omega
      have hocc_w := occ w hwr hwy (Nat.lt_of_lt_of_le hxw (le_into m x w))
      have hwx : w ≠ x := fun q => by subst w; exact G.irrefl x (edge _ _ hxw)
      have hout_w : outOf G (take m x w) w = outOf G m w := by
        have := out_put (G := G) (take m x w) x w w; rw [put_take hxw] at this
        simp [hwx] at this; omega
      have hin_w : into G m w = into G (take m x w) w + 1 := by
        have := into_put (G := G) (take m x w) x w w; rw [put_take hxw] at this; simpa using this
      have hpwy' : PathTo (take m x w) w y := hpwy.keep hroot_x hwx
      by_cases haw : 1 ≤ A w
      · exact fire_x_layer1 w hxw hroot_x fun A1 B1 _ hw1 _ =>
          Or.inr ⟨w, hpwy', Or.inl ⟨by omega, by omega, by omega⟩⟩
      · exact fire_x_layer0 w hxw hroot_x fun A1 B1 _ hw0 _ =>
          Or.inr ⟨w, hpwy', Or.inl ⟨by omega, by omega, by omega⟩⟩
    -- Otherwise `x` ONLY reaches `y` via direct arc(s) `(x, y)`!
    have hmxy_pos : 0 < m x y := by
      cases hpxy with
      | edge h => exact h
      | step h q => exact (hpass ⟨_, h, fun hy => PathTo.irrefl src (hy ▸ q), q⟩).elim
    -- Case 3: `into G m y = 1` -> `(x, y)` is the VERY LAST arc into `y`! Match `y`'s parity!
    by_cases hlast : into G m y = 1
    · have hiny' : into G (take m x y) y = 0 := by
        have := into_put (G := G) (take m x y) x y y; rw [put_take hmxy_pos] at this
        simp at this; omega
      have hoy_eq : outOf G (take m x y) y = outOf G m y := by
        have := out_put (G := G) (take m x y) x y y; rw [put_take hmxy_pos] at this
        simp [hxy.symm] at this; omega
      have hcy : 2 * outOf G m y ≤ A y + B y + 1 := by
        by_cases hoy0 : outOf G m y = 0
        · omega
        · have := cap y (Nat.pos_of_ne_zero hoy0); rw [if_pos rfl] at this; omega
      by_cases hay_odd : A y % 2 = 1
      · exact fire_x_layer0 y hmxy_pos hroot_x fun A1 B1 _ hy0 _ =>
          Or.inl ⟨hiny', by
            by_cases hby_odd : B y % 2 = 1
            · right; omega
            · left; omega⟩
      · exact fire_x_layer1 y hmxy_pos hroot_x fun A1 B1 _ hy1 _ =>
          Or.inl ⟨hiny', by
            by_cases hby_odd : B y % 2 = 1
            · left; omega
            · right; omega⟩
    -- Case 4: `into G m y ≥ 2`!
    have hiny2 : 2 ≤ into G m y := by omega
    -- Subcase 4a: `m x y ≥ 2` -> fire one `(x, y)` while keeping `x` switchable!
    by_cases hmxy2 : 2 ≤ m x y
    · have hpxy' : PathTo (take m x y) x y := .edge (by simp [take]; omega)
      have adj : G.adj x y := edge x y hmxy_pos
      have hout_x : outOf G m x = outOf G (take m x y) x + 1 := by
        have := out_put (G := G) (take m x y) x y x; rw [put_take hmxy_pos] at this; simpa using this
      have hin_x' : into G (take m x y) x = 0 := by
        have := into_put (G := G) (take m x y) x y x; rw [put_take hmxy_pos] at this
        simp [hxy] at this; omega
      have hox2 : 2 ≤ outOf G m x := Nat.le_trans hmxy2 (le_out m x y)
      have hcx := cap x (by omega); rw [if_neg hxy] at hcx
      rcases hswx with ⟨ha1, hb1, hbalx⟩ | hslack
      · -- Both `1 ≤ A x`, `1 ≤ B x`, and `2 * out(x) + 1 ≤ A x + B x`! Since `out(x) ≥ 2`, `A x ≥ 3 ∨ B x ≥ 3`!
        have hge3 : 3 ≤ A x ∨ 3 ≤ B x := by omega
        rcases hge3 with ha3 | hb3
        · refine hop0 adj (by omega) (step_helper x y hxy hmxy_pos hroot_x (hop A x y) B
            (fun z zx zy => ⟨by simp [hop, zx, zy], rfl⟩) (Or.inl ⟨by simp [hop, hxy.symm], rfl⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inl ⟨by simp [hop]; omega, hb1, by simp [hop]; omega⟩⟩))
        · refine hop1 adj (by omega) (step_helper x y hxy hmxy_pos hroot_x A (hop B x y)
            (fun z zx zy => ⟨rfl, by simp [hop, zx, zy]⟩) (Or.inr ⟨rfl, by simp [hop, hxy.symm]⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inl ⟨ha1, by simp [hop]; omega, by simp [hop]; omega⟩⟩))
      · -- `2 * out(x) + 2 ≤ A x + B x`: fire `hop0` or `hop1`, preserving `+2` slack!
        by_cases ha2 : 2 ≤ A x
        · refine hop0 adj ha2 (step_helper x y hxy hmxy_pos hroot_x (hop A x y) B
            (fun z zx zy => ⟨by simp [hop, zx, zy], rfl⟩) (Or.inl ⟨by simp [hop, hxy.symm], rfl⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inr (by simp [hop]; omega)⟩))
        · have hb2 : 2 ≤ B x := by omega
          refine hop1 adj hb2 (step_helper x y hxy hmxy_pos hroot_x A (hop B x y)
            (fun z zx zy => ⟨rfl, by simp [hop, zx, zy]⟩) (Or.inr ⟨rfl, by simp [hop, hxy.symm]⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inr (by simp [hop]; omega)⟩))
    -- Subcase 4b: `m x y = 1` and `into G m y ≥ 2` -> pick another source `v ≠ x` reaching `y`!
    · have hno_other : ∀ w, 0 < m x w → w ≠ y → ¬ PathTo m w y :=
        fun w h1 h2 h3 => hpass ⟨w, h1, h2, h3⟩
      obtain ⟨v, w, hvx, hvy, hvw, hroot_v, _⟩ :=
        exists_other_source_to_y src hiny2 (by omega) hno_other
      exact fire_other v w hvx hvy hvw hroot_v

/-- **Corollary (`no_switchable_ancestor_two`):**
    In ANY losing prism board `(A, B)` with a unique doubly empty site `y` (even `y ∼ r`),
    NO circulation-free flow `m` of `C ≤ shade r A B` delivering 2 pebbles to `r`
    (`2 ≤ B r + into G m r`) can have ANY ancestor `x` of `y` that is either:
    - occupied in both layers (`1 ≤ A x ∧ 1 ≤ B x`), OR
    - strictly below `shade` (`C x < shade r A B x`), OR
    - strictly slack in balance (`2 * outOf G m x < C x + into G m x`)! -/
theorem no_switchable_ancestor_two {A B C : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {y : V} (hy : Void r A B y) (huniq : ∀ v, Void r A B v → v = y)
    (hle : leBoard C (shade r A B))
    {m : Arcs V} (edge : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0)
    (src : Sourced G m) (bal : ∀ v, v ≠ r → 2 * outOf G m v ≤ C v + into G m v)
    (hit2 : 2 ≤ B r + into G m r)
    {x : V} (hpxy : PathTo m x y) :
    ¬ ((1 ≤ A x ∧ 1 ≤ B x) ∨ C x < shade r A B x ∨ 2 * outOf G m x < C x + into G m x) := by
  intro hbad_x
  have hxy : x ≠ y := fun q => PathTo.irrefl src (q ▸ hpxy)
  have hxr : x ≠ r := fun q => by
    subst q; obtain ⟨b, hb⟩ := of_out (hpxy.out_pos (G := G)); have := stop b; omega
  have hocc : ∀ u, u ≠ r → u ≠ y → 1 ≤ A u + B u := by
    intro u ur uy
    by_cases h0 : A u = 0 ∧ B u = 0
    · exact absurd (huniq u ⟨ur, h0⟩) uy
    · omega
  have hsh : ∀ u, u ≠ r → u ≠ y → shade r A B u + 1 = A u + B u := fun u ur uy => by
    have := hocc u ur uy; simp only [shade, if_neg ur]; omega
  have hswx : Switchable G m A B x := by
    rcases hbad_x with ⟨h1, h2⟩ | h2 | h3
    · left; refine ⟨h1, h2, ?_⟩; have := bal x hxr; have := hle x; have := hsh x hxr hxy; omega
    · right; have := bal x hxr; have := hsh x hxr hxy; omega
    · right; have := hle x; have := hsh x hxr hxy; omega
  apply bad
  refine run_switchable_void_two y hy.1 _ A B m rfl edge stop src
    (fun u ur uy _ => ⟨hocc u ur uy, by have := bal u ur; have := hle u; have := hsh u ur uy; omega⟩)
    ?_ (by omega) (Or.inr ⟨x, hpxy, hswx⟩)
  intro v hv
  obtain ⟨b, hb⟩ := of_out hv
  have vr : v ≠ r := fun q => by subst q; have := stop b; omega
  have hbv := bal v vr
  have hlev := hle v
  by_cases vy : v = y
  · subst v; rw [if_pos rfl]
    have : shade r A B y = 0 := by simp [shade, hy.1, hy.2.1, hy.2.2]
    omega
  · rw [if_neg vy]; right; have := hsh v vr vy; omega

/-! ## 3. Switchable Void-Bypass for 1-Delivery with an `A`-Occupied Root-Neighbor -/

/-- **Switchable Void-Bypass Theorem (1-Delivery, all finite graphs):**
    Same engine as `run_switchable_void_two`, replacing `2 ≤ A r + B r + into G m r` by
    `∃ u0, 0 < m u0 r ∧ u0 ≠ y ∧ 1 ≤ A u0`. Whenever `u0` itself becomes a source it
    immediately wins `(r, 0)` in Layer 0; otherwise `u0` and `1 ≤ A u0` are preserved
    until `y` is bypassed, after which `run_even_void_one` finishes! -/
theorem run_switchable_void_one (y : V) (yr : y ≠ r) :
    ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) →
    (∀ b, m r b = 0) →
    Sourced G m →
    (∀ u, u ≠ r → u ≠ y → 0 < into G m u →
      1 ≤ A u + B u ∧ 2 * outOf G m u + 1 ≤ A u + B u + into G m u) →
    (∀ v, 0 < outOf G m v →
      if v = y then 2 * outOf G m y ≤ A y + B y + into G m y
      else outOf G m v ≤ A v / 2 + B v / 2 ∨ 2 * outOf G m v + 1 ≤ A v + B v + into G m v) →
    (∃ u0, 0 < m u0 r ∧ u0 ≠ y ∧ 1 ≤ A u0) →
    ((into G m y = 0 ∧ (outOf G m y ≤ A y / 2 + B y / 2 ∨ 2 * outOf G m y + 1 ≤ A y + B y)) ∨
     ∃ x, PathTo m x y ∧ Switchable G m A B x) →
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  intro k
  induction k with
  | zero =>
    intro A B m e _ _ _ _ _ ⟨u0, hu0r, _, _⟩ _
    have none : ∀ a, outOf G m a = 0 := fun a => (total_eq_zero_iff.mp e) a (G.complete a)
    have := none u0; have := le_out (G := G) m u0 r; omega
  | succ k ih =>
    intro A B m e edge stop src occ cap ⟨u0, hu0r, hu0y, hAu0⟩ inv
    by_cases ra : 1 ≤ A r
    · exact done0 ra
    -- If `u0` itself is already a source (`into G m u0 = 0`), win IMMEDIATELY via `u0 → r` in Layer 0!
    by_cases hu0_src : into G m u0 = 0
    · have adj : G.adj u0 r := edge u0 r hu0r
      have u0r : u0 ≠ r := fun q => G.irrefl u0 (q ▸ adj)
      have ou0 : 0 < outOf G m u0 := Nat.lt_of_lt_of_le hu0r (le_out m u0 r)
      have hcu0 := cap u0 ou0; rw [if_neg hu0y] at hcu0
      have hpairs : 1 ≤ A u0 / 2 + B u0 / 2 := by rcases hcu0 with h1 | h1 <;> omega
      by_cases ha2 : 2 ≤ A u0
      · exact hop0 adj ha2 (done0 (by simp [hop, u0r.symm]))
      · have hb2 : 2 ≤ B u0 := by omega
        exact lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (done0 (by simp [hop, addBoard, single, u0r.symm])))
    -- Case A: `y` already bypassed -> finish in 1 call to `run_even_void_one`!
    by_cases hdone_y : into G m y = 0 ∧
        (outOf G m y ≤ A y / 2 + B y / 2 ∨ 2 * outOf G m y + 1 ≤ A y + B y)
    · refine run_even_void_one (fun _ => False) (fun h => h) (k + 1) A B m e edge stop src
        (fun _ _ _ h => h.elim) (fun _ h => h.elim) ?_ ⟨u0, hu0r, fun h => h, hAu0⟩
      intro v hv
      rw [if_neg (fun h => h)]
      refine ⟨fun ⟨_, _, h⟩ => h.elim, ?_⟩
      by_cases vy : v = y
      · subst vy; rcases hdone_y.2 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
      · have hcv := cap v hv; rw [if_neg vy] at hcv; exact hcv
    have hex_sw : ∃ x, PathTo m x y ∧ Switchable G m A B x := by
      rcases inv with h | h
      · exact (hdone_y h).elim
      · exact h
    obtain ⟨x, hpxy, hswx⟩ := hex_sw
    have hiny_pos : 0 < into G m y := hpxy.into_pos (G := G)
    have hxy : x ≠ y := fun q => PathTo.irrefl src (q ▸ hpxy)
    -- Every source `v` (`into G m v = 0`) automatically satisfies `v ≠ u0`!
    have step_helper : ∀ (v w : V), v ≠ y → 0 < m v w → into G m v = 0 →
        ∀ A1 B1 : Board V,
        (∀ z, z ≠ v → z ≠ w → A1 z = A z ∧ B1 z = B z) →
        ((A1 w = A w + 1 ∧ B1 w = B w) ∨ (A1 w = A w ∧ B1 w = B w + 1)) →
        (outOf G (take m v w) v ≤ A1 v / 2 + B1 v / 2 ∨
          2 * outOf G (take m v w) v + 1 ≤ A1 v + B1 v) →
        ((into G (take m v w) y = 0 ∧
            (outOf G (take m v w) y ≤ A1 y / 2 + B1 y / 2 ∨
             2 * outOf G (take m v w) y + 1 ≤ A1 y + B1 y)) ∨
         ∃ x', PathTo (take m v w) x' y ∧ Switchable G (take m v w) A1 B1 x') →
        Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
      intro v w hvy hvw hroot A1 B1 hrest hw_upd hv_cap hinv'
      have hvu0 : v ≠ u0 := fun q => hu0_src (q ▸ hroot)
      have adj : G.adj v w := edge v w hvw
      have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
      have eq1 := put_take hvw
      let m' := take m v w
      have le : ∀ a b, m' a b ≤ m a b := fun _ _ => Nat.sub_le _ _
      have hout : ∀ z, outOf G m z = outOf G m' z + if z = v then 1 else 0 := fun z => by
        have := out_put (G := G) m' v w z; rwa [eq1] at this
      have hin : ∀ z, into G m z = into G m' z + if z = w then 1 else 0 := fun z => by
        have := into_put (G := G) m' v w z; rwa [eq1] at this
      have hsz : size G m' = k := by
        have := size_put (G := G) m' v w; rw [eq1, e] at this; omega
      have hu0r' : 0 < m' u0 r := by
        simp only [m', take]; rw [if_neg (fun h => hvu0 h.1.symm)]; exact hu0r
      have hAu0' : 1 ≤ A1 u0 := by
        by_cases u0w : u0 = w
        · subst u0w; rcases hw_upd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · have := hrest u0 hvu0.symm u0w; omega
      refine ih A1 B1 m' hsz (fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b)))
        (fun b => by have := stop b; have := le r b; omega)
        (fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b)))
        ?_ ?_ ⟨u0, hu0r', hu0y, hAu0'⟩ hinv'
      · intro u ur uy hinu'
        have hiu := hin u; have hou := hout u
        have hinu : 0 < into G m u := by omega
        have hocc_u := occ u ur uy hinu
        by_cases uv : u = v
        · subst u; omega
        have ou_eq : outOf G m u = outOf G m' u := by rw [hou, if_neg uv]; omega
        by_cases uw : u = w
        · subst u; rw [if_pos rfl] at hiu
          rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rw [if_neg uw] at hiu; have := hrest u uv uw; omega
      · intro z hz
        have hoz := hout z; have hiz := hin z
        by_cases zv : z = v
        · subst z; rw [if_neg hvy]
          rcases hv_cap with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Nat.le_trans h1 (Nat.le_add_right _ _))
        have oz_eq : outOf G m z = outOf G m' z := by rw [hoz, if_neg zv]; omega
        have hcz := cap z (by omega)
        by_cases zy : z = y
        · subst z; rw [if_pos rfl] at hcz ⊢
          by_cases yw : y = w
          · subst w; rw [if_pos rfl] at hiz
            rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · rw [if_neg yw] at hiz; have := hrest y hvy.symm yw; omega
        · rw [if_neg zy] at hcz ⊢
          by_cases zw : z = w
          · subst zw; rw [if_pos rfl] at hiz
            rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hcz with h3 | h3
              · left; omega
              · right; omega
            · rcases hcz with h3 | h3
              · left; omega
              · right; omega
          · rw [if_neg zw] at hiz; have := hrest z zv zw
            rcases hcz with h3 | h3
            · left; omega
            · right; omega
    have fire_other : ∀ v w, v ≠ x → v ≠ y → 0 < m v w → into G m v = 0 →
        Solves (Cart G K2Graph) (two A B) (r, 0) := by
      intro v w hvx hvy hvw hroot
      have adj : G.adj v w := edge v w hvw
      have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
      have ov_pos : 0 < outOf G m v := Nat.lt_of_lt_of_le hvw (le_out m v w)
      have hcv := cap v ov_pos; rw [if_neg hvy] at hcv
      have hpairs : outOf G m v ≤ A v / 2 + B v / 2 := by rcases hcv with h1 | h1 <;> omega
      have hout_v : outOf G m v = outOf G (take m v w) v + 1 := by
        have := out_put (G := G) (take m v w) v w v; rw [put_take hvw] at this; simpa using this
      have hout_x : outOf G (take m v w) x = outOf G m x := by
        have := out_put (G := G) (take m v w) v w x; rw [put_take hvw] at this
        simp [hvx.symm] at this; omega
      have hin_x : into G m x = into G (take m v w) x + if x = w then 1 else 0 := by
        have := into_put (G := G) (take m v w) v w x; rwa [put_take hvw] at this
      have hpxy' : PathTo (take m v w) x y := hpxy.keep hroot hvx.symm
      by_cases ha2 : 2 ≤ A v
      · refine hop0 adj ha2 (step_helper v w hvy hvw hroot (hop A v w) B
          (fun z zv zw => ⟨by simp [hop, zv, zw], rfl⟩) (Or.inl ⟨by simp [hop, vw.symm], rfl⟩)
          (Or.inl (by simp [hop]; omega)) (Or.inr ⟨x, hpxy', ?_⟩))
        rcases hswx with ⟨h1, h2, h3⟩ | h2
        · left; refine ⟨by simp only [hop, if_neg hvx.symm]; split <;> omega, h2, ?_⟩
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
        · right
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
      · have hb2 : 2 ≤ B v := by omega
        refine hop1 adj hb2 (step_helper v w hvy hvw hroot A (hop B v w)
          (fun z zv zw => ⟨rfl, by simp [hop, zv, zw]⟩) (Or.inr ⟨rfl, by simp [hop, vw.symm]⟩)
          (Or.inl (by simp [hop]; omega)) (Or.inr ⟨x, hpxy', ?_⟩))
        rcases hswx with ⟨h1, h2, h3⟩ | h2
        · left; refine ⟨h1, by simp only [hop, if_neg hvx.symm]; split <;> omega, ?_⟩
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
        · right
          by_cases xw : x = w
          · subst w; simp only [hop, if_neg hvx.symm, if_true]; rw [if_pos rfl] at hin_x; omega
          · simp only [hop, if_neg hvx.symm, if_neg xw]; rw [if_neg xw] at hin_x; omega
    have fire_x_layer0 : ∀ w, 0 < m x w → into G m x = 0 →
        (∀ A1 B1 : Board V,
          (∀ z, z ≠ x → z ≠ w → A1 z = A z ∧ B1 z = B z) →
          (A1 w = A w + 1 ∧ B1 w = B w) →
          (outOf G (take m x w) x ≤ A1 x / 2 + B1 x / 2) →
          ((into G (take m x w) y = 0 ∧
              (outOf G (take m x w) y ≤ A1 y / 2 + B1 y / 2 ∨
               2 * outOf G (take m x w) y + 1 ≤ A1 y + B1 y)) ∨
           ∃ x', PathTo (take m x w) x' y ∧ Switchable G (take m x w) A1 B1 x')) →
        Solves (Cart G K2Graph) (two A B) (r, 0) := by
      intro w hxw hroot hcont
      have adj : G.adj x w := edge x w hxw
      have xw : x ≠ w := fun q => G.irrefl x (q ▸ adj)
      have ox_pos : 0 < outOf G m x := Nat.lt_of_lt_of_le hxw (le_out m x w)
      have hcx := cap x ox_pos; rw [if_neg hxy] at hcx
      have hout_x : outOf G m x = outOf G (take m x w) x + 1 := by
        have := out_put (G := G) (take m x w) x w x; rw [put_take hxw] at this; simpa using this
      have hpairs : outOf G m x ≤ A x / 2 + B x / 2 := by rcases hcx with h1 | h1 <;> omega
      by_cases ha2 : 2 ≤ A x
      · refine hop0 adj ha2 (step_helper x w hxy hxw hroot (hop A x w) B
          (fun z zx zw => ⟨by simp [hop, zx, zw], rfl⟩) (Or.inl ⟨by simp [hop, xw.symm], rfl⟩)
          (Or.inl (by simp [hop]; omega))
          (hcont _ _ (fun z zx zw => ⟨by simp [hop, zx, zw], rfl⟩) ⟨by simp [hop, xw.symm], rfl⟩
            (by simp [hop]; omega)))
      by_cases ha1 : A x = 1
      · have hb2 : 2 ≤ B x := by omega
        refine lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (step_helper x w hxy hxw hroot (hop (addBoard A (single x 1)) x w) (less B x 2)
            (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
            (Or.inl ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩)
            (Or.inl (by simp [hop, addBoard, single, less]; omega))
            (hcont _ _ (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
              ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩
              (by simp [hop, addBoard, single, less]; omega))))
      · have hb4 : 4 ≤ B x := by rcases hswx with ⟨h1, _⟩ | h2 <;> omega
        have hbal2 : 2 * outOf G m x + 2 ≤ B x := by rcases hswx with ⟨h1, _⟩ | h2 <;> omega
        refine lift1 (v := x) (by omega) (lift1 (v := x) (by simp [less]; omega)
          (hop0 adj (by simp [addBoard, single])
            (step_helper x w hxy hxw hroot
              (hop (addBoard (addBoard A (single x 1)) (single x 1)) x w) (less (less B x 2) x 2)
              (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
              (Or.inl ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩)
              (Or.inl (by simp [hop, addBoard, single, less]; omega))
              (hcont _ _
                (fun z zx zw => ⟨by simp [hop, addBoard, single, zx, zw], by simp [less, zx]⟩)
                ⟨by simp [hop, addBoard, single, xw.symm], by simp [less, xw.symm]⟩
                (by simp [hop, addBoard, single, less]; omega)))))
    have fire_x_layer1 : ∀ w, 0 < m x w → into G m x = 0 →
        (∀ A1 B1 : Board V,
          (∀ z, z ≠ x → z ≠ w → A1 z = A z ∧ B1 z = B z) →
          (A1 w = A w ∧ B1 w = B w + 1) →
          (outOf G (take m x w) x ≤ A1 x / 2 + B1 x / 2) →
          ((into G (take m x w) y = 0 ∧
              (outOf G (take m x w) y ≤ A1 y / 2 + B1 y / 2 ∨
               2 * outOf G (take m x w) y + 1 ≤ A1 y + B1 y)) ∨
           ∃ x', PathTo (take m x w) x' y ∧ Switchable G (take m x w) A1 B1 x')) →
        Solves (Cart G K2Graph) (two A B) (r, 0) := by
      intro w hxw hroot hcont
      have adj : G.adj x w := edge x w hxw
      have xw : x ≠ w := fun q => G.irrefl x (q ▸ adj)
      have ox_pos : 0 < outOf G m x := Nat.lt_of_lt_of_le hxw (le_out m x w)
      have hcx := cap x ox_pos; rw [if_neg hxy] at hcx
      have hout_x : outOf G m x = outOf G (take m x w) x + 1 := by
        have := out_put (G := G) (take m x w) x w x; rw [put_take hxw] at this; simpa using this
      have hpairs : outOf G m x ≤ A x / 2 + B x / 2 := by rcases hcx with h1 | h1 <;> omega
      by_cases hb2 : 2 ≤ B x
      · refine hop1 adj hb2 (step_helper x w hxy hxw hroot A (hop B x w)
          (fun z zx zw => ⟨rfl, by simp [hop, zx, zw]⟩) (Or.inr ⟨rfl, by simp [hop, xw.symm]⟩)
          (Or.inl (by simp [hop]; omega))
          (hcont _ _ (fun z zx zw => ⟨rfl, by simp [hop, zx, zw]⟩) ⟨rfl, by simp [hop, xw.symm]⟩
            (by simp [hop]; omega)))
      by_cases hb1 : B x = 1
      · have ha2 : 2 ≤ A x := by omega
        refine lift0 ha2 (hop1 adj (by simp [addBoard, single]; omega)
          (step_helper x w hxy hxw hroot (less A x 2) (hop (addBoard B (single x 1)) x w)
            (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
            (Or.inr ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩)
            (Or.inl (by simp [hop, addBoard, single, less]; omega))
            (hcont _ _ (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
              ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩
              (by simp [hop, addBoard, single, less]; omega))))
      · have ha4 : 4 ≤ A x := by rcases hswx with ⟨_, h1, _⟩ | h2 <;> omega
        have hbal2 : 2 * outOf G m x + 2 ≤ A x := by rcases hswx with ⟨_, h1, _⟩ | h2 <;> omega
        refine lift0 (v := x) (by omega) (lift0 (v := x) (by simp [less]; omega)
          (hop1 adj (by simp [addBoard, single])
            (step_helper x w hxy hxw hroot
              (less (less A x 2) x 2) (hop (addBoard (addBoard B (single x 1)) (single x 1)) x w)
              (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
              (Or.inr ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩)
              (Or.inl (by simp [hop, addBoard, single, less]; omega))
              (hcont _ _
                (fun z zx zw => ⟨by simp [less, zx], by simp [hop, addBoard, single, zx, zw]⟩)
                ⟨by simp [less, xw.symm], by simp [hop, addBoard, single, xw.symm]⟩
                (by simp [hop, addBoard, single, less]; omega)))))
    by_cases hinx : 0 < into G m x
    · obtain ⟨u, hux⟩ := of_into hinx
      have hpos_up : 0 < upFlow m x u x := by
        classical dsimp only [upFlow]; rw [if_pos (Or.inl rfl)]; exact hux
      obtain ⟨v, w, hvw_up, hroot_up⟩ := src (upFlow m x) (upFlow_le m x) ⟨u, x, hpos_up⟩
      have hroot : into G m v = 0 := upFlow_source_is_source hvw_up hroot_up
      have hvw : 0 < m v w := Nat.lt_of_lt_of_le hvw_up (upFlow_le m x v w)
      have hvx : v ≠ x := fun q => by subst v; omega
      have hvy : v ≠ y := fun q => by
        subst v
        have hcond : w = x ∨ PathTo m w x := by
          classical by_cases h : w = x ∨ PathTo m w x
          · exact h
          · simp [upFlow, h] at hvw_up
        have hpyx : PathTo m y x := by
          rcases hcond with rfl | p
          · exact .edge hvw
          · exact .step hvw p
        exact PathTo.irrefl src (hpyx.trans hpxy)
      exact fire_other v w hvx hvy hvw hroot
    have hroot_x : into G m x = 0 := by omega
    by_cases hpass : ∃ w, 0 < m x w ∧ w ≠ y ∧ PathTo m w y
    · obtain ⟨w, hxw, hwy, hpwy⟩ := hpass
      have hwr : w ≠ r := fun q => by
        subst w; have := hpwy.out_pos (G := G)
        obtain ⟨b, hb⟩ := of_out this; have := stop b; omega
      have hocc_w := occ w hwr hwy (Nat.lt_of_lt_of_le hxw (le_into m x w))
      have hwx : w ≠ x := fun q => by subst w; exact G.irrefl x (edge _ _ hxw)
      have hout_w : outOf G (take m x w) w = outOf G m w := by
        have := out_put (G := G) (take m x w) x w w; rw [put_take hxw] at this
        simp [hwx] at this; omega
      have hin_w : into G m w = into G (take m x w) w + 1 := by
        have := into_put (G := G) (take m x w) x w w; rw [put_take hxw] at this; simpa using this
      have hpwy' : PathTo (take m x w) w y := hpwy.keep hroot_x hwx
      by_cases haw : 1 ≤ A w
      · exact fire_x_layer1 w hxw hroot_x fun A1 B1 _ hw1 _ =>
          Or.inr ⟨w, hpwy', Or.inl ⟨by omega, by omega, by omega⟩⟩
      · exact fire_x_layer0 w hxw hroot_x fun A1 B1 _ hw0 _ =>
          Or.inr ⟨w, hpwy', Or.inl ⟨by omega, by omega, by omega⟩⟩
    have hmxy_pos : 0 < m x y := by
      cases hpxy with
      | edge h => exact h
      | step h q => exact (hpass ⟨_, h, fun hy => PathTo.irrefl src (hy ▸ q), q⟩).elim
    by_cases hlast : into G m y = 1
    · have hiny' : into G (take m x y) y = 0 := by
        have := into_put (G := G) (take m x y) x y y; rw [put_take hmxy_pos] at this
        simp at this; omega
      have hoy_eq : outOf G (take m x y) y = outOf G m y := by
        have := out_put (G := G) (take m x y) x y y; rw [put_take hmxy_pos] at this
        simp [hxy.symm] at this; omega
      have hcy : 2 * outOf G m y ≤ A y + B y + 1 := by
        by_cases hoy0 : outOf G m y = 0
        · omega
        · have := cap y (Nat.pos_of_ne_zero hoy0); rw [if_pos rfl] at this; omega
      by_cases hay_odd : A y % 2 = 1
      · exact fire_x_layer0 y hmxy_pos hroot_x fun A1 B1 _ hy0 _ =>
          Or.inl ⟨hiny', by
            by_cases hby_odd : B y % 2 = 1
            · right; omega
            · left; omega⟩
      · exact fire_x_layer1 y hmxy_pos hroot_x fun A1 B1 _ hy1 _ =>
          Or.inl ⟨hiny', by
            by_cases hby_odd : B y % 2 = 1
            · left; omega
            · right; omega⟩
    have hiny2 : 2 ≤ into G m y := by omega
    by_cases hmxy2 : 2 ≤ m x y
    · have hpxy' : PathTo (take m x y) x y := .edge (by simp [take]; omega)
      have adj : G.adj x y := edge x y hmxy_pos
      have hout_x : outOf G m x = outOf G (take m x y) x + 1 := by
        have := out_put (G := G) (take m x y) x y x; rw [put_take hmxy_pos] at this; simpa using this
      have hin_x' : into G (take m x y) x = 0 := by
        have := into_put (G := G) (take m x y) x y x; rw [put_take hmxy_pos] at this
        simp [hxy] at this; omega
      have hox2 : 2 ≤ outOf G m x := Nat.le_trans hmxy2 (le_out m x y)
      have hcx := cap x (by omega); rw [if_neg hxy] at hcx
      rcases hswx with ⟨ha1, hb1, hbalx⟩ | hslack
      · have hge3 : 3 ≤ A x ∨ 3 ≤ B x := by omega
        rcases hge3 with ha3 | hb3
        · refine hop0 adj (by omega) (step_helper x y hxy hmxy_pos hroot_x (hop A x y) B
            (fun z zx zy => ⟨by simp [hop, zx, zy], rfl⟩) (Or.inl ⟨by simp [hop, hxy.symm], rfl⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inl ⟨by simp [hop]; omega, hb1, by simp [hop]; omega⟩⟩))
        · refine hop1 adj (by omega) (step_helper x y hxy hmxy_pos hroot_x A (hop B x y)
            (fun z zx zy => ⟨rfl, by simp [hop, zx, zy]⟩) (Or.inr ⟨rfl, by simp [hop, hxy.symm]⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inl ⟨ha1, by simp [hop]; omega, by simp [hop]; omega⟩⟩))
      · by_cases ha2 : 2 ≤ A x
        · refine hop0 adj ha2 (step_helper x y hxy hmxy_pos hroot_x (hop A x y) B
            (fun z zx zy => ⟨by simp [hop, zx, zy], rfl⟩) (Or.inl ⟨by simp [hop, hxy.symm], rfl⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inr (by simp [hop]; omega)⟩))
        · have hb2 : 2 ≤ B x := by omega
          refine hop1 adj hb2 (step_helper x y hxy hmxy_pos hroot_x A (hop B x y)
            (fun z zx zy => ⟨rfl, by simp [hop, zx, zy]⟩) (Or.inr ⟨rfl, by simp [hop, hxy.symm]⟩)
            (Or.inr (by simp [hop]; omega))
            (Or.inr ⟨x, hpxy', Or.inr (by simp [hop]; omega)⟩))
    · have hno_other : ∀ w, 0 < m x w → w ≠ y → ¬ PathTo m w y :=
        fun w h1 h2 h3 => hpass ⟨w, h1, h2, h3⟩
      obtain ⟨v, w, hvx, hvy, hvw, hroot_v, _⟩ :=
        exists_other_source_to_y src hiny2 (by omega) hno_other
      exact fire_other v w hvx hvy hvw hroot_v

/-- **Corollary (`no_switchable_ancestor_one_D1_A`):**
    In ANY losing prism board `(A, B)` with a unique doubly empty site `y` where EVERY
    neighbor of `r` has `1 ≤ A u`, for ANY `C ≤ shade r A B` and ANY circulation-free flow `m`
    solving `(C, r)` (`Flow G r C m ∧ Sourced G m`):
    NO ancestor `x` of `y` in `m` can be both-occupied (`1 ≤ A x ∧ 1 ≤ B x`), strictly below
    `shade` (`C x < shade r A B x`), or strictly slack (`2 * outOf G m x < C x + into G m x`)! -/
theorem no_switchable_ancestor_one_D1_A {A B C : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u)
    {y : V} (hy : Void r A B y) (huniq : ∀ v, Void r A B v → v = y)
    (hle : leBoard C (shade r A B))
    {m : Arcs V} (f : Flow G r C m) (src : Sourced G m)
    {x : V} (hpxy : PathTo m x y) :
    ¬ ((1 ≤ A x ∧ 1 ≤ B x) ∨ C x < shade r A B x ∨ 2 * outOf G m x < C x + into G m x) := by
  intro hbad_x
  have hcr : C r = 0 := by have := hle r; simp [shade] at this; omega
  have hinr : 0 < into G m r := by have := f.hit; omega
  obtain ⟨u0, hu0r⟩ := of_into hinr
  have hAu0 : 1 ≤ A u0 := hD1 u0 (f.adj u0 r hu0r)
  have hu0y : u0 ≠ y := fun q => by subst q; have := hy.2.1; omega
  have hxy : x ≠ y := fun q => PathTo.irrefl src (q ▸ hpxy)
  have hxr : x ≠ r := fun q => by
    subst q; obtain ⟨b, hb⟩ := of_out (hpxy.out_pos (G := G)); have := f.stop b; omega
  have hocc : ∀ u, u ≠ r → u ≠ y → 1 ≤ A u + B u := by
    intro u ur uy
    by_cases h0 : A u = 0 ∧ B u = 0
    · exact absurd (huniq u ⟨ur, h0⟩) uy
    · omega
  have hsh : ∀ u, u ≠ r → u ≠ y → shade r A B u + 1 = A u + B u := fun u ur uy => by
    have := hocc u ur uy; simp only [shade, if_neg ur]; omega
  have hswx : Switchable G m A B x := by
    rcases hbad_x with ⟨h1, h2⟩ | h2 | h3
    · left; refine ⟨h1, h2, ?_⟩; have := f.bal x hxr; have := hle x; have := hsh x hxr hxy; omega
    · right; have := f.bal x hxr; have := hsh x hxr hxy; omega
    · right; have := hle x; have := hsh x hxr hxy; omega
  apply bad
  refine run_switchable_void_one y hy.1 _ A B m rfl f.adj f.stop src
    (fun u ur uy _ => ⟨hocc u ur uy, by have := f.bal u ur; have := hle u; have := hsh u ur uy; omega⟩)
    ?_ ⟨u0, hu0r, hu0y, hAu0⟩ (Or.inr ⟨x, hpxy, hswx⟩)
  intro v hv
  obtain ⟨b, hb⟩ := of_out hv
  have vr : v ≠ r := fun q => by subst q; have := f.stop b; omega
  have hbv := f.bal v vr
  have hlev := hle v
  by_cases vy : v = y
  · subst v; rw [if_pos rfl]
    have : shade r A B y = 0 := by simp [shade, hy.1, hy.2.1, hy.2.2]
    omega
  · rw [if_neg vy]; right; have := hsh v vr vy; omega

/-! ## 4. Universal Single-Void Closure Under Pure-A Cap (`A v ≤ 2` on `B v = 0`) -/

/-- Helper engine: drains all arcs of `upFlow m y` purely in Layer 1 (`hop1`), immediately
    delegating to `run_switchable_void_one` if any vertex on a path to `y` ever becomes
    both-occupied (`1 ≤ A ∧ 1 ≤ B`), and to `run_even_void_one` once `into G m y = 0`! -/
theorem run_one_void_pureB_upstream (y : V) (yr : y ≠ r) :
    ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) →
    (∀ b, m r b = 0) →
    Sourced G m →
    A y = 0 →
    (∀ v, PathTo m v y → B v = 0 → A v ≤ 2) →
    (∀ u, u ≠ r → u ≠ y → 0 < into G m u →
      1 ≤ A u + B u ∧ 2 * outOf G m u + 1 ≤ A u + B u + into G m u) →
    (∀ v, 0 < outOf G m v →
      if v = y then 2 * outOf G m y ≤ A y + B y + into G m y
      else (A v = 0 → outOf G m v ≤ B v / 2 ∨ 2 * outOf G m v + 1 ≤ B v + into G m v) ∧
           (1 ≤ A v → 2 * outOf G m v + 1 ≤ A v + B v + into G m v)) →
    (∃ u0, 0 < m u0 r ∧ u0 ≠ y ∧ 1 ≤ A u0) →
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  intro k
  induction k with
  | zero =>
    intro A B m e _ _ _ _ _ _ _ ⟨u0, hu0r, _, _⟩
    have none : ∀ a, outOf G m a = 0 := fun a => (total_eq_zero_iff.mp e) a (G.complete a)
    have := none u0; have := le_out (G := G) m u0 r; omega
  | succ k ih =>
    intro A B m e edge stop src hAy0 hpureA occ cap ⟨u0, hu0r, hu0y, hAu0⟩
    by_cases ra : 1 ≤ A r
    · exact done0 ra
    -- If `into G m y = 0`, since `A y = 0`, `out(y) ≤ B y / 2`: finish via `run_even_void_one`!
    by_cases hiny0 : into G m y = 0
    · refine run_even_void_one (fun _ => False) (fun h => h) (k + 1) A B m e edge stop src
        (fun _ _ _ h => h.elim) (fun _ h => h.elim) ?_ ⟨u0, hu0r, fun h => h, hAu0⟩
      intro v hv
      rw [if_neg (fun h => h)]
      refine ⟨fun ⟨_, _, h⟩ => h.elim, ?_⟩
      by_cases vy : v = y
      · subst v; left; have := cap y hv; rw [if_pos rfl] at this; omega
      · have hcv := cap v hv; rw [if_neg vy] at hcv
        by_cases hav : 1 ≤ A v
        · right; exact hcv.2 hav
        · rcases hcv.1 (by omega) with h1 | h1
          · left; omega
          · right; omega
    -- If `u0` is already a source, fire `u0 → r` in Layer 0 and win immediately!
    by_cases hu0_src : into G m u0 = 0
    · have adj : G.adj u0 r := edge u0 r hu0r
      have u0r : u0 ≠ r := fun q => G.irrefl u0 (q ▸ adj)
      have ou0 : 0 < outOf G m u0 := Nat.lt_of_lt_of_le hu0r (le_out m u0 r)
      have hcu0 := (cap u0 ou0); rw [if_neg hu0y] at hcu0
      have hbalu0 := hcu0.2 hAu0
      by_cases ha2 : 2 ≤ A u0
      · exact hop0 adj ha2 (done0 (by simp [hop, u0r.symm]))
      · have hb2 : 2 ≤ B u0 := by omega
        exact lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (done0 (by simp [hop, addBoard, single, u0r.symm])))
    -- Otherwise `0 < into G m y`, pick a source `v` of `upFlow m y`!
    obtain ⟨u_in, hu_in⟩ := of_into (Nat.pos_of_ne_zero hiny0)
    have hpos_up : 0 < upFlow m y u_in y := by
      classical dsimp only [upFlow]; rw [if_pos (Or.inl rfl)]; exact hu_in
    obtain ⟨v, w, hvw_up, hroot_up⟩ := src (upFlow m y) (upFlow_le m y) ⟨u_in, y, hpos_up⟩
    have hroot : into G m v = 0 := upFlow_source_is_source hvw_up hroot_up
    have hvw : 0 < m v w := Nat.lt_of_lt_of_le hvw_up (upFlow_le m y v w)
    have hcond : w = y ∨ PathTo m w y := by
      classical by_cases h : w = y ∨ PathTo m w y
      · exact h
      · simp [upFlow, h] at hvw_up
    have hpvy : PathTo m v y := by
      rcases hcond with rfl | q
      · exact .edge hvw
      · exact .step hvw q
    have hvy : v ≠ y := fun q => PathTo.irrefl src (q ▸ hpvy)
    have hvu0 : v ≠ u0 := fun q => hu0_src (q ▸ hroot)
    have ov_pos : 0 < outOf G m v := Nat.lt_of_lt_of_le hvw (le_out m v w)
    have hcv := cap v ov_pos; rw [if_neg hvy] at hcv
    -- If `1 ≤ A v`: since `2 * out(v) + 1 ≤ A v + B v` and `B v = 0 → A v ≤ 2`, we MUST have `1 ≤ B v`!
    -- Thus `v` is Switchable -> delegate directly to `run_switchable_void_one`!
    by_cases hav : 1 ≤ A v
    · have hbalv : 2 * outOf G m v + 1 ≤ A v + B v := by have := hcv.2 hav; omega
      have hbv : 1 ≤ B v := by
        apply Nat.pos_of_ne_zero; intro h0
        have := hpureA v hpvy h0; omega
      refine run_switchable_void_one y yr (k + 1) A B m e edge stop src occ ?_
        ⟨u0, hu0r, hu0y, hAu0⟩ (Or.inr ⟨v, hpvy, Or.inl ⟨hav, hbv, by omega⟩⟩)
      intro z hz
      by_cases zy : z = y
      · subst z; rw [if_pos rfl]; have := cap y hz; rw [if_pos rfl] at this; exact this
      · rw [if_neg zy]; have hcz := cap z hz; rw [if_neg zy] at hcz
        by_cases haz : 1 ≤ A z
        · exact Or.inr (hcz.2 haz)
        · rcases hcz.1 (by omega) with h1 | h1
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
    -- So `A v = 0`, hence `2 ≤ B v`! Fire `hop1 (v → w)`!
    have hav0 : A v = 0 := by omega
    have hbv2 : 2 ≤ B v := by rcases hcv.1 hav0 with h1 | h1 <;> omega
    have adj : G.adj v w := edge v w hvw
    have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
    have eq1 := put_take hvw
    let m' := take m v w
    have le : ∀ a b, m' a b ≤ m a b := fun _ _ => Nat.sub_le _ _
    have hout : ∀ z, outOf G m z = outOf G m' z + if z = v then 1 else 0 := fun z => by
      have := out_put (G := G) m' v w z; rwa [eq1] at this
    have hin : ∀ z, into G m z = into G m' z + if z = w then 1 else 0 := fun z => by
      have := into_put (G := G) m' v w z; rwa [eq1] at this
    have hsz : size G m' = k := by
      have := size_put (G := G) m' v w; rw [eq1, e] at this; omega
    have hu0r' : 0 < m' u0 r := by
      simp only [m', take]; rw [if_neg (fun h => hvu0 h.1.symm)]; exact hu0r
    refine hop1 adj hbv2 (ih A (hop B v w) m' hsz
      (fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b)))
      (fun b => by have := stop b; have := le r b; omega)
      (fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b)))
      hAy0 ?_ ?_ ?_ ⟨u0, hu0r', hu0y, hAu0⟩)
    · intro z hpzy' hB'0
      have hpzy : PathTo m z y := hpzy'.mono le
      by_cases zv : z = v
      · subst z; omega
      by_cases zw : z = w
      · subst z; simp [hop, vw.symm] at hB'0
      · simp [hop, zv, zw] at hB'0; exact hpureA z hpzy hB'0
    · intro u ur uy hinu'
      have hiu := hin u; have hou := hout u
      have hinu : 0 < into G m u := by omega
      have hocc_u := occ u ur uy hinu
      by_cases uv : u = v
      · subst u; omega
      have ou_eq : outOf G m u = outOf G m' u := by rw [hou, if_neg uv]; omega
      by_cases uw : u = w
      · subst u; rw [if_pos rfl] at hiu; simp [hop, vw.symm]; omega
      · rw [if_neg uw] at hiu; simp [hop, uv, uw]; omega
    · intro z hz
      have hoz := hout z; have hiz := hin z
      by_cases zv : z = v
      · subst z; rw [if_neg hvy]
        refine ⟨fun _ => Or.inl ?_, fun h => by omega⟩
        simp only [hop, if_true]; rw [if_pos rfl] at hoz
        rcases hcv.1 hav0 with h1 | h1 <;> omega
      have oz_eq : outOf G m z = outOf G m' z := by rw [hoz, if_neg zv]; omega
      have hcz := cap z (by omega)
      by_cases zy : z = y
      · subst z; rw [if_pos rfl] at hcz ⊢
        by_cases yw : y = w
        · subst w; rw [if_pos rfl] at hiz; simp [hop, vw.symm]; omega
        · rw [if_neg yw] at hiz; simp [hop, hvy.symm, yw]; omega
      · rw [if_neg zy] at hcz ⊢
        by_cases zw : z = w
        · subst w; rw [if_pos rfl] at hiz
          refine ⟨fun haz0 => ?_, fun haz1 => ?_⟩
          · rcases hcz.1 haz0 with h1 | h1
            · left; simp [hop, vw.symm]; omega
            · right; simp [hop, vw.symm]; omega
          · have := hcz.2 haz1; simp [hop, vw.symm]; omega
        · rw [if_neg zw] at hiz; simp only [hop, if_neg zv, if_neg zw]
          refine ⟨fun haz0 => ?_, fun haz1 => ?_⟩
          · rcases hcz.1 haz0 with h1 | h1
            · left; omega
            · right; omega
          · have := hcz.2 haz1; omega

/-- **Universal Single-Void Closure Under Pure-A Cap (all finite graphs):**
    If `|A| + |B| ≥ 2p`, `y` is the unique doubly empty site, every neighbor of `r` has
    `1 ≤ A u`, and NO Pure-A site holds `≥ 3` pebbles (`∀ v, B v = 0 → A v ≤ 2`),
    then `(Cart G K2Graph) (two A B)` ALWAYS solves `(r, 0)`!
    (Strictly generalizes `hub_near_price` at 1 void: allows arbitrary pairs in `A` on `B ≥ 1`!) -/
theorem one_void_D1_A_wins_of_pureA_cap {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (big : 2 * p ≤ mass G A + mass G B)
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u)
    {y : V} (huniq : ∀ v, Void r A B v → v = y)
    (hpureA : ∀ v, B v = 0 → A v ≤ 2) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  apply Classical.byContradiction; intro bad
  obtain ⟨⟨v0, hv0⟩, _⟩ := hub_price up big bad
  have hy : Void r A B y := huniq v0 hv0 ▸ hv0
  have ra : A r = 0 := Classical.byContradiction fun h => bad (done0 (by omega))
  have rb : B r ≤ 1 := Classical.byContradiction fun h => bad (done1 (by omega))
  have hord := order_le up
  have hms := mass_shade (G := G) (B := B) ra
  have hwin : Solves G (shade r A B) r := up _ (by omega)
  obtain ⟨m, f, src⟩ := sourced_flow hwin
  have hcr : shade r A B r = 0 := by simp [shade]
  have hinr : 0 < into G m r := by have := f.hit; omega
  obtain ⟨u0, hu0r⟩ := of_into hinr
  have hAu0 : 1 ≤ A u0 := hD1 u0 (f.adj u0 r hu0r)
  have hu0y : u0 ≠ y := fun q => by subst q; have := hy.2.1; omega
  have hocc : ∀ u, u ≠ r → u ≠ y → 1 ≤ A u + B u := by
    intro u ur uy
    by_cases h0 : A u = 0 ∧ B u = 0
    · exact absurd (huniq u ⟨ur, h0⟩) uy
    · omega
  have hsh : ∀ u, u ≠ r → u ≠ y → shade r A B u + 1 = A u + B u := fun u ur uy => by
    have := hocc u ur uy; simp only [shade, if_neg ur]; omega
  apply bad
  refine run_one_void_pureB_upstream y hy.1 _ A B m rfl f.adj f.stop src hy.2.1
    (fun v _ hBv0 => hpureA v hBv0)
    (fun u ur uy _ => ⟨hocc u ur uy, by have := f.bal u ur; have := hsh u ur uy; omega⟩)
    ?_ ⟨u0, hu0r, hu0y, hAu0⟩
  intro v hv
  obtain ⟨b, hb⟩ := of_out hv
  have vr : v ≠ r := fun q => by subst q; have := f.stop b; omega
  have hbv := f.bal v vr
  by_cases vy : v = y
  · subst v; rw [if_pos rfl]
    have : shade r A B y = 0 := by simp [shade, hy.1, hy.2.1, hy.2.2]
    omega
  · rw [if_neg vy]
    have := hsh v vr vy
    exact ⟨fun hav0 => Or.inr (by omega), fun _ => by omega⟩

/-- **2-Connected Ecc-3 Single-Void Corollary (allowing `A` to have pairs on `O(B)`!):**
    On any 2-connected ecc-3 graph, if a losing prism board of mass `≥ 2p` has a unique doubly
    empty site `y` and `B` contains a winning sub-board of cost `≤ 8`, then some neighbor `u`
    of `r` MUST satisfy `A u = 0`! (Even when `A` has pairs on odd sites of `B`!) -/
theorem one_void_cheap_win_needs_D1_A_zero (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {A B W : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (leW : leBoard W B) (hW8 : mass G W ≤ 8) (hWwin : Solves G W r)
    {y : V} (huniq : ∀ v, Void r A B v → v = y) :
    ∃ u, G.adj u r ∧ A u = 0 := by
  have up := (piRooted_spec G c r 1).1
  have hgap := gap_pos up bad big
  have hceil : piRooted G c r 1 + 1 ≤ ceilHalfMass G B := by
    have heq : ceilHalfMass G B = oddCount G B + pairSum G B := by
      unfold ceilHalfMass oddCount pairSum
      rw [filter_len_eq_total_prop, ← total_add]
      exact total_congr fun v _ => by by_cases h : B v % 2 = 1 <;> simp [h] <;> omega
    omega
  have hpureA : ∀ v, B v = 0 → A v ≤ 2 := by
    intro v hBv0
    have hno2 := receiver_no_pair_on_even c d k bad hceil leW hW8 hWwin (v := v) (by omega)
    have hle1 : A v ≤ 1 := by
      apply Nat.le_of_not_gt; intro h2
      exact hno2 ⟨A, .refl _, by omega⟩
    omega
  apply Classical.byContradiction; intro hno
  apply bad
  refine one_void_D1_A_wins_of_pureA_cap up big (fun u hu => ?_) huniq hpureA
  apply Nat.pos_of_ne_zero; intro h0
  exact hno ⟨u, hu, h0⟩

end Seven
