import SevenParity
import TransferExact

/-! Higher-abstraction void-bypass and polymatroid parity-annihilation theorems:
    1. `run_even_void_two` & `shade_no_jump_two`: Even-Batch Void-Bypass for 2-delivery
       (all finite graphs, arbitrary number of voids / even-even sites).
    2. `run_even_void_one` & `shade_no_jump_one_of_D1_A`: Even-Batch Void-Bypass for 1-delivery
       when the final step into `r` comes from an `A`-occupied site.
    3. Polymatroid multi-pile parity-annihilation for `ZeroLift.Wins` via `Prepub.CrossingCut`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Even-Batch Void-Bypass Helpers -/

theorem lift0 {A B : Board V} {v : V} (h : 2 ≤ A v)
    (s : Solves (Cart G K2Graph) (two (less A v 2) (addBoard B (single v 1))) (r, 0)) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  refine Solves.of_step ⟨(v, 0), (v, 1), Or.inl ⟨rfl, show (0 : Fin 2) ≠ 1 by decide⟩, h, ?_, ?_, ?_⟩ s
  · simp [two, less]; omega
  · simp [two, addBoard, single]
  · rintro ⟨x, i⟩ n0 n1
    by_cases i0 : i = 0
    · subst i0
      have : x ≠ v := fun q => n0 (by rw [q])
      simp [two, less, this]
    · have i1 : i = 1 := by omega
      subst i1
      have : x ≠ v := fun q => n1 (by rw [q])
      simp [two, addBoard, single, this]

theorem hop_twice_val (X : Board V) {v w : V} (hne : v ≠ w) (x : V) :
    hop (hop X v w) v w x =
      if x = v then X v - 4 else if x = w then X w + 2 else X x := by
  by_cases h1 : x = v
  · subst h1; simp [hop]; omega
  by_cases h2 : x = w
  · subst h2; simp [hop, hne.symm]
  simp [hop, h1, h2]

theorem take_twice_facts {m : Arcs V} {v w : V} (h2 : 2 ≤ m v w) (e : size G m = k) :
    let m' := take (take m v w) v w
    (∀ a b, m' a b ≤ m a b) ∧
    (∀ x, outOf G m x = outOf G m' x + if x = v then 2 else 0) ∧
    (∀ x, into G m x = into G m' x + if x = w then 2 else 0) ∧
    size G m' + 2 = k ∧
    (∀ a b, m' a b = m a b - if a = v ∧ b = w then 2 else 0) := by
  intro m'
  have p1 : 0 < m v w := by omega
  let m1 := take m v w
  have p2 : 0 < m1 v w := by simp [m1, take]; omega
  have eq1 := put_take p1
  have eq2 := put_take p2
  have ho1 : ∀ x, outOf G m x = outOf G m1 x + if x = v then 1 else 0 := fun x => by
    have := out_put (G:=G) m1 v w x; rwa [eq1] at this
  have ho2 : ∀ x, outOf G m1 x = outOf G m' x + if x = v then 1 else 0 := fun x => by
    have := out_put (G:=G) m' v w x; rwa [eq2] at this
  have hi1 : ∀ x, into G m x = into G m1 x + if x = w then 1 else 0 := fun x => by
    have := into_put (G:=G) m1 v w x; rwa [eq1] at this
  have hi2 : ∀ x, into G m1 x = into G m' x + if x = w then 1 else 0 := fun x => by
    have := into_put (G:=G) m' v w x; rwa [eq2] at this
  have hs1 : size G m = size G m1 + 1 := by
    have := size_put (G:=G) m1 v w; rwa [eq1] at this
  have hs2 : size G m1 = size G m' + 1 := by
    have := size_put (G:=G) m' v w; rwa [eq2] at this
  refine ⟨fun a b => Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _),
          fun x => by
            have h1 := ho1 x; have h2 := ho2 x
            by_cases hx : x = v <;> simp [hx] at h1 h2 ⊢ <;> omega,
          fun x => by
            have h1 := hi1 x; have h2 := hi2 x
            by_cases hx : x = w <;> simp [hx] at h1 h2 ⊢ <;> omega,
          by omega,
          fun a b => by simp only [m', take]; split <;> omega⟩

/-! ## 2. Even-Batch Void-Bypass for 2-Delivery (`run_even_void_two` & `shade_no_jump_two`) -/

/-- **Even-Batch Void-Bypass (2-Delivery):**
    Any circulation-free flow `m` on `G` delivering 2 pebbles to `r` where:
    - sites in `S` (`¬ S r`, even in both layers) receive ONLY even-multiplicity arcs from `¬ S`
      and satisfy `2 * out(y) ≤ A(y) + B(y) + in(y)`,
    - sites outside `S` satisfy `2 * out(v) + 1 ≤ A(v) + B(v) + in(v)` (whenever they still have
      an outgoing arc into `S`, or otherwise `out(v) ≤ A(v)/2 + B(v)/2 ∨ 2 * out(v) + 1 ≤ ...`),
    ALWAYS solves `(Cart G K2Graph) (two A B) (r, 0)`! -/
theorem run_even_void_two (S : V → Prop) [DecidablePred S] (nrS : ¬ S r) :
    ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) →
    (∀ b, m r b = 0) →
    Sourced G m →
    (∀ u w, 0 < m u w → S w → ¬ S u ∧ m u w % 2 = 0) →
    (∀ y, S y → A y % 2 = 0 ∧ B y % 2 = 0) →
    (∀ v, 0 < outOf G m v →
      if S v then 2 * outOf G m v ≤ A v + B v + into G m v
      else ((∃ w, 0 < m v w ∧ S w) → 2 * outOf G m v + 1 ≤ A v + B v + into G m v) ∧
           (outOf G m v ≤ A v / 2 + B v / 2 ∨ 2 * outOf G m v + 1 ≤ A v + B v + into G m v)) →
    2 ≤ A r + B r + into G m r →
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A B m e edge stop src evArc evS cap hit2
    by_cases ra : 1 ≤ A r
    · exact done0 ra
    by_cases rb2 : 2 ≤ B r
    · exact done1 rb2
    have hitr : 0 < into G m r := by omega
    obtain ⟨a0, ha0⟩ := of_into hitr
    obtain ⟨v, w0, pos0, root⟩ := src m (fun _ _ => Nat.le_refl _) ⟨a0, r, ha0⟩
    have vr : v ≠ r := fun q => by subst q; have := stop w0; omega
    have ov_pos : 0 < outOf G m v := Nat.lt_of_lt_of_le pos0 (le_out m v w0)
    -- Case 1: `v` has an outgoing arc into some `w ∈ S` -> fire TWO arcs `v → w` in the same layer!
    by_cases hasS : ∃ w, 0 < m v w ∧ S w
    · obtain ⟨w, pos, hSw⟩ := hasS
      have hvw_ev := evArc v w pos hSw
      have hnSv : ¬ S v := hvw_ev.1
      have hm2 : 2 ≤ m v w := by omega
      have adj : G.adj v w := edge v w pos
      have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
      have wr : w ≠ r := fun q => nrS (q ▸ hSw)
      have hcapv := cap v ov_pos
      rw [if_neg hnSv] at hcapv
      have hbalv : 2 * outOf G m v + 1 ≤ A v + B v := by
        have := hcapv.1 ⟨w, pos, hSw⟩; omega
      have h2_out : 2 ≤ outOf G m v := Nat.le_trans hm2 (le_out m v w)
      let m' := take (take m v w) v w
      have htf := take_twice_facts hm2 e
      have le : ∀ a b, m' a b ≤ m a b := htf.1
      have hout : ∀ x, outOf G m x = outOf G m' x + if x = v then 2 else 0 := htf.2.1
      have hin : ∀ x, into G m x = into G m' x + if x = w then 2 else 0 := htf.2.2.1
      have hsz : size G m' + 2 = k := htf.2.2.2.1
      have hval : ∀ a b, m' a b = m a b - if a = v ∧ b = w then 2 else 0 := htf.2.2.2.2
      have edge' : ∀ a b, 0 < m' a b → G.adj a b :=
        fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b))
      have stop' : ∀ b, m' r b = 0 := fun b => by have := stop b; have := le r b; omega
      have src' : Sourced G m' := fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b))
      have evArc' : ∀ u z, 0 < m' u z → S z → ¬ S u ∧ m' u z % 2 = 0 := by
        intro u z hpos hSz
        have h1 := evArc u z (Nat.lt_of_lt_of_le hpos (le u z)) hSz
        refine ⟨h1.1, ?_⟩
        rw [hval u z]; split <;> omega
      -- Common continuation after firing 2 same-layer arcs from `v` to `w`
      have finish2 : ∀ A1 B1 : Board V,
          (∀ x, x ≠ v → x ≠ w → A1 x = A x ∧ B1 x = B x) →
          ((A1 w = A w + 2 ∧ B1 w = B w) ∨ (A1 w = A w ∧ B1 w = B w + 2)) →
          (0 < outOf G m' v → 2 * outOf G m' v + 1 ≤ A1 v + B1 v) →
          Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
        intro A1 B1 hrest hw_upd hv_bal
        refine ih (size G m') (by omega) A1 B1 m' rfl edge' stop' src' evArc' ?_ ?_ ?_
        · intro y hSy
          have hy := evS y hSy
          by_cases yv : y = v
          · exact absurd (yv ▸ hSy) hnSv
          by_cases yw : y = w
          · subst yw; rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · have := hrest y yv yw; omega
        · intro x hx
          have hox := hout x; have hix := hin x
          by_cases xv : x = v
          · subst xv
            rw [if_neg hnSv]
            have h1 := hv_bal hx
            exact ⟨fun _ => by omega, Or.inr (by omega)⟩
          have ox_eq : outOf G m x = outOf G m' x := by rw [hox, if_neg xv]; omega
          have hcx := cap x (by omega)
          by_cases xw : x = w
          · subst xw
            rw [if_pos hSw] at hcx ⊢
            rw [if_pos rfl] at hix
            rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · have hr := hrest x xv xw
            rw [if_neg xw] at hix
            by_cases hSx : S x
            · rw [if_pos hSx] at hcx ⊢; omega
            · rw [if_neg hSx] at hcx ⊢
              refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
              · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le x z), hSz⟩; omega
              · rcases hcx.2 with h1 | h1
                · left; omega
                · right; omega
        · have hir := hin r; rw [if_neg wr.symm] at hir
          have hrr := hrest r vr.symm wr.symm; omega
      -- Now choose how `v` fires 2 same-layer arcs to `w`!
      by_cases ha4 : 4 ≤ A v
      · refine hop0 adj (by omega) (hop0 adj (by simp [hop]; omega) (finish2 _ _ ?_ ?_ ?_))
        · intro x xv xw; rw [hop_twice_val A vw x]; simp [xv, xw]
        · left; rw [hop_twice_val A vw w]; simp [vw.symm]
        · intro _; rw [hop_twice_val A vw v]; simp; have := hout v; simp at this; omega
      by_cases hb4 : 4 ≤ B v
      · refine hop1 adj (by omega) (hop1 adj (by simp [hop]; omega) (finish2 _ _ ?_ ?_ ?_))
        · intro x xv xw; rw [hop_twice_val B vw x]; simp [xv, xw]
        · right; rw [hop_twice_val B vw w]; simp [vw.symm]
        · intro _; rw [hop_twice_val B vw v]; simp; have := hout v; simp at this; omega
      -- Since A v ≤ 3 and B v ≤ 3, A v + B v ≤ 6, so outOf G m v = 2 and outOf G m' v = 0!
      have hov_out0 : outOf G m' v = 0 := by
        have := hout v; rw [if_pos rfl] at this
        have := le_out (G:=G) m v w; omega
      by_cases ha3 : A v = 3
      · -- (3, 2) or (3, 3): cross 1 -> 0 once gives (4, B v - 2), then hop0 twice!
        have hb2 : 2 ≤ B v := by omega
        refine lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (hop0 adj (by simp [hop, addBoard, single]; omega) (finish2 _ _ ?_ ?_ ?_)))
        · intro x xv xw
          rw [hop_twice_val _ vw x]
          simp [xv, xw, addBoard, single, less]
        · left; rw [hop_twice_val _ vw w]; simp [vw.symm, addBoard, single, less]
        · intro h; omega
      · -- A v = 2 and B v = 3: cross 0 -> 1 once gives (0, 4), then hop1 twice!
        have ha2 : 2 ≤ A v := by omega
        have hb3 : B v = 3 := by omega
        refine lift0 ha2 (hop1 adj (by simp [addBoard, single]; omega)
          (hop1 adj (by simp [hop, addBoard, single]; omega) (finish2 _ _ ?_ ?_ ?_)))
        · intro x xv xw
          rw [hop_twice_val _ vw x]
          simp [xv, xw, addBoard, single, less]
        · right; rw [hop_twice_val _ vw w]; simp [vw.symm, addBoard, single, less]
        · intro h; omega
    -- Case 2: `v` has NO outgoing arc into `S` -> fire ONE arc `v → w0` (`¬ S w0`)!
    have hnSw0 : ¬ S w0 := fun h => hasS ⟨w0, pos0, h⟩
    have adj : G.adj v w0 := edge v w0 pos0
    have vw0 : v ≠ w0 := fun q => G.irrefl v (q ▸ adj)
    have eq1 := put_take pos0
    let m' := take m v w0
    have le : ∀ a b, m' a b ≤ m a b := fun _ _ => Nat.sub_le _ _
    have hout : ∀ x, outOf G m x = outOf G m' x + if x = v then 1 else 0 := fun x => by
      have := out_put (G:=G) m' v w0 x; rwa [eq1] at this
    have hin : ∀ x, into G m x = into G m' x + if x = w0 then 1 else 0 := fun x => by
      have := into_put (G:=G) m' v w0 x; rwa [eq1] at this
    have hsz : size G m' + 1 = k := by
      have := size_put (G:=G) m' v w0; rw [eq1, e] at this; omega
    have edge' : ∀ a b, 0 < m' a b → G.adj a b :=
      fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b))
    have stop' : ∀ b, m' r b = 0 := fun b => by have := stop b; have := le r b; omega
    have src' : Sourced G m' := fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b))
    have evArc' : ∀ u z, 0 < m' u z → S z → ¬ S u ∧ m' u z % 2 = 0 := by
      intro u z hpos hSz
      have h1 := evArc u z (Nat.lt_of_lt_of_le hpos (le u z)) hSz
      have hne_pair : ¬ (u = v ∧ z = w0) := fun ⟨_, h2⟩ => hnSw0 (h2 ▸ hSz)
      have heq_uz : m' u z = m u z := by simp [m', take, hne_pair]
      rw [heq_uz]; exact h1
    have hpairs : outOf G m v ≤ A v / 2 + B v / 2 := by
      have hc := cap v ov_pos
      by_cases hSv : S v
      · rw [if_pos hSv] at hc; have := evS v hSv; omega
      · rw [if_neg hSv] at hc; rcases hc.2 with h1 | h1 <;> omega
    have finish1 : ∀ A1 B1 : Board V,
        (∀ x, x ≠ v → x ≠ w0 → A1 x = A x ∧ B1 x = B x) →
        ((A1 w0 = A w0 + 1 ∧ B1 w0 = B w0) ∨ (A1 w0 = A w0 ∧ B1 w0 = B w0 + 1)) →
        (S v → A1 v % 2 = 0 ∧ B1 v % 2 = 0 ∧ 2 * outOf G m' v ≤ A1 v + B1 v) →
        (¬ S v → outOf G m' v ≤ A1 v / 2 + B1 v / 2) →
        Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
      intro A1 B1 hrest hw_upd hv_S hv_nS
      refine ih (size G m') (by omega) A1 B1 m' rfl edge' stop' src' evArc' ?_ ?_ ?_
      · intro y hSy
        by_cases yv : y = v
        · subst yv; exact ⟨(hv_S hSy).1, (hv_S hSy).2.1⟩
        have yw0 : y ≠ w0 := fun q => hnSw0 (q ▸ hSy)
        have := hrest y yv yw0; have := evS y hSy; omega
      · intro x hx
        have hox := hout x; have hix := hin x
        by_cases xv : x = v
        · subst x
          by_cases hSv : S v
          · rw [if_pos hSv]; have := hv_S hSv; omega
          · rw [if_neg hSv]
            refine ⟨fun ⟨z, hz, hSz⟩ => (hasS ⟨z, Nat.lt_of_lt_of_le hz (le v z), hSz⟩).elim,
                    Or.inl (hv_nS hSv)⟩
        have ox_eq : outOf G m x = outOf G m' x := by rw [hox, if_neg xv]; omega
        have hcx := cap x (by omega)
        by_cases xw0 : x = w0
        · subst x
          rw [if_neg hnSw0] at hcx ⊢
          rw [if_pos rfl] at hix
          rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
            · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le w0 z), hSz⟩; omega
            · rcases hcx.2 with h3 | h3
              · left; omega
              · right; omega
          · refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
            · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le w0 z), hSz⟩; omega
            · rcases hcx.2 with h3 | h3
              · left; omega
              · right; omega
        · have hr := hrest x xv xw0
          rw [if_neg xw0] at hix
          by_cases hSx : S x
          · rw [if_pos hSx] at hcx ⊢; omega
          · rw [if_neg hSx] at hcx ⊢
            refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
            · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le x z), hSz⟩; omega
            · rcases hcx.2 with h3 | h3
              · left; omega
              · right; omega
      · have hir := hin r
        by_cases rw0 : r = w0
        · subst rw0; rw [if_pos rfl] at hir
          rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rw [if_neg rw0] at hir; have := hrest r vr.symm rw0; omega
    by_cases ha2 : 2 ≤ A v
    · refine hop0 adj ha2 (finish1 _ _ ?_ ?_ ?_ ?_)
      · intro x xv xw0; simp [hop, xv, xw0]
      · left; simp [hop, vw0.symm]
      · intro hSv; have := evS v hSv; have := cap v ov_pos; rw [if_pos hSv] at this
        have := hout v; simp [hop] at this ⊢; omega
      · intro _; have := hout v; simp [hop] at this ⊢; omega
    · have hb2 : 2 ≤ B v := by omega
      refine hop1 adj hb2 (finish1 _ _ ?_ ?_ ?_ ?_)
      · intro x xv xw0; simp [hop, xv, xw0]
      · right; simp [hop, vw0.symm]
      · intro hSv; have := evS v hSv; have := cap v ov_pos; rw [if_pos hSv] at this
        have := hout v; simp [hop] at this ⊢; omega
      · intro _; have := hout v; simp [hop] at this ⊢; omega

/-- **Corollary (`shade_no_jump_two`):**
    In ANY losing prism board `(A, B)`, `shade(r, A, B)` CANNOT deliver 2 pebbles to `r` via
    ANY circulation-free flow whose incoming arcs into voids (or even-even sites!) come in even
    batches from non-voids (in particular, via 4-to-1 jumps across ANY void). -/
theorem shade_no_jump_two {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {m : Arcs V} (edge : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0)
    (src : Sourced G m)
    (evArc : ∀ u w, 0 < m u w → Void r A B w → ¬ Void r A B u ∧ m u w % 2 = 0)
    (bal : ∀ v, v ≠ r → 2 * outOf G m v ≤ shade r A B v + into G m v) :
    into G m r + B r < 2 := by
  apply Nat.lt_of_not_ge; intro h2
  have ra : A r = 0 := Classical.byContradiction fun h => bad (done0 (by omega))
  apply bad
  refine run_even_void_two (Void r A B) (fun h => h.1 rfl) _ A B m rfl edge stop src evArc
    (fun y hy => ⟨by have := hy.2.1; omega, by have := hy.2.2; omega⟩) ?_ (by omega)
  intro v hv
  obtain ⟨b, hb⟩ := of_out hv
  have vr : v ≠ r := fun q => by subst q; have := stop b; omega
  have hbv := bal v vr
  by_cases hVv : Void r A B v
  · rw [if_pos hVv]
    have hsh : shade r A B v = 0 := by simp [shade, vr, hVv.2.1, hVv.2.2]
    omega
  · rw [if_neg hVv]
    have hocc : 1 ≤ A v + B v := by
      unfold Void at hVv
      by_cases h0 : A v = 0 ∧ B v = 0
      · exact absurd ⟨vr, h0⟩ hVv
      · omega
    have hsh : shade r A B v + 1 = A v + B v := by simp [shade, vr]; omega
    exact ⟨fun _ => by omega, Or.inr (by omega)⟩

/-! ## 3. Even-Batch Void-Bypass for 1-Delivery with an `A`-Occupied Root-Neighbor -/

/-- **Even-Batch Void-Bypass (1-Delivery via `A`-Occupied Neighbor of `r`):**
    If a circulation-free flow `m` satisfies the Even-Void invariant and has AT LEAST ONE
    arc `u → r` from a non-void site `u` with `1 ≤ A u`, then `(two A B)` wins at `(r, 0)`! -/
theorem run_even_void_one (S : V → Prop) [DecidablePred S] (nrS : ¬ S r) :
    ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) →
    (∀ b, m r b = 0) →
    Sourced G m →
    (∀ u w, 0 < m u w → S w → ¬ S u ∧ m u w % 2 = 0) →
    (∀ y, S y → A y % 2 = 0 ∧ B y % 2 = 0) →
    (∀ v, 0 < outOf G m v →
      if S v then 2 * outOf G m v ≤ A v + B v + into G m v
      else ((∃ w, 0 < m v w ∧ S w) → 2 * outOf G m v + 1 ≤ A v + B v + into G m v) ∧
           (outOf G m v ≤ A v / 2 + B v / 2 ∨ 2 * outOf G m v + 1 ≤ A v + B v + into G m v)) →
    (∃ u, 0 < m u r ∧ ¬ S u ∧ 1 ≤ A u) →
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A B m e edge stop src evArc evS cap ⟨u0, hu0r, hnu0S, hAu0⟩
    by_cases ra : 1 ≤ A r
    · exact done0 ra
    obtain ⟨v, w0, pos0, root⟩ := src m (fun _ _ => Nat.le_refl _) ⟨u0, r, hu0r⟩
    have vr : v ≠ r := fun q => by subst q; have := stop w0; omega
    have ov_pos : 0 < outOf G m v := Nat.lt_of_lt_of_le pos0 (le_out m v w0)
    -- If `v` itself has `0 < m v r ∧ ¬ S v ∧ 1 ≤ A v`, fire `v → r` in Layer 0 and deliver immediately.
    by_cases hwin_now : 0 < m v r ∧ ¬ S v ∧ 1 ≤ A v
    · have adj : G.adj v r := edge v r hwin_now.1
      have hcapv := cap v ov_pos
      rw [if_neg hwin_now.2.1] at hcapv
      have hpairs : 1 ≤ A v / 2 + B v / 2 := by
        rcases hcapv.2 with h1 | h1 <;> omega
      by_cases ha2 : 2 ≤ A v
      · exact hop0 adj ha2 (done0 (by simp [hop, vr.symm]))
      · have hb2 : 2 ≤ B v := by omega
        exact lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (done0 (by simp [hop, addBoard, single, vr.symm])))
    -- Otherwise `v ≠ u0`!
    have hvu0 : v ≠ u0 := fun q => hwin_now ⟨q ▸ hu0r, q ▸ hnu0S, q ▸ hAu0⟩
    -- Case 1: `v` has an outgoing arc into some `w ∈ S` -> fire TWO same-layer arcs `v → w`!
    by_cases hasS : ∃ w, 0 < m v w ∧ S w
    · obtain ⟨w, pos, hSw⟩ := hasS
      have hvw_ev := evArc v w pos hSw
      have hnSv : ¬ S v := hvw_ev.1
      have hm2 : 2 ≤ m v w := by omega
      have adj : G.adj v w := edge v w pos
      have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
      have wr : w ≠ r := fun q => nrS (q ▸ hSw)
      have wu0 : w ≠ u0 := fun q => hnu0S (q ▸ hSw)
      have hcapv := cap v ov_pos
      rw [if_neg hnSv] at hcapv
      have hbalv : 2 * outOf G m v + 1 ≤ A v + B v := by
        have := hcapv.1 ⟨w, pos, hSw⟩; omega
      have h2_out : 2 ≤ outOf G m v := Nat.le_trans hm2 (le_out m v w)
      let m' := take (take m v w) v w
      have htf := take_twice_facts hm2 e
      have le : ∀ a b, m' a b ≤ m a b := htf.1
      have hout : ∀ x, outOf G m x = outOf G m' x + if x = v then 2 else 0 := htf.2.1
      have hin : ∀ x, into G m x = into G m' x + if x = w then 2 else 0 := htf.2.2.1
      have hsz : size G m' + 2 = k := htf.2.2.2.1
      have hval : ∀ a b, m' a b = m a b - if a = v ∧ b = w then 2 else 0 := htf.2.2.2.2
      have edge' : ∀ a b, 0 < m' a b → G.adj a b :=
        fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b))
      have stop' : ∀ b, m' r b = 0 := fun b => by have := stop b; have := le r b; omega
      have src' : Sourced G m' := fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b))
      have evArc' : ∀ u z, 0 < m' u z → S z → ¬ S u ∧ m' u z % 2 = 0 := by
        intro u z hpos hSz
        have h1 := evArc u z (Nat.lt_of_lt_of_le hpos (le u z)) hSz
        refine ⟨h1.1, ?_⟩
        rw [hval u z]; split <;> omega
      have hu0_keep : 0 < m' u0 r := by
        rw [hval u0 r, if_neg (fun h => hvu0 h.1.symm)]; exact hu0r
      have finish2 : ∀ A1 B1 : Board V,
          (∀ x, x ≠ v → x ≠ w → A1 x = A x ∧ B1 x = B x) →
          ((A1 w = A w + 2 ∧ B1 w = B w) ∨ (A1 w = A w ∧ B1 w = B w + 2)) →
          (0 < outOf G m' v → 2 * outOf G m' v + 1 ≤ A1 v + B1 v) →
          Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
        intro A1 B1 hrest hw_upd hv_bal
        refine ih (size G m') (by omega) A1 B1 m' rfl edge' stop' src' evArc' ?_ ?_
          ⟨u0, hu0_keep, hnu0S, by have := hrest u0 hvu0.symm wu0.symm; omega⟩
        · intro y hSy
          have hy := evS y hSy
          by_cases yv : y = v
          · exact absurd (yv ▸ hSy) hnSv
          by_cases yw : y = w
          · subst yw; rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · have := hrest y yv yw; omega
        · intro x hx
          have hox := hout x; have hix := hin x
          by_cases xv : x = v
          · subst xv; rw [if_neg hnSv]
            have h1 := hv_bal hx
            exact ⟨fun _ => by omega, Or.inr (by omega)⟩
          have ox_eq : outOf G m x = outOf G m' x := by rw [hox, if_neg xv]; omega
          have hcx := cap x (by omega)
          by_cases xw : x = w
          · subst xw; rw [if_pos hSw] at hcx ⊢; rw [if_pos rfl] at hix
            rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · have hr := hrest x xv xw; rw [if_neg xw] at hix
            by_cases hSx : S x
            · rw [if_pos hSx] at hcx ⊢; omega
            · rw [if_neg hSx] at hcx ⊢
              refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
              · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le x z), hSz⟩; omega
              · rcases hcx.2 with h1 | h1
                · left; omega
                · right; omega
      by_cases ha4 : 4 ≤ A v
      · refine hop0 adj (by omega) (hop0 adj (by simp [hop]; omega) (finish2 _ _ ?_ ?_ ?_))
        · intro x xv xw; rw [hop_twice_val A vw x]; simp [xv, xw]
        · left; rw [hop_twice_val A vw w]; simp [vw.symm]
        · intro _; rw [hop_twice_val A vw v]; simp; have := hout v; simp at this; omega
      by_cases hb4 : 4 ≤ B v
      · refine hop1 adj (by omega) (hop1 adj (by simp [hop]; omega) (finish2 _ _ ?_ ?_ ?_))
        · intro x xv xw; rw [hop_twice_val B vw x]; simp [xv, xw]
        · right; rw [hop_twice_val B vw w]; simp [vw.symm]
        · intro _; rw [hop_twice_val B vw v]; simp; have := hout v; simp at this; omega
      have hov_out0 : outOf G m' v = 0 := by
        have := hout v; rw [if_pos rfl] at this
        have := le_out (G:=G) m v w; omega
      by_cases ha3 : A v = 3
      · have hb2 : 2 ≤ B v := by omega
        refine lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (hop0 adj (by simp [hop, addBoard, single]; omega) (finish2 _ _ ?_ ?_ ?_)))
        · intro x xv xw; rw [hop_twice_val _ vw x]; simp [xv, xw, addBoard, single, less]
        · left; rw [hop_twice_val _ vw w]; simp [vw.symm, addBoard, single, less]
        · intro h; omega
      · have ha2 : 2 ≤ A v := by omega
        have hb3 : B v = 3 := by omega
        refine lift0 ha2 (hop1 adj (by simp [addBoard, single]; omega)
          (hop1 adj (by simp [hop, addBoard, single]; omega) (finish2 _ _ ?_ ?_ ?_)))
        · intro x xv xw; rw [hop_twice_val _ vw x]; simp [xv, xw, addBoard, single, less]
        · right; rw [hop_twice_val _ vw w]; simp [vw.symm, addBoard, single, less]
        · intro h; omega
    -- Case 2: `v` has NO outgoing arc into `S` -> fire ONE arc `v → w0`!
    have hnSw0 : ¬ S w0 := fun h => hasS ⟨w0, pos0, h⟩
    have adj : G.adj v w0 := edge v w0 pos0
    have vw0 : v ≠ w0 := fun q => G.irrefl v (q ▸ adj)
    have eq1 := put_take pos0
    let m' := take m v w0
    have le : ∀ a b, m' a b ≤ m a b := fun _ _ => Nat.sub_le _ _
    have hout : ∀ x, outOf G m x = outOf G m' x + if x = v then 1 else 0 := fun x => by
      have := out_put (G:=G) m' v w0 x; rwa [eq1] at this
    have hin : ∀ x, into G m x = into G m' x + if x = w0 then 1 else 0 := fun x => by
      have := into_put (G:=G) m' v w0 x; rwa [eq1] at this
    have hsz : size G m' + 1 = k := by
      have := size_put (G:=G) m' v w0; rw [eq1, e] at this; omega
    have edge' : ∀ a b, 0 < m' a b → G.adj a b :=
      fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b))
    have stop' : ∀ b, m' r b = 0 := fun b => by have := stop b; have := le r b; omega
    have src' : Sourced G m' := fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b))
    have evArc' : ∀ u z, 0 < m' u z → S z → ¬ S u ∧ m' u z % 2 = 0 := by
      intro u z hpos hSz
      have h1 := evArc u z (Nat.lt_of_lt_of_le hpos (le u z)) hSz
      have hne_pair : ¬ (u = v ∧ z = w0) := fun ⟨_, h2⟩ => hnSw0 (h2 ▸ hSz)
      have heq_uz : m' u z = m u z := by simp [m', take, hne_pair]
      rw [heq_uz]; exact h1
    have hu0_keep : 0 < m' u0 r := by
      simp only [m', take]; rw [if_neg (fun h => hvu0 h.1.symm)]; exact hu0r
    have hpairs : outOf G m v ≤ A v / 2 + B v / 2 := by
      have hc := cap v ov_pos
      by_cases hSv : S v
      · rw [if_pos hSv] at hc; have := evS v hSv; omega
      · rw [if_neg hSv] at hc; rcases hc.2 with h1 | h1 <;> omega
    have finish1 : ∀ A1 B1 : Board V,
        (∀ x, x ≠ v → x ≠ w0 → A1 x = A x ∧ B1 x = B x) →
        ((A1 w0 = A w0 + 1 ∧ B1 w0 = B w0) ∨ (A1 w0 = A w0 ∧ B1 w0 = B w0 + 1)) →
        (S v → A1 v % 2 = 0 ∧ B1 v % 2 = 0 ∧ 2 * outOf G m' v ≤ A1 v + B1 v) →
        (¬ S v → outOf G m' v ≤ A1 v / 2 + B1 v / 2) →
        Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
      intro A1 B1 hrest hw_upd hv_S hv_nS
      have hAu0' : 1 ≤ A1 u0 := by
        by_cases u0w0 : u0 = w0
        · subst u0w0; rcases hw_upd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · have := hrest u0 hvu0.symm u0w0; omega
      refine ih (size G m') (by omega) A1 B1 m' rfl edge' stop' src' evArc' ?_ ?_
        ⟨u0, hu0_keep, hnu0S, hAu0'⟩
      · intro y hSy
        by_cases yv : y = v
        · subst yv; exact ⟨(hv_S hSy).1, (hv_S hSy).2.1⟩
        have yw0 : y ≠ w0 := fun q => hnSw0 (q ▸ hSy)
        have := hrest y yv yw0; have := evS y hSy; omega
      · intro x hx
        have hox := hout x; have hix := hin x
        by_cases xv : x = v
        · subst x
          by_cases hSv : S v
          · rw [if_pos hSv]; have := hv_S hSv; omega
          · rw [if_neg hSv]
            refine ⟨fun ⟨z, hz, hSz⟩ => (hasS ⟨z, Nat.lt_of_lt_of_le hz (le v z), hSz⟩).elim,
                    Or.inl (hv_nS hSv)⟩
        have ox_eq : outOf G m x = outOf G m' x := by rw [hox, if_neg xv]; omega
        have hcx := cap x (by omega)
        by_cases xw0 : x = w0
        · subst x; rw [if_neg hnSw0] at hcx ⊢; rw [if_pos rfl] at hix
          rcases hw_upd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
            · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le w0 z), hSz⟩; omega
            · rcases hcx.2 with h3 | h3
              · left; omega
              · right; omega
          · refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
            · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le w0 z), hSz⟩; omega
            · rcases hcx.2 with h3 | h3
              · left; omega
              · right; omega
        · have hr := hrest x xv xw0; rw [if_neg xw0] at hix
          by_cases hSx : S x
          · rw [if_pos hSx] at hcx ⊢; omega
          · rw [if_neg hSx] at hcx ⊢
            refine ⟨fun ⟨z, hz, hSz⟩ => ?_, ?_⟩
            · have := hcx.1 ⟨z, Nat.lt_of_lt_of_le hz (le x z), hSz⟩; omega
            · rcases hcx.2 with h3 | h3
              · left; omega
              · right; omega
    by_cases ha2 : 2 ≤ A v
    · refine hop0 adj ha2 (finish1 _ _ ?_ ?_ ?_ ?_)
      · intro x xv xw0; simp [hop, xv, xw0]
      · left; simp [hop, vw0.symm]
      · intro hSv; have := evS v hSv; have := cap v ov_pos; rw [if_pos hSv] at this
        have := hout v; simp [hop] at this ⊢; omega
      · intro _; have := hout v; simp [hop] at this ⊢; omega
    · have hb2 : 2 ≤ B v := by omega
      refine hop1 adj hb2 (finish1 _ _ ?_ ?_ ?_ ?_)
      · intro x xv xw0; simp [hop, xv, xw0]
      · right; simp [hop, vw0.symm]
      · intro hSv; have := evS v hSv; have := cap v ov_pos; rw [if_pos hSv] at this
        have := hout v; simp [hop] at this ⊢; omega
      · intro _; have := hout v; simp [hop] at this ⊢; omega

/-- **Corollary (`shade_no_jump_one_D1_A`):**
    In ANY losing prism board `(A, B)`, if EVERY neighbor of `r` has `1 ≤ A u`, then `shade`
    (of mass `p + δ + |Void| + 1`) CANNOT EVEN DELIVER `1` pebble to `r` via ANY Even-Void-Flow
    (allowing 4-to-1 jumps across EVERY void in `D_2 ∪ D_3`!). -/
theorem shade_no_jump_one_D1_A {A B : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u)
    {m : Arcs V} (edge : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0)
    (src : Sourced G m)
    (evArc : ∀ u w, 0 < m u w → Void r A B w → ¬ Void r A B u ∧ m u w % 2 = 0)
    (bal : ∀ v, v ≠ r → 2 * outOf G m v ≤ shade r A B v + into G m v) :
    into G m r = 0 := by
  apply Nat.eq_zero_of_not_pos; intro hpos
  obtain ⟨u, hur⟩ := of_into hpos
  have hAu : 1 ≤ A u := hD1 u (edge u r hur)
  have hnuV : ¬ Void r A B u := fun h => by have := h.2.1; omega
  apply bad
  refine run_even_void_one (Void r A B) (fun h => h.1 rfl) _ A B m rfl edge stop src evArc
    (fun y hy => ⟨by have := hy.2.1; omega, by have := hy.2.2; omega⟩) ?_ ⟨u, hur, hnuV, hAu⟩
  intro v hv
  obtain ⟨b, hb⟩ := of_out hv
  have vr : v ≠ r := fun q => by subst q; have := stop b; omega
  have hbv := bal v vr
  by_cases hVv : Void r A B v
  · rw [if_pos hVv]
    have hsh : shade r A B v = 0 := by simp [shade, vr, hVv.2.1, hVv.2.2]
    omega
  · rw [if_neg hVv]
    have hocc : 1 ≤ A v + B v := by
      unfold Void at hVv
      by_cases h0 : A v = 0 ∧ B v = 0
      · exact absurd ⟨vr, h0⟩ hVv
      · omega
    have hsh : shade r A B v + 1 = A v + B v := by simp [shade, vr]; omega
    exact ⟨fun _ => by omega, Or.inr (by omega)⟩

/-! ## 4. Polymatroid Multi-Pile Parity-Annihilation for `ZeroLift.Wins` (all finite graphs) -/

/-- Exact polymatroid sufficiency for `ZeroLift.Wins` via `Prepub.CrossingCut.exact_zero`. -/
theorem zeroLift_of_cut_bound {A B T : Board V}
    (hcut : ∀ c : Prepub.Cut G, Prepub.CrossingCut.load c T ≤ Prepub.CrossingCut.bound c B)
    (hwin : Solves G (addBoard A T) r) :
    ZeroLift.Wins G r A B := by
  obtain ⟨E, hrE, hleE⟩ := Prepub.CrossingCut.exact_zero.mpr hcut
  exact ⟨E, hrE, solves_mono G (fun v => Nat.add_le_add_left (hleE v) (A v)) hwin⟩

/-- A pair site `x` (`2 ≤ B x`) can transfer 1 unit to `v` in the polymatroid `P(B)` whenever
    no cut separating `x` from `v` has an odd-free boundary `mid c`. -/
theorem cut_bound_transfer_one {B : Board V} {x v : V} (hx2 : 2 ≤ B x)
    (hsep : ∀ c : Prepub.Cut G, c.a x = true → c.a v = false →
      ∃ u, Prepub.mid G c u = true ∧ B u % 2 = 1) :
    ∀ c : Prepub.Cut G,
      Prepub.CrossingCut.load c (addBoard (less (halfFloor B) x 1) (single v 1)) ≤
      Prepub.CrossingCut.bound c B := by
  intro c
  unfold Prepub.CrossingCut.bound
  have hload_split :
      Prepub.CrossingCut.load c (addBoard (less (halfFloor B) x 1) (single v 1)) =
      Prepub.CrossingCut.load c (less (halfFloor B) x 1) +
      Prepub.CrossingCut.load c (single v 1) :=
    Prepub.CrossingCut.load_add c _ _
  rw [hload_split]
  have hdec : Prepub.CrossingCut.load c (less (halfFloor B) x 1) +
      (if c.a x = false then 1 else 0) = Prepub.CrossingCut.load c (halfFloor B) := by
    have hwhole : addBoard (less (halfFloor B) x 1) (single x 1) = halfFloor B := by
      funext u; unfold addBoard less single halfFloor; split
      · next q => subst q; omega
      · rfl
    have h1 := Prepub.CrossingCut.load_add c (less (halfFloor B) x 1) (single x 1)
    rw [hwhole] at h1
    have hsx : Prepub.CrossingCut.load c (single x 1) = if c.a x = false then 1 else 0 := by
      unfold Prepub.CrossingCut.load Prepub.part Prepub.outside mass single
      by_cases hax : c.a x = false
      · rw [if_pos hax]
        have heq : total G.verts (fun u => if (!c.a u) = true then (if u = x then 1 else 0) else 0) =
            total G.verts (fun u => if u = x then 1 else 0) :=
          total_congr fun u _ => by
            by_cases hux : u = x
            · subst hux; simp [hax]
            · simp [hux]
        rw [heq, total_ite_eq G.nodup (G.complete x) 1]
      · rw [if_neg hax]
        exact total_zero_of_all_zero fun u _ => by
          by_cases hux : u = x
          · subst hux; cases h : c.a u <;> simp_all
          · simp [hux]
    rw [hsx] at h1; exact h1.symm
  have hsv : Prepub.CrossingCut.load c (single v 1) = if c.a v = false then 1 else 0 := by
    unfold Prepub.CrossingCut.load Prepub.part Prepub.outside mass single
    by_cases hav : c.a v = false
    · rw [if_pos hav]
      have heq : total G.verts (fun u => if (!c.a u) = true then (if u = v then 1 else 0) else 0) =
          total G.verts (fun u => if u = v then 1 else 0) :=
        total_congr fun u _ => by
          by_cases huv : u = v
          · subst huv; simp [hav]
          · simp [huv]
      rw [heq, total_ite_eq G.nodup (G.complete v) 1]
    · rw [if_neg hav]
      exact total_zero_of_all_zero fun u _ => by
        by_cases huv : u = v
        · subst huv; cases h : c.a u <;> simp_all
        · simp [huv]
  rw [hsv]
  cases hax : c.a x <;> cases hav : c.a v <;> simp [hax] at hdec ⊢
  · omega
  · omega
  · obtain ⟨u, hmu, hbu⟩ := hsep c hax hav
    have hrem : 1 ≤ Prepub.part G (Prepub.mid G c) (Prepub.CrossingCut.rems B) := by
      unfold Prepub.part mass Prepub.CrossingCut.rems
      have hle := le_total_of_mem (f := fun z => if Prepub.mid G c z = true then B z % 2 else 0)
        (G.complete u)
      simp only [hmu, if_true] at hle; omega
    omega
  · omega

/-- Odd-cut connectivity condition on `B`: no cut separates a pair site of `B` from an odd
    site of `B` without containing an odd site of `B` in its boundary `mid c`. -/
def OddConn (G : Graph V) (B : Board V) : Prop :=
  ∀ x v, 2 ≤ B x → B v % 2 = 1 →
    ∀ c : Prepub.Cut G, c.a x = true → c.a v = false →
      ∃ u, Prepub.mid G c u = true ∧ B u % 2 = 1

/-- **Universal Multi-Pile All-Odd Parity-Annihilation Theorem:**
    On ANY graph `G`, for ANY multi-pile donor `B` with `OddConn G B`, `A ≤ 1`, `s = 1`
    (`|A| + P(B) + 1 ≥ p`), if every pair site of `L₀ = A + ⌊B/2⌋` is odd and there is ANY
    plain odd site `v ∈ O(B)` with `B v = 1 ∧ A v = 0`, then **`ZeroLift.Wins G r A B`**! -/
theorem multi_pile_all_odd_wins {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (hsize : p ≤ mass G A + pairSum G B + 1) (ar : A r = 0) (br : B r = 0)
    (ha1 : ∀ u, A u ≤ 1) (hconn : OddConn G B)
    (hoddL : ∀ u, 2 ≤ addBoard A (halfFloor B) u → addBoard A (halfFloor B) u % 2 = 1)
    {v : V} (hBv1 : B v = 1) (hAv0 : A v = 0) :
    ZeroLift.Wins G r A B := by
  let L := addBoard A (halfFloor B)
  by_cases hwin0 : Solves G L r
  · exact ⟨B, .refl _, hwin0⟩
  have hLsize : p ≤ mass G L + 1 := by rw [mass_add]; exact hsize
  have hLr : L r = 0 := by simp [L, addBoard, halfFloor, ar, br]
  have hvr : v ≠ r := fun h => by subst h; omega
  have hLv0 : L v = 0 := by simp [L, addBoard, halfFloor, hAv0, hBv1]
  obtain ⟨x, _, hxv, hx2, hcase⟩ := even_target_source_drop up hLsize hLr hwin0 hvr (by omega)
  have hwin1 : Solves G (addBoard (less L x 1) (single v 1)) r := by
    rcases hcase with hev | hw
    · have h1 := hoddL x hx2; change addBoard A (halfFloor B) x % 2 = 0 at hev; omega
    · exact hw
  have hBx2 : 2 ≤ B x := by
    have := ha1 x; simp only [L, addBoard, halfFloor] at hx2; omega
  have hcut := cut_bound_transfer_one hBx2 (hconn x v hBx2 (by omega))
  refine zeroLift_of_cut_bound hcut ?_
  have heq : addBoard A (addBoard (less (halfFloor B) x 1) (single v 1)) =
      addBoard (less L x 1) (single v 1) := by
    funext u; simp only [L, addBoard, less, single, halfFloor]
    by_cases h1 : u = x
    · subst u; simp only [if_true, if_neg hxv]; omega
    · simp only [if_neg h1]; split <;> omega
  rwa [heq]

/-- **Universal Multi-Pile Unique-Even-in-Odd Parity-Annihilation Theorem:**
    On ANY graph `G`, for ANY multi-pile donor `B` with `OddConn G B`, `A ≤ 1`, `s = 1`,
    if `L₀ = A + ⌊B/2⌋` has AT MOST ONE even pair site `u₀`, and `B u₀` is odd, then
    **`ZeroLift.Wins G r A B`**! (Strictly generalizes `unique_even_pile_wins` to arbitrary
    multi-pile donors!) -/
theorem multi_pile_one_even_in_odd_wins {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (hsize : p ≤ mass G A + pairSum G B + 1) (ar : A r = 0) (br : B r = 0)
    (ha1 : ∀ u, A u ≤ 1) (hconn : OddConn G B)
    {u₀ : V} (hu0_ev : addBoard A (halfFloor B) u₀ % 2 = 0)
    (hu0_Bodd : B u₀ % 2 = 1)
    (huniq_ev : ∀ u, u ≠ u₀ → 2 ≤ addBoard A (halfFloor B) u →
      addBoard A (halfFloor B) u % 2 = 1) :
    ZeroLift.Wins G r A B := by
  let L := addBoard A (halfFloor B)
  by_cases hwin0 : Solves G L r
  · exact ⟨B, .refl _, hwin0⟩
  have hLsize : p ≤ mass G L + 1 := by rw [mass_add]; exact hsize
  have hLr : L r = 0 := by simp [L, addBoard, halfFloor, ar, br]
  have hu0r : u₀ ≠ r := fun h => by subst h; omega
  obtain ⟨x, _, hxu0, hx2, hcase⟩ := even_target_source_drop up hLsize hLr hwin0 hu0r hu0_ev
  have hwin1 : Solves G (addBoard (less L x 1) (single u₀ 1)) r := by
    rcases hcase with hev | hw
    · have h1 := huniq_ev x hxu0 hx2; change addBoard A (halfFloor B) x % 2 = 0 at hev; omega
    · exact hw
  have hBx2 : 2 ≤ B x := by
    have := ha1 x; simp only [L, addBoard, halfFloor] at hx2; omega
  have hcut := cut_bound_transfer_one hBx2 (hconn x u₀ hBx2 hu0_Bodd)
  refine zeroLift_of_cut_bound hcut ?_
  have heq : addBoard A (addBoard (less (halfFloor B) x 1) (single u₀ 1)) =
      addBoard (less L x 1) (single u₀ 1) := by
    funext u; simp only [L, addBoard, less, single, halfFloor]
    by_cases h1 : u = x
    · subst u; simp only [if_true, if_neg hxu0]; omega
    · simp only [if_neg h1]; split <;> omega
  rwa [heq]

/-! ## 5. General Polymatroid Tight-Cut Obstruction (`polymatroid_min_even_cut`) -/

/-- Number of vertices holding an even pile of size `≥ 2`. -/
def evenPairCount (G : Graph V) (L : Board V) : Nat :=
  total G.verts (fun v => if 2 ≤ L v ∧ L v % 2 = 0 then 1 else 0)

/-- Membership in the zero-loss base polymatroid `P(B)`. -/
def InPoly (G : Graph V) (B T : Board V) : Prop :=
  mass G T = pairSum G B ∧
  ∀ c : Prepub.Cut G, Prepub.CrossingCut.load c T ≤ Prepub.CrossingCut.bound c B

theorem halfFloor_inPoly (B : Board V) : InPoly G B (halfFloor B) := by
  refine ⟨rfl, fun c => ?_⟩
  unfold Prepub.CrossingCut.bound; omega

theorem load_transfer_le {T : Board V} {x v : V} (hx : 1 ≤ T x) (c : Prepub.Cut G) :
    Prepub.CrossingCut.load c (addBoard (less T x 1) (single v 1)) ≤
      Prepub.CrossingCut.load c T + if c.a x = true ∧ c.a v = false then 1 else 0 := by
  rw [Prepub.CrossingCut.load_add]
  have hwhole : addBoard (less T x 1) (single x 1) = T := by
    funext u; unfold addBoard less single; split
    · next q => subst q; omega
    · rfl
  have h1 := Prepub.CrossingCut.load_add c (less T x 1) (single x 1)
  rw [hwhole] at h1
  have hsingle : ∀ z : V, Prepub.CrossingCut.load c (single z 1) = if c.a z = false then 1 else 0 := by
    intro z
    unfold Prepub.CrossingCut.load Prepub.part Prepub.outside mass single
    by_cases haz : c.a z = false
    · rw [if_pos haz]
      have heq : total G.verts (fun u => if (!c.a u) = true then (if u = z then 1 else 0) else 0) =
          total G.verts (fun u => if u = z then 1 else 0) :=
        total_congr fun u _ => by
          by_cases huz : u = z
          · subst huz; simp [haz]
          · simp [huz]
      rw [heq, total_ite_eq G.nodup (G.complete z) 1]
    · rw [if_neg haz]
      exact total_zero_of_all_zero fun u _ => by
        by_cases huz : u = z
        · subst huz; cases h : c.a u <;> simp_all
        · simp [huz]
  rw [hsingle x] at h1
  rw [hsingle v]
  cases hax : c.a x <;> cases hav : c.a v <;> simp [hax] at h1 ⊢ <;> omega

theorem tight_cut_of_not_inPoly {B T : Board V} (hT : InPoly G B T)
    {x v : V} (hx : 1 ≤ T x)
    (hbad : ¬ ∀ c : Prepub.Cut G,
      Prepub.CrossingCut.load c (addBoard (less T x 1) (single v 1)) ≤
      Prepub.CrossingCut.bound c B) :
    ∃ c : Prepub.Cut G,
      Prepub.CrossingCut.load c T = Prepub.CrossingCut.bound c B ∧
      c.a x = true ∧ c.a v = false := by
  have hex : ∃ c : Prepub.Cut G,
      Prepub.CrossingCut.bound c B <
      Prepub.CrossingCut.load c (addBoard (less T x 1) (single v 1)) := by
    apply Classical.byContradiction; intro no
    apply hbad; intro c
    apply Nat.le_of_not_gt; intro hgt; exact no ⟨c, hgt⟩
  obtain ⟨c, hgt⟩ := hex
  have hle := hT.2 c
  have htr := load_transfer_le (G := G) (v := v) hx c
  by_cases hcond : c.a x = true ∧ c.a v = false
  · rw [if_pos hcond] at htr
    exact ⟨c, by omega, hcond.1, hcond.2⟩
  · rw [if_neg hcond] at htr; omega

theorem evenPairCount_transfer_lt {L : Board V} {x v : V} (hxv : x ≠ v)
    (hx2 : 2 ≤ L x) (hxev : L x % 2 = 0) (hvev : L v % 2 = 0) :
    evenPairCount G (addBoard (less L x 1) (single v 1)) < evenPairCount G L := by
  unfold evenPairCount
  refine total_lt ?_ (G.complete x) ?_
  · intro u _
    by_cases h1 : u = x
    · subst u; simp only [addBoard, less, single, if_true, if_neg hxv]; split <;> split <;> omega
    by_cases h2 : u = v
    · subst u; simp only [addBoard, less, single, if_neg h1, if_true]; split <;> split <;> omega
    · simp only [addBoard, less, single, if_neg h1, if_neg h2]; split <;> split <;> omega
  · simp only [addBoard, less, single, if_true, if_neg hxv]
    have hodd : ¬ (2 ≤ L x - 1 + 0 ∧ (L x - 1 + 0) % 2 = 0) := by omega
    rw [if_neg hodd, if_pos ⟨hx2, hxev⟩]; omega

/-- **Universal Polymatroid Parity-Annihilation Obstruction (all finite graphs):**
    For ANY `s = 1` board `(A, B)` with `A ≤ 1` failing `ZeroLift.Wins`, there exists a
    polymatroid base `T* ∈ P(B)` minimizing `evenPairCount G (A + T*)` such that:
    1. Every even-pair site `x` of `L* = A + T*` is separated by a **tight cut** (`load c T* = bound c B`)
       from EVERY other even site `v` of `L*` (both zeros and other even-pair sites!).
    2. If `evenPairCount G L* = 0`, then for EVERY even site `v ≠ r` of `L*`, there is a forced
       odd pair source `x ≠ v` (`Solves G (L* - 1_x + 1_v) r`) separated from `v` by a tight cut.
    3. If `evenPairCount G L* = 1` with unique even-pair site `u₀`, then there is a forced odd pair
       source `x ≠ u₀` (`Solves G (L* - 1_x + 1_{u₀}) r`) separated from `u₀` by a tight cut. -/
theorem polymatroid_min_even_cut {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (hsize : p ≤ mass G A + pairSum G B + 1) (ha1 : ∀ u, A u ≤ 1)
    (bad : ¬ ZeroLift.Wins G r A B) :
    ∃ T : Board V, InPoly G B T ∧
      (∀ x v, x ≠ v → 2 ≤ addBoard A T x → addBoard A T x % 2 = 0 → addBoard A T v % 2 = 0 →
        ∃ c : Prepub.Cut G,
          Prepub.CrossingCut.load c T = Prepub.CrossingCut.bound c B ∧
          c.a x = true ∧ c.a v = false) ∧
      (evenPairCount G (addBoard A T) = 0 → ∀ v, v ≠ r → addBoard A T v % 2 = 0 →
        ∃ x, x ≠ v ∧ 2 ≤ addBoard A T x ∧ addBoard A T x % 2 = 1 ∧
          Solves G (addBoard (less (addBoard A T) x 1) (single v 1)) r ∧
          ∃ c : Prepub.Cut G,
            Prepub.CrossingCut.load c T = Prepub.CrossingCut.bound c B ∧
            c.a x = true ∧ c.a v = false) ∧
      (∀ u₀, (∀ u, u ≠ u₀ → 2 ≤ addBoard A T u → addBoard A T u % 2 = 1) →
        2 ≤ addBoard A T u₀ → addBoard A T u₀ % 2 = 0 →
        ∃ x, x ≠ u₀ ∧ 2 ≤ addBoard A T x ∧ addBoard A T x % 2 = 1 ∧
          Solves G (addBoard (less (addBoard A T) x 1) (single u₀ 1)) r ∧
          ∃ c : Prepub.Cut G,
            Prepub.CrossingCut.load c T = Prepub.CrossingCut.bound c B ∧
            c.a x = true ∧ c.a u₀ = false) := by
  have hex_min : ∃ T, InPoly G B T ∧
      ∀ T', InPoly G B T' → evenPairCount G (addBoard A T) ≤ evenPairCount G (addBoard A T') := by
    have aux : ∀ k : Nat, (∃ T, InPoly G B T ∧ evenPairCount G (addBoard A T) = k) →
        ∃ T, InPoly G B T ∧
          ∀ T', InPoly G B T' → evenPairCount G (addBoard A T) ≤ evenPairCount G (addBoard A T') := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        rintro ⟨T, hT, hkeq⟩
        by_cases hlt : ∃ T', InPoly G B T' ∧ evenPairCount G (addBoard A T') < k
        · obtain ⟨T', hT', hlt'⟩ := hlt
          exact ih _ hlt' ⟨T', hT', rfl⟩
        · refine ⟨T, hT, fun T' hT' => ?_⟩
          apply Nat.le_of_not_gt; intro hgt
          exact hlt ⟨T', hT', by omega⟩
    exact aux _ ⟨halfFloor B, halfFloor_inPoly B, rfl⟩
  obtain ⟨T, hT, hmin⟩ := hex_min
  let L := addBoard A T
  have hLlose : ¬ Solves G L r := fun hw => bad (zeroLift_of_cut_bound hT.2 hw)
  have hLr : L r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    exact hLlose ⟨L, .refl _, hpos⟩
  have hLsize : p ≤ mass G L + 1 := by rw [mass_add, hT.1]; exact hsize
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · -- Part 1: minimality barrier
    intro x v hxv hx2 hxev hvev
    have hTx : 1 ≤ T x := by have := ha1 x; simp only [addBoard] at hx2; omega
    apply tight_cut_of_not_inPoly hT hTx
    intro hcut'
    let T' := addBoard (less T x 1) (single v 1)
    have hmT' : mass G T' = pairSum G B := by
      have hm1 := mass_add G (less T x 1) (single v 1)
      have hm2 := mass_less (G := G) hTx
      have hms : mass G (single v 1) = 1 := mass_single G v 1
      have hTeq := hT.1
      unfold T'; omega
    have hIn' : InPoly G B T' := ⟨hmT', hcut'⟩
    have hle := hmin T' hIn'
    have heq : addBoard A T' = addBoard (less L x 1) (single v 1) := by
      funext u; simp only [T', L, addBoard, less, single]
      by_cases h1 : u = x
      · subst u; simp only [if_true, if_neg hxv]; omega
      · simp only [if_neg h1]; split <;> omega
    have hlt := evenPairCount_transfer_lt (G := G) (L := L) hxv hx2 hxev hvev
    rw [heq] at hle
    have hle' : evenPairCount G L ≤ evenPairCount G (addBoard (less L x 1) (single v 1)) := hle
    omega
  · -- Part 2: `evenPairCount = 0` barrier
    intro hz0 v vr hvev
    obtain ⟨x, _, hxv, hx2, hcase⟩ := even_target_source_drop up hLsize hLr hLlose vr hvev
    have hxodd : L x % 2 = 1 := by
      apply Classical.byContradiction; intro hev
      have hle1 : 1 ≤ evenPairCount G L := by
        unfold evenPairCount
        have h := le_total_of_mem (f := fun u => if 2 ≤ L u ∧ L u % 2 = 0 then 1 else 0)
          (G.complete x)
        rw [if_pos ⟨hx2, by omega⟩] at h; exact h
      have hz0' : evenPairCount G L = 0 := hz0
      omega
    have hwin1 : Solves G (addBoard (less L x 1) (single v 1)) r := by
      rcases hcase with hev | hw
      · omega
      · exact hw
    have hTx : 1 ≤ T x := by have := ha1 x; simp only [L, addBoard] at hx2; omega
    refine ⟨x, hxv, hx2, hxodd, hwin1, tight_cut_of_not_inPoly hT hTx fun hcut' => ?_⟩
    apply bad
    refine zeroLift_of_cut_bound hcut' ?_
    have heq : addBoard A (addBoard (less T x 1) (single v 1)) =
        addBoard (less L x 1) (single v 1) := by
      funext u; simp only [L, addBoard, less, single]
      by_cases h1 : u = x
      · subst u; simp only [if_true, if_neg hxv]; omega
      · simp only [if_neg h1]; split <;> omega
    rwa [heq]
  · -- Part 3: unique even-pair site barrier
    intro u₀ huniq hu0_2 hu0_ev
    have hu0r : u₀ ≠ r := fun h => by subst u₀; change addBoard A T r = 0 at hLr; omega
    obtain ⟨x, _, hxu0, hx2, hcase⟩ := even_target_source_drop up hLsize hLr hLlose hu0r hu0_ev
    have hxodd : L x % 2 = 1 := huniq x hxu0 hx2
    have hwin1 : Solves G (addBoard (less L x 1) (single u₀ 1)) r := by
      rcases hcase with hev | hw
      · omega
      · exact hw
    have hTx : 1 ≤ T x := by have := ha1 x; simp only [L, addBoard] at hx2; omega
    refine ⟨x, hxu0, hx2, hxodd, hwin1, tight_cut_of_not_inPoly hT hTx fun hcut' => ?_⟩
    apply bad
    refine zeroLift_of_cut_bound hcut' ?_
    have heq : addBoard A (addBoard (less T x 1) (single u₀ 1)) =
        addBoard (less L x 1) (single u₀ 1) := by
      funext u; simp only [L, addBoard, less, single]
      by_cases h1 : u = x
      · subst u; simp only [if_true, if_neg hxu0]; omega
      · simp only [if_neg h1]; split <;> omega
    rwa [heq]

/-! ## 6. Single-Void Neighbor Cap When `δ = p - n ≥ 1` (all finite graphs) -/

/-- If `G.order + 1 ≤ p` (`δ ≥ 1`) and `y` is the unique doubly empty site of a losing prism board
    of mass `≥ 2p`, then NO neighbor `u ∼ y` can hold `3` or more total pebbles (`A u + B u ≤ 2`). -/
theorem no_heavy_neighbor_of_single_void {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (hdelta : G.order + 1 ≤ p) (big : 2 * p ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {y : V} (huniq : ∀ v, Void r A B v → v = y) {u : V} (hadj : G.adj u y) :
    A u + B u ≤ 2 := by
  apply Nat.le_of_not_gt; intro h3
  have huy : u ≠ y := fun h => G.irrefl u (h ▸ hadj)
  have hocc : ∀ v, v ≠ r → v ≠ y → 1 ≤ A v + B v := by
    intro v vr vy
    by_cases h0 : A v = 0 ∧ B v = 0
    · exact absurd (huniq v ⟨vr, h0⟩) vy
    · omega
  by_cases ha2 : 2 ≤ A u
  · apply bad
    refine hop0 hadj ha2 (full_order up (fun v vr => ?_) ?_)
    · by_cases vu : v = u
      · subst vu; simp [hop]; omega
      by_cases vy : v = y
      · subst vy; simp [hop, huy.symm]; omega
      · simp [hop, vu, vy]; exact hocc v vr vy
    · have hst := step_mass G (hop_step hadj ha2)
      omega
  · have hb2 : 2 ≤ B u := by omega
    apply bad
    refine hop1 hadj hb2 (full_order up (fun v vr => ?_) ?_)
    · by_cases vu : v = u
      · subst vu; simp [hop]; omega
      by_cases vy : v = y
      · subst vy; simp [hop, huy.symm]; omega
      · simp [hop, vu, vy]; exact hocc v vr vy
    · have hst := step_mass G (hop_step hadj hb2)
      omega

/-! ## 7. Unified Sharpened Reduction `Sharp3` Merging `Hollow`, `Sharp2`, `SevenParity`, `SevenBypass` -/

/-- Unified necessary conditions on any the rooted prism theorem counterexample, combining `Hollow`, `Sharp2`,
    cross-donor reachability bounds, site-sum caps, Even-Batch void-bypass prohibitions,
    and the single-void neighbor cap at `δ ≥ 1`. -/
structure Sharp3 (G : Graph V) (c : Connected G) (r : V) (C : Board (V × Fin 2)) : Prop where
  hollow : Hollow G c r C
  sharp2 : Sharp2 G c r C
  reach_pairs : ∀ A', Reach G (fibre C 0) A' →
    ∀ W, leBoard W (addBoard (fibre C 1) (halfFloor A')) → Solves G W r →
      pairSum G (fibre C 1) + pairSum G A' +
        halfDeficit G (piRooted G c r 1) (fibre C 1) < mass G W
  site_cap : ∀ v, fibre C 0 v + fibre C 1 v ≤ 14
  no_jump_two : ∀ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) → (∀ b, m r b = 0) →
    Sourced G m →
    (∀ u w, 0 < m u w → Void r (fibre C 0) (fibre C 1) w →
      ¬ Void r (fibre C 0) (fibre C 1) u ∧ m u w % 2 = 0) →
    (∀ v, v ≠ r → 2 * outOf G m v ≤ shade r (fibre C 0) (fibre C 1) v + into G m v) →
    into G m r + fibre C 1 r < 2
  single_void_nbr : G.order + 1 ≤ piRooted G c r 1 →
    ∀ y, (∀ v, Void r (fibre C 0) (fibre C 1) v → v = y) →
      ∀ u, G.adj u y → fibre C 0 u + fibre C 1 u ≤ 2

theorem sharpen3 (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {C : Board (V × Fin 2)} (t : Sharp G c r C)
    (bad : ¬ Solves (Cart G K2Graph) C (r, 0)) : Sharp3 G c r C := by
  have bad' : ¬ Solves (Cart G K2Graph) (two (fibre C 0) (fibre C 1)) (r, 0) := by
    rwa [layers C]
  have up := (piRooted_spec G c r 1).1
  have big : 2 * piRooted G c r 1 ≤ mass G (fibre C 0) + mass G (fibre C 1) := by
    have := t.base.size; rw [mass_layers] at this; omega
  obtain ⟨hv, hl⟩ := hub_price up big bad'
  refine ⟨⟨t, hv, hl⟩, sharpen2 c d k t bad, ?_, ?_, ?_, ?_⟩
  · intro A' hrA W hle hwin
    have hgap : piRooted G c r 1 + halfDeficit G (piRooted G c r 1) (fibre C 1) ≤
        oddCount G (fibre C 1) + pairSum G (fibre C 1) := by
      have hceil : ceilHalfMass G (fibre C 1) = oddCount G (fibre C 1) + pairSum G (fibre C 1) := by
        unfold ceilHalfMass oddCount pairSum
        rw [filter_len_eq_total_prop, ← total_add]
        exact total_congr fun v _ => by by_cases h : fibre C 1 v % 2 = 1 <;> simp [h] <;> omega
      have hthr := (odd2PP_threshold_iff G (piRooted G c r 1) (fibre C 1)).mp t.base.donor.2
      unfold halfDeficit; omega
    exact reach_pairs_bound up bad' hrA hgap hle hwin
  · intro v
    obtain ⟨dist, hdist, hwalk⟩ := d v
    exact site_sum_cap_ecc3 up bad' big hdist hwalk
  · intro m edge stop src evArc bal
    exact shade_no_jump_two bad' edge stop src evArc bal
  · intro hdelta y huniq u hadj
    exact no_heavy_neighbor_of_single_void up hdelta big bad' huniq hadj

/-- Exact reduction of `Seven.Goal` to `Sharp3` boards. -/
theorem sharp3 : Goal ↔
    ∀ (X : Type) [DecidableEq X] (H : Graph X) (g : Connected H) (x : X),
      Within H x → IsKConnected H 2 → ∀ B : Board (X × Fin 2),
      Sharp3 H g x B → Solves (Cart H K2Graph) B (x, 0) := by
  constructor
  · intro h X inst H g x d k B t
    exact sharp.mp h X H g x d k B t.hollow.sharp
  · intro h
    apply sharp.mpr
    intro X inst H g x d k B t
    apply Classical.byContradiction; intro bad
    exact bad (h X H g x d k B (sharpen3 g d k t bad))

end Seven
