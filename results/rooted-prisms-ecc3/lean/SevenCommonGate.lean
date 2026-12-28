import SevenNearShut

/-! # The common gate
    `common_gate`: a pure statement about the graph and the price. Let every board of `p` pebbles win, and let `Z` be a set of sites without the root,
    `p + |Z| ≤ n + 5`. Then every site `x` outside `Z` has a way to the root that meets `Z` at most once. For `p = n`: any five sites.
    So all the layers of `gates_law` are replaced by one site `z`, the common gate of `x` and the root. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

theorem way_join {S : V → Prop} {a b c : V} (w : Way G S b a) (sb : S b) (v : Way G S c b) : Way G S c a :=
  (w.append sb v).mono fun _ h => h.elim id id

open Classical in
/-- **The common gate.** -/
theorem common_gate {p : Nat} (up : HasRootedUpper G r 1 p) {Z : V → Prop} (zr : ¬ Z r) {x : V} (xr : x ≠ r) (zx : ¬ Z x)
    (few : p + sites G Z ≤ G.order + 5) :
    Way G (fun v => ¬ Z v) r x ∨ ∃ z, Z z ∧ Way G (fun v => ¬ Z v) z x ∧ Way G (fun v => ¬ Z v) r z := by
  apply Classical.byContradiction; intro no
  have no1 : ¬ Way G (fun v => ¬ Z v) r x := fun h => no (.inl h)
  have no2 : ∀ z, Z z → Way G (fun v => ¬ Z v) z x → ¬ Way G (fun v => ¬ Z v) r z := fun z a b c => no (.inr ⟨z,a,b,c⟩)
  obtain ⟨R,hR⟩ : ∃ R : V → Prop, ∀ v, R v ↔ v = r ∨ (¬ Z v ∧ Way G (fun v => ¬ Z v) r v) := ⟨_,fun _ => Iff.rfl⟩
  obtain ⟨K,hK⟩ : ∃ K : V → Prop, ∀ v, K v ↔ v = x ∨ Way G (fun v => ¬ Z v) v x := ⟨_,fun _ => Iff.rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y : V → Prop, ∀ v, Y v ↔ v = r ∨ Z v := ⟨_,fun _ => Iff.rfl⟩
  let k : V → Nat := fun v => if R v then 0 else if Z v then (if K v then 2 else 4) else if K v then 1 else 3
  have k0 : ∀ v, k v = 0 → R v := fun v h => Classical.byContradiction fun q => by
    simp only [k,if_neg q] at h; split at h <;> split at h <;> omega
  have k1 : ∀ v, k v = 1 → ¬ Z v ∧ K v := fun v h => by
    simp only [k] at h; split at h
    · omega
    · split at h
      · split at h <;> omega
      · next q => split at h
                  · next q' => exact ⟨q,q'⟩
                  · omega
  have k2 : ∀ v, k v = 2 → Z v ∧ K v := fun v h => by
    simp only [k] at h; split at h
    · omega
    · split at h
      · next q => split at h
                  · next q' => exact ⟨q,q'⟩
                  · omega
      · split at h <;> omega
  have k3 : ∀ v, k v = 3 → ¬ Z v ∧ ¬ R v := fun v h => by
    simp only [k] at h; split at h
    · omega
    · next q => split at h
                · split at h <;> omega
                · next q' => exact ⟨q',q⟩
  have k4 : ∀ v, k v = 4 → Z v := fun v h => by
    simp only [k] at h; split at h
    · omega
    · split at h
      · next q => exact q
      · split at h <;> omega
  have cap : ∀ v, k v ≤ 4 := fun v => by simp only [k]; split <;> (try split) <;> (try split) <;> omega
  have xR : ¬ R x := fun h => ((hR x).1 h).elim xr fun h => no1 h.2
  have kx : k x = 1 := by simp only [k,if_neg xR,if_neg zx,if_pos ((hK x).2 (.inl rfl))]
  -- the test board: three pairs at `x`, nothing on `Z` and `r`, one pebble elsewhere
  have sY : sites G Y = 1 + sites G Z := by
    rw [sites_drop (p:=Y) (a:=r) ((hY r).2 (.inl rfl))]
    congr 1
    exact Nat.le_antisymm (sites_mono fun v h => ((hY v).1 h.1).resolve_left h.2) (sites_mono fun v h => ⟨(hY v).2 (.inr h),fun e => zr (e ▸ h)⟩)
  have one' : ∀ l : List V, total l (fun _ => 1) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [total,List.length_cons] at *; omega
  have ma : mass G (fun v => (if Y v then 0 else 1) + 2 * single x 3 v) + sites G Y = G.order + 2 * mass G (single x 3) := by
    unfold mass sites
    rw [← total_scale_left,← total_add,show G.order = total G.verts (fun _ => 1) from (one' _).symm,← total_add]
    refine total_congr fun v _ => ?_
    by_cases h : Y v <;> simp [h] <;> omega
  rw [mass_single] at ma
  have win : Solves G (fun v => (if Y v then 0 else 1) + 2 * single x 3 v) r := up _ (by omega)
  have six : ∀ v, v ≠ x → single x 3 v = 0 := fun v h => by simp only [single,if_neg h]
  refine two_layers k (by simp only [k,if_pos ((hR r).2 (.inl rfl))]) (by rw [if_pos ((hY r).2 (.inl rfl)),six r xr.symm]) (fun u v uv h => ?_) (fun u v uv h => ?_)
    cap (fun v h => ?_) ?_ win
  · obtain ⟨zu,ku⟩ := k1 u h
    have w : Way G (fun v => ¬ Z v) v x := ((hK u).1 ku).elim (fun q => .edge (q ▸ uv)) fun q => q.snoc zu uv
    have nR : ¬ R v := fun q => ((hR v).1 q).elim (fun q => no1 (q ▸ w)) fun q => no1 (way_join w q.1 q.2)
    have kv : K v := (hK v).2 (.inr w)
    by_cases z : Z v
    · exact .inr (by simp only [k,if_neg nR,if_pos z,if_pos kv])
    · exact .inl (by simp only [k,if_neg nR,if_neg z,if_pos kv])
  · have nR : ¬ R v := fun q => by
      have w : Way G (fun v => ¬ Z v) r u := ((hR v).1 q).elim (fun q => .edge (q ▸ uv)) fun q => .step uv q.1 q.2
      rcases h with h | h
      · obtain ⟨zu,ku⟩ := k2 u h
        exact no2 u zu (((hK u).1 ku).resolve_left fun q => zx (q ▸ zu)) w
      · obtain ⟨zu,nu⟩ := k3 u h
        exact nu ((hR u).2 (.inr ⟨zu,w⟩))
    have a := cap v
    have b : k v ≠ 0 := fun q => nR (k0 v q)
    omega
  · have e : v ≠ x := fun q => by rw [q,kx] at h; omega
    rw [six v e]; split <;> omega
  · have le : total G.verts (fun v => gateWorth (k v) ((if Y v then 0 else 1) + 2 * single x 3 v)) ≤ total G.verts (single x 3) := total_le_total fun v _ => by
      by_cases e : v = x
      · subst e
        have ny : ¬ Y v := fun q => ((hY v).1 q).elim xr zx
        rw [kx,if_neg ny]; simp [gateWorth,single]
      · rw [six v e]
        by_cases z : Z v
        · rw [if_pos ((hY v).2 (.inr z))]; unfold gateWorth; split <;> (try split) <;> (try split) <;> (try split) <;> omega
        · have a : k v ≠ 2 := fun q => z (k2 v q).1
          have b : k v ≠ 4 := fun q => z (k4 v q)
          have c := cap v
          have d : (if Y v then 0 else 1) + 2 * 0 ≤ 1 := by split <;> omega
          unfold gateWorth
          rw [if_neg a,if_neg b]
          split
          · omega
          · split <;> omega
    exact Nat.le_trans le (Nat.le_of_eq (mass_single G x 3))
end Seven
#print axioms Seven.common_gate
