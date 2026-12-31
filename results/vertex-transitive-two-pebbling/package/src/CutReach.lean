import CutLaw
import PeakResult
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {B T : Board V} {r : V} {k : Nat}

/-- Empty neighbors of the root. -/
def Gate (G : Graph V) (r : V) (B : Board V) (v : V) : Prop := G.adj v r ∧ B v = 0

open Classical in
theorem listed (P : V → Prop) : (G.verts.filter fun v => decide (P v)).length = sites G P := by
  have gen : ∀ l : List V, (l.filter fun v => decide (P v)).length = total l fun v => if P v then 1 else 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : P a <;> simp [h, total, ih] <;> omega
  exact gen _

/-- A border that separates two vertices has at least `k` sites. -/
theorem border_large (conn : IsKConnected G k) {X : V → Prop} {q : V} (xr : X r) (xq : ¬ X q)
    (far : ¬ Border G X q) : k ≤ sites G (Border G X) := by
  classical
  rw [← listed]
  apply Nat.le_of_not_lt; intro small
  have mem : ∀ v, v ∈ (G.verts.filter fun v => decide (Border G X v)) ↔ Border G X v := by
    intro v; simp [G.complete v]
  have w := conn.2 _ small r q (fun h => ((mem r).mp h).1 xr) (fun h => far ((mem q).mp h))
  have stay : ∀ {S : List V} {a b : V}, WalkAvoid G S a b → (∀ v, v ∈ S ↔ Border G X v) → X a → X b := by
    intro S a b w hS
    induction w with
    | refl => exact id
    | step _ e t ih =>
      intro xa
      apply ih
      apply Classical.byContradiction; intro n
      cases t with
      | refl h => exact h ((hS _).mpr ⟨n, _, xa, G.symm e⟩)
      | step h _ _ => exact h ((hS _).mpr ⟨n, _, xa, G.symm e⟩)
  exact xq (stay w mem xr)

/-- **Reachable-board law.** No diameter, symmetry or threshold. If `B` cannot deliver two, then
every board it can cover, with at most one pebble next to the empty root and two spare pairs,
still has at least `k` empty sites. -/
theorem reach_law (conn : IsKConnected G k) (bad : ¬ Delivers G B r 2) (play : CoversDist G B T)
    (hr : T r = 0) (near : ∀ v, G.adj v r → T v ≤ 1)
    (pairs : sites G (Gate G r T) + 2 ≤ mass G (fun v => T v / 2)) : k ≤ zeroCount G T := by
  have lose : ¬ Delivers G T r 2 := by
    intro w
    obtain ⟨E, p, e⟩ := play
    obtain ⟨F, q, f⟩ := GraphPebbling.Core.delivers_mono G e w
    exact bad ⟨F, reach_trans p q, f⟩
  obtain ⟨X, x, _, _, _, b, q, _, o, n⟩ := cut_law hr near lose pairs
  have := border_large conn x o n
  omega

/-- **Tight losses.** When the empty sites are as few as the connectivity allows, they fill the
root side and its border exactly: nothing beyond the border is empty. -/
theorem tight_shape (conn : IsKConnected G k) (hr : B r = 0) (near : ∀ v, G.adj v r → B v ≤ 1)
    (bad : ¬ Delivers G B r 2) (pairs : sites G (Gate G r B) + 2 ≤ mass G (fun v => B v / 2))
    (tight : zeroCount G B ≤ k) :
    ∃ X : V → Prop, X r ∧ (∀ v, X v → B v ≤ 1) ∧ sites G (Border G X) = k ∧
      (∀ v, B v = 0 → (v = r ∨ G.adj v r) ∧ X v ∨ ¬ G.adj v r ∧ Border G X v) ∧
      ∃ q, 2 ≤ B q ∧ ¬ X q ∧ ¬ Border G X q := by
  obtain ⟨X, x, free, _, hole, b, q, bq, o, n⟩ := cut_law hr near bad pairs
  have := border_large conn x o n
  refine ⟨X, x, free, by omega, fun v z => ?_, q, bq, o, n⟩
  have none : ∀ P : V → Prop, sites G P = 0 → ¬ P v := by
    intro P e p
    have := sites_drop (G := G) (p := P) (a := v) p
    rw [e] at this; omega
  by_cases xv : X v
  · exact .inl ⟨hole v xv z, xv⟩
  have a : ¬ G.adj v r := fun a => none (fun v => (G.adj v r ∧ B v = 0) ∧ ¬ X v) (by omega) ⟨⟨a, z⟩, xv⟩
  have bv : Border G X v := Classical.byContradiction fun nb =>
    none (fun v => B v = 0 ∧ ¬ X v ∧ ¬ Border G X v) (by omega) ⟨z, xv, nb⟩
  exact .inr ⟨a, bv⟩

/-! ### Explicit play -/

def mv (u v : V) (B : Board V) : Board V :=
  fun t => if t = u then B u - 2 else if t = v then B v + 1 else B t

theorem mv_step {u v : V} (e : G.adj u v) (h : 2 ≤ B u) : Step G B (mv u v B) := by
  have ne : v ≠ u := fun i => G.irrefl u (i ▸ e)
  refine ⟨u, v, e, h, ?_, ?_, fun w a b => ?_⟩ <;> simp [mv, *]

theorem cover_step {D : Board V} {u v : V} (e : G.adj u v) (h : 2 ≤ B u)
    (t : CoversDist G (mv u v B) D) : CoversDist G B D := by
  obtain ⟨E, p, l⟩ := t
  exact ⟨E, reach_trans (.tail (.refl B) (mv_step e h)) p, l⟩

theorem cover_done {D : Board V} (l : leBoard D B) : CoversDist G B D := ⟨B, .refl B, l⟩

open Classical in
/-- One net filled hole at a cost of `mass e` pairs. -/
theorem fill (conn : IsKConnected G k) (bad : ¬ Delivers G B r 2) (play : CoversDist G B T)
    (hr : B r = 0) (near : ∀ v, G.adj v r → B v ≤ 1) {v : V} (hv : B v = 0) (vr : v ≠ r)
    (tv : T v = 1) (keep : ∀ t, t ≠ v → T t = 0 → B t = 0) (up : ∀ t, t ≠ v → T t ≤ B t)
    (e : Board V) (cost : ∀ t, B t / 2 ≤ T t / 2 + e t)
    (stock : sites G (Gate G r B) + mass G e + 2 ≤ mass G (fun t => B t / 2) + (if G.adj v r then 1 else 0)) :
    k + 1 ≤ zeroCount G B := by
  have tr : T r = 0 := by have := up r (Ne.symm vr); omega
  have z : zeroCount G T + 1 ≤ zeroCount G B := by
    rw [zeros, zeros, ← sites_eq (G := G) v, sites_apart (fun t h (i : t = v) => by rw [i, tv] at h; omega)]
    exact sites_mono fun t h => h.elim
      (fun h => keep t (fun i => by rw [i, tv] at h; omega) h) (fun i => i ▸ hv)
  have g : sites G (Gate G r T) + (if G.adj v r then 1 else 0) ≤ sites G (Gate G r B) := by
    by_cases a : G.adj v r
    · rw [ite_eq_left a, ← sites_eq (G := G) v,
        sites_apart (fun t h (i : t = v) => by have := h.2; rw [i, tv] at this; omega)]
      exact sites_mono fun t h => h.elim
        (fun h => ⟨h.1, keep t (fun i => by have := h.2; rw [i, tv] at this; omega) h.2⟩) (fun i => i ▸ ⟨a, hv⟩)
    · rw [ite_eq_right a]
      exact sites_mono fun t h => ⟨h.1, keep t (fun i => a (i ▸ h.1)) h.2⟩
  have p : mass G (fun t => B t / 2) ≤ mass G (fun t => T t / 2) + mass G e := by
    unfold mass; rw [← total_add]; exact total_le_total fun t _ => cost t
  have := reach_law conn bad play tr (fun t a => by
    by_cases i : t = v
    · rw [i, tv]; omega
    · exact Nat.le_trans (up t i) (near t a)) (by omega)
  omega

/-- A pile of five cannot sit two steps from a hole through an occupied site. -/
theorem five (conn : IsKConnected G k) (bad : ¬ Delivers G B r 2)
    (hr : B r = 0) (near : ∀ v, G.adj v r → B v ≤ 1) {q u v : V} (qu : G.adj q u) (uv : G.adj u v)
    (bq : 5 ≤ B q) (bu : 1 ≤ B u) (hv : B v = 0) (vr : v ≠ r)
    (stock : sites G (Gate G r B) + 4 ≤ mass G (fun t => B t / 2) + (open Classical in if G.adj v r then 1 else 0)) :
    k + 1 ≤ zeroCount G B := by
  have n1 : u ≠ q := fun i => G.irrefl q (i ▸ qu)
  have n2 : v ≠ u := fun i => G.irrefl u (i ▸ uv)
  have n3 : v ≠ q := fun i => by rw [i] at hv; omega
  refine fill conn bad (T := fun t => if t = q then B q - 4 else if t = v then 1 else B t) ?_ hr near hv vr
    (by simp [n3]) ?_ ?_ (single q 2) ?_ (by rw [mass_single]; omega)
  · refine cover_step qu (by omega) (cover_step qu (by simp [mv]; try omega) (cover_step uv ?_ (cover_done ?_)))
    · simp [mv, n1]; try omega
    · intro t
      by_cases i : t = q
      · subst i; simp [mv, Ne.symm n1, Ne.symm n3]; try omega
      by_cases j : t = v
      · subst j; simp [mv, n2, n3]
      by_cases l : t = u
      · subst l; simp [mv, n1, Ne.symm n2]; try omega
      simp [mv, i, j, l]
  · intro t i; split
    · intro; omega
    · simp [i]
  · intro t i; split
    · next j => rw [j]; omega
    · simp [i]
  · intro t; dsimp only [single]; split
    · next j => rw [j]; omega
    · split
      · next j => rw [j]; omega
      · omega

/-- Two piles of three cannot share an occupied neighbor that is next to a hole. -/
theorem shared (conn : IsKConnected G k) (bad : ¬ Delivers G B r 2)
    (hr : B r = 0) (near : ∀ v, G.adj v r → B v ≤ 1) {p q u v : V} (pq : p ≠ q)
    (pu : G.adj p u) (qu : G.adj q u) (uv : G.adj u v)
    (bp : 3 ≤ B p) (bq : 3 ≤ B q) (bu : 1 ≤ B u) (hv : B v = 0) (vr : v ≠ r)
    (stock : sites G (Gate G r B) + 4 ≤ mass G (fun t => B t / 2) + (open Classical in if G.adj v r then 1 else 0)) :
    k + 1 ≤ zeroCount G B := by
  have n1 : u ≠ q := fun i => G.irrefl q (i ▸ qu)
  have n0 : u ≠ p := fun i => G.irrefl p (i ▸ pu)
  have n2 : v ≠ u := fun i => G.irrefl u (i ▸ uv)
  have n3 : v ≠ q := fun i => by rw [i] at hv; omega
  have n4 : v ≠ p := fun i => by rw [i] at hv; omega
  have qp := Ne.symm pq
  refine fill conn bad
    (T := fun t => if t = q then B q - 2 else if t = p then B p - 2 else if t = v then 1 else B t) ?_ hr near hv vr
    (by simp [n3, n4]) ?_ ?_ (addBoard (single q 1) (single p 1)) ?_ (by rw [mass_add, mass_single, mass_single]; omega)
  · refine cover_step qu (by omega) (cover_step pu (by simp [mv, pq, Ne.symm n0]; try omega)
      (cover_step uv ?_ (cover_done ?_)))
    · simp [mv, n1, n0]; try omega
    · intro t
      by_cases i : t = q
      · subst i; simp [mv, Ne.symm n1, Ne.symm n3, qp]
      by_cases i' : t = p
      · subst i'; simp [mv, Ne.symm n0, Ne.symm n4, pq]
      by_cases j : t = v
      · subst j; simp [mv, n2, n3, n4]
      by_cases l : t = u
      · subst l; simp [mv, n1, n0, Ne.symm n2]; try omega
      simp [mv, i, i', j, l]
  · intro t i; split
    · intro; omega
    · split
      · intro; omega
      · simp [i]
  · intro t i; split
    · next j => rw [j]; omega
    · split
      · next j => rw [j]; omega
      · simp [i]
  · intro t; dsimp only [single, addBoard]; split
    · next j => rw [j]; omega
    · split
      · next j => rw [j]; omega
      · split
        · next j => rw [j]; omega
        · omega

end Cut
#print axioms Cut.reach_law
#print axioms Cut.tight_shape
#print axioms Cut.five
#print axioms Cut.shared
