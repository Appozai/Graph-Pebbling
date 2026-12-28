import DemandRedirect
open GraphPebbling.Core GraphPebbling.PaperF TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {D : Board V} {m : Nat}

theorem heavy_bound (h : Connected G) (diam : HasDiam G m) {y : V}
    (room : cutoff G.order (2^m) ≤ D y) :
    piDist G h D + supportSize G D ≤
      max (piRooted G h y (mass G D)) (mass G D * 2^m) + 1 := by
  let p := max (piRooted G h y (mass G D)) (mass G D * 2^m)
  have hp : mass G D * 2^m ≤ p := Nat.le_max_right _ _
  have hr : piRooted G h y (mass G D) ≤ p := Nat.le_max_left _ _
  have hy : 0 < D y := by unfold cutoff at room; omega
  have mt : 0 < mass G D := Nat.lt_of_lt_of_le hy (le_total_of_mem (G.complete y))
  have sz := TargetSaving.size G D mt
  have := Nat.le_mul_of_pos_right (mass G D) (show 0 < 2^m from Nat.pow_pos (by decide))
  suffices piDist G h D ≤ p+1-supportSize G D by
    change piDist G h D + supportSize G D ≤ p + 1
    omega
  apply piDist_le_of_upper
  intro C large
  let A := decAt (marks D) y
  have ex : Extra D A := by
    intro x
    by_cases a : x = y
    · subst x; simp [A,decAt,marks,hy]
    simp [A,decAt,marks,a]; split <;> omega
  have zero : A y = 0 := by simp [A,decAt,marks,hy]
  have ma : mass G A + 1 = supportSize G D := by
    rw [← marks_count]
    exact mass_decAt G (by simp [marks,hy])
  have win := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by rw [mass_add]; omega)
  obtain ⟨B,sub,mb,b⟩ := redirect h diam ex zero room (Nat.le_refl _) (by omega) win
  have eq : B = D := by
    have r : mass G (minus D B) = 0 := by have := minus_mass G sub; omega
    funext x
    have e := total_eq_zero_iff.mp r x (G.complete x)
    have := sub x
    unfold minus at e; omega
  exact eq ▸ b

theorem heavy_strong (h : Connected G) (diam : HasDiam G m) {y : V}
    (room : cutoff G.order (2^m) ≤ D y) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  Nat.le_trans (heavy_bound h diam room) (Nat.add_le_add_right (Nat.max_le.mpr
    ⟨piRooted_le_piK G h y _,stack_floor h diam _⟩) 1)

/-- If each requested multiplicity is below the cutoff, total mass is
at most this explicit function of order and diameter. -/
def limit (n m : Nat) := n * (cutoff n (2^m) - 1)

theorem strong_large (h : Connected G) (diam : HasDiam G m)
    (large : limit G.order m < mass G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 := by
  obtain ⟨y,_,hy⟩ := exists_ge_of_total_gt G.verts D (cutoff G.order (2^m) - 1) large
  exact heavy_strong h diam (y:=y) (by omega)

theorem target_large (h : Connected G) (diam : HasDiam G m)
    (large : limit G.order m < mass G D) :
    piDist G h D ≤ piK G h (mass G D) := by
  have := strong_large h diam large
  have := (TargetSaving.size G D (by omega)).1
  omega

theorem strong_finite (h : Connected G) (diam : HasDiam G m) :
    (∀ B : Board V, 0 < mass G B →
      piDist G h B + supportSize G B ≤ piK G h (mass G B) + 1) ↔
    (∀ B : Board V, 0 < mass G B → (∀ x, B x < cutoff G.order (2^m)) →
      piDist G h B + supportSize G B ≤ piK G h (mass G B) + 1) := by
  refine ⟨fun a B pos _ => a B pos,?_⟩
  intro a B pos
  by_cases e : ∃ x, cutoff G.order (2^m) ≤ B x
  · obtain ⟨x,b⟩ := e
    exact heavy_strong h diam b
  exact a B pos (fun x => Nat.lt_of_not_ge fun b => e ⟨x,b⟩)

theorem target_finite (h : Connected G) (diam : HasDiam G m) :
    (∀ B : Board V, 0 < mass G B → piDist G h B ≤ piK G h (mass G B)) ↔
    (∀ B : Board V, 0 < mass G B → (∀ x, B x < cutoff G.order (2^m)) →
      piDist G h B ≤ piK G h (mass G B)) := by
  refine ⟨fun a B pos _ => a B pos,?_⟩
  intro a B pos
  by_cases e : ∃ x, cutoff G.order (2^m) ≤ B x
  · obtain ⟨x,b⟩ := e
    have := heavy_strong h diam b
    have := (TargetSaving.size G B pos).1
    omega
  exact a B pos (fun x => Nat.lt_of_not_ge fun b => e ⟨x,b⟩)

theorem eventual_all [Nonempty V] (h : Connected G) :
    ∃ T, ∀ B : Board V, T ≤ mass G B →
      piDist G h B + supportSize G B ≤ piK G h (mass G B) + 1 := by
  obtain ⟨m,diam⟩ := diameter_exists h
  exact ⟨limit G.order m + 1,fun _ large => strong_large h diam large⟩

end Prepub.Demand
