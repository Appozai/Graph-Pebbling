import StackExact
import PaperE_PositiveProducts_Part1
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE
namespace Prepub.Cartesian
open scoped Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {r : V} {s : W} {p q a : Nat}

theorem lastOutput (G : Graph V) (B : Board V) (r : V) :
    ∃ k, Delivers G B r k ∧ ¬ Delivers G B r (k+1) := by
  have find (n : Nat) (no : ¬ Delivers G B r n) :
      ∃ k, Delivers G B r k ∧ ¬ Delivers G B r (k+1) := by
    induction n with
    | zero => exact False.elim (no ⟨B,.refl _,Nat.zero_le _⟩)
    | succ n ih =>
      by_cases t : Delivers G B r n
      · exact ⟨n,t,no⟩
      exact ih t
  apply find (mass G B+1)
  rintro ⟨E,l,f⟩
  have b := reach_mass_le G l
  have t : E r ≤ mass G E := le_total_of_mem (f:=E) (G.complete r)
  omega

theorem together (G : Graph V) (H : Graph W) (r : V) {C : Board (V × W)} {Y : Board W}
    (d : ∀ i, Delivers G (fibre C i) r (Y i)) :
    ∃ D, Reach (Cart G H) C D ∧ leBoard Y (fun i => D (r,i)) := by
  have aux (L : List W) (nd : L.Nodup) (B : Board (V × W))
      (matchL : ∀ i ∈ L, fibre B i=fibre C i) :
      ∃ D, Reach (Cart G H) B D ∧ (∀ i ∈ L, Y i ≤ D (r,i)) ∧
        ∀ j, j ∉ L → fibre D j=fibre B j := by
    induction L generalizing B with
    | nil => exact ⟨B,.refl _,by simp,fun _ _ => rfl⟩
    | cons i L ih =>
      rw [List.nodup_cons] at nd
      obtain ⟨D,b,u,w⟩ := ih nd.2 B (fun j h => matchL j (.tail _ h))
      obtain ⟨E,l,e⟩ := d i
      obtain ⟨F,f,g,h⟩ := reach_lift_fibre G H i l D ((w i nd.1).trans (matchL i (.head _)))
      refine ⟨F,reach_trans b f,?_,?_⟩
      · intro j t;rcases List.mem_cons.mp t with m|m
        · subst j;change Y i ≤ fibre F i r;rw [g];exact e
        have ne : j≠i := by rintro rfl;exact nd.1 m
        change Y j ≤ fibre F j r;rw [h j ne];exact u j m
      intro j k;rw [List.mem_cons] at k
      exact (h j (fun q => k (.inl q))).trans (w _ (fun q => k (.inr q)))
  obtain ⟨D,e,u,_⟩ := aux H.verts H.nodup C (fun _ _ => rfl)
  exact ⟨D,e,fun i => u i (H.complete i)⟩

theorem project_loss (G : Graph V) (H : Graph W) (g : Connected G)
    {C : Board (V × W)} (miss : ¬ Solves (Cart G H) C (r,s)) :
    ∃ Y : Board W, ¬ Solves H Y s ∧ Y s=0 ∧
      (∀ i, Delivers G (fibre C i) r (Y i)) ∧
      ∀ i, mass G (fibre C i) < piRooted G g r (Y i+1) := by
  let Y := fun i => Classical.choose (lastOutput G (fibre C i) r)
  have w (i) : Delivers G (fibre C i) r (Y i) ∧ ¬Delivers G (fibre C i) r (Y i+1) :=
    Classical.choose_spec (lastOutput G (fibre C i) r)
  have b : ¬ Solves H Y s := by
    intro h
    obtain ⟨D,d,l⟩ := together G H r (fun i => (w i).1)
    obtain ⟨E,e,t⟩ := delivers_lift_fibre_right G H r s 1 D (solves_mono H l h)
    exact miss ⟨E,reach_trans d e,t⟩
  have z : Y s=0 := Nat.eq_zero_of_not_pos (fun t => b ⟨Y,.refl _,t⟩)
  exact ⟨Y,b,z,fun i => (w i).1,fun i => piRooted_gt_of_fail G g r (Y i+1) ((w i).2)⟩

/-- A losing profile on the second factor constrains the product for any nondecreasing
or irregular sequence of stacked prices on the first factor. -/
theorem profile (G : Graph V) (H : Graph W) (g : Connected G) (r : V) (s : W)
    (b : Nat) (test : ∀ Y : Board W, ¬Solves H Y s →
      mass H (fun i => piRooted G g r (Y i+1) - 1) < b) :
    HasRootedUpper (Cart G H) (r,s) 1 b := by
  intro C m;apply Classical.byContradiction;intro u
  obtain ⟨Y,l,_,_,h⟩ := project_loss G H g (r:=r) (s:=s) (C:=C) u
  apply Nat.not_lt_of_ge m;apply Nat.lt_of_le_of_lt _ (test Y l)
  rw [mass_cart_eq_sum_fibres];apply total_le_total;intro i _
  have := h i;omega
end Prepub.Cartesian
