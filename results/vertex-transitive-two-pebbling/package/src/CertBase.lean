import BridgeResult
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace Cert
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V}

/-- One transfer: `u` loses at least what `w` gains. -/
theorem step_sum {f g : V → Nat} {u w : V} {L : Nat} (e : G.adj u w)
    (off : ∀ v, v ≠ u → v ≠ w → g v = f v) (lose : g u + L ≤ f u) (gain : g w ≤ f w + L) :
    mass G g ≤ mass G f := by
  have ne : u ≠ w := fun h => G.irrefl _ (h ▸ e)
  have t : mass G (fun v => g v + if v = u then L else 0) ≤
      mass G (fun v => f v + if v = w then L else 0) := by
    apply total_le_total
    intro v _
    by_cases a : v = u
    · subst v; simp only [ite_true, ne, ite_false]; omega
    by_cases b : v = w
    · subst v; simp only [a, ite_true, ite_false]; omega
    simp only [a, b, ite_false, off v a b]; omega
  unfold mass at t ⊢
  rw [total_add, total_add, total_ite_eq G.nodup (G.complete u), total_ite_eq G.nodup (G.complete w)] at t
  omega

theorem reach_mono {F : Board V → Nat} (h : ∀ A B, Step G A B → F B ≤ F A) {A B : Board V}
    (q : Reach G A B) : F B ≤ F A := by
  induction q with
  | refl => exact Nat.le_refl _
  | tail _ s ih => exact Nat.le_trans (h _ _ s) ih

open Classical in
/-- Lower bound for the one-pebble price from a level function, at any diameter. -/
theorem level_bound (c : Connected G) {l : V → Nat} (lip : ∀ u w, G.adj u w → l w ≤ l u + 1)
    {o r : V} (z : l o = 0) (_ : o ≠ r) (U : V → Prop)
    (hU : ∀ u, U u → u ≠ o ∧ u ≠ r ∧ ∀ w, G.adj u w → l w ≤ l u) :
    2 ^ l r + sites G U ≤ piRooted G c r 1 := by
  let B : Board V := fun v => if v = o then 2 ^ l r - 1 else if U v then 1 else 0
  let F : Board V → Nat := fun A => mass G (fun v => 2 ^ l v * (if U v then A v - 1 else A v))
  have pos : ∀ v, 0 < 2 ^ l v := fun v => Nat.pow_pos (by decide)
  have mono : ∀ A A', Step G A A' → F A' ≤ F A := by
    rintro A A' ⟨u, w, e, two, lu, lw, off⟩
    have dbl : 2 ^ l w ≤ 2 * 2 ^ l u := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (lip u w e)
      rw [Nat.pow_succ] at this; omega
    have gain : ∀ L, 2 ^ l w ≤ L →
        2 ^ l w * (if U w then A' w - 1 else A' w) ≤ 2 ^ l w * (if U w then A w - 1 else A w) + L := by
      intro L hL
      refine Nat.le_trans (Nat.mul_le_mul_left _ (m := (if U w then A w - 1 else A w) + 1) ?_) ?_
      · split <;> omega
      · rw [Nat.mul_succ]; omega
    by_cases a : U u
    · refine step_sum (L := 2 ^ l u) e (fun v p q => by rw [off v p q]) ?_ (gain _ ?_)
      · simp only [a, ite_true]
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      · exact Nat.pow_le_pow_right (by decide) ((hU u a).2.2 w e)
    · refine step_sum (L := 2 * 2 ^ l u) e (fun v p q => by rw [off v p q]) ?_ (gain _ dbl)
      simp only [a, ite_false]
      rw [← lu, Nat.mul_add]; omega
  have start : F B = 2 ^ l r - 1 := by
    have : F B = mass G (single o (2 ^ l r - 1)) := by
      apply total_congr
      intro v _
      by_cases a : v = o
      · subst v
        have : ¬ U o := fun h => (hU o h).1 rfl
        simp [B, single, this, z]
      by_cases b : U v <;> simp [B, single, a, b]
    rw [this, mass_single]
  have bad : ¬ Delivers G B r 1 := by
    rintro ⟨A, q, one⟩
    have a := reach_mono (F := F) mono q
    have nr : ¬ U r := fun h => (hU r h).2.1 rfl
    have b : 2 ^ l r * A r ≤ F A := by
      have := le_total_of_mem (f := fun v => 2 ^ l v * (if U v then A v - 1 else A v)) (G.complete r)
      simp only [nr, ite_false] at this; exact this
    have := Nat.mul_le_mul_left (2 ^ l r) one
    have := pos r
    omega
  have lt := piRooted_gt_of_fail G c r 1 bad
  have eq : mass G B = (2 ^ l r - 1) + sites G U := by
    rw [← mass_single G o (2 ^ l r - 1)]
    unfold mass sites
    rw [← total_add]
    apply total_congr
    intro v _
    by_cases a : v = o
    · subst v
      have : ¬ U o := fun h => (hU o h).1 rfl
      simp [B, single, this]
    simp [B, single, a]
  have := pos r
  omega

theorem crossing {l : V → Nat} {a b : V} {d : Nat} (q : WalkLen G a b d) (za : l a = 0) (nb : l b ≠ 0) :
    ∃ p w, G.adj p w ∧ l p = 0 ∧ l w ≠ 0 := by
  apply Classical.byContradiction
  intro none
  have key : ∀ p w, G.adj p w → l p = 0 → l w = 0 := fun p w e z =>
    Classical.byContradiction fun n => none ⟨p, w, e, z, n⟩
  have go : l a = 0 → l b = 0 := by
    clear za nb
    induction q with
    | refl => exact id
    | step e _ ih => exact fun z => ih (key _ _ e z)
  exact nb (go za)

end Cert
#print axioms Cert.level_bound
