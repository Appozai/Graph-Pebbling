import SevenPassHole

/-! # Two heavy groups do not touch
    `e` with pairs `T`, `f` with pairs `F` and a door `g`. A pair `x` next to `e`, not counted in `T`, has a root-layer pebble, and a solid way
    (a pebble in both layers) leads from `x` to a pair `z` of `F` with an odd pile.
    `no_touch`: in a loss not both `2 A e + B e + Σ_T (A + B/2) ≥ 4` and `2 A f + B f + 4 min(1, A g) + Σ_F (A + B/2) ≥ 6`.
    Proof: `T` crosses `e` onto `x`. Now `x` sends a root-layer pebble and a donor pebble along the same way, one in each layer. The pile `z`
    gains two units, so `f` weighs eight. No price, no connectivity, any number of pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
theorem no_touch (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {e f g x z : V} {T F : V → Prop}
    (ex : G.adj e x) (px : 2 ≤ B x) (ax : 1 ≤ A x) (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r) (zr : z ≠ r) (xz : x ≠ z)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ x ∧ t ≠ f ∧ t ≠ g ∧ ¬ F t) (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ e ∧ t ≠ x)
    (Fz : F z) (oz : B z % 2 = 1) (ef : e ≠ f) (eg : e ≠ g) (xf : x ≠ f) (xg : x ≠ g)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ ¬ T v ∧ ¬ F v) (w : Way G S z x)
    (four : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (six : 6 ≤ 2 * A f + B f + 4 * min 1 (A g) + total G.verts (fun t => if F t then A t + B t / 2 else 0)) : False := by
  have xe : x ≠ e := (adj_ne ex).symm
  have Tx : ¬ T x := fun h => (hT x h).2.2.1 rfl
  have l1 := cross_loss bad ex (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four
  -- the root-layer pebble
  obtain ⟨P,hP,nP,l2⟩ := walk_loss l1 xz (by simp only [if_true]; rw [if_neg (fun h => h.elim xe Tx)]; omega) (S:=S)
    (fun v h => by have := hS v h; rw [if_neg (fun k => k.elim this.2.2.1 this.2.2.2.2.2.1)]; omega) w
  -- the donor pebble
  obtain ⟨Q,hQ,nQ,l3⟩ := walk_donor l2 xz (by rw [if_neg (fun h => h.elim xe Tx)]; exact px) (S:=S)
    (fun v h => by have := hS v h; rw [if_neg (fun k => k.elim this.2.2.1 this.2.2.2.2.2.1)]; omega) w
  have off : ∀ v, (F v ∨ v = f ∨ v = g) → ¬ P v ∧ ¬ Q v ∧ ¬ (v = e ∨ T v) := fun v n => by
    have a : v ≠ x := fun q => by
      rcases n with n | n | n
      · exact (hF v n).2.2.2.2 q
      · exact xf (q.symm.trans n)
      · exact xg (q.symm.trans n)
    have b : ¬ S v := fun s => by
      have := hS v s
      rcases n with n | n | n
      · exact this.2.2.2.2.2.2 n
      · exact this.2.2.2.1 n
      · exact this.2.2.2.2.1 n
    refine ⟨fun h => (hP v h).elim a b,fun h => (hQ v h).elim a b,fun h => ?_⟩
    rcases h with h | h
    · rcases n with n | n | n
      · exact (hF v n).2.2.2.1 h
      · exact ef (h.symm.trans n)
      · exact eg (h.symm.trans n)
    · have y := hT v h
      rcases n with n | n | n
      · exact y.2.2.2.2.2 n
      · exact y.2.2.2.1 n
      · exact y.2.2.2.2.1 n
  have law := load_law l3 (by simp [zr.symm,br]) fr fg gr
  have zf : f ≠ z := (adj_ne (hF z Fz).2.1).symm
  have zg : g ≠ z := (hF z Fz).2.2.1.symm
  obtain ⟨f1,f2,f3⟩ := off f (.inr (.inl rfl))
  obtain ⟨g1,g2,g3⟩ := off g (.inr (.inr rfl))
  simp only [if_neg f1,if_neg f2,if_neg f3,if_neg g1,if_neg g3,if_neg zf,if_neg zg,if_neg xf.symm,if_neg xg.symm,Nat.add_zero] at law
  have sum : total G.verts (fun t => (if F t then A t + B t / 2 else 0) + if t = z then 2 else 0) ≤ nearby G
      (fun v => (if P v then 0 else (if v = e ∨ T v then 0 else A v) + if v = x then 1 else 0) + if v = z then 1 else 0)
      (fun v => (if Q v then 0 else if v = e ∨ T v then 0 else B v) + if v = z then 1 else 0) f g := total_le_total fun t _ => by
    by_cases h : F t
    · obtain ⟨t1,t2,t3⟩ := off t (.inl h)
      have y := hF t h
      simp only [if_pos h,if_neg t1,if_neg t2,if_neg t3,if_neg y.2.2.2.2]
      by_cases tz : t = z
      · subst tz; simp only [if_true]
        rw [if_pos (show 2 ≤ B t + 1 ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩)]; omega
      · simp only [if_neg tz,Nat.add_zero]
        rw [if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ g from ⟨y.1,y.2.1,y.2.2.1⟩)]; exact Nat.le_refl _
    · have tz : t ≠ z := fun q => h (q ▸ Fz)
      rw [if_neg h,if_neg tz]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete z)] at sum
  omega
end Seven
#print axioms Seven.no_touch
