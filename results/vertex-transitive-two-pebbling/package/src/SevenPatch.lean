import SevenHome
import SevenRegion

/-! # What the rest of the board does to a set of components
    `K` is a set of odd sites closed under stepping to odd sites, not next to the root; its rim is the set of
    empty sites next to it. `outside_supply`: let `C` satisfy the price hypothesis and let `K` hold at most
    `(f+1)/2` of the `f` pairs. Then the part of `C` outside `K` wins alone, or puts four pebbles on one rim
    site, or puts two on one rim site and one on another at the same time.
    Any graph, any distance, no cost hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- One pebble at a time through `K`: if the outside never supplies more than one passage, `C` without the
    pairs of `K` loses. -/
theorem pass_once {C : Board V} (root : C r = 0) (zero : ∀ v, C v % 2 = 0 → C v = 0) {K : V → Prop}
    (cl : OddClosed G C K) (away : ¬ Touch G K r)
    (once : ∀ D, Reach G (cut C fun v => ¬ K v) D → (∀ v, K v → D v = 0) → D r = 0 ∧
      ∀ t, Touch G K t → 2 ≤ D t → D t ≤ 3 ∧ ∀ t', Touch G K t' → t' ≠ t → D t' = 0) :
    ¬ Solves G (strip C K) r := by
  classical
  have kr : ¬ K r := fun h => by have := cl.1 r h; omega
  let one : Board V := fun v => if K v then 1 else 0
  have one_le : ∀ v, one v ≤ 1 := fun v => by simp only [one]; split <;> omega
  have one_off : ∀ v, ¬ K v → one v = 0 := fun v h => by simp only [one,if_neg h]
  let O := cut C fun v => ¬ K v
  let Early : Board V → Prop := fun E => ∃ D, Reach G O D ∧ (∀ v, K v → D v = 0) ∧ ∀ v, E v ≤ D v + one v
  let Late : Board V → Prop := fun E => ∃ D t q, Reach G O D ∧ (∀ v, K v → D v = 0) ∧ Touch G K t ∧ 2 ≤ D t ∧
    (K q ∨ (Touch G K q ∧ q ≠ t)) ∧ ∀ v, E v + 2 * single t 1 v ≤ D v + one v + single q 1 v
  have main : ∀ E, Reach G (strip C K) E → Early E ∨ Late E := by
    intro E w
    induction w with
    | refl =>
      refine .inl ⟨O,.refl _,fun v h => by simp [O,cut,h],fun v => ?_⟩
      by_cases h : K v
      · have := cl.1 v h; simp only [strip,O,cut,one,if_pos h]; omega
      · simp only [strip,O,cut,one,if_neg h]; simp [h]
    | @tail E F _ s ih =>
      obtain ⟨x,y,xy,two,ex,ey,rest⟩ := s
      have ne : x ≠ y := fun e => G.irrefl _ (e ▸ xy)
      rcases ih with ⟨D,w,dk,le⟩ | ⟨D,t,q,w,dk,tt,dt,hq,le⟩
      · have kx : ¬ K x := fun h => by have := le x; have := dk x h; have := one_le x; omega
        have dx : 2 ≤ D x := by have := le x; have := one_off x kx; omega
        by_cases ky : K y
        · refine .inr ⟨D,x,y,w,dk,⟨kx,y,ky,G.symm xy⟩,dx,.inl ky,fun v => ?_⟩
          have := le v
          by_cases e1 : v = x
          · subst e1; simp only [single,if_true,if_neg ne]; omega
          · by_cases e2 : v = y
            · subst e2; simp only [single,if_true,if_neg e1]; omega
            · have := rest v e1 e2; simp only [single,if_neg e1,if_neg e2]; omega
        · refine .inl ⟨fun v => if v = x then D x - 2 else if v = y then D y + 1 else D v,
            .tail w ⟨x,y,xy,dx,by simp; omega,by simp [Ne.symm ne],fun v a b => by simp [a,b]⟩,
            fun v h => ?_,fun v => ?_⟩
          · have a : v ≠ x := fun e => kx (e ▸ h)
            have b : v ≠ y := fun e => ky (e ▸ h)
            simp only [if_neg a,if_neg b]; exact dk v h
          · have := le v
            by_cases e1 : v = x
            · subst e1; simp only [if_true]; omega
            · by_cases e2 : v = y
              · subst e2; simp only [if_neg e1,if_true]; omega
              · have := rest v e1 e2; simp only [if_neg e1,if_neg e2]; omega
      · obtain ⟨_,lim⟩ := once D w dk
        obtain ⟨d3,others⟩ := lim t tt dt
        by_cases kx : K x
        · -- the passing pebble moves
          have xt : x ≠ t := fun e => tt.1 (e ▸ kx)
          have qx : q = x := by
            apply Classical.byContradiction
            intro no
            have := le x; have := dk x kx; have := one_le x
            simp only [single,if_neg xt,if_neg (fun e : x = q => no e.symm)] at *; omega
          subst qx
          by_cases yt : y = t
          · subst yt
            refine .inl ⟨D,w,dk,fun v => ?_⟩
            have := le v
            by_cases e1 : v = q
            · subst e1; have := one_le v; simp only [single,if_true,if_neg xt] at *; omega
            · by_cases e2 : v = y
              · subst e2; simp only [single,if_true,if_neg e1] at *; omega
              · have := rest v e1 e2; simp only [single,if_neg e1,if_neg e2] at *; omega
          · have hy : K y ∨ (Touch G K y ∧ y ≠ t) := by
              by_cases ky : K y
              · exact .inl ky
              · exact .inr ⟨⟨ky,q,kx,xy⟩,yt⟩
            refine .inr ⟨D,t,y,w,dk,tt,dt,hy,fun v => ?_⟩
            have := le v
            by_cases e1 : v = q
            · subst e1; have := one_le v; simp only [single,if_true,if_neg xt,if_neg ne] at *; omega
            · by_cases e2 : v = y
              · subst e2; simp only [single,if_true,if_neg e1,if_neg yt] at *; omega
              · have := rest v e1 e2; simp only [single,if_neg e1,if_neg e2] at *; omega
        · have ox := one_off x kx
          have xt : x ≠ t := fun e => by
            subst e
            have qx : ¬ x = q := fun e => by
              rcases hq with h | ⟨_,h⟩
              · exact kx (e ▸ h)
              · exact h e.symm
            have := le x; simp only [single,if_true,if_neg qx] at this; omega
          have nt : ¬ Touch G K x := fun h => by
            have a := others x h xt
            have := le x; simp only [single,if_neg xt] at this
            split at this <;> omega
          have qx : ¬ x = q := fun e => by
            rcases hq with h | ⟨h,_⟩
            · exact kx (e ▸ h)
            · exact nt (e ▸ h)
          have dx : 2 ≤ D x := by have := le x; simp only [single,if_neg xt,if_neg qx] at this; omega
          have ky : ¬ K y := fun h => nt ⟨kx,y,h,G.symm xy⟩
          refine .inr ⟨fun v => if v = x then D x - 2 else if v = y then D y + 1 else D v,t,q,
            .tail w ⟨x,y,xy,dx,by simp; omega,by simp [Ne.symm ne],fun v a b => by simp [a,b]⟩,
            fun v h => ?_,tt,?_,hq,fun v => ?_⟩
          · have a : v ≠ x := fun e => kx (e ▸ h)
            have b : v ≠ y := fun e => ky (e ▸ h)
            simp only [if_neg a,if_neg b]; exact dk v h
          · simp only [if_neg (Ne.symm xt)]
            by_cases e : t = y
            · subst e; simp only [if_true]; omega
            · simp only [if_neg e]; omega
          · have := le v
            by_cases e1 : v = x
            · subst e1; simp only [if_true]; omega
            · by_cases e2 : v = y
              · subst e2; simp only [if_neg e1,if_true]; omega
              · have := rest v e1 e2; simp only [if_neg e1,if_neg e2]; omega
  intro ⟨E,w,l⟩
  rcases main E w with ⟨D,w,dk,le⟩ | ⟨D,t,q,w,dk,tt,dt,hq,le⟩
  · have := (once D w dk).1; have := le r; have := one_off r kr; omega
  · have a := (once D w dk).1; have b := le r; have c := one_off r kr
    have : ¬ r = q := fun e => by
      rcases hq with h | ⟨h,_⟩
      · exact kr (e ▸ h)
      · exact away (e ▸ h)
    simp only [single,if_neg this] at b; omega

/-- **Supply from outside.** -/
theorem outside_supply {C : Board V} (all : Priced G r C) (root : C r = 0)
    (zero : ∀ v, C v % 2 = 0 → C v = 0) {K : V → Prop} (cl : OddClosed G C K) (away : ¬ Touch G K r)
    (few : 2 * pairsOn G C K ≤ pairSum G C + 1) :
    ∃ D, Reach G (cut C fun v => ¬ K v) D ∧ (1 ≤ D r ∨ ∃ t, Touch G K t ∧ 2 ≤ D t ∧
      (4 ≤ D t ∨ ∃ t', Touch G K t' ∧ t' ≠ t ∧ 1 ≤ D t')) := by
  apply Classical.byContradiction
  intro no
  refine pass_once root zero cl away (fun D w _ => ⟨?_,fun t tt dt => ⟨?_,fun t' tt' ne => ?_⟩⟩)
    (all _ ?_)
  · exact Classical.byContradiction fun h => no ⟨D,w,.inl (by omega)⟩
  · exact Classical.byContradiction fun h => no ⟨D,w,.inr ⟨t,tt,dt,.inl (by omega)⟩⟩
  · exact Classical.byContradiction fun h => no ⟨D,w,.inr ⟨t,tt,dt,.inr ⟨t',tt',ne,by omega⟩⟩⟩
  · have a := mass_strip (G := G) C K
    have b := mass_eq_two_pairSum_add_odd G C
    omega
end Seven
#print axioms Seven.outside_supply
