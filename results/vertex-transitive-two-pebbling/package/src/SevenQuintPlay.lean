import SevenQuint
import SevenCommonGate
import SevenQuadShut

/-! # Plays on the five-pair board, and the cut with two hub exits

    `Quint.play`: two wins on disjoint odd sites with disjoint pairs are two wins of the board.
    `hub_three`: two own pairs and one arrival at a hub win once.
    `Quint.gate`: three pairs in a region whose exits are `h` and `k` force a way from `h` or `k` to `r`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

theorem way_to_join {S : V → Prop} {a b : V} (w : Way G S b a) (sa : S a) : ∃ t, Join G S a t ∧ G.adj t b := by
  induction w with
  | edge e => exact ⟨_, .refl sa, e⟩
  | @step a c e s _ ih =>
    obtain ⟨t, j, tb⟩ := ih s
    exact ⟨t, ((Join.refl sa).tail e s).trans j, tb⟩

/-- A pair next to or on `S` walks to the end of the way. -/
theorem way_send {S : V → Prop} {a b : V} (w : Way G S b a) (nb : ¬ S b) : Can G (onSet S ⊞ single a 2) (single b 1) := by
  cases w with
  | edge e => exact (Can.move e).more fun v => by simp only [addBoard]; omega
  | @step _ c e s w =>
    obtain ⟨t, j, tb⟩ := way_to_join w s
    exact ((Can.refl (onSet S)).add (Can.move e)).trans (go j tb nb)

theorem join_send {S : V → Prop} {a t b : V} (j : Join G S a t) (tb : G.adj t b) (nb : ¬ S b) :
    Can G (onSet S ⊞ single a 2) (single b 1) :=
  (go j tb nb).more fun v => by simp only [addBoard, single]; split <;> omega

/-- Two own pairs and one arrival at the hub. -/
theorem hub_three {T : V → Prop} {U : Board V} {a b h d : V} (ah : G.adj a h) (bh : G.adj b h) (hd : G.adj h d) (dr : G.adj d r)
    (nh : ¬ T h) (arr : Can G (onSet T ⊞ U) (single h 1)) :
    Can G (onSet (fun v => T v ∨ v = h) ⊞ (single a 2 ⊞ single b 2 ⊞ U)) (single r 1) := by
  have four : Can G (single h 4) (single r 1) := Can.deliver.2 (hub_four_delivers hd dr)
  have s := ((Can.move ah).add (Can.move bh)).add ((Can.refl (G := G) (single h 1)).add arr)
  refine ((s.more fun v => ?_).less fun v => ?_).trans four
  · simp only [addBoard, onSet, single]
    by_cases e : v = h
    · subst e; simp [nh]; omega
    · by_cases t : T v <;> simp [e, t] <;> omega
  · by_cases e : v = h <;> simp [addBoard, single, e]

/-- A way to `r` may be taken without passing `r` earlier. -/
theorem way_noroot {S : V → Prop} {a : V} (w : Way G S r a) : Way G (fun v => S v ∧ v ≠ r) r a := (way_hit r w).elim id fun h => h.2

namespace Quint
variable {E : Board V} (Q : Quint G r E)

/-- The odd sites. -/
def O (v : V) : Prop := v ≠ r ∧ v ≠ Q.d₁ ∧ v ≠ Q.d₂ ∧ v ≠ Q.d₃
/-- The five pairs. -/
def u : Board V := single Q.a₁ 2 ⊞ single Q.b₁ 2 ⊞ single Q.a₂ 2 ⊞ single Q.b₂ 2 ⊞ single Q.e 2

theorem holds (v : V) : onSet Q.O v + Q.u v ≤ E v := by
  have p := Q.pairs_le v
  simp only [u, addBoard]
  by_cases o : Q.O v
  · have := Q.odd v o.1 o.2.1 o.2.2.1 o.2.2.2
    simp only [onSet, if_pos o]; omega
  · simp only [onSet, if_neg o]; omega

/-- **Two disjoint wins.** -/
theorem play {S T : V → Prop} {U W : Board V} (hS : Can G (onSet S ⊞ U) (single r 1)) (hT : Can G (onSet T ⊞ W) (single r 1))
    (sO : ∀ v, S v → Q.O v) (tO : ∀ v, T v → Q.O v) (dis : ∀ v, S v → T v → False) (le : ∀ v, U v + W v ≤ Q.u v) : Delivers G E r 2 := by
  have h := LeafFiveProof.can_two_wins hS hT
  refine Can.deliver.1 ((Can.deliver.2 h).more fun v => ?_)
  have a := Q.holds v
  have b := le v
  have c : onSet S v + onSet T v ≤ onSet Q.O v := by
    have := sO v; have := tO v; have := dis v
    simp only [onSet]
    by_cases s : S v <;> by_cases t : T v <;> by_cases o : Q.O v <;> simp_all
  simp only [addBoard]; omega

theorem Oh₁ : Q.O Q.h₁ := ⟨fun e => by have := Q.Eh₁; rw [e, Q.Er] at this; omega, fun e => by have := Q.Eh₁; rw [e, Q.Ed₁] at this; omega,
  fun e => by have := Q.Eh₁; rw [e, Q.Ed₂] at this; omega, fun e => by have := Q.Eh₁; rw [e, Q.Ed₃] at this; omega⟩
theorem Oh₂ : Q.O Q.h₂ := ⟨fun e => by have := Q.Eh₂; rw [e, Q.Er] at this; omega, fun e => by have := Q.Eh₂; rw [e, Q.Ed₁] at this; omega,
  fun e => by have := Q.Eh₂; rw [e, Q.Ed₂] at this; omega, fun e => by have := Q.Eh₂; rw [e, Q.Ed₃] at this; omega⟩
theorem Oh₃ : Q.O Q.h₃ := ⟨fun e => by have := Q.Eh₃; rw [e, Q.Er] at this; omega, fun e => by have := Q.Eh₃; rw [e, Q.Ed₁] at this; omega,
  fun e => by have := Q.Eh₃; rw [e, Q.Ed₂] at this; omega, fun e => by have := Q.Eh₃; rw [e, Q.Ed₃] at this; omega⟩

/-- **The forced way out.** `R` has only the exits `h, k`. Three pairs on a site of `R` get past `h, k, d₁, d₂, d₃`:
    from `h` or from `k` a way to `r` uses only odd sites outside `R` and not the other exit. -/
theorem gate {R : V → Prop} {x h k : V} (hx : R x) (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) (Rh : ¬ R h) (Rk : ¬ R k)
    (hO : Q.O h) (kO : Q.O k) (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = h ∨ b = k) :
    ∃ z, (z = h ∨ z = k) ∧ ∃ S : V → Prop, Way G S r z ∧ (∀ v, S v → Q.O v ∧ ¬ R v ∧ v ≠ h ∧ v ≠ k) ∧ ∀ v, S v → Way G S r v := by
  classical
  let Z : V → Prop := fun v => v = h ∨ v = k ∨ v = Q.d₁ ∨ v = Q.d₂ ∨ v = Q.d₃
  have zr : ¬ Z r := by
    rintro (e | e | e | e | e)
    · exact hO.1 e.symm
    · exact kO.1 e.symm
    · have q := Q.d₁r; rw [← e] at q; exact G.irrefl _ q
    · have q := Q.d₂r; rw [← e] at q; exact G.irrefl _ q
    · have q := Q.d₃r; rw [← e] at q; exact G.irrefl _ q
  have ZR : ∀ v, Z v → ¬ R v := by
    rintro v (e | e | e | e | e) <;> subst e
    · exact Rh
    · exact Rk
    · exact Rd.1
    · exact Rd.2.1
    · exact Rd.2.2
  have few : sites G Z ≤ 5 := Nat.le_trans (sites_mono fun v h => by simpa using h) (sites_list (G := G) [h, k, Q.d₁, Q.d₂, Q.d₃])
  have leave : ∀ {S : V → Prop} {w y : V}, ¬ R w → R y → Way G S w y → w = h ∨ w = k ∨ S h ∨ S k := fun {S w y} nw ry way => by
    obtain ⟨z, nz, c, a, ra, az⟩ := way_exit nw ry way
    rcases ex a z ra az nz with e | e <;> rcases c with c | c
    · exact .inl (c.symm.trans e)
    · exact .inr (.inr (.inl (e ▸ c)))
    · exact .inr (.inl (c.symm.trans e))
    · exact .inr (.inr (.inr (e ▸ c)))
  have hZ : Z h := .inl rfl
  have kZ : Z k := .inr (.inl rfl)
  rcases upN_common_gate Q.up zr (fun e => Rr (e ▸ hx)) (fun z => ZR x z hx) few with w | ⟨z, zz, w, lane⟩
  · rcases leave Rr hx w with e | e | e | e
    · exact absurd e.symm hO.1
    · exact absurd e.symm kO.1
    · exact absurd hZ e
    · exact absurd kZ e
  · have zz' : z = h ∨ z = k := by
      rcases leave (ZR z zz) hx w with e | e | e | e
      · exact .inl e
      · exact .inr e
      · exact absurd hZ e
      · exact absurd kZ e
    refine ⟨z, zz', _, (way_noroot lane).keep, fun v hv => ?_, fun v hv => hv.2.keep⟩
    obtain ⟨⟨nz, vr⟩, wv⟩ := hv
    refine ⟨⟨vr, fun e => nz (.inr (.inr (.inl e))), fun e => nz (.inr (.inr (.inr (.inl e)))), fun e => nz (.inr (.inr (.inr (.inr e))))⟩, fun rv => ?_,
      fun e => nz (.inl e), fun e => nz (.inr (.inl e))⟩
    rcases leave Rr rv wv with e | e | e | e
    · exact hO.1 e.symm
    · exact kO.1 e.symm
    · exact e.1 hZ
    · exact e.1 kZ

end Quint
end Seven
#print axioms Seven.Quint.gate
#print axioms Seven.Quint.play
