import SevenTwoLast
import SevenManyDouble

/-! # Sealed regions
    `sealed_exit`: a region with at most one pebble on each site, whose only neighbours are the gates, cannot help a win: some gate gets two pebbles
    from outside alone, and the pebbles that stood on the gates are still there.
    `SixLoss.not_sealed`: so no region with a hole is sealed by root doors. (`A + B/2` is one pebble short; the extra pebble goes on the hole.)
-/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- The board outside a region. -/
noncomputable def offR (R : V → Prop) (D : Board V) : Board V := fun v => if R v then 0 else D v

/-- **A sealed region does not help.** -/
theorem sealed_exit {R Γ : V → Prop} (cl : ∀ u v, G.adj u v → (R v ∨ v = r) → R u ∨ Γ u ∨ u = r) {D E : Board V} (p : Reach G D E)
    (low : ∀ v, R v → D v ≤ 1) (dr : D r = 0) :
    (∃ C g, Reach G (offR R D) C ∧ Γ g ∧ ¬ R g ∧ 2 ≤ C g ∧ ∀ h, Γ h → ¬ R h → D h ≤ C h) ∨
      (E r = 0 ∧ (∀ v, R v → E v = D v) ∧ Reach G (offR R D) (offR R E) ∧ ∀ h, Γ h → ¬ R h → D h ≤ E h) := by
  induction p with
  | refl => exact .inr ⟨dr,fun _ _ => rfl,.refl _,fun _ _ _ => Nat.le_refl _⟩
  | @tail X Y _ st ih =>
    rcases ih with h | ⟨xr,same,q,keep⟩
    · exact .inl h
    · obtain ⟨u,v,uv,two,hu,hv,ho⟩ := st
      have nu : ¬ R u := fun k => by have := same u k; have := low u k; omega
      have ur : u ≠ r := fun k => by rw [k] at two; omega
      by_cases gu : Γ u
      · exact .inl ⟨offR R X,u,q,gu,nu,by simp only [offR,if_neg nu]; exact two,fun h gh nh => by simp only [offR,if_neg nh]; exact keep h gh nh⟩
      · have nv : ¬ R v := fun k => (cl u v uv (.inl k)).elim nu fun h => h.elim gu ur
        have vr : v ≠ r := fun k => (cl u v uv (.inr k)).elim nu fun h => h.elim gu ur
        refine .inr ⟨by rw [ho r ur.symm vr.symm]; exact xr,fun w k => by rw [ho w (fun e => nu (e ▸ k)) (fun e => nv (e ▸ k))]; exact same w k,
          .tail q ⟨u,v,uv,?_,?_,?_,fun w wu wv => ?_⟩,fun h gh nh => ?_⟩
        · simp only [offR,if_neg nu]; exact two
        · simp only [offR,if_neg nu]; exact hu
        · simp only [offR,if_neg nv]; exact hv
        · simp only [offR]; by_cases k : R w
          · rw [if_pos k,if_pos k]
          · rw [if_neg k,if_neg k]; exact ho w wu wv
        · have hh := keep h gh nh
          by_cases hv' : h = v
          · subst hv'; omega
          · rw [ho h (fun e => gu (e ▸ gh)) hv']; exact hh

/-- For a win. -/
theorem sealed_win {R Γ : V → Prop} (cl : ∀ u v, G.adj u v → (R v ∨ v = r) → R u ∨ Γ u ∨ u = r) {D : Board V} (win : Solves G D r)
    (low : ∀ v, R v → D v ≤ 1) (dr : D r = 0) :
    ∃ C g, Reach G (offR R D) C ∧ Γ g ∧ ¬ R g ∧ 2 ≤ C g ∧ ∀ h, Γ h → ¬ R h → D h ≤ C h := by
  obtain ⟨E,p,one⟩ := win
  rcases sealed_exit cl p low dr with h | h
  · exact h
  · have := h.1; omega

/-- **No region with a hole is sealed by doors of the root.** -/
theorem SixLoss.not_sealed {c : Connected G} (L : SixLoss G c r A B) {R Γ : V → Prop}
    (cl : ∀ u v, G.adj u v → (R v ∨ v = r) → R u ∨ Γ u ∨ u = r) (door : ∀ g, Γ g → G.adj g r) (low : ∀ v, R v → B v ≤ 1)
    {q : V} (rq : R q) (qr : q ≠ r) (aq : A q = 0) : False := by
  have st := L.s.stuck
  have up := L.s.up
  let D : Board V := addBoard (addBoard A (halfFloor B)) (single q 1)
  have win : Solves G D r := up D (by
    simp only [D,mass_add,mass_single]; have := st.size; rw [mass_add] at this; omega)
  have dr : D r = 0 := by simp [D,addBoard,halfFloor,single,L.s.ar,L.s.br,qr.symm]
  obtain ⟨C,g,p,gg,ng,two,_⟩ := sealed_win cl win (fun v k => by
    have := low v k; have := L.one v
    simp only [D,addBoard,halfFloor,single]
    by_cases vq : v = q
    · subst vq; rw [if_pos rfl,aq]; omega
    · rw [if_neg vq]; omega) dr
  have le : leBoard (offR R D) (addBoard A (halfFloor B)) := fun v => by
    simp only [offR]
    by_cases k : R v
    · rw [if_pos k]; exact Nat.zero_le _
    · rw [if_neg k]
      have : v ≠ q := fun e => k (e ▸ rq)
      simp only [D,addBoard,single,if_neg this]; omega
  exact st.lose (pass_one (door g gg) (delivers_mono G le ⟨C,p,two⟩))
end Seven
