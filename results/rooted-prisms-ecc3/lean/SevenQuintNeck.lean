import SevenQuintPen

/-! # The neck: two pairs that must share one site to reach the third hub

    `Quint.neck`: a set `X` with exits `h₁, h₂` and one more site `y`, inside a region whose exits are the three hubs.
    With no lane to `r` and no crossing between `h₃` and the other two groups, three pairs in `X` lose against
    `r, d₁, d₂, d₃, h₁, h₂`. This contradicts the price. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

namespace Quint
variable {E : Board V} (Q : Quint G r E)

/-- `v` lies outside `R` and off the hubs. -/
def Mid (R : V → Prop) (v : V) : Prop := Q.O v ∧ ¬ R v ∧ ¬ Q.Hub v
/-- `v` gets to the door `d` through `Mid`. -/
def Near (R : V → Prop) (d v : V) : Prop := Q.Mid R v ∧ ∃ w, Join G (Q.Mid R) v w ∧ G.adj w d
/-- `h` has a clean way to `d`. -/
def Cross (R : V → Prop) (h d : V) : Prop := G.adj h d ∨ ∃ v, G.adj h v ∧ Q.Near R d v

theorem Cross.way {Q : Quint G r E} {R : V → Prop} {h d : V} (c : Q.Cross R h d) : ∃ S, Way G S d h ∧ ∀ v, S v → Q.Near R d v := by
  rcases c with a | ⟨v, hv, m, w, j, wd⟩
  · exact ⟨fun _ => False, .edge a, fun _ => False.elim⟩
  · have main : ∀ {w}, Join G (Q.Mid R) v w → Near Q R d w → Way G (Near Q R d) w h := fun {w} j => by
      induction j with
      | refl m' => exact fun _ => .edge hv
      | @tail x y jx xy my ih =>
        intro ny
        obtain ⟨_, w', jw, wd'⟩ := ny
        have nx : Near Q R d x := ⟨jx.last, w', ((Join.refl jx.last).tail xy my).trans jw, wd'⟩
        exact (ih nx).snoc nx xy
    have nw : Near Q R d w := ⟨j.last, w, .refl j.last, wd⟩
    exact ⟨_, (main j nw).snoc nw wd, fun _ h => h⟩

theorem Near.extend {Q : Quint G r E} {R : V → Prop} {d a b : V} (ma : Q.Mid R a) (ab : G.adj a b) (nb : Q.Near R d b) : Q.Near R d a := by
  obtain ⟨mb, w, j, wd⟩ := nb
  exact ⟨ma, w, ((Join.refl ma).tail ab mb).trans j, wd⟩

/-- What the walks reach without passing a door. -/
def Web (R : V → Prop) (v : V) : Prop := R v ∨ ∃ z, Q.Hub z ∧ Join G (fun v => Q.O v ∧ ¬ R v) z v

theorem Web.cases {Q : Quint G r E} {R : V → Prop} {v : V} (w : Q.Web R v) : R v ∨ Q.Hub v ∨ Q.Mid R v := by
  rcases w with h | ⟨z, _, j⟩
  · exact .inl h
  · by_cases h : Q.Hub v
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨j.last.1, j.last.2, h⟩)

theorem Web.next {Q : Quint G r E} {R : V → Prop} (P : Q.Pen R) {a b : V} (w : Q.Web R a) (ab : G.adj a b) :
    Q.Web R b ∨ b = r ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃ := by
  classical
  by_cases o : Q.O b
  · refine .inl ?_
    by_cases rb : R b
    · exact .inl rb
    · rcases w with h | ⟨z, hz, j⟩
      · exact .inr ⟨b, P.ex a b h ab rb, .refl ⟨o, rb⟩⟩
      · exact .inr ⟨z, hz, j.tail ab ⟨o, rb⟩⟩
  · refine .inr (Classical.byContradiction fun no => o ⟨fun e => no (.inl e), fun e => no (.inr (.inl e)), fun e => no (.inr (.inr (.inl e))), fun e => no (.inr (.inr (.inr e)))⟩)

theorem Web.O {Q : Quint G r E} {R : V → Prop} (P : Q.Pen R) {v : V} (w : Q.Web R v) : Q.O v := by
  rcases w with h | ⟨z, _, j⟩
  · exact Q.region_O P.r' P.d' h
  · exact j.last.1

theorem neck {R X : V → Prop} {x₀ y : V} (P : Q.Pen R) (sub : ∀ v, X v → R v) (hx₀ : X x₀) (Ry : R y) (Xy : ¬ X y)
    (exX : ∀ a b, X a → G.adj a b → ¬ X b → b = Q.h₁ ∨ b = Q.h₂ ∨ b = y)
    (noLane : ∀ v, Q.Web R v → ¬ R v → ¬ G.adj v r)
    (n31 : ¬ Q.Cross R Q.h₃ Q.d₁) (n32 : ¬ Q.Cross R Q.h₃ Q.d₂) (n13 : ¬ Q.Cross R Q.h₁ Q.d₃) (n23 : ¬ Q.Cross R Q.h₂ Q.d₃) : False := by
  classical
  let Z : V → Prop := fun v => v = Q.h₁ ∨ v = Q.h₂ ∨ v = Q.d₁ ∨ v = Q.d₂ ∨ v = Q.d₃
  have zr : ¬ Z r := by
    rintro (e | e | e | e | e)
    · exact Q.Oh₁.1 e.symm
    · exact Q.Oh₂.1 e.symm
    · have q := Q.d₁r; rw [← e] at q; exact G.irrefl _ q
    · have q := Q.d₂r; rw [← e] at q; exact G.irrefl _ q
    · have q := Q.d₃r; rw [← e] at q; exact G.irrefl _ q
  have few : sites G Z ≤ 5 := Nat.le_trans (sites_mono fun v h => by simpa using h) (sites_list (G := G) [Q.h₁, Q.h₂, Q.d₁, Q.d₂, Q.d₃])
  let L : Board V := fun v => (if v = r ∨ Z v then 0 else 1) + if v = x₀ then 6 else 0
  have win : Solves G L r := by
    have h0 := upN_three_pairs Q.up zr few x₀
    refine Eq.mp (congrArg (fun B => Solves G B r) ?_) h0
    funext v; simp only [L]; by_cases h : v = r ∨ Z v <;> simp [h]
  have Rx := sub _ hx₀
  have dn : ∀ {d}, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → ¬ Q.O d := by
    rintro d (e | e | e) o <;> subst e
    · exact o.2.1 rfl
    · exact o.2.2.1 rfl
    · exact o.2.2.2 rfl
  have Wr : ¬ Q.Web R r := fun h => (h.O P).1 rfl
  have Wd : ∀ {d}, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → ¬ Q.Web R d := fun hd h => dn hd (h.O P)
  have x3 : x₀ ≠ Q.h₃ := fun e => P.h₃' (e ▸ Rx)
  have x1 : x₀ ≠ Q.h₁ := fun e => P.h₁' (e ▸ Rx)
  have x2 : x₀ ≠ Q.h₂ := fun e => P.h₂' (e ▸ Rx)
  have xy : x₀ ≠ y := fun e => Xy (e ▸ hx₀)
  have y1 : y ≠ Q.h₁ := fun e => P.h₁' (e ▸ Ry)
  have y2 : y ≠ Q.h₂ := fun e => P.h₂' (e ▸ Ry)
  have y3 : y ≠ Q.h₃ := fun e => P.h₃' (e ▸ Ry)
  have Lx : L x₀ ≤ 7 := by simp only [L, if_true]; split <;> omega
  have L1 : ∀ v, v ≠ x₀ → L v ≤ 1 := fun v e => by simp only [L, if_neg e]; split <;> omega
  have LZ : ∀ v, v ≠ x₀ → Z v → L v = 0 := fun v e z => by simp only [L, if_neg e, if_pos (Or.inr z : v = r ∨ Z v)]
  have Zx : ∀ v, Z v → v ≠ x₀ := by
    rintro v (e | e | e | e | e) h <;> subst h
    · exact x1 e
    · exact x2 e
    · exact P.d'.1 (e ▸ Rx)
    · exact P.d'.2.1 (e ▸ Rx)
    · exact P.d'.2.2 (e ▸ Rx)
  -- the first two codings
  let k : V → V → Nat := fun d v => if v = d then 4 else if v = Q.h₁ ∨ v = Q.h₂ then 2 else if Q.Near R d v then 3 else if Q.Web R v then 1 else 0
  let m : V → Nat := fun v => if v = Q.d₃ then 6 else if v = Q.h₃ then 4 else if v = Q.h₁ ∨ v = Q.h₂ ∨ v = y then 2 else
    if Q.Near R Q.d₃ v then 5 else if X v then 1 else if Q.Web R v then 3 else 0
  have kg : ∀ d v, gain (k d v) ≤ 2 := fun d v => by
    simp only [k]; split; decide; split; decide; split; decide; split <;> decide
  have edge1 : ∀ d, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → ¬ Q.Cross R Q.h₃ d → ∀ a b, Q.Web R a → G.adj a b → gain (k d b) ≤ loss (k d a) := by
    intro d hd nc a b wa ab
    have ad : a ≠ d := fun e => Wd hd (e ▸ wa)
    by_cases h12 : a = Q.h₁ ∨ a = Q.h₂
    · have : k d a = 2 := by simp only [k, if_neg ad, if_pos h12]
      rw [this]; exact Nat.le_trans (kg d b) (by decide)
    · by_cases na : Q.Near R d a
      · have : k d a = 3 := by simp only [k, if_neg ad, if_neg h12, if_pos na]
        rw [this]; exact Nat.le_trans (kg d b) (by decide)
      · have ka : k d a = 1 := by simp only [k, if_neg ad, if_neg h12, if_neg na, if_pos wa]
        have bad : b ≠ d ∧ ¬ Q.Near R d b := by
          rcases wa.cases with h | h | h
          · refine ⟨fun e => ?_, fun nb => nb.1.2.2 (P.ex a b h ab nb.1.2.1)⟩
            have nRd : ¬ R b := fun rb => Wd hd (e ▸ .inl rb)
            exact dn hd (e ▸ Q.hubO (P.ex a b h ab nRd))
          · have e3 : a = Q.h₃ := (h.resolve_left fun e => h12 (.inl e)).resolve_left fun e => h12 (.inr e)
            subst e3
            exact ⟨fun e => nc (.inl (e ▸ ab)), fun nb => nc (.inr ⟨b, ab, nb⟩)⟩
          · exact ⟨fun e => na ⟨h, a, .refl h, e ▸ ab⟩, fun nb => na (nb.extend h ab)⟩
        rw [ka]; simp only [k, if_neg bad.1, if_neg bad.2]; split; decide; split <;> decide
  have start1 : ∀ d, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → total G.verts (fun v => wo (k d v) (L v)) ≤ 3 := by
    intro d hd
    refine start_le (a := x₀) (b := x₀) (c := x₀) (n := 3) (m := 0) (l := 0) (fun v => ?_) (by omega)
    have xd : x₀ ≠ d := fun e => dn hd (e ▸ Q.region_O P.r' P.d' Rx)
    by_cases vx : v = x₀
    · subst vx
      have nn : ¬ Q.Near R d v := fun h => h.1.2.1 Rx
      have : k d v = 1 := by simp only [k, if_neg xd, if_neg (show ¬ (v = Q.h₁ ∨ v = Q.h₂) from fun h => h.elim x1 x2), if_neg nn, if_pos (show Q.Web R v from .inl Rx)]
      rw [this]; simp only [wo, if_true]; omega
    · have l1 := L1 v vx
      by_cases vd : v = d
      · have : L v = 0 := LZ v vx (by rcases hd with e | e | e <;> rw [vd, e] <;> simp [Z])
        rw [this]; simp only [wo]; split <;> omega
      · by_cases v12 : v = Q.h₁ ∨ v = Q.h₂
        · have : L v = 0 := LZ v vx (v12.elim .inl fun e => .inr (.inl e))
          rw [this]; simp only [wo]; split <;> omega
        · by_cases nv : Q.Near R d v
          · have : k d v = 3 := by simp only [k, if_neg vd, if_neg v12, if_pos nv]
            rw [this]; simp only [wo]; omega
          · by_cases wv : Q.Web R v
            · have : k d v = 1 := by simp only [k, if_neg vd, if_neg v12, if_neg nv, if_pos wv]
              rw [this]; simp only [wo]; omega
            · have : k d v = 0 := by simp only [k, if_neg vd, if_neg v12, if_neg nv, if_neg wv]
              rw [this]; simp only [wo]; omega
  -- the coding for the third door
  have hd3 : Q.d₃ = Q.d₁ ∨ Q.d₃ = Q.d₂ ∨ Q.d₃ = Q.d₃ := .inr (.inr rfl)
  have mg : ∀ v, gain (m v) ≤ 4 := fun v => by
    simp only [m]; split; decide; split; decide; split; decide; split; decide; split; decide; split <;> decide
  have mg2 : ∀ v, v ≠ Q.d₃ → ¬ Q.Near R Q.d₃ v → gain (m v) ≤ 2 := fun v a b => by
    simp only [m, if_neg a, if_neg b]; split; decide; split; decide; split; decide; split <;> decide
  have edge2 : ∀ a b, Q.Web R a → G.adj a b → gain (m b) ≤ loss (m a) := by
    intro a b wa ab
    have ad : a ≠ Q.d₃ := fun e => Wd hd3 (e ▸ wa)
    by_cases a3 : a = Q.h₃
    · have : m a = 4 := by simp only [m, if_neg ad, if_pos a3]
      rw [this]; exact mg b
    · by_cases a12 : a = Q.h₁ ∨ a = Q.h₂ ∨ a = y
      · have : m a = 2 := by simp only [m, if_neg ad, if_neg a3, if_pos a12]
        rw [this]
        refine mg2 b ?_ ?_
        · intro e
          rcases a12 with h | h | h
          · exact n13 (.inl (h ▸ e ▸ ab))
          · exact n23 (.inl (h ▸ e ▸ ab))
          · exact dn hd3 (e ▸ Q.hubO (P.ex a b (h ▸ Ry) ab fun rb => P.d'.2.2 (e ▸ rb)))
        · intro nb
          rcases a12 with h | h | h
          · exact n13 (.inr ⟨b, h ▸ ab, nb⟩)
          · exact n23 (.inr ⟨b, h ▸ ab, nb⟩)
          · exact nb.1.2.2 (P.ex a b (h ▸ Ry) ab nb.1.2.1)
      · by_cases na : Q.Near R Q.d₃ a
        · have : m a = 5 := by simp only [m, if_neg ad, if_neg a3, if_neg a12, if_pos na]
          rw [this]; exact mg b
        · by_cases xa : X a
          · have : m a = 1 := by simp only [m, if_neg ad, if_neg a3, if_neg a12, if_neg na, if_pos xa]
            rw [this]
            by_cases xb : X b
            · have b1 : b ≠ Q.d₃ := fun e => P.d'.2.2 (e ▸ sub _ xb)
              have b2 : b ≠ Q.h₃ := fun e => P.h₃' (e ▸ sub _ xb)
              have b3 : ¬ Q.Near R Q.d₃ b := fun h => h.1.2.1 (sub _ xb)
              simp only [m, if_neg b1, if_neg b2, if_neg b3, if_pos xb]; split <;> decide
            · have e := exX a b xa ab xb
              have b1 : b ≠ Q.d₃ := by
                rcases e with e | e | e <;> rw [e]
                · exact Q.Oh₁.2.2.2
                · exact Q.Oh₂.2.2.2
                · exact fun e => P.d'.2.2 (e ▸ Ry)
              have b2 : b ≠ Q.h₃ := by
                rcases e with e | e | e <;> rw [e]
                · exact Q.h₁₃
                · exact Q.h₂₃
                · exact y3
              simp only [m, if_neg b1, if_neg b2, if_pos e]; decide
          · have : m a = 3 := by simp only [m, if_neg ad, if_neg a3, if_neg a12, if_neg na, if_neg xa, if_pos wa]
            rw [this]
            have bad : b ≠ Q.d₃ ∧ ¬ Q.Near R Q.d₃ b := by
              rcases wa.cases with h | h | h
              · refine ⟨fun e => ?_, fun nb => nb.1.2.2 (P.ex a b h ab nb.1.2.1)⟩
                exact dn hd3 (e ▸ Q.hubO (P.ex a b h ab fun rb => P.d'.2.2 (e ▸ rb)))
              · rcases h with e | e | e
                · exact absurd (.inl e) a12
                · exact absurd (.inr (.inl e)) a12
                · exact absurd e a3
              · exact ⟨fun e => na ⟨h, a, .refl h, e ▸ ab⟩, fun nb => na (nb.extend h ab)⟩
            exact mg2 b bad.1 bad.2
  have start2 : total G.verts (fun v => wo (m v) (L v)) ≤ 6 := by
    refine start_le (a := x₀) (b := y) (c := Q.h₃) (n := 3) (m := 1) (l := 2) (fun v => ?_) (by omega)
    by_cases vx : v = x₀
    · subst vx
      have nn : ¬ Q.Near R Q.d₃ v := fun h => h.1.2.1 Rx
      have : m v = 1 := by simp only [m, if_neg (show v ≠ Q.d₃ from fun e => P.d'.2.2 (e ▸ Rx)), if_neg x3,
        if_neg (show ¬ (v = Q.h₁ ∨ v = Q.h₂ ∨ v = y) from fun h => h.elim x1 fun h => h.elim x2 xy), if_neg nn, if_pos hx₀]
      rw [this]; simp only [wo, if_true]; omega
    · have l1 := L1 v vx
      by_cases vd : v = Q.d₃
      · have : L v = 0 := LZ v vx (.inr (.inr (.inr (.inr vd))))
        rw [this]; simp only [wo]; split <;> omega
      · by_cases v3 : v = Q.h₃
        · have : m v = 4 := by simp only [m, if_neg vd, if_pos v3]
          rw [this]; simp only [wo, if_pos v3]; omega
        · by_cases v12 : v = Q.h₁ ∨ v = Q.h₂
          · have : L v = 0 := LZ v vx (v12.elim .inl fun e => .inr (.inl e))
            rw [this]; simp only [wo]; split <;> omega
          · by_cases vy : v = y
            · have : m v = 2 := by simp only [m, if_neg vd, if_neg v3, if_pos (show v = Q.h₁ ∨ v = Q.h₂ ∨ v = y from .inr (.inr vy))]
              rw [this]; simp only [wo, if_pos vy]; omega
            · have n12 : ¬ (v = Q.h₁ ∨ v = Q.h₂ ∨ v = y) := fun h => h.elim (fun e => v12 (.inl e)) fun h => h.elim (fun e => v12 (.inr e)) vy
              have : wo (m v) (L v) = 0 := by
                simp only [m, if_neg vd, if_neg v3, if_neg n12]
                split
                · simp only [wo]; omega
                · split
                  · simp only [wo]; omega
                  · split
                    · simp only [wo]; omega
                    · simp only [wo]
              rw [this]; exact Nat.zero_le _
  refine guard (ι := Fin 3) (W := Q.Web R) (k := fun i => if i.val = 0 then k Q.d₁ else if i.val = 1 then k Q.d₂ else m)
    (N := fun i => if i.val = 2 then 6 else 3) (L := L) ?_ ?_ ?_ ?_ Wr ?_ win
  · intro i a b wa ab
    by_cases i0 : i.val = 0
    · simp only [if_pos i0]; exact edge1 _ (.inl rfl) n31 a b wa ab
    · by_cases i1 : i.val = 1
      · simp only [if_neg i0, if_pos i1]; exact edge1 _ (.inr (.inl rfl)) n32 a b wa ab
      · simp only [if_neg i0, if_neg i1]; exact edge2 a b wa ab
  · intro a b wa ab nb
    rcases (wa.next P ab).resolve_left nb with e | e | e | e
    · exfalso; subst e
      by_cases ra : R a
      · exact Wr (.inr ⟨b, P.ex a b ra ab P.r', .refl ⟨Q.hubO (P.ex a b ra ab P.r'), P.r'⟩⟩)
      · exact noLane a wa ra ab
    · refine ⟨fun h => by have q := Q.d₁r; rw [← e, h] at q; exact G.irrefl _ q, ⟨0, by omega⟩, ?_⟩
      simp [k, e, wo]
    · refine ⟨fun h => by have q := Q.d₂r; rw [← e, h] at q; exact G.irrefl _ q, ⟨1, by omega⟩, ?_⟩
      simp [k, e, wo]
    · refine ⟨fun h => by have q := Q.d₃r; rw [← e, h] at q; exact G.irrefl _ q, ⟨2, by omega⟩, ?_⟩
      simp [m, e, wo]
  · intro i
    by_cases i0 : i.val = 0
    · simp only [if_pos i0, if_neg (show ¬ i.val = 2 by omega)]; exact start1 _ (.inl rfl)
    · by_cases i1 : i.val = 1
      · simp only [if_neg i0, if_pos i1, if_neg (show ¬ i.val = 2 by omega)]; exact start1 _ (.inr (.inl rfl))
      · simp only [if_neg i0, if_neg i1, if_pos (show i.val = 2 by omega)]; exact start2
  · intro v nv
    exact L1 v fun e => nv (e ▸ .inl Rx)
  · have rx : r ≠ x₀ := fun e => P.r' (e ▸ Rx)
    simp only [L, if_neg rx, true_or, if_true]

end Quint
end Seven
#print axioms Seven.Quint.neck
