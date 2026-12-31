import SevenSixContact

/-! # Shape 6B, one part without an edge to the root, `z` open: two arms that touch `z`

    `link_or_cut` : the pairs of `i` put a unit on each of two targets, or a set `R` with one exit `q` holds them back.
    `Trio.link`   : an arm whose every separator leaves it next to `z` puts one unit on `z` and one unit on its site `c i`.
    `Trio.two_beta` : two such arms and a way from `z` to the root give two wins. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

theorem way_ne {S : V → Prop} {a b : V} (j : Join G S a b) (ne : a ≠ b) : Way G S b a := by
  cases j with
  | refl _ => exact absurd rfl ne
  | tail j e _ => exact join_way j e

/-- A unit on a covered site walks on. -/
theorem unit_walk {S : V → Prop} {t c : V} (sc : S c) (nt : ¬ S t) (w : Way G S t c) : Can G (onSet S ⊞ single c 1) (single t 1) :=
  (way_send w.simple fun h => nt h.1).more fun v => by
    simp only [addBoard, onSet, single]
    by_cases e : v = c
    · subst e; simp [sc]
    · by_cases s : S v <;> simp [e, s]

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k : Fin 3}

theorem link_or_cut {P : V → Prop} {t₁ t₂ : V} (own : ∀ x, Q.Own i x → P x) (n₁ : ¬ P t₁) (n₂ : ¬ P t₂) (Pr : ¬ P r) (ne : t₁ ≠ t₂) (r₁ : t₁ ≠ r) (r₂ : t₂ ≠ r) :
    Can G (onSet P ⊞ Q.u i) (single t₁ 1 ⊞ single t₂ 1) ∨
    ∃ (R : V → Prop) (q : V), (∀ v, R v → P v) ∧ (∃ x, Q.Own i x ∧ R x) ∧ ¬ R q ∧ (q = t₁ ∨ q = t₂ ∨ P q) ∧
      (∀ u v, R u → G.adj u v → (P v ∨ v = t₁ ∨ v = t₂) → R v ∨ v = q) ∧
      ((∀ x, Q.Own i x → R x) ∨ ∀ u v, R u → G.adj u v → (P v ∨ v = t₁ ∨ v = t₂) → R v) := by
  classical
  have out : ∀ x, x ∈ [Q.a i, Q.b i] → x ≠ t₁ ∧ x ≠ t₂ ∧ x ≠ r := fun x hx => by
    have hp : P x := own x (by simpa [Own] using hx)
    exact ⟨fun e => n₁ (e ▸ hp), fun e => n₂ (e ▸ hp), fun e => Pr (e ▸ hp)⟩
  rcases flow_cut (G := G) P [Q.a i, Q.b i] t₁ t₂ r 1 1 0 2 ne r₁ r₂ out with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, c⟩ | ⟨R, hR, few⟩
  · have e₁ : g₁ = 1 := by omega
    have e₂ : g₂ = 1 := by omega
    subst e₁; subst e₂
    exact .inl ((c.more fun v => by simp only [packs, addBoard, Sext.u]; omega).less fun v => by simp only [addBoard]; omega)
  · right
    obtain ⟨W, hW⟩ : ∃ W : V → Prop, ∀ w, W w ↔ P w ∧ w ≠ t₁ ∧ w ≠ t₂ ∧ w ≠ r ∧ ¬ R w ∧ Nbr G R w := ⟨_, fun _ => Iff.rfl⟩
    rw [show (fun w => P w ∧ w ≠ t₁ ∧ w ≠ t₂ ∧ w ≠ r ∧ ¬ R w ∧ Nbr G R w) = W from funext fun w => propext (hW w).symm] at few
    have un : unmet R [Q.a i, Q.b i] = (if R (Q.a i) then 0 else 1) + (if R (Q.b i) then 0 else 1) := by simp [unmet]
    rw [un] at few
    have RP : ∀ v, R v → P v := fun v h => (hR v h).1.elim id fun h => own v (by simpa [Own] using h)
    have R₁ : ¬ R t₁ := fun h => (hR _ h).2.1 rfl
    have R₂ : ¬ R t₂ := fun h => (hR _ h).2.2.1 rfl
    have shell : ∀ u v, R u → G.adj u v → P v → R v ∨ W v := fun u v hu e pv => by
      by_cases rv : R v
      · exact .inl rv
      · exact .inr ((hW v).2 ⟨pv, fun e => n₁ (e ▸ pv), fun e => n₂ (e ▸ pv), fun e => Pr (e ▸ pv), rv, u, hu, e⟩)
    have some' : ∃ x, Q.Own i x ∧ R x := by
      by_cases ha : R (Q.a i)
      · exact ⟨_, Q.ownA i, ha⟩
      · by_cases hb : R (Q.b i)
        · exact ⟨_, Q.ownB i, hb⟩
        · simp only [if_neg ha, if_neg hb] at few; omega
    have full : (∀ x, Q.Own i x → R x) ∨ sites G W = 0 ∧ ¬ Nbr G R t₁ ∧ ¬ Nbr G R t₂ := by
      by_cases ha : R (Q.a i) <;> by_cases hb : R (Q.b i)
      · exact .inl fun x o => o.elim (fun e => e ▸ ha) fun e => e ▸ hb
      all_goals
        right
        simp only [ha, hb, if_true, if_false] at few
        refine ⟨by omega, fun h => ?_, fun h => ?_⟩ <;> simp only [h, if_true] at few <;> omega
    have cost : sites G W + (if Nbr G R t₁ then 1 else 0) + (if Nbr G R t₂ then 1 else 0) ≤ 1 := by omega
    by_cases h₁ : Nbr G R t₁
    · simp only [h₁, if_true] at cost
      have z := site_none (G := G) (p := W) (by omega)
      have n : ¬ Nbr G R t₂ := fun h => by simp only [h, if_true] at cost; omega
      refine ⟨R, t₁, RP, some', R₁, .inl rfl, fun u v hu e hv => ?_, full.imp id fun h => absurd h₁ h.2.1⟩
      rcases hv with h | h | h
      · exact .inl ((shell u v hu e h).resolve_right (z v))
      · exact .inr h
      · exact (n ⟨u, hu, h ▸ e⟩).elim
    by_cases h₂ : Nbr G R t₂
    · simp only [h₂, if_true] at cost
      have z := site_none (G := G) (p := W) (by omega)
      refine ⟨R, t₂, RP, some', R₂, .inr (.inl rfl), fun u v hu e hv => ?_, full.imp id fun h => absurd h₂ h.2.2⟩
      rcases hv with h | h | h
      · exact .inl ((shell u v hu e h).resolve_right (z v))
      · exact (h₁ ⟨u, hu, h ▸ e⟩).elim
      · exact .inr h
    obtain ⟨p, hp, pw⟩ := site_name (G := G) (p := W) t₁ (by omega)
    refine ⟨R, p, RP, some', ?_, ?_, fun u v hu e hv => ?_, full.imp id fun h u v hu e hv => ?_⟩
    · rcases pw with h | h
      · exact h ▸ R₁
      · exact ((hW p).1 h).2.2.2.2.1
    · rcases pw with h | h
      · exact .inl h
      · exact .inr (.inr ((hW p).1 h).1)
    · rcases hv with h | h | h
      · exact (shell u v hu e h).imp id (hp v)
      · exact (h₁ ⟨u, hu, h ▸ e⟩).elim
      · exact (h₂ ⟨u, hu, h ▸ e⟩).elim
    · rcases hv with h' | h' | h'
      · exact (shell u v hu e h').resolve_right (site_none h.1 v)
      · exact (h₁ ⟨u, hu, h' ▸ e⟩).elim
      · exact (h₂ ⟨u, hu, h' ▸ e⟩).elim

namespace Trio
variable {c : Fin 3 → V} (T : Q.Trio c)
include T

/-- A unit at the site of the arm `i` walks to the hub `k`. -/
theorem unit_hub (i k : Fin 3) : Can G (onSet (fun v => (T.K0 v ∨ Q.X k (c k) v) ∧ v ≠ Q.h k) ⊞ single (c i) 1) (single (Q.h k) 1) := by
  by_cases e : c i = Q.h k
  · rw [e]; exact (Can.refl _).more fun v => by simp only [addBoard]; omega
  · have w : Way G (fun v => T.K0 v ∨ Q.X k (c k) v) (Q.h k) (c i) := by
      by_cases h : Q.h k = c k
      · have j := (T.mid_join (T.c_mid i) (T.c_mid k)).mono (Q := fun v => T.K0 v ∨ Q.X k (c k) v) fun v h => .inl h
        rw [h]
        exact way_ne j fun e' => e (e'.trans h.symm)
      · have j := (T.mid_join (T.c_mid k) (T.c_mid i)).mono (Q := fun v => T.K0 v ∨ Q.X k (c k) v) fun v h => .inl h
        exact way_back j.symm (way_mono (T.inn h) fun v h => .inr h)
    exact unit_walk ⟨.inl (T.c_mid i), e⟩ (fun h => h.2 rfl) (way_not_mem w)

/-- A unit at the site of the arm `i` pays a win at the hub `k`. -/
theorem unit_win (ik : i ≠ k) : Can G (onSet (fun v => T.K0 v ∨ Q.X k (c k) v) ⊞ (Q.u k ⊞ single (c i) 1)) (single r 1) :=
  wider (Q.feed k (fun h => h.2 rfl) (T.unit_hub i k)) (fun v h => h.elim (fun h => h.1) fun h => h ▸ (T.hub_in k)) fun v => Nat.le_refl _

theorem link (beta : ∀ c', Q.Sep i c' → ∃ u, Q.X i c' u ∧ G.adj u Q.z) : Can G (onSet (Q.X i (c i)) ⊞ Q.u i) (single Q.z 1 ⊞ single (c i) 1) := by
  have own : ∀ x, Q.Own i x → Q.X i (c i) x := fun x o => (T.sep i).own T.all o
  have co := (T.sep i).kc.odd
  have zc : Q.z ≠ c i := fun e => Q.Oz (e ▸ co)
  refine (link_or_cut own (fun h => Q.Oz h.K.odd) (fun h => h.ne rfl) (fun h => Q.Or h.K.odd) zc Q.zr co.1).resolve_right ?_
  rintro ⟨R, q, RX, ⟨x, ox, hx⟩, Rq, hq, clo, full⟩
  have Rc : ¬ R (c i) := fun h => (RX _ h).ne rfl
  have Rz : ¬ R Q.z := fun h => Q.Oz (RX _ h).K.odd
  -- the walk from `x` to the site leaves `R` at `q`
  obtain ⟨y, ny, hy, w⟩ := way_rim (R := R) (T.out ox) hx Rc
  obtain ⟨u, ju, uy⟩ := way_to_join w ⟨own x ox, hx⟩
  have hy' : Q.X i (c i) y ∨ y = Q.z ∨ y = c i := hy.elim (fun h => .inr (.inr h)) .inl
  have all := full.resolve_right fun h => ny (h u y ju.last.2 uy hy')
  have yq := (clo u y ju.last.2 uy hy').resolve_left ny
  have inside : ∀ {t}, Join G (fun v => Q.K 0 v ∧ v ≠ q) (Q.a i) t ∨ Join G (fun v => Q.K 0 v ∧ v ≠ q) (Q.b i) t → (∀ v, R v → ∀ w, G.adj v w → w = c i → w = q) → R t := fun {t} h no => by
    have go : ∀ {s}, Q.Own i s → Join G (fun v => Q.K 0 v ∧ v ≠ q) s t → R t := fun {s} os js =>
      js.stay (X := R) (all s os) fun a b ha e hb => by
        have hb' : Q.X i (c i) b ∨ b = Q.z ∨ b = c i := by
          by_cases bc : b = c i
          · exact .inr (.inr bc)
          · exact .inl ((RX a ha).step e hb.1 bc)
        exact (clo a b ha e hb').resolve_right hb.2
    exact h.elim (go (Q.ownA i)) (go (Q.ownB i))
  by_cases qc : q = c i
  · obtain ⟨u, hu, uz⟩ := beta (c i) (T.sep i)
    have ru := inside (t := u) (by rw [qc]; exact hu) fun v _ w _ e => e.trans qc.symm
    exact (clo u Q.z ru uz (.inr (.inl rfl))).elim Rz fun e => zc (e.trans qc)
  · have qX : Q.X i (c i) q := by
      rcases hy with h | h
      · exact absurd (yq.symm.trans h) qc
      · exact yq ▸ h
    have noc : ∀ v, R v → ¬ G.adj v (c i) := fun v hv e => (clo v _ hv e (.inr (.inr rfl))).elim Rc fun h => qc h.symm
    have XR : ∀ v, Q.X i q v → R v := fun v h => inside h fun v hv w e h => (noc v hv (h ▸ e)).elim
    obtain ⟨u, hu, uz⟩ := beta q ⟨qX.K, fun e => Rq (e ▸ all _ (Q.ownA i)), fun e => Rq (e ▸ all _ (Q.ownB i)), fun l li u hu => (T.sep i).off l li u (RX u (XR u hu))⟩
    exact (clo u Q.z (XR u hu) uz (.inr (.inl rfl))).elim Rz fun e => Q.Oz (e ▸ qX.K.odd)

/-- **Two arms next to an open `z`: two wins.** -/
theorem two_beta (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (bi : ∀ c', Q.Sep i c' → ∃ u, Q.X i c' u ∧ G.adj u Q.z) (bj : ∃ u, Q.X j (c j) u ∧ G.adj u Q.z)
    (opn : Way G (fun v => Q.O v ∧ ¬ Q.K 0 v) r Q.z) : False := by
  obtain ⟨u, hu, uz⟩ := bj
  obtain ⟨x, ox, w⟩ := hu.go uz
  have p := par (fun v a b => T.apart ij.symm a b) (T.link bi) (way_send w fun h => Q.Oz h.K.odd)
  have q := par (S := fun v => T.K0 v ∨ Q.X k (c k) v) (T := fun v => Q.O v ∧ ¬ Q.K 0 v) (fun v a b => b.2 (a.elim (fun h => h.1) fun h => h.K))
    (T.unit_win ik) (way_send opn fun h => Q.Or h.1)
  have q' : Can G (onSet (fun v => (T.K0 v ∨ Q.X k (c k) v) ∨ (Q.O v ∧ ¬ Q.K 0 v)) ⊞ (Q.u k ⊞ ((single Q.z 1 ⊞ single (c i) 1) ⊞ single Q.z 1))) (single r 1 ⊞ single r 1) :=
    q.more fun v => by
      have : single Q.z 2 v = single Q.z 1 v + single Q.z 1 v := by simp only [single]; split <;> rfl
      simp only [addBoard, this]; omega
  have f := Seven.fuel p q' fun v a b => ?_
  · refine T.all.no (Q.finish ij ik jk (fun v h => ?_) (fun v => ?_) f)
    · rcases h with (h | h) | (h | h) | h
      · exact h.K.odd
      · exact h.K.odd
      · exact h.1.odd
      · exact h.K.odd
      · exact h.1
    · have := ox.le v; simp only [addBoard]; omega
  · rcases a with a | a <;> rcases b with (b | b) | b
    · exact b.2 i a
    · exact T.apart ik b a
    · exact b.2 a.K
    · exact b.2 j a
    · exact T.apart jk b a
    · exact b.2 a.K

end Trio
end Sext
end Seven
#print axioms Seven.Sext.Trio.link
#print axioms Seven.Sext.Trio.two_beta
