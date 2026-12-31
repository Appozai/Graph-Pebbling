import SevenQuintTwo

/-! # The cut with exits `h₁, h₃`

    `Quint.cut13`: a region with exits `h₁, h₃` that holds `e` and a pair of the first group gives two wins.
    `Quint.cut23`: the same for the second group. -/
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

/-- One own pair and two arrivals from disjoint sets at the hub. -/
theorem hub_mixed {S T : V → Prop} {U W : Board V} {a h d : V} (ah : G.adj a h) (hd : G.adj h d) (dr : G.adj d r)
    (sh : ¬ S h) (th : ¬ T h) (dis : ∀ v, S v → T v → False) (A : Can G (onSet S ⊞ U) (single h 1)) (B : Can G (onSet T ⊞ W) (single h 1)) :
    Can G (onSet (fun v => (S v ∨ T v) ∨ v = h) ⊞ (single a 2 ⊞ U ⊞ W)) (single r 1) := by
  have four : Can G (single h 4) (single r 1) := Can.deliver.2 (hub_four_delivers hd dr)
  have s := ((Can.move ah).add (Can.refl (G := G) (single h 1))).add (A.add B)
  refine ((s.more fun v => ?_).less fun v => ?_).trans four
  · have := dis v
    simp only [addBoard, onSet, single]
    by_cases e : v = h
    · subst e; simp [sh, th]; omega
    · by_cases t : T v <;> by_cases s' : S v <;> simp_all <;> omega
  · by_cases e : v = h <;> simp [addBoard, single, e]

/-- Three arrivals at a solid hub send two pebbles on: one to `r`, one to a second hub that wins. -/
theorem hub_star {T S K : V → Prop} {U : Board V} {a b c c' h h' d' : V} (ah : G.adj a h) (bh : G.adj b h)
    (th : ¬ T h) (arr : Can G (onSet T ⊞ U) (single h 1)) (lane : Way G S r h) (Sr : ¬ S r)
    (over : Way G K h' h) (Kh : ¬ K h') (ch : G.adj c h') (ch' : G.adj c' h') (hd : G.adj h' d') (dr : G.adj d' r)
    (d1 : ∀ v, T v → S v → False) (d2 : ∀ v, T v → K v → False) (d3 : ∀ v, S v → K v → False)
    (sh : ¬ S h) (kh : ¬ K h) (th' : ¬ T h') (sh' : ¬ S h') (hh : h ≠ h') :
    Can G (onSet (fun v => ((T v ∨ v = h) ∨ S v) ∨ (K v ∨ v = h')) ⊞ (single a 2 ⊞ single b 2 ⊞ U ⊞ single c 2 ⊞ single c' 2)) (single r 2) := by
  have A := way_send lane Sr
  have B := hub_three ch ch' hd dr Kh (way_send over Kh)
  have s := ((Can.move ah).add (Can.move bh)).add ((Can.refl (G := G) (single h 1)).add arr)
  have four : Can G (onSet (fun v => T v ∨ v = h) ⊞ (single a 2 ⊞ single b 2 ⊞ U)) (single h 4) := by
    refine (s.more fun v => ?_).less fun v => ?_
    · simp only [addBoard, onSet, single]
      by_cases e : v = h
      · subst e; simp [th]; omega
      · by_cases t : T v <;> simp [e, t] <;> omega
    · by_cases e : v = h <;> simp [addBoard, single, e]
  have R := four.add ((Can.refl (G := G) (onSet S)).add (Can.refl (G := G) (onSet (fun v => K v ∨ v = h') ⊞ (single c 2 ⊞ single c' 2))))
  refine ((R.more fun v => ?_).trans (((A.add B).more fun v => ?_))).less fun v => ?_
  · have := d1 v; have := d2 v; have := d3 v
    simp only [addBoard, onSet, single]
    by_cases e : v = h
    · subst e; simp [sh, kh, hh]; omega
    · by_cases e' : v = h'
      · subst e'; simp [e, th', sh', Kh]; omega
      · by_cases t : T v <;> by_cases s' : S v <;> by_cases k : K v <;> simp_all <;> omega
  · simp only [addBoard, single]; split <;> omega
  · simp only [addBoard, single]; split <;> omega

namespace Quint
variable {E : Board V} (Q : Quint G r E)

/-- One play that ends with two pebbles on `r`. -/
theorem play_one {S : V → Prop} {U : Board V} (h : Can G (onSet S ⊞ U) (single r 2)) (sO : ∀ v, S v → Q.O v) (le : ∀ v, U v ≤ Q.u v) :
    Delivers G E r 2 := by
  refine Can.deliver.1 (h.more fun v => ?_)
  have a := Q.holds v
  have b := le v
  have c : onSet S v ≤ onSet Q.O v := onSet_mono sO v
  simp only [addBoard]; omega

/-- A set of odd sites whose exits are doors: two pairs in it win inside it. -/
theorem closed_win {K : V → Prop} {x y : V} (KO : ∀ v, K v → Q.O v) (hx : K x) (hy : K y)
    (ex : ∀ a b, K a → G.adj a b → K b ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃) :
    Can G (onSet K ⊞ (single x 2 ⊞ single y 2)) (single r 1) := by
  classical
  have few : sites G (fun v => v = Q.d₁ ∨ v = Q.d₂ ∨ v = Q.d₃) ≤ 3 :=
    Nat.le_trans (sites_mono fun v h => by simpa using h) (sites_list (G := G) [Q.d₁, Q.d₂, Q.d₃])
  obtain ⟨d, hd, del⟩ := upN_region_deliver_two Q.up (S := K) (D := fun v => v = Q.d₁ ∨ v = Q.d₂ ∨ v = Q.d₃) (U := single x 1 ⊞ single y 1)
    (fun h => (KO _ h).1 rfl) (by
      rintro (e | e | e)
      · have q := Q.d₁r; rw [← e] at q; exact G.irrefl _ q
      · have q := Q.d₂r; rw [← e] at q; exact G.irrefl _ q
      · have q := Q.d₃r; rw [← e] at q; exact G.irrefl _ q)
    (fun v k h => by
      rcases h with e | e | e
      · exact (KO v k).2.1 e
      · exact (KO v k).2.2.1 e
      · exact (KO v k).2.2.2 e) ex
    (fun v h => by
      by_cases e : v = x
      · exact e ▸ hx
      · by_cases e' : v = y
        · exact e' ▸ hy
        · simp [addBoard, single, e, e'] at h)
    (by rw [mass_add, mass_single, mass_single]; omega)
  have dr : G.adj d r := by
    rcases hd with e | e | e <;> subst e
    · exact Q.d₁r
    · exact Q.d₂r
    · exact Q.d₃r
  refine ((Can.deliver.2 del).trans (Can.move dr)).more fun v => ?_
  simp only [addBoard, single]
  by_cases e : v = x
  · by_cases e' : v = y
    · simp only [if_pos e, if_pos e']; omega
    · simp only [if_pos e, if_neg e']; omega
  · by_cases e' : v = y
    · simp only [if_neg e, if_pos e']; omega
    · simp only [if_neg e, if_neg e']; omega

/-- **Two exits `h₁, h₃`.** -/
theorem cut13 {R : V → Prop} {x₁ : V} (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) (Rh₁ : ¬ R Q.h₁) (Rh₃ : ¬ R Q.h₃)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = Q.h₁ ∨ b = Q.h₃) (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁)
    (hx₁ : R x₁) (he : R Q.e) : Delivers G E r 2 := by
  classical
  obtain ⟨z, hz, S, lane, hS, tail⟩ := Q.gate he Rr Rd Rh₁ Rh₃ Q.Oh₁ Q.Oh₃ ex
  have RO : ∀ v, R v → Q.O v := fun v => Q.region_O Rr Rd
  have Sr : ¬ S r := fun s => (hS r s).1.1 rfl
  obtain ⟨t₁, j₁, th₁⟩ := cut_two_reach Q.conn he Rr Q.Oh₃.1 ex
  obtain ⟨t₃, j₃, th₃⟩ := cut_two_reach Q.conn hx₁ Rr Q.Oh₁.1 (fun a b h k l => (ex a b h k l).symm)
  -- the first win: the pairs of group one and `e` at `h₁`
  have W₁ := hub_three Q.a₁h₁ Q.b₁h₁ Q.hd₁ Q.d₁r Rh₁ (join_send j₁ th₁ Rh₁)
  have W₁O : ∀ v, (R v ∨ v = Q.h₁) → Q.O v := by
    rintro v (s | e)
    · exact RO v s
    · exact e ▸ Q.Oh₁
  -- group two lies outside
  have nh₂ : ¬ R Q.h₂ := fun h => by
    rcases ex _ _ h Q.hd₂ Rd.2.1 with e | e
    · exact Q.Oh₁.2.2.1 e.symm
    · exact Q.Oh₃.2.2.1 e.symm
  have out2 : ∀ x, 2 ≤ E x → G.adj x Q.h₂ → Q.O x ∧ ¬ R x ∧ x ≠ Q.h₁ ∧ x ≠ Q.h₃ := fun x two xh =>
    ⟨⟨fun e => by rw [e, Q.Er] at two; omega, fun e => by rw [e, Q.Ed₁] at two; omega, fun e => by rw [e, Q.Ed₂] at two; omega,
        fun e => by rw [e, Q.Ed₃] at two; omega⟩, fun h => by
      rcases ex _ _ h xh nh₂ with e | e
      · exact Q.h₁₂ e.symm
      · exact Q.h₂₃ e, fun e => by rw [e, Q.Eh₁] at two; omega, fun e => by rw [e, Q.Eh₃] at two; omega⟩
  have ca : 2 ≤ E Q.a₂ := by have := Q.pairs_le Q.a₂; simp only [single, if_true] at this; omega
  have cb : 2 ≤ E Q.b₂ := by have := Q.pairs_le Q.b₂; simp only [single, if_true] at this; omega
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ Q.O v ∧ ¬ R v ∧ v ≠ Q.h₁ ∧ v ≠ Q.h₃ := ⟨_, fun _ => Iff.rfl⟩
  have Pa := (hP _).2 (out2 _ ca Q.a₂h₂)
  have Pb := (hP _).2 (out2 _ cb Q.b₂h₂)
  have Ph := (hP _).2 ⟨Q.Oh₂, nh₂, Q.h₁₂.symm, Q.h₂₃⟩
  obtain ⟨K, hK⟩ : ∃ K : V → Prop, ∀ v, K v ↔ Join G P Q.a₂ v := ⟨_, fun _ => Iff.rfl⟩
  have KP : ∀ v, K v → P v := fun v h => ((hK v).1 h).last
  have KO : ∀ v, K v → Q.O v := fun v h => ((hP v).1 (KP v h)).1
  have KR : ∀ v, K v → ¬ R v := fun v h => ((hP v).1 (KP v h)).2.1
  have K1 : ¬ K Q.h₁ := fun h => ((hP _).1 (KP _ h)).2.2.1 rfl
  have K3 : ¬ K Q.h₃ := fun h => ((hP _).1 (KP _ h)).2.2.2 rfl
  have Ka : K Q.a₂ := (hK _).2 (.refl Pa)
  have Kh : K Q.h₂ := (hK _).2 ((Join.refl Pa).tail Q.a₂h₂ Ph)
  have Kb : K Q.b₂ := (hK _).2 (((hK _).1 Kh).tail (G.symm Q.b₂h₂) Pb)
  have Kj : ∀ v, K v → Join G K Q.a₂ v := fun v h => (((hK v).1 h).in_comp (.refl Pa)).mono fun x k => (hK x).2 k
  have Kext : ∀ v w, K v → G.adj v w → P w → K w := fun v w h a p => (hK w).2 (((hK v).1 h).tail a p)
  by_cases tr : ∃ t, K t ∧ G.adj t r
  · obtain ⟨t, kt, ar⟩ := tr
    refine Q.play W₁ (join_send (Kj t kt) ar fun h => (KO r h).1 rfl) W₁O KO ?_ fun v => ?_
    · rintro v (s | e) k
      · exact KR v k s
      · exact K1 (e ▸ k)
    · simp only [u, addBoard]; omega
  -- so the lane misses `K`
  have SK : ∀ v, S v → K v → False := fun v s k => by
    obtain ⟨t, j, ar⟩ := way_to_join (tail v s) s
    exact tr ⟨t, (hK t).2 (((hK v).1 k).trans (j.mono fun x sx => (hP x).2 (hS x sx))), ar⟩
  by_cases t3 : ∃ t, K t ∧ G.adj t Q.h₃
  · obtain ⟨t, kt, ah⟩ := t3
    have arr := join_send (Kj t kt) ah K3
    rcases hz with e | e <;> subst e
    · -- one pair of group one takes the lane, `e`, the other and `a₂` meet at `h₃`
      have go1 : ∀ y, G.adj y Q.h₁ → Can G (onSet (fun v => S v ∨ v = Q.h₁) ⊞ single y 2) (single r 1) := fun y yh =>
        way_send (.step yh (.inr rfl) (lane.mono fun _ => .inl)) (by rintro (s | e); exact Sr s; exact Q.Oh₁.1 e.symm)
      have B := hub_mixed Q.eh₃ Q.hd₃ Q.d₃r Rh₃ K3 (fun v a b => KR v b a) (join_send j₃ th₃ Rh₃) arr
      have fin : ∀ y, G.adj y Q.h₁ → (∀ v, single y 2 v + (single Q.e 2 ⊞ single x₁ 2 ⊞ single Q.a₂ 2) v ≤ Q.u v) → Delivers G E r 2 := fun y yh le => by
        refine Q.play (go1 y yh) B ?_ ?_ ?_ le
        · rintro v (s | e)
          · exact (hS v s).1
          · exact e ▸ Q.Oh₁
        · rintro v ((s | s) | e)
          · exact RO v s
          · exact KO v s
          · exact e ▸ Q.Oh₃
        · rintro v (s | e) ((s' | s') | e')
          · exact (hS v s).2.1 s'
          · exact SK v s s'
          · exact (hS v s).2.2.2 e'
          · exact Rh₁ (e ▸ s')
          · exact K1 (e ▸ s')
          · exact Q.h₁₃ (e.symm.trans e')
      rcases g₁ with e | e <;> subst e
      · exact fin _ Q.b₁h₁ fun v => by simp only [u, addBoard]; omega
      · exact fin _ Q.a₁h₁ fun v => by simp only [u, addBoard]; omega
    · -- `a₂` crosses `h₃` and takes the lane
      obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ v, T v ↔ (K v ∨ v = Q.h₃) ∨ S v := ⟨_, fun _ => Iff.rfl⟩
      have one : Can G (onSet T ⊞ single Q.a₂ 2) (single r 1) := by
        have wl : Way G T r Q.h₃ := lane.mono fun v s => (hT v).2 (.inr s)
        obtain ⟨t', j', a'⟩ := way_to_join wl ((hT _).2 (.inl (.inr rfl)))
        exact join_send ((((Kj t kt).mono fun v k => (hT v).2 (.inl (.inl k))).tail ah ((hT _).2 (.inl (.inr rfl)))).trans j') a' (fun h => by
          rcases (hT r).1 h with (k | e) | s
          · exact (KO r k).1 rfl
          · exact Q.Oh₃.1 e.symm
          · exact Sr s)
      refine Q.play W₁ one W₁O ?_ ?_ fun v => ?_
      · intro v h
        rcases (hT v).1 h with (k | e) | s
        · exact KO v k
        · exact e ▸ Q.Oh₃
        · exact (hS v s).1
      · rintro v (s | e) h <;> rcases (hT v).1 h with (k | e') | s'
        · exact KR v k s
        · exact Rh₃ (e' ▸ s)
        · exact (hS v s').2.1 s
        · exact K1 (e ▸ k)
        · exact Q.h₁₃ (e.symm.trans e')
        · exact (hS v s').2.2.1 e
      · simp only [u, addBoard]; omega
  by_cases t1 : ∃ t, K t ∧ G.adj t Q.h₁
  · obtain ⟨t, kt, ah⟩ := t1
    rcases hz with e | e <;> subst e
    · -- three arrivals at `h₁`: one goes to `r`, one to `h₂`
      have over : ∃ K' : V → Prop, (∀ v, K' v → K v ∧ v ≠ Q.h₂) ∧ Way G K' Q.h₂ Q.h₁ := by
        have w : Way G K Q.h₂ Q.h₁ := by
          have j := (Kj t kt).symm.trans (Kj _ Kh)
          have : ∀ {a}, Join G K t a → G.adj t Q.h₁ → a ≠ t → Way G K a Q.h₁ := fun {a} j ah => by
            induction j with
            | refl _ => exact fun n => absurd rfl n
            | @tail v w j vw kw ih =>
              intro n
              by_cases vt : v = t
              · exact .step (G.symm ah) kt (.edge (vt ▸ vw))
              · exact (ih vt).snoc j.last vw
          by_cases e : Q.h₂ = t
          · exact .edge (G.symm (e ▸ ah))
          · exact this j ah e
        exact ⟨_, fun v h => h, (way_hit Q.h₂ w).elim id fun h => h.2⟩
      obtain ⟨K', hK', over⟩ := over
      have star := hub_star Q.a₁h₁ Q.b₁h₁ Rh₁ (join_send j₁ th₁ Rh₁) lane Sr over (fun h => (hK' _ h).2 rfl) Q.a₂h₂ Q.b₂h₂ Q.hd₂ Q.d₂r
        (fun v a b => (hS v b).2.1 a) (fun v a b => KR v (hK' v b).1 a) (fun v a b => SK v a (hK' v b).1) (fun s => (hS _ s).2.2.1 rfl)
        (fun h => K1 (hK' _ h).1) nh₂ (fun s => SK _ s Kh) Q.h₁₂
      refine Q.play_one star ?_ fun v => ?_
      · rintro v (((s | e) | s) | (s | e))
        · exact RO v s
        · exact e ▸ Q.Oh₁
        · exact (hS v s).1
        · exact KO v (hK' v s).1
        · exact e ▸ Q.Oh₂
      · simp only [u, addBoard]; omega
    · -- `e` takes the lane from `h₃`, `a₂` helps at `h₁`
      have A := way_send (S := fun v => S v ∨ v = Q.h₃) (.step Q.eh₃ (.inr rfl) (lane.mono fun _ => .inl)) (by rintro (s | e); exact Sr s; exact Q.Oh₃.1 e.symm)
      have B := hub_three Q.a₁h₁ Q.b₁h₁ Q.hd₁ Q.d₁r K1 (join_send (Kj t kt) ah K1)
      refine Q.play A B ?_ ?_ ?_ fun v => ?_
      · rintro v (s | e)
        · exact (hS v s).1
        · exact e ▸ Q.Oh₃
      · rintro v (s | e)
        · exact KO v s
        · exact e ▸ Q.Oh₁
      · rintro v (s | e) (s' | e')
        · exact SK v s s'
        · exact (hS v s).2.2.1 e'
        · exact K3 (e ▸ s')
        · exact Q.h₁₃ (e'.symm.trans e)
      · simp only [u, addBoard]; omega
  -- `K` has only doors as exits: group two wins inside it
  have inside := Q.closed_win KO Ka Kb fun a b ka ab => by
    by_cases k : K b
    · exact .inl k
    · refine .inr (Classical.byContradiction fun no => ?_)
      have br : b ≠ r := fun e => tr ⟨a, ka, e ▸ ab⟩
      have b1 : b ≠ Q.h₁ := fun e => t1 ⟨a, ka, e ▸ ab⟩
      have b3 : b ≠ Q.h₃ := fun e => t3 ⟨a, ka, e ▸ ab⟩
      have bO : Q.O b := ⟨br, fun e => no (.inl e), fun e => no (.inr (.inl e)), fun e => no (.inr (.inr e))⟩
      by_cases Rb : R b
      · rcases ex b a Rb (G.symm ab) (KR a ka) with e | e
        · exact K1 (e ▸ ka)
        · exact K3 (e ▸ ka)
      · exact k (Kext a b ka ab ((hP b).2 ⟨bO, Rb, b1, b3⟩))
  refine Q.play W₁ inside W₁O KO ?_ fun v => ?_
  · rintro v (s | e) k
    · exact KR v k s
    · exact K1 (e ▸ k)
  · simp only [u, addBoard]; omega

/-- **Two exits `h₂, h₃`.** -/
theorem cut23 {R : V → Prop} {x₂ : V} (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) (Rh₂ : ¬ R Q.h₂) (Rh₃ : ¬ R Q.h₃)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = Q.h₂ ∨ b = Q.h₃) (g₂ : x₂ = Q.a₂ ∨ x₂ = Q.b₂)
    (hx₂ : R x₂) (he : R Q.e) : Delivers G E r 2 :=
  Q.swap.cut13 Rr ⟨Rd.2.1, Rd.1, Rd.2.2⟩ Rh₂ Rh₃ ex g₂ hx₂ he

end Quint
end Seven
#print axioms Seven.Quint.cut13
#print axioms Seven.Quint.cut23
