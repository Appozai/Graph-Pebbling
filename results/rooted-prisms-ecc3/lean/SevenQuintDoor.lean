import SevenQuintThree

/-! # The cut at one door and the other hub

    `hub_unit_into`: a hub that got one pebble and a unit in `B` bring two pebbles to `d`, or one site of `B` cuts them off.
    `Quint.cutA2`: a region holding both full groups and `h₁`, with exits `d₁` and `h₂` and with `e` outside, wins twice. -/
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

/-- Two units that arrive at one door by disjoint sets win. -/
theorem door_two {S T : V → Prop} {x y d : V} (dr : G.adj d r) (w₁ : Can G (onSet S ⊞ single x 2) (single d 1))
    (w₂ : Can G (onSet T ⊞ single y 2) (single d 1)) (dis : ∀ v, S v → T v → False) :
    Can G (onSet (fun v => S v ∨ T v) ⊞ (single x 2 ⊞ single y 2)) (single r 1) := by
  refine (LeafFiveProof.can_join_door dr w₁ w₂).more fun v => ?_
  have := dis v
  simp only [addBoard, onSet]
  by_cases s : S v <;> by_cases t : T v <;> simp_all <;> omega

open Classical in
/-- `h` has two pebbles and is not in `B`; `e` in `B` has a pair. Two pebbles reach `d`, or one site of `B` is a cut. -/
theorem hub_unit_into {B : V → Prop} {h e d : V} (nd : ¬ B d) (nh : ¬ B h) (hd : h ≠ d) (eB : B e) :
    Can G (onSet B ⊞ (single h 2 ⊞ single e 2)) (single d 2) ∨
    ∃ X : V → Prop, (∀ u w, X u → G.adj u w → w ≠ d) ∧
      ((X h ∧ X e ∧ ∀ s w, (¬ X s ∧ B s ∧ ∃ u, X u ∧ G.adj u s) → (¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w) → w = s) ∨
       ((X h ∨ X e) ∧ ∀ w, ¬ (¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w))) := by
  have he : h ≠ e := fun k => nh (k ▸ eB)
  have ed : e ≠ d := fun k => nd (k ▸ eB)
  let sup : V → Nat := single h 1 ⊞ single e 1
  rcases vertex_menger_supply (G := G) sup B (fun v => v = d) 2 (by
      rintro v rfl; simp [sup, addBoard, single, hd.symm, ed.symm]) with ⟨m, adj, stop, hit, bal⟩ | ⟨X, _, no, few⟩
  · left
    have hB : ∀ v, ¬ v = d → (if B v then 1 else 0) + 2 * sup v ≤ (onSet B ⊞ (single h 2 ⊞ single e 2)) v := fun v _ => by
      simp only [sup, addBoard, onSet, single]
      by_cases a : v = h <;> by_cases b : v = e <;> by_cases c : B v <;> simp [a, b, c, he, he.symm] <;> omega
    refine (can_of_menger_cap (Sink := fun v => v = d) adj stop bal hB).less fun v => ?_
    have t := total_ite_eq G.nodup (G.complete d) (into G m d)
    have t' : total G.verts (fun v => if v = d then into G m v else 0) = into G m d := by
      rw [← t]; exact total_congr fun v _ => by by_cases k : v = d <;> simp [k]
    have hit' : into G m d = 2 := by rw [← t']; exact (total_congr fun v _ => by congr).trans hit
    by_cases k : v = d
    · subst k; simp only [single, if_true]; omega
    · simp [single, k]
  · right
    refine ⟨X, no, ?_⟩
    have b : sites G (fun w => ¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w) = card G (fun w => ¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w) := by
      unfold sites card; exact total_congr fun v _ => by congr
    have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
    have a : (if X h then 0 else 1) + (if X e then 0 else 1) ≤ total G.verts (fun v => if ¬ X v then sup v else 0) := by
      rw [← t h (if X h then 0 else 1), ← t e (if X e then 0 else 1), ← total_add]
      refine total_le_total fun v _ => ?_
      by_cases k : v = h
      · subst k; by_cases x : X v <;> simp [x, he, sup, addBoard, single]
      · by_cases k' : v = e
        · subst k'; by_cases x : X v <;> simp [x, k, sup, addBoard, single]
        · simp [k, k']
    rw [← b] at few
    by_cases xh : X h <;> by_cases xe : X e
    · refine .inl ⟨xh, xe, fun s w hs hw => sites_only (G := G) (p := fun w => ¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w) (by omega) hs hw⟩
    · refine .inr ⟨.inl xh, fun w hw => ?_⟩
      have := sites_drop (G := G) (p := fun w => ¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w) hw
      simp only [if_pos xh, if_neg xe] at a; omega
    · refine .inr ⟨.inr xe, fun w hw => ?_⟩
      have := sites_drop (G := G) (p := fun w => ¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w) hw
      simp only [if_neg xh, if_pos xe] at a; omega
    · simp only [if_neg xh, if_neg xe] at a; omega

namespace Quint
variable {E : Board V} (Q : Quint G r E)

theorem unit_O {x : V} (h : 2 ≤ E x) : Q.O x ∧ ¬ Q.Hub x := by
  refine ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩, ?_⟩
  · rw [e, Q.Er] at h; omega
  · rw [e, Q.Ed₁] at h; omega
  · rw [e, Q.Ed₂] at h; omega
  · rw [e, Q.Ed₃] at h; omega
  · rintro (e | e | e)
    · rw [e, Q.Eh₁] at h; omega
    · rw [e, Q.Eh₂] at h; omega
    · rw [e, Q.Eh₃] at h; omega

theorem Ee : 2 ≤ E Q.e := by have := Q.pairs_le Q.e; simp only [single, if_true] at this; omega
theorem Ea₁ : 2 ≤ E Q.a₁ := by have := Q.pairs_le Q.a₁; simp only [single, if_true] at this; omega
theorem Eb₁ : 2 ≤ E Q.b₁ := by have := Q.pairs_le Q.b₁; simp only [single, if_true] at this; omega
theorem Ea₂ : 2 ≤ E Q.a₂ := by have := Q.pairs_le Q.a₂; simp only [single, if_true] at this; omega
theorem Eb₂ : 2 ≤ E Q.b₂ := by have := Q.pairs_le Q.b₂; simp only [single, if_true] at this; omega

/-- **One door and the other hub**, `e` outside. -/
theorem cutA2 {R : V → Prop} (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) (Rh₁ : R Q.h₁) (Rh₂ : ¬ R Q.h₂) (Re : ¬ R Q.e)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = Q.d₁ ∨ b = Q.h₂)
    (ha₁ : R Q.a₁) (hb₁ : R Q.b₁) (ha₂ : R Q.a₂) : Delivers G E r 2 := by
  classical
  have RO : ∀ v, R v → Q.O v := fun v => Q.region_O Rr Rd
  obtain ⟨A, hA⟩ : ∃ A : V → Prop, ∀ v, A v ↔ Q.O v ∧ ¬ R v ∧ v ≠ Q.h₂ := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : V → Prop, ∀ v, R₁ v ↔ R v ∧ v ≠ Q.h₁ := ⟨_, fun _ => Iff.rfl⟩
  have Rh₃ : ¬ R Q.h₃ := fun h => by
    rcases ex _ _ h Q.hd₃ Rd.2.2 with e | e
    · exact Q.d₁₃ e.symm
    · exact Q.Oh₂.2.2.2 e.symm
  have oe := Q.unit_O Q.Ee
  have Ae : A Q.e := (hA _).2 ⟨oe.1, Re, fun e => oe.2 (.inr (.inl e))⟩
  have Ah₃ : A Q.h₃ := (hA _).2 ⟨Q.Oh₃, Rh₃, Q.h₂₃.symm⟩
  have a₁R : R₁ Q.a₁ := (hR₁ _).2 ⟨ha₁, fun e => (Q.unit_O Q.Ea₁).2 (.inl e)⟩
  have b₁R : R₁ Q.b₁ := (hR₁ _).2 ⟨hb₁, fun e => (Q.unit_O Q.Eb₁).2 (.inl e)⟩
  have a₂R : R₁ Q.a₂ := (hR₁ _).2 ⟨ha₂, fun e => (Q.unit_O Q.Ea₂).2 (.inl e)⟩
  have nR₁ : ¬ R₁ Q.h₁ := fun h => ((hR₁ _).1 h).2 rfl
  have nR₂ : ¬ R₁ Q.h₂ := fun h => Rh₂ ((hR₁ _).1 h).1
  have nRd : ¬ R₁ Q.d₁ := fun h => Rd.1 ((hR₁ _).1 h).1
  -- exits of a part of `R` without `h₁`
  have part : ∀ x a b, Join G R₁ x a → G.adj a b → ¬ Join G R₁ x b → b = Q.h₁ ∨ b = Q.d₁ ∨ b = Q.h₂ := fun x a b j ab n => by
    by_cases rb : R b
    · exact .inl (Classical.byContradiction fun k => n (j.tail ab ((hR₁ b).2 ⟨rb, k⟩)))
    · exact .inr (ex a b ((hR₁ a).1 j.last).1 ab rb)
  have step₁ : Can G (onSet (fun v => v = Q.h₁) ⊞ single Q.a₁ 2) (single Q.d₁ 1) :=
    way_send (.step Q.a₁h₁ rfl (.edge Q.hd₁)) fun e => Q.Oh₁.2.1 e.symm
  have step₂ : Can G (onSet (fun v => v = Q.h₂) ⊞ single Q.b₂ 2) (single Q.d₂ 1) :=
    way_send (.step Q.b₂h₂ rfl (.edge Q.hd₂)) fun e => Q.Oh₂.2.2.1 e.symm
  -- a pair of group two without `h₁` reaches `d₁`
  have miss : ¬ To G R₁ Q.a₂ Q.h₁ → ∃ t, Join G (Join G R₁ Q.a₂) Q.a₂ t ∧ G.adj t Q.d₁ := fun no =>
    cut_two_reach (r := r) Q.conn (.refl a₂R) (fun h => Rr ((hR₁ _).1 h.last).1) Q.Oh₂.1 fun a b j ab n => by
      rcases part _ a b j ab n with e | e
      · exact absurd ⟨a, j, e ▸ ab⟩ no
      · exact e
  -- a win inside `R` that spares `b₂`
  have inner : Can G (onSet R ⊞ (single Q.a₁ 2 ⊞ single Q.b₁ 2 ⊞ single Q.a₂ 2)) (single r 1) := by
    by_cases p : To G R₁ Q.a₂ Q.h₁
    · obtain ⟨t, j, th⟩ := p
      refine (hub_three Q.a₁h₁ Q.b₁h₁ Q.hd₁ Q.d₁r nR₁ (join_send j th nR₁)).more fun v => ?_
      have : onSet (fun v => R₁ v ∨ v = Q.h₁) v ≤ onSet R v := onSet_mono (fun v h => h.elim (fun h => ((hR₁ v).1 h).1) fun e => e ▸ Rh₁) v
      simp only [addBoard]; omega
    · obtain ⟨t, j, td⟩ := miss p
      refine (door_two Q.d₁r step₁ (join_send j td fun h => nRd h.last) fun v e h => nR₁ (e ▸ h.last)).more fun v => ?_
      have : onSet (fun v => v = Q.h₁ ∨ Join G R₁ Q.a₂ v) v ≤ onSet R v :=
        onSet_mono (fun v h => h.elim (fun e => e ▸ Rh₁) fun h => ((hR₁ v).1 h.last).1) v
      simp only [addBoard]; omega
  -- a win outside `R` with `b₂` and `e` is enough
  have fin : Can G (onSet (fun v => A v ∨ v = Q.h₂) ⊞ (single Q.b₂ 2 ⊞ single Q.e 2)) (single r 1) → Delivers G E r 2 := fun ow =>
    Q.play inner ow RO (fun v h => h.elim (fun h => ((hA v).1 h).1) fun e => e ▸ Q.Oh₂)
      (fun v h k => k.elim (fun k => ((hA v).1 k).2.1 h) fun e => Rh₂ (e ▸ h)) fun v => by simp only [u, addBoard]; omega
  have nAr : ¬ A r := fun h => ((hA _).1 h).1.1 rfl
  by_cases l₂ : Way G A r Q.h₂
  · refine fin ((way_send (S := fun v => A v ∨ v = Q.h₂) (.step Q.b₂h₂ (.inr rfl) (l₂.mono fun _ => .inl)) (by
      rintro (h | e); exact nAr h; exact Q.Oh₂.1 e.symm)).more fun v => by simp only [addBoard]; omega)
  by_cases l₃ : Way G A r Q.e
  · refine fin ((way_send l₃ nAr).more fun v => ?_)
    have : onSet A v ≤ onSet (fun v => A v ∨ v = Q.h₂) v := onSet_mono (fun _ => .inl) v
    simp only [addBoard]; omega
  by_cases c₂ : Way G A Q.d₂ Q.e
  · refine fin ((door_two Q.d₂r step₂ (way_send c₂ fun h => ((hA _).1 h).1.2.2.1 rfl) fun v e h => ((hA v).1 h).2.2 e).more fun v => ?_)
    have : onSet (fun v => v = Q.h₂ ∨ A v) v ≤ onSet (fun v => A v ∨ v = Q.h₂) v := onSet_mono (fun _ h => h.symm) v
    simp only [addBoard]; omega
  have nAd : ¬ A Q.d₁ := fun h => ((hA _).1 h).1.2.1 rfl
  by_cases c₁ : Way G A Q.d₁ Q.e
  · -- `e` comes to `d₁`
    have sendE := way_send c₁ nAd
    have AR : ∀ v, A v → R v → False := fun v h k => ((hA v).1 h).2.1 k
    have AO : ∀ v, A v → Q.O v := fun v h => ((hA v).1 h).1
    by_cases p₁ : To G R₁ Q.b₁ Q.h₂
    · obtain ⟨t, j, th⟩ := p₁
      refine Q.play (door_two Q.d₁r step₁ sendE fun v e h => AR v h (e ▸ Rh₁))
        (hub_three Q.a₂h₂ Q.b₂h₂ Q.hd₂ Q.d₂r nR₂ (join_send j th nR₂)) ?_ ?_ ?_ fun v => by simp only [u, addBoard]; omega
      · exact fun v h => h.elim (fun e => e ▸ Q.Oh₁) (AO v)
      · exact fun v h => h.elim (fun h => RO v ((hR₁ v).1 h).1) fun e => e ▸ Q.Oh₂
      · rintro v (e | h) (k | k)
        · exact nR₁ (e ▸ k)
        · exact Q.h₁₂ (e.symm.trans k)
        · exact AR v h ((hR₁ v).1 k).1
        · exact ((hA v).1 h).2.2 k
    · obtain ⟨t, j, td⟩ := cut_two_reach (u := Q.d₁) (v := Q.h₁) (r := r) Q.conn (Join.refl (G := G) b₁R) (fun h => Rr ((hR₁ _).1 h.last).1) Q.Oh₁.1
        fun a b j ab n => by
          rcases part _ a b j ab n with e | e | e
          · exact .inr e
          · exact .inl e
          · exact absurd ⟨a, j, e ▸ ab⟩ p₁
      have sendB := join_send j td fun h => nRd h.last
      have apart : ∀ v, Join G R₁ Q.b₁ v → Join G R₁ Q.a₂ v → False := fun v h k => p₁ ⟨_, h.trans k.symm, Q.a₂h₂⟩
      have inR : ∀ x v, Join G R₁ x v → R v := fun x v h => ((hR₁ v).1 h.last).1
      by_cases p₂ : To G R₁ Q.a₂ Q.h₁
      · obtain ⟨t₂, j₂, th₂⟩ := p₂
        have w : Way G (Join G R₁ Q.a₂) Q.h₂ t₂ := join_way (j₂.in_comp (.refl a₂R)).symm Q.a₂h₂
        have w' : Way G (fun v => Join G R₁ Q.a₂ v ∨ v = Q.h₁) Q.h₂ Q.a₁ :=
          .step Q.a₁h₁ (.inr rfl) (.step (G.symm th₂) (.inl j₂) (w.mono fun _ => .inl))
        have nT : ¬ (Join G R₁ Q.a₂ Q.h₂ ∨ Q.h₂ = Q.h₁) := fun h => h.elim (fun h => nR₂ h.last) fun e => Q.h₁₂ e.symm
        refine Q.play (door_two Q.d₁r sendB sendE fun v h k => AR v k (inR _ v h))
          (hub_three (T := fun v => Join G R₁ Q.a₂ v ∨ v = Q.h₁) Q.a₂h₂ Q.b₂h₂ Q.hd₂ Q.d₂r nT (way_send w' nT)) ?_ ?_ ?_ fun v => by simp only [u, addBoard]; omega
        · exact fun v h => h.elim (fun h => RO v (inR _ v h)) (AO v)
        · rintro v ((h | e) | e)
          · exact RO v (inR _ v h)
          · exact e ▸ Q.Oh₁
          · exact e ▸ Q.Oh₂
        · rintro v (h | h) ((k | k) | k)
          · exact apart v h k
          · exact nR₁ (k ▸ h.last)
          · exact nR₂ (k ▸ h.last)
          · exact AR v h (inR _ v k)
          · exact AR v h (k ▸ Rh₁)
          · exact ((hA v).1 h).2.2 k
      · obtain ⟨t₂, j₂, td₂⟩ := miss p₂
        have sendA := join_send j₂ td₂ fun h => nRd h.last
        refine Q.play (door_two Q.d₁r sendA sendE fun v h k => AR v k (inR _ v h))
          (door_two Q.d₁r step₁ sendB fun v e h => nR₁ (e ▸ h.last)) ?_ ?_ ?_ fun v => by simp only [u, addBoard]; omega
        · exact fun v h => h.elim (fun h => RO v (inR _ v h)) (AO v)
        · exact fun v h => h.elim (fun e => e ▸ Q.Oh₁) fun h => RO v (inR _ v h)
        · rintro v (h | h) (k | k)
          · exact nR₁ (k ▸ h.last)
          · exact apart v k h
          · exact AR v h (k ▸ Rh₁)
          · exact AR v h (inR _ v k)
  -- `e` lives in a part `B` with exits `h₂` and `d₃`
  obtain ⟨B, hB⟩ : ∃ B : V → Prop, ∀ v, B v ↔ Join G A Q.e v := ⟨_, fun _ => Iff.rfl⟩
  have eB : B Q.e := (hB _).2 (.refl Ae)
  have h₃B : B Q.h₃ := (hB _).2 ((Join.refl Ae).tail Q.eh₃ Ah₃)
  have BA : ∀ v, B v → A v := fun v h => ((hB v).1 h).last
  have exB : ∀ a b, B a → G.adj a b → ¬ B b → b = Q.h₂ ∨ b = Q.d₃ := fun a b ha ab nb => by
    have j := (hB a).1 ha
    have nab : ¬ A b := fun h => nb ((hB b).2 (j.tail ab h))
    refine Classical.byContradiction fun no => nab ((hA b).2 ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => no (.inr e)⟩, fun rb => ?_, fun e => no (.inl e)⟩)
    · exact l₃ (join_way j (e ▸ ab))
    · exact c₁ (join_way j (e ▸ ab))
    · exact c₂ (join_way j (e ▸ ab))
    · have k := (hA a).1 (BA a ha)
      rcases ex b a rb (G.symm ab) k.2.1 with e | e
      · exact k.1.2.1 e
      · exact k.2.2 e
  have nBr : ¬ B r := fun h => nAr (BA _ h)
  have nBh : ¬ B Q.h₂ := fun h => ((hA _).1 (BA _ h)).2.2 rfl
  have nBd : ¬ B Q.d₃ := fun h => ((hA _).1 (BA _ h)).1.2.2.2 rfl
  have d₃r' : Q.d₃ ≠ r := fun e => by have q := Q.d₃r; rw [e] at q; exact G.irrefl _ q
  rcases hub_unit_into (G := G) nBd nBh Q.Oh₂.2.2.2 eB with del | ⟨X, no, alt⟩
  · refine fin ?_
    have s := ((Can.move (G := G) Q.b₂h₂).add (Can.refl (G := G) (onSet (fun v => A v ∨ v = Q.h₂) ⊞ single Q.e 2)))
    refine ((s.more fun v => ?_).less fun v => ?_).trans (del.trans (Can.move Q.d₃r))
    · simp only [addBoard]; omega
    · have := BA v
      simp only [addBoard, onSet, single]
      by_cases e : v = Q.h₂
      · subst e; simp [nBh]; omega
      · by_cases b : B v
        · simp [e, b, this b]
        · simp [e, b]
  · exfalso
    have spread : (∀ w, ¬ (¬ X w ∧ B w ∧ ∃ u, X u ∧ G.adj u w)) → ∀ x, B x → X x → False := fun shut x bx xx => by
      have all : ∀ v, Join G A x v → X v := fun v j => by
        induction j with
        | refl _ => exact xx
        | @tail a b j ab hb ih =>
          exact Classical.byContradiction fun nx => shut b ⟨nx, (hB b).2 ((((hB x).1 bx).trans j).tail ab hb), a, ih, ab⟩
      exact no _ _ (all _ (((hB x).1 bx).symm.trans ((hB _).1 h₃B))) Q.hd₃ rfl
    rcases alt with ⟨xh, xe, one⟩ | ⟨xh | xe, shut⟩
    · by_cases sh : ∃ s, ¬ X s ∧ B s ∧ ∃ u, X u ∧ G.adj u s
      · obtain ⟨s, hs⟩ := sh
        have sA := (hA s).1 (BA s hs.2.1)
        obtain ⟨z, hz, S, lane, hS, _⟩ := Q.gate (R := fun v => B v ∧ X v) (x := Q.e) (h := Q.h₂) (k := s) ⟨eB, xe⟩ (fun h => nBr h.1)
          ⟨fun h => nAd (BA _ h.1), fun h => ((hA _).1 (BA _ h.1)).1.2.2.1 rfl, fun h => nBd h.1⟩ (fun h => nBh h.1) (fun h => hs.1 h.2)
          Q.Oh₂ sA.1 (fun a b ha ab nb => by
            by_cases bb : B b
            · exact .inr (one s b hs ⟨fun x => nb ⟨bb, x⟩, bb, a, ha.2, ab⟩)
            · rcases exB a b ha.1 ab bb with e | e
              · exact .inl e
              · exact absurd e (no a b ha.2 ab))
        have tail : ∀ {a}, Way G S r a → ¬ R a ∧ Way G A r a := fun {a} w => by
          induction w with
          | @edge a e =>
            exact ⟨fun h => (ex a r h e Rr).elim (fun e => by have q := Q.d₁r; rw [← e] at q; exact G.irrefl _ q) fun e => Q.Oh₂.1 e.symm, .edge e⟩
          | @step a c e sc _ ih =>
            refine ⟨fun h => ?_, .step e ((hA c).2 ⟨(hS c sc).1, ih.1, (hS c sc).2.2.1⟩) ih.2⟩
            rcases ex a c h e ih.1 with k | k
            · exact (hS c sc).1.2.1 k
            · exact (hS c sc).2.2.1 k
        have lane' := (tail lane).2
        rcases hz with e | e <;> subst e
        · exact l₂ lane'
        · obtain ⟨t, j, tr⟩ := way_to_join lane' (BA _ hs.2.1)
          exact l₃ (join_way (((hB _).1 hs.2.1).trans j) tr)
      · exact spread (fun w hw => sh ⟨w, hw⟩) _ eB xe
    · obtain ⟨t, j, th⟩ := cut_two_reach (r := r) (u := Q.h₂) (v := Q.d₃) Q.conn eB nBr d₃r' exB
      exact spread shut t j.last (Classical.byContradiction fun nx => shut t ⟨nx, j.last, _, xh, G.symm th⟩)
    · exact spread shut _ eB xe

/-- The mirror image: exits `d₂` and `h₁`. -/
theorem cutA2' {R : V → Prop} (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) (Rh₂ : R Q.h₂) (Rh₁ : ¬ R Q.h₁) (Re : ¬ R Q.e)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = Q.d₂ ∨ b = Q.h₁)
    (ha₂ : R Q.a₂) (hb₂ : R Q.b₂) (ha₁ : R Q.a₁) : Delivers G E r 2 :=
  Q.swap.cutA2 Rr ⟨Rd.2.1, Rd.1, Rd.2.2⟩ Rh₂ Rh₁ Re ex ha₂ hb₂ ha₁

end Quint
end Seven
#print axioms Seven.Quint.cutA2
#print axioms Seven.Quint.cutA2'
