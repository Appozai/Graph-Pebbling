import SevenQuintTriple

/-! # The doors `d₂, d₃` are reached only past their hubs

    `Quint.Shut.close_three`: a set with one unit of each full group and `e`, no contact with `d₁`, odd exits among the hubs: two wins.
    `Quint.Shut.free_core`: `Z` holds `a₁, b₁, e, h₃` behind `h₁` and one more site `s`: two wins.
    `Quint.Shut.free_door`: all units and `h₁` lie behind `h₂` for `d₂` and behind `h₃` for `d₃`: two wins. -/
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

/-- One more pebble on an odd site of `S` goes along `S`. -/
theorem own_send {S : V → Prop} {c t b : V} (j : Join G S c t) (tb : G.adj t b) (nb : ¬ S b) (hc : S c) :
    Can G (onSet S ⊞ single c 1) (single b 1) := by
  have w : Way G (fun v => S v ∧ ¬ v = c) b c := by
    rcases way_last_in (H := fun v => v = c) (join_way j tb) with h | ⟨f, e, _, h⟩
    · exact h
    · subst e; exact h
  refine (way_send w fun h => nb h.1).more fun v => ?_
  simp only [addBoard, onSet, single]
  by_cases e : v = c
  · subst e; simp [hc]
  · by_cases h : S v <;> simp [h, e]

namespace Quint
variable {E : Board V} {Q : Quint G r E}

theorem Shut.bare_ex {K A A' X : V → Prop} (C : Q.Shut K) (B₂ : Q.Behind K A Q.h₂ Q.d₂) (B₃ : Q.Behind K A' Q.h₃ Q.d₃)
    (XA : ∀ v, X v → A v) (X₁ : ∀ u, X u → ¬ G.adj u Q.d₁) : Q.Bare K fun v => X v ∧ A' v :=
  ⟨fun v h => B₂.sub v (XA v h.1), fun a b h ab => by
    rcases C.ex a b (B₂.sub a (XA a h.1)) ab with k | k | k | k
    · exact C.sub b k
    · exact absurd (k ▸ ab) (X₁ a h.1)
    · exact absurd (k ▸ ab) (B₂.nd a (XA a h.1))
    · exact absurd (k ▸ ab) (B₃.nd a h.2)⟩

theorem Shut.close_three {K A A' X : V → Prop} (C : Q.Shut K) (B₂ : Q.Behind K A Q.h₂ Q.d₂) (B₃ : Q.Behind K A' Q.h₃ Q.d₃)
    (XA : ∀ v, X v → A v) (X₁ : ∀ u, X u → ¬ G.adj u Q.d₁) {x₁ x₂ : V} (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (g₂ : x₂ = Q.a₂ ∨ x₂ = Q.b₂)
    (h₁ : X x₁ ∧ A' x₁) (h₂ : X x₂ ∧ A' x₂) (he : X Q.e ∧ A' Q.e)
    (ex : ∀ a b, X a → G.adj a b → Q.O b → X b ∨ b = Q.h₁ ∨ b = Q.h₂) : Delivers G E r 2 := by
  have few : sites G (Q.ORim fun v => X v ∧ A' v) ≤ 3 := rim_three (p := Q.h₁) (q := Q.h₂) (t := Q.h₃) fun v ⟨o, n, u, hu, uv⟩ => by
    rcases ex u v hu.1 uv o with h | h | h
    · exact .inr (.inr ((B₃.ex u v hu.2 uv o).resolve_left fun k => n ⟨h, k⟩))
    · exact .inl h
    · exact .inr (.inl h)
  have B := C.bare_ex B₂ B₃ XA X₁
  exact C.two_nuts B B g₁ g₂ h₂ he h₁ he few few

theorem Shut.free_core {K A A' Z : V → Prop} {s : V} (C : Q.Shut K) (B₂ : Q.Behind K A Q.h₂ Q.d₂) (B₃ : Q.Behind K A' Q.h₃ Q.d₃)
    (Ah₁ : A Q.h₁) (Aa₂ : A Q.a₂) (Ab₂ : A Q.b₂) (Ah₁' : A' Q.h₁) (Aa₁' : A' Q.a₁) (Ab₁' : A' Q.b₁) (Aa₂' : A' Q.a₂) (Ab₂' : A' Q.b₂) (Ae' : A' Q.e)
    (ZA : ∀ v, Z v → A v) (Z₁ : ∀ u, Z u → ¬ G.adj u Q.d₁) (Z₂ : ∀ u, Z u → ¬ G.adj u Q.h₂)
    (za₁ : Z Q.a₁) (zb₁ : Z Q.b₁) (ze : Z Q.e) (z₃ : Z Q.h₃) (sA : A s ∧ A' s ∧ ¬ Z s) (sh : s ≠ Q.h₁) (sN : Nbr G Z s)
    (Zex : ∀ a b, Z a → G.adj a b → Q.O b → Z b ∨ b = Q.h₁ ∨ b = s) : Delivers G E r 2 := by
  classical
  have AO : ∀ v, A v → Q.O v := fun v h => C.sub v (B₂.sub v h)
  have nh₁ : ¬ Z Q.h₁ := fun h => Z₁ _ h Q.hd₁
  have na₂ : ¬ Z Q.a₂ := fun h => Z₂ _ h Q.a₂h₂
  have nb₂ : ¬ Z Q.b₂ := fun h => Z₂ _ h Q.b₂h₂
  have hub : ∀ {x}, 2 ≤ E x → x ≠ Q.h₁ := fun h e => (Q.unit_O h).2 (.inl e)
  have w₃ := fun {y t} hy ht => C.triple_hub B₂ B₃ (Z := Z) (p := Q.h₁) (q := s) (y := y) (t := t) ZA Z₁ ⟨Ah₁, Ah₁', nh₁⟩ sA Zex z₃ ze hy ht
  -- parts that miss `Z, h₁, s, d₁` need two exits besides `h₂`
  have noW : ∀ (W : V → Prop) (n x : V), (∀ v, W v → A v ∧ ¬ Z v ∧ v ≠ Q.h₁ ∧ v ≠ s) → (∀ u, W u → ¬ G.adj u Q.d₁) → W x → A' x →
      (∀ a b, W a → G.adj a b → Q.O b → ¬ W b → b = Q.h₂ ∨ b = n) → False := fun W n x sub W₁ hx ax ex => by
    refine C.bare_two (C.bare_ex B₂ B₃ (fun v h => (sub v h).1) W₁) (x := x) ⟨hx, ax⟩ (p := Q.h₂) (q := n) fun v ⟨o, nI, u, hu, uv⟩ => ?_
    by_cases wv : W v
    · have e := (B₃.ex u v hu.2 uv o).resolve_left fun k => nI ⟨wv, k⟩
      subst e
      exact absurd z₃ (sub _ wv).2.1
    · exact ex u v hu.1 uv o wv
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ A v ∧ ¬ Z v ∧ v ≠ Q.h₁ := ⟨_, fun _ => Iff.rfl⟩
  have Pa₂ : P Q.a₂ := (hP _).2 ⟨Aa₂, na₂, hub Q.Ea₂⟩
  have Pb₂ : P Q.b₂ := (hP _).2 ⟨Ab₂, nb₂, hub Q.Eb₂⟩
  have PO : ∀ v, P v → Q.O v := fun v h => AO v ((hP v).1 h).1
  have Ps : P s := (hP _).2 ⟨sA.1, sA.2.2, sh⟩
  rcases flow_cut (G := G) P [Q.a₂, Q.b₂] Q.h₁ Q.d₁ Q.d₂ 1 2 0 2 Q.Oh₁.2.1 Q.Oh₁.2.2.1 Q.d₁₂ (by
      intro x hx
      have : x = Q.a₂ ∨ x = Q.b₂ := by simpa using hx
      rcases this with e | e <;> subst e
      · exact ⟨hub Q.Ea₂, Q.Oa₂.2.1, Q.Oa₂.2.2.1⟩
      · exact ⟨hub Q.Eb₂, Q.Ob₂.2.1, Q.Ob₂.2.2.1⟩) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨Y, sub, cost⟩
  · -- `a₂, b₂` win at `d₁`
    have A₁ : Can G (onSet (fun v => P v ∨ v = Q.h₁) ⊞ packs 2 [Q.a₂, Q.b₂]) (single r 1) := by
      have fin : Can G (single Q.h₁ g₁ ⊞ single Q.d₁ g₂ ⊞ single Q.h₁ 1) (single r 1) := by
        by_cases k : g₂ = 2
        · subst k; exact (Can.move Q.d₁r).more fun v => by simp only [addBoard]; omega
        · have a : g₁ = 1 := by omega
          have b : g₂ = 1 := by omega
          subst a; subst b
          have c := ((Can.move (G := G) Q.hd₁).add (Can.refl (single Q.d₁ 1))).less (U := single Q.d₁ 2) fun v => by
            simp only [addBoard, single]; split <;> omega
          exact (c.trans (Can.move Q.d₁r)).more fun v => by simp only [addBoard, single]; split <;> split <;> omega
      refine (((can.add (Can.refl (single Q.h₁ 1))).less (U := single Q.h₁ g₁ ⊞ single Q.d₁ g₂ ⊞ single Q.h₁ 1) fun v => ?_).trans fin).more fun v => ?_
      · simp only [addBoard]; omega
      · have : ¬ P Q.h₁ := fun h => ((hP _).1 h).2.2 rfl
        simp only [addBoard, onSet, single]
        by_cases e : v = Q.h₁
        · subst e; simp [this]; omega
        · by_cases h : P v <;> simp [h, e]
    refine Q.play (w₃ (y := Q.a₁) (t := Q.b₁) ⟨za₁, Aa₁'⟩ (.inl ⟨zb₁, Ab₁'⟩)) A₁ (fun v h => AO v (ZA v h)) ?_ ?_ fun v => ?_
    · rintro v (h | e)
      · exact PO v h
      · exact e ▸ Q.Oh₁
    · rintro v z (h | e)
      · exact ((hP v).1 h).2.1 z
      · exact nh₁ (e ▸ z)
    · simp only [packs, u, addBoard]; omega
  -- the cut
  have n₁ : ¬ Nbr G Y Q.d₁ := fun h => by rw [if_pos h] at cost; omega
  have Y₁ : ∀ u, Y u → ¬ G.adj u Q.d₁ := fun u h k => n₁ ⟨u, h, k⟩
  simp only [unmet, if_neg n₁] at cost
  have YP : ∀ v, Y v → P v := fun v h => (sub v h).1.elim id fun m => by
    have : v = Q.a₂ ∨ v = Q.b₂ := by simpa using m
    rcases this with e | e <;> subst e; exact Pa₂; exact Pb₂
  have YA : ∀ v, Y v → A v ∧ ¬ Z v ∧ v ≠ Q.h₁ := fun v h => (hP v).1 (YP v h)
  obtain ⟨x₂, gx, yx⟩ : ∃ x₂, (x₂ = Q.a₂ ∨ x₂ = Q.b₂) ∧ Y x₂ := by
    by_cases h : Y Q.a₂
    · exact ⟨_, .inl rfl, h⟩
    by_cases h' : Y Q.b₂
    · exact ⟨_, .inr rfl, h'⟩
    · rw [if_neg h, if_neg h'] at cost; omega
  have ax : A' x₂ := gx.elim (fun e => e ▸ Aa₂') fun e => e ▸ Ab₂'
  obtain ⟨St, hSt⟩ : ∃ St : V → Prop, ∀ w, St w ↔ P w ∧ w ≠ Q.h₁ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ Y w ∧ Nbr G Y w := ⟨_, fun _ => Iff.rfl⟩
  have Se : (fun w => P w ∧ w ≠ Q.h₁ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ Y w ∧ Nbr G Y w) = St := (funext fun w => propext (hSt w)).symm
  rw [Se] at cost
  -- an odd exit of `Y`
  have exY : ∀ a b, Y a → G.adj a b → Q.O b → ¬ Y b → b = Q.h₂ ∨ b = Q.h₁ ∨ Z b ∨ St b := fun a b ha ab ob nb => by
    rcases B₂.ex a b (YA a ha).1 ab ob with h | h
    · by_cases z : Z b
      · exact .inr (.inr (.inl z))
      by_cases e : b = Q.h₁
      · exact .inr (.inl e)
      exact .inr (.inr (.inr ((hSt b).2 ⟨(hP b).2 ⟨h, z, e⟩, e, ob.2.1, ob.2.2.1, nb, a, ha, ab⟩)))
    · exact .inl h
  have notZ : ∀ a b, Y a → G.adj a b → Z b → a = s := fun a b ha ab zb => by
    rcases Zex b a zb (G.symm ab) (AO a (YA a ha).1) with h | h | h
    · exact absurd h (YA a ha).2.1
    · exact absurd h (YA a ha).2.2
    · exact h
  by_cases ys : ¬ Y s
  · exfalso
    obtain ⟨n, hn⟩ : ∃ n, ∀ b, (b = Q.h₁ ∧ Nbr G Y Q.h₁) ∨ St b → b = n := by
      by_cases k : Nbr G Y Q.h₁
      · rw [if_pos k] at cost
        exact ⟨Q.h₁, fun b h => h.elim (fun h => h.1) fun h => absurd h (site_none (G := G) (p := St) (by omega) b)⟩
      · rw [if_neg k] at cost
        obtain ⟨c, hc, _⟩ := site_name (G := G) (p := St) Q.h₁ (by omega)
        exact ⟨c, fun b h => h.elim (fun h => absurd h.2 k) (hc b)⟩
    refine noW Y n x₂ (fun v h => ⟨(YA v h).1, (YA v h).2.1, (YA v h).2.2, fun e => ys (e ▸ h)⟩) Y₁ yx ax fun a b ha ab ob nb => ?_
    rcases exY a b ha ab ob nb with h | h | h | h
    · exact .inl h
    · exact .inr (hn b (.inl ⟨h, a, ha, h ▸ ab⟩))
    · exact absurd (notZ a b ha ab h ▸ ha) ys
    · exact .inr (hn b (.inr h))
  replace ys := Classical.not_not.1 ys
  by_cases none : sites G St = 0
  · refine C.close_three B₂ B₃ (X := fun v => Z v ∨ Y v) (fun v h => h.elim (ZA v) fun h => (YA v h).1) (fun u h => h.elim (Z₁ u) (Y₁ u))
      (.inl rfl) gx ⟨.inl za₁, Aa₁'⟩ ⟨.inr yx, ax⟩ ⟨.inl ze, Ae'⟩ fun a b h ab ob => ?_
    rcases h with h | h
    · rcases Zex a b h ab ob with k | k | k
      · exact .inl (.inl k)
      · exact .inr (.inl k)
      · exact .inl (.inr (k ▸ ys))
    · by_cases yb : Y b
      · exact .inl (.inr yb)
      rcases exY a b h ab ob yb with k | k | k | k
      · exact .inr (.inr k)
      · exact .inr (.inl k)
      · exact .inl (.inl k)
      · exact absurd k (site_none (G := G) none b)
  -- one more exit `c`
  have ya₂ : Y Q.a₂ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
  have yb₂ : Y Q.b₂ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
  have nY₁ : ¬ Nbr G Y Q.h₁ := fun h => by rw [if_pos h] at cost; omega
  have one : sites G St ≤ 1 := by omega
  obtain ⟨c, hc⟩ : ∃ c, St c := Classical.byContradiction fun h => none (by
    have : sites G St ≤ sites G (fun v => False) := sites_mono fun v k => h ⟨v, k⟩
    have z : sites G (fun _ : V => False) = 0 := by unfold sites; exact total_zero_of_all_zero fun v _ => by simp
    omega)
  have allc : ∀ b, St b → b = c := fun b h => sites_only one hc h
  have Sc := (hSt c).1 hc
  obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ v, T v ↔ P v ∧ ¬ Y v := ⟨_, fun _ => Iff.rfl⟩
  have Tc : T c := (hT c).2 ⟨Sc.1, Sc.2.2.2.2.1⟩
  by_cases go : ¬ ∃ t, Join G T c t ∧ G.adj t Q.d₁
  · refine C.close_three B₂ B₃ (X := fun v => Z v ∨ Y v ∨ Join G T c v)
      (fun v h => h.elim (ZA v) fun h => h.elim (fun h => (YA v h).1) fun j => ((hP v).1 ((hT v).1 j.last).1).1)
      (fun u h => h.elim (Z₁ u) fun h => h.elim (Y₁ u) fun j k => go ⟨u, j, k⟩)
      (.inl rfl) gx ⟨.inl za₁, Aa₁'⟩ ⟨.inr (.inl yx), ax⟩ ⟨.inl ze, Ae'⟩ fun a b h ab ob => ?_
    rcases h with h | h | h
    · rcases Zex a b h ab ob with k | k | k
      · exact .inl (.inl k)
      · exact .inr (.inl k)
      · exact .inl (.inr (.inl (k ▸ ys)))
    · by_cases yb : Y b
      · exact .inl (.inr (.inl yb))
      rcases exY a b h ab ob yb with k | k | k | k
      · exact .inr (.inr k)
      · exact .inr (.inl k)
      · exact .inl (.inl k)
      · exact .inl (.inr (.inr (by rw [allc b k]; exact .refl Tc)))
    · rcases B₂.ex a b ((hP a).1 ((hT a).1 h.last).1).1 ab ob with k | k
      · by_cases zb : Z b
        · exact .inl (.inl zb)
        by_cases e : b = Q.h₁
        · exact .inr (.inl e)
        by_cases yb : Y b
        · exact .inl (.inr (.inl yb))
        · exact .inl (.inr (.inr (h.tail ab ((hT b).2 ⟨(hP b).2 ⟨k, zb, e⟩, yb⟩))))
      · exact .inr (.inr k)
  obtain ⟨t, jt, td⟩ := Classical.not_not.1 go
  -- `a₂, b₂` bring one pebble to `s` and one to `c`
  have exW : ∀ (W : V → Prop) (n x : V), (∀ v, W v → Y v ∧ v ≠ s) → W x → A' x →
      (∀ a b, W a → G.adj a b → (b = s ∨ b = c ∨ (Y b ∧ b ≠ s ∧ ¬ W b)) → b = n) → False := fun W n x wy hx a' ex => by
    refine noW W n x (fun v h => ⟨(YA v (wy v h).1).1, (YA v (wy v h).1).2.1, (YA v (wy v h).1).2.2, (wy v h).2⟩) (fun u h => Y₁ u (wy u h).1) hx a'
      fun a b ha ab ob nb => ?_
    by_cases bs : b = s
    · exact .inr (ex a b ha ab (.inl bs))
    by_cases yb : Y b
    · exact .inr (ex a b ha ab (.inr (.inr ⟨yb, bs, nb⟩)))
    rcases exY a b (wy a ha).1 ab ob yb with k | k | k | k
    · exact .inl k
    · exact absurd ⟨a, (wy a ha).1, k ▸ ab⟩ nY₁
    · exact absurd (notZ a b (wy a ha).1 ab k) (wy a ha).2
    · exact .inr (ex a b ha ab (.inr (.inl (allc b k))))
  have nc : ¬ Y c := Sc.2.2.2.2.1
  have solo : ∀ x y : V, x = s → y ≠ s → Y y → A' y → Can G (onSet Y ⊞ (single x 2 ⊞ single y 2)) (single s 2 ⊞ single c 1) := fun x y e ys' yy ay => by
    subst e
    by_cases tc : ∃ t, Join G (fun v => Y v ∧ v ≠ x) y t ∧ G.adj t c
    · obtain ⟨t, j, tc⟩ := tc
      refine ((Can.refl (single x 2)).add (join_send j tc fun h => nc h.1)).more fun v => ?_
      have : onSet (fun v => Y v ∧ v ≠ x) v ≤ onSet Y v := onSet_mono (fun v h => h.1) v
      simp only [addBoard]; omega
    · refine (exW (Join G (fun v => Y v ∧ v ≠ x) y) x y (fun v j => j.last) (.refl ⟨yy, ys'⟩) ay fun a b j ab h => ?_).elim
      rcases h with h | h | h
      · exact h
      · exact absurd ⟨a, j, h ▸ ab⟩ tc
      · exact absurd (j.tail ab ⟨h.1, h.2.1⟩) h.2.2
  -- both units on `s`, and no way on to `c`
  by_cases dbl : Q.a₂ = s ∧ ¬ Way G (fun v => Y v ∧ v ≠ s) c s
  · refine C.close_three B₂ B₃ (X := fun v => Z v ∨ v = s ∨ (Y v ∧ v ≠ s) ∧ Way G (fun v => Y v ∧ v ≠ s) v s)
      (fun v h => h.elim (ZA v) fun h => h.elim (fun e => e ▸ sA.1) fun h => (YA v h.1.1).1)
      (fun u h => h.elim (Z₁ u) fun h => h.elim (fun e => e ▸ Y₁ s ys) fun h => Y₁ u h.1.1)
      (.inl rfl) (.inl rfl) ⟨.inl za₁, Aa₁'⟩ ⟨.inr (.inl dbl.1), Aa₂'⟩ ⟨.inl ze, Ae'⟩ fun a b h ab ob => ?_
    have next : Y a → (a = s ∨ (Y a ∧ a ≠ s) ∧ Way G (fun v => Y v ∧ v ≠ s) a s) → (Z b ∨ b = s ∨ (Y b ∧ b ≠ s) ∧ Way G (fun v => Y v ∧ v ≠ s) b s) ∨ b = Q.h₁ ∨ b = Q.h₂ := fun ya h => by
      have go : Way G (fun v => Y v ∧ v ≠ s) b s := h.elim (fun e => .edge (e ▸ ab)) fun h => h.2.snoc h.1 ab
      by_cases bs : b = s
      · exact .inl (.inr (.inl bs))
      by_cases yb : Y b
      · exact .inl (.inr (.inr ⟨⟨yb, bs⟩, go⟩))
      rcases exY a b ya ab ob yb with k | k | k | k
      · exact .inr (.inr k)
      · exact .inr (.inl k)
      · exact .inl (.inl k)
      · exact absurd (allc b k ▸ go) dbl.2
    rcases h with h | h | h
    · rcases Zex a b h ab ob with k | k | k
      · exact .inl (.inl k)
      · exact .inr (.inl k)
      · exact .inl (.inr (.inl k))
    · exact next (h ▸ ys) (.inl h)
    · exact next h.1.1 (.inr h)
  have both : Can G (onSet Y ⊞ (single Q.a₂ 2 ⊞ single Q.b₂ 2)) (single s 2 ⊞ single c 1) := by
    by_cases s₂ : Q.a₂ = s
    · by_cases s₃ : Q.b₂ = s
      · have w : Way G (fun v => Y v ∧ v ≠ s) c s := Classical.byContradiction fun h => dbl ⟨s₂, h⟩
        refine ((Can.refl (single s 2)).add (way_send w fun h => nc h.1)).more fun v => ?_
        have : onSet (fun v => Y v ∧ v ≠ s) v ≤ onSet Y v := onSet_mono (fun v h => h.1) v
        rw [s₂, s₃]; simp only [addBoard]; omega
      · exact solo _ _ s₂ s₃ yb₂ Ab₂'
    by_cases s₂' : Q.b₂ = s
    · exact (solo _ _ s₂' s₂ ya₂ Aa₂').more fun v => by simp only [addBoard]; omega
    have csn : s ≠ c := fun e => nc (e ▸ ys)
    have Os := AO s sA.1
    have Oc := PO c Sc.1
    rcases flow_cut (G := G) (fun v => Y v ∧ v ≠ s) [Q.a₂, Q.b₂] s c Q.d₁ 1 1 0 2 csn Os.2.1 Oc.2.1 (by
        intro x hx
        have : x = Q.a₂ ∨ x = Q.b₂ := by simpa using hx
        rcases this with e | e <;> subst e
        · exact ⟨s₂, fun e => nc (e ▸ ya₂), Q.Oa₂.2.1⟩
        · exact ⟨s₂', fun e => nc (e ▸ yb₂), Q.Ob₂.2.1⟩) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨W, subW, costW⟩
    · have a : g₁ = 1 := by omega
      have b : g₂ = 1 := by omega
      subst a; subst b
      refine ((can.add (Can.refl (single s 1))).less fun v => ?_).more fun v => ?_
      · simp only [addBoard, single]; split <;> split <;> omega
      · simp only [packs, addBoard, onSet, single]
        by_cases e : v = s
        · subst e; simp [ys]; omega
        · by_cases h : Y v <;> simp [h, e]
    · exfalso
      simp only [unmet] at costW
      have wy : ∀ v, W v → Y v ∧ v ≠ s := fun v h => ⟨(subW v h).1.elim (fun h => h.1) fun m => by
        have : v = Q.a₂ ∨ v = Q.b₂ := by simpa using m
        rcases this with e | e <;> subst e; exact ya₂; exact yb₂, (subW v h).2.1⟩
      obtain ⟨x, hx, ax'⟩ : ∃ x, W x ∧ A' x := by
        by_cases h : W Q.a₂
        · exact ⟨_, h, Aa₂'⟩
        by_cases h' : W Q.b₂
        · exact ⟨_, h', Ab₂'⟩
        · rw [if_neg h, if_neg h'] at costW; omega
      obtain ⟨Sw, hSw⟩ : ∃ Sw : V → Prop, ∀ w, Sw w ↔ (Y w ∧ w ≠ s) ∧ w ≠ s ∧ w ≠ c ∧ w ≠ Q.d₁ ∧ ¬ W w ∧ Nbr G W w := ⟨_, fun _ => Iff.rfl⟩
      have Swe : (fun w => (Y w ∧ w ≠ s) ∧ w ≠ s ∧ w ≠ c ∧ w ≠ Q.d₁ ∧ ¬ W w ∧ Nbr G W w) = Sw := (funext fun w => propext (hSw w)).symm
      rw [Swe] at costW
      have inS : ∀ a b, W a → G.adj a b → Y b → b ≠ s → ¬ W b → Sw b := fun a b ha ab yb bs nb =>
        (hSw b).2 ⟨⟨yb, bs⟩, bs, fun e => nc (e ▸ yb), (AO b (YA b yb).1).2.1, nb, a, ha, ab⟩
      by_cases k : Nbr G W s
      · rw [if_pos k] at costW
        have k' : ¬ Nbr G W c := fun h => by rw [if_pos h] at costW; omega
        refine exW W s x wy hx ax' fun a b ha ab h => ?_
        rcases h with h | h | h
        · exact h
        · exact absurd ⟨a, ha, h ▸ ab⟩ k'
        · exact absurd (inS a b ha ab h.1 h.2.1 h.2.2) (site_none (G := G) (p := Sw) (by omega) b)
      by_cases k' : Nbr G W c
      · rw [if_pos k'] at costW
        refine exW W c x wy hx ax' fun a b ha ab h => ?_
        rcases h with h | h | h
        · exact absurd ⟨a, ha, h ▸ ab⟩ k
        · exact h
        · exact absurd (inS a b ha ab h.1 h.2.1 h.2.2) (site_none (G := G) (p := Sw) (by omega) b)
      · obtain ⟨n, hn, _⟩ := site_name (G := G) (p := Sw) s (by omega)
        refine exW W n x wy hx ax' fun a b ha ab h => ?_
        rcases h with h | h | h
        · exact absurd ⟨a, ha, h ▸ ab⟩ k
        · exact absurd ⟨a, ha, h ▸ ab⟩ k'
        · exact hn b (inS a b ha ab h.1 h.2.1 h.2.2)
  -- put the pieces together
  have p₁ := w₃ (y := Q.b₁) (t := s) ⟨zb₁, Ab₁'⟩ (.inr ⟨rfl, sN⟩)
  have p₂ := own_send jt td (fun h => (PO _ ((hT _).1 h).1).2.1 rfl) Tc
  have p₃ : Can G (single Q.a₁ 2 ⊞ single Q.h₁ 1) (single Q.d₁ 1) :=
    (((Can.move (G := G) Q.a₁h₁).add (Can.refl (single Q.h₁ 1))).less (U := single Q.h₁ 2) fun v => by
      simp only [addBoard, single]; split <;> omega).trans (Can.move Q.hd₁)
  have p₄ := ((p₂.add p₃).less (U := single Q.d₁ 2) fun v => by simp only [addBoard, single]; split <;> omega).trans (Can.move Q.d₁r)
  have start : ∀ v, onSet Z v + onSet Y v + onSet T v + single Q.h₁ 1 v ≤ onSet Q.O v := fun v => by
    have h1 : Z v → Q.O v := fun h => AO v (ZA v h)
    have h2 : Y v → Q.O v ∧ ¬ Z v ∧ v ≠ Q.h₁ := fun h => ⟨AO v (YA v h).1, (YA v h).2⟩
    have h3 : T v → Q.O v ∧ ¬ Z v ∧ v ≠ Q.h₁ ∧ ¬ Y v := fun h => by
      have a := (hT v).1 h; have b := (hP v).1 a.1; exact ⟨AO v b.1, b.2.1, b.2.2, a.2⟩
    simp only [onSet, single]
    by_cases e : v = Q.h₁
    · have a : ¬ Z v := fun h => nh₁ (e ▸ h)
      have b : ¬ Y v := fun h => (h2 h).2.2 e
      have c : ¬ T v := fun h => (h3 h).2.2.1 e
      have o : Q.O v := e ▸ Q.Oh₁
      rw [if_neg a, if_neg b, if_neg c, if_pos o, if_pos e]; omega
    · by_cases a : Z v
      · have b : ¬ Y v := fun h => (h2 h).2.1 a
        have c : ¬ T v := fun h => (h3 h).2.1 a
        simp [a, b, c, h1 a, e]
      · by_cases b : Y v
        · have c : ¬ T v := fun h => (h3 h).2.2.2 b
          simp [a, b, c, (h2 b).1, e]
        · by_cases c : T v
          · simp [a, b, c, (h3 c).1, e]
          · simp [a, b, c, e]
  have big := (((both.add (Can.refl (onSet Z ⊞ onSet T ⊞ single Q.h₁ 1 ⊞ single Q.a₁ 2 ⊞ single Q.b₁ 2 ⊞ single Q.e 2))).less
    (U := (onSet Z ⊞ packs 2 [Q.e, Q.b₁, s]) ⊞ ((onSet T ⊞ single c 1) ⊞ (single Q.a₁ 2 ⊞ single Q.h₁ 1))) fun v => by
      simp only [packs, addBoard]; omega).trans (p₁.add p₄)).less (U := single r 2) fun v => by simp only [addBoard, single]; split <;> omega
  refine Q.play_one (S := Q.O) (U := Q.u) (big.more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
  have := start v
  simp only [u, addBoard]; omega

/-- **The free door.** -/
theorem Shut.free_door {K A A' : V → Prop} (C : Q.Shut K) (B₂ : Q.Behind K A Q.h₂ Q.d₂) (B₃ : Q.Behind K A' Q.h₃ Q.d₃)
    (Ah₁ : A Q.h₁ ∧ A' Q.h₁) (Aa₁ : A Q.a₁ ∧ A' Q.a₁) (Ab₁ : A Q.b₁ ∧ A' Q.b₁) (Aa₂ : A Q.a₂ ∧ A' Q.a₂) (Ab₂ : A Q.b₂ ∧ A' Q.b₂)
    (Ae : A Q.e ∧ A' Q.e) : Delivers G E r 2 := by
  classical
  have AO : ∀ v, A v → Q.O v := fun v h => C.sub v (B₂.sub v h)
  have hub : ∀ {x}, 2 ≤ E x → x ≠ Q.h₂ := fun h e => (Q.unit_O h).2 (.inr (.inl e))
  have mem : ∀ x, x ∈ [Q.a₁, Q.b₁, Q.a₂, Q.b₂, Q.e] → 2 ≤ E x ∧ A x ∧ A' x := fun x hx => by
    have : x = Q.a₁ ∨ x = Q.b₁ ∨ x = Q.a₂ ∨ x = Q.b₂ ∨ x = Q.e := by simpa using hx
    rcases this with e | e | e | e | e <;> subst e
    · exact ⟨Q.Ea₁, Aa₁⟩
    · exact ⟨Q.Eb₁, Ab₁⟩
    · exact ⟨Q.Ea₂, Aa₂⟩
    · exact ⟨Q.Eb₂, Ab₂⟩
    · exact ⟨Q.Ee, Ae⟩
  rcases flow_cut (G := G) A [Q.a₁, Q.b₁, Q.a₂, Q.b₂, Q.e] Q.h₂ Q.d₁ Q.d₂ 3 2 0 5 Q.Oh₂.2.1 Q.Oh₂.2.2.1 Q.d₁₂
    (fun x hx => ⟨hub (mem x hx).1, (AO x (mem x hx).2.1).2.1, (AO x (mem x hx).2.1).2.2.1⟩) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨R, sub, cost⟩
  · have a : g₁ = 3 := by omega
    have b : g₂ = 2 := by omega
    subst a; subst b
    have four : Can G (single Q.h₂ 4) (single r 1) := Can.deliver.2 (hub_four_delivers Q.hd₂ Q.d₂r)
    have c := (((can.add (Can.refl (single Q.h₂ 1))).less (U := single Q.h₂ 4 ⊞ single Q.d₁ 2) fun v => by
      simp only [addBoard, single]; split <;> split <;> omega).trans (four.add (Can.move Q.d₁r))).less (U := single r 2) fun v => by
        simp only [addBoard, single]; split <;> omega
    refine Q.play_one (S := Q.O) (U := Q.u) (c.more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    have h1 := AO v
    have h2 : v = Q.h₂ → ¬ A v ∧ Q.O v := fun e => by subst e; exact ⟨B₂.nh, Q.Oh₂⟩
    simp only [packs, u, addBoard, onSet, single]
    by_cases e : v = Q.h₂
    · rw [if_neg (h2 e).1, if_pos (h2 e).2, if_pos e]; omega
    · rw [if_neg e]
      by_cases h : A v
      · rw [if_pos h, if_pos (h1 h)]; omega
      · rw [if_neg h]; omega
  have RA : ∀ v, R v → A v := fun v h => (sub v h).1.elim id fun m => (mem v m).2.1
  have RO : ∀ v, R v → Q.O v := fun v h => AO v (RA v h)
  obtain ⟨St, hSt⟩ : ∃ St : V → Prop, ∀ w, St w ↔ A w ∧ w ≠ Q.h₂ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ R w ∧ Nbr G R w := ⟨_, fun _ => Iff.rfl⟩
  have Se : (fun w => A w ∧ w ≠ Q.h₂ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ R w ∧ Nbr G R w) = St := (funext fun w => propext (hSt w)).symm
  rw [Se] at cost
  have exR : ∀ a b, R a → G.adj a b → Q.O b → ¬ R b → b = Q.h₂ ∨ St b := fun a b ha ab ob nb => by
    rcases B₂.ex a b (RA a ha) ab ob with h | h
    · by_cases e : b = Q.h₂
      · exact .inl e
      · exact .inr ((hSt b).2 ⟨h, e, ob.2.1, ob.2.2.1, nb, a, ha, ab⟩)
    · exact .inl h
  by_cases t₂ : Nbr G R Q.h₂
  · -- the cut touches `h₂`
    rw [if_pos t₂] at cost
    have n₁ : ¬ Nbr G R Q.d₁ := fun h => by rw [if_pos h] at cost; omega
    have nh : ¬ R Q.h₁ := fun h => n₁ ⟨_, h, Q.hd₁⟩
    simp only [unmet, if_neg n₁] at cost
    obtain ⟨x, hx, xh⟩ : ∃ x, R x ∧ G.adj x Q.h₁ := by
      by_cases h : R Q.a₁
      · exact ⟨_, h, Q.a₁h₁⟩
      by_cases h' : R Q.b₁
      · exact ⟨_, h', Q.b₁h₁⟩
      · rw [if_neg h, if_neg h'] at cost; omega
    have S₁ : St Q.h₁ := (exR x _ hx xh Q.Oh₁ nh).resolve_left Q.h₁₂
    have dr := sites_drop (G := G) (p := St) S₁
    have ra₁ : R Q.a₁ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
    have ra₂ : R Q.a₂ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
    have re : R Q.e := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
    refine C.close_three B₂ B₃ (X := R) RA (fun u h k => n₁ ⟨u, h, k⟩) (.inl rfl) (.inl rfl) ⟨ra₁, Aa₁.2⟩ ⟨ra₂, Aa₂.2⟩ ⟨re, Ae.2⟩ fun a b ha ab ob => ?_
    by_cases rb : R b
    · exact .inl rb
    rcases exR a b ha ab ob rb with k | k
    · exact .inr (.inr k)
    · exact .inr (.inl (sites_only (G := G) (p := St) (by omega) S₁ k))
  have na₂ : ¬ R Q.a₂ := fun h => t₂ ⟨_, h, Q.a₂h₂⟩
  have nb₂ : ¬ R Q.b₂ := fun h => t₂ ⟨_, h, Q.b₂h₂⟩
  simp only [unmet, if_neg t₂, if_neg na₂, if_neg nb₂] at cost
  by_cases t₁ : Nbr G R Q.d₁
  · -- the cut touches `d₁`: a closed part
    rw [if_pos t₁] at cost
    have ra₁ : R Q.a₁ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
    have rb₁ : R Q.b₁ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
    refine Q.split_win (K := R) (x := Q.a₁) (y := Q.b₁) (z := Q.a₂) (w := Q.b₂) RO (fun a b ha ab ob => Classical.byContradiction fun nb => ?_) ra₁ rb₁
      ⟨Q.Oa₂, na₂⟩ ⟨Q.Ob₂, nb₂⟩ fun v => by simp only [u, addBoard]; omega
    rcases exR a b ha ab ob nb with k | k
    · exact t₂ ⟨a, ha, k ▸ ab⟩
    · exact site_none (G := G) (p := St) (by omega) b k
  rw [if_neg t₁] at cost
  have nh : ¬ R Q.h₁ := fun h => t₁ ⟨_, h, Q.hd₁⟩
  have R₁ : ∀ u, R u → ¬ G.adj u Q.d₁ := fun u h k => t₁ ⟨u, h, k⟩
  -- the bare part inside `A'` has three odd exits
  have two : ∀ p, (∀ a b, R a → A' a → G.adj a b → St b → b ≠ Q.h₃ → A' b → b = p) → (∃ x, R x ∧ A' x) → False := fun p all ⟨x, hx, ax⟩ => by
    refine C.bare_two (C.bare_ex B₂ B₃ RA R₁) (x := x) ⟨hx, ax⟩ (p := Q.h₃) (q := p) fun v ⟨o, nI, u, hu, uv⟩ => ?_
    rcases B₃.ex u v hu.2 uv o with k | k
    · by_cases e : v = Q.h₃
      · exact .inl e
      rcases exR u v hu.1 uv o fun h => nI ⟨h, k⟩ with l | l
      · exact absurd ⟨u, hu.1, l ▸ uv⟩ t₂
      · exact .inr (all u v hu.1 hu.2 uv l e k)
    · exact .inl k
  have some : ∃ x, R x ∧ A' x := by
    by_cases h : R Q.a₁
    · exact ⟨_, h, Aa₁.2⟩
    by_cases h' : R Q.b₁
    · exact ⟨_, h', Ab₁.2⟩
    by_cases h'' : R Q.e
    · exact ⟨_, h'', Ae.2⟩
    · rw [if_neg h, if_neg h', if_neg h''] at cost; omega
  have big : 2 ≤ sites G St := Classical.byContradiction fun h => by
    obtain ⟨c, hc, _⟩ := site_name (G := G) (p := St) Q.h₁ (by omega)
    exact two c (fun a b _ _ _ k _ _ => hc b k) some
  have ra₁ : R Q.a₁ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
  have rb₁ : R Q.b₁ := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
  have re : R Q.e := Classical.byContradiction fun h => by rw [if_neg h] at cost; omega
  have S₁ : St Q.h₁ := (exR _ _ ra₁ Q.a₁h₁ Q.Oh₁ nh).resolve_left Q.h₁₂
  have dr := sites_drop (G := G) (p := St) S₁
  obtain ⟨s, hs, hs'⟩ := site_name (G := G) (p := fun v => St v ∧ v ≠ Q.h₁) Q.h₁ (by omega)
  have Ss : St s ∧ s ≠ Q.h₁ := hs'.resolve_left fun e => by
    have : sites G (fun v => St v ∧ v ≠ Q.h₁) ≤ sites G (fun v => False) := sites_mono fun v k => k.2 ((hs v k).trans e)
    have z : sites G (fun _ : V => False) = 0 := by unfold sites; exact total_zero_of_all_zero fun v _ => by simp
    omega
  have alls : ∀ v, St v → v = Q.h₁ ∨ v = s := fun v k => by
    by_cases e : v = Q.h₁
    · exact .inl e
    · exact .inr (hs v ⟨k, e⟩)
  have s₃ : s ≠ Q.h₃ := fun e => two Q.h₁ (fun a b _ _ _ k n _ => (alls b k).resolve_right fun l => n (l.trans e)) some
  have r₃ : R Q.h₃ := Classical.byContradiction fun h => by
    rcases exR _ _ re Q.eh₃ Q.Oh₃ h with k | k
    · exact Q.h₂₃ k.symm
    · exact (alls _ k).elim (fun e => Q.h₁₃ e.symm) fun e => s₃ e.symm
  have As : A' s := Classical.byContradiction fun h => two Q.h₁ (fun a b _ _ _ k _ l => (alls b k).resolve_right fun e => h (e ▸ l)) some
  have Ts := (hSt s).1 Ss.1
  exact C.free_core B₂ B₃ (Z := R) (s := s) Ah₁.1 Aa₂.1 Ab₂.1 Ah₁.2 Aa₁.2 Ab₁.2 Aa₂.2 Ab₂.2 Ae.2 RA R₁ (fun u h k => t₂ ⟨u, h, k⟩) ra₁ rb₁ re r₃
    ⟨Ts.1, As, Ts.2.2.2.2.1⟩ Ss.2 Ts.2.2.2.2.2 fun a b ha ab ob => by
      by_cases rb : R b
      · exact .inl rb
      rcases exR a b ha ab ob rb with k | k
      · exact absurd ⟨a, ha, k ▸ ab⟩ t₂
      · exact .inr (alls b k)

end Quint
end Seven
#print axioms Seven.Quint.Shut.free_core
#print axioms Seven.Quint.Shut.free_door
