import SevenSixLine

/-! # Shape 6B, one part without an edge to the root: a second way to a door gives two wins

    `Second`          : besides the hub `j` there is another way for a unit to the door `j`, from the middle or inside the arm.
    `Trio.second`     : then two wins follow. The four sites `c j`, `c i`, `c k`, `t` are paired by two disjoint joins, and each of
                        the three pairings pays twice; or one site `o` separates them, and the price of the piece behind `o` pays.
    `Trio.no_door`    : so no pair of `j` reaches its door inside the arm without the hub,
    `Trio.no_contact` : and the site `c j` does not reach the door `j` without the hub. -/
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

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k : Fin 3}

variable (Q)
structure Second (c : Fin 3 → V) (j : Fin 3) (N A E : V → Prop) (t x y : V) : Prop where
  le : ∀ v, single x 2 v + single y 2 v ≤ Q.u j v
  e : Can G (onSet E ⊞ single y 2) (single (Q.d j) 1)
  a : Way G A (c j) x
  EK : ∀ v, E v → Q.K 0 v
  AK : ∀ v, A v → Q.K 0 v
  NK : ∀ v, N v → Q.K 0 v
  EA : ∀ v, E v → A v → False
  EN : ∀ v, E v → N v → False
  AN : ∀ v, A v → N v → False
  XE : ∀ i, i ≠ j → ∀ v, Q.X i (c i) v → E v → False
  XA : ∀ i, i ≠ j → ∀ v, Q.X i (c i) v → A v → False
  XN : ∀ i, i ≠ j → ∀ v, Q.X i (c i) v → N v → False
  mid : ∀ v, Q.K 0 v → (∀ i, ¬ Q.X i (c i) v) → N v
  con : ∀ u v, N u → N v → Join G N u v
  Nt : N t
  td : G.adj t (Q.d j)
variable {Q}

theorem Trio.second {c : Fin 3 → V} (T : Q.Trio c) {N A E : V → Prop} {t x y : V} (S : Q.Second c j N A E t x y) : False := by
  classical
  obtain ⟨i, k, ik, ij, kj⟩ := others j
  have no := T.all.no
  have cN : ∀ l, N (c l) := fun l => S.mid _ (T.c_mid l).1 (T.c_mid l).2
  have dO : ∀ {P : V → Prop} l, (∀ v, P v → Q.K 0 v) → ¬ P (Q.d l) := fun l PK h => Q.Od l (PK _ h).odd
  -- one win at the hub `l`, one win at the door `j`
  have fin : ∀ {l m : Fin 3}, l ≠ m → l ≠ j → m ≠ j → ∀ {M₁ M₂ : V → Prop} {w w' : V}, (∀ v, M₁ v → Q.K 0 v) → (∀ v, M₂ v → Q.K 0 v) →
      (∀ v, M₁ v → M₂ v → False) → (∀ v, M₁ v → E v → False) → (∀ v, M₂ v → E v → False) → M₁ (Q.h l) →
      (∀ v, single w 2 v + single w' 2 v ≤ single x 2 v + Q.u m v) → Way G M₁ (Q.h l) w → Way G M₂ (Q.d j) w' → False := by
    intro l m lm lj mj M₁ M₂ w w' K₁ K₂ d₁₂ d₁ d₂ hl le w₁ w₂
    have p₁ := enterh l hl w₁
    have p₂ := (par d₂ (way_send w₂ (dO j K₂)) S.e).trans (Q.door_r j)
    exact no (Q.wins lm lj mj (fun v h => (K₁ v h).odd) (fun v h => h.elim (fun h => (K₂ v h).odd) fun h => (S.EK v h).odd)
      (fun v a b => b.elim (d₁₂ v a) (d₁ v a)) (fun v => by have := le v; have := S.le v; simp only [addBoard]; omega) p₁ p₂)
  have tohub : ∀ l {P : V → Prop} {w : V}, P (c l) → Way G P (c l) w → Way G (fun v => P v ∨ Q.X l (c l) v) (Q.h l) w := by
    intro l P w pc w₀
    by_cases e : Q.h l = c l
    · rw [e]; exact way_mono w₀ fun v h => .inl h
    · exact way_join (way_mono w₀ fun v h => .inl h) (.inl pc) (way_mono (T.inn e) fun v h => .inr h)
  have hubin : ∀ l {P : V → Prop}, P (c l) → P (Q.h l) ∨ Q.X l (c l) (Q.h l) := fun l P h => (T.hub l).elim .inr fun e => .inl (by rw [e]; exact h)
  have m₁ : ∀ {l m : Fin 3}, l ≠ m → l ≠ j → m ≠ j → ∀ {t' : V}, G.adj t' (Q.d j) → Two G N (c j) (c l) (c m) t' → False := by
    rintro l m lm lj mj t' td ⟨A', B', sA, sB, dis, ja, jb⟩
    have w₁ : Way G (fun v => (A v ∨ A' v) ∨ Q.X l (c l) v) (Q.h l) x :=
      tohub l (.inr ja.last) (way_ext (way_mono S.a fun v h => .inl h) (ja.mono fun v h => .inr h))
    have w₂ : Way G (fun v => Q.X m (c m) v ∨ B' v) (Q.d j) (Q.a m) :=
      (way_ext (way_mono (T.out (Q.ownA m)) fun v h => .inl h) (jb.mono fun v h => .inr h)).snoc (.inr jb.last) td
    refine fin lm lj mj (fun v h => ?_) (fun v h => h.elim (fun h => h.K) fun h => S.NK v (sB v h)) (fun v a b => ?_) (fun v a b => ?_) (fun v a b => ?_)
      (hubin l (P := fun v => A v ∨ A' v) (.inr ja.last)) (fun v => by have := (Q.ownA m).le v; omega) w₁ w₂
    · rcases h with (h | h) | h
      · exact S.AK v h
      · exact S.NK v (sA v h)
      · exact h.K
    · rcases a with (a | a) | a <;> rcases b with b | b
      · exact S.XA m mj v b a
      · exact S.AN v a (sB v b)
      · exact S.XN m mj v b (sA v a)
      · exact dis v a b
      · exact T.apart lm.symm a b
      · exact S.XN l lj v a (sB v b)
    · rcases a with (a | a) | a
      · exact S.EA v b a
      · exact S.EN v b (sA v a)
      · exact S.XE l lj v a b
    · rcases a with a | a
      · exact S.XE m mj v a b
      · exact S.EN v b (sB v a)
  have m₃ : Two G N (c j) t (c i) (c k) → False := by
    rintro ⟨A', B', sA, sB, dis, ja, jb⟩
    have w₁ : Way G (fun v => (Q.X i (c i) v ∨ B' v) ∨ Q.X k (c k) v) (Q.h k) (Q.a i) :=
      tohub k (.inr jb.last) (way_ext (way_mono (T.out (Q.ownA i)) fun v h => .inl h) (jb.mono fun v h => .inr h))
    have w₂ : Way G (fun v => A v ∨ A' v) (Q.d j) x := (way_ext (way_mono S.a fun v h => .inl h) (ja.mono fun v h => .inr h)).snoc (.inr ja.last) S.td
    refine fin ik.symm kj ij (fun v h => ?_) (fun v h => h.elim (S.AK v) fun h => S.NK v (sA v h)) (fun v a b => ?_) (fun v a b => ?_) (fun v a b => ?_)
      (hubin k (P := fun v => Q.X i (c i) v ∨ B' v) (.inr jb.last)) (fun v => by have := (Q.ownA i).le v; omega) w₁ w₂
    · rcases h with (h | h) | h
      · exact h.K
      · exact S.NK v (sB v h)
      · exact h.K
    · rcases a with (a | a) | a <;> rcases b with b | b
      · exact S.XA i ij v a b
      · exact S.XN i ij v a (sA v b)
      · exact S.AN v b (sB v a)
      · exact dis v b a
      · exact S.XA k kj v a b
      · exact S.XN k kj v a (sA v b)
    · rcases a with (a | a) | a
      · exact S.XE i ij v a b
      · exact S.EN v b (sB v a)
      · exact S.XE k kj v a b
    · rcases a with a | a
      · exact S.EA v b a
      · exact S.EN v b (sA v a)
  rcases route S.con (cN j) (cN i) (cN k) S.Nt with h | h | h | ⟨o, No, nji, njk, njt, nik, nit, nkt⟩
  · exact m₁ ik ij kj S.td h
  · exact m₁ ik.symm kj ij S.td h
  · exact m₃ h
  -- the centre `o`
  have idx := three_idx ij ik kj.symm
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : V → V → Prop, ∀ a v, Γ a v ↔ Join G (fun v => N v ∧ v ≠ o) a v := ⟨_, fun _ _ => Iff.rfl⟩
  have ΓN : ∀ {a v}, Γ a v → N v ∧ v ≠ o := fun h => ((hΓ _ _).1 h).last
  have Γf : ∀ {a v}, Γ a v → N a ∧ a ≠ o := fun h => ((hΓ _ _).1 h).first
  have Γj : ∀ {a v}, Γ a v → Join G (Γ a) a v := fun h => (Join.in_comp ((hΓ _ _).1 h) (.refl (Γf h))).mono fun w k => (hΓ _ _).2 k
  have Γd : ∀ {a b}, ¬ Join G (fun v => N v ∧ v ≠ o) a b → ∀ v, Γ a v → Γ b v → False := fun n v g g' => n (((hΓ _ _).1 g).trans ((hΓ _ _).1 g').symm)
  have Γs : ∀ {a}, N a → a ≠ o → Γ a a := fun h n => (hΓ _ _).2 (.refl ⟨h, n⟩)
  have nj : ∀ l, l ≠ j → ¬ Join G (fun v => N v ∧ v ≠ o) (c j) (c l) := fun l lj => by
    rcases three_idx ik ij kj l with e | e | e <;> subst e
    · exact nji
    · exact njk
    · exact absurd rfl lj
  have nt : ∀ l, l ≠ j → ¬ Join G (fun v => N v ∧ v ≠ o) (c l) t := fun l lj => by
    rcases three_idx ik ij kj l with e | e | e <;> subst e
    · exact nit
    · exact nkt
    · exact absurd rfl lj
  have nn : ∀ l m, l ≠ j → m ≠ j → l ≠ m → ¬ Join G (fun v => N v ∧ v ≠ o) (c l) (c m) := fun l m lj mj lm => by
    rcases three_idx ik ij kj l with e | e | e <;> rcases three_idx ik ij kj m with e' | e' | e' <;> subst e <;> subst e' <;>
      first | exact absurd rfl lm | exact absurd rfl lj | exact absurd rfl mj | exact nik | exact fun h => nik h.symm
  have too : ∀ {a}, N a → a ≠ o → Way G (Γ a) o a := fun {a} ha ne => by
    have w : Way G (fun v => N v ∧ v ≠ o) o a := by
      cases S.con a o ha No with
      | refl _ => exact absurd rfl ne
      | tail jo e _ => exact way_not_mem (join_way jo e)
    obtain ⟨e, je, eo⟩ := way_to_join w ⟨ha, ne⟩
    exact join_way ((Join.in_comp je (.refl ⟨ha, ne⟩)).mono fun v h => (hΓ _ _).2 h) eo
  have arr : Way G (fun v => A v ∨ Γ (c j) v) o x := by
    by_cases e : c j = o
    · exact way_mono (e ▸ S.a) fun v h => .inl h
    · exact way_join (way_mono S.a fun v h => .inl h) (.inr (Γs (cN j) e)) (way_mono (too (cN j) e) fun v h => .inr h)
  have ext : Way G (Γ t) (Q.d j) o := by
    by_cases e : t = o
    · exact .edge (e ▸ S.td)
    · exact (too S.Nt e).rev.snoc (Γs S.Nt e) S.td
  obtain ⟨Z, hZ⟩ : ∃ Z : V → Prop, ∀ v, Z v ↔ E v ∨ (A v ∨ Γ (c j) v) ∨ v = o ∨ Γ t v := ⟨_, fun _ => Iff.rfl⟩
  have ZK : ∀ v, Z v → Q.K 0 v := fun v h => by
    rcases (hZ v).1 h with h | (h | h) | h | h
    · exact S.EK v h
    · exact S.AK v h
    · exact S.NK v (ΓN h).1
    · exact h ▸ S.NK o No
    · exact S.NK v (ΓN h).1
  have selfwin : Can G (onSet Z ⊞ (single y 2 ⊞ single x 2)) (single r 1) := by
    have w : Way G (fun v => (A v ∨ Γ (c j) v) ∨ v = o ∨ Γ t v) (Q.d j) x :=
      way_join (way_mono arr fun v h => .inl h) (.inr (.inl rfl)) (way_mono ext fun v h => .inr (.inr h))
    refine wider ((par (fun v a b => ?_) S.e (way_send w fun h => dO j ZK ((hZ _).2 (.inr h)))).trans (Q.door_r j)) (fun v h => (hZ v).2 h) fun v => Nat.le_refl _
    rcases b with (b | b) | b | b
    · exact S.EA v a b
    · exact S.EN v a (ΓN b).1
    · exact S.EN v a (b ▸ No)
    · exact S.EN v a (ΓN b).1
  have beside : ∀ {l m : Fin 3}, l ≠ m → l ≠ j → m ≠ j → ∀ {M : V → Prop} {W : Board V}, (∀ v, M v → Q.K 0 v) → (∀ v, M v → Z v → False) →
      (∀ v, W v ≤ Q.u l v + Q.u m v) → Can G (onSet M ⊞ W) (single r 1) → False := fun {l m} lm lj mj {M W} MK d le w =>
    no (Q.wins lm lj mj (fun v h => (MK v h).odd) (fun v h => (ZK v h).odd) d (fun v => by have := le v; have := S.le v; simp only [addBoard]; omega) w selfwin)
  -- the piece of `l` behind `o`
  obtain ⟨R, hR⟩ : ∃ R : Fin 3 → V → Prop, ∀ l v, R l v ↔ Q.X l (c l) v ∨ Γ (c l) v := ⟨_, fun _ _ => Iff.rfl⟩
  have RK : ∀ {l v}, R l v → Q.K 0 v := fun h => ((hR _ _).1 h).elim (fun h => h.K) fun h => S.NK _ (ΓN h).1
  have RZ : ∀ {l}, l ≠ j → ∀ v, R l v → Z v → False := fun {l} lj v a b => by
    rcases (hR _ _).1 a with a | a <;> rcases (hZ v).1 b with b | (b | b) | b | b
    · exact S.XE l lj v a b
    · exact S.XA l lj v a b
    · exact S.XN l lj v a (ΓN b).1
    · exact S.XN l lj v a (b ▸ No)
    · exact S.XN l lj v a (ΓN b).1
    · exact S.EN v b (ΓN a).1
    · exact S.AN v b (ΓN a).1
    · exact Γd (nj l lj) v b a
    · exact (ΓN a).2 b
    · exact Γd (nt l lj) v a b
  have RR : ∀ {l m}, l ≠ j → m ≠ j → l ≠ m → ∀ v, R l v → R m v → False := fun {l m} lj mj lm v a b => by
    rcases (hR _ _).1 a with a | a <;> rcases (hR _ _).1 b with b | b
    · exact T.apart lm.symm a b
    · exact S.XN l lj v a (ΓN b).1
    · exact S.XN m mj v b (ΓN a).1
    · exact Γd (nn l m lj mj lm) v a b
  have Rh : ∀ {l}, Q.h l ≠ o → R l (Q.h l) := fun {l} ne => by
    rcases T.hub l with h | h
    · exact (hR _ _).2 (.inl h)
    · exact (hR _ _).2 (.inr (by have := Γs (cN l) (h ▸ ne); rw [h]; exact this))
  have Rin : ∀ {l}, Q.h l ≠ o → Way G (R l) (Q.h l) o := fun {l} ne => by
    by_cases e : c l = o
    · have w := T.inn (k := l) fun h => ne (h.trans e)
      rw [e] at w; exact way_mono w fun v h => (hR _ _).2 (.inl (by rw [e]; exact h))
    · exact way_mono (tohub l (Γs (cN l) e) (too (cN l) e).rev) fun v h => (hR _ _).2 h.symm
  -- two units at `o` from the piece of `l`
  have s₂ : ∀ {l m : Fin 3}, l ≠ m → l ≠ j → m ≠ j → ∀ {M : V → Prop}, (∀ v, M v → Q.K 0 v) → (∀ v, M v → Z v → False) → (∀ v, M v → R m v → False) →
      Q.h m ≠ o → Can G (onSet M ⊞ Q.u l) (single o 2) → False := by
    intro l m lm lj mj M MK MZ MR hm two
    have c₀ := par (fun v a b => MZ v a ((hZ v).2 (.inr (.inl b)))) two (way_send arr fun h => h.elim (fun h => S.AN o h No) fun h => (ΓN h).2 rfl)
    have four : Can G (onSet (fun v => (M v ∨ A v ∨ Γ (c j) v) ∨ v = o) ⊞ (Q.u l ⊞ single x 2)) (single o 4) := by
      refine ((c₀.add (Can.refl (single o 1))).more fun v => ?_).less fun v => ?_
      · have no' : ¬ (M o ∨ A o ∨ Γ (c j) o) := fun h => h.elim (fun h => MZ o h ((hZ o).2 (.inr (.inr (.inl rfl))))) fun h => h.elim (fun h => S.AN o h No) fun h => (ΓN h).2 rfl
        simp only [addBoard, onSet, single]
        by_cases e : v = o
        · subst e; simp [no']; omega
        · by_cases s : M v ∨ A v ∨ Γ (c j) v <;> simp [e, s]
      · simp only [addBoard, single]; split <;> omega
    have w₂ := way_not_mem (Rin hm)
    have out : Can G (onSet (fun v => Γ t v ∨ R m v ∧ v ≠ Q.h m) ⊞ single o 4) (single (Q.h m) 1 ⊞ single (Q.d j) 1) :=
      ((par (fun v a b => RZ mj v b.1 ((hZ v).2 (.inr (.inr (.inr a))))) (way_send ext fun h => dO j (fun v h => S.NK v (ΓN h).1) h) (way_send w₂ fun h => h.2 rfl)).more fun v => by
        simp only [addBoard, single]; split <;> omega).less fun v => by simp only [addBoard]; omega
    have nh : ¬ (Γ t (Q.h m) ∨ R m (Q.h m) ∧ Q.h m ≠ Q.h m) := fun h => h.elim (fun h => RZ mj _ (Rh hm) ((hZ _).2 (.inr (.inr (.inr h))))) fun h => h.2 rfl
    have q := wider (feed2 nh out) (T := fun v => Γ t v ∨ R m v) (fun v h => h.elim (fun h => h.imp id fun h => h.1) fun h => .inr (h ▸ Rh hm)) fun v => Nat.le_refl _
    have f := Seven.fuel four q fun v a b => by
      rcases b with b | b
      · rcases a with (a | a | a) | a
        · exact MZ v a ((hZ v).2 (.inr (.inr (.inr b))))
        · exact S.AN v a (ΓN b).1
        · exact Γd njt v a b
        · exact (ΓN b).2 a
      · rcases a with (a | a) | a
        · exact MR v a b
        · exact RZ mj v b ((hZ v).2 (.inr (.inl a)))
        · exact RZ mj v b ((hZ v).2 (.inr (.inr (.inl a))))
    have g := par (T := E) (fun v a b => ?_) f S.e
    · refine no (Q.finish lm lj mj (fun v h => ?_) (fun v => ?_) ((g.less (U := (single (Q.d j) 1 ⊞ single (Q.d j) 1) ⊞ single r 1) fun v => by simp only [addBoard]; omega).trans ((Q.door_r j).left _)))
      · rcases h with (((h | h | h) | h) | h | h) | h
        · exact (MK v h).odd
        · exact (S.AK v h).odd
        · exact (S.NK v (ΓN h).1).odd
        · exact (h ▸ S.NK o No).odd
        · exact (S.NK v (ΓN h).1).odd
        · exact (RK h).odd
        · exact (S.EK v h).odd
      · have := S.le v; simp only [addBoard]; omega
    · rcases a with ((a | a | a) | a) | a | a
      · exact MZ v a ((hZ v).2 (.inl b))
      · exact S.EA v b a
      · exact S.EN v b (ΓN a).1
      · exact S.EN v b (a ▸ No)
      · exact S.EN v b (ΓN a).1
      · exact RZ mj v a ((hZ v).2 (.inl b))
  have direct : ∀ {l m : Fin 3}, l ≠ m → l ≠ j → m ≠ j → Q.h l = o → False := fun {l m} lm lj mj e =>
    s₂ lm lj mj (M := fun _ => False) (fun v h => h.elim) (fun v h => h.elim) (fun v h => h.elim) (fun e' => Q.hh l m lm (e.trans e'.symm))
      ((((Can.move (Q.ah l)).add (Can.move (Q.bh l))).more fun v => by simp only [addBoard, Sext.u]; omega).less fun v => by
        rw [e]; simp only [addBoard, single]; split <;> omega)
  have hio : Q.h i ≠ o := direct ik ij kj
  have hko : Q.h k ≠ o := direct ik.symm kj ij
  have arm : ∀ {l m : Fin 3}, l ≠ m → l ≠ j → m ≠ j → Q.h l ≠ o → Q.h m ≠ o →
      (∃ u, R l u ∧ G.adj u Q.z) ∧ Can G (onSet (R l) ⊞ Q.u l) (single Q.z 2) := by
    intro l m lm lj mj hl hm
    have oj : ∀ {a}, N a → Join G (fun v => Γ a v ∨ v = o) a o := fun {a} ha => by
      by_cases e : a = o
      · subst e; exact .refl (.inr rfl)
      · obtain ⟨e', je, eo⟩ := way_to_join (too ha e) (Γs ha e)
        exact (je.mono fun v h => .inl h).tail eo (.inr rfl)
    have e₁ : ∀ u, Γ (c l) u → ¬ G.adj u (Q.d j) := fun u hu ud => by
      refine m₁ lm.symm mj lj ud ⟨fun v => (Γ (c j) v ∨ v = o) ∨ (Γ (c m) v ∨ v = o), Γ (c l), fun v h => ?_, fun v h => (ΓN h).1, fun v a b => ?_,
        ((oj (cN j)).mono fun v h => .inl h).trans ((oj (cN m)).symm.mono fun v h => .inr h), Γj hu⟩
      · rcases h with (h | h) | (h | h)
        · exact (ΓN h).1
        · exact h ▸ No
        · exact (ΓN h).1
        · exact h ▸ No
      · rcases a with (a | a) | (a | a)
        · exact Γd (nj l lj) v a b
        · exact (ΓN b).2 a
        · exact Γd (nn l m lj mj lm) v b a
        · exact (ΓN b).2 a
    have wR : ∀ {u}, Γ (c l) u → Way G (R l) u (Q.a l) := fun hu =>
      way_ext (way_mono (T.out (Q.ownA l)) fun v h => (hR _ _).2 (.inl h)) ((Γj hu).mono fun v h => (hR _ _).2 (.inr h))
    have e₂ : ∀ u, Γ (c l) u → ¬ G.adj u (Q.d m) := fun u hu ud => by
      have f := enterd m (S := R l) (fun v h => (RK h).odd) ((wR hu).snoc ((hR _ _).2 (.inr hu)) ud)
      exact beside lm lj mj (fun v h => h.elim (fun h => RK h) fun h => h ▸ T.all.hub m) (fun v a b => a.elim (fun a => RZ lj v a b) fun a => RZ mj v (a ▸ Rh hm) b)
        (fun v => by have := (Q.ownA l).le v; simp only [addBoard]; omega) f
    have ΓX : ∀ u, Γ (c l) u → ¬ Q.X j (c j) u := fun u hu =>
      ((Γj hu).stay (X := fun v => Γ (c l) v ∧ ¬ Q.X j (c j) v) ⟨(Γj hu).first, T.apart1 lj⟩ fun a b na ab hb => ⟨hb, fun hx =>
        na.2 (hx.step (G.symm ab) (S.NK a (ΓN na.1).1) fun e => nj l lj ((hΓ _ _).1 (e ▸ na.1)).symm)⟩).2
    have exR : ∀ u v, R l u → G.adj u v → R l v ∨ (v = o ∨ v = Q.d l ∨ (v = Q.z ∧ ∃ u, R l u ∧ G.adj u Q.z)) := fun u v hu uv => by
      by_cases ov : Q.O v
      · have kv := (RK hu).step uv ov
        rcases (hR _ _).1 hu with h | h
        · by_cases vc : v = c l
          · by_cases co : c l = o
            · exact .inr (.inl (vc.trans co))
            · exact .inl ((hR _ _).2 (.inr (by have := Γs (cN l) co; rw [vc]; exact this)))
          · exact .inl ((hR _ _).2 (.inl (h.step uv kv vc)))
        · by_cases hx : ∃ q, Q.X q (c q) v
          · obtain ⟨q, hx⟩ := hx
            have nu : ¬ Q.X q (c q) u := fun hq => by
              by_cases qj : q = j
              · subst qj; exact ΓX u h hq
              · exact S.XN q qj u hq (ΓN h).1
            have uq : u = c q := Classical.byContradiction fun ne => nu (hx.step (G.symm uv) (RK hu) ne)
            by_cases ql : q = l
            · subst ql; exact .inl ((hR _ _).2 (.inl hx))
            · by_cases qj : q = j
              · subst qj; exact (nj l lj ((hΓ _ _).1 (uq ▸ h)).symm).elim
              · exact (nn l q lj qj (fun e => ql e.symm) ((hΓ _ _).1 (uq ▸ h))).elim
          · have nv := S.mid v kv fun q hq => hx ⟨q, hq⟩
            by_cases vo : v = o
            · exact .inr (.inl vo)
            · exact .inl ((hR _ _).2 (.inr ((hΓ _ _).2 (((hΓ _ _).1 h).tail uv ⟨nv, vo⟩))))
      · rcases Q.nO ov with q | q | ⟨p, q⟩
        · exact (T.all.nr u (RK hu) (q ▸ uv)).elim
        · exact .inr (.inr (.inr ⟨q, u, hu, q ▸ uv⟩))
        · by_cases pl : p = l
          · exact .inr (.inr (.inl (pl ▸ q)))
          · rcases (hR _ _).1 hu with h | h
            · exact ((T.sep l).off p pl u h (q ▸ uv)).elim
            · rcases three_idx lm lj mj p with e | e | e
              · exact absurd e pl
              · exact (e₂ u h (e ▸ q ▸ uv)).elim
              · exact (e₁ u h (e ▸ q ▸ uv)).elim
    have nR : ∀ {v}, ¬ Q.O v → ¬ R l v := fun n h => n (RK h).odd
    have own : ∀ x, Q.Own l x → R l x := fun x ox => (hR _ _).2 (.inl ((T.sep l).own T.all ox))
    obtain ⟨t', ht, del⟩ := upN_region_two_pairs Q.up (S := R l) (D := fun v => v = o ∨ v = Q.d l ∨ (v = Q.z ∧ ∃ u, R l u ∧ G.adj u Q.z))
      (U := single (Q.a l) 1 ⊞ single (Q.b l) 1) (nR Q.Or)
      (fun h => by
        rcases h with h | h | h
        · exact (S.NK o No).odd.1 h.symm
        · exact Q.dne l h.symm
        · exact Q.zr h.1.symm)
      (fun v av h => by
        rcases h with h | h | h
        · exact RZ lj v av ((hZ v).2 (.inr (.inr (.inl h))))
        · exact nR (Q.Od l) (h ▸ av)
        · exact nR Q.Oz (h.1 ▸ av)) exR
      (fun v h => by
        simp only [addBoard, single] at h
        by_cases e : v = Q.a l
        · exact e ▸ own _ (Q.ownA l)
        · by_cases e' : v = Q.b l
          · exact e' ▸ own _ (Q.ownB l)
          · simp [e, e'] at h)
      (by have : mass G (single (Q.a l) 1 ⊞ single (Q.b l) 1) = mass G (single (Q.a l) 1) + mass G (single (Q.b l) 1) := total_add _ _ _
          rw [this, mass_single, mass_single]; exact Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans (sites_mono fun v h => by
        have : v = o ∨ v = Q.d l ∨ v = Q.z := h.imp id fun h => h.imp id fun h => h.1
        simpa using this) (sites_list (G := G) [o, Q.d l, Q.z])) (by simp))
    have two : Can G (onSet (R l) ⊞ Q.u l) (single t' 2) := (Can.deliver.2 del).more fun v => by
      simp only [addBoard, Sext.u, single]; split <;> split <;> omega
    rcases ht with e | e | e
    · subst e; exact (s₂ lm lj mj (fun v h => RK h) (RZ lj) (RR lj mj lm) hm two).elim
    · subst e
      have w := two.trans ((Q.door_r l).more fun v => by simp only [addBoard, single]; split <;> omega)
      exact (beside lm lj mj (fun v h => RK h) (RZ lj) (fun v => by omega) w).elim
    · exact ⟨e.2, e.1 ▸ two⟩
  -- both pieces send their pairs to `z`: one of them feeds the other
  obtain ⟨_, zi⟩ := arm ik ij kj hio hko
  obtain ⟨⟨u, hu, uz⟩, _⟩ := arm ik.symm kj ij hko hio
  have jh : Join G (R k) u (Q.h k) := by
    have own : ∀ {x}, Q.Own k x → Join G (R k) x (Q.h k) := fun ox => (Join.refl ((hR _ _).2 (.inl ((T.sep k).own T.all ox)))).tail ox.hub (Rh hko)
    rcases (hR _ _).1 hu with h | h
    · have go : ∀ {x}, Q.Own k x → Join G (fun v => Q.K 0 v ∧ v ≠ c k) x u → Join G (R k) u (Q.h k) := fun {x} ox jx =>
        ((Join.in_comp jx (.refl jx.first)).mono fun v hv => (hR _ _).2 (.inl (((T.sep k).own T.all ox).join hv))).symm.trans (own ox)
      exact h.elim (go (Q.ownA k)) (go (Q.ownB k))
    · refine ((Γj h).symm.mono fun v h => (hR _ _).2 (.inr h)).trans ?_
      have rc : R k (c k) := (hR _ _).2 (.inr (Γj h).first)
      by_cases e : Q.h k = c k
      · rw [e]; exact .refl rc
      · obtain ⟨e', je, eh⟩ := way_to_join (way_mono (T.inn e) fun v h => (hR _ _).2 (.inl h)) rc
        exact je.tail eh (Rh hko)
  have f := Seven.fuel zi (enterh k (Rh hko) (way_of_join (G.symm uz) jh)) (RR ij kj ik)
  exact beside ik ij kj (fun v h => h.elim (fun h => RK h) fun h => RK h) (fun v a b => a.elim (fun a => RZ ij v a b) fun a => RZ kj v a b)
    (fun v => by simp only [addBoard]; omega) f

end Sext
end Seven
#print axioms Seven.Sext.Trio.second
