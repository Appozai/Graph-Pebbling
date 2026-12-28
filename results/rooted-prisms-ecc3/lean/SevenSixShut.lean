import SevenSixAway

/-! # Shape 6B, one part without an edge to the root: closed

    `thin`           : no way from `z` to the root: no set inside the part has two exits only.
    `Trio.free`      : so every arm reaches its site and `z` without its hub (`Trio.link_shut`: one unit on each).
    `Trio.no_way`    : a way from `z` to a door gives two wins.
    `Trio.shut_lose` : without such a way the three door weights contradict the price.
    `All.closed`     : all three groups in one part without an edge to the root always give two wins. -/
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
variable {C : Board V} {Q : Sext G r C} {i j k l m : Fin 3}

variable (Q)
/-- The odd sites outside the part. -/
def E (v : V) : Prop := Q.O v ∧ ¬ Q.K 0 v
variable {Q}

theorem open_of (A : Q.All) {S : V → Prop} {s : V} (hs : Q.K 0 s ∨ s = Q.z) (SO : ∀ v, S v → Q.O v ∨ v = Q.z) (w : Way G S r s) : Way G Q.E r Q.z := by
  obtain ⟨y, hy, w'⟩ := first_hit (T := fun v => Q.K 0 v ∨ v = Q.z) hs w.rev
  have w₂ : Way G Q.E r y := way_mono w'.rev fun v h => ⟨(SO v h.1).resolve_right fun e => h.2 (.inr e), fun k => h.2 (.inl k)⟩
  rcases hy with hy | hy
  · cases w₂ with
    | edge e => exact (A.nr y hy e).elim
    | step e hc _ => exact (hc.2 (hy.step e hc.1)).elim
  · exact hy ▸ w₂

/-- **No thin set.** -/
theorem thin (A : Q.All) (shut : ¬ Way G Q.E r Q.z) {S : V → Prop} {x p q : V} (hx : S x) (SK : ∀ v, S v → Q.K 0 v) (hp : Q.K 0 p ∨ p = Q.z) (hq : Q.K 0 q ∨ q = Q.z)
    (Sp : ¬ S p) (Sq : ¬ S q) (ex : ∀ a b, S a → G.adj a b → S b ∨ b = p ∨ b = q) : False := by
  have nr : ∀ {p}, (Q.K 0 p ∨ p = Q.z) → p ≠ r := fun h => h.elim (fun h => h.odd.1) fun h => h ▸ Q.zr
  have nS : ∀ {v}, ¬ Q.O v → ¬ S v := fun n h => n (SK _ h).odd
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have SO : ∀ v, (¬ S v ∧ v ≠ r ∧ v ≠ p ∧ v ≠ q ∧ v ≠ Q.d 0 ∧ v ≠ Q.d 1 ∧ v ≠ Q.d 2) → Q.O v ∨ v = Q.z := fun v h => by
    by_cases vz : v = Q.z
    · exact .inr vz
    · exact .inl ⟨h.2.1, vz, fun i => by
        rcases all i with e | e | e <;> subst e
        · exact h.2.2.2.2.1
        · exact h.2.2.2.2.2.1
        · exact h.2.2.2.2.2.2⟩
  rcases two_exits_way Q.up hx (nS Q.Or) (nr hp) (nr hq) (Q.dne 0) (Q.dne 1) (Q.dne 2) Sp Sq (nS (Q.Od 0)) (nS (Q.Od 1)) (nS (Q.Od 2)) ex with w | w
  · exact shut (open_of A hp SO w)
  · exact shut (open_of A hq SO w)

namespace Trio
variable {c : Fin 3 → V} (T : Q.Trio c)
include T

theorem L_exits {u v : V} (hu : Q.L l (c l) u) (e : G.adj u v) : Q.L l (c l) v ∨ v = Q.h l ∨ v = c l ∨ v = Q.z := by
  by_cases o : Q.O v
  · by_cases a : v = Q.h l
    · exact .inr (.inl a)
    · by_cases b : v = c l
      · exact .inr (.inr (.inl b))
      · exact .inl (hu.step e (hu.X.K.step e o) b a)
  · rcases Q.nO o with h | h | ⟨p, h⟩
    · exact (T.all.nr u hu.X.K (h ▸ e)).elim
    · exact .inr (.inr (.inr h))
    · by_cases pl : p = l
      · subst pl; exact (T.no_door hu (h ▸ e)).elim
      · exact ((T.sep l).off p pl u hu.X (h ▸ e)).elim

theorem free (shut : ¬ Way G Q.E r Q.z) (l : Fin 3) : T.Free l := by
  have Lh : ¬ Q.L l (c l) (Q.h l) := fun h => h.ne rfl
  have Lc : ¬ Q.L l (c l) (c l) := fun h => h.X.ne rfl
  have Lz : ¬ Q.L l (c l) Q.z := fun h => Q.Oz h.X.K.odd
  refine Classical.byContradiction fun no => ?_
  refine thin T.all shut (S := Q.L l (c l)) (p := Q.h l) (q := Q.z) (T.ownL (Q.ownA l)) (fun v h => h.X.K) (.inl (T.all.hub l)) (.inr rfl) Lh Lz fun a b ha e => ?_
  rcases T.L_exits ha e with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · by_cases hc : Q.h l = c l
    · exact .inr (.inl (h.trans hc.symm))
    · exact (no ⟨hc, a, ha, h ▸ e⟩).elim
  · exact .inr (.inr h)

theorem link_shut (shut : ¬ Way G Q.E r Q.z) (l : Fin 3) : Can G (onSet (Q.L l (c l)) ⊞ Q.u l) (single Q.z 1 ⊞ single (c l) 1) := by
  have co := (T.sep l).kc.odd
  have zc : Q.z ≠ c l := fun e => Q.Oz (e ▸ co)
  refine (link_or_cut (fun x o => T.ownL o) (fun h => Q.Oz h.X.K.odd) (fun h => h.X.ne rfl) (fun h => Q.Or h.X.K.odd) zc Q.zr co.1).resolve_right ?_
  rintro ⟨R, q, RL, ⟨x, ox, hx⟩, Rq, hq, clo, _⟩
  refine thin T.all shut (S := R) (p := Q.h l) (q := q) hx (fun v h => (RL v h).X.K) (.inl (T.all.hub l)) ?_ (fun h => (RL _ h).ne rfl) Rq fun a b ha e => ?_
  · rcases hq with h | h | h
    · exact .inr h
    · exact .inl (h ▸ (T.sep l).kc)
    · exact .inl h.X.K
  · rcases T.L_exits (RL a ha) e with h | h | h | h
    · exact (clo a b ha e (.inl h)).imp id .inr
    · exact .inr (.inl h)
    · exact (clo a b ha e (.inr (.inr h))).imp id .inr
    · exact (clo a b ha e (.inr (.inl h))).imp id .inr

/-- **No way from `z` to a door.** -/
theorem no_way (shut : ¬ Way G Q.E r Q.z) (l : Fin 3) : ¬ Way G (fun v => Q.Hot l v ∨ Q.E v) (Q.d l) Q.z := fun w => by
  obtain ⟨i, k, ik, il, kl⟩ := others l
  have F := T.free shut l
  have hotK : ∀ {v}, Q.Hot l v → Q.K 0 v ∧ v ≠ Q.h l := fun ⟨_, j, _⟩ => j.first
  have coldL : ∀ {v}, Q.L l (c l) v → ¬ Q.Hot l v := fun {v} hv hot => by
    have back : ∀ {x}, Q.Own l x → Join G (fun v => Q.X l (c l) v ∧ v ≠ Q.h l) x v → False := fun ox jx =>
      F.own ox (by obtain ⟨t, jt, td⟩ := hot; exact ⟨t, (jx.mono fun v h => ⟨h.1.K, h.2⟩).trans jt, td⟩)
    exact hv.elim (back (Q.ownA l)) (back (Q.ownB l))
  -- one pair of `l` walks to `z`, the other pays the door
  obtain ⟨u, hu, uz⟩ : ∃ u, Q.L l (c l) u ∧ G.adj u Q.z := Classical.byContradiction fun no => by
    refine thin T.all shut (S := Q.L l (c l)) (p := Q.h l) (q := c l) (T.ownL (Q.ownA l)) (fun v h => h.X.K) (.inl (T.all.hub l)) (.inl (T.sep l).kc)
      (fun h => h.ne rfl) (fun h => h.X.ne rfl) fun a b ha e => ?_
    rcases T.L_exits ha e with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (no ⟨a, ha, h ▸ e⟩).elim
  obtain ⟨x, ox, wx⟩ := hu.go uz
  obtain ⟨y, oy, sum⟩ := ox.other
  have p₁ := par (S := Q.L i (c i)) (T := Q.L l (c l)) (fun v a b => T.apart il b.X a.X) (T.link_shut shut i) (way_send wx fun h => Q.Oz h.X.K.odd)
  have wd := way_send w fun h => h.elim (fun h => Q.Od l (hotK h).1.odd) fun h => Q.Od l h.1
  have p₂ : Can G (onSet (fun v => (Q.Hot l v ∨ Q.E v) ∨ v = Q.h l) ⊞ (single Q.z 2 ⊞ single y 2)) (single r 1) :=
    Q.feedd oy (fun h => h.elim (fun h => (hotK h).2 rfl) fun h => h.2 (T.all.hub l)) wd
  have hX := F.hub_arm
  have p₃ := par (fun v a b => ?_) (T.unit_win ik) p₂
  · have p₄ : Can G (onSet (fun v => (T.K0 v ∨ Q.X k (c k) v) ∨ (Q.Hot l v ∨ Q.E v) ∨ v = Q.h l) ⊞ ((Q.u k ⊞ single y 2) ⊞ ((single Q.z 1 ⊞ single (c i) 1) ⊞ single Q.z 1)))
        (single r 1 ⊞ single r 1) := p₃.more fun v => by
      have : single Q.z 2 v = single Q.z 1 v + single Q.z 1 v := by simp only [single]; split <;> rfl
      simp only [addBoard, this]; omega
    have f := Seven.fuel p₁ p₄ fun v a b => ?_
    · refine T.all.no (Q.finish ik il kl (fun v h => ?_) (fun v => ?_) f)
      · rcases h with (h | h) | (h | h) | (h | h) | h
        · exact h.X.K.odd
        · exact h.X.K.odd
        · exact h.1.odd
        · exact h.K.odd
        · exact (hotK h).1.odd
        · exact h.1
        · exact h ▸ Q.Oh l
      · have := sum v; simp only [addBoard]; omega
    · rcases a with a | a <;> rcases b with (b | b) | (b | b) | b
      · exact b.2 i a.X
      · exact T.apart ik b a.X
      · exact F.cold (F.arm il a.X) b
      · exact b.2 a.X.K
      · exact T.hubout il.symm (b ▸ a.X)
      · exact b.2 l a.X
      · exact T.apart kl a.X b
      · exact coldL a b
      · exact b.2 a.X.K
      · exact a.ne b
  · rcases a with a | a <;> rcases b with (b | b) | b
    · exact F.cold (F.mid a) b
    · exact b.2 a.1
    · exact a.2 l (b ▸ hX)
    · exact F.cold (F.arm kl a) b
    · exact b.2 a.K
    · exact T.hubout kl.symm (b ▸ a)

/-- **The price of three door weights.** -/
theorem shut_lose (shut : ¬ Way G Q.E r Q.z) : False := by
  have ij : (0 : Fin 3) ≠ 1 := by decide
  have ox := Q.ownA 1
  obtain ⟨W, hW⟩ : ∃ W : V → Prop, ∀ v, W v ↔ Q.E v ∧ Way G Q.E v Q.z := ⟨_, fun _ => Iff.rfl⟩
  have WO : ∀ v, W v → Q.O v ∧ ¬ Q.K 0 v := fun v h => ((hW v).1 h).1
  refine price_play Q.up (Load Q 0 (Q.a 1)) (T.Blank 1) (T.blank_root 1) (by have := T.blank_few 1; rw [load_mass]; omega) (load_root ox)
    (fun B => ∀ l, tot G (T.phi W 1 l) B ≤ 7) (fun l => phi_start (T.free shut l) W ij ox) ?_
  intro B u v ph e ur two
  have hu : Q.K 0 u ∨ u = Q.z ∨ W u := Classical.byContradiction fun no => by
    have nk : ¬ Q.K 0 u := fun h => no (.inl h)
    by_cases o : Q.O u
    · have le := tot_le (G := G) (T.phi W 1 0) B u
      have := ph 0
      rw [phi_out _ o nk fun h => no (.inr (.inr h))] at le; omega
    · rcases Q.nO o with h | h | ⟨l, h⟩
      · exact ur h
      · exact no (.inr (.inl h))
      · have le := tot_le (G := G) (T.phi W 1 l) B u
        have := ph l
        subst h; rw [phi_d] at le; omega
  have go : ∀ {S : V → Prop} {t}, (∀ v, Q.E v → S v) → (u = Q.z ∨ W u) → G.adj u t → Way G S t Q.z := fun {S t} ES h e' => by
    rcases h with h | h
    · subst h; exact .edge e'
    · exact (way_mono ((hW u).1 h).2 ES).snoc (ES u ((hW u).1 h).1) e'
  have vr : v ≠ r := fun h => by
    subst h
    rcases hu with h | h
    · exact T.all.nr u h e
    · exact shut (go (fun v h => h) h e)
  refine ⟨vr, fun l => ?_⟩
  have s := phi_step (T.free shut l) (j := 1) WO e (hu.imp id fun h => ⟨h, fun h' => T.no_way shut l (go (fun v h => .inr h) h (h' ▸ e)), fun hot => ?_, fun o nk => (hW v).2 ⟨⟨o, nk⟩, go (fun v h => h) h e⟩⟩) vr two (B v)
  · have h := tot_hop (T.phi W 1 l) B e
    have := ph l
    omega
  · obtain ⟨t, jt, td⟩ := hot
    have w := go (S := fun v => Q.Hot l v ∨ Q.E v) (fun v h => .inr h) h e
    have jh : Join G (fun v => Q.Hot l v ∨ Q.E v) v t := (Join.in_comp jt (.refl jt.first)).mono fun a ha => .inl ⟨t, (ha.symm).trans jt, td⟩
    exact T.no_way shut l ((way_ext w jh).snoc jh.last td)

end Trio

/-- A separator away from `z` may be taken at the hub, or the arm reaches it without the hub. -/
theorem pick (A : Q.All) (l : Fin 3) (al : ∃ c, Q.Sep l c ∧ ∀ u, Q.X l c u → ¬ G.adj u Q.z) :
    ∃ c, Q.Sep l c ∧ (∀ u, Q.X l c u → ¬ G.adj u Q.z) ∧ (Q.h l = c ∨ ∃ s, Q.L l c s ∧ G.adj s c) := by
  obtain ⟨c, sc, hc⟩ := al
  by_cases e : Q.h l = c
  · exact ⟨c, sc, hc, .inl e⟩
  by_cases h : ∃ s, Q.L l c s ∧ G.adj s c
  · exact ⟨c, sc, hc, .inr h⟩
  have own : ∀ {x}, Q.Own l x → Q.L l c x := fun {x} o => by
    have hx := sc.own A o
    rcases o with e | e
    · subst e; exact .inl (.refl ⟨hx, (Q.ownA l).ne_hub l⟩)
    · subst e; exact .inr (.refl ⟨hx, (Q.ownB l).ne_hub l⟩)
  have sub : ∀ u, Q.X l (Q.h l) u → Q.L l c u := fun u hu => by
    have go : ∀ {x}, Q.Own l x → Join G (fun v => Q.K 0 v ∧ v ≠ Q.h l) x u → Q.L l c u := fun ox j =>
      j.stay (X := Q.L l c) (own ox) fun a b ha e' hb => ha.step e' hb.1 (fun e'' => h ⟨a, ha, e'' ▸ e'⟩) hb.2
    exact hu.elim (go (Q.ownA l)) (go (Q.ownB l))
  exact ⟨Q.h l, ⟨A.hub l, fun e => (Q.ownA l).ne_hub l e.symm, fun e => (Q.ownB l).ne_hub l e.symm, fun i il u hu => sc.off i il u (sub u hu).X⟩,
    fun u hu => hc u (sub u hu).X, .inl rfl⟩

/-- **All three groups in one part without an edge to the root: closed.** -/
theorem All.closed (A : Q.All) : False := by
  classical
  by_cases opn : Way G Q.E r Q.z
  · have ch : ∀ l : Fin 3, ∃ c, Q.Sep l c ∧ ((∃ c, Q.Sep l c ∧ ∀ u, Q.X l c u → ¬ G.adj u Q.z) →
        (∀ u, Q.X l c u → ¬ G.adj u Q.z) ∧ (Q.h l = c ∨ ∃ s, Q.L l c s ∧ G.adj s c)) := fun l => by
      by_cases al : ∃ c, Q.Sep l c ∧ ∀ u, Q.X l c u → ¬ G.adj u Q.z
      · obtain ⟨c, h₁, h₂, h₃⟩ := pick A l al; exact ⟨c, h₁, fun _ => ⟨h₂, h₃⟩⟩
      · obtain ⟨c, h⟩ := A.sep l; exact ⟨c, h, fun h' => absurd h' al⟩
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice ch
    have T : Q.Trio c := ⟨A, fun l => (hc l).1⟩
    have al2 : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → (∃ c, Q.Sep i c ∧ ∀ u, Q.X i c u → ¬ G.adj u Q.z) → (∃ c, Q.Sep j c ∧ ∀ u, Q.X j c u → ¬ G.adj u Q.z) → False := by
      intro i j k ij ik jk hi hj
      have f : ∀ l, (Q.h l = c l ∨ ∃ s, Q.L l (c l) s ∧ G.adj s (c l)) → Q.h l = c l ∨ T.Free l := fun l h => by
        by_cases e : Q.h l = c l
        · exact .inl e
        · exact .inr ⟨e, h.resolve_left e⟩
      exact T.two_alpha ij ik jk (f i ((hc i).2 hi).2) (f j ((hc j).2 hj).2) ((hc i).2 hi).1 ((hc j).2 hj).1
    have touch : ∀ {l}, ¬ (∃ c, Q.Sep l c ∧ ∀ u, Q.X l c u → ¬ G.adj u Q.z) → ∀ c', Q.Sep l c' → ∃ u, Q.X l c' u ∧ G.adj u Q.z := fun {l} n c' s =>
      Classical.byContradiction fun no => n ⟨c', s, fun u hu e => no ⟨u, hu, e⟩⟩
    have be2 : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ¬ (∃ c, Q.Sep i c ∧ ∀ u, Q.X i c u → ¬ G.adj u Q.z) → ¬ (∃ c, Q.Sep j c ∧ ∀ u, Q.X j c u → ¬ G.adj u Q.z) → False :=
      fun {i j k} ij ik jk hi hj => T.two_beta ij ik jk (touch hi) (touch hj _ (T.sep j)) opn
    have n₀₁ : (0 : Fin 3) ≠ 1 := by decide
    have n₀₂ : (0 : Fin 3) ≠ 2 := by decide
    have n₁₂ : (1 : Fin 3) ≠ 2 := by decide
    by_cases h₀ : ∃ c, Q.Sep 0 c ∧ ∀ u, Q.X 0 c u → ¬ G.adj u Q.z <;>
      by_cases h₁ : ∃ c, Q.Sep 1 c ∧ ∀ u, Q.X 1 c u → ¬ G.adj u Q.z <;>
      by_cases h₂ : ∃ c, Q.Sep 2 c ∧ ∀ u, Q.X 2 c u → ¬ G.adj u Q.z
    · exact al2 n₀₁ n₀₂ n₁₂ h₀ h₁
    · exact al2 n₀₁ n₀₂ n₁₂ h₀ h₁
    · exact al2 n₀₂ n₀₁ n₁₂.symm h₀ h₂
    · exact be2 n₁₂ n₀₁.symm n₀₂.symm h₁ h₂
    · exact al2 n₁₂ n₀₁.symm n₀₂.symm h₁ h₂
    · exact be2 n₀₂ n₀₁ n₁₂.symm h₀ h₂
    · exact be2 n₀₁ n₀₂ n₁₂ h₀ h₁
    · exact be2 n₀₁ n₀₂ n₁₂ h₀ h₁
  · obtain ⟨c, T⟩ := A.trio
    exact T.shut_lose opn

end Sext
end Seven
#print axioms Seven.Sext.thin
#print axioms Seven.Sext.Trio.no_way
#print axioms Seven.Sext.Trio.shut_lose
#print axioms Seven.Sext.All.closed
