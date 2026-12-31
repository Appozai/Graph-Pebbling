import SevenLobe

/-! # Three full groups: the winning plays
    Three largest lobes, apart from each other. `strong_win`: a lobe whose two pairs both reach its door gives two wins.
    `cut`: with the third group neutral, two wins or a site cuts the `q`s of the first two lobes off from the root.
    `star`: if the root can be reached outside the lobes, those cuts force `q₁ = q₂ = q₃`; `same_win`: then two wins. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven.Tri
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {S : V → Prop}
open Ports

variable {g₁ g₂ g₃ : Grp V} {U₁ U₂ U₃ : V → Prop} {q₁ q₂ q₃ : V}

theorem Join.grow {P Q : V → Prop} {u v : V} (h : Join G P u v) (k : ∀ x, Join G P u x → Q x) : Join G Q u v := by
  induction h with
  | refl p => exact .refl (k _ (.refl p))
  | tail j a p ih => exact .tail ih a (k _ (.tail j a p))

/-- Largest lobes for the three groups, apart from each other. -/
structure Lobes (G : Graph V) (r : V) (S : V → Prop) (g₁ g₂ g₃ : Grp V) (U₁ U₂ U₃ : V → Prop) (q₁ q₂ q₃ : V) : Prop where
  t : Trio G r S g₁ g₂ g₃
  l₁ : Lobe G r S U₁ q₁ g₁
  l₂ : Lobe G r S U₂ q₂ g₂
  l₃ : Lobe G r S U₃ q₃ g₃
  m₁ : Top G r S U₁ g₁
  m₂ : Top G r S U₂ g₂
  m₃ : Top G r S U₃ g₃
  d₁₂ : ∀ v, U₁ v → ¬ U₂ v
  d₁₃ : ∀ v, U₁ v → ¬ U₃ v
  d₂₃ : ∀ v, U₂ v → ¬ U₃ v
  n₁₂ : ¬ U₁ q₂
  n₂₁ : ¬ U₂ q₁
  n₁₃ : ¬ U₁ q₃
  n₃₁ : ¬ U₃ q₁
  n₂₃ : ¬ U₂ q₃
  n₃₂ : ¬ U₃ q₂

namespace Lobes
theorem flip (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) : Lobes G r S g₂ g₁ g₃ U₂ U₁ U₃ q₂ q₁ q₃ :=
  ⟨L.t.flip,L.l₂,L.l₁,L.l₃,L.m₂,L.m₁,L.m₃,fun v a b => L.d₁₂ v b a,L.d₂₃,L.d₁₃,L.n₂₁,L.n₁₂,L.n₂₃,L.n₃₂,L.n₁₃,L.n₃₁⟩
theorem rot (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) : Lobes G r S g₂ g₃ g₁ U₂ U₃ U₁ q₂ q₃ q₁ :=
  ⟨L.t.rot,L.l₂,L.l₃,L.l₁,L.m₂,L.m₃,L.m₁,L.d₂₃,fun v a b => L.d₁₂ v b a,fun v a b => L.d₁₃ v b a,
    L.n₂₃,L.n₃₂,L.n₂₁,L.n₁₂,L.n₃₁,L.n₁₃⟩

variable (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃)
include L

theorem out₁ {x : V} (a : G.adj x r) : ¬ U₁ x := L.l₁.out L.t.o₁ L.t.sr a
theorem out₂ {x : V} (a : G.adj x r) : ¬ U₂ x := L.l₂.out L.t.o₂ L.t.sr a
theorem out₃ {x : V} (a : G.adj x r) : ¬ U₃ x := L.l₃.out L.t.o₃ L.t.sr a

theorem od₁ {v : V} (h : U₁ v) : Od r S g₁ g₂ g₃ v :=
  ⟨L.l₁.nS v h,fun e => L.l₁.nr (e ▸ h),fun e => L.out₁ L.t.o₁.dr (e ▸ h),fun e => L.out₁ L.t.o₂.dr (e ▸ h),
    fun e => L.out₁ L.t.o₃.dr (e ▸ h)⟩
theorem od₂ {v : V} (h : U₂ v) : Od r S g₁ g₂ g₃ v :=
  ⟨L.l₂.nS v h,fun e => L.l₂.nr (e ▸ h),fun e => L.out₂ L.t.o₁.dr (e ▸ h),fun e => L.out₂ L.t.o₂.dr (e ▸ h),
    fun e => L.out₂ L.t.o₃.dr (e ▸ h)⟩
theorem od₃ {v : V} (h : U₃ v) : Od r S g₁ g₂ g₃ v :=
  ⟨L.l₃.nS v h,fun e => L.l₃.nr (e ▸ h),fun e => L.out₃ L.t.o₁.dr (e ▸ h),fun e => L.out₃ L.t.o₂.dr (e ▸ h),
    fun e => L.out₃ L.t.o₃.dr (e ▸ h)⟩

theorem leave₁ : Can G (onSet U₁ ⊞ pr g₁) (single q₁ 1 ⊞ single g₁.d 1) :=
  fork_out L.t.two L.l₁.ex L.l₁.qr L.t.o₁.door L.l₁.nr L.l₁.nS L.l₁.uq L.l₁.ud L.l₁.qd L.l₁.ha L.l₁.hb
theorem leave₂ : Can G (onSet U₂ ⊞ pr g₂) (single q₂ 1 ⊞ single g₂.d 1) := L.flip.leave₁
theorem leave₃ : Can G (onSet U₃ ⊞ pr g₃) (single q₃ 1 ⊞ single g₃.d 1) := L.rot.rot.leave₁

/-- The board cut into the three lobes and the rest. -/
theorem split : leBoard (onSet U₁ ⊞ onSet U₂ ⊞ onSet U₃ ⊞ onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v))
    (onSet (Od r S g₁ g₂ g₃)) := fun v => by
  classical
  have a₁ := L.d₁₂ v; have a₂ := L.d₁₃ v; have a₃ := L.d₂₃ v
  have b₁ := fun h : U₁ v => L.od₁ h
  have b₂ := fun h : U₂ v => L.od₂ h
  have b₃ := fun h : U₃ v => L.od₃ h
  simp only [addBoard,onSet]
  by_cases c₁ : U₁ v <;> by_cases c₂ : U₂ v <;> by_cases c₃ : U₃ v <;> by_cases c : Od r S g₁ g₂ g₃ v <;> simp_all

/-- The second group made neutral. -/
theorem rest₂ : Can G (full r S g₁ g₂ g₃) (onSet (Od r S g₁ g₂ g₃) ⊞ single g₂.d 1 ⊞ (pr g₁ ⊞ pr g₃)) := by
  have h : Od r S g₁ g₂ g₃ g₂.h := by
    have := L.t.flip.odd_h; exact ⟨this.1,this.2.1,this.2.2.2.1,this.2.2.1,this.2.2.2.2⟩
  exact ((L.t.o₂.neutral h).left (pr g₁ ⊞ pr g₃)).more fun v => by simp only [full,addBoard]; omega

/-- **Strong lobe.** Both pairs of the third group reach their own door: two wins. -/
theorem strong_one (s : Can G (onSet U₃ ⊞ pr g₃) (single g₃.d 2)) (ne : q₁ ≠ g₃.d) : Win G r S g₁ g₂ g₃ := by
  let P : V → Prop := fun v => ¬ S v ∧ v ≠ r ∧ ¬ U₁ v ∧ ¬ U₃ v ∧ v ≠ g₃.d
  have Pq : P q₁ := ⟨L.l₁.qS,L.l₁.qr,L.l₁.uq,L.n₃₁,ne⟩
  have nP : ¬ P r := fun h => h.2.1 rfl
  by_cases h : ∃ v, Join G P q₁ v ∧ G.adj v r
  · obtain ⟨v,j,vr⟩ := h
    have w := go j vr nP
    have w₃ : Can G (onSet U₃ ⊞ pr g₃) (single r 1) := s.trans (Can.move L.t.o₃.dr)
    have w₁ : Can G (onSet U₁ ⊞ pr g₁ ⊞ (onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₃ v) ⊞ single g₂.d 1)) (single r 1) := by
      refine (L.leave₁.left _).trans (w.more fun v => ?_)
      have : onSet P v ≤ onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₃ v) v + single g₁.d 1 v + single g₂.d 1 v := by
        classical
        by_cases p : P v
        · by_cases e₁ : v = g₁.d
          · simp only [onSet,single,if_pos p,if_pos e₁]; omega
          · by_cases e₂ : v = g₂.d
            · simp only [onSet,single,if_pos p,if_pos e₂]; omega
            · have : Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₃ v := ⟨⟨p.1,p.2.1,e₁,e₂,p.2.2.2.2⟩,p.2.2.1,p.2.2.2.1⟩
              simp only [onSet,if_pos p,if_pos this]; omega
        · simp only [onSet,if_neg p]; omega
      simp only [addBoard]; omega
    refine L.rest₂.trans ((Can.both w₁ w₃).more fun v => ?_)
    have k : onSet U₁ v + onSet U₃ v + onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₃ v) v ≤ onSet (Od r S g₁ g₂ g₃) v := by
      classical
      have a₂ := L.d₁₃ v
      have b₁ := fun h : U₁ v => L.od₁ h
      have b₃ := fun h : U₃ v => L.od₃ h
      simp only [onSet]
      by_cases c₁ : U₁ v <;> by_cases c₃ : U₃ v <;> by_cases c : Od r S g₁ g₂ g₃ v <;> simp_all
    simp only [addBoard]; omega
  · have far : ∀ v, Join G P q₁ v → ¬ G.adj v r := fun v j a => h ⟨v,j,a⟩
    let X := Join G P q₁
    have key : ∀ u v, X u → G.adj u v → ¬ X v → ¬ S v → (U₁ v ∨ U₃ v ∨ v = g₃.d) := by
      intro u v hu uv hv vS
      refine Classical.byContradiction fun n => ?_
      obtain ⟨n₁,n⟩ := not_or.1 n
      obtain ⟨n₂,n₃⟩ := not_or.1 n
      exact hv (hu.tail uv ⟨vS,fun e => far u hu (e ▸ uv),n₁,n₂,n₃⟩)
    have nXd : ∀ g : Grp V, G.adj g.d r → ¬ X g.d := fun g a j => far _ j a
    by_cases hq : X q₃
    · -- the first and the third group are behind their own doors
      refine Win.rot (Win.rot (L.t.rot.rot.behind (U := fun v => U₁ v ∨ X v ∨ U₃ v) (.inr (.inr L.l₃.ha)) (.inr (.inr L.l₃.hb))
        (.inl L.l₁.ha) (.inl L.l₁.hb) ?_ ?_ ?_))
      · rintro (h | h | h)
        · exact L.l₁.nr h
        · exact nP h.last
        · exact L.l₃.nr h
      · rintro v (h | h | h)
        · exact L.l₁.nS v h
        · exact h.last.1
        · exact L.l₃.nS v h
      · rintro u v (h | h | h) uv nv vS
        · rcases L.l₁.ex u v h uv (fun k => nv (.inl k)) vS with e | e
          · exact absurd (.inr (.inl (e ▸ Join.refl Pq))) nv
          · exact .inr e
        · rcases key u v h uv (fun k => nv (.inr (.inl k))) vS with e | e | e
          · exact absurd (.inl e) nv
          · exact absurd (.inr (.inr e)) nv
          · exact .inl e
        · rcases L.l₃.ex u v h uv (fun k => nv (.inr (.inr k))) vS with e | e
          · exact absurd (.inr (.inl (e ▸ hq))) nv
          · exact .inl e
    · -- a larger lobe for the first group
      refine (L.l₁.stuck (W := fun v => U₁ v ∨ X v) (x := g₃.d) L.m₁ L.t.two L.t.sr L.t.o₁ (fun v h => .inl h) ?_ ?_ ?_
        L.t.o₃.door (.inr (.refl Pq))).elim
      · rintro (h | h)
        · exact L.l₁.nr h
        · exact nP h.last
      · rintro v (h | h)
        · exact L.l₁.nS v h
        · exact h.last.1
      · rintro u v (h | h) uv nv vS
        · rcases L.l₁.ex u v h uv (fun k => nv (.inl k)) vS with e | e
          · exact absurd (.inr (e ▸ Join.refl Pq)) nv
          · exact .inr e
        · rcases key u v h uv (fun k => nv (.inr k)) vS with e | e | e
          · exact absurd (.inl e) nv
          · rcases L.l₃.ex v u e (G.symm uv) h.last.2.2.2.1 h.last.1 with k | k
            · exact absurd (k ▸ h) hq
            · exact absurd k h.last.2.2.2.2
          · exact .inl e

theorem strong_win (s : Can G (onSet U₃ ⊞ pr g₃) (single g₃.d 2)) : Win G r S g₁ g₂ g₃ := by
  by_cases e₁ : q₁ = g₃.d
  · by_cases e₂ : q₂ = g₃.d
    · -- both other lobes send a pebble to the third door after its first win
      have w₃ : Can G (onSet U₃ ⊞ pr g₃) (single r 1) := s.trans (Can.move L.t.o₃.dr)
      have w : Can G (onSet U₁ ⊞ pr g₁ ⊞ (onSet U₂ ⊞ pr g₂)) (single r 1) :=
        Can.last L.t.o₃.dr ((L.leave₁.add L.leave₂).less fun v => by rw [e₁,e₂]; simp only [addBoard]; omega)
      refine (Can.both w w₃).more fun v => ?_
      have := L.split v
      simp only [full,addBoard] at *; omega
    · exact (L.flip.strong_one s e₂).flip
  · exact L.strong_one s e₁

/-- Sites outside the lobes. -/
def Rest (_ : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) (v : V) : Prop := ¬ S v ∧ ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v
end Lobes

/-- A set `A` of sites of `O` joining `p` to `q`, off the root, that is left in `O` only through `x`; if `s` is in it then `x`
    is `d` or not in `O`. -/
structure Cutt (G : Graph V) (r : V) (O : V → Prop) (p q s d : V) (A : V → Prop) (x : V) : Prop where
  sub : ∀ v, A v → O v
  nr : ¬ A r
  far : ∀ v, A v → ¬ G.adj v r
  j : Join G A p q
  nx : ¬ A x
  ex : ∀ u v, A u → G.adj u v → O v → A v ∨ v = x
  s : A s → x = d ∨ ¬ O x

theorem Cutt.swap {O : V → Prop} {p q s d x : V} {A : V → Prop} (c : Cutt G r O p q s d A x) : Cutt G r O q p s d A x :=
  ⟨c.sub,c.nr,c.far,c.j.symm,c.nx,c.ex,c.s⟩

/-- `Cutless` says that a set with only one way out does not exist; this one has the ways out `x` and `q₁`'s place. -/
theorem Lobes.cut_in (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) {R : V → Prop} (nR : ¬ R r) (far : ∀ u, R u → ¬ G.adj u r)
    (h₂ : R q₂) (h₁ : ¬ R q₁) (ex : ∀ u v, R u → ¬ U₁ u → ¬ U₂ u → G.adj u v → ¬ S v → ¬ U₁ v → ¬ U₂ v → R v ∨ v = q₁) : False := by
  refine L.l₂.stuck (W := fun v => U₂ v ∨ (R v ∧ ¬ S v ∧ ¬ U₁ v ∧ ¬ U₂ v)) (x := q₁) L.m₂ L.t.two L.t.sr L.t.o₂ (fun v h => .inl h)
    ?_ ?_ ?_ L.l₁.qr (.inr ⟨h₂,L.l₂.qS,L.n₁₂,L.l₂.uq⟩)
  · rintro (h | h)
    · exact L.l₂.nr h
    · exact nR h.1
  · rintro v (h | h)
    · exact L.l₂.nS v h
    · exact h.2.1
  · rintro u v (h | h) uv nv vS
    · rcases L.l₂.ex u v h uv (fun k => nv (.inl k)) vS with e | e
      · exact absurd (.inr (e ▸ ⟨h₂,L.l₂.qS,L.n₁₂,L.l₂.uq⟩)) nv
      · exact .inr e
    · left
      have n₂ : ¬ U₂ v := fun k => nv (.inl k)
      have n₁ : ¬ U₁ v := fun k => by
        rcases L.l₁.ex v u k (G.symm uv) h.2.2.1 h.2.1 with e | e
        · exact h₁ (e ▸ h.1)
        · exact far u h.1 (e ▸ L.t.o₁.dr)
      rcases ex u v h.1 h.2.2.1 h.2.2.2 uv vS n₁ n₂ with e | e
      · exact absurd (.inr ⟨e,vS,n₁,n₂⟩) nv
      · exact e

open Classical in
/-- **Cut.** The third group neutral, the other two fork: two wins, or `q₁` and `q₂` are cut off from the root by one site. -/
theorem Lobes.cut (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) :
    Win G r S g₁ g₂ g₃ ∨ q₁ = q₂ ∨ ∃ A x, Cutt G r (Lobes.Rest L) q₁ q₂ q₃ g₃.d A x := by
  by_cases eq : q₁ = q₂
  · exact .inr (.inl eq)
  let P : V → Prop := fun v => ¬ S v ∧ v ≠ r ∧ ¬ U₁ v ∧ ¬ U₂ v
  have P₁ : P q₁ := ⟨L.l₁.qS,L.l₁.qr,L.l₁.uq,L.n₂₁⟩
  have P₂ : P q₂ := ⟨L.l₂.qS,L.l₂.qr,L.n₁₂,L.l₂.uq⟩
  have nP : ¬ P r := fun h => h.2.1 rfl
  let B := onSet P ⊞ (single q₁ 1 ⊞ single q₂ 1)
  have start : Can G (full r S g₁ g₂ g₃) B := by
    have n := L.rot.rest₂
    refine (n.more (B := full r S g₁ g₂ g₃) ?_).trans (((L.leave₁.add L.leave₂).left
      (onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₂ v) ⊞ single g₃.d 1)).more ?_ |>.less ?_)
    · intro v
      have : Od r S g₂ g₃ g₁ = Od r S g₁ g₂ g₃ := by
        funext v; unfold Od; apply propext
        constructor <;> rintro ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,by assumption,by assumption,by assumption⟩
      simp only [full,addBoard,this]; omega
    · intro v
      have : Od r S g₂ g₃ g₁ = Od r S g₁ g₂ g₃ := by
        funext v; unfold Od; apply propext
        constructor <;> rintro ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,by assumption,by assumption,by assumption⟩
      rw [this]
      have k : onSet U₁ v + onSet U₂ v + onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₂ v) v ≤ onSet (Od r S g₁ g₂ g₃) v := by
        have a₂ := L.d₁₂ v
        have b₁ := fun h : U₁ v => L.od₁ h
        have b₂ := fun h : U₂ v => L.od₂ h
        simp only [onSet]
        by_cases c₁ : U₁ v <;> by_cases c₃ : U₂ v <;> by_cases c : Od r S g₁ g₂ g₃ v <;> simp_all
      simp only [addBoard]; omega
    · intro v
      have : onSet P v ≤ onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₂ v) v + single g₁.d 1 v + single g₂.d 1 v + single g₃.d 1 v := by
        by_cases p : P v
        · by_cases e₁ : v = g₁.d
          · simp only [onSet,single,if_pos p,if_pos e₁]; omega
          · by_cases e₂ : v = g₂.d
            · simp only [onSet,single,if_pos p,if_pos e₂]; omega
            · by_cases e₃ : v = g₃.d
              · simp only [onSet,single,if_pos p,if_pos e₃]; omega
              · have : Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₂ v := ⟨⟨p.1,p.2.1,e₁,e₂,e₃⟩,p.2.2.1,p.2.2.2⟩
                simp only [onSet,if_pos p,if_pos this]; omega
        · simp only [onSet,if_neg p]; omega
      simp only [B,addBoard]; omega
  have two₁ : 2 ≤ B q₁ := by simp [B,addBoard,onSet,single,P₁]; omega
  have two₂ : 2 ≤ B q₂ := by simp [B,addBoard,onSet,single,P₂]; omega
  have odd : ∀ v, P v → v ≠ q₁ → v ≠ q₂ → B v % 2 = 1 := fun v p a b => by simp [B,addBoard,onSet,single,p,a,b]
  have B0 : B r = 0 := by simp [B,addBoard,onSet,single,nP,Ne.symm L.l₁.qr,Ne.symm L.l₂.qr]
  rcases send_or_cut (G := G) B r 2 B0 with h | ⟨R,nR,far,few⟩
  · exact .inl (start.trans (Can.deliver.2 h))
  right; right
  have some_unit : R q₁ ∨ R q₂ := Classical.byContradiction fun h => by
    have := units_two (G := G) (B := B) eq (fun a => h (.inl a)) (fun a => h (.inr a)) two₁ two₂; omega
  have r₁ : R q₁ := Classical.byContradiction fun h₁ => by
    have h₂ := some_unit.resolve_left h₁
    have u := units_le (G := G) (B := B) h₁ 1 (by omega)
    refine L.cut_in nR far h₂ h₁ fun u v hu a₁ a₂ uv vS b₁ b₂ => Classical.byContradiction fun n => ?_
    obtain ⟨nv,ne⟩ := not_or.1 n
    have Pv : P v := ⟨vS,fun e => far u hu (e ▸ uv),b₁,b₂⟩
    have := card_one (G := G) (A := OddExit G B R) (a := v) ⟨nv,odd v Pv ne (fun e => nv (e ▸ h₂)),u,hu,uv⟩
    omega
  have r₂ : R q₂ := Classical.byContradiction fun h₂ => by
    have u := units_le (G := G) (B := B) h₂ 1 (by omega)
    refine L.flip.cut_in nR far r₁ h₂ fun u v hu a₁ a₂ uv vS b₁ b₂ => Classical.byContradiction fun n => ?_
    obtain ⟨nv,ne⟩ := not_or.1 n
    have Pv : P v := ⟨vS,fun e => far u hu (e ▸ uv),b₂,b₁⟩
    have := card_one (G := G) (A := OddExit G B R) (a := v) ⟨nv,odd v Pv (fun e => nv (e ▸ r₁)) ne,u,hu,uv⟩
    omega
  have nd : ∀ {d}, G.adj d r → ¬ R d := fun a h => far _ h a
  -- the site that closes `R`
  obtain ⟨x,Px,nx,ex⟩ : ∃ x, P x ∧ ¬ R x ∧ ∀ u v, R u → G.adj u v → P v → R v ∨ v = x := by
    by_cases some : ∃ y, P y ∧ OddExit G B R y
    · obtain ⟨y,Py,oy⟩ := some
      refine ⟨y,Py,oy.1,fun u v hu uv Pv => Classical.byContradiction fun n => ?_⟩
      obtain ⟨nv,ne⟩ := not_or.1 n
      have := card_two (G := G) (A := OddExit G B R) ne
        ⟨nv,odd v Pv (fun e => nv (e ▸ r₁)) (fun e => nv (e ▸ r₂)),u,hu,uv⟩ oy
      omega
    · refine ⟨g₃.d,⟨L.t.o₃.dS,L.t.o₃.door,L.out₁ L.t.o₃.dr,L.out₂ L.t.o₃.dr⟩,nd L.t.o₃.dr,fun u v hu uv Pv =>
        Classical.byContradiction fun n => ?_⟩
      obtain ⟨nv,ne⟩ := not_or.1 n
      exact some ⟨v,Pv,nv,odd v Pv (fun e => nv (e ▸ r₁)) (fun e => nv (e ▸ r₂)),u,hu,uv⟩
  let R' : V → Prop := fun v => R v ∧ P v
  have joined : Join G R' q₁ q₂ := Classical.byContradiction fun nj => by
    have h₀ : Join G R' q₁ q₁ := .refl ⟨r₁,P₁⟩
    refine L.l₁.stuck (W := fun v => U₁ v ∨ Join G R' q₁ v) (x := x) L.m₁ L.t.two L.t.sr L.t.o₁ (fun v h => .inl h) ?_ ?_ ?_ Px.2.1 (.inr h₀)
    · rintro (h | h)
      · exact L.l₁.nr h
      · exact nR h.last.1
    · rintro v (h | h)
      · exact L.l₁.nS v h
      · exact h.last.2.1
    · rintro u v (h | h) uv nv vS
      · rcases L.l₁.ex u v h uv (fun k => nv (.inl k)) vS with e | e
        · exact absurd (.inr (e ▸ h₀)) nv
        · exact .inr e
      · left
        have n₂ : ¬ U₂ v := fun k => by
          rcases L.l₂.ex v u k (G.symm uv) h.last.2.2.2.2 h.last.2.1 with e | e
          · exact nj (e ▸ h)
          · exact nd L.t.o₂.dr (e ▸ h.last.1)
        have Pv : P v := ⟨vS,fun e => far u h.last.1 (e ▸ uv),fun k => nv (.inl k),n₂⟩
        rcases ex u v h.last.1 uv Pv with e | e
        · exact absurd (.inr (h.tail uv ⟨e,Pv⟩)) nv
        · exact e
  refine ⟨fun v => R' v ∧ ¬ U₃ v,x,fun v h => ⟨h.1.2.1,h.1.2.2.2.1,h.1.2.2.2.2,h.2⟩,fun h => nR h.1.1,fun v h => far v h.1.1,
    joined.skip (q := q₃) L.n₃₁ L.n₃₂ ?_,fun h => nx h.1.1,?_,?_⟩
  · intro a b ha na ab ub
    rcases L.l₃.ex b a ub (G.symm ab) na ha.2.1 with e | e
    · exact e
    · exact absurd (e ▸ ha.1) (nd L.t.o₃.dr)
  · intro u v hu uv Ov
    have Pv : P v := ⟨Ov.1,fun e => far u hu.1.1 (e ▸ uv),Ov.2.1,Ov.2.2.1⟩
    rcases ex u v hu.1.1 uv Pv with e | e
    · exact .inl ⟨⟨e,Pv⟩,Ov.2.2.2⟩
    · exact .inr e
  · intro h
    refine Classical.byContradiction fun n => ?_
    obtain ⟨xd,xO⟩ := not_or.1 n
    have Ox := Classical.not_not.1 xO
    obtain ⟨a,_,aq⟩ := reach_exit L.t.two L.l₃.ex.swap L.t.o₃.door L.l₃.nr L.l₃.nS L.l₃.ha
    have Ua := (by assumption : Join G U₃ g₃.a a).last
    obtain ⟨b,jb,bd⟩ := reach_exit L.t.two L.l₃.ex L.l₃.qr L.l₃.nr L.l₃.nS Ua
    have P₃ : ∀ v, U₃ v → P v := fun v k => ⟨L.l₃.nS v k,fun e => L.l₃.nr (e ▸ k),fun e => L.d₁₃ v e k,fun e => L.d₂₃ v e k⟩
    have stepIn : ∀ u v, R u → G.adj u v → U₃ v → R v := fun u v hu uv k => by
      rcases ex u v hu uv (P₃ v k) with e | e
      · exact e
      · exact absurd (e ▸ k) Ox.2.2.2
    have Rb : R b := jb.stay (stepIn q₃ a h.1.1 (G.symm aq) Ua) stepIn
    rcases ex b g₃.d Rb bd ⟨L.t.o₃.dS,L.t.o₃.door,L.out₁ L.t.o₃.dr,L.out₂ L.t.o₃.dr⟩ with e | e
    · exact nd L.t.o₃.dr e
    · exact xd e.symm

section star
variable {O : V → Prop} {A₁ A₂ A₃ : V → Prop} {x₁ x₂ x₃ d₁ d₂ d₃ p : V}

theorem closed_away {X : V → Prop} (h : ∀ u v, X u → G.adj u v → O v → X v) (nr : ¬ X r) (hp : X p) : ¬ Join G O p r :=
  fun j => nr (j.stay hp h)

/-- Two cuts that each hold the third `q`. -/
theorem triv {p₁ q₁' s₁ p₂ q₂' s₂ : V} (c₁ : Cutt G r O p₁ q₁' s₁ d₁ A₁ x₁) (c₂ : Cutt G r O p₂ q₂' s₂ d₂ A₂ x₂) (h₁ : A₁ s₁) (h₂ : A₂ s₂)
    (a₁ : G.adj d₁ r) (a₂ : G.adj d₂ r) (ne : d₁ ≠ d₂) (p₁' : A₁ p) (p₂' : A₂ p) : ¬ Join G O p r := by
  rcases c₁.s h₁ with e₁ | e₁
  · rcases c₂.s h₂ with e₂ | e₂
    · refine closed_away (X := fun v => A₁ v ∧ A₂ v) ?_ (fun h => c₁.nr h.1) ⟨p₁',p₂'⟩
      intro u v hu uv hv
      rcases c₁.ex u v hu.1 uv hv with k₁ | k₁ <;> rcases c₂.ex u v hu.2 uv hv with k₂ | k₂
      · exact ⟨k₁,k₂⟩
      · exact absurd ((k₂.trans e₂) ▸ a₂) (c₁.far v k₁)
      · exact absurd ((k₁.trans e₁) ▸ a₁) (c₂.far v k₂)
      · exact absurd ((k₁.trans e₁).symm.trans (k₂.trans e₂)) ne
    · exact closed_away (fun u v hu uv hv => (c₂.ex u v hu uv hv).resolve_right fun e => e₂ (e ▸ hv)) c₂.nr p₂'
  · exact closed_away (fun u v hu uv hv => (c₁.ex u v hu uv hv).resolve_right fun e => e₁ (e ▸ hv)) c₁.nr p₁'

/-- Two cuts that do not hold the third `q`. -/
theorem cross (c₁ : Cutt G r O q₂ q₃ q₁ d₁ A₁ x₁) (c₂ : Cutt G r O q₁ q₃ q₂ d₂ A₂ x₂) (h₁ : ¬ A₁ q₁) (h₂ : ¬ A₂ q₂) :
    ¬ Join G O q₃ r := by
  have y₂ : A₁ x₂ := Classical.byContradiction fun n =>
    h₂ (c₁.j.symm.stay c₂.j.last fun a b ha ab hb => (c₂.ex a b ha ab (c₁.sub b hb)).resolve_right fun e => n (e ▸ hb))
  have y₁ : A₂ x₁ := Classical.byContradiction fun n =>
    h₁ (c₂.j.symm.stay c₁.j.last fun a b ha ab hb => (c₁.ex a b ha ab (c₂.sub b hb)).resolve_right fun e => n (e ▸ hb))
  refine closed_away (X := fun v => A₁ v ∨ A₂ v) ?_ (fun h => h.elim c₁.nr c₂.nr) (.inl c₁.j.last)
  rintro u v (h | h) uv hv
  · rcases c₁.ex u v h uv hv with e | e
    · exact .inl e
    · exact .inr (e ▸ y₁)
  · rcases c₂.ex u v h uv hv with e | e
    · exact .inr e
    · exact .inl (e ▸ y₂)

/-- **Star.** If one of the `q`s reaches the root outside the lobes, the three cuts force `q₁ = q₂ = q₃`. -/
theorem star (a₁ : G.adj d₁ r) (a₂ : G.adj d₂ r) (a₃ : G.adj d₃ r) (n₁₂ : d₁ ≠ d₂) (n₁₃ : d₁ ≠ d₃) (n₂₃ : d₂ ≠ d₃)
    (c₃ : q₁ = q₂ ∨ ∃ A x, Cutt G r O q₁ q₂ q₃ d₃ A x) (c₁ : q₂ = q₃ ∨ ∃ A x, Cutt G r O q₂ q₃ q₁ d₁ A x)
    (c₂ : q₃ = q₁ ∨ ∃ A x, Cutt G r O q₃ q₁ q₂ d₂ A x)
    (reach : Join G O q₁ r ∨ Join G O q₂ r ∨ Join G O q₃ r) : q₁ = q₂ ∧ q₂ = q₃ := by
  rcases c₁ with e₁ | ⟨A₁,x₁,c₁⟩ <;> rcases c₂ with e₂ | ⟨A₂,x₂,c₂⟩
  · exact ⟨e₂.symm.trans e₁.symm,e₁⟩
  · rcases c₃ with e₃ | ⟨A₃,x₃,c₃⟩
    · exact ⟨e₃,e₁⟩
    · subst e₁
      have j := c₂.j.mono c₂.sub
      have k : Join G O q₂ r := by
        rcases reach with h | h | h
        · exact j.trans h
        · exact h
        · exact h
      exact absurd k (triv c₂ c₃ c₂.j.first c₃.j.last a₂ a₃ n₂₃ c₂.j.first c₃.j.last)
  · rcases c₃ with e₃ | ⟨A₃,x₃,c₃⟩
    · exact ⟨e₃,e₃.symm.trans e₂.symm⟩
    · subst e₂
      have j := c₁.j.mono c₁.sub
      have k : Join G O q₃ r := by
        rcases reach with h | h | h
        · exact h
        · exact j.symm.trans h
        · exact h
      exact absurd k (triv c₁ c₃ c₁.j.last c₃.j.first a₁ a₃ n₁₃ c₁.j.last c₃.j.first)
  · rcases c₃ with e₃ | ⟨A₃,x₃,c₃⟩
    · subst e₃
      have j := c₁.j.mono c₁.sub
      have k : Join G O q₁ r := by
        rcases reach with h | h | h
        · exact h
        · exact h
        · exact j.trans h
      exact absurd k (triv c₁ c₂ c₁.j.first c₂.j.last a₁ a₂ n₁₂ c₁.j.first c₂.j.last)
    · have j₁ := c₁.j.mono c₁.sub
      have j₂ := c₂.j.mono c₂.sub
      have k₃ : Join G O q₃ r := by
        rcases reach with h | h | h
        · exact j₂.trans h
        · exact j₁.symm.trans h
        · exact h
      have k₁ := j₂.symm.trans k₃
      have k₂ := j₁.trans k₃
      by_cases h₁ : A₁ q₁ <;> by_cases h₂ : A₂ q₂ <;> by_cases h₃ : A₃ q₃
      · exact absurd k₃ (triv c₁ c₂ h₁ h₂ a₁ a₂ n₁₂ c₁.j.last c₂.j.first)
      · exact absurd k₃ (triv c₁ c₂ h₁ h₂ a₁ a₂ n₁₂ c₁.j.last c₂.j.first)
      · exact absurd k₂ (triv c₁ c₃ h₁ h₃ a₁ a₃ n₁₃ c₁.j.first c₃.j.last)
      · exact absurd k₁ (cross c₂ c₃.swap h₂ h₃)
      · exact absurd k₁ (triv c₂ c₃ h₂ h₃ a₂ a₃ n₂₃ c₂.j.last c₃.j.first)
      · exact absurd k₂ (cross c₃ c₁.swap h₃ h₁)
      · exact absurd k₃ (cross c₁ c₂.swap h₁ h₂)
      · exact absurd k₃ (cross c₁ c₂.swap h₁ h₂)
end star
end Seven.Tri
#print axioms Seven.Tri.Lobes.strong_win
#print axioms Seven.Tri.Lobes.cut
#print axioms Seven.Tri.star
