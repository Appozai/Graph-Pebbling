import SevenTrioWin

/-! # Three full groups: the two remaining plays
    `same_win`: `q₁ = q₂ = q₃` and the root is reached outside the lobes. `prime_win`: the root is not reached outside the
    lobes, and one group wins alone with its lobe, its `q` and its door. Both use that the two pairs of a group reach `q`. -/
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

namespace Lobes
theorem rest_rot (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) : L.rot.Rest = L.Rest := by
  funext v; unfold Rest; apply propext
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,by assumption,by assumption,by assumption⟩
theorem rest_flip (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) : L.flip.Rest = L.Rest := by
  funext v; unfold Rest; apply propext
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,by assumption,by assumption,by assumption⟩

theorem q_rest (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) : L.Rest q₁ := ⟨L.l₁.qS,L.l₁.uq,L.n₂₁,L.n₃₁⟩

/-- Passing through the second lobe. -/
theorem pass₂ (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) : Can G (onSet U₂ ⊞ single q₂ 2) (single g₂.d 1) :=
  pass L.t.two L.l₂.ex L.l₂.qr L.t.o₂.door L.l₂.nr L.l₂.nS L.l₂.ud ⟨_,L.l₂.ha⟩

theorem same_one (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) (e₂ : q₂ = q₁) (e₃ : q₃ = q₁)
    (Q : Can G (onSet U₁ ⊞ pr g₁) (single q₁ 2)) {v : V} (hv : L.Rest v) (vr : G.adj v r) (n₁ : v ≠ g₁.d) (n₂ : v ≠ g₂.d)
    (h : v = q₁ ∨ ∃ u, Join G (fun y => L.Rest y ∧ y ≠ r ∧ ¬ G.adj y r) q₁ u ∧ G.adj u v) : Win G r S g₁ g₂ g₃ := by
  classical
  have vn : v ≠ r := fun e => G.irrefl _ (e ▸ vr)
  have l₃ : Can G (onSet U₃ ⊞ pr g₃) (single q₁ 1 ⊞ single g₃.d 1) := e₃ ▸ L.leave₃
  have l₂ : Can G (onSet U₂ ⊞ single q₁ 2) (single g₂.d 1) := e₂ ▸ L.pass₂
  have w₂ : Can G (onSet U₂ ⊞ single q₁ 2 ⊞ single g₂.d 1) (single r 1) := Can.last L.t.o₂.dr (l₂.left _)
  let T : V → Prop := fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v
  have w : Can G (onSet T ⊞ single g₃.d 1 ⊞ single q₁ 1) (single r 1) := by
    rcases h with e | ⟨u,j,uv⟩
    · subst e
      have Tv : T v := ⟨⟨hv.1,vn,n₁,n₂,fun e => L.l₃.qd (e₃.trans e)⟩,hv.2⟩
      exact (Can.last vr (Can.refl _)).more fun x => by
        have := onSet_one Tv x; simp only [addBoard] at *; omega
    · let F : V → Prop := fun y => L.Rest y ∧ y ≠ r ∧ ¬ G.adj y r
      have nF : ¬ F v := fun h => h.2.2 vr
      have g := go j uv nF
      refine Can.last vr ((g.left (single v 1)).more fun x => ?_)
      have k : onSet F x + single v 1 x ≤ onSet T x + single g₃.d 1 x := by
        by_cases f : F x
        · have xv : x ≠ v := fun e => nF (e ▸ f)
          have tx : T x := ⟨⟨f.1.1,f.2.1,fun e => f.2.2 (e ▸ L.t.o₁.dr),fun e => f.2.2 (e ▸ L.t.o₂.dr),fun e => f.2.2 (e ▸ L.t.o₃.dr)⟩,f.1.2⟩
          simp only [onSet,single,if_pos f,if_pos tx,if_neg xv]; omega
        · by_cases xv : x = v
          · by_cases x₃ : x = g₃.d
            · simp only [onSet,single,if_neg f,if_pos xv,if_pos x₃]; omega
            · have tx : T x := by subst xv; exact ⟨⟨hv.1,vn,n₁,n₂,x₃⟩,hv.2⟩
              simp only [onSet,single,if_neg f,if_pos xv,if_pos tx]; omega
          · simp only [onSet,single,if_neg f,if_neg xv]; omega
      simp only [addBoard] at *
      show onSet F x + single q₁ 1 x + single v 1 x ≤ _
      omega
  refine L.rest₂.trans ?_
  have start : Can G (onSet (Od r S g₁ g₂ g₃) ⊞ single g₂.d 1 ⊞ (pr g₁ ⊞ pr g₃))
      (onSet T ⊞ onSet U₂ ⊞ single g₂.d 1 ⊞ (single q₁ 2 ⊞ (single q₁ 1 ⊞ single g₃.d 1))) := by
    refine ((Q.add l₃).add (Can.refl (onSet T ⊞ onSet U₂ ⊞ single g₂.d 1))).more (fun x => ?_) |>.less fun x => ?_
    · have : onSet U₁ x + onSet U₂ x + onSet U₃ x + onSet T x ≤ onSet (Od r S g₁ g₂ g₃) x := L.split x
      simp only [addBoard] at *
      omega
    · simp only [addBoard]; omega
  refine start.trans ((Can.both w w₂).more fun x => ?_)
  simp only [addBoard]; omega

/-- **All lobes hang at one site** and the root is reached from it outside the lobes: two wins. -/
theorem same_win (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) (e₂ : q₂ = q₁) (e₃ : q₃ = q₁)
    (Q₁ : Can G (onSet U₁ ⊞ pr g₁) (single q₁ 2)) (Q₂ : Can G (onSet U₂ ⊞ pr g₂) (single q₂ 2))
    (Q₃ : Can G (onSet U₃ ⊞ pr g₃) (single q₃ 2)) (reach : Join G L.Rest q₁ r) : Win G r S g₁ g₂ g₃ := by
  let F : V → Prop := fun y => L.Rest y ∧ y ≠ r ∧ ¬ G.adj y r
  obtain ⟨v,hv,vr,h⟩ : ∃ v, L.Rest v ∧ G.adj v r ∧ (v = q₁ ∨ ∃ u, Join G F q₁ u ∧ G.adj u v) := by
    by_cases a : G.adj q₁ r
    · exact ⟨q₁,L.q_rest,a,.inl rfl⟩
    · refine Classical.byContradiction fun n => ?_
      have Fq : F q₁ := ⟨L.q_rest,L.l₁.qr,a⟩
      have := reach.stay (X := Join G F q₁) (.refl Fq) fun u w hu uw hw => by
        have wr : w ≠ r := fun e => hu.last.2.2 (e ▸ uw)
        by_cases b : G.adj w r
        · exact absurd ⟨w,hw,b,.inr ⟨u,hu,uw⟩⟩ n
        · exact hu.tail uw ⟨hw,wr,b⟩
      exact this.last.2.1 rfl
  by_cases n₁ : v = g₁.d
  · refine Win.rot (L.rot.same_one (e₃.trans e₂.symm) e₂.symm Q₂ (v := v) (L.rest_rot ▸ hv) vr (n₁ ▸ L.t.p₁₂.dd) (n₁ ▸ L.t.p₁₃.dd) ?_)
    rw [L.rest_rot]; exact e₂ ▸ h
  · by_cases n₂ : v = g₂.d
    · refine Win.rot (Win.rot (L.rot.rot.same_one e₃.symm (e₂.trans e₃.symm) Q₃ (v := v) (by rw [L.rot.rest_rot,L.rest_rot]; exact hv) vr
        (n₂ ▸ L.t.p₂₃.dd) n₁ ?_))
      rw [L.rot.rest_rot,L.rest_rot]; exact e₃ ▸ h
    · exact L.same_one e₂ e₃ Q₁ hv vr n₁ n₂ h

/-- The third group wins alone, using its lobe, `q₃` and its door; a pair of the first group passes the second lobe. -/
theorem prime_core (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃)
    (s : Can G (onSet U₃ ⊞ single q₃ 1 ⊞ pr g₃) (single g₃.d 2)) (Q : Can G (onSet U₁ ⊞ pr g₁) (single q₁ 2))
    (oq : Od r S g₁ g₂ g₃ q₃) {v₀ u : V} (mv : Can G (single q₁ 2) (single v₀ 1))
    (j : Join G (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₃ v ∧ v ≠ q₃) v₀ u) (ud : G.adj u g₂.d) : Win G r S g₁ g₂ g₃ := by
  classical
  let F : V → Prop := fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₃ v ∧ v ≠ q₃
  have w₃ := s.trans (Can.move L.t.o₃.dr)
  have w : Can G (onSet F ⊞ (onSet U₁ ⊞ pr g₁) ⊞ single g₂.d 1) (single r 1) :=
    Can.last L.t.o₂.dr ((((Can.refl (onSet F)).add (Q.trans mv)).trans (go j ud fun h => h.1.2.2.2.1 rfl)).left _)
  refine L.rest₂.trans ((Can.both w w₃).more fun v => ?_)
  have k : onSet U₁ v + onSet U₃ v + onSet F v + single q₃ 1 v ≤ onSet (Od r S g₁ g₂ g₃) v := by
    have a₂ := L.d₁₃ v
    have b₁ := fun h : U₁ v => L.od₁ h
    have b₃ := fun h : U₃ v => L.od₃ h
    by_cases e : v = q₃
    · subst e
      simp [onSet,single,F,L.n₁₃,L.l₃.uq,oq]
    · simp only [onSet,single,F,if_neg e]
      by_cases c₁ : U₁ v <;> by_cases c₃ : U₃ v <;> by_cases c : Od r S g₁ g₂ g₃ v <;> simp_all
  simp only [addBoard] at *; omega

theorem prime_one (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃)
    (s : Can G (onSet U₃ ⊞ single q₃ 1 ⊞ pr g₃) (single g₃.d 2)) (Q : Can G (onSet U₁ ⊞ pr g₁) (single q₁ 2))
    (f₁ : ∀ v, Join G L.Rest q₁ v → ¬ G.adj v r) (f₂ : ∀ v, Join G L.Rest q₂ v → ¬ G.adj v r)
    (f₃ : ∀ v, Join G L.Rest q₃ v → ¬ G.adj v r) (ne : q₁ ≠ q₃ → q₂ ≠ q₃) : Win G r S g₁ g₂ g₃ := by
  let F : V → Prop := fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U₁ v ∧ ¬ U₃ v ∧ v ≠ q₃
  let O' : V → Prop := fun v => L.Rest v ∧ v ≠ q₃
  have r₂ : L.Rest q₂ := L.rest_flip ▸ L.flip.q_rest
  have r₃ : L.Rest q₃ := by have := L.rot.rot.q_rest; rwa [L.rot.rest_rot,L.rest_rot] at this
  -- what is joined to a `q` outside the lobes is an odd site
  have od : ∀ q v, q ≠ r → (∀ v, Join G L.Rest q v → ¬ G.adj v r) → Join G L.Rest q v → Od r S g₁ g₂ g₃ v := by
    intro q v qr f j
    have vr : v ≠ r := by
      intro e
      cases j with
      | refl p => exact qr e
      | tail j a p => exact f _ j (e ▸ a)
    exact ⟨j.last.1,vr,fun e => f v j (e ▸ L.t.o₁.dr),fun e => f v j (e ▸ L.t.o₂.dr),fun e => f v j (e ▸ L.t.o₃.dr)⟩
  have oq := od q₃ q₃ L.l₃.qr f₃ (.refl r₃)
  have inF : ∀ q v, q ≠ r → (∀ v, Join G L.Rest q v → ¬ G.adj v r) → Join G O' q v → F v := fun q v qr f j =>
    have k := j.mono (Q := L.Rest) fun x h => h.1
    ⟨od q v qr f k,j.last.1.2.1,j.last.1.2.2.2,j.last.2⟩
  have U₂F : ∀ v, U₂ v → F v := fun v h => ⟨L.od₂ h,fun k => L.d₁₂ v k h,L.d₂₃ v h,fun e => L.n₂₃ (e ▸ h)⟩
  -- through the second lobe
  obtain ⟨t,jt,tq⟩ := reach_exit L.t.two L.l₂.ex.swap L.t.o₂.door L.l₂.nr L.l₂.nS L.l₂.ha
  obtain ⟨u,ju,ud⟩ := reach_exit L.t.two L.l₂.ex L.l₂.qr L.l₂.nr L.l₂.nS jt.last
  have thr : Join G F t u := ju.mono U₂F
  by_cases e₁ : q₁ = q₃
  · by_cases e₂ : q₂ = q₃
    · exact L.prime_core s Q oq (Can.move (G.symm ((e₂.trans e₁.symm) ▸ tq))) thr ud
    · -- a neighbour of `q₃` joined to `q₂`
      have O₂ : O' q₂ := ⟨r₂,e₂⟩
      obtain ⟨x,y,hx,hy,xy,yd,yS⟩ := L.t.two (fun v => U₂ v ∨ Join G O' q₂ v) g₂.d L.t.o₂.door ⟨_,.inl L.l₂.ha⟩
        (fun h => h.elim L.l₂.nr fun h => (inF q₂ r L.l₂.qr f₂ h).1.2.1 rfl) (fun v h => h.elim (L.l₂.nS v) fun h => h.last.1.1)
      rcases hx with hx | hx
      · rcases L.l₂.ex x y hx xy (fun k => hy (.inl k)) yS with e | e
        · exact absurd (.inr (by rw [e]; exact .refl O₂)) hy
        · exact absurd e yd
      · have far : ∀ g : Grp V, G.adj g.d r → x ≠ g.d := fun g a e =>
          f₂ x (hx.mono fun x h => h.1) (e ▸ a)
        have y₃ : y = q₃ := Classical.byContradiction fun n => by
          have n₁ : ¬ U₁ y := fun k => by
            rcases L.l₁.ex y x k (G.symm xy) hx.last.1.2.1 hx.last.1.1 with e | e
            · exact hx.last.2 (e.trans e₁)
            · exact far g₁ L.t.o₁.dr e
          have n₃ : ¬ U₃ y := fun k => by
            rcases L.l₃.ex y x k (G.symm xy) hx.last.1.2.2.2 hx.last.1.1 with e | e
            · exact hx.last.2 e
            · exact far g₃ L.t.o₃.dr e
          exact hy (.inr (hx.tail xy ⟨⟨yS,n₁,fun k => hy (.inl k),n₃⟩,n⟩))
        have j₀ : Join G F x q₂ := (Join.grow (Q := F) hx fun v h => inF q₂ v L.l₂.qr f₂ h).symm
        refine L.prime_core s Q oq (Can.move (v := x) (G.symm ((y₃.trans e₁.symm) ▸ xy))) ?_ ud
        exact (j₀.tail (G.symm tq) (U₂F t jt.last)).trans thr
  · have e₂ := ne e₁
    have O₁ : O' q₁ := ⟨L.q_rest,e₁⟩
    have j₀ : Join G O' q₁ q₂ := Classical.byContradiction fun nj => by
      refine L.l₁.stuck (W := fun v => U₁ v ∨ Join G O' q₁ v) (x := q₃) L.m₁ L.t.two L.t.sr L.t.o₁ (fun v h => .inl h) ?_ ?_ ?_
        L.l₃.qr (.inr (.refl O₁))
      · exact fun h => h.elim L.l₁.nr fun h => (inF q₁ r L.l₁.qr f₁ h).1.2.1 rfl
      · exact fun v h => h.elim (L.l₁.nS v) fun h => h.last.1.1
      · rintro x y (hx | hx) xy hy yS
        · rcases L.l₁.ex x y hx xy (fun k => hy (.inl k)) yS with e | e
          · exact absurd (.inr (by rw [e]; exact .refl O₁)) hy
          · exact .inr e
        · left
          have far : ∀ g : Grp V, G.adj g.d r → x ≠ g.d := fun g a e =>
            f₁ x (hx.mono fun x h => h.1) (e ▸ a)
          refine Classical.byContradiction fun n => ?_
          have n₂ : ¬ U₂ y := fun k => by
            rcases L.l₂.ex y x k (G.symm xy) hx.last.1.2.2.1 hx.last.1.1 with e | e
            · exact nj (e ▸ hx)
            · exact far g₂ L.t.o₂.dr e
          have n₃ : ¬ U₃ y := fun k => by
            rcases L.l₃.ex y x k (G.symm xy) hx.last.1.2.2.2 hx.last.1.1 with e | e
            · exact hx.last.2 e
            · exact far g₃ L.t.o₃.dr e
          exact hy (.inr (hx.tail xy ⟨⟨yS,fun k => hy (.inl k),n₂,n₃⟩,n⟩))
    refine L.prime_core s Q oq (v₀ := q₁) (Can.of_le fun v => ?_) ?_ ud
    · have := single_two q₁ v; omega
    · exact ((Join.grow (Q := F) j₀ fun v h => inF q₁ v L.l₁.qr f₁ h).tail (G.symm tq) (U₂F t jt.last)).trans thr

/-- **Prime lobe**: two wins. -/
theorem prime_win (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃)
    (s : Can G (onSet U₃ ⊞ single q₃ 1 ⊞ pr g₃) (single g₃.d 2)) (Q₁ : Can G (onSet U₁ ⊞ pr g₁) (single q₁ 2))
    (Q₂ : Can G (onSet U₂ ⊞ pr g₂) (single q₂ 2))
    (f₁ : ∀ v, Join G L.Rest q₁ v → ¬ G.adj v r) (f₂ : ∀ v, Join G L.Rest q₂ v → ¬ G.adj v r)
    (f₃ : ∀ v, Join G L.Rest q₃ v → ¬ G.adj v r) : Win G r S g₁ g₂ g₃ := by
  by_cases e₁ : q₁ = q₃
  · exact L.prime_one s Q₁ f₁ f₂ f₃ fun h => absurd e₁ h
  · by_cases e₂ : q₂ = q₃
    · refine (L.flip.prime_one s Q₂ ?_ ?_ ?_ fun h => absurd e₂ h).flip <;> rw [rest_flip]
      · exact f₂
      · exact f₁
      · exact f₃
    · exact L.prime_one s Q₁ f₁ f₂ f₃ fun _ => e₂
end Lobes
end Seven.Tri
#print axioms Seven.Tri.Lobes.same_win
#print axioms Seven.Tri.Lobes.prime_win
