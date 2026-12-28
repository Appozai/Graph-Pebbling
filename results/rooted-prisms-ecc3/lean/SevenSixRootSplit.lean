import SevenSixGate

/-! # Shape 6B, two groups together, the third apart: closed

    `Pair.root_split`: both far pairs reach `z`, and the near part touches `z` and the root: two wins.
    `Pair.absurd`    : no board has the shape `Pair`, that is, two wins always follow. -/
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

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k : Fin 3}

namespace Pair

theorem root_split (P : Q.Pair i j k) {e p : V} (he : Q.K i e) (er : G.adj e r) (hp : Q.K i p) (zp : G.adj Q.z p)
    (far : Can G (onSet (Q.Lobe k) ⊞ Q.u k) (single Q.z 2)) : False := by
  classical
  have near := P.near
  -- two wins from a play in the near part that uses one unit from `z`
  have pay : ∀ {T : V → Prop} {W : Board V}, (∀ v, T v → Q.K i v) → (∀ v, W v ≤ Q.u i v + Q.u j v) →
      Can G (onSet T ⊞ (W ⊞ single Q.z 2)) (single r 1 ⊞ single r 1) → False := fun {T W} TK le c =>
    P.no (Q.finish P.ij P.ik P.jk (fun v h => h.elim (fun h => h.K.odd) fun h => (TK v h).odd)
      (fun v => by have := le v; simp only [addBoard]; omega) (fuel far c fun v a b => P.dis (TK v b) a.K))
  obtain ⟨M, hM⟩ : ∃ M : V → Prop, ∀ v, M v ↔ Q.K i v ∧ v ≠ Q.h j := ⟨_, fun _ => Iff.rfl⟩
  have zO := Q.Oz
  have start : ∃ R c, Q.Cut i j R c ∧ R (Q.a i) ∧ R (Q.b i) ∧ ∀ q, Q.K i q → G.adj Q.z q → R q ∨ q = c := by
    rcases flow_cut (G := G) M [Q.z, Q.a i, Q.b i] (Q.h j) r (Q.d j) 1 1 0 2 (Q.Oh j).1 ((Q.Oh j).2.2 j) (Q.dne j).symm
      (fun x hx => by
        have : x = Q.z ∨ x = Q.a i ∨ x = Q.b i := by simpa using hx
        rcases this with e | e | e
        · rw [e]; exact ⟨fun h => zO (h ▸ Q.Oh j), Q.zr, (Q.dz j).symm⟩
        · rw [e]; exact ⟨(Q.ownA i).ne_hub j, (Q.ownA i).O.1, (Q.ownA i).O.2.2 j⟩
        · rw [e]; exact ⟨(Q.ownB i).ne_hub j, (Q.ownB i).O.1, (Q.ownB i).O.2.2 j⟩) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨R', sub, few⟩
    · exfalso
      have e₁ : g₁ = 1 := by omega
      have e₂ : g₂ = 1 := by omega
      subst e₁; subst e₂
      have can' : Can G (onSet M ⊞ (Q.u i ⊞ single Q.z 2)) (single (Q.h j) 1 ⊞ single r 1) := (can.more fun v => by
        simp only [packs, addBoard, u]; omega).less fun v => by simp only [addBoard]; omega
      refine pay (T := fun v => M v ∨ v = Q.h j) (W := Q.u j ⊞ Q.u i) (fun v h => h.elim (fun h => ((hM v).1 h).1) fun h => h ▸ near)
        (fun v => by simp only [addBoard]; omega) ((feed2 (fun h => ((hM _).1 h).2 rfl) can').more fun v => by simp only [addBoard]; omega)
    · obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ w, T w ↔ M w ∧ w ≠ Q.h j ∧ w ≠ r ∧ w ≠ Q.d j ∧ ¬ R' w ∧ Nbr G R' w := ⟨_, fun _ => Iff.rfl⟩
      have eT : (fun w => M w ∧ w ≠ Q.h j ∧ w ≠ r ∧ w ≠ Q.d j ∧ ¬ R' w ∧ Nbr G R' w) = T := funext fun w => propext (hT w).symm
      rw [eT] at few
      have step : ∀ x y, R' x → G.adj x y → Q.K i y → R' y ∨ (y = Q.h j ∧ Nbr G R' (Q.h j)) ∨ T y := fun x y hx xy ky => by
        by_cases y3 : y = Q.h j
        · exact .inr (.inl ⟨y3, x, hx, y3 ▸ xy⟩)
        by_cases y4 : R' y
        · exact .inl y4
        · exact .inr (.inr ((hT y).2 ⟨(hM y).2 ⟨ky, y3⟩, y3, ky.odd.1, ky.odd.2.2 j, y4, x, hx, xy⟩))
      have nh : ¬ R' (Q.h j) := fun h => (sub _ h).2.1 rfl
      have open' : ∀ x, R' x → Q.K i x → ¬ ((∀ y, ¬ T y) ∧ ¬ Nbr G R' (Q.h j)) := fun x hx kx ⟨a, b⟩ =>
        nh ((kx.inside near).stay (X := R') hx fun x y hx xy ky => by
          rcases step x y hx xy ky with h | h | h
          · exact h
          · exact absurd h.2 b
          · exact absurd h (a y))
      have cost : ∀ x, R' x → Q.K i x → 1 ≤ sites G T + if Nbr G R' (Q.h j) then 1 else 0 := fun x hx kx => by
        by_cases nj : Nbr G R' (Q.h j)
        · simp [nj]
        · obtain ⟨c', ht⟩ : ∃ c', T c' := Classical.byContradiction fun no => open' x hx kx ⟨fun y h => no ⟨y, h⟩, nj⟩
          have one := sites_drop (G := G) (p := T) ht
          omega
      have some : R' (Q.a i) ∨ R' (Q.b i) := Classical.byContradiction fun n => by
        have n1 : ¬ R' (Q.a i) := fun h => n (.inl h)
        have n2 : ¬ R' (Q.b i) := fun h => n (.inr h)
        simp [unmet, n1, n2] at few; omega
      obtain ⟨x₀, hx₀, kx₀⟩ : ∃ x, R' x ∧ Q.K i x := some.elim (fun h => ⟨_, h, K.own (Q.ownA i)⟩) fun h => ⟨_, h, K.own (Q.ownB i)⟩
      have co := cost x₀ hx₀ kx₀
      have all : R' Q.z ∧ R' (Q.a i) ∧ R' (Q.b i) := by
        refine ⟨Classical.byContradiction fun n => ?_, Classical.byContradiction fun n => ?_, Classical.byContradiction fun n => ?_⟩ <;>
          simp [unmet, n] at few <;> omega
      have nr' : ¬ Nbr G R' r := fun h => by simp [h] at few; omega
      have mk : ∀ c, Q.K i c → ¬ R' c → (∀ x y, R' x → G.adj x y → Q.K i y → R' y ∨ y = c) →
          ∃ R c, Q.Cut i j R c ∧ R (Q.a i) ∧ R (Q.b i) ∧ ∀ q, Q.K i q → G.adj Q.z q → R q ∨ q = c := fun c kc nc ex =>
        ⟨fun v => R' v ∧ Q.K i v, c, ⟨fun v h => h.2, fun h => nh h.1, fun u h ur => nr' ⟨u, h.1, ur⟩, kc, fun h => nc h.1,
          fun x y h xy oy => (ex x y h.1 xy (h.2.step xy oy)).imp (fun k => ⟨k, h.2.step xy oy⟩) id⟩,
          ⟨all.2.1, K.own (Q.ownA i)⟩, ⟨all.2.2, K.own (Q.ownB i)⟩, fun q kq zq => (ex Q.z q all.1 zq kq).imp (fun k => ⟨k, kq⟩) id⟩
      by_cases nj : Nbr G R' (Q.h j)
      · have t0 : ∀ y, ¬ T y := site_none (G := G) (by simp [nj] at few; omega)
        refine mk (Q.h j) near nh fun x y hx xy ky => ?_
        rcases step x y hx xy ky with h | h | h
        · exact .inl h
        · exact .inr h.1
        · exact absurd h (t0 y)
      · obtain ⟨c', ht⟩ : ∃ c', T c' := Classical.byContradiction fun no => open' x₀ hx₀ kx₀ ⟨fun y h => no ⟨y, h⟩, nj⟩
        have only : ∀ y, T y → y = c' := fun y hy => sites_only (G := G) (p := T) (by simp [nj] at few; omega) ht hy
        refine mk c' ((hM _).1 ((hT _).1 ht).1).1 ((hT _).1 ht).2.2.2.2.1 fun x y hx xy ky => ?_
        rcases step x y hx xy ky with h | h | h
        · exact .inl h
        · exact absurd h.2 nj
        · exact .inr (only y h)
  obtain ⟨R₀, c₀, D₀, ra₀, rb₀, en₀⟩ := start
  obtain ⟨R, c, D, up, old, mx⟩ := Cut.grow _ R₀ c₀ rfl D₀
  have ra := up _ ra₀
  have rb := up _ rb₀
  have en : ∀ q, Q.K i q → G.adj Q.z q → R q ∨ q = c := fun q kq zq => by
    rcases en₀ q kq zq with h | h
    · exact .inl (up _ h)
    · exact old.elim (fun e => .inr (h.trans e.symm)) fun k => .inl (h ▸ k)
  have zc : Way G R c Q.z := (en p hp zp).elim (fun h => .step zp h (D.first h)) fun h => .edge (h ▸ zp)
  -- one win inside `R` from the group `i` and `z`, one win beside `R`
  have side : ∀ {T : V → Prop} {W : Board V}, (∀ v, T v → R v) → (∀ v, W v ≤ Q.u i v) → Can G (onSet T ⊞ (W ⊞ single Q.z 2)) (single r 1) → False := fun {T W} TR le c' =>
    pay (T := fun v => T v ∨ Q.K i v ∧ ¬ R v) (W := W ⊞ single (Q.a j) 2) (fun v h => h.elim (fun h => D.sub v (TR v h)) fun h => h.1)
      (fun v => by have := le v; have := (Q.ownA j).le v; simp only [addBoard]; omega)
      ((par (fun v a b => b.2 (TR v a)) c' (D.back near he er (Q.ownA j))).more fun v => by simp only [addBoard]; omega)
  by_cases ci : c = Q.h i
  · subst ci
    have three : Can G (onSet R ⊞ (Q.u i ⊞ single Q.z 2)) (single (Q.h i) 3) :=
      ((((Can.move (Q.ah i)).add (Can.move (Q.bh i))).add (way_send zc D.nc)).more fun v => by simp only [addBoard, u]; omega).less fun v => by
        simp only [addBoard, single]; split <;> omega
    exact pay (W := Q.u j ⊞ Q.u i) (fun v h => h) (fun v => by simp only [addBoard]; omega)
      ((D.cash mx near he er (fun v h => h) three).more fun v => by simp only [addBoard]; omega)
  have rh : R (Q.h i) := (D.ex _ _ ra (Q.ah i) (Q.Oh i)).resolve_right fun e => ci e.symm
  by_cases w : Way G R (Q.h i) Q.z
  · have f := Q.feed i (S := fun v => R v ∧ v ≠ Q.h i) (fun h => h.2 rfl) (way_send (way_not_mem w) fun h => h.2 rfl)
    exact side (T := R) (W := Q.u i) (fun v h => h) (fun v => Nat.le_refl _) (wider f (fun v h => h.elim (fun h => h.1) fun h => h ▸ rh) fun v => Nat.le_refl _)
  -- the piece of `R` around the hub `i` does not see `z`
  obtain ⟨A, hA⟩ : ∃ A : V → Prop, ∀ v, A v ↔ Join G R (Q.h i) v := ⟨_, fun _ => Iff.rfl⟩
  have AR : ∀ v, A v → R v := fun v h => ((hA v).1 h).last
  have Az : ∀ q, A q → ¬ G.adj Q.z q := fun q h zq => w (way_of_join zq ((hA q).1 h).symm)
  have Astep : ∀ x y, A x → G.adj x y → Q.O y → A y ∨ y = c := fun x y hx xy oy =>
    (D.ex x y (AR x hx) xy oy).imp (fun h => (hA y).2 (((hA x).1 hx).tail xy h)) id
  have Aa : A (Q.a i) := (hA _).2 ((Join.refl rh).tail (G.symm (Q.ah i)) ra)
  have Ab : A (Q.b i) := (hA _).2 ((Join.refl rh).tail (G.symm (Q.bh i)) rb)
  have Ac : ¬ A c := fun h => D.nc (AR c h)
  have zc' : Way G (fun v => R v ∧ ¬ A v) c Q.z := Way.dodge zc fun v rv av w' => w (way_ext w' ((hA v).1 av).symm)
  have inA : ∀ {x t}, A x → G.adj x t → Way G A t (Q.a i) := fun {x t} hx e =>
    join_way ((Join.in_comp (((hA _).1 Aa).symm.trans ((hA _).1 hx)) ((hA _).1 Aa)).mono fun v h => (hA v).2 h) e
  have Aout : ∀ {x y}, Q.K i x → Q.K i y → ¬ A x → ¬ A y → Join G (fun v => Q.K i v ∧ ¬ A v) x y := fun hx hy nx ny =>
    (K.inside hx hy).skip nx ny fun a b ka na ab hb => (Astep b a hb (G.symm ab) ka.odd).resolve_left na
  have Ah : ¬ A (Q.h j) := fun h => D.nh (AR _ h)
  by_cases tj : ∃ x, A x ∧ G.adj x (Q.d j)
  · obtain ⟨x, hx, xd⟩ := tj
    have zh : Way G (fun v => Q.K i v ∧ ¬ A v) (Q.h j) Q.z :=
      way_ext (way_mono zc' fun v h => ⟨D.sub v h.1, h.2⟩) (Aout D.kc near Ac Ah)
    have f := Q.fork_out j (M := fun v => Q.K i v ∧ ¬ A v) ⟨near, Ah⟩ zh (Aout near he Ah fun h => D.nr e (AR _ h) er) er fun h => h.1.odd.1 rfl
    have g := way_send (inA hx xd) fun h => Q.Od j (D.sub _ (AR _ h)).odd
    have p := (par (fun v a b => a.2 b) f g).less (U := (single (Q.d j) 1 ⊞ single (Q.d j) 1) ⊞ single r 1) fun v => by simp only [addBoard]; omega
    refine pay (T := Q.K i) (W := Q.u j ⊞ single (Q.a i) 2) (fun v h => h) (fun v => by have := (Q.ownA i).le v; simp only [addBoard]; omega)
      (wider (p.trans ((Q.door_r j).left _)) (fun v h => h.elim (fun h => h.1) fun h => D.sub v (AR v h)) fun v => by simp only [addBoard]; omega)
  have idx := three_idx P.ij P.ik P.jk
  have exA : ∀ x y, A x → G.adj x y → A y ∨ (y = c ∨ y = Q.d i ∨ y = Q.d k) := fun x y hx xy => by
    by_cases oy : Q.O y
    · exact (Astep x y hx xy oy).imp id .inl
    · rcases Q.nO oy with q | q | ⟨l, q⟩
      · exact absurd (q ▸ xy) (D.nr x (AR x hx))
      · exact absurd (G.symm (q ▸ xy)) (Az x hx)
      · rcases idx l with m | m | m <;> subst m
        · exact .inr (.inr (.inl q))
        · exact absurd ⟨x, hx, q ▸ xy⟩ tj
        · exact .inr (.inr (.inr q))
  have nA : ∀ {v}, ¬ Q.O v → ¬ A v := fun n h => n (D.sub _ (AR _ h)).odd
  obtain ⟨t, ht, del⟩ := upN_region_two_pairs Q.up (S := A) (D := fun v => v = c ∨ v = Q.d i ∨ v = Q.d k) (U := single (Q.a i) 1 ⊞ single (Q.b i) 1)
    (nA Q.Or) (fun h => by
      rcases h with h | h | h
      · exact D.kc.odd.1 h.symm
      · exact Q.dne i h.symm
      · exact Q.dne k h.symm)
    (fun v av h => by
      rcases h with h | h | h
      · exact Ac (h ▸ av)
      · exact nA (Q.Od i) (h ▸ av)
      · exact nA (Q.Od k) (h ▸ av)) exA
    (fun v h => by
      simp only [addBoard, single] at h
      by_cases e : v = Q.a i
      · exact e ▸ Aa
      · by_cases e' : v = Q.b i
        · exact e' ▸ Ab
        · simp [e, e'] at h)
    (by have : mass G (single (Q.a i) 1 ⊞ single (Q.b i) 1) = mass G (single (Q.a i) 1) + mass G (single (Q.b i) 1) := total_add _ _ _
        rw [this, mass_single, mass_single]; exact Nat.le_refl _)
    (Nat.le_trans (Nat.le_trans (sites_mono fun v h => by simpa using h) (sites_list (G := G) [c, Q.d i, Q.d k])) (by simp))
  have c₂ : Can G (onSet A ⊞ Q.u i) (single t 2) := (Can.deliver.2 del).more fun v => by
    simp only [addBoard, u, single]; split <;> split <;> omega
  have door : ∀ l, t = Q.d l → False := fun l e => by
    subst e
    exact side (T := A) (W := Q.u i) AR (fun v => Nat.le_refl _) ((c₂.trans (Can.move (Q.dr l))).more fun v => by simp only [addBoard]; omega)
  rcases ht with e | e | e
  · subst e
    have three : Can G (onSet (fun v => A v ∨ R v ∧ ¬ A v) ⊞ (Q.u i ⊞ single Q.z 2)) (single t 3) :=
      (par (fun v a b => b.2 a) c₂ (way_send zc' fun h => D.nc h.1)).less fun v => by simp only [addBoard, single]; split <;> omega
    exact pay (W := Q.u j ⊞ Q.u i) (fun v h => h) (fun v => by simp only [addBoard]; omega)
      ((D.cash mx near he er (fun v h => h.elim (AR v) fun h => h.1) three).more fun v => by simp only [addBoard]; omega)
  · exact door i e
  · exact door k e

end Pair
end Sext
end Seven
#print axioms Seven.Sext.Pair.root_split
