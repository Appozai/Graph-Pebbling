import SevenSixPair

/-! # Shape 6B, all three groups in one part: the part touches the root

    `Cut.start` : the donors `i`, `k` pay the group `j` and the root at once, or a cut set holds both donors.
    `Cut.piece` : the piece of a cut around the hub `i`, when the hub `k` lies in another piece: it sends two units to `z`.
    `root_all`  : with all hubs in one part that touches the root, two wins follow. -/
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

/-- A way from a site of `S` ends next to a site joined to it. -/
theorem way_join_of {S : V → Prop} {a v : V} (w : Way G S v a) (sa : S a) (sv : S v) : Join G S a v := by
  obtain ⟨t, j, e⟩ := way_to_join w sa
  exact j.tail e sv

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k m : Fin 3}

namespace Cut

/-- **Both donors pay, or both donors sit behind one site.** -/
theorem start (ki : Q.K m (Q.h i)) (kj : Q.K m (Q.h j)) (kk : Q.K m (Q.h k)) :
    Can G (onSet (Q.K m) ⊞ (Q.u j ⊞ (Q.u i ⊞ Q.u k))) (single r 1 ⊞ single r 1) ∨
    ∃ R c, Q.Cut m j R c ∧ (∀ x, Q.Own i x → R x) ∧ (∀ x, Q.Own k x → R x) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : V → Prop, ∀ v, M v ↔ Q.K m v ∧ v ≠ Q.h j := ⟨_, fun _ => Iff.rfl⟩
  have Ki : ∀ {x}, Q.Own i x → Q.K m x := fun o => ki.trans (K.own o)
  have Kk : ∀ {x}, Q.Own k x → Q.K m x := fun o => kk.trans (K.own o)
  have ne : ∀ {l x}, Q.Own l x → x ≠ Q.h j ∧ x ≠ r ∧ x ≠ Q.d j := fun o => ⟨o.ne_hub j, o.O.1, o.O.2.2 j⟩
  rcases flow_cut (G := G) M [Q.a i, Q.b i, Q.a k, Q.b k] (Q.h j) r (Q.d j) 1 1 0 2 (Q.Oh j).1 ((Q.Oh j).2.2 j) (Q.dne j).symm
    (fun x hx => by
      have : x = Q.a i ∨ x = Q.b i ∨ x = Q.a k ∨ x = Q.b k := by simpa using hx
      rcases this with e | e | e | e <;> rw [e]
      · exact ne (Q.ownA i)
      · exact ne (Q.ownB i)
      · exact ne (Q.ownA k)
      · exact ne (Q.ownB k)) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨R', sub, few⟩
  · left
    have e₁ : g₁ = 1 := by omega
    have e₂ : g₂ = 1 := by omega
    subst e₁; subst e₂
    have can' : Can G (onSet M ⊞ (Q.u i ⊞ Q.u k)) (single (Q.h j) 1 ⊞ single r 1) := (can.more fun v => by
      simp only [packs, addBoard, Sext.u]; omega).less fun v => by simp only [addBoard]; omega
    exact wider (feed2 (fun h => ((hM _).1 h).2 rfl) can') (fun v h => h.elim (fun h => ((hM v).1 h).1) fun h => h ▸ kj) fun v => Nat.le_refl _
  · right
    obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ w, T w ↔ M w ∧ w ≠ Q.h j ∧ w ≠ r ∧ w ≠ Q.d j ∧ ¬ R' w ∧ Nbr G R' w := ⟨_, fun _ => Iff.rfl⟩
    have eT : (fun w => M w ∧ w ≠ Q.h j ∧ w ≠ r ∧ w ≠ Q.d j ∧ ¬ R' w ∧ Nbr G R' w) = T := funext fun w => propext (hT w).symm
    rw [eT] at few
    have R'K : ∀ x, R' x → Q.K m x := fun x h => (sub x h).1.elim (fun h => ((hM x).1 h).1) fun h => by
      have : x = Q.a i ∨ x = Q.b i ∨ x = Q.a k ∨ x = Q.b k := by simpa using h
      rcases this with e | e | e | e <;> rw [e]
      · exact Ki (Q.ownA i)
      · exact Ki (Q.ownB i)
      · exact Kk (Q.ownA k)
      · exact Kk (Q.ownB k)
    have step : ∀ x y, R' x → G.adj x y → Q.O y → R' y ∨ (y = Q.h j ∧ Nbr G R' (Q.h j)) ∨ T y := fun x y hx xy oy => by
      have ky := (R'K x hx).step xy oy
      by_cases y3 : y = Q.h j
      · exact .inr (.inl ⟨y3, x, hx, y3 ▸ xy⟩)
      by_cases y4 : R' y
      · exact .inl y4
      · exact .inr (.inr ((hT y).2 ⟨(hM y).2 ⟨ky, y3⟩, y3, ky.odd.1, ky.odd.2.2 j, y4, x, hx, xy⟩))
    have nh : ¬ R' (Q.h j) := fun h => (sub _ h).2.1 rfl
    have open' : ∀ x, R' x → ¬ ((∀ y, ¬ T y) ∧ ¬ Nbr G R' (Q.h j)) := fun x hx ⟨a, b⟩ =>
      nh (((R'K x hx).inside kj).stay (X := R') hx fun x y hx xy ky => by
        rcases step x y hx xy ky.odd with h | h | h
        · exact h
        · exact absurd h.2 b
        · exact absurd h (a y))
    have cost : ∀ x, R' x → 1 ≤ sites G T + if Nbr G R' (Q.h j) then 1 else 0 := fun x hx => by
      by_cases nj : Nbr G R' (Q.h j)
      · simp [nj]
      · obtain ⟨c', ht⟩ : ∃ c', T c' := Classical.byContradiction fun no => open' x hx ⟨fun y h => no ⟨y, h⟩, nj⟩
        have one := sites_drop (G := G) (p := T) ht
        omega
    obtain ⟨x₀, hx₀⟩ : ∃ x, R' x := Classical.byContradiction fun n => by
      have n1 : ∀ x, ¬ R' x := fun x h => n ⟨x, h⟩
      simp [unmet, n1] at few; omega
    have co := cost x₀ hx₀
    have all : R' (Q.a i) ∧ R' (Q.b i) ∧ R' (Q.a k) ∧ R' (Q.b k) := by
      refine ⟨Classical.byContradiction fun n => ?_, Classical.byContradiction fun n => ?_, Classical.byContradiction fun n => ?_, Classical.byContradiction fun n => ?_⟩ <;>
        simp [unmet, n] at few <;> omega
    have nr' : ¬ Nbr G R' r := fun h => by simp [h] at few; omega
    have mk : ∀ c, Q.K m c → ¬ R' c → (∀ x y, R' x → G.adj x y → Q.O y → R' y ∨ y = c) →
        ∃ R c, Q.Cut m j R c ∧ (∀ x, Q.Own i x → R x) ∧ (∀ x, Q.Own k x → R x) := fun c kc nc ex =>
      ⟨R', c, ⟨R'K, nh, fun u h ur => nr' ⟨u, h, ur⟩, kc, nc, ex⟩,
        fun x o => o.elim (fun e => e ▸ all.1) fun e => e ▸ all.2.1, fun x o => o.elim (fun e => e ▸ all.2.2.1) fun e => e ▸ all.2.2.2⟩
    by_cases nj : Nbr G R' (Q.h j)
    · have t0 : ∀ y, ¬ T y := site_none (G := G) (by simp [nj] at few; omega)
      refine mk (Q.h j) kj nh fun x y hx xy ky => ?_
      rcases step x y hx xy ky with h | h | h
      · exact .inl h
      · exact .inr h.1
      · exact absurd h (t0 y)
    · obtain ⟨c', ht⟩ : ∃ c', T c' := Classical.byContradiction fun no => open' x₀ hx₀ ⟨fun y h => no ⟨y, h⟩, nj⟩
      have only : ∀ y, T y → y = c' := fun y hy => sites_only (G := G) (p := T) (by simp [nj] at few; omega) ht hy
      refine mk c' ((hM _).1 ((hT _).1 ht).1).1 ((hT _).1 ht).2.2.2.2.1 fun x y hx xy ky => ?_
      rcases step x y hx xy ky with h | h | h
      · exact .inl h
      · exact absurd h.2 nj
      · exact .inr (only y h)

variable {R : V → Prop} {c : V}

/-- One win inside the cut, one win beside it. -/
theorem side (D : Q.Cut m j R c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (kj : Q.K m (Q.h j)) (no : ¬ Delivers G C r 2) {e : V} (he : Q.K m e) (er : G.adj e r)
    {T : V → Prop} {W : Board V} (TR : ∀ v, T v → R v) (le : ∀ v, W v ≤ Q.u i v + Q.u k v) (c' : Can G (onSet T ⊞ W) (single r 1)) : False :=
  no (Q.wins ij ik jk (fun v h => (D.sub v (TR v h)).odd) (fun v h => h.1.odd) (fun v a b => b.2 (TR v a))
    (fun v => by have := le v; have := (Q.ownA j).le v; omega) c' (D.back kj he er (Q.ownA j)))

/-- Two wins from the double payout. -/
theorem pay (D : Q.Cut m j R c) (mx : ∀ R'' c'', Q.Cut m j R'' c'' → (∀ v, R v → R'' v) → ¬ R'' c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (kj : Q.K m (Q.h j))
    (no : ¬ Delivers G C r 2) {e : V} (he : Q.K m e) (er : G.adj e r) {S : V → Prop} {U : Board V} (SR : ∀ v, S v → R v) (le : ∀ v, U v ≤ Q.u i v + Q.u k v)
    (arr : Can G (onSet S ⊞ U) (single c 3)) : False :=
  no (Q.finish ij ik jk (fun v h => h.odd) (fun v => by have := le v; simp only [addBoard]; omega) (D.cash mx kj he er SR arr))

theorem piece (D : Q.Cut m j R c) (mx : ∀ R'' c'', Q.Cut m j R'' c'' → (∀ v, R v → R'' v) → ¬ R'' c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (kj : Q.K m (Q.h j)) (no : ¬ Delivers G C r 2) {e : V} (he : Q.K m e) (er : G.adj e r) (oi : ∀ x, Q.Own i x → R x) (ok : ∀ x, Q.Own k x → R x)
    (ri : R (Q.h i)) (rk : R (Q.h k)) (apart : ¬ Join G R (Q.h i) (Q.h k)) :
    (∃ x, Join G R (Q.h i) x ∧ G.adj x Q.z) ∧ Can G (onSet (Join G R (Q.h i)) ⊞ Q.u i) (single Q.z 2) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : V → Prop, ∀ v, A v ↔ Join G R (Q.h i) v := ⟨_, fun _ => Iff.rfl⟩
  have eA : Join G R (Q.h i) = A := funext fun v => propext (hA v).symm
  rw [eA]
  have AR : ∀ v, A v → R v := fun v h => ((hA v).1 h).last
  have Astep : ∀ x y, A x → G.adj x y → Q.O y → A y ∨ y = c := fun x y hx xy oy =>
    (D.ex x y (AR x hx) xy oy).imp (fun h => (hA y).2 (((hA x).1 hx).tail xy h)) id
  have Aown : ∀ x, Q.Own i x → A x := fun x o => (hA _).2 ((Join.refl ri).tail (G.symm o.hub) (oi x o))
  have Ac : ¬ A c := fun h => D.nc (AR c h)
  have Ah : ¬ A (Q.h j) := fun h => D.nh (AR _ h)
  have Ak : ¬ A (Q.h k) := fun h => apart ((hA _).1 h)
  have Aok : ¬ A (Q.a k) := fun h => Ak ((hA _).2 (((hA _).1 h).tail (Q.ah k) rk))
  have nA : ∀ {v}, ¬ Q.O v → ¬ A v := fun n h => n (D.sub _ (AR _ h)).odd
  have inA : ∀ {x t}, A x → G.adj x t → Way G A t (Q.a i) := fun {x t} hx e =>
    join_way ((Join.in_comp (((hA _).1 (Aown _ (Q.ownA i))).symm.trans ((hA _).1 hx)) ((hA _).1 (Aown _ (Q.ownA i)))).mono fun v h => (hA v).2 h) e
  have Aout : ∀ {x y}, Q.K m x → Q.K m y → ¬ A x → ¬ A y → Join G (fun v => Q.K m v ∧ ¬ A v) x y := fun hx hy nx ny =>
    (K.inside hx hy).skip nx ny fun a b ka na ab hb => (Astep b a hb (G.symm ab) ka.odd).resolve_left na
  have side := D.side ij ik jk kj no he er (T := A) (W := Q.u i) AR (fun v => by omega)
  -- the piece is clear of the other two doors
  have tk : ∀ x, A x → ¬ G.adj x (Q.d k) := fun x hx xd =>
    D.side ij ik jk kj no he er (T := fun v => A v ∨ v = Q.h k) (W := single (Q.a i) 2 ⊞ single (Q.a k) 2) (fun v h => h.elim (AR v) fun h => h ▸ rk)
      (fun v => by have := (Q.ownA i).le v; have := (Q.ownA k).le v; simp only [addBoard]; omega)
      (Q.feedd (Q.ownA k) Ak (way_send (inA hx xd) (nA (Q.Od k))))
  have tj : ∀ x, A x → ¬ G.adj x (Q.d j) := fun x hx xd => by
    have hs : Way G (fun v => Q.K m v ∧ ¬ A v) (Q.h j) (Q.a k) := way_of_join (Q.ah k) (Aout (D.sub _ rk) kj Ak Ah)
    have f := Q.fork_out j (M := fun v => Q.K m v ∧ ¬ A v) ⟨kj, Ah⟩ hs (Aout kj he Ah fun h => D.nr e (AR _ h) er) er fun h => h.1.odd.1 rfl
    have p := (par (fun v a b => a.2 b) f (way_send (inA hx xd) (nA (Q.Od j)))).less (U := (single (Q.d j) 1 ⊞ single (Q.d j) 1) ⊞ single r 1) fun v => by simp only [addBoard]; omega
    exact no (Q.finish ij ik jk (fun v h => h.elim (fun h => h.1.odd) fun h => (D.sub v (AR v h)).odd)
      (fun v => by have := (Q.ownA i).le v; have := (Q.ownA k).le v; simp only [addBoard]; omega) (p.trans ((Q.door_r j).left _)))
  have idx := three_idx ij ik jk
  have exA : ∀ x y, A x → G.adj x y → A y ∨ (y = c ∨ y = Q.d i ∨ (y = Q.z ∧ ∃ x, A x ∧ G.adj x Q.z)) := fun x y hx xy => by
    by_cases oy : Q.O y
    · exact (Astep x y hx xy oy).imp id .inl
    · rcases Q.nO oy with q | q | ⟨l, q⟩
      · exact absurd (q ▸ xy) (D.nr x (AR x hx))
      · exact .inr (.inr (.inr ⟨q, x, hx, q ▸ xy⟩))
      · rcases idx l with m | m | m <;> subst m
        · exact .inr (.inr (.inl q))
        · exact absurd (q ▸ xy) (tj x hx)
        · exact absurd (q ▸ xy) (tk x hx)
  obtain ⟨t, ht, del⟩ := upN_region_two_pairs Q.up (S := A) (D := fun v => v = c ∨ v = Q.d i ∨ (v = Q.z ∧ ∃ x, A x ∧ G.adj x Q.z)) (U := single (Q.a i) 1 ⊞ single (Q.b i) 1)
    (nA Q.Or) (fun h => by
      rcases h with h | h | h
      · exact D.kc.odd.1 h.symm
      · exact Q.dne i h.symm
      · exact Q.zr h.1.symm)
    (fun v av h => by
      rcases h with h | h | h
      · exact Ac (h ▸ av)
      · exact nA (Q.Od i) (h ▸ av)
      · exact nA Q.Oz (h.1 ▸ av)) exA
    (fun v h => by
      simp only [addBoard, single] at h
      by_cases e : v = Q.a i
      · exact e ▸ Aown _ (Q.ownA i)
      · by_cases e' : v = Q.b i
        · exact e' ▸ Aown _ (Q.ownB i)
        · simp [e, e'] at h)
    (by have : mass G (single (Q.a i) 1 ⊞ single (Q.b i) 1) = mass G (single (Q.a i) 1) + mass G (single (Q.b i) 1) := total_add _ _ _
        rw [this, mass_single, mass_single]; exact Nat.le_refl _)
    (Nat.le_trans (Nat.le_trans (sites_mono fun v h => by
      have : v = c ∨ v = Q.d i ∨ v = Q.z := h.imp id fun h => h.imp id fun h => h.1
      simpa using this) (sites_list (G := G) [c, Q.d i, Q.z])) (by simp))
  have c₂ : Can G (onSet A ⊞ Q.u i) (single t 2) := (Can.deliver.2 del).more fun v => by
    simp only [addBoard, Sext.u, single]; split <;> split <;> omega
  rcases ht with e₁ | e₁ | e₁
  · exfalso
    subst e₁
    have w : Way G (fun v => R v ∧ ¬ A v) t (Q.a k) := Way.dodge (D.first (ok _ (Q.ownA k))) fun v rv av w' =>
      Aok ((hA _).2 (((hA _).1 av).trans (way_join_of w' (ok _ (Q.ownA k)) rv).symm))
    have three : Can G (onSet (fun v => A v ∨ R v ∧ ¬ A v) ⊞ (Q.u i ⊞ single (Q.a k) 2)) (single t 3) :=
      (par (fun v a b => b.2 a) c₂ (way_send w fun h => D.nc h.1)).less fun v => by simp only [addBoard, single]; split <;> omega
    exact D.pay mx ij ik jk kj no he er (fun v h => h.elim (AR v) fun h => h.1) (fun v => by have := (Q.ownA k).le v; simp only [addBoard]; omega) three
  · subst e₁
    exact (side (c₂.trans (Can.move (Q.dr i)))).elim
  · exact ⟨e₁.2, e₁.1 ▸ c₂⟩

end Cut

/-- **All groups in one part that touches the root: two wins.** -/
theorem root_all (Q : Sext G r C) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (kj : Q.K i (Q.h j)) (kk : Q.K i (Q.h k)) {e : V} (he : Q.K i e) (er : G.adj e r) :
    Delivers G C r 2 := Classical.byContradiction fun no => by
  classical
  rcases Cut.start (K.hub i) kj kk with c | ⟨R₀, c₀, D₀, oi₀, ok₀⟩
  · exact no (Q.finish ij ik jk (fun v h => h.odd) (fun v => by simp only [addBoard]; omega) c)
  obtain ⟨R, c, D, up, _, mx⟩ := Cut.grow _ R₀ c₀ rfl D₀
  have oi : ∀ x, Q.Own i x → R x := fun x o => up x (oi₀ x o)
  have ok : ∀ x, Q.Own k x → R x := fun x o => up x (ok₀ x o)
  -- the exit is a donor hub
  have hubc : ∀ l l', (∀ x, Q.Own l x → R x) → (∀ x, Q.Own l' x → R x) → (∀ v, Q.u l v + Q.u l' v ≤ Q.u i v + Q.u k v) → c = Q.h l → False := fun l l' ol ol' le e₁ => by
    subst e₁
    have w := way_send (D.first (ol' _ (Q.ownA l'))) D.nc
    have three : Can G (onSet R ⊞ (Q.u l ⊞ single (Q.a l') 2)) (single (Q.h l) 3) :=
      ((((Can.move (Q.ah l)).add (Can.move (Q.bh l))).add w).more fun v => by simp only [addBoard, Sext.u]; omega).less fun v => by
        simp only [addBoard, single]; split <;> omega
    exact D.pay mx ij ik jk kj no he er (fun v h => h) (fun v => by have := le v; have := (Q.ownA l').le v; simp only [addBoard]; omega) three
  have ri : R (Q.h i) := (D.ex _ _ (oi _ (Q.ownA i)) (Q.ah i) (Q.Oh i)).resolve_right fun e => hubc i k oi ok (fun v => Nat.le_refl _) e.symm
  have rk : R (Q.h k) := (D.ex _ _ (ok _ (Q.ownA k)) (Q.ah k) (Q.Oh k)).resolve_right fun e => hubc k i ok oi (fun v => by omega) e.symm
  by_cases J : Join G R (Q.h i) (Q.h k)
  · have f := Q.feed k (S := fun v => R v ∧ v ≠ Q.h k) (fun h => h.2 rfl) (way_send (way_not_mem (way_of_join (Q.ah i) J)) fun h => h.2 rfl)
    exact D.side ij ik jk kj no he er (T := R) (fun v h => h) (fun v => by have := (Q.ownA i).le v; simp only [addBoard]; omega)
      (wider f (fun v h => h.elim (fun h => h.1) fun h => h ▸ rk) fun v => Nat.le_refl _)
  · obtain ⟨_, two⟩ := D.piece mx ij ik jk kj no he er oi ok ri rk J
    obtain ⟨⟨x, hx, xz⟩, _⟩ := D.piece mx jk.symm ik.symm ij.symm kj no he er ok oi rk ri fun h => J h.symm
    have w : Way G (Join G R (Q.h k)) (Q.h k) Q.z := way_of_join (G.symm xz) ((Join.in_comp hx (.refl rk)).symm)
    have f := Q.feed k (S := fun v => Join G R (Q.h k) v ∧ v ≠ Q.h k) (fun h => h.2 rfl) (way_send (way_not_mem w) fun h => h.2 rfl)
    have dis : ∀ v, Join G R (Q.h i) v → (Join G R (Q.h k) v ∧ v ≠ Q.h k) ∨ v = Q.h k → False := fun v a b =>
      J (a.trans (b.elim (fun b => b.1) fun b => by rw [b]; exact .refl rk).symm)
    exact D.side ij ik jk kj no he er (fun v h => h.elim (fun h => h.last) fun h => h.elim (fun h => h.1.last) fun h => h ▸ rk)
      (fun v => by simp only [addBoard]; omega) (fuel two f dis)

end Sext
end Seven
#print axioms Seven.Sext.root_all
