import SevenSixRootSplit

/-! # Shape 6B, two groups together, the third apart: closed

    `Pair.closed`: on a board with hubs `i`, `j` in one odd part and hub `k` in another, two wins always follow. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k : Fin 3}

theorem Lobe.nO {v : V} (n : ¬ Q.O v) : ¬ Q.Lobe i v := fun h => n h.K.odd

/-- A lobe has an exit besides the hub. -/
theorem lobe_open (Q : Sext G r C) (i : Fin 3) : ∃ u v, Q.Lobe i u ∧ ¬ Q.Lobe i v ∧ G.adj u v ∧ v ≠ Q.h i := by
  obtain ⟨u, v, hu, hv, uv, ne, _⟩ := cutless_of_two (r := r) Q.conn (Q.Lobe i) (Q.h i) (Q.Oh i).1 ⟨_, Lobe.own (Q.ownA i)⟩ (Lobe.nO Q.Or) (fun _ _ => id)
  exact ⟨u, v, hu, hv, uv, ne⟩

theorem lobe_apart (nji : ¬ Q.Lobe j (Q.h i)) (noh : ∀ u, Q.Lobe i u → ¬ G.adj u (Q.h j)) {v : V} (a : Q.Lobe i v) (b : Q.Lobe j v) : False := by
  have go : ∀ x, Q.Own j x → Join G (fun v => Q.O v ∧ v ≠ Q.h j) x v → False := fun x ox J => by
    have w := Join.in_comp J.symm J
    have h := w.stay (X := Q.Lobe i) a fun p q hp pq hq => by
      have lq : Q.Lobe j q := ox.elim (fun e => .inl (e ▸ hq)) fun e => .inr (e ▸ hq)
      exact hp.step pq hq.last.1 fun e => nji (e ▸ lq)
    exact noh x h ox.hub
  exact b.elim (go _ (Q.ownA j)) (go _ (Q.ownB j))

namespace Pair

/-- With a gift beside the far lobe, and a far pair that reaches `z`, the near lobe is clear of `z`. -/
theorem z_free (P : Q.Pair i j k) {S B : V → Prop} {y : V} (g : ∀ x, Q.Own k x → Q.Gift i k S x) (Sl : ∀ v, S v → ¬ Q.Lobe k v)
    (W : Way G B r Q.z) (hB : ∀ v, B v → Q.O v ∧ ¬ (Q.K i v ∨ Q.K k v)) (oy : Q.Own k y) (wk : Way G (Q.Lobe k) Q.z y) {u : V} (h : Q.Lobe i u) : ¬ G.adj u Q.z := fun e => by
  obtain ⟨xi, oi, wi⟩ := h.go e
  obtain ⟨yi, oi', si⟩ := oi.other
  obtain ⟨xk, ok, sk⟩ := oy.other
  have two : Can G (onSet (fun v => Q.Lobe i v ∨ Q.Lobe k v) ⊞ (single xi 2 ⊞ single y 2)) (single Q.z 2) :=
    (par (fun v a b => P.dis a.K b.K) (way_send wi (Lobe.nO Q.Oz)) (way_send wk (Lobe.nO Q.Oz))).less fun v => by simp only [addBoard, single]; split <;> omega
  have w₁ := chain two W (fun h => (hB _ h).1.1 rfl) fun v a b => (hB v b).2 (a.imp (fun h => h.K) fun h => h.K)
  have w₂ := (g xk ok).win P.far oi'
  refine P.no (Q.wins P.ij P.ik P.jk (fun v h => h.elim (fun h => h.elim (fun h => h.K.odd) fun h => h.K.odd) fun h => (hB v h).1)
    (fun v h => h.elim (fun h => ((g xk ok).sub v h).odd) fun h => h ▸ Q.Oh i) (fun v a b => ?_)
    (fun v => by have := si v; have := sk v; simp only [addBoard]; omega) w₁ w₂)
  rcases b with b | b
  · have kb := (g xk ok).sub v b
    rcases a with (a | a) | a
    · exact P.dis a.K kb
    · exact Sl v b a
    · exact (hB v a).2 (.inr kb)
  · have kb : Q.K i v := b ▸ K.hub i
    rcases a with (a | a) | a
    · exact a.ne b
    · exact P.dis kb a.K
    · exact (hB v a).2 (.inl kb)

theorem closed (P : Q.Pair i j k) : False := by
  classical
  have ti : ∀ u, Q.Lobe k u → ¬ G.adj u (Q.d i) := fun u h => P.no_touch h
  have tj : ∀ u, Q.Lobe k u → ¬ G.adj u (Q.d j) := fun u h => P.swap.no_touch h
  have tk : ∀ u, Q.Lobe k u → ¬ G.adj u (Q.d k) := fun u h e => by
    obtain ⟨x, ox, w⟩ := h.go e
    obtain ⟨y, oy, sum⟩ := ox.other
    have f := Q.feedd oy (fun h => Lobe.ne h rfl) (way_send w (Lobe.nO (Q.Od k)))
    exact P.no (Q.wins P.ij P.ik P.jk (fun v h => h.odd) (fun v h => h.elim (fun h => h.K.odd) fun h => h ▸ Q.Oh k)
      (fun v a b => P.dis a (b.elim (fun b => b.K) fun b => b ▸ K.hub k))
      (fun v => by have := sum v; have := (Q.ownA i).le v; simp only [addBoard]; omega) P.one f)
  have idx := three_idx P.ij P.ik P.jk
  have ex : ∀ a b, Q.Lobe k a → G.adj a b → Q.Lobe k b ∨ b = Q.h k ∨ b = Q.z := fun a b ha ab => by
    by_cases ob : Q.O b
    · by_cases e : b = Q.h k
      · exact .inr (.inl e)
      · exact .inl (ha.step ab ob e)
    · rcases Q.nO ob with q | q | ⟨l, q⟩
      · exact absurd (q ▸ ab) (P.far_root ha.K)
      · exact .inr (.inr q)
      · rcases idx l with m | m | m <;> subst m
        · exact absurd (q ▸ ab) (ti a ha)
        · exact absurd (q ▸ ab) (tj a ha)
        · exact absurd (q ▸ ab) (tk a ha)
  -- the price opens a way from `z` to the root
  have AO : ∀ v, (¬ Q.Lobe k v ∧ v ≠ r ∧ v ≠ Q.h k ∧ v ≠ Q.z ∧ v ≠ Q.d i ∧ v ≠ Q.d j ∧ v ≠ Q.d k) → Q.O v := fun v h =>
    ⟨h.2.1, h.2.2.2.1, fun l => by
      rcases idx l with m | m | m <;> subst m
      · exact h.2.2.2.2.1
      · exact h.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2⟩
  have W := (two_exits_way Q.up (Lobe.own (Q.ownA k)) (Lobe.nO Q.Or) (Q.Oh k).1 Q.zr (Q.dne i) (Q.dne j) (Q.dne k)
    (fun h => h.ne rfl) (Lobe.nO Q.Oz) (Lobe.nO (Q.Od i)) (Lobe.nO (Q.Od j)) (Lobe.nO (Q.Od k)) ex).resolve_left fun w => by
      obtain ⟨s, hs, u, hu, us⟩ := K.leave w (K.hub k) fun h => h.odd.1 rfl
      rcases hs with e | e
      · exact P.far_root hu (e ▸ us)
      · exact e.2 (AO s e.1)
  rcases reach_two_or_cut (R := Q.Lobe k) (Lobe.own (Q.ownA k)) (Lobe.own (Q.ownB k)) (Lobe.nO Q.Oz) with c | ⟨X, sub, nott, alt⟩
  · -- both far pairs reach `z`
    have far : Can G (onSet (Q.Lobe k) ⊞ Q.u k) (single Q.z 2) := c.more fun v => by simp only [addBoard, Sext.u]; omega
    have pay : ∀ {B : V → Prop}, Way G B r Q.z → (∀ v, B v → Q.O v ∧ ¬ (Q.K i v ∨ Q.K k v)) → False := fun {B} w hB => by
      have w₁ := chain far w (fun h => (hB _ h).1.1 rfl) fun v a b => (hB v b).2 (.inr a.K)
      exact P.no (Q.wins P.ij P.ik P.jk (fun v h => h.elim (fun h => h.K.odd) fun h => (hB v h).1) (fun v h => h.odd)
        (fun v a b => a.elim (fun a => P.dis b a.K) fun a => (hB v a).2 (.inl b))
        (fun v => by have := (Q.ownA i).le v; simp only [addBoard]; omega) w₁ P.one)
    by_cases hr : ∃ e, Q.K i e ∧ G.adj e r
    · obtain ⟨e, he, er⟩ := hr
      by_cases hz : ∃ p, Q.K i p ∧ G.adj Q.z p
      · obtain ⟨p, hp, zp⟩ := hz
        exact P.root_split he er hp zp far
      · have w₁ := Way.dodge (N := Q.K i) W fun v av kv w' => by
          obtain ⟨s, hs, u, hu, us⟩ := K.leave w'.rev kv fun h => Q.Oz h.odd
          rcases hs with e | e
          · exact hz ⟨u, hu, G.symm (e ▸ us)⟩
          · exact e.2 (AO s e.1)
        have w₂ := way_off (N := Q.K k) w₁ fun v kv w' => by
          obtain ⟨s, hs, u, hu, us⟩ := K.leave w' kv fun h => h.odd.1 rfl
          rcases hs with e | e
          · exact P.far_root hu (e ▸ us)
          · exact e.2 (AO s e.1.1)
        exact pay w₂ fun v h => ⟨AO v h.1.1, fun k => k.elim h.1.2 h.2⟩
    · exact pay (P.outside (fun u hu e => hr ⟨u, hu, e⟩) AO W) fun v h => ⟨AO v h.1, h.2⟩
  · -- one site cuts the far pairs from `z`: the price opens both near doors behind the far hub
    obtain ⟨x₀, c, hx, kc, nc, exX⟩ := lobe_cut sub nott (fun u w h => ex u w (sub _ h)) alt
    have nX : ∀ {v}, ¬ Q.O v → ¬ X v := fun n h => n (sub _ h).K.odd
    have thru : ∀ l m, l ≠ k → l ≠ m → m ≠ k → ∃ u, Q.K k u ∧ G.adj u (Q.d l) := fun l m lk lm mk => by
      have stuck : ∀ s, Q.K k s → Way G (fun v => ¬ X v ∧ v ≠ r ∧ v ≠ Q.h k ∧ v ≠ c ∧ v ≠ Q.z ∧ v ≠ Q.d k ∧ v ≠ Q.d m) r s → ∃ u, Q.K k u ∧ G.adj u (Q.d l) := fun s ks w => by
        obtain ⟨s, hs, u, hu, us⟩ := K.leave w ks fun h => h.odd.1 rfl
        rcases hs with e | ⟨e, no⟩
        · exact (P.far_root hu (e ▸ us)).elim
        · rcases Q.nO no with q | q | ⟨l', q⟩
          · exact (e.2.1 q).elim
          · exact (e.2.2.2.2.1 q).elim
          · rcases three_idx lk lm mk.symm l' with h | h | h <;> subst h
            · exact ⟨u, hu, q ▸ us⟩
            · exact (e.2.2.2.2.2.1 q).elim
            · exact (e.2.2.2.2.2.2 q).elim
      rcases two_exits_way Q.up hx (nX Q.Or) (Q.Oh k).1 kc.odd.1 Q.zr (Q.dne k) (Q.dne m) (fun h => (sub _ h).ne rfl) nc
        (nX Q.Oz) (nX (Q.Od k)) (nX (Q.Od m)) exX with w | w
      · exact stuck _ (K.hub k) w
      · exact stuck _ kc w
    obtain ⟨S, hS⟩ : ∃ S : V → Prop, ∀ v, S v ↔ Q.K k v ∧ ¬ Q.Lobe k v := ⟨_, fun _ => Iff.rfl⟩
    have give : ∀ l, (∀ u, Q.Lobe k u → ¬ G.adj u (Q.d l)) → (∃ u, Q.K k u ∧ G.adj u (Q.d l)) → ∀ x, Q.Own k x → Q.Gift l k S x := fun l tl ⟨u, hu, e⟩ x ox => by
      have J : Join G S (Q.h k) u := (Gift.beside (fun h => tl u h e) hu).mono fun v h => (hS v).2 h
      have w : Way G S (Q.d l) x := .step ox.hub J.first (join_way J e)
      exact ⟨fun v h => ((hS v).1 h).1, ox, way_send w fun h => Q.Od l ((hS _).1 h).1.odd⟩
    have gi := give i ti (thru i j P.ik P.ij P.jk)
    have gj := give j tj (thru j i P.jk P.ij.symm P.ik)
    have Sl : ∀ v, S v → ¬ Q.Lobe k v := fun v h => ((hS v).1 h).2
    have ga := gi _ (Q.ownA k)
    have gb := gj _ (Q.ownA k)
    have W' := P.outside (fun u hu => ga.no_root P hu) AO W
    -- the far lobe touches `z`
    obtain ⟨u, v, hu, nv, uv, vh⟩ := lobe_open Q k
    have vz : v = Q.z := ((ex u v hu uv).resolve_left nv).resolve_left vh
    obtain ⟨y, oy, wy⟩ := hu.go (vz ▸ uv)
    have zi : ∀ u, Q.Lobe i u → ¬ G.adj u Q.z := fun u h => P.z_free gi Sl W' (fun v h => ⟨AO v h.1, h.2⟩) oy wy h
    have zj : ∀ u, Q.Lobe j u → ¬ G.adj u Q.z := fun u h => P.swap.z_free gj Sl W' (fun v h => ⟨AO v h.1, fun q => h.2 (q.imp P.K_eq.1 id)⟩) oy wy h
    -- so both near lobes touch the far door
    obtain ⟨u₁, v₁, hu₁, nv₁, uv₁, vh₁⟩ := lobe_open Q i
    have e₁ : v₁ = Q.d k := by
      rcases ga.exits P hu₁ uv₁ with h | h | h | h
      · exact (nv₁ h).elim
      · exact (vh₁ h).elim
      · exact (zi u₁ hu₁ (h ▸ uv₁)).elim
      · exact h
    obtain ⟨u₂, v₂, hu₂, nv₂, uv₂, vh₂⟩ := lobe_open Q j
    have e₂ : v₂ = Q.d k := by
      rcases gb.exits P.swap hu₂ uv₂ with h | h | h | h
      · exact (nv₂ h).elim
      · exact (vh₂ h).elim
      · exact (zj u₂ hu₂ (h ▸ uv₂)).elim
      · exact h
    obtain ⟨x₁, o₁, w₁⟩ := hu₁.go (e₁ ▸ uv₁)
    obtain ⟨x₂, o₂, w₂⟩ := hu₂.go (e₂ ▸ uv₂)
    obtain ⟨y₁, o₁', s₁⟩ := o₁.other
    have hij := gb.hub_out P.swap
    have dis : ∀ v, Q.Lobe i v → Q.Lobe j v → False := fun v a b => lobe_apart hij (fun u h => ga.no_hub P h) a b
    have win₁ := (par dis (way_send w₁ (Lobe.nO (Q.Od k))) (way_send w₂ (Lobe.nO (Q.Od k)))).trans (Q.door_r k)
    have win₂ := ga.win P.far o₁'
    refine P.no (Q.wins P.ij P.ik P.jk (fun v h => h.elim (fun h => h.K.odd) fun h => h.K.odd)
      (fun v h => h.elim (fun h => (ga.sub v h).odd) fun h => h ▸ Q.Oh i) (fun v a b => ?_)
      (fun v => by have := s₁ v; have := o₂.le v; have := (Q.ownA k).le v; simp only [addBoard]; omega) win₁ win₂)
    rcases b with b | b
    · exact P.dis (a.elim (fun a => a.K) fun a => P.K_eq.1 a.K) (ga.sub v b)
    · exact a.elim (fun a => a.ne b) fun a => hij (b ▸ a)

end Pair

/-- **Two groups together, one apart: two wins.** -/
theorem two_apart (Q : Sext G r C) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (near : Q.K i (Q.h j)) (far : ¬ Q.K i (Q.h k)) :
    Delivers G C r 2 := Classical.byContradiction fun no => Pair.closed (Q := Q) ⟨ij, ik, jk, near, far, no⟩

end Sext
end Seven
#print axioms Seven.Sext.two_apart
