import SevenSixNear

/-! # Shape 6B, two groups together, the third apart: part A closed

    `Pair.no_touch`: with no two wins, the lobe of the far group does not touch the door of a near group. -/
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

theorem three_idx {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  have all : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
  exact all i j k l ij ik jk

/-- A two-pair cut inside a lobe: the cut set has the hub and one more site of the part as its only exits. -/
theorem lobe_cut {t : V} {X : V → Prop} (sub : ∀ v, X v → Q.Lobe i v) (nott : ∀ u w, X u → G.adj u w → w ≠ t)
    (ex : ∀ u w, X u → G.adj u w → Q.Lobe i w ∨ w = Q.h i ∨ w = t)
    (alt : (X (Q.a i) ∧ X (Q.b i) ∧ sites G (Shell G (Q.Lobe i) X) ≤ 1) ∨ ((X (Q.a i) ∨ X (Q.b i)) ∧ sites G (Shell G (Q.Lobe i) X) = 0)) :
    ∃ x c, X x ∧ Q.K i c ∧ ¬ X c ∧ ∀ u w, X u → G.adj u w → X w ∨ w = Q.h i ∨ w = c := by
  have hx : ∃ x, X x := alt.elim (fun h => ⟨_, h.1⟩) fun h => h.1.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have le : sites G (Shell G (Q.Lobe i) X) ≤ 1 := by
    rcases alt with h | h
    · exact h.2.2
    · omega
  obtain ⟨x, hx⟩ := hx
  obtain ⟨c, all, hc⟩ := site_name (Q.h i) le
  refine ⟨x, c, hx, ?_, ?_, fun u w hu uw => ?_⟩
  · rcases hc with e | e
    · rw [e]; exact K.hub i
    · exact e.2.1.K
  · rcases hc with e | e
    · rw [e]; exact fun h => (sub _ h).ne rfl
    · exact e.1
  · by_cases hw : X w
    · exact .inl hw
    rcases ex u w hu uw with h | h | h
    · exact .inr (.inr (all w ⟨hw, h, u, hu, uw⟩))
    · exact .inr (.inl h)
    · exact absurd h (nott u w hu uw)

namespace Pair

/-- A way from `z` to the root over odd sites keeps clear of both parts when neither touches the root. -/
theorem outside (P : Q.Pair i j k) (nr : ∀ u, Q.K i u → ¬ G.adj u r) {A : V → Prop} (AO : ∀ v, A v → Q.O v) (w : Way G A r Q.z) :
    Way G (fun v => A v ∧ ¬ (Q.K i v ∨ Q.K k v)) r Q.z := by
  refine way_off w fun c hc w' => ?_
  rcases hc with hc | hc
  · obtain ⟨s, hs, u, hu, us⟩ := K.leave w' hc fun h => h.odd.1 rfl
    rcases hs with e | e
    · exact nr u hu (e ▸ us)
    · exact e.2 (AO s e.1)
  · obtain ⟨s, hs, u, hu, us⟩ := K.leave w' hc fun h => h.odd.1 rfl
    rcases hs with e | e
    · exact P.far_root hu (e ▸ us)
    · exact e.2 (AO s e.1)

theorem no_touch (P : Q.Pair i j k) {u : V} (h : Q.Lobe k u) : ¬ G.adj u (Q.d i) := fun e => by
  classical
  obtain ⟨x, ox, w⟩ := h.go e
  obtain ⟨y, oy, sum⟩ := ox.other
  have g : Q.Gift i k (Q.Lobe k) x := ⟨fun v h => h.K, ox, way_send w fun h => Q.Od i h.K.odd⟩
  -- the near part does not touch the door `k`
  have noD : ∀ u, Q.K i u → ¬ G.adj u (Q.d k) := fun u hu eu => by
    have f := Q.fork_out i (M := Q.K i) (s := Q.a j) (K.hub i) (way_of_join (Q.ah j) (P.near.inside (K.hub i))) ((K.hub i).inside hu) eu fun h => Q.Od k h.odd
    have p := par (T := fun v => v = Q.h k) (fun v a (b : v = Q.h k) => a.elim (fun a => P.far (b ▸ a)) fun a => a.ne b) (par (fun v a b => P.dis a (g.sub v b)) f g.can) (Q.hub1 oy)
    refine P.no (Q.finish P.ij P.ik P.jk (fun v h => h.elim (fun h => h.elim (fun h => h.odd) fun h => h.K.odd) fun h => h ▸ Q.Oh k)
      (fun v => by have := (Q.ownA j).le v; have := sum v; simp only [addBoard]; omega)
      ((p.less (U := (single (Q.d i) 1 ⊞ single (Q.d i) 1) ⊞ (single (Q.d k) 1 ⊞ single (Q.d k) 1)) fun v => by simp only [addBoard]; omega).trans ((Q.door_r i).add (Q.door_r k))))
  have noR : ∀ u, Q.K i u → ¬ G.adj u r := fun u hu => g.no_root P hu
  have ex : ∀ a b, Q.Lobe i a → G.adj a b → Q.Lobe i b ∨ b = Q.h i ∨ b = Q.z := fun a b ha ab => by
    rcases g.exits P ha ab with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact absurd (h ▸ ab) (noD a ha.K)
  have nL : ∀ {v}, ¬ Q.O v → ¬ Q.Lobe i v := fun n h => n h.K.odd
  have idx := three_idx P.ij P.ik P.jk
  have hz : ¬ Way G (fun v => ¬ Q.Lobe i v ∧ v ≠ r ∧ v ≠ Q.h i ∧ v ≠ Q.z ∧ v ≠ Q.d i ∧ v ≠ Q.d j ∧ v ≠ Q.d k) r (Q.h i) := fun w => by
    obtain ⟨s, hs, u, hu, us⟩ := K.leave w (K.hub i) fun h => h.odd.1 rfl
    rcases hs with e | ⟨e, no⟩
    · exact noR u hu (e ▸ us)
    · rcases Q.nO no with q | q | ⟨l, q⟩
      · exact e.2.1 q
      · exact e.2.2.2.1 q
      · rcases idx l with m | m | m <;> subst m
        · exact e.2.2.2.2.1 q
        · exact e.2.2.2.2.2.1 q
        · exact e.2.2.2.2.2.2 q
  have W := (two_exits_way Q.up (Lobe.own (Q.ownA i)) (nL Q.Or) (Q.Oh i).1 Q.zr (Q.dne i) (Q.dne j) (Q.dne k)
    (fun h => h.ne rfl) (nL Q.Oz) (nL (Q.Od i)) (nL (Q.Od j)) (nL (Q.Od k)) ex).resolve_left hz
  have AO : ∀ v, (¬ Q.Lobe i v ∧ v ≠ r ∧ v ≠ Q.h i ∧ v ≠ Q.z ∧ v ≠ Q.d i ∧ v ≠ Q.d j ∧ v ≠ Q.d k) → Q.O v := fun v h =>
    ⟨h.2.1, h.2.2.2.1, fun l => by
      rcases idx l with m | m | m <;> subst m
      · exact h.2.2.2.2.1
      · exact h.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2⟩
  have W' := P.outside noR AO W
  rcases reach_two_or_cut (R := Q.Lobe i) (Lobe.own (Q.ownA i)) (Lobe.own (Q.ownB i)) (nL Q.Oz) with c | ⟨X, sub, nott, alt⟩
  · -- both pairs of `i` go to `z`, and from there to the root
    have c₁ : Can G (onSet (Q.Lobe i) ⊞ Q.u i) (single Q.z 2) := c.more fun v => by simp only [addBoard, Sext.u]; omega
    have win₁ := chain c₁ W' (fun h => h.1.2.1 rfl) fun v a b => b.2 (.inl a.K)
    -- a pair of `j` goes through the hub `i` to the door
    have aj : ¬ Q.Lobe i (Q.a j) := fun h => g.no_hub P h (Q.ah j)
    have jw := Gift.beside aj (P.near.trans ((K.own (Q.ownA j)).mono fun _ h => h))
    have wj : Way G (fun v => Q.K i v ∧ ¬ Q.Lobe i v) (Q.d i) (Q.a j) := join_way jw.symm (Q.hd i)
    have win₂ := (par (fun v a b => P.dis a.1 (g.sub v b)) (way_send wj fun h => Q.Od i h.1.odd) g.can).trans (Q.door_r i)
    exact P.no (Q.wins P.ij P.ik P.jk (fun v h => h.elim (fun h => h.K.odd) fun h => AO v h.1)
      (fun v h => h.elim (fun h => h.1.odd) fun h => h.K.odd)
      (fun v a b => a.elim (fun a => b.elim (fun b => b.2 a) fun b => P.dis a.K b.K)
        fun a => a.2 (b.elim (fun b => .inl b.1) fun b => .inr b.K))
      (fun v => by have := (Q.ownA j).le v; have := g.own.le v; simp only [addBoard]; omega) win₁ win₂)
  · obtain ⟨x₀, c, hx, kc, nc, exX⟩ := lobe_cut sub nott (fun u w h => ex u w (sub _ h)) alt
    have nX : ∀ {v}, ¬ Q.O v → ¬ X v := fun n h => n (sub _ h).K.odd
    have stuck : ∀ s, Q.K i s → ¬ Way G (fun v => ¬ X v ∧ v ≠ r ∧ v ≠ Q.h i ∧ v ≠ c ∧ v ≠ Q.z ∧ v ≠ Q.d i ∧ v ≠ Q.d j) r s := fun s ks w => by
      obtain ⟨s, hs, u, hu, us⟩ := K.leave w ks fun h => h.odd.1 rfl
      rcases hs with e | ⟨e, no⟩
      · exact noR u hu (e ▸ us)
      · rcases Q.nO no with q | q | ⟨l, q⟩
        · exact e.2.1 q
        · exact e.2.2.2.2.1 q
        · rcases idx l with m | m | m <;> subst m
          · exact e.2.2.2.2.2.1 q
          · exact e.2.2.2.2.2.2 q
          · exact noD u hu (q ▸ us)
    rcases two_exits_way Q.up hx (nX Q.Or) (Q.Oh i).1 kc.odd.1 Q.zr (Q.dne i) (Q.dne j) (fun h => (sub _ h).ne rfl) nc
      (nX Q.Oz) (nX (Q.Od i)) (nX (Q.Od j)) exX with w | w
    · exact stuck _ (K.hub i) w
    · exact stuck _ kc w

end Pair
end Sext
end Seven
#print axioms Seven.Sext.Pair.no_touch
