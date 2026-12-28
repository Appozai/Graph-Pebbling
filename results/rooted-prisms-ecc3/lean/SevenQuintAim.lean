import SevenQuintDoor

/-! # Aim three pairs at one hub and a second target

    `Quint.closed_or_lane`: two units in a set whose exits are doors or `r` win inside it.
    `Quint.split_win`: a set of odd sites with no odd exit, two units inside and two outside: two wins.
    `Quint.aim`: three units flow to sinks with bounds, or a set of odd sites with small cost holds them back.
    `Quint.pocket_cut`: `a₂, b₂, e` bring one pebble to `h₁` and one to `r` (two wins), or one odd site holds all three back. -/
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

namespace Quint
variable {E : Board V} (Q : Quint G r E)

theorem closed_or_lane {K : V → Prop} {x y : V} (KO : ∀ v, K v → Q.O v) (hx : K x) (hy : K y)
    (ex : ∀ a b, K a → G.adj a b → K b ∨ b = r ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃) :
    Can G (onSet K ⊞ (single x 2 ⊞ single y 2)) (single r 1) := by
  classical
  have Kr : ¬ K r := fun h => (KO _ h).1 rfl
  by_cases lx : Way G K r x
  · exact (way_send lx Kr).more fun v => by simp only [addBoard]; omega
  by_cases ly : Way G K r y
  · exact (way_send ly Kr).more fun v => by simp only [addBoard]; omega
  obtain ⟨K', hK'⟩ : ∃ K' : V → Prop, ∀ v, K' v ↔ Join G K x v ∨ Join G K y v := ⟨_, fun _ => Iff.rfl⟩
  have sub : ∀ v, K' v → K v := fun v h => ((hK' v).1 h).elim Join.last Join.last
  refine (Q.closed_win (K := K') (fun v h => KO v (sub v h)) ((hK' _).2 (.inl (.refl hx))) ((hK' _).2 (.inr (.refl hy))) fun a b ha ab => ?_).more fun v => ?_
  · rcases ex a b (sub a ha) ab with h | h | h
    · exact .inl ((hK' b).2 (((hK' a).1 ha).imp (fun j => j.tail ab h) fun j => j.tail ab h))
    · subst h
      exact (((hK' a).1 ha).elim (fun j => lx (join_way j ab)) fun j => ly (join_way j ab)).elim
    · exact .inr h
  · have : onSet K' v ≤ onSet K v := onSet_mono sub v
    simp only [addBoard]; omega

/-- A set of odd sites with no odd exit splits the board. -/
theorem split_win {K : V → Prop} {x y z w : V} (KO : ∀ v, K v → Q.O v) (shut : ∀ a b, K a → G.adj a b → Q.O b → K b)
    (hx : K x) (hy : K y) (hz : Q.O z ∧ ¬ K z) (hw : Q.O w ∧ ¬ K w)
    (le : ∀ v, single x 2 v + single y 2 v + single z 2 v + single w 2 v ≤ Q.u v) : Delivers G E r 2 := by
  have not : ∀ b, ¬ Q.O b → b = r ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃ := fun b h => Classical.byContradiction fun no =>
    h ⟨fun e => no (.inl e), fun e => no (.inr (.inl e)), fun e => no (.inr (.inr (.inl e))), fun e => no (.inr (.inr (.inr e)))⟩
  have A := Q.closed_or_lane KO hx hy fun a b ha ab => by
    by_cases o : Q.O b
    · exact .inl (shut a b ha ab o)
    · exact .inr (not b o)
  have B := Q.closed_or_lane (K := fun v => Q.O v ∧ ¬ K v) (fun v h => h.1) hz hw fun a b ha ab => by
    by_cases o : Q.O b
    · exact .inl ⟨o, fun k => ha.2 (shut b a k (G.symm ab) ha.1)⟩
    · exact .inr (not b o)
  exact Q.play A B KO (fun v h => h.1) (fun v h k => k.2 h) fun v => by have := le v; simp only [addBoard]; omega

/-- `w` is an odd site next to `W`. -/
def Rim (W : V → Prop) (w : V) : Prop := ¬ W w ∧ ∃ u, W u ∧ G.adj u w

open Classical in
/-- **Aim.** -/
theorem aim {x y z : V} (Sink : V → Prop) (cs : V → Nat) (k : Nat) (sx : ¬ Sink x) (sy : ¬ Sink y) (sz : ¬ Sink z) :
    (∃ g : V → Nat, (∀ v, g v ≤ cs v) ∧ (∀ v, ¬ Sink v → g v = 0) ∧ total G.verts g = k ∧
      Can G (onSet Q.O ⊞ (single x 2 ⊞ single y 2 ⊞ single z 2)) (fun v => if Sink v then onSet Q.O v + g v else 0)) ∨
    ∃ W : V → Prop, (∀ v, W v → Q.O v ∧ ¬ Sink v) ∧
      total G.verts (fun v => if ¬ W v ∧ Q.O v then (single x 1 ⊞ single y 1 ⊞ single z 1) v else 0) +
      total G.verts (fun w => if ¬ W w ∧ ∃ u, W u ∧ G.adj u w then (if Sink w then cs w else if Q.O w then 1 else 0) else 0) < k := by
  let sup : V → Nat := single x 1 ⊞ single y 1 ⊞ single z 1
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v h => by
    have a : v ≠ x := fun e => sx (e ▸ h)
    have b : v ≠ y := fun e => sy (e ▸ h)
    have c : v ≠ z := fun e => sz (e ▸ h)
    simp [sup, addBoard, single, a, b, c]
  rcases menger_cap (G := G) sup cs Q.O Sink k sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨X, no, few⟩
  · refine .inl ⟨fun v => if Sink v then into G m v else 0, fun v => ?_, fun v h => by simp [h], hit, ?_⟩
    · by_cases h : Sink v
      · simp only [if_pos h]; exact cap v h
      · simp only [if_neg h]; exact Nat.zero_le _
    · have c := can_of_menger_cap (B := onSet Q.O ⊞ (single x 2 ⊞ single y 2 ⊞ single z 2)) adj stop bal fun v _ => by
        have t : ∀ a : V, single a 2 v = 2 * single a 1 v := fun a => by simp only [single]; split <;> rfl
        simp only [sup, addBoard, onSet, t]
        by_cases o : Q.O v
        · simp only [if_pos o]; omega
        · simp only [if_neg o]; omega
      refine c.less fun v => ?_
      by_cases h : Sink v
      · simp only [if_pos h, addBoard]; omega
      · simp only [if_neg h]; exact Nat.le_refl _
  · refine .inr ⟨fun v => X v ∧ Q.O v, fun v h => ⟨h.2, no v h.1⟩, Nat.lt_of_le_of_lt (Nat.add_le_add ?_ ?_) few⟩
    · refine total_le_total fun v _ => ?_
      by_cases h : X v <;> by_cases o : Q.O v <;> simp [h, o, sup]
    · refine total_le_total fun v _ => ?_
      by_cases h : ¬ (X v ∧ Q.O v) ∧ ∃ u, (X u ∧ Q.O u) ∧ G.adj u v
      · rw [if_pos h]
        by_cases xv : X v
        · have o : ¬ Q.O v := fun o => h.1 ⟨xv, o⟩
          rw [if_neg (no v xv), if_neg o]; exact Nat.zero_le _
        · obtain ⟨u, hu, uv⟩ := h.2
          rw [if_pos (show ¬ X v ∧ ∃ u, X u ∧ G.adj u v from ⟨xv, u, hu.1, uv⟩)]; exact Nat.le_refl _
      · rw [if_neg h]; exact Nat.zero_le _

/-- A pocket behind one odd site `y`: it holds `a₂, b₂, e`, not `h₁`, and does not touch `r`. -/
structure Pocket (W : V → Prop) (y : V) : Prop where
  sub : ∀ v, W v → Q.O v
  h₁' : ¬ W Q.h₁
  a₂' : W Q.a₂
  b₂' : W Q.b₂
  e' : W Q.e
  y' : Q.O y ∧ ¬ W y
  touch : ∃ u, W u ∧ G.adj u y
  ex : ∀ a b, W a → G.adj a b → W b ∨ b = y ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃

theorem pocket_cut : Delivers G E r 2 ∨ ∃ W y, Q.Pocket W y := by
  classical
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  have hr : Q.h₁ ≠ r := Q.Oh₁.1
  have nS : ∀ {x}, 2 ≤ E x → ¬ (x = Q.h₁ ∨ x = r) := fun h k => k.elim (fun e => (Q.unit_O h).2 (.inl e)) (Q.unit_O h).1.1
  rcases Q.aim (fun v => v = Q.h₁ ∨ v = r) (fun _ => 1) 2 (nS Q.Ea₂) (nS Q.Eb₂) (nS Q.Ee) with ⟨g, cap, zero, sum, can⟩ | ⟨W, sub, few⟩
  · left
    have s : total G.verts g = g Q.h₁ + g r := by
      rw [← t Q.h₁ (g Q.h₁), ← t r (g r), ← total_add]
      refine total_congr fun v _ => ?_
      by_cases a : v = Q.h₁
      · subst a; simp [hr]
      · by_cases b : v = r
        · subst b; simp [hr.symm]
        · simp [a, b, zero v (fun h => h.elim a b)]
    have g1 : g Q.h₁ = 1 := by have := cap Q.h₁; have := cap r; omega
    have g2 : g r = 1 := by have := cap Q.h₁; have := cap r; omega
    have four : Can G (single Q.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers Q.hd₁ Q.d₁r)
    have c := ((Can.move (G := G) Q.a₁h₁).add (Can.move Q.b₁h₁)).add can
    have c' := (c.less (U := single Q.h₁ 4 ⊞ single r 1) fun v => by
      have o : onSet Q.O Q.h₁ = 1 := by simp only [onSet, if_pos Q.Oh₁]
      by_cases a : v = Q.h₁
      · subst a; simp only [addBoard, single, if_true, if_neg hr, true_or, o, g1]; omega
      · by_cases b : v = r
        · subst b; simp only [addBoard, single, if_true, if_neg hr.symm, or_true, g2]; omega
        · simp [addBoard, single, a, b]).trans (four.add (Can.refl (single r 1)))
    refine Q.play_one ((c'.more (B := onSet Q.O ⊞ Q.u) fun v => by simp only [u, addBoard]; omega).less fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    by_cases b : v = r <;> simp [addBoard, single, b]
  · have ha₁ : W Q.a₁ → Q.O Q.h₁ ∧ ¬ W Q.h₁ ∧ ∃ u, W u ∧ G.adj u Q.h₁ := fun h => ⟨Q.Oh₁, fun k => (sub _ k).2 (.inl rfl), _, h, Q.a₁h₁⟩
    have hb₁ : W Q.b₁ → Q.O Q.h₁ ∧ ¬ W Q.h₁ ∧ ∃ u, W u ∧ G.adj u Q.h₁ := fun h => ⟨Q.Oh₁, fun k => (sub _ k).2 (.inl rfl), _, h, Q.b₁h₁⟩
    obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ w, P w ↔ ¬ W w ∧ (Q.O w ∨ w = r) ∧ ∃ u, W u ∧ G.adj u w := ⟨_, fun _ => Iff.rfl⟩
    have c1 : sites G P ≤ total G.verts (fun w => if ¬ W w ∧ ∃ u, W u ∧ G.adj u w then
        (if w = Q.h₁ ∨ w = r then 1 else if Q.O w then 1 else 0) else 0) := by
      refine total_le_total fun v _ => ?_
      by_cases p : P v
      · obtain ⟨p1, p2, p3⟩ := (hP v).1 p
        rw [if_pos (show ¬ W v ∧ ∃ u, W u ∧ G.adj u v from ⟨p1, p3⟩), if_pos p]
        rcases p2 with p2 | p2
        · rw [if_pos p2]; split <;> exact Nat.le_refl _
        · rw [if_pos (Or.inr p2)]; exact Nat.le_refl _
      · rw [if_neg p]; exact Nat.zero_le _
    have c2 : (if W Q.a₂ then 0 else 1) + (if W Q.b₂ then 0 else 1) + (if W Q.e then 0 else 1) ≤
        total G.verts (fun v => if ¬ W v ∧ Q.O v then (single Q.a₂ 1 ⊞ single Q.b₂ 1 ⊞ single Q.e 1) v else 0) := by
      rw [← t Q.a₂ (if W Q.a₂ then 0 else 1), ← t Q.b₂ (if W Q.b₂ then 0 else 1), ← t Q.e (if W Q.e then 0 else 1), ← total_add, ← total_add]
      refine total_le_total fun v _ => ?_
      have oa := (Q.unit_O Q.Ea₂).1; have ob := (Q.unit_O Q.Eb₂).1; have oe := (Q.unit_O Q.Ee).1
      have q : ∀ z, Q.O z → (if v = z then (if W z then 0 else 1) else 0) ≤ if ¬ W v ∧ Q.O v then single z 1 v else 0 := fun z oz => by
        by_cases k : v = z
        · subst k; by_cases w : W v <;> simp [w, oz, single]
        · simp [k]
      have qa := q _ oa; have qb := q _ ob; have qe := q _ oe
      by_cases k : ¬ W v ∧ Q.O v
      · simp only [if_pos k, addBoard] at qa qb qe ⊢; omega
      · simp only [if_neg k] at qa qb qe ⊢; omega
    have tot : (if W Q.a₂ then 0 else 1) + (if W Q.b₂ then 0 else 1) + (if W Q.e then 0 else 1) + sites G P ≤ 1 := by
      have := Nat.lt_of_le_of_lt (Nat.add_le_add c2 (Nat.le_trans c1 (Nat.le_of_eq (total_congr fun v _ => by congr)))) few
      omega
    -- no odd exit: split
    have shutWin : (∀ w, P w → w = r) → (∃ x y, W x ∧ W y ∧ (∀ v, single x 2 v + single y 2 v ≤ single Q.a₂ 2 v + single Q.b₂ 2 v + single Q.e 2 v)) → Delivers G E r 2 := by
      rintro no ⟨x, y, hx, hy, le⟩
      have out : ∀ w, W w → Q.O w := fun w h => (sub w h).1
      have nh : ¬ P Q.h₁ := fun h => hr (no _ h)
      refine Q.split_win (z := Q.a₁) (w := Q.b₁) out (fun a b ha ab ob => Classical.byContradiction fun nb => ?_) hx hy
        ⟨(Q.unit_O Q.Ea₁).1, fun h => nh ((hP _).2 ⟨(ha₁ h).2.1, .inl Q.Oh₁, (ha₁ h).2.2⟩)⟩
        ⟨(Q.unit_O Q.Eb₁).1, fun h => nh ((hP _).2 ⟨(hb₁ h).2.1, .inl Q.Oh₁, (hb₁ h).2.2⟩)⟩ fun v => ?_
      · exact ob.1 (no b ((hP b).2 ⟨nb, .inl ob, a, ha, ab⟩))
      · have := le v; simp only [u, addBoard]; omega
    have none : sites G P = 0 → ∀ w, P w → w = r := fun z w h => by have := sites_drop (G := G) (p := P) h; omega
    by_cases wa : W Q.a₂
    · by_cases wb : W Q.b₂
      · by_cases we : W Q.e
        · by_cases ob : ∃ y, P y ∧ y ≠ r
          · obtain ⟨y, py, yr⟩ := ob
            obtain ⟨p1, p2, p3⟩ := (hP y).1 py
            have one : sites G P ≤ 1 := by omega
            refine .inr ⟨W, y, fun v h => (sub v h).1, fun h => (sub _ h).2 (.inl rfl), wa, wb, we, ⟨p2.resolve_right yr, p1⟩, p3, fun a b ha ab => ?_⟩
            refine Classical.byContradiction fun no => ?_
            have nb : ¬ P b := fun h => no (.inr (.inl (sites_only one py h)))
            have nw : ¬ W b := fun h => no (.inl h)
            exact nb ((hP b).2 ⟨nw, Classical.byContradiction fun k => k (.inl ⟨fun e => k (.inr e), fun e => no (.inr (.inr (.inl e))),
              fun e => no (.inr (.inr (.inr (.inl e)))), fun e => no (.inr (.inr (.inr (.inr e))))⟩), a, ha, ab⟩)
          · exact .inl (shutWin (fun w h => Classical.byContradiction fun k => ob ⟨w, h, k⟩) ⟨_, _, wa, wb, fun v => by omega⟩)
        · exact .inl (shutWin (none (by simp only [if_neg we] at tot; omega)) ⟨_, _, wa, wb, fun v => by omega⟩)
      · by_cases we : W Q.e
        · exact .inl (shutWin (none (by simp only [if_neg wb] at tot; omega)) ⟨_, _, wa, we, fun v => by omega⟩)
        · simp only [if_neg wb, if_neg we] at tot; omega
    · by_cases wb : W Q.b₂
      · by_cases we : W Q.e
        · exact .inl (shutWin (none (by simp only [if_neg wa] at tot; omega)) ⟨_, _, wb, we, fun v => by omega⟩)
        · simp only [if_neg wa, if_neg we] at tot; omega
      · simp only [if_neg wa, if_neg wb] at tot; omega

end Quint
end Seven
#print axioms Seven.Quint.split_win
#print axioms Seven.Quint.aim
#print axioms Seven.Quint.pocket_cut
