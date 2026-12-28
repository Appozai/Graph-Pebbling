import SevenSixPrice

/-! # Shape 6B in symmetric form

    `Sext G r C`: three full groups `(a i, b i, h i, d i)`, `i : Fin 3`, and one more empty site `z`.
    `FFFs.sext` : every `FFFs` board has this form.
    Plays: `feed` (a unit at a hub), `feedd` (a unit at a door), `fork` and `fork_out` (a hub with one unit from outside
    gives one unit at its door and one unit at any site next to the part). -/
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

/-- Two plays on disjoint sites. -/
theorem par {S T : V → Prop} {U W X Y : Board V} (dis : ∀ v, S v → T v → False) (c : Can G (onSet S ⊞ U) X)
    (c' : Can G (onSet T ⊞ W) Y) : Can G (onSet (fun v => S v ∨ T v) ⊞ (U ⊞ W)) (X ⊞ Y) :=
  (c.add c').more fun v => by
    have := dis v
    simp only [addBoard, onSet]
    by_cases s : S v <;> by_cases t : T v <;> simp [s, t] at this ⊢ <;> omega

/-- More sites and more pebbles. -/
theorem wider {S T : V → Prop} {U W X : Board V} (c : Can G (onSet S ⊞ U) X) (sub : ∀ v, S v → T v) (le : ∀ v, U v ≤ W v) :
    Can G (onSet T ⊞ W) X :=
  c.more fun v => by
    have := sub v; have := le v
    simp only [addBoard, onSet]
    by_cases s : S v <;> by_cases t : T v <;> simp [s, t] at * <;> omega

theorem way_of_join {S : V → Prop} {x a v : V} (e : G.adj x a) (j : Join G S a v) : Way G S v x := by
  induction j with
  | refl _ => exact .edge e
  | tail j ab _ ih => exact ih.snoc j.last ab

theorem way_not_mem {S : V → Prop} {t x : V} (w : Way G S t x) : Way G (fun v => S v ∧ v ≠ t) t x :=
  (way_hit t w).elim id fun h => h.2

theorem way_mono {S T : V → Prop} {t x : V} (w : Way G S t x) (h : ∀ v, S v → T v) : Way G T t x := w.mono h

structure Sext (G : Graph V) (r : V) (C : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  z : V
  d : Fin 3 → V
  h : Fin 3 → V
  a : Fin 3 → V
  b : Fin 3 → V
  dr : ∀ i, G.adj (d i) r
  dd : ∀ i j, i ≠ j → d i ≠ d j
  zr : z ≠ r
  dz : ∀ i, d i ≠ z
  hh : ∀ i j, i ≠ j → h i ≠ h j
  Cr : C r = 0
  Cd : ∀ i, C (d i) = 0
  Cz : C z = 0
  odd : ∀ v, v ≠ r → v ≠ z → (∀ i, v ≠ d i) → C v % 2 = 1
  hd : ∀ i, G.adj (h i) (d i)
  ah : ∀ i, G.adj (a i) (h i)
  bh : ∀ i, G.adj (b i) (h i)
  Ch : ∀ i, C (h i) = 1
  hr : ∀ i, ¬ G.adj (h i) r
  hdn : ∀ i j, i ≠ j → ¬ G.adj (h i) (d j)
  fit : ∀ v, onSet (fun x => C x % 2 = 1) v + (single (a 0) 2 v + single (b 0) 2 v) + (single (a 1) 2 v + single (b 1) 2 v) +
    (single (a 2) 2 v + single (b 2) 2 v) ≤ C v

def FFFs.sext {C : Board V} (D : FFFs G r C) : Nonempty (Sext G r C) := by
  obtain ⟨a₁, b₁, a₁h, b₁h, e₁⟩ := FFFs.full_two_pairs_eq D D.f₁
  obtain ⟨a₂, b₂, a₂h, b₂h, e₂⟩ := FFFs.full_two_pairs_eq D D.f₂
  obtain ⟨a₃, b₃, a₃h, b₃h, e₃⟩ := FFFs.full_two_pairs_eq D D.f₃
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨{ up := D.up, conn := D.conn, z := D.z, d := fun i => if i = 0 then D.w₁ else if i = 1 then D.w₂ else D.w₃,
            h := fun i => if i = 0 then D.h₁ else if i = 1 then D.h₂ else D.h₃,
            a := fun i => if i = 0 then a₁ else if i = 1 then a₂ else a₃,
            b := fun i => if i = 0 then b₁ else if i = 1 then b₂ else b₃,
            dr := ?_, dd := ?_, zr := D.zr, dz := ?_, hh := ?_, Cr := D.root, Cd := ?_, Cz := D.cz, odd := ?_, hd := ?_, ah := ?_,
            bh := ?_, Ch := ?_, hr := ?_, hdn := ?_, fit := ?_ }⟩
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.door.1, D.f₂.door.1, D.f₃.door.1]
  · intro i j; rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;>
      simp [D.dw₁₂, D.dw₁₃, D.dw₂₃, D.dw₁₂.symm, D.dw₁₃.symm, D.dw₂₃.symm]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.dz₁.symm, D.dz₂.symm, D.dz₃.symm]
  · intro i j; rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;>
      simp [D.dh₁₂, D.dh₁₃, D.dh₂₃, D.dh₁₂.symm, D.dh₁₃.symm, D.dh₂₃.symm]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.door.2, D.f₂.door.2, D.f₃.door.2]
  · intro v vr vz vd
    have v0 := vd 0; have v1 := vd 1; have v2 := vd 2
    simp at v0 v1 v2
    apply Classical.byContradiction; intro e
    rcases D.only_zero v ((D.not_O_iff_zero v).1 e) with h | h | h | h | h
    · exact vr h
    · exact v0 h
    · exact v1 h
    · exact v2 h
    · exact vz h
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.hw, D.f₂.hw, D.f₃.hw]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [a₁h, a₂h, a₃h]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [b₁h, b₂h, b₃h]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.hub, D.f₂.hub, D.f₃.hub]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.h₁_nr, D.h₂_nr, D.h₃_nr]
  · intro i j; rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;>
      simp [D.h₁_nw₂, D.h₁_nw₃, D.h₂_nw₁, D.h₂_nw₃, D.h₃_nw₁, D.h₃_nw₂]
  · intro v
    have c := D.cover v
    rw [e₁ v, e₂ v, e₃ v] at c
    simp; omega

namespace Sext
variable {C : Board V} (Q : Sext G r C)

/-- The odd sites. -/
def O (v : V) : Prop := v ≠ r ∧ v ≠ Q.z ∧ ∀ i, v ≠ Q.d i
/-- The two pairs of group `i`. -/
def u (i : Fin 3) : Board V := single (Q.a i) 2 ⊞ single (Q.b i) 2

theorem O_iff {v : V} : Q.O v ↔ C v % 2 = 1 :=
  ⟨fun h => Q.odd v h.1 h.2.1 h.2.2, fun h => ⟨fun e => by rw [e, Q.Cr] at h; omega, fun e => by rw [e, Q.Cz] at h; omega, fun i e => by rw [e, Q.Cd] at h; omega⟩⟩

theorem fits {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (v : V) : onSet Q.O v + Q.u i v + Q.u j v + Q.u k v ≤ C v := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have f := Q.fit v
  have e : onSet Q.O v = onSet (fun x => C x % 2 = 1) v := by
    have := Q.O_iff (v := v)
    simp only [onSet]
    by_cases h : Q.O v
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg fun k => h (this.2 k)]
  rw [e]
  simp only [u, addBoard]
  rcases all i with h | h | h <;> rcases all j with h' | h' | h' <;> rcases all k with h'' | h'' | h'' <;> subst h <;> subst h' <;> subst h'' <;>
    first | exact absurd rfl ij | exact absurd rfl ik | exact absurd rfl jk | omega

theorem nO {v : V} (h : ¬ Q.O v) : v = r ∨ v = Q.z ∨ ∃ i, v = Q.d i := Classical.byContradiction fun no =>
  h ⟨fun e => no (.inl e), fun e => no (.inr (.inl e)), fun i e => no (.inr (.inr ⟨i, e⟩))⟩
theorem Od (i : Fin 3) : ¬ Q.O (Q.d i) := fun h => h.2.2 i rfl
theorem Oz : ¬ Q.O Q.z := fun h => h.2.1 rfl
theorem Or : ¬ Q.O r := fun h => h.1 rfl
theorem Oh (i : Fin 3) : Q.O (Q.h i) := Q.O_iff.2 (by rw [Q.Ch])
theorem dne (i : Fin 3) : Q.d i ≠ r := fun e => by have := Q.dr i; rw [e] at this; exact G.irrefl _ this

/-- `x` is one of the two pair sites of group `i`. -/
def Own (i : Fin 3) (x : V) : Prop := x = Q.a i ∨ x = Q.b i
theorem ownA (i : Fin 3) : Q.Own i (Q.a i) := .inl rfl
theorem ownB (i : Fin 3) : Q.Own i (Q.b i) := .inr rfl
theorem Own.hub {Q : Sext G r C} {i : Fin 3} {x : V} (o : Q.Own i x) : G.adj x (Q.h i) := by
  rcases o with e | e
  · rw [e]; exact Q.ah i
  · rw [e]; exact Q.bh i
/-- The other pair site. -/
theorem Own.other {Q : Sext G r C} {i : Fin 3} {x : V} (o : Q.Own i x) : ∃ y, Q.Own i y ∧ ∀ v, single x 2 v + single y 2 v = Q.u i v := by
  rcases o with e | e
  · exact ⟨Q.b i, .inr rfl, fun v => by rw [e]; rfl⟩
  · exact ⟨Q.a i, .inl rfl, fun v => by rw [e]; simp only [u, addBoard]; omega⟩

theorem own_big {i : Fin 3} {x : V} (o : Q.Own i x) : 2 ≤ C x := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have f := Q.fit x
  rcases o with e | e <;> rcases all i with h | h | h <;> subst h <;> subst e <;> simp only [single, if_true] at f <;> omega
theorem Own.O {Q : Sext G r C} {i : Fin 3} {x : V} (o : Q.Own i x) : Q.O x := by
  have := Q.own_big o
  exact ⟨fun e => by rw [e, Q.Cr] at this; omega, fun e => by rw [e, Q.Cz] at this; omega, fun i e => by rw [e, Q.Cd] at this; omega⟩
theorem Own.ne_hub {Q : Sext G r C} {i : Fin 3} {x : V} (o : Q.Own i x) (j : Fin 3) : x ≠ Q.h j := fun e => by
  have := Q.own_big o; rw [e, Q.Ch] at this; omega

/-- **Two wins from one play.** -/
theorem finish {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {S : V → Prop} {U : Board V} (SO : ∀ v, S v → Q.O v)
    (le : ∀ v, U v ≤ Q.u i v + Q.u j v + Q.u k v) (c : Can G (onSet S ⊞ U) (single r 1 ⊞ single r 1)) : Delivers G C r 2 := by
  refine Can.deliver.1 ((c.less fun v => ?_).more fun v => ?_)
  · simp only [addBoard, single]; split <;> omega
  · have f := Q.fits ij ik jk v; have l := le v
    have : onSet S v ≤ onSet Q.O v := by
      have := SO v
      simp only [onSet]; by_cases s : S v
      · rw [if_pos s, if_pos (this s)]; exact Nat.le_refl _
      · rw [if_neg s]; omega
    simp only [addBoard]; omega

/-- Two wins on disjoint sites. -/
theorem wins {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {S T : V → Prop} {U W : Board V} (SO : ∀ v, S v → Q.O v) (TO : ∀ v, T v → Q.O v)
    (dis : ∀ v, S v → T v → False) (le : ∀ v, U v + W v ≤ Q.u i v + Q.u j v + Q.u k v)
    (c : Can G (onSet S ⊞ U) (single r 1)) (c' : Can G (onSet T ⊞ W) (single r 1)) : Delivers G C r 2 :=
  Q.finish ij ik jk (fun v h => h.elim (SO v) (TO v)) le (par dis c c')

theorem door_r (i : Fin 3) : Can G (single (Q.d i) 1 ⊞ single (Q.d i) 1) (single r 1) :=
  (Can.move (Q.dr i)).more fun v => by simp only [addBoard, single]; split <;> omega

/-- One own pair gives a unit at the door. -/
theorem hub1 {i : Fin 3} {y : V} (o : Q.Own i y) : Can G (onSet (fun v => v = Q.h i) ⊞ single y 2) (single (Q.d i) 1) :=
  (LeafFiveProof.can_half_door o.hub (Q.hd i)).more fun v => by
    simp only [addBoard, onSet, single]
    by_cases e : v = Q.h i <;> simp [e] <;> omega

/-- **Feed the hub.** -/
theorem feed (i : Fin 3) {S : V → Prop} {U : Board V} (nh : ¬ S (Q.h i)) (arr : Can G (onSet S ⊞ U) (single (Q.h i) 1)) :
    Can G (onSet (fun v => S v ∨ v = Q.h i) ⊞ (Q.u i ⊞ U)) (single r 1) := hub_three (Q.ah i) (Q.bh i) (Q.hd i) (Q.dr i) nh arr

/-- **Feed the door.** -/
theorem feedd {i : Fin 3} {S : V → Prop} {U : Board V} {y : V} (o : Q.Own i y) (nh : ¬ S (Q.h i)) (arr : Can G (onSet S ⊞ U) (single (Q.d i) 1)) :
    Can G (onSet (fun v => S v ∨ v = Q.h i) ⊞ (U ⊞ single y 2)) (single r 1) :=
  (par (T := fun v => v = Q.h i) (fun v s (e : v = Q.h i) => nh (e ▸ s)) arr (Q.hub1 o)).trans (Q.door_r i)

/-- **Fork.** The hub gets its own two pairs and one more unit: one unit to the door, one unit to `t`. -/
theorem fork (i : Fin 3) {N F : V → Prop} {U : Board V} {t : V} (arr : Can G (onSet N ⊞ U) (single (Q.h i) 1)) (nN : ¬ N (Q.h i))
    (w : Way G F t (Q.h i)) (nt : ¬ F t) (nF : ¬ F (Q.h i)) (dis : ∀ v, N v → F v → False) :
    Can G (onSet (fun v => N v ∨ F v ∨ v = Q.h i) ⊞ (Q.u i ⊞ U)) (single (Q.d i) 1 ⊞ single t 1) := by
  have four : Can G (onSet (fun v => N v ∨ v = Q.h i) ⊞ (Q.u i ⊞ U)) (single (Q.h i) 4) := by
    have s := ((Can.move (Q.ah i)).add (Can.move (Q.bh i))).add ((Can.refl (G := G) (single (Q.h i) 1)).add arr)
    refine (s.more fun v => ?_).less fun v => ?_
    · simp only [addBoard, onSet, single, u]
      by_cases e : v = Q.h i
      · subst e; simp [nN]; omega
      · by_cases t : N v <;> simp [e, t] <;> omega
    · by_cases e : v = Q.h i <;> simp [addBoard, single, e]
  have out : Can G (onSet F ⊞ single (Q.h i) 4) (single (Q.d i) 1 ⊞ single t 1) :=
    ((Can.move (Q.hd i)).add (way_send w nt)).more fun v => by simp only [addBoard, single]; split <;> omega
  refine (((Can.refl (G := G) (onSet F)).add four).more fun v => ?_).trans out
  simp only [addBoard, onSet, single]
  have := dis v
  by_cases e : v = Q.h i
  · subst e; simp [nN, nF]
  · by_cases t : N v <;> by_cases f : F v <;> simp [e, t, f] at this ⊢ <;> omega

/-- **Fork out.** `M` is joined to the hub `i` inside itself; a unit `s` walks to the hub inside `M`; `t` is next to `M`. -/
theorem fork_out (i : Fin 3) {M : V → Prop} {s t e : V} (Mh : M (Q.h i)) (hs : Way G M (Q.h i) s) (je : Join G M (Q.h i) e) (et : G.adj e t) (nt : ¬ M t) :
    Can G (onSet M ⊞ (Q.u i ⊞ single s 2)) (single (Q.d i) 1 ⊞ single t 1) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : V → Prop, ∀ v, F v ↔ M v ∧ v ≠ Q.h i := ⟨_, fun _ => Iff.rfl⟩
  have out : Way G F t (Q.h i) := way_mono (join_way je et).simple fun v h => (hF v).2 h
  by_cases w : Way G F t s
  · have p := par (fun v s e => ((hF v).1 s).2 e) (way_send w fun h => nt ((hF _).1 h).1) (Q.hub1 (Q.ownA i))
    refine (wider p (T := M) (W := Q.u i ⊞ single s 2) (fun v h => h.elim (fun h => ((hF v).1 h).1) fun h => h ▸ Mh) fun v => ?_).less fun v => ?_
    · simp only [addBoard, u]; omega
    · simp only [addBoard]; omega
  · have ws : Way G F (Q.h i) s := way_mono (way_not_mem hs) fun v h => (hF v).2 h
    obtain ⟨N, hN⟩ : ∃ N : V → Prop, ∀ v, N v ↔ F v ∧ Way G F s v := ⟨_, fun _ => Iff.rfl⟩
    have wN : Way G N (Q.h i) s := way_mono (Way.keep2 ws) fun v h => (hN v).2 h
    have out' := way_off out (N := N) fun c hc k => w (way_join ((hN c).1 hc).2.rev ((hN c).1 hc).1 k)
    have nh : ¬ F (Q.h i) := fun h => ((hF _).1 h).2 rfl
    have p := Q.fork i (way_send wN fun h => nh ((hN _).1 h).1) (fun h => nh ((hN _).1 h).1) out' (fun h => nt ((hF _).1 h.1).1) (fun h => nh h.1) (fun v a b => b.2 a)
    refine wider p (fun v h => ?_) fun v => Nat.le_refl _
    rcases h with h | h | h
    · exact ((hF v).1 ((hN v).1 h).1).1
    · exact ((hF v).1 h.1).1
    · exact h ▸ Mh

end Sext
end Seven
#print axioms Seven.FFFs.sext
#print axioms Seven.Sext.fork_out
#print axioms Seven.Sext.feedd
