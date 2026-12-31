import SevenOpen
import SevenCutFlow

/-! # A region with two exits lets two pebbles out
    `R` is a set of odd sites, every way out of `R` ends in `d` or `c`, and the pairs `U` sit on `R`.
    `three_out`: any three pairs put two pebbles on `d` or two on `c`, using `R` only.
    `group_out`: for a full group whose hub is next to `d`, its two pairs are enough.
    `full_exit`: so a full group in such a region wins inside it, or puts two pebbles on the other exit.
    Needs the price hypothesis and pairs(C) <= even sites(C) + 2. Any graph, no distance, cost or connectivity. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

open Classical in
/-- One pebble on every site of `R` and the pairs `U` on top. -/
noncomputable def loaded (R : V → Prop) (U : V → Nat) : Board V := fun v => if R v then 1 + 2 * U v else 0

/-- The sites of `R` next to `X` and outside it. -/
def Shell (G : Graph V) (R X : V → Prop) (w : V) : Prop := ¬ X w ∧ R w ∧ ∃ u, X u ∧ G.adj u w

open Classical in
/-- Two pebbles reach `c`, or one site cuts all pairs but at most one from `c`. -/
theorem flow_out {R : V → Prop} {U : V → Nat} {c : V} (cR : ¬ R c) (on : ∀ v, 1 ≤ U v → R v) :
    Delivers G (loaded R U) c 2 ∨ ∃ X : V → Prop, (∀ u w, X u → G.adj u w → w ≠ c) ∧
      total G.verts (fun v => if X v then 0 else U v) + sites G (Shell G R X) ≤ 1 := by
  have uc : ∀ v, v = c → U v = 0 := fun v e => by
    apply Classical.byContradiction; intro h
    exact cR (e ▸ on v (by omega))
  rcases vertex_menger_supply (G := G) U R (fun v => v = c) 2 uc with ⟨m,adj,stop,hit,bal⟩ | ⟨X,_,no,few⟩
  · left
    refine delivers_of_flowK (m := m) ⟨adj,stop c rfl,?_,fun v vc => ?_⟩
    · have e := total_ite_eq G.nodup (G.complete c) (into G m c)
      have : total G.verts (fun v => if v = c then into G m v else 0) = into G m c := by
        rw [← e]
        exact total_congr fun v _ => by by_cases h : v = c <;> simp [h]
      have hit' : into G m c = 2 := by
        rw [← this]
        exact (total_congr fun v _ => by congr).trans hit
      omega
    · obtain ⟨a,b,z⟩ := bal v vc
      by_cases h : R v
      · have := b h; simp only [loaded,if_pos h]; omega
      · have := z h
        have : U v = 0 := by
          apply Classical.byContradiction; intro k
          exact h (on v (by omega))
        omega
  · right
    refine ⟨X,no,?_⟩
    have a : total G.verts (fun v => if X v then 0 else U v) = total G.verts (fun v => if ¬ X v then U v else 0) :=
      total_congr fun v _ => by by_cases h : X v <;> simp [h]
    have b : sites G (Shell G R X) = card G (fun w => ¬ X w ∧ R w ∧ ∃ u, X u ∧ G.adj u w) := by
      unfold sites card Shell; exact total_congr fun v _ => by congr
    rw [a,b]; omega

/-- Two cuts, one for each exit, cannot have a common site inside. -/
theorem exits_shut {C : Board V} (all : Priced G r C) {R X Y : V → Prop} {x d c : V}
    (exit : ∀ u v, R u → G.adj u v → R v ∨ v = d ∨ v = c) (rR : ¬ R r) (dr : r ≠ d) (cr : r ≠ c)
    (hx : R x) (xX : X x) (xY : Y x) (noc : ∀ u w, X u → G.adj u w → w ≠ c)
    (nod : ∀ u w, Y u → G.adj u w → w ≠ d)
    (few : sites G (Shell G R X) + sites G (Shell G R Y) + pairSum G C ≤ evenCount G C + 4) : False := by
  classical
  have two : sites G (fun v => v = d ∨ v = c) ≤ 2 := by
    have a := sites_or (G := G) (fun v => v = d) (fun v => v = c)
    have one : ∀ a : V, sites G (fun v => v = a) ≤ 1 := fun a =>
      Classical.byContradiction fun h => by
        obtain ⟨v,e,n⟩ := sites_two (G := G) (p := fun v => v = a) (by omega) a
        exact n e
    have := one d; have := one c; omega
  have both := sites_or (G := G) (Shell G R X) (Shell G R Y)
  obtain ⟨t,q,a,b,e⟩ := region_open (G := G) (r := r) (H := fun v => Shell G R X v ∨ Shell G R Y v)
    (Q := fun v => v = d ∨ v = c) all hx
    (fun h => h.elim (fun h => h.1 xX) (fun h => h.1 xY)) exit
    (fun v h => h.elim (fun h => h.2.1) (fun h => h.2.1)) rR
    (fun h => h.elim dr cr) (by omega)
  have stay : ∀ {a b}, Comp G (onSet fun v => R v ∧ ¬ (Shell G R X v ∨ Shell G R Y v)) a b → X a → Y a →
      X b ∧ Y b := by
    intro a b w
    induction w with
    | refl _ => exact fun h k => ⟨h,k⟩
    | @step u v w _ e q ih =>
      intro h k
      have i := (onSet_pos (S := fun v => R v ∧ ¬ (Shell G R X v ∨ Shell G R Y v))).1 q.left
      exact ih (Classical.byContradiction fun n => i.2 (.inl ⟨n,i.1,u,h,e⟩))
        (Classical.byContradiction fun n => i.2 (.inr ⟨n,i.1,u,k,e⟩))
  obtain ⟨tX,tY⟩ := stay a xX xY
  exact e.elim (fun e => nod t q tY b e) (fun e => noc t q tX b e)

/-- **Three pairs in a region with two exits.** -/
theorem three_out {C : Board V} (all : Priced G r C) (few : pairSum G C ≤ evenCount G C + 2) {R : V → Prop}
    {U : V → Nat} {d c : V} (exit : ∀ u v, R u → G.adj u v → R v ∨ v = d ∨ v = c) (rR : ¬ R r) (dr : r ≠ d)
    (cr : r ≠ c) (dR : ¬ R d) (cR : ¬ R c) (on : ∀ v, 1 ≤ U v → R v) (three : 3 ≤ total G.verts U) :
    Delivers G (loaded R U) d 2 ∨ Delivers G (loaded R U) c 2 := by
  classical
  rcases flow_out (G := G) dR on with h | ⟨Y,nod,y⟩
  · exact .inl h
  rcases flow_out (G := G) cR on with h | ⟨X,noc,x⟩
  · exact .inr h
  exfalso
  have : ∃ v, 1 ≤ U v ∧ X v ∧ Y v := by
    apply Classical.byContradiction; intro no
    have le : total G.verts U ≤ total G.verts (fun v => (if X v then 0 else U v) + if Y v then 0 else U v) :=
      total_le_total fun v _ => by
        by_cases a : X v
        · by_cases b : Y v
          · have : U v = 0 := by
              apply Classical.byContradiction; intro k
              exact no ⟨v,by omega,a,b⟩
            omega
          · simp only [if_neg b]; omega
        · simp only [if_neg a]; omega
    rw [total_add] at le
    have x' : total G.verts (fun v => if X v then 0 else U v) ≤ 1 := by
      refine Nat.le_trans (Nat.le_of_eq (total_congr fun v _ => by congr)) (Nat.le_trans (Nat.le_add_right _ _) x)
    have y' : total G.verts (fun v => if Y v then 0 else U v) ≤ 1 := by
      refine Nat.le_trans (Nat.le_of_eq (total_congr fun v _ => by congr)) (Nat.le_trans (Nat.le_add_right _ _) y)
    omega
  obtain ⟨v,u,a,b⟩ := this
  exact exits_shut all exit rR dr cr (on v u) a b noc nod (by omega)

/-- **A full group in a region with two exits**, its hub next to one of them. -/
theorem group_out {C : Board V} (all : Priced G r C) (few : pairSum G C ≤ evenCount G C + 2) {R : V → Prop}
    {U : V → Nat} {d c h : V} (exit : ∀ u v, R u → G.adj u v → R v ∨ v = d ∨ v = c) (rR : ¬ R r) (dr : r ≠ d)
    (cr : r ≠ c) (dR : ¬ R d) (cR : ¬ R c) (on : ∀ v, 1 ≤ U v → R v) (two : 2 ≤ total G.verts U)
    (hR : R h) (hd : G.adj h d) (near : ∀ v, 1 ≤ U v → G.adj v h) :
    Delivers G (loaded R U) d 2 ∨ Delivers G (loaded R U) c 2 := by
  classical
  rcases flow_out (G := G) dR on with k | ⟨Y,nod,y⟩
  · exact .inl k
  rcases flow_out (G := G) cR on with k | ⟨X,noc,x⟩
  · exact .inr k
  exfalso
  have pick : ∀ Z : V → Prop, total G.verts (fun v => if Z v then 0 else U v) ≤ 1 → ∃ v, 1 ≤ U v ∧ Z v := by
    intro Z z
    apply Classical.byContradiction; intro no
    have : total G.verts U ≤ total G.verts (fun v => if Z v then 0 else U v) := total_le_total fun v _ => by
      by_cases a : Z v
      · have : U v = 0 := by
          apply Classical.byContradiction; intro k
          exact no ⟨v,by omega,a⟩
        omega
      · simp only [if_neg a]; omega
    omega
  have x' : total G.verts (fun v => if X v then 0 else U v) ≤ 1 := by
    refine Nat.le_trans (Nat.le_of_eq (total_congr fun v _ => by congr)) (Nat.le_trans (Nat.le_add_right _ _) x)
  have y' : total G.verts (fun v => if Y v then 0 else U v) ≤ 1 := by
    refine Nat.le_trans (Nat.le_of_eq (total_congr fun v _ => by congr)) (Nat.le_trans (Nat.le_add_right _ _) y)
  obtain ⟨p,pu,pY⟩ := pick Y y'
  have hY : ¬ Y h := fun k => nod h d k hd rfl
  have sh : 1 ≤ sites G (Shell G R Y) := by
    apply Classical.byContradiction; intro k
    have := sites_drop (G := G) (p := Shell G R Y) (a := h) ⟨hY,hR,p,pY,near p pu⟩
    omega
  obtain ⟨v,u,a⟩ := pick X x'
  have b : Y v := by
    apply Classical.byContradiction; intro n
    have := le_total_of_mem (f := fun v => if Y v then 0 else U v) (G.complete v)
    simp only [if_neg n] at this
    have e : total G.verts (fun v => if Y v then 0 else U v) + sites G (Shell G R Y) ≤ 1 :=
      Nat.le_trans (Nat.le_of_eq (congrArg (· + _) (total_congr fun v _ => by congr))) y
    omega
  exact exits_shut all exit rR dr cr (on v u) a b noc nod (by omega)

/-- Two pairs of an even board of mass four. -/
theorem half_four {A : Board V} (four : mass G A = 4) (even : ∀ v, A v % 2 = 0) :
    total G.verts (fun v => A v / 2) = 2 := by
  have : total G.verts (fun v => A v / 2 + A v / 2) = 4 := by
    rw [← four]; exact total_congr fun v _ => by have := even v; omega
  rw [total_add] at this; omega

/-- **End lemma.** `R` is a set of odd sites holding a full group, and every way out of `R` ends in the door of
    the group or in one more site `c`. Then the group wins inside `R` or puts two pebbles on `c`. -/
theorem full_exit {C A : Board V} {h w c : V} (all : Priced G r C) (few : pairSum G C ≤ evenCount G C + 2)
    (f : FullAt G r C A h w) {R : V → Prop} (odd : ∀ v, R v → C v % 2 = 1) (hR : R h)
    (on : ∀ v, 1 ≤ A v → R v) (exit : ∀ u v, R u → G.adj u v → R v ∨ v = w ∨ v = c) (rR : ¬ R r) (cr : r ≠ c)
    (cR : ¬ R c) :
    Gives G C R (single r 1) ∨ Gives G C R (single c 2) := by
  have wr : G.adj w r := f.door.1
  have wR : ¬ R w := fun k => by have := odd w k; have := f.door.2; omega
  have on' : ∀ v, 1 ≤ A v / 2 → R v := fun v k => on v (by omega)
  have le : leBoard (loaded R fun v => A v / 2) C := fun v => by
    unfold loaded; split
    · next k => have := odd v k; have := f.le v; have := f.even v; show 1 + 2 * (A v / 2) ≤ C v; omega
    · omega
  have ins : ∀ v, 1 ≤ loaded R (fun v => A v / 2) v → R v := fun v k => by
    unfold loaded at k; split at k
    · assumption
    · omega
  have give : ∀ q, Delivers G (loaded R fun v => A v / 2) q 2 → Gives G C R (single q 2) := by
    rintro q ⟨D,a,b⟩
    exact ⟨_,D,le,ins,a,fun y => by
      by_cases e : y = q
      · subst e; simpa only [single,if_true] using b
      · simp only [single,if_neg e]; omega⟩
  rcases group_out all few exit rR (fun e => G.irrefl _ (by rw [← e] at wr; exact wr)) cr wR cR on'
    (Nat.le_of_eq (half_four f.four f.even).symm) hR f.hw (fun v k => f.near v (by omega)) with k | k
  · exact .inl ((give w k).two_at (by simp only [single,if_true]; omega) wr)
  · exact .inr (give c k)
end Seven
#print axioms Seven.full_exit
#print axioms Seven.three_out
#print axioms Seven.group_out
