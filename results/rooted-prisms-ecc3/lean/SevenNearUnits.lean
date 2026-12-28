import SevenSeal

/-! # Units as a function, and the chain law
    `pickU`: `k` units out of a family. `gatherU`: they go to a common neighbour together. `gatherU_up`: a solid pair pays one root-layer pebble.
    `chain_law`, `chain_root`: the law of a path `e, w, r`, in numbers. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- Choose `k` units of a family. -/
theorem pickU {F : V → Prop} {u : V → Nat} : ∀ k, k ≤ total G.verts (fun v => if F v then u v else 0) →
    ∃ W : V → Nat, (∀ v, W v ≤ u v) ∧ (∀ v, ¬ F v → W v = 0) ∧ total G.verts W = k
  | 0, _ => ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ => rfl,total_zero_of_all_zero fun _ _ => rfl⟩
  | k+1, h => by
    obtain ⟨W,le,z,t⟩ := pickU (F:=F) (u:=u) k (by omega)
    obtain ⟨v,fv,lt⟩ : ∃ v, F v ∧ W v < u v := by
      apply Classical.byContradiction; intro no
      have : total G.verts (fun v => if F v then u v else 0) ≤ total G.verts W := total_le_total fun v _ => by
        by_cases fv : F v
        · rw [if_pos fv]; exact Nat.le_of_not_lt fun q => no ⟨v,fv,q⟩
        · rw [if_neg fv]; exact Nat.zero_le _
      omega
    refine ⟨fun x => W x + if x = v then 1 else 0,fun x => ?_,fun x fx => ?_,?_⟩
    · show W x + (if x = v then 1 else 0) ≤ u x
      by_cases xv : x = v
      · subst xv; rw [if_pos rfl]; exact lt
      · rw [if_neg xv]; exact le x
    · have xv : x ≠ v := fun e => fx (e ▸ fv)
      show W x + (if x = v then 1 else 0) = 0
      rw [if_neg xv,z x fx]
    · rw [total_add,t,total_ite_eq G.nodup (G.complete v)]

/-- Units next to `e` go to `e`. -/
theorem gatherU (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {e : V} {W : V → Nat} {k : Nat} (le : ∀ v, 2 * W v ≤ B v) (nb : ∀ v, W v ≠ 0 → G.adj v e)
    (wr : W r = 0) (sum : total G.verts W = k) :
    ¬ Solves (Cart G K2Graph) (two A (fun v => if v = e then B e + k else B v - 2 * W v)) (r,0) := by
  let l : Arcs V := fun a b => if b = e then W a else 0
  have o : ∀ v, outOf G l v = W v := fun v => total_ite_eq G.nodup (G.complete e) _
  have i : ∀ v, into G l v = if v = e then k else 0 := fun v => by
    by_cases h : v = e
    · subst h; rw [if_pos rfl,← sum]; exact total_congr fun a _ => if_pos rfl
    · rw [if_neg h]; exact total_zero_of_all_zero fun a _ => if_neg h
  have we : W e = 0 := Classical.byContradiction fun h => G.irrefl e (nb e h)
  refine flow_loss (l0:=fun _ _ => 0) (l1:=l) bad (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun a b h => ?_) (fun _ => rfl) (fun b => ?_)
    (fun v => by rw [out_blank,into_blank]; omega) (fun v => ?_)
  · by_cases q : b = e
    · simp only [l,if_pos q] at h; rw [q]; exact nb a (by omega)
    · simp only [l,if_neg q] at h; omega
  · simp only [l]; split
    · exact wr
    · rfl
  · rw [o v,i v]
    have := le v
    by_cases h : v = e
    · subst h; rw [if_pos rfl,if_pos rfl,we]; omega
    · rw [if_neg h,if_neg h]; omega

/-- A solid pair next to `e` pays one root-layer pebble there. -/
theorem gatherU_up (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {s e : V} (se : G.adj s e) (a : 1 ≤ A s) (b : 2 ≤ B s) :
    ¬ Solves (Cart G K2Graph) (two (fun v => if v = s then A s - 1 else if v = e then A e + 1 else A v) (fun v => if v = s then B s - 2 else B v)) (r,0) := by
  have h := lifts bad (w:=fun v => if v = s then 1 else 0) (fun v => by
    by_cases vs : v = s
    · subst vs; simp; exact b
    · simp [vs])
  have se' : s ≠ e := adj_ne se
  intro win
  have e0 : hop (fun v => A v + if v = s then 1 else 0) s e = fun v => if v = s then A s - 1 else if v = e then A e + 1 else A v := by
    funext v; simp only [hop]
    by_cases vs : v = s
    · subst vs; simp
    · by_cases ve : v = e
      · subst ve; simp [vs]
      · simp [vs,ve]
  have e1 : (fun v => B v - 2 * if v = s then 1 else 0) = fun v => if v = s then B s - 2 else B v := by
    funext v; by_cases vs : v = s
    · subst vs; simp
    · simp [vs]
  refine h (hop0 se (by simp; omega) ?_)
  rw [e0,e1]; exact win

/-- **The chain law.** `i` pairs of `e` go down to `w`, `j` cross at `e`, `l` root-layer pairs of `e` go to `w`, `m` pairs of `w` cross there. -/
theorem chain_law (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {e w : V} (er : e ≠ r) (ew : G.adj e w) (wr : G.adj w r) (i j l m : Nat)
    (h1 : 2 * i + 2 * j ≤ B e) (h2 : 2 * l ≤ A e + j) (h3 : 2 * m ≤ B w + i) (h4 : 2 ≤ A w + l + m) : False := by
  have ew' : e ≠ w := adj_ne ew
  have wr' : w ≠ r := adj_ne wr
  have b1 := lifts bad (w:=fun v => if v = e then j else 0) (fun v => by
    by_cases ve : v = e
    · subst ve; simp; omega
    · simp [ve])
  have b2 := flow_loss b1 (l0:=copies l e w) (l1:=copies i e w) (fun a b h => copies_adj ew h) (fun a b h => copies_adj ew h)
    (copies_stop er) (copies_stop er) (A':=fun v => if v = w then A w + l else 0) (B':=fun v => if v = w then B w + i else 0)
    (fun v => by
      rw [out_copies,into_copies]
      by_cases vw : v = w
      · subst vw; simp [ew'.symm]
      · by_cases ve : v = e
        · subst ve; simp [vw]; omega
        · simp [vw,ve])
    (fun v => by
      rw [out_copies,into_copies]
      by_cases vw : v = w
      · subst vw; simp [ew'.symm]
      · by_cases ve : v = e
        · subst ve; simp [vw]; omega
        · simp [vw,ve])
  have b3 := lifts b2 (w:=fun v => if v = w then m else 0) (fun v => by
    by_cases vw : v = w
    · subst vw; simp; omega
    · simp [vw])
  exact b3 (hop0 wr (by simp; omega) (done0 (by simp [hop,wr'.symm])))

/-- The same in the donor layer. -/
theorem chain_root (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {e w : V} (er : e ≠ r) (ew : G.adj e w) (wr : G.adj w r) (i m : Nat)
    (h1 : 2 * i ≤ B e) (h3 : 2 * m ≤ B w + i) (h4 : 2 ≤ B r + m) : False := by
  have ew' : e ≠ w := adj_ne ew
  have wr' : w ≠ r := adj_ne wr
  have b2 := flow_loss bad (l0:=fun _ _ => 0) (l1:=addArcs (copies i e w) (copies m w r)) (fun _ _ h => absurd h (Nat.lt_irrefl 0))
    (edge_add (fun a b h => copies_adj ew h) (fun a b h => copies_adj wr h))
    (fun _ => rfl) (fun b => by simp only [addArcs,copies_stop er b,copies_stop wr' b]) (A':=A) (B':=fun v => if v = r then B r + m else 0)
    (fun v => by rw [out_blank,into_blank]; omega)
    (fun v => by
      rw [outOf_addArcs,into_addArcs,out_copies,into_copies,out_copies,into_copies]
      by_cases vr : v = r
      · subst vr; simp [er.symm,wr'.symm]
      · by_cases vw : v = w
        · subst vw; simp [ew'.symm,vr]; omega
        · by_cases ve : v = e
          · subst ve; simp [vw,vr]; omega
          · simp [vw,ve,vr])
  exact b2 (done1 (by simp; omega))
end Seven
