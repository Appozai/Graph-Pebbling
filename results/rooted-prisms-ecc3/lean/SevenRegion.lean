import SevenTopUp

/-! # The price of a region
    Let every even site of `C` be empty. `K` is a set of odd sites, closed under stepping to odd sites.
    `region_law`: if `K` is not next to the root and cannot put two pebbles on any site outside, then `K`
    touches at least `2 pairs(K) + empty(C) + 2 - pairs(C)` empty sites, the root not counted.
    Any graph, any distance, any number of pairs. `K` need not be connected. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `z` lies outside `K` and next to it. -/
def Touch (G : Graph V) (K : V → Prop) (z : V) : Prop := ¬ K z ∧ ∃ v, K v ∧ G.adj v z

/-- With all pairs off `K` removed, only touched sites change outside `K`, and by at most one pebble. -/
theorem region_reach {C : Board V} (zero : ∀ v, C v % 2 = 0 → C v = 0) {K : V → Prop}
    (cl : OddClosed G C K) (one : ∀ z, Touch G K z → ¬ Delivers G (cut C K) z 2) {E : Board V}
    (w : Reach G (strip C fun v => ¬ K v) E) :
    ∃ D, Reach G (cut C K) D ∧ (∀ v, K v → E v = D v) ∧
      (∀ v, ¬ K v → E v = D v + C v % 2) ∧ ∀ v, ¬ K v → D v ≠ 0 → Touch G K v ∧ C v = 0 := by
  classical
  induction w with
  | refl =>
    refine ⟨_,.refl _,?_,?_,?_⟩
    · intro v k; simp [strip,cut,k]
    · intro v k; simp [strip,cut,k]
    · intro v k; simp [cut,k]
  | @tail E F _ s ih =>
    obtain ⟨D,w,inn,out,new⟩ := ih
    obtain ⟨u,v,a,two,h1,h2,h3⟩ := s
    have ku : K u := by
      apply Classical.byContradiction
      intro k
      have e := out u k
      by_cases d : D u = 0
      · omega
      · obtain ⟨t,c⟩ := new u k d
        exact one u t ⟨D,w,by rw [c] at e; omega⟩
    have eu := inn u ku
    have ne : u ≠ v := fun e => G.irrefl _ (e ▸ a)
    let D' : Board V := fun x => if x = u then D u - 2 else if x = v then D v + 1 else D x
    have w' : Reach G (cut C K) D' := by
      refine .tail w ⟨u,v,a,by omega,?_,?_,?_⟩
      · simp [D']; omega
      · simp [D',ne.symm]
      · intro x xu xv; simp [D',xu,xv]
    refine ⟨D',w',?_,?_,?_⟩
    · intro x k
      by_cases xu : x = u
      · subst xu; simp [D']; omega
      · by_cases xv : x = v
        · subst xv; have := inn x k; simp [D',xu]; omega
        · rw [h3 x xu xv,inn x k]; simp [D',xu,xv]
    · intro x k
      have xu : x ≠ u := fun e => k (e ▸ ku)
      by_cases xv : x = v
      · subst xv; have := out x k; simp [D',xu]; omega
      · rw [h3 x xu xv,out x k]; simp [D',xu,xv]
    · intro x k d
      have xu : x ≠ u := fun e => k (e ▸ ku)
      by_cases xv : x = v
      · subst xv
        refine ⟨⟨k,u,ku,a⟩,zero x ?_⟩
        apply Classical.byContradiction
        intro o
        exact k (cl.2 u x ku a (by omega))
      · exact new x k (by simpa [D',xu,xv] using d)

theorem pairsOn_not (C : Board V) (K : V → Prop) :
    pairsOn G C K + pairsOn G C (fun v => ¬ K v) = pairSum G C := by
  classical
  unfold pairsOn pairSum
  rw [← total_add]
  refine total_congr fun v _ => ?_
  by_cases k : K v
  · simp [k]
  · simp [k]

/-- **Region law.** -/
theorem region_law {C : Board V} (all : Priced G r C) (root : C r = 0)
    (zero : ∀ v, C v % 2 = 0 → C v = 0) {K : V → Prop} (cl : OddClosed G C K)
    (away : ¬ Touch G K r) (one : ∀ z, Touch G K z → ¬ Delivers G (cut C K) z 2) :
    2 * pairsOn G C K + sites G (fun v => v ≠ r ∧ C v = 0) + 2 ≤
      pairSum G C + sites G fun z => C z = 0 ∧ Touch G K z := by
  classical
  have kr : ¬ K r := fun k => by have := cl.1 r k; omega
  have lose : ¬ Solves G (strip C fun v => ¬ K v) r := by
    intro ⟨E,w,l⟩
    obtain ⟨D,_,_,out,new⟩ := region_reach zero cl one w
    have e := out r kr
    exact away (new r kr (by omega)).1
  have h := kept_reach all lose
  have m := mass_strip (G := G) C fun v => ¬ K v
  have e := mass_eq_two_pairSum_add_odd G C
  have s := pairsOn_not (G := G) C K
  have c : sites G (fun v => v ≠ r ∧ C v = 0) ≤
      sites G (fun v => v ≠ r ∧ ¬ Delivers G (strip C fun v => ¬ K v) v 1) +
        sites G fun z => C z = 0 ∧ Touch G K z := by
    unfold sites
    rw [← total_add]
    refine total_le_total fun v _ => ?_
    by_cases p : v ≠ r ∧ C v = 0
    · by_cases t : Touch G K v
      · rw [if_pos p,if_pos (show C v = 0 ∧ Touch G K v from ⟨p.2,t⟩)]; omega
      · have : v ≠ r ∧ ¬ Delivers G (strip C fun v => ¬ K v) v 1 := by
          refine ⟨p.1,fun ⟨E,w,l⟩ => ?_⟩
          obtain ⟨D,_,_,out,new⟩ := region_reach zero cl one w
          have kv : ¬ K v := fun k => by have := cl.1 v k; omega
          have e := out v kv
          exact t (new v kv (by omega)).1
        rw [if_pos p,if_pos this]; omega
    · rw [if_neg p]; omega
  omega
end Seven
#print axioms Seven.region_law
