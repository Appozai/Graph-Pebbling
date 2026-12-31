import SevenWideLast

/-! # Removing pebbles, and regions whose outer boundary is next to the root
    `priced_rest`: under the hypothesis of `LossCore`, any `f+1` pebbles can be taken from `C` and the rest
    still wins. `shed`: if a region of singles is entered, one of its outside neighbours first gets two
    pebbles from outside. When these neighbours are next to the root, that is already a win. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- The price hypothesis of `LossCore`. -/
def Priced (G : Graph V) (r : V) (C : Board V) : Prop :=
  ∀ L : Board V, oddCount G C + pairSum G C ≤ mass G L + 1 → Solves G L r

/-- **REST.** Any `f+1` pebbles can be removed: `t` pairs and `x` further singles when
    `2t + x ≤ f + 1`. -/
theorem priced_rest {C L : Board V} (all : Priced G r C) (few : mass G C ≤ mass G L + pairSum G C + 1) :
    Solves G L r := by
  have e := mass_eq_two_pairSum_add_odd G C
  exact all L (by omega)

open Classical in
/-- Pairs on a set. -/
noncomputable def pairsOn (G : Graph V) (C : Board V) (K : V → Prop) : Nat :=
  total G.verts fun v => if K v then C v / 2 else 0

open Classical in
/-- All pairs on `K` removed. -/
noncomputable def strip (C : Board V) (K : V → Prop) : Board V := fun v => if K v then C v % 2 else C v

theorem mass_strip (C : Board V) (K : V → Prop) :
    mass G (strip C K) + 2 * pairsOn G C K = mass G C := by
  classical
  unfold mass pairsOn
  rw [← total_scale_left,← total_add]
  refine total_congr fun v _ => ?_
  by_cases h : K v
  · simp only [strip,if_pos h]; omega
  · simp only [strip,if_neg h]; omega

theorem rest_strip {C : Board V} (all : Priced G r C) {K : V → Prop}
    (few : 2 * pairsOn G C K ≤ pairSum G C + 1) : Solves G (strip C K) r :=
  priced_rest all (by have := mass_strip (G := G) C K; omega)

/-- **Entry.** A win of the stripped board lives off `K`, or a site off `K` with a neighbour in `K`
    gets two pebbles from the board off `K`. -/
theorem shed {C : Board V} {K : V → Prop} (root : ¬ K r) (win : Solves G (strip C K) r) :
    Solves G (cut C fun v => ¬ K v) r ∨
      ∃ u v, ¬ K u ∧ K v ∧ G.adj u v ∧ Delivers G (cut C fun v => ¬ K v) u 2 := by
  classical
  apply Classical.byContradiction
  intro no
  have inv : ∀ E, Reach G (strip C K) E → (∀ v, K v → E v = C v % 2) ∧
      Reach G (cut C fun v => ¬ K v) (cut E fun v => ¬ K v) := by
    intro E w
    induction w with
    | refl =>
      refine ⟨fun v h => by simp only [strip,if_pos h],?_⟩
      have e : cut (strip C K) (fun v => ¬ K v) = cut C fun v => ¬ K v := by
        funext v
        by_cases h : K v
        · simp [cut,h]
        · simp [cut,strip,h]
      rw [e]; exact .refl _
    | @tail D E _ s ih =>
      obtain ⟨one,w⟩ := ih
      obtain ⟨u,v,a,two,h1,h2,h3⟩ := s
      have ku : ¬ K u := fun h => by have := one u h; omega
      by_cases kv : K v
      · exact absurd (Or.inr ⟨u,v,ku,kv,a,_,w,by simp only [cut,if_pos ku]; exact two⟩) no
      · refine ⟨fun x h => ?_,.tail w ⟨u,v,a,?_,?_,?_,?_⟩⟩
        · rw [h3 x (fun e => ku (e ▸ h)) (fun e => kv (e ▸ h))]; exact one x h
        · simp only [cut,if_pos ku]; exact two
        · simp only [cut,if_pos ku]; exact h1
        · simp only [cut,if_pos kv]; exact h2
        · intro x xu xv
          by_cases h : K x
          · simp [cut,h]
          · simp only [cut,if_pos h]; exact h3 x xu xv
  obtain ⟨E,w,l⟩ := win
  refine no (Or.inl ⟨_,(inv E w).2,?_⟩)
  simp only [cut,if_pos root]; exact l

theorem cut_add {C : Board V} (K : V → Prop) :
    addBoard (cut C K) (cut C fun v => ¬ K v) = C := by
  classical
  funext v
  by_cases h : K v
  · simp [addBoard,cut,h]
  · simp [addBoard,cut,h]

/-- **A light region that wins gives two.** `K` wins alone, holds at most half of `f+1` pairs, and every
    outside neighbour of `K` is the root or next to it. No bound on `f`, no fill-free hypothesis. -/
theorem light_region {C : Board V} (all : Priced G r C) {K : V → Prop} (root : ¬ K r)
    (near : ∀ u v, ¬ K u → K v → G.adj u v → u = r ∨ G.adj u r) (win : Solves G (cut C K) r)
    (few : 2 * pairsOn G C K ≤ pairSum G C + 1) : Delivers G C r 2 := by
  have off : Solves G (cut C fun v => ¬ K v) r := by
    rcases shed root (rest_strip all few) with h | ⟨u,v,ku,kv,a,h⟩
    · exact h
    · rcases near u v ku kv a with e | e
      · subst e; exact delivers_of_ge h (by omega)
      · exact near_two e h
  have := delivers_plus (i := 1) (j := 1) win off
  rw [cut_add K] at this
  exact this

/-- The general form: without the boundary hypothesis, a light winning region either gives two or is
    entered from a site that gets two pebbles from outside and is not next to the root. -/
theorem light_region_entry {C : Board V} (all : Priced G r C) (no : ¬ Delivers G C r 2)
    {K : V → Prop} (root : ¬ K r) (win : Solves G (cut C K) r)
    (few : 2 * pairsOn G C K ≤ pairSum G C + 1) :
    ∃ u v, ¬ K u ∧ K v ∧ G.adj u v ∧ u ≠ r ∧ ¬ G.adj u r ∧
      Delivers G (cut C fun v => ¬ K v) u 2 := by
  have lose : ¬ Solves G (cut C fun v => ¬ K v) r := fun h => no (by
    have := delivers_plus (i := 1) (j := 1) win h
    rw [cut_add K] at this; exact this)
  rcases shed root (rest_strip all few) with h | ⟨u,v,ku,kv,a,h⟩
  · exact absurd h lose
  · exact ⟨u,v,ku,kv,a,fun e => lose (by subst e; exact delivers_of_ge h (by omega)),
      fun e => lose (near_two e h),h⟩

/-- **Heavy regions only.** In a counterexample to `LossCore`, a region that wins alone and is bounded
    by neighbours of the root holds more than half of the pairs. -/
theorem heavy_region {C : Board V} (all : Priced G r C) (no : ¬ Delivers G C r 2) {K : V → Prop}
    (root : ¬ K r) (near : ∀ u v, ¬ K u → K v → G.adj u v → u = r ∨ G.adj u r)
    (win : Solves G (cut C K) r) : pairSum G C + 2 ≤ 2 * pairsOn G C K := by
  apply Classical.byContradiction
  intro z
  exact no (light_region all root near win (by omega))

/-- A set of sites with an odd number of pebbles, closed under stepping to such sites. -/
def OddClosed (G : Graph V) (C : Board V) (K : V → Prop) : Prop :=
  (∀ v, K v → C v % 2 = 1) ∧ ∀ u v, K u → G.adj u v → C v % 2 = 1 → K v

/-- The case "every even site is empty, and is the root or next to it". -/
def DoorsOnly (G : Graph V) (r : V) (C : Board V) : Prop :=
  C r = 0 ∧ ∀ v, C v % 2 = 0 → C v = 0 ∧ (v = r ∨ G.adj v r)

theorem OddClosed.near {C : Board V} {K : V → Prop} (cl : OddClosed G C K) (dr : DoorsOnly G r C) :
    ∀ u v, ¬ K u → K v → G.adj u v → u = r ∨ G.adj u r := by
  intro u v ku kv a
  by_cases o : C u % 2 = 1
  · exact absurd (cl.2 v u kv (G.symm a) o) ku
  · exact (dr.2 u (by omega)).2

theorem OddClosed.root {C : Board V} {K : V → Prop} (cl : OddClosed G C K) (dr : DoorsOnly G r C) :
    ¬ K r := fun h => by have := cl.1 r h; have := dr.1; omega

theorem OddClosed.other {C : Board V} {K : V → Prop} (cl : OddClosed G C K) :
    OddClosed G C fun v => C v % 2 = 1 ∧ ¬ K v :=
  ⟨fun _ h => h.1,fun u v h a o => ⟨o,fun k => h.2 (cl.2 v u k (G.symm a) h.1)⟩⟩

/-- **Majority law.** Suppose every even site is empty and is the root or next to it, the price
    hypothesis of `LossCore` holds, and `C` fails two. Then a closed odd region wins alone exactly when
    it holds more than half of the pairs; twice its number of pairs is never `f-1`, `f` or `f+1`. -/
theorem majority {C : Board V} (all : Priced G r C) (no : ¬ Delivers G C r 2)
    (dr : DoorsOnly G r C) {K : V → Prop} (cl : OddClosed G C K) :
    (Solves G (cut C K) r ∧ pairSum G C + 2 ≤ 2 * pairsOn G C K) ∨
      (¬ Solves G (cut C K) r ∧ 2 * pairsOn G C K + 2 ≤ pairSum G C) := by
  classical
  by_cases win : Solves G (cut C K) r
  · exact Or.inl ⟨win,heavy_region all no (cl.root dr) (cl.near dr) win⟩
  · refine Or.inr ⟨win,?_⟩
    have co := cl.other
    have sum : pairsOn G C K + pairsOn G C (fun v => C v % 2 = 1 ∧ ¬ K v) = pairSum G C := by
      unfold pairsOn pairSum
      rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases k : K v
      · simp [k]
      · by_cases o : C v % 2 = 1
        · simp [k,o]
        · have := (dr.2 v (by omega)).1
          simp [k,this]
    have same : (cut C fun v => ¬ (C v % 2 = 1 ∧ ¬ K v)) = cut C K := by
      funext v
      by_cases k : K v
      · simp [cut,k]
      · by_cases o : C v % 2 = 1
        · simp [cut,k,o]
        · have := (dr.2 v (by omega)).1
          simp [cut,k,this]
    apply Classical.byContradiction
    intro z
    have few : 2 * pairsOn G C (fun v => C v % 2 = 1 ∧ ¬ K v) ≤ pairSum G C + 1 := by omega
    rcases shed (K := fun v => C v % 2 = 1 ∧ ¬ K v) (co.root dr) (rest_strip all few) with h | ⟨u,v,ku,kv,a,h⟩
    · rw [same] at h; exact win h
    · rw [same] at h
      rcases co.near dr u v ku kv a with e | e
      · subst e; exact win (delivers_of_ge h (by omega))
      · exact win (near_two e h)

/-- **No split into two losing regions.** -/
theorem no_losing_split {C : Board V} (all : Priced G r C) (no : ¬ Delivers G C r 2)
    (dr : DoorsOnly G r C) {K M : V → Prop} (cK : OddClosed G C K) (cM : OddClosed G C M)
    (cover : ∀ v, 2 ≤ C v → K v ∨ M v) (lK : ¬ Solves G (cut C K) r)
    (lM : ¬ Solves G (cut C M) r) : False := by
  classical
  have a := (majority all no dr cK).resolve_left fun h => lK h.1
  have b := (majority all no dr cM).resolve_left fun h => lM h.1
  have sum : pairSum G C ≤ pairsOn G C K + pairsOn G C M := by
    unfold pairsOn pairSum
    rw [← total_add]
    refine total_le_total fun v _ => ?_
    by_cases p : 2 ≤ C v
    · rcases cover v p with h | h
      · rw [if_pos h]; omega
      · rw [if_pos h]; omega
    · omega
  omega
end Seven
#print axioms Seven.rest_strip
#print axioms Seven.shed
#print axioms Seven.light_region
#print axioms Seven.light_region_entry
#print axioms Seven.heavy_region
#print axioms Seven.majority
#print axioms Seven.no_losing_split
