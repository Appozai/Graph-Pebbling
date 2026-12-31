import SevenSixMatch
import SevenCorePile

/-! # Six donor pairs: two centres, or one centre and one extra pair

`serve_split` is the counting step (no three pairs serve three even sites). With `Star.single` and
`six_needs_two_piles` the case of a single centre is closed, so `CoreSix` is equivalent to `CoreCentres` (SevenSixTwo). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Matching number two in a bipartite relation where `x` may be used `b x` times. -/
theorem serve_split {N : V → V → Prop} {b : V → Nat} (v0 : V)
    (three : ∀ x1 x2 x3 w1 w2 w3, N x1 w1 → N x2 w2 → N x3 w3 → w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      (x1 = x2 → 2 ≤ b x1) → (x1 = x3 → 2 ≤ b x1) → (x2 = x3 → 2 ≤ b x2) →
      (x1 = x2 → x2 = x3 → 3 ≤ b x1) → False)
    (some : ∀ x, 1 ≤ b x → ∃ w, N x w) (pos : ∀ x w, N x w → 1 ≤ b x)
    (two : ∀ x, ∃ x', x' ≠ x ∧ 1 ≤ b x')
    (rich : ∀ x x', b x = 1 → b x' = 1 → ∃ y, y ≠ x ∧ y ≠ x' ∧ 1 ≤ b y)
    (star : ¬ ∃ e, ∀ x w, N x w → w = e) :
    (∃ e f, e ≠ f ∧ (∃ x, N x e) ∧ (∃ x, N x f) ∧ ∀ x w, N x w → w = e ∨ w = f) ∨
    (∃ e x0, b x0 = 1 ∧ (∃ x, x ≠ x0 ∧ N x e) ∧ (∃ w, w ≠ e ∧ N x0 w) ∧
      ∀ x w, x ≠ x0 → N x w → w = e) := by
  classical
  -- one extra pair
  have side : ∀ x1 x2 w1 w2 w3, x1 ≠ x2 → b x1 = 1 → N x1 w1 → N x1 w3 → N x2 w2 → w1 ≠ w2 →
      w1 ≠ w3 → w2 ≠ w3 → ∀ x w, x ≠ x1 → N x w → w = w2 := by
    intro x1 x2 w1 w2 w3 n b1 a1 a3 a2 n12 n13 n23 x w xn a
    apply Classical.byContradiction
    intro ne
    -- `x1` takes whichever of `w1`, `w3` is free
    have free : ∀ x' x'' u u', x' ≠ x1 → x'' ≠ x1 → x' ≠ x'' ∨ 2 ≤ b x' → N x' u → N x'' u' → u ≠ u' →
        (w1 ≠ u ∧ w1 ≠ u') ∨ (w3 ≠ u ∧ w3 ≠ u') → False := by
      intro x' x'' u u' i i' j k k' l q
      have aux : ∀ z, N x1 z → z ≠ u → z ≠ u' → False := fun z hz z1 z2 =>
        three x1 x' x'' z u u' hz k k' z1 z2 l (fun e => absurd e.symm i) (fun e => absurd e.symm i')
          (fun e => j.resolve_left (fun h => h e)) (fun e => absurd e.symm i)
      rcases q with q | q
      · exact aux w1 a1 q.1 q.2
      · exact aux w3 a3 q.1 q.2
    have pick : ∀ u, u ≠ w2 → (w1 ≠ u ∧ w1 ≠ w2) ∨ (w3 ≠ u ∧ w3 ≠ w2) := by
      intro u _
      by_cases h : w1 = u
      · exact Or.inr ⟨fun e => n13 (h.trans e.symm),n23.symm⟩
      · exact Or.inl ⟨h,n12⟩
    by_cases h : x ≠ x2 ∨ 2 ≤ b x
    · exact free x x2 w w2 xn n.symm h a a2 ne (pick w ne)
    · have ex : x = x2 := Classical.byContradiction fun q => h (Or.inl q)
      have b2 : b x2 = 1 := by have := pos x2 w2 a2; have : ¬ 2 ≤ b x := fun q => h (Or.inr q); rw [ex] at this; omega
      subst ex
      obtain ⟨y,y1,y2,by1⟩ := rich x1 x b1 b2
      obtain ⟨u,hu⟩ := some y by1
      by_cases i : u = w2
      · subst i
        exact free x y w u xn y1 (Or.inl y2.symm) a hu ne (pick w ne)
      · exact free y x u w2 y1 xn (Or.inl y2) hu a2 i (pick u i)
  -- two pairs that serve different sites
  have base : ∃ x1 x2 w1 w2, N x1 w1 ∧ N x2 w2 ∧ w1 ≠ w2 ∧ (x1 = x2 → 2 ≤ b x1) := by
    apply Classical.byContradiction
    intro no
    have any : ∃ x w, N x w := by
      apply Classical.byContradiction
      intro q
      refine star ?_
      exact ⟨v0,fun x w h => absurd ⟨x,w,h⟩ q⟩
    obtain ⟨x,w,h⟩ := any
    refine star ⟨w,fun x' w' h' => Classical.byContradiction fun ne => ?_⟩
    by_cases e : x' = x → 2 ≤ b x'
    · exact no ⟨x',x,w',w,h',h,ne,e⟩
    · have ex : x' = x := Classical.byContradiction fun q => e (fun i => absurd i q)
      subst ex
      obtain ⟨y,yn,by1⟩ := two x'
      obtain ⟨u,hu⟩ := some y by1
      by_cases i : u = w
      · subst i; exact no ⟨x',y,w',u,h',hu,ne,fun q => absurd q.symm yn⟩
      · exact no ⟨y,x',u,w,hu,h,i,fun q => absurd q yn⟩
  obtain ⟨x1,x2,w1,w2,a1,a2,n12,m⟩ := base
  by_cases al : ∀ x w, N x w → w = w1 ∨ w = w2
  · exact Or.inl ⟨w1,w2,n12,⟨x1,a1⟩,⟨x2,a2⟩,al⟩
  have ex : ∃ x3 w3, N x3 w3 ∧ w3 ≠ w1 ∧ w3 ≠ w2 := by
    apply Classical.byContradiction
    intro no
    refine al fun x w h => ?_
    by_cases i : w = w1
    · exact Or.inl i
    · exact Or.inr (Classical.byContradiction fun j => no ⟨x,w,h,i,j⟩)
  obtain ⟨x3,w3,a3,n31,n32⟩ := ex
  by_cases h12 : x1 = x2
  · subst h12
    have b2 := m rfl
    exfalso
    by_cases i : x1 = x3 → 3 ≤ b x1
    · exact three x1 x1 x3 w1 w2 w3 a1 a2 a3 n12 n31.symm n32.symm m (fun _ => b2) (fun _ => b2)
        (fun _ e => i e)
    · have e : x1 = x3 := Classical.byContradiction fun q => i (fun e => absurd e q)
      subst e
      obtain ⟨y,yn,by1⟩ := two x1
      obtain ⟨u,hu⟩ := some y by1
      have go : ∀ z z', N x1 z → N x1 z' → z ≠ z' → z ≠ u → z' ≠ u → False := fun z z' h h' i j k =>
        three x1 x1 y z z' u h h' hu i j k (fun _ => b2) (fun e => absurd e.symm yn)
          (fun e => absurd e.symm yn) (fun _ e => absurd e.symm yn)
      by_cases i : w1 = u
      · exact go w2 w3 a2 a3 n32.symm (fun e => n12 (i.trans e.symm)) (fun e => n31 (e.trans i.symm))
      · by_cases j : w2 = u
        · exact go w1 w3 a1 a3 n31.symm i (fun e => n32 (e.trans j.symm))
        · exact go w1 w2 a1 a2 n12 i j
  · by_cases i1 : x1 = x3 ∧ b x1 = 1
    · obtain ⟨e,b1⟩ := i1
      subst e
      exact Or.inr ⟨w2,x1,b1,⟨x2,Ne.symm h12,a2⟩,⟨w1,n12,a1⟩,
        side x1 x2 w1 w2 w3 h12 b1 a1 a3 a2 n12 n31.symm n32.symm⟩
    by_cases i2 : x2 = x3 ∧ b x2 = 1
    · obtain ⟨e,b1⟩ := i2
      subst e
      exact Or.inr ⟨w1,x2,b1,⟨x1,h12,a1⟩,⟨w2,n12.symm,a2⟩,
        side x2 x1 w2 w1 w3 (Ne.symm h12) b1 a2 a3 a1 n12.symm n32.symm n31.symm⟩
    exfalso
    refine three x1 x2 x3 w1 w2 w3 a1 a2 a3 n12 n31.symm n32.symm m ?_ ?_ (fun e => absurd e h12)
    · intro e
      have := pos x1 w1 a1
      have : b x1 ≠ 1 := fun q => i1 ⟨e,q⟩
      omega
    · intro e
      have := pos x2 w2 a2
      have : b x2 ≠ 1 := fun q => i2 ⟨e,q⟩
      omega

/-- A donor pair next to the root wins as soon as two more pebbles than the price are there. -/
theorem pair_off_root {B : Board V} {p : Nat} (up : HasRootedUpper G r 1 p) (h : p + 2 ≤ mass G B)
    (fail : ¬ Delivers G B r 2) {x : V} (px : 2 ≤ B x) (a : G.adj x r) : False := by
  have ne : x ≠ r := fun e => G.irrefl x (by rw [← e] at a; exact a)
  let E : Board V := fun v => if v = x then B v - 2 else B v
  have split : addBoard E (single x 2) = B := by
    funext v
    by_cases e : v = x
    · subst e; simp only [E,addBoard,single,if_true]; omega
    · simp only [E,addBoard,single,if_neg e]; omega
  have m := mass_add G E (single x 2)
  rw [split,mass_single] at m
  obtain ⟨F,w,f⟩ := up E (by omega)
  have st : Step G (single x 2) (single r 1) := by
    refine ⟨x,r,a,?_,?_,?_,?_⟩
    · simp [single]
    · simp [single,ne]
    · simp [single,Ne.symm ne]
    · intro v h1 h2; simp [single,h1,h2]
  refine fail ⟨addBoard F (single r 1),?_,?_⟩
  · have := reach_add G w (reach_step st)
    rw [split] at this
    exact this
  · simp only [addBoard,single,if_true]; omega
end Seven
#print axioms Seven.serve_split
#print axioms Seven.pair_off_root
