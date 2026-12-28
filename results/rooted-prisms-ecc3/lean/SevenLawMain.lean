import SevenLawPiece

/-! # Two wins from weight five outside a maximal sealed set -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

namespace TokenFrame
variable {F : TokenFrame G r} {C : Board V}

/-- Two arcs with nothing in common are two wins. -/
theorem two_arcs {M N : V → Prop} (cM : F.Closed C M) (cN : F.Closed C N) (dis : ∀ v, M v → ¬ N v)
    {h k : V} (a : F.Arc C M h) (b : F.Arc C N k) (hk : h ≠ k) (hN : ¬ N h) (kM : ¬ M k) :
    Delivers G C r 2 := by
  refine two_sets ?_ (arc_win cM a) (arc_win cN b)
  rintro v (x | x) (y | y)
  · exact dis v x y
  · exact own_out cM kM v y x
  · exact own_out cN hN v x y
  · exact own_apart a.big b.big hk v x y

/-- Three arcs into one site are two wins. -/
theorem three_arcs {M N L : V → Prop} (cM : F.Closed C M) (cN : F.Closed C N) (cL : F.Closed C L)
    (mn : ∀ v, M v → ¬ N v) (ml : ∀ v, M v → ¬ L v) (nl : ∀ v, N v → ¬ L v) {h : V}
    (a : F.Arc C M h) (b : F.Arc C N h) (c : F.Arc C L h) : Delivers G C r 2 := by
  refine two_sets ?_ (arcs_win mn a b) (arc_win cL c)
  rintro v (x | x) (y | y)
  · exact ml v x y
  · exact own_out cM a.out v y x
  · exact nl v x y
  · exact own_out cN b.out v y x

/-- A self-winning part and an arc that avoids it are two wins. -/
theorem self_arc {M N : V → Prop} (cM : F.Closed C M) (dis : ∀ v, M v → ¬ N v)
    (w : Solves G (cut C M) r) (cN : F.Closed C N) {k : V} (b : F.Arc C N k) (kM : ¬ M k) :
    Delivers G C r 2 := by
  refine two_sets ?_ w (arc_win cN b)
  rintro v x (y | y)
  · exact dis v x y
  · exact own_out cM kM v y x

/-- A part of weight three spares a pebble for an arc into it. -/
theorem spare_arc {M N : V → Prop} (pM : F.Piece C M) (three : 3 ≤ F.weight C M)
    (dis : ∀ v, M v → ¬ N v) {k : V} (b : F.Arc C N k) (kM : M k) : Delivers G C r 2 := by
  obtain ⟨A,B,w,a,s⟩ := pM.spare k b.big kM three
  have one := join (F.mid k b.big.1).2 a b.hit
  have two := delivers_plus (G := G) (v := r) (i := 1) (j := 1) one s
  have q := reach_add_right G (D := cut C N) w
  rw [← cut_union dis] at q
  have e : addBoard (addBoard A B) (cut C N) = addBoard (addBoard A (cut C N)) B := by
    funext v; simp only [addBoard]; omega
  rw [e] at q
  exact delivers_mono cut_le (delivers_after q two)

theorem weight_nonempty {N : V → Prop} (h : 1 ≤ F.weight C N) : ∃ v, N v := by
  apply Classical.byContradiction
  intro no
  have e : F.weight C N = zsum G.verts fun _ => 0 := by
    unfold weight
    apply zsum_congr
    intro x _
    exact if_neg fun h => no ⟨x,h.1⟩
  rw [e,zsum_zero] at h; omega

/-- Every nonempty closed subset leaves itself. -/
def Loose (F : TokenFrame G r) (C : Board V) (O : V → Prop) : Prop :=
  ∀ N : V → Prop, F.Closed C N → (∀ v, N v → O v) → (∃ v, N v) → ¬ Sealed G C N

theorem outcome {O N : V → Prop} (lo : F.Loose C O) (cN : F.Closed C N) (sub : ∀ v, N v → O v)
    (pos : 1 ≤ F.weight C N) : Solves G (cut C N) r ∨ ∃ h, F.Arc C N h := by
  rcases exit cN (lo N cN sub (weight_nonempty pos)) with h | ⟨y,b,ny,d⟩
  · exact Or.inl h
  · exact Or.inr ⟨y,b,ny,d⟩

/-- A self-winning part and weight five in total are two wins. -/
theorem self_case (co : Costly G r C) {O M : V → Prop} (cO : F.Closed C O) (lo : F.Loose C O)
    (five : 5 ≤ F.weight C O) (pM : F.Piece C M) (sub : ∀ v, M v → O v)
    (win : Solves G (cut C M) r) : Delivers G C r 2 := by
  apply Classical.byContradiction
  intro no
  have w1 : F.weight C M ≤ 4 := by
    apply Classical.byContradiction
    intro h
    exact no (delivers_mono cut_le (pM.twice (by omega)))
  have others : ∀ N : V → Prop, F.Piece C N → (∀ v, N v → O v ∧ ¬ M v) → 1 ≤ F.weight C N →
      F.weight C N ≤ 1 ∧ F.weight C M ≤ 2 ∧ ∃ h, F.Arc C N h ∧ M h := by
    intro N pN sN pos
    have dis : ∀ v, M v → ¬ N v := fun v m n => (sN v n).2 m
    have nw : ¬ Solves G (cut C N) r := fun w => no (two_sets dis win w)
    rcases outcome lo pN.closed (fun v n => (sN v n).1) pos with h | ⟨h,a⟩
    · exact absurd h nw
    · have hm : M h := Classical.byContradiction fun k =>
        no (self_arc pM.closed dis win pN.closed a k)
      refine ⟨?_,?_,h,a,hm⟩
      · apply Classical.byContradiction
        intro k; exact nw (pN.wins (by omega))
      · apply Classical.byContradiction
        intro k; exact no (spare_arc pM (by omega) dis a hm)
  have s1 := weight_diff (F := F) (C := C) sub
  have c1 := cO.diff pM.closed
  obtain ⟨N2,p2,u2,q2⟩ := piece_in co c1 (by omega)
  obtain ⟨a2,b2,h2,t2,m2⟩ := others N2 p2 u2 q2
  have s2 := weight_diff (F := F) (C := C) u2
  have c2 := c1.diff p2.closed
  obtain ⟨N3,p3,u3,q3⟩ := piece_in co c2 (by omega)
  obtain ⟨a3,_,h3,t3,m3⟩ := others N3 p3 (fun v n => (u3 v n).1) q3
  have s3 := weight_diff (F := F) (C := C) u3
  have c3 := c2.diff p3.closed
  obtain ⟨N4,p4,u4,q4⟩ := piece_in co c3 (by omega)
  obtain ⟨_,_,h4,t4,m4⟩ := others N4 p4 (fun v n => (u4 v n).1.1) q4
  have d23 : ∀ v, N2 v → ¬ N3 v := fun v a b => (u3 v b).2 a
  have d24 : ∀ v, N2 v → ¬ N4 v := fun v a b => (u4 v b).1.2 a
  have d34 : ∀ v, N3 v → ¬ N4 v := fun v a b => (u4 v b).2 a
  have e23 : h2 = h3 := Classical.byContradiction fun ne =>
    no (two_arcs p2.closed p3.closed d23 t2 t3 ne (fun k => (u3 _ k).1.2 m2) fun k => (u2 _ k).2 m3)
  have e24 : h2 = h4 := Classical.byContradiction fun ne =>
    no (two_arcs p2.closed p4.closed d24 t2 t4 ne (fun k => (u4 _ k).1.1.2 m2) fun k => (u2 _ k).2 m4)
  subst e23 e24
  exact no (three_arcs p2.closed p3.closed p4.closed d23 d24 d34 t2 t3 t4)

/-- Weight `k` without self-winning parts gives `k` disjoint arcs. -/
theorem arcs_of (co : Costly G r C) {O : V → Prop} (lo : F.Loose C O)
    (ns : ∀ N : V → Prop, F.Piece C N → (∀ v, N v → O v) → ¬ Solves G (cut C N) r) :
    ∀ (k : Nat) (R : V → Prop), F.Closed C R → (∀ v, R v → O v) → (k : Int) ≤ F.weight C R →
      ∃ (M : Nat → V → Prop) (h : Nat → V), (∀ i, i < k → F.Closed C (M i) ∧ F.Arc C (M i) (h i) ∧
        ∀ v, M i v → R v) ∧ ∀ i j, i < k → j < k → i ≠ j → ∀ v, M i v → ¬ M j v := by
  intro k
  induction k with
  | zero => exact fun R _ _ _ => ⟨fun _ _ => False,fun _ => r,fun i h => absurd h (Nat.not_lt_zero i),
      fun i _ h => absurd h (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro R cR sub w
    obtain ⟨N,pN,uN,q⟩ := piece_in co cR (by omega)
    have nw := ns N pN fun v n => sub v (uN v n)
    have w1 : F.weight C N ≤ 1 := by
      apply Classical.byContradiction
      intro h; exact nw (pN.wins (by omega))
    have s := weight_diff (F := F) (C := C) uN
    obtain ⟨M,h,good,dis⟩ := ih (fun v => R v ∧ ¬ N v) (cR.diff pN.closed)
      (fun v x => sub v x.1) (by omega)
    rcases outcome lo pN.closed (fun v n => sub v (uN v n)) q with x | ⟨y,a⟩
    · exact absurd x nw
    · refine ⟨fun i => if i = k then N else M i,fun i => if i = k then y else h i,?_,?_⟩
      · intro i hi
        by_cases e : i = k
        · simp only [if_pos e]; exact ⟨pN.closed,a,uN⟩
        · simp only [if_neg e]
          obtain ⟨p,q,s⟩ := good i (by omega)
          exact ⟨p,q,fun v m => (s v m).1⟩
      · intro i j hi hj ne v
        by_cases e : i = k
        · have e' : j ≠ k := fun h => ne (e.trans h.symm)
          simp only [if_pos e,if_neg e']
          exact fun n m => ((good j (by omega)).2.2 v m).2 n
        · by_cases e' : j = k
          · simp only [if_neg e,if_pos e']
            exact fun m n => ((good i (by omega)).2.2 v m).2 n
          · simp only [if_neg e,if_neg e']
            exact dis i j (by omega) (by omega) ne v

open Classical in
/-- Indicator. -/
noncomputable def ind (P : Prop) : Nat := if P then 1 else 0
theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h

theorem one_of_four {A B C D : Prop} (ab : A → ¬ B) (ac : A → ¬ C) (ad : A → ¬ D) (bc : B → ¬ C)
    (bd : B → ¬ D) (cd : C → ¬ D) : ind A + ind B + ind C + ind D ≤ 1 := by
  classical
  by_cases a : A
  · rw [ind_pos a,ind_neg (ab a),ind_neg (ac a),ind_neg (ad a)]; omega
  · by_cases b : B
    · rw [ind_neg a,ind_pos b,ind_neg (bc b),ind_neg (bd b)]; omega
    · by_cases c : C
      · rw [ind_neg a,ind_neg b,ind_pos c,ind_neg (cd c)]; omega
      · rw [ind_neg a,ind_neg b,ind_neg c]; unfold ind; split <;> omega

/-- Among five disjoint arcs two are independent, or three have one target. -/
theorem five_arcs {M : Nat → V → Prop} {h : Nat → V}
    (good : ∀ i, i < 5 → F.Closed C (M i) ∧ F.Arc C (M i) (h i))
    (dis : ∀ i j, i < 5 → j < 5 → i ≠ j → ∀ v, M i v → ¬ M j v) : Delivers G C r 2 := by
  apply Classical.byContradiction
  intro no
  have row : ∀ i a b c d, a < 5 → b < 5 → c < 5 → d < 5 → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ind (M a (h i)) + ind (M b (h i)) + ind (M c (h i)) + ind (M d (h i)) ≤ 1 := by
    intro i a b c d ha hb hc hd ab ac ad bc bd cd
    exact one_of_four (dis a b ha hb ab _) (dis a c ha hc ac _) (dis a d ha hd ad _)
      (dis b c hb hc bc _) (dis b d hb hd bd _) (dis c d hc hd cd _)
  have trip : ∀ i j k, i < 5 → j < 5 → k < 5 → i ≠ j → i ≠ k → j ≠ k → h i = h j → ¬ h i = h k := by
    intro i j k hi hj hk ij ik jk e e'
    have A := good i hi
    have B := good j hj
    have D := good k hk
    exact no (three_arcs A.1 B.1 D.1 (dis i j hi hj ij) (dis i k hi hk ik) (dis j k hj hk jk)
      A.2 (e ▸ B.2) (e' ▸ D.2))
  have same : ∀ i a b c d, i < 5 → a < 5 → b < 5 → c < 5 → d < 5 → i ≠ a → i ≠ b → i ≠ c → i ≠ d →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ind (h i = h a) + ind (h i = h b) + ind (h i = h c) + ind (h i = h d) ≤ 1 := by
    intro i a b c d hi ha hb hc hd ia ib ic id ab ac ad bc bd cd
    exact one_of_four (trip i a b hi ha hb ia ib ab) (trip i a c hi ha hc ia ic ac)
      (trip i a d hi ha hd ia id ad) (trip i b c hi hb hc ib ic bc) (trip i b d hi hb hd ib id bd)
      (trip i c d hi hc hd ic id cd)
  have pair : ∀ i j, i < 5 → j < 5 → i ≠ j →
      2 ≤ 2 * ind (M j (h i)) + 2 * ind (M i (h j)) + ind (h i = h j) + ind (h j = h i) := by
    intro i j hi hj ij
    by_cases a : M j (h i)
    · rw [ind_pos a]; omega
    · by_cases b : M i (h j)
      · rw [ind_pos b]; omega
      · by_cases c : h i = h j
        · rw [ind_pos c,ind_pos c.symm]; omega
        · exact absurd (two_arcs (good i hi).1 (good j hj).1 (dis i j hi hj ij) (good i hi).2
            (good j hj).2 c a b) no
  have r0 := row 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have r1 := row 1 0 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have r2 := row 2 0 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have r3 := row 3 0 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have r4 := row 4 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s0 := same 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s1 := same 1 0 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := same 2 0 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := same 3 0 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := same 4 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p01 := pair 0 1 (by omega) (by omega) (by omega)
  have p02 := pair 0 2 (by omega) (by omega) (by omega)
  have p03 := pair 0 3 (by omega) (by omega) (by omega)
  have p04 := pair 0 4 (by omega) (by omega) (by omega)
  have p12 := pair 1 2 (by omega) (by omega) (by omega)
  have p13 := pair 1 3 (by omega) (by omega) (by omega)
  have p14 := pair 1 4 (by omega) (by omega) (by omega)
  have p23 := pair 2 3 (by omega) (by omega) (by omega)
  have p24 := pair 2 4 (by omega) (by omega) (by omega)
  have p34 := pair 3 4 (by omega) (by omega) (by omega)
  have R := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add r0 r1) (Nat.add_le_add r2 r3)) r4
  have S := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add s0 s1) (Nat.add_le_add s2 s3)) s4
  have P := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p01 p02)
    (Nat.add_le_add p03 p04)) (Nat.add_le_add (Nat.add_le_add p12 p13) (Nat.add_le_add p14 p23)))
    (Nat.add_le_add p24 p34)
  clear r0 r1 r2 r3 r4 s0 s1 s2 s3 s4 p01 p02 p03 p04 p12 p13 p14 p23 p24 p34
  omega

/-- **Weight five outside a maximal sealed set is two wins.** -/
theorem loose_five (co : Costly G r C) {O : V → Prop} (cO : F.Closed C O) (lo : F.Loose C O)
    (five : 5 ≤ F.weight C O) : Delivers G C r 2 := by
  by_cases s : ∃ N : V → Prop, F.Piece C N ∧ (∀ v, N v → O v) ∧ Solves G (cut C N) r
  · obtain ⟨N,p,u,w⟩ := s
    exact self_case co cO lo five p u w
  · obtain ⟨M,h,good,dis⟩ := arcs_of co lo (fun N p u w => s ⟨N,p,u,w⟩) 5 O cO (fun _ h => h) five
    exact five_arcs (fun i hi => ⟨(good i hi).1,(good i hi).2.1⟩) dis
end TokenFrame

/-- **Heavy boards win twice.** `C` has no win of at most eight pebbles. -/
theorem heavy_twice (d : Within G r) {C : Board V} (co : Costly G r C) (root : C r = 0) {p : Nat}
    (up : HasRootedUpper G r 1 p)
    (heavy : 2 * G.order + p + 10 ≤ 3 * (oddCount G C + pairSum G C)) : Delivers G C r 2 := by
  obtain ⟨F⟩ := exists_frame d
  obtain ⟨Q,cl,se,mx⟩ := TokenFrame.exists_core (F := F) (C := C)
  have a := TokenFrame.weight_all (F := F) co root
  have b := TokenFrame.sealed_price co up cl se
  have c := TokenFrame.weight_diff (F := F) (C := C) (A := Q) (B := fun v => v ≠ r)
    fun v q e => cl.root (e ▸ q)
  refine TokenFrame.loose_five co (O := fun v => v ≠ r ∧ ¬ Q v) (TokenFrame.closed_all.diff cl) ?_ (by omega)
  exact fun N cN sub ne => mx N cN (fun v q n => (sub v n).2 q) ne
end Seven
#print axioms Seven.heavy_twice
