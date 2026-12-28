import ReserveLong
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

theorem distinct_play (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (empty : ∀ i, 0 < D i → C i = 0)
    (ok : DistinctAligned G D) : CoversDist G C D := by
  obtain ⟨Q,L,R,E,src,dem,eq,play,best⟩ := best_plan G (pairs C) D
  have sub : leBoard Q (pairs C) := by intro i; rw [src]; exact Nat.le_add_right ..
  have off (i : V) (r : 0 < D i) : Q i = 0 := by
    have := sub i; simpa [pairs,empty i r] using this
  have le : leBoard E D := by intro i; rw [dem]; exact Nat.le_add_left ..
  have req (i : V) (r : 0 < E i) := Nat.lt_of_lt_of_le r (le i)
  by_cases many : spread E
  · apply Classical.byContradiction; intro bad
    suffices both : Joint G R E by
      have r := remainder h pos cash empty src dem eq both
      apply bad; rw [dem]; refine coversDist_mono G ?_ (coversDist_add G play r)
      intro i; have := congrFun src i
      simp only [pairs,spare,scale,addBoard] at *; omega
    intro x v y p q u
    obtain ⟨i,j,ne,pi,pj⟩ := many
    obtain ⟨w,pw,wy⟩ : ∃ w, 0 < E w ∧ w ≠ y := by
      by_cases e : y=i
      · exact ⟨j,pj,e.symm ▸ Ne.symm ne⟩
      exact ⟨i,pi,Ne.symm e⟩
    have f (z t : V) (b : 0 < R z) (r : 0 < E t) := best_far best eq play b r
    by_cases same : x=v
    case neg =>
      exact ok x v y w same (req _ u) (req _ pw) (Ne.symm wy)
        (f _ _ p u) (f _ _ p pw) (f _ _ q u) (f _ _ q pw)
    subst v
    apply Classical.byContradiction; intro none
    have sole := sole_of_gap ok (req _ u) (f _ _ p u) none
    have out (z : V) (zx : z ≠ x) : pairs C z = Q z := by
      have zero : R z = 0 := Nat.eq_zero_of_not_pos
        (fun a => zx (sole z w (req _ pw) wy (f _ _ p pw) (f _ _ a pw) (f _ _ a u)))
      rw [src]; simp [addBoard,zero]
    have sat := saturated best eq play (fun i r => off i (by
      rw [dem]; exact Nat.lt_of_lt_of_le r (Nat.le_add_right ..))) p sole le u ⟨w,pw,wy⟩
    let A := decAt (marks D) y
    have hy := req _ u
    have a : Extra D A := by
      intro i
      by_cases e : i=y
      · simp [A,decAt,e,marks,hy]
      simp [A,decAt,e,marks]; split <;> omega
    have bound : part G (nx G x) A ≤ Q x := by
      apply Nat.le_trans _ sat
      apply mass_mono; intro z
      cases g : nx G x z
      · simp [g]
      have e : E z = 0 := Nat.eq_zero_of_not_pos
        (fun nz => f _ _ p nz (by simpa [nx] using g))
      have m := a z; have d := congrFun dem z; simp only [addBoard,e,Nat.add_zero] at d
      simp only [g,↓reduceIte]; omega
    have m := mass_decAt G (B:=marks D) (v:=y) (by simp [marks,hy])
    rw [marks_count] at m
    have win := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by
      have := cash y hy; rw [mass_add]; unfold A; omega)
    rw [show mass G D = mass G Q + mass G E by rw [dem,mass_add,eq]] at win
    apply bad
    have d := long_play sole hy (L:=L) (E:=E) (by rw [←dem]; exact leBoard_refl _)
      (f _ _ p u) none (f x · p ·) eq play off (empty _ hy) (by simp [A,decAt,marks,hy])
      (fun i => (a i).1) (fun i r => empty i ((a i).2 r)) (by rw [←dem]; exact fun _ => a)
      out bound win
    rwa [←dem] at d
  exact single_rest h pos cash empty dem sub eq play many

theorem cover_distinct (h : Connected G) (pos : 0 < mass G D) (cash : Priced h C D)
    (ok : DistinctAligned G D) : CoversDist G C D := by
  apply Classical.byContradiction; intro bad
  obtain ⟨a,b,c,d⟩ := disjoint_reduction h pos cash bad
  exact d (distinct_play h b a c (fun x v y z ne p q => ok x v y z ne
    (Nat.lt_of_lt_of_le p (Nat.sub_le ..)) (Nat.lt_of_lt_of_le q (Nat.sub_le ..))))

/-- Only stacked prices at requested sites enter this comparison. -/
theorem distinct_price (h : Connected G) (pos : 0 < mass G D) (ok : DistinctAligned G D)
    (P : Nat) (price : ∀ y, 0 < D y → piRooted G h y (mass G D) ≤ P) :
    piDist G h D + supportSize G D ≤ P + 1 := by
  obtain ⟨y,hy⟩ := positive_site pos
  have low : supportSize G D ≤ P := by
    have q := price y hy
    have a : piRooted G h y 1 ≤ piRooted G h y (mass G D) := by
      apply piRooted_le_of_upper
      intro A m; obtain ⟨F,w,g⟩ := (piRooted_spec G h y _).1 A m
      exact ⟨F,w,by omega⟩
    have := GraphPebbling.PaperD.piRooted_ge_order G h y
    have := (TargetSaving.size G D pos).2.1
    omega
  have high : piDist G h D ≤ P+1-supportSize G D := by
    apply piDist_le_of_upper
    intro C money
    exact cover_distinct h pos (fun i hi => by have := price i hi; omega)
      ok
  omega

theorem strong_distinct (h : Connected G) (pos : 0 < mass G D)
    (ok : DistinctAligned G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  distinct_price h pos ok _ (fun i _ => piRooted_le_piK G h i _)

theorem strong_unique (h : Connected G) (pos : 0 < mass G D)
    (ok : UniqueFar G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  strong_distinct h pos (fun x v y z ne p q g a b c d =>
    False.elim (ne (ok x v y z p q g a b c d).symm))

theorem target_distinct (h : Connected G) (pos : 0 < mass G D)
    (ok : DistinctAligned G D) :
    piDist G h D ≤ piK G h (mass G D) := by
  have := strong_distinct h pos ok
  have := (TargetSaving.size G D pos).1
  omega

end Prepub.Reserve
