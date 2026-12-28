import TargetTriangle
import ClassZeroSquare

open GraphPebbling.Core GraphPebbling.PaperF
namespace TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D : Board V}

/-- Every failing board constrains every demand site at every stacked price
that fits the augmented mass. q is the minimum cost forced by the remaining
prices. The demand sites on successive hits need not be distinct. -/
theorem obstruction (conn : Connected G) (fail : ¬ CoversDist G C D)
    {q : Nat} (cost : ∀ y, 0 < D y → piDist G conn (decAt D y) + q ≤ mass G C + 1)
    {x : V} (hx : 0 < D x) {k : Nat}
    (enough : piRooted G conn x k + 1 ≤ mass G C + supportSize G D)
    (floor : supportSize G D ≤ piRooted G conn x k + 1) :
    k*q + supportSize G D ≤ piRooted G conn x k + 1 := by
  obtain ⟨A,le,m⟩ := trim_board G C (piRooted G conn x k + 1 - supportSize G D) (by omega)
  let U := decAt (marks D) x
  have ext : Extra D U := by
    intro y
    by_cases e : y = x
    · simp [U,decAt,e,marks,hx]
    simp [U,decAt,e,marks]; split <;> omega
  have h := mass_decAt G (B:=marks D) (v:=x) (by simp [marks,hx])
  rw [marks_count] at h
  have play := (piRooted_spec G conn x k).1 (addBoard A U) (by
    rw [mass_add]; unfold U; omega)
  have minimum : ∀ B, leBoard B A → Hit G B D → q ≤ mass G B := by
    rintro B sub ⟨y,hy,win⟩
    apply Nat.le_of_not_gt
    intro small
    have s := leBoard_trans sub le
    have := mass_rest G s
    have := cost y hy
    exact fail (finish hy s win ((piDist_spec G conn _).1 _ (by omega)))
  have := hit_count ext hx (by simp [U,decAt,marks,hx]) play minimum
  omega

theorem mono_price (conn : Connected G) {a b : Nat} (ab : a ≤ b) (x : V) :
    piRooted G conn x a ≤ piK G conn b := by
  apply piRooted_le_of_upper
  intro A ma
  obtain ⟨E,r,h⟩ := (piK_spec G conn b).1 x A ma
  exact ⟨E,r,Nat.le_trans ab h⟩

theorem floor_price (conn : Connected G) {k : Nat} (hk : 1 ≤ k) (x : V) :
    supportSize G D ≤ piRooted G conn x k := by
  apply Nat.le_trans (show supportSize G D ≤ G.order from List.length_filter_le _ _)
  apply Nat.le_trans (GraphPebbling.PaperD.piRooted_ge_order G conn x)
  apply piRooted_le_of_upper
  intro A ma
  obtain ⟨E,r,h⟩ := (piRooted_spec G conn x k).1 A ma
  exact ⟨E,r,Nat.le_trans hk h⟩

/-- A least Strong Target counterexample requires all these inequalities,
including ones at smaller k and at roots with lower prices. -/
theorem strong_obstruction (conn : Connected G) (ord : 2 ≤ G.order)
    {m : Nat} (pos : 1 ≤ m) (_hm : mass G D = m+1)
    (fail : piK G conn (m+1)+1 < piDist G conn D + supportSize G D)
    (prior : ∀ y, 0 < D y → piDist G conn (decAt D y) + supportSize G (decAt D y)
      ≤ piK G conn m + 1)
    {x : V} (hx : 0 < D x) {k : Nat} (hk : 1 ≤ k) (cap : k ≤ m+1) :
    k*(piK G conn (m+1) - piK G conn m) + supportSize G D ≤ piRooted G conn x k + 1 := by
  have lo := floor_price (D:=D) conn hk x
  have hi := mono_price conn cap x
  have gap := piK_add_two_gap G conn ord m pos
  obtain ⟨A,ma,hw⟩ := (piDist_spec G conn D).2 (by omega)
  refine obstruction conn hw ?_ hx (by omega) (by omega)
  intro y hy
  have := prior y hy
  have := supportSize_decAt_ge G D y
  omega

theorem ordinary_obstruction (conn : Connected G) (ord : 2 ≤ G.order)
    {m : Nat} (pos : 1 ≤ m) (hm : mass G D = m+1)
    (fail : piK G conn (m+1) < piDist G conn D)
    (prior : ∀ y, 0 < D y → piDist G conn (decAt D y) ≤ piK G conn m)
    {x : V} (hx : 0 < D x) {k : Nat} (hk : 1 ≤ k) (cap : k ≤ m+1) :
    k*(piK G conn (m+1) - piK G conn m + 1) + supportSize G D ≤ piRooted G conn x k + 1 := by
  have lo := floor_price (D:=D) conn hk x
  have hi := mono_price conn cap x
  have gap := piK_add_two_gap G conn ord m pos
  have := (size G D (by omega)).1
  obtain ⟨A,ma,hw⟩ := (piDist_spec G conn D).2 (by omega)
  refine obstruction conn hw ?_ hx (by omega) (by omega)
  intro y hy
  have := prior y hy
  omega

/-- Both kinds of product witness satisfy Strong Target at every positive
demand, even though their Cartesian squares violate the ordinary product bound. -/
theorem class_zero_strong {L : Nat} (hL : 4 ≤ L) (D : Board (Tower.X L))
    (pos : 1 ≤ mass (Tower.H hL) D) :
    piDist (Tower.H hL) (Tower.connected hL) D + supportSize (Tower.H hL) D ≤
    piK (Tower.H hL) (Tower.connected hL) (mass (Tower.H hL) D) + 1 := by
  apply strong_of_linear
  rw [Tower.all_k hL pos,(Tower.class_zero hL).1,Tower.order]

theorem word_strong {L : Nat} (hL : 4 ≤ L) (c : Connected (Tower.J hL))
    (D : Board (BipartiteSquare.JVert L)) (pos : 1 ≤ mass (Tower.J hL) D) :
    piDist (Tower.J hL) c D + supportSize (Tower.J hL) D ≤
    piK (Tower.J hL) c (mass (Tower.J hL) D) + 1 := by
  apply strong_of_linear
  rw [WordBridge.exact_global hL c pos,WordBridge.exact_one hL c]

/-- Graham fails even for Class-0 factors satisfying Strong Target. -/
theorem strong_squares (R : Nat) :
    ∃ (U : Type) (_ : DecidableEq U) (K : Graph U) (c : Connected K),
      piK K c 1 = K.order ∧
      (∀ D, 1 ≤ mass K D → piDist K c D + supportSize K D ≤ piK K c (mass K D) + 1) ∧
      piK K c 1 * piK K c 1 + R < piK (Cart K K) (Cart_connected c c) 1 := by
  obtain ⟨U,inst,K,c,hc,_,pr,fail⟩ := Tower.simultaneous 1 R
  refine ⟨U,inst,K,c,hc,?_,fail 1 1 (by decide) (by decide) (by decide)⟩
  intro D hd
  apply strong_of_linear
  rw [hc,pr _ hd]
end TargetSaving
