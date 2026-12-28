import Play
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V] {G : Graph V}

def toll (c : Cut G) (v : V) := if c.a v then 1 else 2
def gauge (c : Cut G) (y v : V) (j : Nat) :=
  if c.a v then j/2 else if c.b v then j else if v = y then 2*j else 2*(j/2)
def outer (c : Cut G) : Board V := fun v => if mid G c v then 0 else 1

theorem sep_root (conn : Connected G) (c : Cut G) {x y : V}
    (hx : c.a x = true) (hy : c.b y = false) {t : Nat} (ht : 1 ≤ t) :
    mass G (outer c) + 4*t ≤ piRooted G conn y t + 2 := by
  have hay : c.a y = false := by
    cases e : c.a y
    · rfl
    · have := c.closed y y e (.inl rfl); simp [hy] at this
  have n : x ≠ y := by intro h; subst y; simp [hx] at hay
  have b : outer c y = 1 := by simp [outer,mid,hy]
  let B := addBoard (decAt (outer c) y) (single x (4*t-2))
  have ev : ∀ u v, G.adj u v → ∀ j, gauge c y v (j+1) ≤ gauge c y v j + toll c u := by
    intro u v e j
    cases a : c.a u
    · unfold gauge toll; simp only [a,Bool.false_eq_true,↓reduceIte]
      split <;> (try split) <;> (try split) <;> omega
    · have i := c.closed u v a (.inr e)
      simp [gauge,toll,a,i]; split <;> omega
  have py : ∀ u j, gauge c y u j + toll c u ≤ gauge c y u (j+2) := by
    intro u j; unfold gauge toll; split <;> (try split) <;> (try split) <;> omega
  have loss : ¬ Delivers G B y t := by
    rintro ⟨E,h,k⟩
    have l := Nat.le_trans (le_total_of_mem (f:=fun v => gauge c y v (E v)) (G.complete y))
      (tariff G (gauge c y) (toll c) ev py h)
    have q : (fun v => gauge c y v (B v)) = single x (2*t-1) := by
      funext v
      by_cases e : v = x
      · subst v; simp [gauge,B,addBoard,decAt,single,n,outer,mid,hx]; omega
      by_cases f : v = y
      · subst v; simp [gauge,B,addBoard,decAt,single,e,hay,hy,b]
      cases i : c.a v <;> cases j : c.b v <;>
        simp [gauge,B,addBoard,decAt,single,e,f,outer,mid,i,j]
    rw [q] at l
    change _ ≤ mass G (single x (2*t-1)) at l
    rw [mass_single] at l
    simp [gauge,hay,hy] at l
    omega
  have l := piRooted_gt_of_fail G conn y t loss
  unfold B at l
  rw [mass_add,mass_single] at l
  have k := mass_decAt G (show 1 ≤ outer c y by omega)
  omega

theorem sep_lower (conn : Connected G) (c : Cut G) {x y : V}
    (hx : c.a x = true) (hy : c.b y = false) {t : Nat} (ht : 1 ≤ t) :
    mass G (outer c) + 4*t ≤ piK G conn t + 2 := by
  have := sep_root conn c hx hy ht
  have := piRooted_le_piK G conn y t
  omega

def pairs (C : Board V) : Board V := fun v => C v / 2
def spare (C : Board V) : Board V := fun v => C v % 2

omit [DecidableEq V] in
theorem decomp (G : Graph V) (C : Board V) :
    mass G C = 2*mass G (pairs C) + mass G (spare C) := by
  unfold mass; rw [← total_scale_left,← total_add]
  exact total_congr (fun x _ => by unfold pairs spare; omega)

omit [DecidableEq V] in
theorem support_count (G : Graph V) (D : Board V) :
    supportSize G D = mass G (fun v => if 0 < D v then 1 else 0) := by
  unfold mass supportSize support
  induction G.verts with
  | nil => rfl
  | cons a l ih =>
    by_cases h : 0 < D a <;> simp [h,ih,Nat.add_comm]

omit [DecidableEq V] in
theorem count_out (c : Cut G) (C D : Board V) (empty : ∀ x, 1 ≤ D x → C x = 0) :
    mass G (spare C) + supportSize G D ≤
      mass G (outer c) + part G (mid G c) (spare C) + part G c.b D := by
  rw [support_count]
  unfold part mass
  simp only [← total_add]
  apply total_le_total
  intro v _
  by_cases e : 0 < D v
  · have := empty v e
    cases a : c.a v <;> cases b : c.b v <;> simp [spare,outer,mid,e,this,a,b] <;> omega
  cases a : c.a v <;> cases b : c.b v <;> simp [spare,outer,mid,e,a,b] <;> omega

theorem no_overlap (conn : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (C D : Board V) (pos : 1 ≤ mass G D)
    (h : piK G conn (mass G D) + 1 ≤ mass G C + supportSize G D)
    (empty : ∀ x, 1 ≤ D x → C x = 0) : CoversDist G C D := by
  have m := decomp G C
  have low := piK_ge_n_add_2t_sub_2 G conn ord _ pos
  have bound : mass G (spare C) + supportSize G D ≤ G.order := by
    rw [support_count]
    unfold Graph.order mass
    rw [← total_add]
    have z := total_const G.verts 1
    rw [Nat.mul_one] at z; rw [← z]
    apply total_le_total
    intro v _
    unfold spare
    split
    · rename_i q; rw [empty v q]; decide
    omega
  let r := 2*mass G D - mass G (pairs C)
  have v : Valid G (pairs C) (spare C) D r := by
    intro c
    unfold r cap
    by_cases e : ∃ x, c.a x = true
    · obtain ⟨x,hx⟩ := e
      by_cases f : ∃ y, c.b y = false
      · obtain ⟨y,hy⟩ := f
        have := sep_lower conn c hx hy pos
        have := count_out c C D empty
        omega
      have q : part G c.b D = mass G D := by
        apply total_congr; intro z _
        have zz : c.b z = true := by cases g : c.b z <;> first | rfl | exact False.elim (f ⟨z,g⟩)
        simp [zz]
      omega
    have q : part G (outside G c) (pairs C) = mass G (pairs C) := by
      apply total_congr; intro z _
      have zz : c.a z = false := by cases g : c.a z <;> first | rfl | exact False.elim (e ⟨z,g⟩)
      simp [outside,zz]
    omega
  apply coversDist_mono G _ (route sh (fun _ => 0) v (by unfold r; omega))
  intro z; simp only [pile,pairs,spare]; omega

theorem strong_target (conn : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (D : Board V) (pos : 1 ≤ mass G D) :
    piDist G conn D + supportSize G D ≤ piK G conn (mass G D) + 1 := by
  have main : ∀ t, 1 ≤ t → ∀ D C : Board V, mass G D = t →
      piK G conn t + 1 ≤ mass G C + supportSize G D → CoversDist G C D := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro _ D C m h
      by_cases e : ∃ x, 1 ≤ D x ∧ 1 ≤ C x
      · obtain ⟨x,d,a⟩ := e
        apply coversDist_of_decAt G a d
        have k := mass_decAt G d
        by_cases l : t = 0
        · exact noDemand G _ (by omega)
        have := supportSize_decAt_ge G D x
        have := mass_decAt G a
        have := piK_add_two_gap G conn ord t (by omega)
        exact ih (by omega) _ _ (by omega) (by omega)
      apply no_overlap conn ord sh C D (by omega) (by rw [m]; omega)
      intro v hv
      by_cases a : 1 ≤ C v
      · exact False.elim (e ⟨v,hv,a⟩)
      omega
  have l : supportSize G D ≤ G.order := List.length_filter_le _ _
  have := piK_ge_n_add_2t_sub_2 G conn ord _ pos
  have k := piDist_le_of_upper G conn D (P:=piK G conn (mass G D)+1-supportSize G D)
    (fun C h => main _ pos D C rfl (by omega))
  omega

theorem cones (conn : Connected G) (ord : 2 ≤ G.order) (u : V)
    (hub : ∀ v, v ≠ u → G.adj v u) (D : Board V) (pos : 1 ≤ mass G D) :
    piDist G conn D + supportSize G D ≤ piK G conn (mass G D) + 1 := by
  apply strong_target conn ord _ D pos
  intro t x y hx hy
  have ne : ∀ a b, ¬ Near G a b → a ≠ u ∧ b ≠ u := by
    intro a b h
    have n : a ≠ b := fun e => h (.inl e)
    constructor
    · intro e; subst a; exact h (.inr (G.symm (hub b (Ne.symm n))))
    · intro e; subst b; exact h (.inr (hub a n))
  exact ⟨u,hub _ (ne x t hx).1,hub _ (ne y t hy).1,G.symm (hub _ (ne x t hx).2)⟩

#print axioms strong_target
#print axioms cones
end Prepub
