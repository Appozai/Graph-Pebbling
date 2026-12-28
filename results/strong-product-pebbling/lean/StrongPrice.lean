import StrongProduct
open GraphPebbling.Core
namespace Prepub
namespace Twin
set_option maxHeartbeats 3000000
def tile (v : T) (a b : Nat) := addBoard (single (v,false) a) (single (v,true) b)
def cell (C : Board U) (v : T) := tile v (C (v,false)) (C (v,true))
def Feeds (A : Board U) (v : T) (k : Nat) :=
  ∀ a b, a+b = k → CoversDist X A (tile v a b)
def Bound (A : Board U) (v : T) (base d : Nat) :=
  ∃ k, Feeds A v k ∧ mass X A ≤ base + d*k

variable {A B : Board U} {x y : T} {k j a b d e : Nat}
theorem tiles (x : T) (a b c d : Nat) :
    addBoard (tile x a b) (tile x c d) = tile x (a+c) (b+d) := by
  funext v; rcases v with ⟨v,l⟩
  by_cases h : v = x <;> cases l <;> simp [tile,addBoard,single,h]

theorem combine (h : Feeds A x k) (p : Feeds B x j) :
    Feeds (addBoard A B) x (k+j) := by
  intro u v t
  let w := min u k
  have l := coversDist_add X (h w (k-w) (by unfold w; omega))
    (p (u-w) (v-(k-w)) (by unfold w; omega))
  rw [tiles,show w+(u-w)=u by unfold w; omega,
      show k-w+(v-(k-w))=v by unfold w; omega] at l
  exact l

theorem merge (h : Bound A x a d) (p : Bound B x b e) :
    Bound (addBoard A B) x (a+b) (max d e) := by
  obtain ⟨k,r,s⟩ := h
  obtain ⟨j,u,t⟩ := p
  refine ⟨_,combine r u,?_⟩
  rw [mass_add,Nat.mul_add]
  have := Nat.mul_le_mul_right k (Nat.le_max_left d e)
  have := Nat.mul_le_mul_right j (Nat.le_max_right d e)
  omega

theorem both (h : broom.adj x y) (l r : Bool) : X.adj (x,l) (y,r) := by
  by_cases t : l = r
  · exact .inl (.inr ⟨t,h⟩)
  exact .inr ⟨h,t⟩

theorem push (h : broom.adj x y) (l : Bool) (m : Nat) :
    Feeds (single (x,l) m) y (m/2) := by
  intro a b t
  have r := reach_add X (reach_edge_push X (both h l false) a)
    (reach_edge_push X (both h l true) b)
  apply coversDist_mono X _ ⟨_,r,leBoard_refl _⟩
  intro z; simp only [addBoard,single]; split <;> omega

theorem send (h : broom.adj x y) (a b : Nat) :
    Feeds (tile x a b) y (a/2+b/2) :=
  combine (push h false _) (push h true _)

theorem leaf (C : Board U) (h : broom.adj x y) : Bound (cell C x) y 2 2 := by
  refine ⟨_,send h _ _,?_⟩
  unfold cell tile; rw [mass_add,mass_single,mass_single]; omega

theorem branch (C : Board U) (h : broom.adj x y) (p : Bound A x a d) (two : 2 ≤ d) :
    Bound (addBoard A (cell C x)) y (a+d) (2*d) := by
  obtain ⟨k,u,t⟩ := p
  let m := C (x,false)
  let n := C (x,true)
  let i := min k (m%2)
  let j := k-i
  let s := (i+m)/2+(j+n)/2
  have z : i+j=k := by unfold j i; omega
  have q := coversDist_add X (u i j z) (show CoversDist X (cell C x) (tile x m n)
      from ⟨_,.refl _,leBoard_refl _⟩)
  rw [tiles] at q
  refine ⟨s,?_,?_⟩
  · intro l r w
    obtain ⟨E,b,c⟩ := q
    obtain ⟨F,f,g⟩ := coversDist_mono X c (send h _ _ l r w)
    exact ⟨F,reach_trans b f,g⟩
  rw [mass_add]
  have meq : mass X (cell C x) = m+n := by unfold cell tile; rw [mass_add,mass_single,mass_single]
  have lo := Nat.mul_le_mul_right (m+n) two
  have eq : 2*d*s = d*(2*s) := by rw [Nat.mul_comm 2 d,Nat.mul_assoc]
  by_cases zero : k = 0
  · have w : m+n ≤ 2*(1+2*s) := by unfold s j i; omega
    have b := Nat.mul_le_mul_right (1+2*s) two
    rw [Nat.mul_add d,Nat.mul_one] at b
    rw [zero,Nat.mul_zero] at t
    omega
  have w : k+(m+n) ≤ 1+2*s := by unfold s j i; omega
  have b := Nat.mul_le_mul_left d w
  rw [Nat.mul_add,Nat.mul_add d 1,Nat.mul_one] at b
  omega

theorem finish (C : Board U) (l : Bool) (p : Bound A x a d) (price : a+2 ≤ 20)
    (eq : addBoard A (cell C x) = C) (h : 20 ≤ mass X C) :
    Solves X C (x,l) := by
  obtain ⟨k,u,t⟩ := p
  by_cases big : 1 ≤ k
  · have z : Delivers X A (x,l) k := by
      rw [delivers_iff_coversDist_single]
      cases l
      · have b := u k 0 (by omega)
        rwa [show tile x k 0 = single (x,false) k by funext w; simp [tile,addBoard,single]] at b
      · have b := u 0 k (by omega)
        rwa [show tile x 0 k = single (x,true) k by funext w; simp [tile,addBoard,single]] at b
    have s : leBoard A C := by
      conv => rhs; rw [← eq]
      intro v; exact Nat.le_add_right _ _
    obtain ⟨E,r,b⟩ := delivers_mono X s z
    exact ⟨E,r,by omega⟩
  have m := mass_add X A (cell C x)
  rw [eq] at m
  unfold cell tile at m
  rw [mass_add,mass_single,mass_single] at m
  rw [show k=0 by omega,Nat.mul_zero] at t
  by_cases w : 1 ≤ C (x,l)
  · exact ⟨_,.refl _,w⟩
  cases l
  · exact delivers_of_walkLen X (.step (v:=(x,false)) (u:=(x,true))
      (.inl (.inl ⟨rfl,fun e => Bool.noConfusion e⟩)) (.refl _)) (by simp; omega)
  exact delivers_of_walkLen X (.step (v:=(x,true)) (u:=(x,false))
    (.inl (.inl ⟨rfl,fun e => Bool.noConfusion e⟩)) (.refl _)) (by simp; omega)


theorem upper : HasGlobalKUpper X 1 20 := by
  rintro ⟨v,l⟩ C h
  have r := broom.complete v
  change v ∈ [0,1,2,3,4,5] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl
  · apply finish C l (branch C (show broom.adj 1 0 by decide) (merge (branch C (show broom.adj 2 1 by decide) (branch C (show broom.adj 3 2 by decide) (leaf C (show broom.adj 4 3 by decide)) (by decide)) (by decide)) (leaf C (show broom.adj 5 1 by decide))) (by decide)) (by decide) _ h
    funext ⟨w,i⟩
    have t := broom.complete w
    change w ∈ [0,1,2,3,4,5] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> simp [cell,tile,addBoard,single]
  · apply finish C l (merge (merge (leaf C (show broom.adj 0 1 by decide)) (branch C (show broom.adj 2 1 by decide) (branch C (show broom.adj 3 2 by decide) (leaf C (show broom.adj 4 3 by decide)) (by decide)) (by decide))) (leaf C (show broom.adj 5 1 by decide))) (by decide) _ h
    funext ⟨w,i⟩
    have t := broom.complete w
    change w ∈ [0,1,2,3,4,5] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> simp [cell,tile,addBoard,single]
  · apply finish C l (merge (branch C (show broom.adj 1 2 by decide) (merge (leaf C (show broom.adj 0 1 by decide)) (leaf C (show broom.adj 5 1 by decide))) (by decide)) (branch C (show broom.adj 3 2 by decide) (leaf C (show broom.adj 4 3 by decide)) (by decide))) (by decide) _ h
    funext ⟨w,i⟩
    have t := broom.complete w
    change w ∈ [0,1,2,3,4,5] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> simp [cell,tile,addBoard,single]
  · apply finish C l (merge (branch C (show broom.adj 2 3 by decide) (branch C (show broom.adj 1 2 by decide) (merge (leaf C (show broom.adj 0 1 by decide)) (leaf C (show broom.adj 5 1 by decide))) (by decide)) (by decide)) (leaf C (show broom.adj 4 3 by decide))) (by decide) _ h
    funext ⟨w,i⟩
    have t := broom.complete w
    change w ∈ [0,1,2,3,4,5] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> simp [cell,tile,addBoard,single]
  · apply finish C l (branch C (show broom.adj 3 4 by decide) (branch C (show broom.adj 2 3 by decide) (branch C (show broom.adj 1 2 by decide) (merge (leaf C (show broom.adj 0 1 by decide)) (leaf C (show broom.adj 5 1 by decide))) (by decide)) (by decide)) (by decide)) (by decide) _ h
    funext ⟨w,i⟩
    have t := broom.complete w
    change w ∈ [0,1,2,3,4,5] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> simp [cell,tile,addBoard,single]
  · apply finish C l (branch C (show broom.adj 1 5 by decide) (merge (leaf C (show broom.adj 0 1 by decide)) (branch C (show broom.adj 2 1 by decide) (branch C (show broom.adj 3 2 by decide) (leaf C (show broom.adj 4 3 by decide)) (by decide)) (by decide))) (by decide)) (by decide) _ h
    funext ⟨w,i⟩
    have t := broom.complete w
    change w ∈ [0,1,2,3,4,5] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> simp [cell,tile,addBoard,single]

theorem exact_twenty : piK X (sc bc ec) 1 = 20 := by
  have u := piK_le_of_upper X (sc bc ec) 1 upper
  have l := piK_gt_of_fail X (sc bc ec) 1 loss
  rw [show mass X stock = 19 by decide] at l
  omega
#print axioms exact_twenty
end Twin
end Prepub
