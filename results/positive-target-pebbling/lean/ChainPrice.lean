import Chain
open GraphPebbling.Core
namespace LayerMoves
theorem reverse_sum (n : Nat) (f : Nat → Nat) :
    sum n f = sum n (fun x => f (n-1-x)) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := split_sum (show 0 < n+1 by omega) f
    rw [sum_zero,Nat.zero_add,show n+1-1-0=n by omega] at h
    conv => rhs; rw [sum_step]
    rw [show n+1-1-n=0 by omega]
    omega

variable {V : Type} [DecidableEq V] {G : Graph V} {D w : Nat}
namespace Chain
namespace Inputs
variable {H : Chain G D w} (F : Inputs H) {C : Board V}

theorem end_right (hb : F.budget C) {T r : Nat}
    (order : H.W+2+T = 2^D) (bound : 2^D ≤ F.upper C+r) (res : r ≤ T)
    (fail : ¬ Solves G C H.z) : 2^D < C H.o+2*r := by
  have hd := H.wide.long
  obtain ⟨p,ha⟩ := F.left C (D-1) (by omega)
  have hz : C H.z = 0 := Nat.eq_zero_of_not_pos (fun h => fail ⟨C,.refl _,h⟩)
  apply endpoint_obstruction ha H.wide (by omega) _ _ fail order _ res
  · rw [show D-1+1=D by omega,H.finish]; simp
  · intro x
    unfold leftStock
    have := F.use_le hb x
    omega
  · rw [F.upper_eq,hz,Nat.add_zero] at bound
    exact bound

theorem end_left (hb : F.budget C) {T r : Nat}
    (order : H.W+2+T = 2^D) (bound : 2^D ≤ F.upper C+r) (res : r ≤ T)
    (fail : ¬ Solves G C H.o) : 2^D < C H.z+2*r := by
  have hd := H.wide.long
  obtain ⟨p,ha⟩ := F.right C (D-1) (by omega)
  have hz : C H.o = 0 := Nat.eq_zero_of_not_pos (fun h => fail ⟨C,.refl _,h⟩)
  unfold W at order
  rw [reverse_sum] at order
  apply endpoint_obstruction ha H.wide (by omega) _ _ fail order _ res
  · rw [Nat.sub_self,H.start]; simp
  · intro x
    unfold rightStock
    have h := F.use_le hb x
    rw [reverse_sum] at h
    change single H.z (C H.z) x + sum (D-1) (fun k => F.useAt C x (D-1-1-k)) ≤ C x
    omega
  · rw [F.upper_eq,hz,Nat.zero_add,reverse_sum] at bound
    exact bound

theorem both (hb : F.budget C) {i : Nat} (hi : i < D-1) :
    leBoard (addBoard (load C (H.row i))
      (addBoard (addBoard (F.leftStock C i) (F.rightStock C (D-2-i))) (F.feed i).stock)) C := by
  intro x
  have h := F.use_le hb x
  rw [split_sum hi,show D-1-1=D-2 by omega] at h
  unfold leftStock rightStock addBoard
  simp only [useAt] at *
  omega

theorem internal (hb : F.budget C) (bound : H.W+2 ≤ F.upper C)
    {i : Nat} (hi : i < D-1) {z : V} (hz : z ∈ H.row i) : Solves G C z := by
  obtain ⟨_,a⟩ := F.left C i (by omega)
  obtain ⟨_,b⟩ := F.right C (D-2-i) (by omega)
  rw [show D-1-(D-2-i)=i+1 by omega] at b
  have h := F.both hb hi
  apply spine_target H.wide a b (by omega) hz _ _ (F.feed i) _ _ _
  · intro x; have := h x; unfold addBoard at this; omega
  · intro x; have := h x; unfold addBoard at this; omega
  · intro x; have := h x; unfold addBoard at this; omega
  · exact fun u hu he => H.clique (i+1) (by omega) (by omega) u hu z hz he
  · unfold W at bound
    rw [F.upper_eq,split_sum hi,split_sum hi,show D-1-1=D-2 by omega] at bound
    simp only [width,amount,base,charge,row] at *
    omega

theorem side (hb : F.budget C) {i k : Nat}
    (cost : k=1 ∨ k=2) (hi : k ≤ i) (hj : i+1+k < D)
    (bound : H.W+2+(4*(k-1)+1) ≤ F.upper C)
    {z : V} (join : ∀ u ∈ H.row i, G.adj u z) : Delivers G C z k := by
  obtain ⟨_,a⟩ := F.left C i (by omega)
  obtain ⟨_,b⟩ := F.right C (D-2-i) (by omega)
  rw [show D-1-(D-2-i)=i+1 by omega] at b
  have hn : i < D-1 := by omega
  apply side_target H.wide a b (p:=k) (by omega) hj (by omega)
    (Nat.le_trans H.size (H.widths _ (by omega) (by omega))) join (F.feed i) (F.both hb hn)
  unfold W at bound
  rw [F.upper_eq,split_sum hn,split_sum hn,show D-1-1=D-2 by omega] at bound
  simp only [width,amount,base,charge,row] at *
  omega

end Inputs

variable (H : Chain G D w)
def empty : Inputs H where
  feed i := ⟨fun _ => 0,0,0,by
    intro t ht _
    have h : t = [] := List.eq_nil_of_length_eq_zero ht
    rw [h]; exact covers_id _ _⟩
  cheap _ _ _ := rfl
  dear _ _ _ := rfl

theorem zero_sum (n : Nat) : sum n (fun _ => 0) = 0 :=
  total_zero_of_all_zero (fun _ _ => rfl)

theorem empty_upper (C : Board V) : H.empty.upper C = H.baseMass C := by
  change H.baseMass C + sum (D-1) (fun _ => 0) = _
  rw [zero_sum,Nat.add_zero]

theorem empty_budget (C : Board V) (h : leBoard (H.baseBoard C) C) : H.empty.budget C := by
  intro x
  change H.baseBoard C x + sum (D-1) (fun _ => 0) ≤ C x
  rw [zero_sum,Nat.add_zero]; exact h x

/-- A general criterion. The side fibres may deliver their capacity to
different positions for different boards. The endpoint escape clauses only
apply to the indicated extreme piles. -/
theorem upper_price {T : Nat} (order : H.W+2+T = 2^D)
    (allocate : ∀ C, 2^D ≤ mass G C → ∃ (F : Inputs H) (r : Nat),
      F.budget C ∧ 2^D ≤ F.upper C+r ∧ r ≤ T ∧
      (2^D < C H.o+2*r → Solves G C H.z) ∧
      (2^D < C H.z+2*r → Solves G C H.o))
    (outside : ∀ C, 2^D ≤ mass G C → ∀ z, z ≠ H.o → z ≠ H.z →
      (∀ i, i < D-1 → z ∉ H.row i) → Solves G C z) :
    HasUpperPrice G (2^D) := by
  intro z C hc
  obtain ⟨F,r,hb,hm,hr,fo,ba⟩ := allocate C hc
  apply Classical.byContradiction
  intro fail
  by_cases ho : z = H.o
  · subst z
    exact fail (ba (F.end_left hb order hm hr fail))
  by_cases hz : z = H.z
  · subst z
    exact fail (fo (F.end_right hb order hm hr fail))
  exact fail (outside C hc z ho hz fun i hi hin => fail (F.internal hb (by omega) hi hin))

end Chain
end LayerMoves
