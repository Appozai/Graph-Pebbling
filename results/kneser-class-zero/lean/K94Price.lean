import K94Neighbors
import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Weight
namespace Prepub.K94
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def lossAt (C : Board Pt) (x : Pt) :=
  holes w0 C x + holes w1 C x + holes w2 C x + holes w3 C x + holes w4 C x

theorem bill_eq (C : Board Pt) :
    bill C = mass graph (fun x => net x * C x) + mass graph (lossAt C) := by
  unfold bill tally wt mass
  simp only [← total_add]
  apply total_congr; intro x _
  simp only [lossAt,net,Nat.add_mul]
  omega

theorem root_zero {C : Board Pt} (h : ¬ Solves graph C 0) : C 0=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun t => h ⟨_,.refl _,t⟩))

theorem lower_bill {C : Board Pt} (h : ¬ Solves graph C 0) :
    7 * mass graph C + mass graph (lossAt C) ≤ bill C := by
  rw [bill_eq]; apply Nat.add_le_add_right
  unfold mass; rw [← total_scale_left]
  apply total_le_total; intro v _
  rcases net_check v with e|e|e
  · rw [e,root_zero h]; simp
  · exact Nat.mul_le_mul_right _ (by omega)
  rw [e.1]; exact Nat.le_refl _

theorem has_heavy {C : Board Pt} (m : 137 ≤ mass graph C) (h : ¬ Solves graph C 0) :
    ∃ v, net v=7 ∧ 2 ≤ C v := by
  apply Classical.byContradiction; intro no
  have b : 8 * mass graph C ≤ mass graph (fun x => net x * C x) + 60 := by
    rw [← sixty]
    unfold mass; rw [← total_scale_left,← total_add]
    apply total_le_total; intro v _
    rcases net_check v with e|e|e
    · rw [e,root_zero h]; simp
    · exact Nat.le_trans (Nat.mul_le_mul_right (C v) e) (Nat.le_add_right _ _)
    have q : C v ≤ 1 := Nat.le_of_not_gt (fun i => no ⟨v,e.1,i⟩)
    rw [e.1]; simp; omega
  have := upper_basic h
  rw [bill_eq] at this; omega

theorem hole_at {C : Board Pt} {x : Pt} (l : net x=7) (e : C x%2=0) :
    lossAt C x=3 := by
  have q (w : Board Pt) : holes w C x = holes w (fun _ => 0) x := by
    simp [holes,e]
  unfold lossAt; rw [q w0,q w1,q w2,q w3,q w4]
  exact (low_props _ l).2.2

theorem three_cost (C : Board Pt) (a b c : Pt) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : lossAt C a=3) (v : lossAt C b=3) (w : lossAt C c=3) :
    9 ≤ mass graph (lossAt C) := by
  have l : leBoard (addBoard (addBoard (single a 3) (single b 3)) (single c 3)) (lossAt C) := by
    intro x
    by_cases i : x=a
    · subst x; simp [addBoard,single,u,ab,ac]
    by_cases j : x=b
    · subst x; simp [addBoard,single,v,i,bc]
    by_cases k : x=c
    · subst x; simp [addBoard,single,w,i,j]
    simp [addBoard,single,i,j,k]
  have := mass_mono graph l
  rw [mass_add,mass_add,mass_single,mass_single,mass_single] at this
  exact this

theorem local_137 (C : Board Pt) (m : 137 ≤ mass graph C) : Solves graph C 0 := by
  apply Classical.byContradiction; intro h
  obtain ⟨x,l,big⟩ := has_heavy m h
  have lb := lower_bill h
  have ub := upper_active h l big
  have cost {y : Pt} (n : validNbr x y) : lossAt C y=3 := by
    apply hole_at n.1
    by_cases e : C y%2=1
    · have q := upper_extra h l big n.2.1 n.2.2 n.1 e
      omega
    omega
  obtain ⟨p,q,r,u,v,w⟩ := three_neighbors x l
  have := three_cost C _ _ _ p q r (cost u) (cost v) (cost w)
  omega

theorem transport (n : Nat) (localWin : ∀ C, n ≤ mass graph C → Solves graph C 0) :
    HasUpperPrice graph n := by
  intro x C m
  obtain ⟨e,t⟩ := transitive x
  have d := localWin (e.mapBoard C) (by rw [e.mapBoard_mass]; exact m)
  rw [← t] at d
  have j := e.symm.map_delivers d
  have b : e.symm.mapBoard (e.mapBoard C) = C := by
    funext v; change C (e.invFun (e.toFun v))=C v; rw [e.left_inv]
  rw [b,show e.symm.toFun (e.toFun x) = x from e.left_inv x] at j
  exact j

theorem upper_137 : HasUpperPrice graph 137 := transport 137 local_137

theorem to_zero (x : Pt) : ∃ d, WalkLen graph x 0 d := by
  have walk (w : Board Pt) (s : Certified w) (cap' : ∀ v, w v ≤ 16)
      (v : Pt) (pos : 1 ≤ w v) : ∃ d, WalkLen graph v 0 d := by
    induction ht : 16 - w v using Nat.strongRecOn generalizing v with
    | ind n ih =>
      obtain ⟨y,a,z⟩ := s.strategy.parent v pos
      rcases z with e|e
      · subst y; exact ⟨_,.step a (.refl _)⟩
      have := cap' y
      obtain ⟨d,b⟩ := ih _ (show 16-w y < n by omega) y (by omega) rfl
      exact ⟨_,.step a b⟩
  by_cases z : x=0
  · subst x; exact ⟨0,.refl _⟩
  have b : 1 ≤ net x := by
    rcases net_check x with u|u|u
    · exact False.elim (z u)
    · omega
    · omega
  unfold net at b
  by_cases h : 1 ≤ w0 x
  · exact walk _ ok0 (fun v => (small_weights v).1) x h
  by_cases i : 1 ≤ w1 x
  · exact walk _ ok1 (fun v => (small_weights v).2.1) x i
  by_cases j : 1 ≤ w2 x
  · exact walk _ ok2 (fun v => (small_weights v).2.2.1) x j
  by_cases k : 1 ≤ w3 x
  · exact walk _ ok3 (fun v => (small_weights v).2.2.2.1) x k
  exact walk _ ok4 (fun v => (small_weights v).2.2.2.2) x (by omega)

theorem connected : Connected graph := by
  intro u v
  obtain ⟨_,h⟩ := to_zero u
  obtain ⟨_,k⟩ := to_zero v
  exact ⟨_,walkLen_trans h (walkLen_symm k)⟩

theorem bounds : 126 ≤ piK graph connected 1 ∧ piK graph connected 1 ≤ 137 := by
  have p := piRooted_ge_order graph connected 0
  rw [graph_order] at p
  exact ⟨Nat.le_trans p (piRooted_le_piK graph connected 0 1),
    piK_le_of_upper graph connected 1 upper_137⟩
#print axioms bounds
end Prepub.K94
