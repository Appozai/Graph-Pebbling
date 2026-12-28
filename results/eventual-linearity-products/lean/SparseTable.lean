import MoveLedger
open GraphPebbling.Core
namespace Prepub.Table
variable {V : Type} {G : Graph V} {F H R P N : Moves V} {B D : Board V}

def Rigid (G : Graph V) (F : Moves V) :=
  ∀ P N, Sub P (flag F) → Sub N (flag F) → out G P = out G N → inp G P = inp G N →
    ∀ i j, P i j ≤ N i j

theorem size_eq (G : Graph V) (s : Sub P N) (h : size G P = size G N) : P = N := by
  funext i j
  refine Nat.le_antisymm (s i j) (Nat.le_of_not_gt ?_)
  intro b
  have l := smaller G (show Sub (cut N P) N from fun x y => Nat.sub_le ..)
    (u:=i) (v:=j) (show 0 < cut N P i j from Nat.sub_pos_of_lt b)
  have e : cut N (cut N P) = P := by
    funext x y; have := s x y; unfold cut; omega
  rw [e] at l; omega

theorem rigid_of_min (l : Legal G F) (p : Pays G F B D)
    (least : ∀ H, Legal G H → Pays G H B D → size G H = size G F → width G F ≤ width G H) :
    Rigid G F := by
  intro P N a b row col i j
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨k,⟨u,v,z,e⟩,lo⟩ := nat_least
    (fun k => ∃ u v, N u v < P u v ∧ F u v = k) ⟨_,i,j,gt,rfl⟩
  let X : Moves V := fun i j => F i j + k*N i j
  let Y : Moves V := fun i j => k*P i j
  let H := cut X Y
  have cap (i j : V) : P i j ≤ 1 := by have := a i j; unfold flag at this; split at this <;> omega
  have sub : Sub Y X := by
    intro i j
    by_cases c : P i j ≤ N i j
    · exact Nat.le_trans (Nat.mul_le_mul_left _ c) (Nat.le_add_left ..)
    have d : k ≤ F i j := Nat.le_of_not_gt fun h => lo _ h ⟨i,j,by omega,rfl⟩
    have w := cap i j
    have k1 : P i j = 1 := by omega
    simp only [X,Y,k1,Nat.mul_one]; omega
  have hs : Sub (flag H) (flag F) := by
    intro i j
    have c := b i j
    by_cases g : 0 < F i j
    · simp only [flag,g,↓reduceIte]; split <;> omega
    have n : N i j = 0 := by simp [flag,g] at c; exact c
    simp [flag,H,cut,X,n,Nat.eq_zero_of_not_pos g]
  have rows : out G H = out G F := by
    funext i
    have m := out_cut G sub i
    change out G H i + out G Y i = out G X i at m
    have c : out G Y i = k*out G P i := total_scale_left _ _ _
    have d : out G X i = out G F i + k*out G N i := by
      change total G.verts (fun j => F i j + k*N i j) = _
      rw [total_add,total_scale_left]; rfl
    rw [c,d,row] at m; omega
  have cols : inp G H = inp G F := by
    funext i
    have m := inp_cut G sub i
    change inp G H i + inp G Y i = inp G X i at m
    have c : inp G Y i = k*inp G P i := total_scale_left _ _ _
    have d : inp G X i = inp G F i + k*inp G N i := by
      change total G.verts (fun j => F j i + k*N j i) = _
      rw [total_add,total_scale_left]; rfl
    rw [c,d,col] at m; omega
  have lh : Legal G H := by
    intro i j g
    apply l
    have r := hs i j
    by_cases c : 0 < F i j
    · exact c
    simp [flag,g,c] at r
  have ph : Pays G H B D := by unfold Pays; rw [rows,cols]; exact p
  have lower := least H lh ph (by unfold size; rw [rows])
  have upper : size G (flag H) ≤ size G (flag F) :=
    mass_mono G (fun i => total_le_total fun j _ => hs i j)
  have same := size_eq G hs (Nat.le_antisymm upper lower)
  have c := cap u v
  have d : P u v = 1 := by omega
  have n : N u v = 0 := by omega
  have pos : 0 < F u v := by
    have q := a u v; unfold flag at q; split at q <;> omega
  have empty : H u v = 0 := by simp [H,cut,X,Y,n,d,e]
  have w := congrFun (congrFun same u) v
  simp [flag,empty,pos] at w

theorem optimal (s : CoversDist G B D) :
    ∃ F, Legal G F ∧ Pays G F B D ∧ Light G F ∧ Rigid G F := by
  obtain ⟨F,l,p,_⟩ := light_table s
  obtain ⟨n,⟨H,g,b,m⟩,least⟩ := nat_least
    (fun t => ∃ H, Legal G H ∧ Pays G H B D ∧ size G H = t) ⟨_,F,l,p,rfl⟩
  obtain ⟨k,⟨T,a,q,c,e⟩,best⟩ := nat_least
    (fun t => ∃ T, Legal G T ∧ Pays G T B D ∧ size G T = n ∧ width G T = t)
    ⟨_,H,g,b,m,rfl⟩
  refine ⟨T,a,q,light_of_min q a ?_,rigid_of_min a q ?_⟩
  · intro J h r; rw [c]; exact Nat.le_of_not_gt fun gt => least _ gt ⟨J,h,r,rfl⟩
  intro J h r z; rw [e]
  exact Nat.le_of_not_gt fun gt => best _ gt ⟨J,h,r,z.trans c,rfl⟩

end Prepub.Table
