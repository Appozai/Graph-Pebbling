import HarvestHub
open GraphPebbling.Core
namespace TriGrowth.Small
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {k : Nat} {B C D : Board (TkVert k)} {x y t : TkVert k} {m n : Nat}

def emptyBit (v : Nat) := 1 - v%2
def penalty (C : Board (TkVert k)) (i : Fin k) :=
  emptyBit (C (.g i)) + emptyBit (rows C i) + emptyBit (cols C i) + emptyBit (C (.x i))

theorem broad (C : Board (TkVert k)) (j : Fin k) :
    mass (TkGraph k) C + penalty C j ≤ 4*k + 1 + 2*A C + 2*Z C + 2*W C := by
  let L := List.finRange k
  have row : total L (fun i => C (.g i)+C (.u i)+C (.w i)+C (.x i)+(if i=j then penalty C j else 0)) ≤
      total L (fun i => 4+2*(C (.g i)/2)+2*(rows C i/2)+2*(cols C i/2)) := by
    apply total_le_total;intro i _
    by_cases e : i=j
    · subst i;simp [penalty,emptyBit,rows,cols];omega
    simp [e,rows,cols];omega
  unfold L at row
  simp only [total_add,total_const,total_scale_left,List.length_finRange,
    total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)] at row
  rw [mass_eq];simp only [total_add,A,Z,W]
  omega

def shortfall (C : Board (TkVert k)) (j : Fin k) :=
  1-(C (.g j)+rows C j/2)+emptyBit (rows C j)+emptyBit (cols C j)

theorem gate_count (C : Board (TkVert k)) (j : Fin k)
    (lo : ∀ i, C (.g i)+uj C i/2 ≤ 1) :
    mass (TkGraph k) C + shortfall C j ≤ 4*k+C .a+Z C+2*W C := by
  let L := List.finRange k
  have row : total L (fun i => C (.g i)+C (.u i)+C (.w i)+C (.x i)+(if i=j then shortfall C j else 0)) ≤
      total L (fun i => 4+rows C i/2+2*(cols C i/2)) := by
    apply total_le_total;intro i _
    have t := lo i;unfold uj rows at t
    by_cases e : i=j
    · subst i;simp [shortfall,emptyBit,rows,cols];omega
    simp [e,rows,cols];omega
  unfold L at row
  simp only [total_add,total_const,total_scale_left,List.length_finRange,
    total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)] at row
  rw [mass_eq];simp only [total_add,Z,W];omega

theorem mid_count (C : Board (TkVert k)) (lo : ∀ i,uj C i ≤ 3)
    (hk : 8 ≤ k) (capZ : Z C ≤ 7) :
    C .z + total (List.finRange k) (rows C) ≤ k+5 := by
  let L := List.finRange k
  have z : C .z + total L (fun i => rows C i/2)=Z C := rfl
  have le (f : Fin k → Nat) (q : ∀ i,rows C i ≤ f i) : total L (rows C) ≤ total L f :=
    total_le_total (fun i _ => q i)
  by_cases a : Z C ≤ 2
  · have v := le (fun i => 1+2*(rows C i/2)) (fun _ => by omega)
    rw [total_add,total_scale_left,total_const,Nat.mul_one,show L.length=k by simp [L]] at v
    change C .z+total L (rows C) ≤ _;omega
  by_cases b : Z C ≤ 5
  · have v := le (fun i => 1+rows C i/2) (by intro i;have := lo i;unfold uj at this;omega)
    rw [total_add,total_const,Nat.mul_one,show L.length=k by simp [L]] at v
    change C .z+total L (rows C) ≤ _;omega
  have v := le (fun _ => 0) (by intro i;have := lo i;unfold uj at this;omega)
  rw [total_const,Nat.mul_zero] at v
  change C .z+total L (rows C) ≤ _;omega

theorem side_count (C : Board (TkVert k)) (lo : ∀ i,wj C i ≤ 7) (capW : W C ≤ 7) :
    total (List.finRange k) (cols C) ≤ k+10 := by
  let L := List.finRange k
  have le (f : Fin k → Nat) (q : ∀ i,cols C i ≤ f i) : total L (cols C) ≤ total L f :=
    total_le_total (fun i _ => q i)
  have e : total L (fun i => cols C i/2)=W C := rfl
  change total L (cols C) ≤ _
  by_cases a : W C ≤ 5
  · have u := le (fun i => 1+2*(cols C i/2)) (fun _ => by omega)
    rw [total_add,total_scale_left,total_const,Nat.mul_one,show L.length=k by simp [L]] at u
    omega
  have u := le (fun i => 1+cols C i/2) (by intro i;have := lo i;unfold wj at this;omega)
  rw [total_add,total_const,Nat.mul_one,show L.length=k by simp [L]] at u
  omega
end TriGrowth.Small
