import SparseTable
import PaperF_Universal
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Table
variable {V : Type} {G : Graph V} {F L : Moves V} {x y : V}

theorem total_cap (G : Graph V) (L : Moves V) (x : V) (a : ∀ y, L x y ≤ 1)
    (b : ∀ y z, 0 < L x y → 0 < L x z → y = z) : out G L x ≤ 1 := by
  classical
  by_cases h : ∃ y, 0 < L x y
  · obtain ⟨y,p⟩ := h
    have le : leBoard (L x) (single y 1) := by
      intro j
      by_cases c : 0 < L x j
      · simp [single,b j y c p,a]
      simp [Nat.eq_zero_of_not_pos c]
    have := mass_mono G le
    rw [mass_single] at this; exact this
  have z : out G L x = 0 := total_zero_of_all_zero fun y _ =>
    Nat.eq_zero_of_not_pos fun c => h ⟨y,c⟩
  omega

def tr (L : Moves V) : Moves V := fun x y => L y x

structure Box (G : Graph V) (F L : Moves V) (A B : Board V) : Prop where
  sub : Sub L (flag F)
  left : ∀ x y, 0 < L x y → 0 < A x
  right : ∀ x y, 0 < L x y → 0 < B y
  dense : mass G A + mass G B < size G L

namespace Box
variable {A B : Board V} (p : Box G F L A B)
include p

theorem flip : Box G (tr F) (tr L) B A := by
  refine ⟨fun i j => p.sub j i,fun i j => p.right j i,fun i j => p.left j i,?_⟩
  rw [Nat.add_comm]
  change _ < mass G (inp G L)
  rw [sum_in]; exact p.dense

theorem row_branch (least : ∀ M X Y, Box G F M X Y → mass G A+mass G B ≤ mass G X+mass G Y)
    (e : 0 < L x y) : ∃ z, z ≠ y ∧ 0 < L x z := by
  classical
  apply Classical.byContradiction
  intro stop
  let M : Moves V := fun i j => if i=x then 0 else L i j
  let X : Board V := decAt A x
  have less : mass G X + 1 = mass G A := mass_decAt G (p.left x y e)
  have o : out G L = addBoard (out G M) (single x (out G L x)) := by
    funext i
    change total G.verts (L i) = total G.verts (fun j => if i=x then 0 else L i j) + _
    by_cases c : i=x <;> simp [c,single,total_const,out]
  have cap : out G L x ≤ 1 := by
    apply total_cap G L x
    · intro j; have l := p.sub x j
      unfold flag at l; split at l <;> omega
    intro i j a b
    have u : i = y := Classical.byContradiction fun n => stop ⟨i,n,a⟩
    have v : j = y := Classical.byContradiction fun n => stop ⟨j,n,b⟩
    exact u.trans v.symm
  have m : size G L = size G M + out G L x := by
    unfold size; conv => lhs; rw [o,mass_add,mass_single]
  have sub : Sub M L := by intro i j; unfold M; split <;> omega
  have d := p.dense
  have b : Box G F M X B := by
    refine ⟨fun i j => Nat.le_trans (sub i j) (p.sub i j),?_,
      fun i j a => p.right i j (Nat.lt_of_lt_of_le a (sub i j)),by omega⟩
    intro i j a
    by_cases c : i=x
    · simp [M,c] at a
    simpa [X,decAt,c] using p.left i j (Nat.lt_of_lt_of_le a (sub i j))
  have := least M X B b
  omega

end Box

structure Branch (F L : Moves V) : Prop where
  sub : Sub L (flag F)
  first : ∃ x y, 0 < L x y
  across : ∀ x y, 0 < L x y → ∃ z, z ≠ y ∧ 0 < L x z
  down : ∀ x y, 0 < L x y → ∃ z, z ≠ x ∧ 0 < L z y

theorem branch (dense : 2*G.order < width G F) : ∃ L, Branch F L := by
  let U : Board V := fun _ => 1
  have c : mass G U = G.order := by simp [mass,U,total_const,Graph.order]
  have b : Box G F (flag F) U U :=
    ⟨fun _ _ => Nat.le_refl _,fun _ _ _ => Nat.le_refl 1,fun _ _ _ => Nat.le_refl 1,
      by rw [c]; unfold width at dense; omega⟩
  obtain ⟨k,⟨L,A,B,p,e⟩,lo⟩ := nat_least
    (fun k => ∃ L A B, Box G F L A B ∧ mass G A+mass G B = k) ⟨_,_,_,_,b,rfl⟩
  have least : ∀ M X Y, Box G F M X Y → mass G A+mass G B ≤ mass G X+mass G Y := by
    intro M X Y h; rw [e]
    exact Nat.le_of_not_gt fun g => lo _ g ⟨_,_,_,h,rfl⟩
  refine ⟨L,p.sub,?_,fun _ _ a => p.row_branch least a,?_⟩
  · apply Classical.byContradiction; intro bad
    have z : size G L = 0 := total_zero_of_all_zero fun i _ =>
      total_zero_of_all_zero fun j _ => Nat.eq_zero_of_not_pos fun h => bad ⟨i,j,h⟩
    have := p.dense; omega
  intro i j a
  refine p.flip.row_branch (x:=j) (y:=i) ?_ a
  intro M X Y h; rw [Nat.add_comm (mass G B),Nat.add_comm (mass G X)]
  exact least _ _ _ h.flip
end Prepub.Table
