import BlockAim
open GraphPebbling.Core GraphPebbling.PaperD BlockCost
namespace Blocks
set_option maxHeartbeats 1500000
variable {D m l : Nat} {s : Fin (D-3) → Nat}
variable (A B : Board (V s m l))

abbrev R (A B : Board (V s m l)) := addBoard A (halfFloor B)
def Room (B : Board (V s m l)) (i : Fin m) :=
  ((pool B).map color).count (some i) + 2 ≤ (pool B).length

theorem compare {Y : Type} [DecidableEq Y] [BEq Y] [LawfulBEq Y] (a b : Y) :
    (a == b) = decide (a=b) := by
  by_cases h : a=b <;> simp [h]

theorem send (xs : List (Fin m)) (nd : xs.Nodup)
    (ok : ∀ i ∈ xs, (row B i).bonus = 1)
    (room : ∀ i ∈ xs, Room B i) (size : 2*xs.length < (pool B).length) :
    ∃ C, ZeroLossReachN (G s m l) (2*xs.length) B C ∧
      (∀ i ∈ xs, (row (R A C) i).improved = 1) ∧ C .vx%2=B .vx%2 ∧
      ∀ i : Fin m, ((pool B).map color).count (some i) ≤
         C (tri i 0)/2 + C (tri i 1)/2 + C (tri i 2)/2 + 2*xs.length := by
  have n := map_nd nd (f:=some) (by intro a b e; exact Option.some.inj e)
  have big : 2*(xs.map some).length < (pool B).length := by simpa using size
  obtain ⟨z,rest,first,perm,okz⟩ := paired color _ n (pool B) big (by
    intro o h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have a := room i hi; unfold Room at a; simpa only [List.count_eq_countP,compare] using a)
  let src := z.map Prod.snd
  have len : src.length = 2*xs.length := by
    have a := congrArg List.length first
    simp only [List.length_map,List.length_append] at a
    simp [src]; omega
  have le (x) : src.count x ≤ B x/2 := by
    have h := perm.count_eq x
    rw [count_pool,List.count_append] at h
    have t := tokens_le B x; unfold src; omega
  let E := fun x => A x + (B x/2 - src.count x)
  let dst := dest E xs
  have lens : src.length = dst.length := by simp [len,dst,dest]; omega
  let edges := src.zip dst
  have sf : edges.map Prod.fst = src := List.map_fst_zip (Nat.le_of_eq lens)
  have tf : edges.map Prod.snd = dst := List.map_snd_zip (Nat.le_of_eq lens.symm)
  have mem (y : V s m l) (h : y ∈ dst) : ∃ i ∈ xs, ∃ t, y=tri i t := by
    rcases List.mem_append.mp h with a|a <;> obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a <;> exact ⟨i,hi,_,rfl⟩
  have adj : ∀ e ∈ edges, (G s m l).adj e.1 e.2 := by
    intro e he
    have he1 : e.1 ∈ src := sf ▸ List.mem_map.mpr ⟨e,he,rfl⟩
    have he2 : e.2 ∈ dst := tf ▸ List.mem_map.mpr ⟨e,he,rfl⟩
    have hp : e.1 ∈ pool B := perm.mem_iff.mpr (List.mem_append_left _ he1)
    have ec : z.map Prod.fst = dst.map color := by
      rw [first]; simp [dst,dest,List.map_map,Function.comp_def,tri,color]
    have neq := aligned color color src dst z rfl ec okz e he
    obtain ⟨i,_,t,h⟩ := mem e.2 he2
    rw [h] at neq ⊢
    exact external B hp i t neq
  have odd : ∀ x ∈ edges.map Prod.snd, B x%2=1 := by
    rw [tf]
    intro x h
    obtain ⟨i,hi,t,rfl⟩ := mem x h
    exact (eligible B i (ok i hi)).2 t
  obtain ⟨C,path,bal⟩ := route B edges adj (by rw [sf]; exact le)
    (by rw [tf]; exact dest_nd E nd) odd
  have elen : edges.length=2*xs.length := by simp [edges,lens,←len]
  rw [elen] at path
  simp only [sf,tf] at bal
  have recov (x) : R A C x = E x + dst.count x := by
    have := (bal x).1
    have := le x; unfold R addBoard halfFloor E; omega
  refine ⟨C,path,fun i hi => hit E i xs nd hi (eligible B i (ok i hi)).1 (R A C) recov,?_,?_⟩
  · have ne : LambdaVert.vx ∉ dst := by
      intro h; obtain ⟨_,_,_,e⟩ := mem .vx h; contradiction
    simpa only [List.count_eq_zero.mpr ne,Nat.add_zero] using (bal .vx).2
  intro i
  have w := List.count_le_length (a:=some i) (l:=src.map color)
  rw [List.length_map,len,count_triple] at w
  have e0 := (bal (tri i 0)).1
  have e1 := (bal (tri i 1)).1
  have e2 := (bal (tri i 2)).1
  rw [count_triple,count_pool,count_pool,count_pool]
  simp only [tri,tokens] at *
  omega
end Blocks
