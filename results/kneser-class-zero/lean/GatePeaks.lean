import GateBonuses
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {C : Board Pt} {x y : Pt}
def peak (C : Board Pt) (x : Pt) := if 8 ≤ C x then 1 else 0
def peaks (C : Board Pt) := total sources (peak C)

theorem peak_limit (h : Losing C) : peaks C ≤ 2 := by
  let f (i : Idx) x := if chart i x=2 then peak C x else 0
  have t (i : Idx) : total sources (f i) ≤ 1 := by
    by_cases v : ∃ x ∈ sources, ample (chart i) C x
    · obtain ⟨x,j,g⟩ := v
      have l := (one_large (bandAt i) h g).2
      have m := total_le_total (xs:=sources) (f:=f i) (g:=single x 1) (by
        intro y _
        by_cases r : y=x
        · subst y; simp [f,peak,single];split <;> (try split) <;> omega
        have k : chart i y=2 → 8 ≤ C y → False := fun a b => r (l y ⟨a,b⟩).symm
        by_cases a : chart i y=2
        · have z : ¬8 ≤ C y := k a; simp [f,peak,a,z]
        simp [f,a])
      unfold single at m
      rw [total_ite_eq unique_sources j] at m; exact m
    have z : total sources (f i)=0 := total_zero_of_all_zero (by
      intro y j
      have k : chart i y=2 → 8 ≤ C y → False := fun a b => v ⟨y,j,a,b⟩
      by_cases a : chart i y=2
      · have z : ¬8 ≤ C y := k a; simp [f,peak,a,z]
      simp [f,a])
    omega
  have u : sumFive (fun i => total sources (f i)) = 2*peaks C := by
    unfold sumFive peaks; simp only [←total_add,←total_scale_left]
    apply total_congr; intro v j
    have s := (low_props v (mem.mp j)).2.1
    have eq (i : Idx) : 4*f i v=extra (chart i) v * peak C v := by
      unfold f extra; split <;> simp
    have m := congrArg (fun z => z*peak C v) s
    change (extra (chart 0) v + extra (chart 1) v + extra (chart 2) v +
      extra (chart 3) v + extra (chart 4) v)*peak C v = _ at m
    simp only [Nat.add_mul,←eq] at m; omega
  have := five_mono (f:=fun i => total sources (f i)) (g:=fun _ => 1) t
  change _ ≤ 5 at this; omega

theorem pair_cap (h : Losing C) :
    mass graph (zPairs C) ≤ 3*count C+4*peaks C ∧ peaks C ≤ count C := by
  rw [pairs]; unfold count peaks; simp only [←total_scale_left,←total_add]
  constructor
  · apply total_le_total; intro x j
    have r : C x ≤ 15 := by
      have a := mem.mp j
      have v : ∃ i, chart i x=2 := by
        apply Classical.byContradiction; intro k
        have z (i : Idx) : chart i x=1 := (low_far _ a i).resolve_right (fun g => k ⟨i,g⟩)
        have := count_on x a; simp [sumFive,z] at this
      obtain ⟨i,t⟩ := v
      by_cases g : 8 ≤ C x
      · exact (one_large (bandAt i) h (x:=x) ⟨t,g⟩).1
      omega
    unfold busy peak;split <;> split <;> omega
  apply total_le_total; intro x _
  unfold peak busy;split <;> split <;> omega

theorem three_empty (j : net x=7) (y : ¬ ∃ y, validNbr x y ∧ C y%2=1) :
    3 ≤ mass graph (zEven C) := by
  obtain ⟨i,k,l,r,s,t⟩ := three_neighbors x j
  have cost {v} (m : validNbr x v) : zEven C v = 1 := by
    have q : C v%2 ≠ 1 := fun e => y ⟨_,m,e⟩
    unfold zEven; rw [ite_eq_left m.1]; omega
  generalize (neighbors x).1 = d at *
  generalize (neighbors x).2.1 = e at *
  generalize (neighbors x).2.2 = f at *
  have le : leBoard (addBoard (addBoard (single d 1) (single e 1)) (single f 1)) (zEven C) := by
    intro v
    by_cases v1 : v=d
    · subst v; simp [addBoard,single,i,k,cost r]
    by_cases v2 : v=e
    · subst v; simp [addBoard,single,v1,l,cost s]
    by_cases v3 : v=f
    · subst v; simp [addBoard,single,v1,v2,cost t]
    simp [addBoard,single,v1,v2,v3]
  have := mass_mono graph le
  rw [mass_add,mass_add,mass_single,mass_single,mass_single] at this
  omega

theorem bonus_six (h : Losing C) (a : net x=7) (b : 6 ≤ C x) :
    28 ≤ J C + 4*mass graph (zEven C) := by
  by_cases q : ∃ y, validNbr x y ∧ C y%2=1
  · obtain ⟨y,v,r⟩ := q
    have k : ∀ i, chart i y=2 → chart i x=1 := by
      intro i; obtain ⟨s,t,u,d,e⟩ := v.2.2
      match i with
      | 0 => exact s
      | 1 => exact t
      | 2 => exact u
      | 3 => exact d
      | 4 => exact e
    have m := five_mono (f:=fun i => 8*chart i x+6*chart i y) (g:=fun i => 14+margin C i)
      (by
        intro i
        rcases low_far y v.1 i with t|t
        · rcases low_far x a i with s|s
          · omega
          have := (m_on h s (by omega)).2 b; omega
        have l := k i t; have := m_odd h l b v.2.1 t r; omega)
    have := count_on x a; have := count_on y v.1
    unfold J; simp only [sumFive] at *; omega
  have := three_empty a q; have := (bonus_four h a (by omega)).2 b; omega
end Prepub.K94.Packing
