import WideCounts
import TargetTriangle
open GraphPebbling.Core GraphPebbling.PaperD Separator
namespace WideAll
set_option maxHeartbeats 1400000
variable {D : Nat} {spec : Profile D} {C : Board (V spec)} {y : Nat}

theorem vx_cap (h : Blocked C .vx y) (i : I D) : C (.mid i) + y ≤ 3 := by
  obtain ⟨x,hx⟩ := group_some (spec:=spec) i
  simpa [bonus,addBoard,single] using
    cap (h i) ((G spec).symm (match_adj hx)) ((G spec).symm (vx_adj hx))

theorem vx_hole (h : Blocked C .vx y) (i : I D) (p : 2 ≤ C (.mid i) + y)
    (x) (hx : x ∈ groups spec i) : C x = 0 := by
  have ge : 2 ≤ bonus C i y (.mid i) := by simpa [bonus,addBoard,single] using p
  simpa [bonus,addBoard,single,(kinds hx).1] using
    gate_zero (h i) ge ((G spec).symm (match_adj hx)) ((G spec).symm (vx_adj hx))

theorem vx_one (hD : 4 ≤ D) (h : Blocked C .vx 1) : low C ≤ 4*m D := by
  have f := plain hD h
  have ax := empty f
  by_cases big : ∃ i, 2 ≤ C (.mid i)
  · obtain ⟨i,p⟩ := big
    have z (j : I D) (x) (hx : x ∈ groups spec j) : C x = 0 := by
      by_cases eq : i=j
      · subst j; exact vx_hole h i (by omega) x hx
      have ge : 2 ≤ bonus C j 1 (.mid i) := by simpa [bonus,addBoard,single,eq] using p
      obtain ⟨A,t,v,le⟩ := spent (h j) ge (mid_adj (spec:=spec) eq)
      simp [bonus,addBoard,single] at v
      have := gate_zero t (show 2 ≤ A (.mid j) by omega) ((G spec).symm (match_adj hx)) ((G spec).symm (vx_adj hx))
      have b := le x ((kinds hx).1 i)
      simp [bonus,addBoard,single,(kinds hx).1] at b
      omega
    have := only_mids 2 (fun i => by have := vx_cap h i; omega) z
    omega
  have g : low C ≤ 4*m D+(m D+m D)*0+C .vx := by
    apply group_sum 0
    intro i
    have one : C (.mid i) ≤ 1 := Nat.le_of_not_gt fun p => big ⟨_,p⟩
    by_cases o : C (.mid i) = 0
    · have ha := group_max (C:=C) (i:=i) (fun _ hx => pair_forbidden f ((G spec).symm (vx_adj hx)))
      omega
    have z := total_zero_of_all_zero (vx_hole h i (by omega))
    have := group_pos (spec:=spec) i; omega
  omega

theorem apex (hD : 4 ≤ D) : HasRootedUpper (G spec) .vx 1 (G spec).order := by
  apply lift_price hD
  intro C y h
  have f := plain hD h
  have ax := empty f
  have v := vx_cap h ⟨0,by have := wm hD; omega⟩
  have : y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · have := vx_zero hD f; omega
  · have := vx_one hD h; omega
  · have := only_mids (C:=C) 1 (fun i => by have := vx_cap h i; omega)
      (fun i => vx_hole h i (by omega))
    omega
  · have := only_mids (C:=C) 0 (fun i => by have := vx_cap h i; omega)
      (fun i => vx_hole h i (by omega))
    omega

theorem all_roots (hD : 4 ≤ D) : HasGlobalKUpper (G spec) 1 (G spec).order := by
  intro x
  cases x with
  | v0 => exact top hD
  | vx => exact apex hD
  | up j t => exact internal hD (apex hD) j t
  | mid j => exact mid_price hD j
  | bot3 i t =>
    let j : I D := ⟨i.val,by have := i.isLt; unfold m at *; omega⟩
    apply bot_price hD (i:=j)
    unfold groups groupVerts
    rw [dite_eq_left (show j.val < m D from i.isLt)]
    exact List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩
  | bot1 i =>
    let j : I D := ⟨m D+i.val,by have := i.isLt; unfold m at *; omega⟩
    apply bot_price hD (i:=j)
    unfold groups groupVerts
    rw [dite_eq_right (show ¬ j.val < m D from Nat.not_lt.mpr (Nat.le_add_right _ _))]
    apply List.mem_singleton.mpr
    congr 1
    apply Fin.ext
    simp [j]

theorem class_zero (hD : 4 ≤ D) :
    piK (LambdaCanon D spec.width) (conn spec hD) 1 = (LambdaCanon D spec.width).order ∧
    ∀ x, piRooted (LambdaCanon D spec.width) (conn spec hD) x 1 = (LambdaCanon D spec.width).order := by
  have le := piK_le_of_upper _ (conn spec hD) 1 (all_roots (spec:=spec) hD)
  have lo (x) := piRooted_ge_order _ (conn spec hD) x
  exact ⟨Nat.le_antisymm le (Nat.le_trans (lo .v0) (piRooted_le_piK _ _ _ _)),
    fun x => Nat.le_antisymm (Nat.le_trans (piRooted_le_piK _ _ _ _) le) (lo x)⟩

end WideAll
