import LambdaCounts
import TargetTriangle
open GraphPebbling.Core GraphPebbling.PaperD Separator
namespace StdAll
set_option maxHeartbeats 1400000
variable {D : Nat} {C : Board (V D)} {y : Nat}

theorem vx_cap (h : Blocked C .vx y) (i : I D) : C (.mid i) + y ≤ 3 := by
  obtain ⟨x,hx⟩ := group_some i
  simpa [bonus,addBoard,single] using
    cap (h i) ((G D).symm (match_adj hx)) ((G D).symm (vx_adj hx))

theorem vx_hole (h : Blocked C .vx y) (i : I D) (p : 2 ≤ C (.mid i) + y)
    (x) (hx : x ∈ groups i) : C x = 0 := by
  have ge : 2 ≤ bonus C i y (.mid i) := by simpa [bonus,addBoard,single] using p
  simpa [bonus,addBoard,single,(kinds hx).1] using
    gate_zero (h i) ge ((G D).symm (match_adj hx)) ((G D).symm (vx_adj hx))

theorem vx_one (hD : 4 ≤ D) (h : Blocked C .vx 1) : low C ≤ 4*m D := by
  have f := plain hD h
  have ax := empty f
  by_cases big : ∃ i, 2 ≤ C (.mid i)
  · obtain ⟨i,p⟩ := big
    have z (j : I D) (x) (hx : x ∈ groups j) : C x = 0 := by
      by_cases eq : i=j
      · subst j; exact vx_hole h i (by omega) x hx
      have ge : 2 ≤ bonus C j 1 (.mid i) := by simpa [bonus,addBoard,single,eq] using p
      obtain ⟨A,t,v,le⟩ := spent (h j) ge (mid_adj eq)
      simp [bonus,addBoard,single] at v
      have := gate_zero t (show 2 ≤ A (.mid j) by omega) ((G D).symm (match_adj hx)) ((G D).symm (vx_adj hx))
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
    · have ha := group_max (C:=C) (i:=i) (fun _ hx => pair_forbidden f ((G D).symm (vx_adj hx)))
      omega
    have z := total_zero_of_all_zero (vx_hole h i (by omega))
    have := group_pos i; omega
  omega

theorem apex (hD : 4 ≤ D) : HasRootedUpper (G D) .vx 1 (G D).order := by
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

theorem all_roots (hD : 4 ≤ D) : HasGlobalKUpper (G D) 1 (G D).order := by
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
    piK (LambdaStd D) (conn hD) 1 = (LambdaStd D).order ∧
    ∀ x, piRooted (LambdaStd D) (conn hD) x 1 = (LambdaStd D).order := by
  have le := piK_le_of_upper _ (conn hD) 1 (all_roots hD)
  have lo (x) := piRooted_ge_order _ (conn hD) x
  exact ⟨Nat.le_antisymm le (Nat.le_trans (lo .v0) (piRooted_le_piK _ _ _ _)),
    fun x => Nat.le_antisymm (Nat.le_trans (piRooted_le_piK _ _ _ _) le) (lo x)⟩

theorem linear (hD : 4 ≤ D) (k : Nat) : piK (G D) (conn hD) k = k * (G D).order := by
  apply Nat.le_antisymm
  · have b := piK_mul_le _ (conn hD) k
    rw [(class_zero hD).1] at b
    exact b
  let n := piK (G D) (conn hD) k
  obtain ⟨E,r,h⟩ := (piK_spec _ (conn hD) k).1 .v0 (single .vx n) (by rw [mass_single]; exact Nat.le_refl _)
  have hz (x : V D) : lambdaLayer x ≤ D := by cases x <;> simp [lambdaLayer] <;> omega
  have q := dyadic_potential_reach (G D) D lambdaLayer hz (fun e => (lambdaLayer_adj_diff hD e).2) r
  have eq : (fun x : V D => single .vx n x * 2^(D-lambdaLayer x)) = single .vx n := by
    funext x; by_cases e : x = .vx <;> simp [single,e,lambdaLayer]
  rw [eq] at q
  have a := Nat.le_trans (le_total_of_mem (f:=fun x => E x * 2^(D-lambdaLayer x)) ((G D).complete .v0)) q
  change E .v0 * 2^D ≤ mass (G D) (single .vx n) at a
  rw [mass_single] at a
  rw [lambdaStd_order D hD]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) a

theorem strong_target (hD : 4 ≤ D) (B : Board (V D)) :
    piDist (G D) (conn hD) B + supportSize (G D) B ≤ piK (G D) (conn hD) (mass (G D) B) + 1 := by
  apply TargetSaving.strong_of_linear
  rw [linear hD,linear hD,Nat.one_mul]
end StdAll
