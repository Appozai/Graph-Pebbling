import DiagonalLast
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

theorem allowance (g : Connected G) (h : Meet G r) (miss : Hard G H r s C) :
    ∃ (U : Board W) (d : Nat), Pool G H r s s d (sheet s (fibre C s)) ∧
      mass G (fibre C s) + 1 + mass H U ≤ piRooted G g r 1 + d ∧
      ∀ i, i ≠ s → Out G H r s C i (U i) := by
  by_cases a : ∃ i, H.adj i s ∧ ∃ x, 2 ≤ C (x,i)
  · obtain ⟨i,e,x,p⟩ := a
    obtain ⟨B,rfl⟩ := extract p
    have k := exception_case h e miss
    dsimp only at k
    refine ⟨single i 1,0,.zero _,?_,k.2⟩
    rw [mass_single]; have := piRooted_ge_order G g r; omega
  have z : mass H (fun _ => 0) = 0 := total_zero_of_all_zero fun _ _ => rfl
  have o (i) (d : i≠s) : Out G H r s C i 0 :=
    ordinary (fun e x => Nat.le_of_not_gt (fun p => a ⟨i,e,x,p⟩)) d
  by_cases p : mass G (fibre C s) < piRooted G g r 1
  · exact ⟨fun _ => 0,0,.zero _,by omega,o⟩
  have d : Solves (Strong G H) (sheet s (fibre C s)) (r,s) := by
    apply Classical.byContradiction;intro l
    have e := embed g l
    have eq : fibre (sheet s (fibre C s)) s = fibre C s := by funext v; simp [sheet,fibre]
    exact p (by rwa [eq] at e)
  have := target_cap h miss;have := piRooted_ge_order G g r
  exact ⟨fun _ => 0,1,.done rfl d,by omega,o⟩

/-- A product failure supplies a failing board on the second factor,
with the excess of the original mass above the order controlled additively. -/
theorem compress (g : Connected G) (h : Meet G r) (hard : Hard G H r s C)
    (miss : ¬ Delivers (Strong G H) C (r,s) k) :
    ∃ Y : Board W, ¬ Delivers H Y s k ∧
      mass (Strong G H) C + H.order + G.order ≤
        G.order*H.order + piRooted G g r 1 + mass H Y := by
  obtain ⟨U,d,t,b,f⟩ := allowance g h hard
  let L := mass G (fibre C s)+1
  have ex (i) : ∃ k, Pool G H r s i k (sheet i (fibre C i)) ∧
      mass G (fibre C i) + 1 + single s (G.order+d) i ≤ G.order + k + U i + single s L i := by
    by_cases e : i=s
    · subst i
      refine ⟨d,t,?_⟩
      simp only [single,↓reduceIte,L];omega
    obtain ⟨k,t,m⟩ := f i e
    exact ⟨k,t,by simp only [single,e,↓reduceIte];omega⟩
  let Y (i) := Classical.choose (ex i)
  have w (i) := Classical.choose_spec (ex i)
  refine ⟨Y,fun win => miss (track h (split_sheet (fun i => (w i).1)) win),?_⟩
  have l := total_le_total (xs:=H.verts) (fun i _ => (w i).2)
  change total H.verts (fun i => mass G (fibre C i) + 1 + single s (G.order+d) i) ≤
    total H.verts (fun i => G.order + Y i + U i + single s L i) at l
  rw [total_add,total_add,total_const,Nat.mul_one,total_add,total_add,total_add,total_const,
    ←mass_cart_eq_sum_fibres] at l
  change mass (Strong G H) C + H.order + mass H (single s (G.order+d)) ≤ H.order*G.order + mass H Y + mass H U + mass H (single s L) at l
  rw [mass_single,mass_single,Nat.mul_comm H.order] at l
  unfold L at l;omega

end Prepub.Diagonal
