import Separator
import PaperD_LambdaFamily
open GraphPebbling.Core GraphPebbling.PaperD
namespace StdAll
set_option maxHeartbeats 1200000
abbrev m (D : Nat) := 2^(D-3)
abbrev V (D : Nat) := LambdaVert D (stdWidths D) (m D) (m D)
abbrev G (D : Nat) := LambdaStd D
abbrev I (D : Nat) := Fin (m D + m D)
variable {D : Nat}

theorem wide (j : Fin (D-3)) : 2 ≤ stdWidths D j :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ j.val+1 by omega)

theorem wm (hD : 4 ≤ D) : 2 ≤ m D :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ D-3 by omega)

theorem conn (hD : 4 ≤ D) : Connected (G D) :=
  lambda_connected _ _ _ _ hD wide (Nat.le_trans (by decide) (wm hD))

theorem top (hD : 4 ≤ D) : HasRootedUpper (G D) .v0 1 (G D).order :=
  (thm_lambda_canon_class0 _ _ hD wide (stdWidths_starCond _)).1

theorem touches (j : Fin (D-3)) (t : Fin (stdWidths D j)) {x : V D}
    (e : lambdaLayer x = j.val ∨ lambdaLayer x = j.val + 2) :
    (G D).adj x (.up j t) := by
  cases x <;> simp [G,LambdaStd,LambdaCanon,LambdaTTF,lambdaAdjBool,lambdaLayer] at e ⊢ <;> omega

theorem rank_site (hD : 4 ≤ D) (i : Nat) (hi : i ≤ D-2) :
    ∃ x : V D, lambdaLayer x = i := by
  by_cases h : i=0
  · exact ⟨.v0,h.symm⟩
  by_cases hi' : i = D-2
  · exact ⟨.mid ⟨0,by have := wm hD; omega⟩,hi'.symm⟩
  let j : Fin (D-3) := ⟨i-1,by omega⟩
  exact ⟨.up j ⟨0,by have := wide j; omega⟩,by simp [lambdaLayer,j]; omega⟩

theorem internal (hD : 4 ≤ D) (bottom : HasRootedUpper (G D) .vx 1 (G D).order)
    (j : Fin (D-3)) (t : Fin (stdWidths D j)) :
    HasRootedUpper (G D) (.up j t) 1 (G D).order := by
  let l (x : V D) := decide (lambdaLayer x < j.val+1)
  let b (x : V D) := decide (j.val+1 < lambdaLayer x)
  have side (x : V D) (a : l x = false) (d : b x = false)
      (u : V D) (e : lambdaLayer u = j.val ∨ lambdaLayer u = j.val+2) : (G D).adj u x := by
    simp [l,b] at a d
    cases x with
    | up i v =>
      simp [lambdaLayer] at a d
      have eq : i=j := Fin.ext (by omega)
      subst i; exact touches j v e
    | _ => simp [lambdaLayer] at a d <;> omega
  refine Separator.transfer l b (u:=.v0) (v:=.vx)
    (by simp [l,lambdaLayer]) (by exact decide_eq_true (show j.val+1 < D by omega)) ?_
    (top hD) bottom ?_ ?_ (by simp [l,lambdaLayer]) (by simp [b,lambdaLayer]) ?_ ?_ ?_
  · intro x hx; simp [l,b] at *; omega
  · intro x y hx hy e
    have := lambdaLayer_adj_diff hD e
    simp [l] at hx hy; apply touches; omega
  · intro x y hx hy e
    have := lambdaLayer_adj_diff hD e
    simp [b] at hx hy; apply touches; omega
  · intro x y z a c d f g e
    apply (G D).symm; apply side z d f
    have := lambdaLayer_adj_diff hD e
    simp [l,b] at a c g; omega
  · intro x a c
    obtain ⟨u,he⟩ := rank_site hD j.val (by omega)
    exact ⟨u,by simp [l,he],(G D).symm (side x a c u (.inl he))⟩
  · intro x a c
    obtain ⟨u,he⟩ := rank_site hD (j.val+2) (by omega)
    exact ⟨u,by simp [b,he],(G D).symm (side x a c u (.inr he))⟩
end StdAll
