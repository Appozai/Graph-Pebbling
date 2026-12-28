import Separator
import PaperD_LambdaFamily
open GraphPebbling.Core GraphPebbling.PaperD
namespace WideAll
set_option maxHeartbeats 1200000
abbrev m (D : Nat) := 2^(D-3)
structure Profile (D : Nat) where
  width : Fin (D-3) → Nat
  wide : ∀ j, 2 ≤ width j
  star : StarWidthCond D width
abbrev V {D : Nat} (spec : Profile D) := LambdaVert D spec.width (m D) (m D)
abbrev G {D : Nat} (spec : Profile D) := LambdaCanon D spec.width
abbrev I (D : Nat) := Fin (m D + m D)
variable {D : Nat} {spec : Profile D}

theorem wm (hD : 4 ≤ D) : 2 ≤ m D :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ D-3 by omega)

theorem conn (spec : Profile D) (hD : 4 ≤ D) : Connected (G spec) :=
  lambda_connected _ _ _ _ hD spec.wide (Nat.le_trans (by decide) (wm hD))

theorem top (hD : 4 ≤ D) : HasRootedUpper (G spec) .v0 1 (G spec).order :=
  (thm_lambda_canon_class0 _ _ hD spec.wide spec.star).1

theorem touches (j : Fin (D-3)) (t : Fin (spec.width j)) {x : V spec}
    (e : lambdaLayer x = j.val ∨ lambdaLayer x = j.val + 2) :
    (G spec).adj x (.up j t) := by
  cases x <;> simp [G,LambdaCanon,LambdaTTF,lambdaAdjBool,lambdaLayer] at e ⊢ <;> omega

theorem rank_site (hD : 4 ≤ D) (i : Nat) (hi : i ≤ D-2) :
    ∃ x : V spec, lambdaLayer x = i := by
  by_cases h : i=0
  · exact ⟨.v0,h.symm⟩
  by_cases hi' : i = D-2
  · exact ⟨.mid ⟨0,by have := wm hD; omega⟩,hi'.symm⟩
  let j : Fin (D-3) := ⟨i-1,by omega⟩
  exact ⟨.up j ⟨0,by have := spec.wide j; omega⟩,by simp [lambdaLayer,j]; omega⟩

theorem internal (hD : 4 ≤ D) (bottom : HasRootedUpper (G spec) .vx 1 (G spec).order)
    (j : Fin (D-3)) (t : Fin (spec.width j)) :
    HasRootedUpper (G spec) (.up j t) 1 (G spec).order := by
  let l (x : V spec) := decide (lambdaLayer x < j.val+1)
  let b (x : V spec) := decide (j.val+1 < lambdaLayer x)
  have side (x : V spec) (a : l x = false) (d : b x = false)
      (u : V spec) (e : lambdaLayer u = j.val ∨ lambdaLayer u = j.val+2) : (G spec).adj u x := by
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
    apply (G spec).symm; apply side z d f
    have := lambdaLayer_adj_diff hD e
    simp [l,b] at a c g; omega
  · intro x a c
    obtain ⟨u,he⟩ := rank_site (spec:=spec) hD j.val (by omega)
    exact ⟨u,by simp [l,he],(G spec).symm (side x a c u (.inl he))⟩
  · intro x a c
    obtain ⟨u,he⟩ := rank_site (spec:=spec) hD (j.val+2) (by omega)
    exact ⟨u,by simp [b,he],(G spec).symm (side x a c u (.inr he))⟩
end WideAll
