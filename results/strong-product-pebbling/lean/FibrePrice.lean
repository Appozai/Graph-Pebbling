import FibreProjection
open GraphPebbling.Core
namespace Prepub.Fibre
set_option maxHeartbeats 1800000
variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {P : Graph (V × W)} (H : Graph W) {s : V → W} {r : V}

/-- The only extra in-fibre edges required are those at the target. -/
theorem upper (hc : Connected G) (size : 2 ≤ G.order)
    (routes : Routes G P s) (hub : ∀ j, j ≠ s r → P.adj (r,j) (r,s r))
    (t : Nat) (pos : 1 ≤ t) :
    HasRootedUpper P (r,s r) t (piRooted G hc r t + G.order*(H.order-1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro C m
    by_cases b : ∃ j, j ≠ s r ∧ 2 ≤ C (r,j)
    · obtain ⟨j,ne,p⟩ := b
      let A := fun z => C z - single (r,j) 2 z
      have recast : C = addBoard A (single (r,j) 2) := by
        funext z; by_cases e : z=(r,j)
        · subst z; simp [A,addBoard,single]; omega
        simp [A,addBoard,single,e]
      have first : Reach P (single (r,j) 2) (single (r,s r) 1) :=
        reach_edge_push P (hub j ne) 1
      have rest : Delivers P A (r,s r) t := by
        by_cases z : t=0
        · exact ⟨_,.refl _,by omega⟩
        have gap := piRooted_add_two_gap G hc size r t (by omega)
        rw [recast,mass_add,mass_single] at m
        exact ih (by omega) _ (by omega)
      obtain ⟨F,u,q⟩ := rest
      rw [recast]
      exact ⟨_,reach_add P u first,by simp [addBoard,single]; omega⟩
    have cl : Clean s C r := fun j e => Nat.le_of_not_gt (fun p => b ⟨j,e,p⟩)
    have := loss H G P s C
    exact deliver H routes cl ((piRooted_spec G hc r (t+1)).1 _ (by omega))

def Dominates (H : Graph W) (j : W) := ∀ k, k ≠ j → H.adj k j

variable {H}

theorem strong_bound (hc : Connected G) (hd : Connected H) (size : 2 ≤ G.order)
    (r : V) (j : W) (hub : Dominates H j) (t : Nat) (pos : 1 ≤ t) :
    piRooted (Strong G H) (sc hc hd) (r,j) t ≤
      piRooted G hc r t + G.order*(H.order-1) := by
  apply piRooted_le_of_upper
  apply upper H (s:=fun _ => j) (r:=r) hc size _ _ t pos
  · intro x y e k
    by_cases m : k=j
    · exact .inl (.inr ⟨m,e⟩)
    exact .inr ⟨e,hub k m⟩
  intro k a; exact .inl (.inl ⟨rfl,hub k a⟩)

theorem clique_all (hc : Connected G) (hd : Connected H) (size : 2 ≤ G.order)
    (complete : ∀ j, Dominates H j) (t : Nat) (pos : 1 ≤ t) :
    piK (Strong G H) (sc hc hd) t ≤ piK G hc t + G.order*(H.order-1) := by
  apply piK_le_of_upper
  rintro ⟨v,j⟩ C m
  apply (piRooted_spec (Strong G H) (sc hc hd) (v,j) t).1
  have := strong_bound hc hd size v j (complete j) t pos
  have := piRooted_le_piK _ hc v t
  omega

theorem clique_product (hc : Connected G) (hd : Connected H) (size : 2 ≤ G.order)
    (complete : ∀ j, Dominates H j) (t : Nat) (pos : 1 ≤ t) :
    piK (Strong G H) (sc hc hd) t ≤ piK G hc t * H.order := by
  by_cases empty : H.order=0
  · apply piK_le_of_upper
    rintro ⟨v,j⟩
    have := H.complete j
    have nil : H.verts=[] := List.length_eq_zero_iff.mp empty
    simp [nil] at this
  have v : ∃ v, v ∈ G.verts := by
    unfold Graph.order at size
    cases e : G.verts with
    | nil => simp [e] at size
    | cons v vs => exact ⟨v,by simp⟩
  obtain ⟨r,_⟩ := v
  have b := piRooted_ge_n_add_2t_sub_2 G hc size r t pos
  have k := piRooted_le_piK _ hc r t
  have le : G.order ≤ piK G hc t := by omega
  have q := Nat.mul_le_mul_right (H.order-1) le
  have f := clique_all hc hd size complete t pos
  have c : piK G hc t * H.order = piK G hc t*(H.order-1)+piK G hc t := by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel (show 1 ≤ H.order by omega)]
    rw [Nat.mul_add,Nat.mul_one]
  omega

theorem class_zero (hc : Connected G) (hd : Connected H) (size : 2 ≤ G.order)
    (complete : ∀ j, Dominates H j) (zero : piK G hc 1 = G.order) :
    piK (Strong G H) (sc hc hd) 1 ≤ (Strong G H).order := by
  have h := clique_product hc hd size complete 1 (by omega)
  rw [zero] at h
  change _ ≤ (Cart G H).order
  rw [Cart_order]; exact h
end Prepub.Fibre
