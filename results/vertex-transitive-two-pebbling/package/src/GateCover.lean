import PaperE_PositiveProducts
import TwoFarPrice
import FourFar
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1600000
variable {U V W : Type} [DecidableEq U] [DecidableEq V] [DecidableEq W]
    {T : Graph U} {F : Graph V} {H : Graph W} {a : U} {r u : V} {b : W} {p q : Nat}

theorem peel (odd : HasRootedOddTPP H b q 2) (e : F.adj u r)
    (hr : r ∉ [u]) (small : HasRootedUpper (Cart (delVerts F [u]) H)
      (⟨r,hr⟩,b) 1 (p*q)) :
    HasRootedUpper (Cart F H) (r,b) 1 ((p+1)*q) := by
  intro C h
  by_cases high : q+1 ≤ ceilHalfMass H (rowFibre C u)
  · exact neighbor_odd2pp_win F H b q odd e C high
  obtain ⟨D,steps,_,eq,off⟩ := reach_push_fibre_sub F H e C (halfBoard (rowFibre C u))
    (fun w => by unfold halfBoard rowFibre; omega)
  let K := delVerts F [u]
  let R (B : Board (V × W)) : Board ({v : V // v ∉ [u]} × W) := fun z => B (z.1.val,z.2)
  have gain : mass (Cart K H) (R D) = mass (Cart K H) (R C) + pairSum H (rowFibre C u) := by
    rw [mass_cart_eq_sum_rows, mass_cart_eq_sum_rows]
    have i : total K.verts (fun v => mass H (rowFibre (R D) v)) =
        total K.verts (fun v => mass H (rowFibre (R C) v) +
          if v = ⟨r,hr⟩ then pairSum H (rowFibre C u) else 0) := by
      apply total_congr
      intro v _
      have j : v.val ≠ u := fun t => v.property (by simp [t])
      by_cases t : v = (⟨r,hr⟩ : {v : V // v ∉ [u]})
      · subst v; simp only [↓reduceIte]
        have k : rowFibre (R D) ⟨r,hr⟩ =
            addBoard (rowFibre C r) (halfBoard (rowFibre C u)) := funext eq
        rw [k, mass_add, mass_halfBoard]; rfl
      simp only [t,↓reduceIte,Nat.add_zero]
      congr 1; funext w
      exact off v.val w j (fun l => t (Subtype.ext l))
    rw [i,total_add,total_ite_eq K.nodup (K.complete ⟨r,hr⟩)]
  have part := mass_cart_delVerts F H [u] (by simp) C
  simp only [total_cons,total_nil,Nat.add_zero] at part
  have := mass_eq_two_pairSum_add_odd H (rowFibre C u)
  have := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C u)
  rw [Nat.add_mul,Nat.one_mul] at h
  have enough : p*q ≤ mass (Cart K H) (R D) := by
    change mass (Cart F H) C = mass (Cart K H) (R C) + _ at part
    omega
  obtain ⟨E,l,t⟩ := delivers_lift_delVerts F H [u] r hr b 1 D (small _ enough)
  exact ⟨E,reach_trans steps l,t⟩

theorem transfer {f : U → V} (cov : IsWeakCover T F f)
    (up : HasRootedUpper (Cart T H) (a,b) 1 p) :
    HasRootedUpper (Cart F H) (f a,b) 1 p :=
  thm_weakCover_rooted_upper (cov.cart (show IsWeakCover H H id from
    ⟨fun i => ⟨i,rfl⟩,fun e => .inr e⟩)) up

/-- The template can omit any number of gates. The price allowance k also
    pays for collisions in its image, using only a lower bound on image size. -/
theorem extend {k : Nat} (odd : HasRootedOddTPP H b q 2)
    (up : HasRootedUpper (Cart T H) (a,b) 1 (p*q)) (f : U → V)
    (hom : ∀ {x y}, T.adj x y → F.adj (f x) (f y))
    (cover : ∀ v, (∀ i, f i ≠ v) → F.adj v (f a))
    (size : ∀ L : List V, (∀ i, f i ∈ L) → p ≤ L.length + k) :
    HasRootedUpper (Cart F H) (f a,b) 1 ((F.order+k)*q) := by
  classical
  induction hn : F.order using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases onto : ∀ v, ∃ i, f i=v
    · have c : IsWeakCover T F f := ⟨onto,fun h => .inr (hom h)⟩
      intro C m
      exact transfer c up C (Nat.le_trans (Nat.mul_le_mul_right q
        (size F.verts (fun i => F.complete _))) (by rw [← hn] at m <;> exact m))
    obtain ⟨u,hu⟩ := Classical.not_forall.mp onto
    have miss (i) : f i ≠ u := fun t => hu ⟨i,t⟩
    have avoid (i) : f i ∉ [u] := by simp [miss i]
    let K := delVerts F [u]
    let g : U → {v : V // v ∉ [u]} := fun i => ⟨f i,avoid i⟩
    have eq : K.order + 1 = F.order := delVerts_order F [u] (by simp)
    have sub : ∀ v, (∀ i, g i ≠ v) → K.adj v (g a) :=
      fun v l => cover v.val (fun i t => l i (Subtype.ext t))
    have low : ∀ L : List {v : V // v ∉ [u]}, (∀ i, g i ∈ L) → p ≤ L.length+k := by
      intro L m
      simpa using size (L.map Subtype.val) (fun i => List.mem_map.mpr ⟨g i,m i,rfl⟩)
    have w := ih K.order (by omega) g (fun h => hom h) sub low rfl
    have t := peel odd (cover u miss) (avoid a) w
    rw [show n+k=K.order+k+1 by omega]
    exact t
end Prepub.TwoFar
