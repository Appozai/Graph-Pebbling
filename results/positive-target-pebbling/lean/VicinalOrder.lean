import CloneConsequences
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

/-- The vicinal preorder, with the smaller neighborhood first. -/
def Below (G : Graph V) (x y : V) := ∀ u, G.adj u x → Near G u y

def Chain (G : Graph V) (D : Board V) :=
  ∀ x y, 0 < D x → 0 < D y → Below G x y ∨ Below G y x

theorem trans (a : Below G x y) (b : Below G y z) : Below G x z := by
  intro u e
  rcases a u e with rfl|f
  · rcases b x (G.symm e) with rfl|g
    · exact .inr e
    rcases a z (G.symm g) with rfl|l
    · exact .inl rfl
    exact .inr (G.symm l)
  exact b u f

theorem bottom (chain : Chain G D) (pos : 0 < mass G D) :
    ∃ x, 0 < D x ∧ ∀ y, 0 < D y → Below G x y := by
  have helper (l : List V) (a : V) (p : 0 < D a) :
      ∃ x, 0 < D x ∧ Below G x a ∧ ∀ y ∈ l, 0 < D y → Below G x y := by
    induction l generalizing a with
    | nil => exact ⟨a,p,fun _ e => .inr e,by simp⟩
    | cons i l ih =>
      obtain ⟨x,s,h,r⟩ := ih a p
      by_cases q : 0 < D i ∧ ¬ Below G x i
      · have f := (chain x i s q.1).resolve_left q.2
        refine ⟨i,q.1,trans f h,?_⟩
        intro y m u
        rcases List.mem_cons.mp m with rfl|mem
        · exact fun _ e => .inr e
        exact trans f (r y mem u)
      refine ⟨x,s,h,?_⟩
      intro y m u
      rcases List.mem_cons.mp m with rfl|mem
      · exact Classical.byContradiction fun n => q ⟨u,n⟩
      exact r y mem u
  obtain ⟨y,a⟩ := positive_site pos
  obtain ⟨x,p,_,r⟩ := helper G.verts y a
  exact ⟨x,p,fun i => r i (G.complete i)⟩

variable [DecidableEq V]

theorem redirect (b : Below G x y) (empty : C x = 0) (w : Solves G C x) :
    Solves G C y := by
  apply Classical.byContradiction; intro no
  have inv (B : Board V) (r : Reach G C B) : B x = 0 := by
    induction r with
    | refl => exact empty
    | @tail U W prev step ih =>
      obtain ⟨u,v,e,p,q,_,o⟩ := step
      by_cases a : v=x
      · subst v
        have hit := solves_mono G (B:=U) (by
          intro i; by_cases d:i=u <;> simp [single,d,p])
          (delivers_iff_coversDist_single.mpr (one_pair (b _ e)))
        obtain ⟨F,r,k⟩ := hit
        exact False.elim (no ⟨_,reach_trans prev r,k⟩)
      have ne : x ≠ u := by rintro rfl; omega
      exact (o _ ne (Ne.symm a)).trans ih
  obtain ⟨B,p,r⟩ := w
  have := inv B p; omega

end Prepub.Vicinal
