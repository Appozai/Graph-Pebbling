import PrismFull
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1900000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {C : Board V} {x y z u v : V}

def Packed (L : Levels G r) (C : Board V) := Tight L C (fun _ => 0)

theorem Packed.supplier (h : Packed L C) (dx : L.d x=3) (c : C x=1) :
    ∃ z, L.d z=3 ∧ G.adj z x ∧ C z=7 := by
  apply Classical.byContradiction; intro no
  apply Tight.extra h x (by omega) (by simp [c])
  intro w a b; exact ⟨by omega,fun p => no ⟨w,a,b,p⟩⟩

theorem Packed.direct (h : Packed L C) (dx : L.d x=3) (c : 2≤C x)
    (e : G.adj x u) (du : L.d u=2) : Home L x u := by
  apply Classical.byContradiction; intro no
  refine push_four h.ban du (Tight.full h du (.inl rfl)) (single x 2)
    (by rw [price_single]; simp [cost3,dx]) (parcel e 1) ?_ ?_
  · intro i; by_cases a : i=x <;> simp [single,a,c]
  intro i a
  by_cases b : i=x
  · subst i; exact ⟨dx,.inl no⟩
  simp [single,b] at a

theorem Packed.bridge (h : Packed L C) (dx : L.d x=3) (e : G.adj x u)
    (du : L.d u=2) (o : C x=1) (dz : L.d z=3) (a : G.adj z x) (b : C z=7) :
    Home L z u := by
  apply Classical.byContradiction; intro src
  refine push_four h.ban du (Tight.full h du (.inl rfl))
    (addBoard (single z 2) (single x 1)) ?_ (via (parcel a 1) e 1 1 (by decide)) ?_ ?_
  · rw [price_add,price_single,price_single]; simp [cost3,dz,dx]
  · intro i; by_cases d : i=z
    · subst i; simp [addBoard,single,ne a,b]
    by_cases q : i=x
    · subst i; simp [addBoard,single,d,o]
    simp [addBoard,single,d,q]
  intro i r; by_cases d : i=z
  · subst i; exact ⟨dz,.inl src⟩
  by_cases q : i=x
  · subst i; exact ⟨dx,.inr (by simp [addBoard,single,d,o])⟩
  simp [addBoard,single,d,q] at r

theorem Packed.home (h : Packed L C) (dx : L.d x=3)
    (e : G.adj x u) (du : L.d u=2) : Home L x u := by
  by_cases i : 2≤C x
  · exact h.direct dx i e du
  have o : C x=1 := by have := Tight.nonzero h dx (by decide); omega
  obtain ⟨z,dz,a,b⟩ := h.supplier dx o
  have t := h.bridge dx e du o dz a b
  obtain ⟨w,k,l⟩ := L.down z (by omega)
  intro y g d
  exact (h.bridge dx g d o dz a b w k (by omega)).symm.trans (t w k (by omega))
end Prepub.Prism
