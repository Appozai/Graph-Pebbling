import PrismGroups
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1900000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {C : Board V} {x y z u v : V}

theorem Packed.odd_end (h : Packed L C) (dx : L.d x=3) (dy : L.d y=3)
    (du : L.d u=2) (dv : L.d v=2) (a : G.adj x u) (b : G.adj y v) (e : G.adj x y)
    (n : u≠v) (o : C y%2=1) : False := by
  have away : ¬Home L x v := fun j => n (j _ a du)
  have t := Tight.full h dv (.inl rfl)
  by_cases c : 2≤C x
  · refine push_four h.ban dv t (addBoard (single x 2) (single y 1)) ?_
      (via (parcel e 1) b 1 1 (by decide)) ?_ ?_
    · rw [price_add,price_single,price_single]; simp [cost3,dx,dy]
    · intro i; by_cases g : i=x
      · subst i; simp [addBoard,single,ne e,c]
      by_cases j : i=y
      · subst i; simp [addBoard,single,g]; omega
      simp [addBoard,single,g,j]
    intro i r; by_cases g : i=x
    · subst i; exact ⟨dx,.inl away⟩
    by_cases j : i=y
    · subst i; exact ⟨dy,.inr (by simp [addBoard,single,g,o])⟩
    simp [addBoard,single,g,j] at r
  have one : C x=1 := by have := Tight.nonzero h dx (by decide); omega
  obtain ⟨z,dz,f,k⟩ := h.supplier dx one
  have home := h.bridge dx a du one dz f k
  have yz : y≠z := fun r => n (home _ (r ▸ b) dv).symm
  have zv : ¬Home L z v := by
    obtain ⟨w,j,i⟩ := L.down z (by omega)
    exact fun g => n ((home w j (by omega)).symm.trans (g w j (by omega)))
  refine push_four h.ban dv t
    (addBoard (addBoard (single z 2) (single x 1)) (single y 1)) ?_
    (via (via (parcel f 1) e 1 1 (by decide)) b 1 1 (by decide)) ?_ ?_
  · rw [price_add,price_add,price_single,price_single,price_single]; simp [cost3,dz,dx,dy]
  · intro i; by_cases g : i=z
    · subst i; simp [addBoard,single,ne f,Ne.symm yz,k]
    by_cases j : i=x
    · subst i; simp [addBoard,single,g,ne e,one]
    by_cases r : i=y
    · subst i; simp [addBoard,single,g,j]; omega
    simp [addBoard,single,g,j,r]
  intro i r; by_cases g : i=z
  · subst i; exact ⟨dz,.inl zv⟩
  by_cases j : i=x
  · subst i; exact ⟨dx,.inl away⟩
  by_cases q : i=y
  · subst i; exact ⟨dy,.inr (by simp [addBoard,single,g,j,o])⟩
  simp [addBoard,single,g,j,q] at r

theorem Packed.same (h : Packed L C) (dx : L.d x=3) (dy : L.d y=3)
    (du : L.d u=2) (dv : L.d v=2) (a : G.adj x u) (b : G.adj y v) (e : G.adj x y) :
    u=v := by
  apply Classical.byContradiction; intro n
  have xo := h.odd_end dy dx dv du b a (G.symm e) (Ne.symm n)
  have yo := h.odd_end dx dy du dv a b e n
  have six (i) (d : L.d i=3) (o : C i%2=1 → False) : C i=6 := by
    have := Tight.nonzero h d (by decide)
    have s := Tight.shape h d
    simp only [Nat.lt_irrefl,or_false] at s
    have mo : C i%2 ≠ 1 := o
    rcases s with a|a|a|a|a <;> omega
  have sx := six x dx xo
  have sy := six y dy yo
  have w : price3 L (addBoard (single x 4) (single y 6)) ≤10 := by
    rw [price_add,price_single,price_single]; simp [cost3,dx,dy]
  have k := meet (parcel e 2) (show Delivers G (single y 6) y 6 from ⟨_,.refl _,by simp [single]⟩)
  obtain ⟨D,j,t⟩ := k
  obtain ⟨U,g,l⟩ := delivers_of_walkLen G (B:=D) (k:=1) (L.walks y) (by rw [dy]; omega)
  apply h.ban.ten _ _ w ⟨U,reach_trans j g,l⟩
  intro i; by_cases m : i=x
  · subst i; simp [addBoard,single,ne e,sx]
  by_cases k : i=y
  · subst i; simp [addBoard,single,m,sy]
  simp [addBoard,single,m,k]

theorem Packed.disconnect (h : Packed L C)
    (lip : ∀ x y, G.adj x y → L.d x ≤ L.d y+1)
    (conn : IsKConnected G 2) (dx : L.d x=3) : False := by
  obtain ⟨u,e,a⟩ := L.down x (by omega)
  have du : L.d u=2 := by omega
  have cl {y z} (w : WalkAvoid G [u] y z) (d : L.d y=3) (g : G.adj y u) :
      L.d z=3 := by
    induction w with
    | refl => exact d
    | @step y p z _ j b ih =>
      have s : p≠u := by
        have t : p∉[u] := by cases b with | refl a => exact a | step a _ _ => exact a
        simpa using t
      have k := lip y p j
      have i : L.d p ≠ 2 := fun b => s (h.home d g du p j b)
      have dp : L.d p=3 := by have := L.bound p; omega
      obtain ⟨v,t,q⟩ := L.down p (by omega)
      have m := h.same d dp du (by omega : L.d v=2) g t j
      subst v; exact ih dp t
  have ru : r≠u := fun i => by subst u; have := L.zero; omega
  have k := cl (conn.2 [u] (by simp) x r (by simp [ne e]) (by simp [ru])) dx e
  have := L.zero; omega

#print axioms Packed.disconnect
end Prepub.Prism
