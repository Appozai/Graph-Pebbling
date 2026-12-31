import TwoFarArithmetic
import FarPeak
open GraphPebbling.Core Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y g : V} {B : Board V}

structure Pair (G : Graph V) (r x y : V) : Prop where
  first : Away G r x
  second : Away G r y
  distinct : x ≠ y
  full : ∀ v, Away G r v → v=x ∨ v=y

noncomputable def edge (G : Graph V) (x y : V) : Bool := by
  classical
  exact decide (G.adj x y)

noncomputable def cap (G : Graph V) (x y g : V) (m n : Nat) : Nat := by
  classical
  exact if G.adj x g then
    if G.adj y g then together m n else thru (edge G x y) m n
  else if G.adj y g then thru (edge G x y) n m else 0

omit [DecidableEq V] in
theorem cap_sym (G : Graph V) (x y g : V) (m n : Nat) :
    cap G x y g m n = cap G y x g n m := by
  classical
  have e : edge G x y=edge G y x := by
    simp [edge,show G.adj x y ↔ G.adj y x from ⟨G.symm,G.symm⟩]
  unfold cap; rw [e]
  by_cases a : G.adj x g <;> by_cases b : G.adj y g <;> simp [a,b,together,Nat.add_comm]

omit [DecidableEq V] in
theorem Pair.swap (p : Pair G r x y) : Pair G r y x :=
  ⟨p.second,p.first,Ne.symm p.distinct,fun v a => (p.full v a).symm⟩

theorem one_send (xg : G.adj x g) (xy : x ≠ y) (B : Board V) :
    Delivers G (addBoard (single x (B x)) (single y (B y))) g
      (thru (edge G x y) (B x) (B y)) := by
  classical
  by_cases z : G.adj x y
  · simp only [thru,edge,z,decide_true,↓reduceIte]
    apply delivers_mono G _ (via (parcel (G.symm z) (B y/2)) xg (B x)
      ((B x+B y/2)/2) (by omega))
    intro i; by_cases a : i=x
    · subst i; simp [addBoard,single,xy]
    simp [addBoard,single,a]; split <;> omega
  simp [thru,edge,z]
  apply delivers_mono G _ (parcel xg (B x/2))
  intro i; by_cases a : i=x
  · subst i; simp [addBoard,single,xy]; omega
  simp [single,a]

theorem send_cap (xy : x ≠ y) (g : V) (B : Board V) :
    Delivers G (addBoard (single x (B x)) (single y (B y))) g (cap G x y g (B x) (B y)) := by
  classical
  by_cases a : G.adj x g
  · by_cases b : G.adj y g
    · simp only [cap,a,b,↓reduceIte,together]
      apply delivers_mono G _ (meet (parcel a (B x/2)) (parcel b (B y/2)))
      intro i; unfold addBoard single; split <;> split <;> omega
    simp only [cap,a,b,↓reduceIte]; exact one_send a xy B
  by_cases b : G.adj y g
  · rw [cap_sym]; simp only [cap,a,b,↓reduceIte]
    apply delivers_mono G _ (one_send b (Ne.symm xy) B)
    intro i; unfold addBoard; omega
  simp only [cap,a,b,↓reduceIte]
  exact ⟨_,.refl _,Nat.zero_le _⟩

def Safe (G : Graph V) (r x y : V) (B : Board V) :=
  B r=0 ∧ ∀ g, G.adj g r → B g+cap G x y g (B x) (B y) ≤ 1

theorem safe (p : Pair G r x y) (l : ¬Solves G B r) : Safe G r x y B := by
  refine ⟨Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun i => l ⟨_,.refl _,i⟩)),?_⟩
  intro g e
  have xg : x≠g := fun t => p.first.2 (t ▸ e)
  have yg : y≠g := fun t => p.second.2 (t ▸ e)
  apply Nat.le_of_not_gt; intro q; apply l
  apply delivers_mono G _ (via (send_cap p.distinct g B) e (B g) 1 (by omega))
  intro i
  by_cases a : i=x
  · subst i; simp [addBoard,single,xg,p.distinct]
  by_cases b : i=y
  · subst i; simp [addBoard,single,a,yg]
  by_cases d : i=g
  · subst i; simp [addBoard,single,a,b]
  simp [addBoard,single,a,b,d]

omit [DecidableEq V] in
theorem cap_move {C : Board V} {v : V} (p : Pair G r x y) (e : G.adj x v)
    (u : C x + 2 = B x) (t : C v = B v + 1) (o : ∀ i, i ≠ x → i ≠ v → C i=B i)
    (h : G.adj g r) : C g+cap G x y g (C x) (C y) ≤ B g+cap G x y g (B x) (B y) := by
  classical
  have gx : g≠x := fun i => p.first.2 (i ▸ h)
  have gy : g≠y := fun i => p.second.2 (i ▸ h)
  by_cases a : v=y
  · subst v; rw [o g gx gy]
    simp [cap,together,thru,edge,e]; split <;> split <;> omega
  rw [o _ (Ne.symm p.distinct) (Ne.symm a)]
  by_cases b : v=g
  · subst v; simp [cap,together,thru,e]; split <;> (try split) <;> omega
  rw [o _ gx (Ne.symm b)]
  simp only [cap,thru,together]; split <;> split <;> (try split) <;> omega

omit [DecidableEq V] in
theorem blocked (p : Pair G r x y) (l : Safe G r x y B) : ¬Solves G B r := by
  have inv {D : Board V} (t : Reach G B D) : Safe G r x y D := by
    induction t with
    | refl => exact l
    | @tail C D _ s ih =>
      obtain ⟨u,v,e,k,i,j,o⟩ := s
      have a : Away G r u := by
        exact ⟨fun q => by subst u; have := ih.1; omega, fun q => by have := ih.2 u q; omega⟩
      refine ⟨(o _ (Ne.symm a.1) (fun q => a.2 (q ▸ e))).trans ih.1,?_⟩
      intro g h; apply Nat.le_trans _ (ih.2 _ h)
      rcases p.full _ a with z|z
      · subst u; exact cap_move p e i j o h
      subst u; rw [cap_sym,cap_sym G x y g (C x)]
      exact cap_move p.swap e i j o h
  rintro ⟨D,t,q⟩; have := (inv t).1; omega
end Prepub.TwoFar
