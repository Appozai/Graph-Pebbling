import FarPeak
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.Far
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}
  {x y z t g : V}

structure Chain (G : Graph V) (r x y z t : V) : Prop where
  a : G.adj x y
  b : G.adj y z
  e : G.adj z t
  out : Exit G r t
  deepX : Away G r x
  sep : x≠z ∧ x≠t ∧ y≠t
  verts : ∀ v, v ∈ far G r ↔ v=x ∨ v=y ∨ v=z ∨ v=t
  last : ∀ v, Away G r v → Exit G r v → v=t
  farT : ¬G.adj x t ∧ ∀ i, G.adj x i → ¬G.adj i t

theorem chain_exists (d : Minimal G c r B) (h : (far G r).length ≤ 4)
    (p : 6 ≤ B x) (mx : ∀ v, B v/2 ≤ B x/2) :
    ∃ y z t, Chain G r x y z t := by
  let T := fun v => v=x ∨ G.adj x v ∨ ∃ w, G.adj x w ∧ G.adj w v
  have ax := deep d (x:=x) (by omega)
  have all (v) (j : T v) : Away G r v ∧ ¬Exit G r v := by
    rcases j with i|i|⟨w,i,k⟩
    · subst v; exact ax
    · exact ⟨next_far ax.1 i ax.2,no_exit d h p _ i⟩
    exact ⟨next_far (next_far ax.1 i ax.2) k (no_exit d h p _ i),no_short d h p mx i k⟩
  obtain ⟨z,t,az,nt,zt⟩ := cross c (x:=x) (r:=r) T (.inl rfl) (fun i => (all _ i).1.1 rfl)
  have at' := next_far (all _ az).1 zt (all _ az).2
  have xz : x≠z := fun j => nt (.inr (.inl (j ▸ zt)))
  have xt : x≠t := fun j => nt (.inl j.symm)
  obtain ⟨y,a,b⟩ := (az.resolve_left (Ne.symm xz)).resolve_left (fun f => nt (.inr (.inr ⟨_,f,zt⟩)))
  have yt : y≠t := fun i => nt (.inr (.inl (i ▸ a)))
  have ay := (all y (.inr (.inl a))).1
  have full := four_list (nodup G r) h ((mem _).2 ax.1) ((mem _).2 ay)
    ((mem _).2 (all _ az).1) ((mem _).2 at') (ne a) xz xt (ne b) yt (ne zt)
  have last (v : V) (i : Away G r v) (j : Exit G r v) : v=t := by
    rcases (full v).mp ((mem _).2 i) with w|w|w|w
    · subst v; exact False.elim (ax.2 j)
    · subst v; exact False.elim (no_exit d h p _ a j)
    · subst v; exact False.elim ((all _ az).2 j)
    exact w
  obtain ⟨v,av,o⟩ := boundary c ax.1
  exact ⟨y,z,t,a,b,zt,last v av o ▸ o,ax.1,⟨xz,xt,yt⟩,full,last,
    ⟨fun e => nt (.inr (.inl e)),fun u i j => nt (.inr (.inr ⟨u,i,j⟩))⟩⟩

theorem thirtytwo (d : Minimal G c r B) (K : Chain G r x y z t)
    (L : Board V) (j : Nat) (charge : mass G (gates G r B) ≤ mass G L+j)
    (only : ∀ v, ¬G.adj v r → L v=0) (one : ∀ v, L v ≤ 1)
    (slow : ¬Fast G r L t) : 33 ≤ P G B+S G r B+j := by
  classical
  let W := fun v => if v=x then 1 else if G.adj x v then 2 else if v=t then 8 else 4
  apply stack d K.deepX L 32 16 j rfl (by decide) charge only one W
  · simp [W]
  · intro u v _ _ e
    by_cases a : u=x
    · subst u; simp [W,e]; split <;> omega
    by_cases b : G.adj x u
    · have h : v ≠ t := fun l => K.farT.2 _ b (l ▸ e)
      simp [W,a,b,h]; split <;> (try split) <;> omega
    simp [W,a,b]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  intro v g a e f
  have q := K.last v a ⟨_,e,f⟩
  subst v
  have l : L g ≠ 1 := fun i => slow ⟨_,e,f,i⟩
  simp [W,Ne.symm K.sep.2.1,K.farT.1,l]

theorem chain_sum (K : Chain G r x y z t) (f : Board V) :
    total (far G r) f=f x+(f y+(f z+f t)) := by
  have a : [x,y,z,t].Nodup := by
    simp [ne K.a,ne K.b,ne K.e,K.sep.1,K.sep.2.1,K.sep.2.2]
  have h := total_nodup_perm_eq _ _ (nodup G r) a (fun v => by simp [K.verts]) f
  simpa using h

def delivered (B : Board V) (x y z t : V) := B t+(B z+(B y+B x/2)/2)/2

theorem count_chain (d : Minimal G c r B) (K : Chain G r x y z t) (k : Nat)
    (l : 4*k+1 ≤ P G B+S G r B) : k ≤ delivered B x y z t := by
  rw [pairs_far d] at l; unfold S at l
  rw [chain_sum K,chain_sum K] at l
  have := odd d x; have := odd d y; have := odd d z; have := odd d t
  unfold pairs occ at l; unfold delivered
  split at l <;> split at l <;> split at l <;> split at l <;> omega

def stock (B : Board V) (x y z t : V) :=
  addBoard (addBoard (addBoard (single x (2*(B x/2))) (single y (B y)))
    (single z (B z))) (single t (B t))

theorem make (K : Chain G r x y z t) (B : Board V) :
    Delivers G (stock B x y z t) t (delivered B x y z t) := by
  have q := via (parcel K.a (B x/2)) K.b (B y) ((B y+B x/2)/2) (by omega)
  have h := via q K.e (B z) ((B z+(B y+B x/2)/2)/2) (by omega)
  unfold delivered
  rw [Nat.add_comm (B t)]
  exact meet h ⟨_,.refl _,by simp [single]⟩

theorem sub_stock (K : Chain G r x y z t) (B : Board V) : leBoard (stock B x y z t) B := by
  intro i
  by_cases a : i=x
  · subst i; simp [stock,single,addBoard,ne K.a,K.sep.1,K.sep.2.1]; omega
  by_cases b : i=y
  · subst i; simp [stock,single,addBoard,a,ne K.b,K.sep.2.2]
  by_cases c : i=z
  · subst i; simp [stock,single,addBoard,a,b,ne K.e]
  by_cases d : i=t
  · subst i; simp [stock,single,addBoard,a,b,c]
  simp [stock,single,addBoard,a,b,c,d]

theorem off_stock (K : Chain G r x y z t) (B : Board V) (eg : G.adj g r) :
    stock B x y z t g=0 := by
  have n : ¬(g=x ∨ g=y ∨ g=z ∨ g=t) := fun l => away_gate eg ((mem g).1 ((K.verts g).mpr l))
  simp at n
  simp [stock,single,addBoard,n.1,n.2.1,n.2.2.1,n.2.2.2]
end Prepub.Far
