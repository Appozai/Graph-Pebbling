import GateCover
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1200000
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {r x y g : V} {H : Graph W} {b : W} {p q k : Nat}

structure Partner (H : Graph W) (b : W) (q : Nat) : Prop where
  con : Connected H
  up : HasRootedUpper H b 1 q
  odd : HasRootedOddTPP H b q 2

def Fits (G : Graph V) (r : V) (p : Nat) : Prop :=
  ∀ ⦃W : Type⦄ [DecidableEq W] ⦃H : Graph W⦄ ⦃b : W⦄ ⦃q : Nat⦄, Partner H b q →
    HasRootedUpper (Cart G H) (r,b) 1 (p*q)

omit [DecidableEq V] in
theorem Fits.weaken (fit : Fits G r p) (le : p≤k) : Fits G r k := by
  intro W _ H b q h B m
  exact fit h B (Nat.le_trans (Nat.mul_le_mul_right _ le) m)

theorem fits_c2p (h : IsC2P G r) : Fits G r G.order := by
  intro W _ H b q t
  exact thm_C2P_odd2pp G.order G r (Nat.le_refl _) h H t.con b q t.up t.odd

def back (f : Fin k → V) : V ⊕ Fin k → V := Sum.elim id f
def copied (G : Graph V) (f : Fin k → V) : Graph (V ⊕ Fin k) where
  verts := G.verts.map Sum.inl ++ (List.finRange k).map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · unfold List.Nodup; rw [List.pairwise_map]
      exact G.nodup.imp (by intro x y h; simp [h])
    · unfold List.Nodup; rw [List.pairwise_map]
      exact (List.nodup_finRange k).imp (by intro x y h; simp [h])
    intro x h y t
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
    simp
  complete := by intro i; cases i <;> simp [G.complete,List.mem_finRange]
  adj := fun u v => G.adj (back f u) (back f v)
  irrefl := fun _ => G.irrefl _
  symm := fun e => G.symm e

def Twice (G : Graph V) (r x : V) : Prop :=
  ∃ g h, g≠h ∧ G.adj x g ∧ G.adj g r ∧ G.adj x h ∧ G.adj h r

theorem copies (f : Fin k → V) (gate : ∀ i, G.adj (f i) r)
    (hit : ∀ x, Away G r x → Twice G r x ∨ ∃ i, G.adj x (f i)) :
    Fits G r (G.order+k) := by
  let T := copied G f
  have h : IsC2P T (.inl r) := by
    intro i
    cases i with
    | inr i => exact .inr (.inl (gate i))
    | inl i =>
      by_cases e : i=r
      · subst i; exact .inl rfl
      by_cases t : G.adj i r
      · exact .inr (.inl t)
      right; right
      rcases hit i ⟨e,t⟩ with ⟨g,h,n,a,b,c,d⟩ | ⟨j,a⟩
      · exact ⟨.inl g,.inl h,by simp [n],a,b,c,d⟩
      exact ⟨.inl (f j),.inr j,by simp,a,gate j,a,gate j⟩
  have c : IsWeakCover T G (back f) := ⟨fun x => ⟨.inl x,rfl⟩,fun e => .inr e⟩
  have eq : T.order = G.order+k := by simp [T,copied,Graph.order]
  intro W _ H b q t
  rw [← eq]
  exact transfer c (fits_c2p h t)

theorem one_copy (gr : G.adj g r)
    (hit : ∀ x, Away G r x → Twice G r x ∨ G.adj x g) :
    Fits G r (G.order+1) :=
  copies (G:=G) (r:=r) (k:=1) (fun _ => g) (fun _ => gr) (fun x a => (hit x a).imp_right (fun h => ⟨0,h⟩))

theorem singleton (con : Connected G) (r : V)
    (one : ∀ x y, Away G r x → Away G r y → x=y) :
    Fits G r (piRooted G con r 1) := by
  have le := piRooted_ge_order G con r
  by_cases i : piRooted G con r 1 ≤ G.order
  · have m : HasRootedUpper G r 1 G.order :=
      fun B t => (piRooted_spec G con r 1).1 B (Nat.le_trans i t)
    exact (fits_c2p (single_far_class0_isC2P G con r m
      (fun x y a b c d => one x y ⟨a,b⟩ ⟨c,d⟩))).weaken le
  by_cases empty : ∃ x, Away G r x
  · obtain ⟨x,t⟩ := empty
    obtain ⟨y,l,g,e,d⟩ := boundary con t
    exact (one_copy (G:=G) (r:=r) d (fun v h => .inr ((one _ _ l h) ▸ e))).weaken (by omega)
  refine Fits.weaken (fits_c2p ?_) le
  intro v
  by_cases a : v=r
  · exact .inl a
  by_cases c : G.adj v r
  · exact .inr (.inl c)
  exact False.elim (empty ⟨v,a,c⟩)

noncomputable def selected (G : Graph V) (T : V → Prop) := by
  classical
  exact G.verts.filter (fun g => decide (T g))

omit [DecidableEq V] in
theorem mem_sel (G : Graph V) (T : V → Prop) (x : V) :
    x ∈ selected G T ↔ T x := by classical simp [selected,G.complete]

omit [DecidableEq V] in
theorem count_sel (G : Graph V) (T : V → Prop) :
    (selected G T).length = count G T := by
  classical
  unfold selected count mass
  induction G.verts with
  | nil => rfl
  | cons i L ih =>
    by_cases e : T i <;> simp [total,ih,mark,e,Nat.add_comm]

omit [DecidableEq V] in
theorem two_sel (G : Graph V) (T : V → Prop) (h : 2 ≤ count G T) :
    ∃ g j, g≠j ∧ T g ∧ T j := by
  classical
  have l := count_sel G T
  have n : (selected G T).Nodup := G.nodup.filter _
  cases k : selected G T with
  | nil => simp [k] at l; omega
  | cons g L =>
    cases L with
    | nil => simp [k] at l; omega
    | cons j L =>
      rw [k,List.nodup_cons] at n
      exact ⟨g,j,fun t => n.1 (by simp [t]),(mem_sel G T _).mp (by simp [k]),
        (mem_sel G T _).mp (by simp [k])⟩

omit [DecidableEq V] in
theorem two_gates (s : 2 ≤ A G r x y + J G r x y) : Twice G r x := by
  by_cases m : 2 ≤ A G r x y
  · obtain ⟨g,h,n,⟨a,b,_⟩,c,d,_⟩ := two_sel _ (solo G r x y) m
    exact ⟨g,h,n,b,a,d,c⟩
  by_cases l : 2 ≤ J G r x y
  · obtain ⟨g,h,n,⟨a,b,_⟩,c,d,_⟩ := two_sel _ (both G r x y) l
    exact ⟨g,h,n,b,a,d,c⟩
  obtain ⟨g,a,b,f⟩ := (positive _ (solo G r x y)).mp (show 0<A G r x y by omega)
  obtain ⟨h,c,d,i⟩ := (positive _ (both G r x y)).mp (show 0<J G r x y by omega)
  exact ⟨g,h,fun t => f (t ▸ i),b,a,d,c⟩
end Prepub.TwoFar
