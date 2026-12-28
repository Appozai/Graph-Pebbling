import StackRoot
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.Stack
open scoped Classical
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x : V} {k t m : Nat}

def removed (c : Cut G) := G.verts.filter (mid G c)

theorem in_removed (c : Cut G) (x : V) :
    x ∈ removed c ↔ c.b x=true ∧ c.a x=false := by
  simp [removed,mid,G.complete]

theorem partition (c : Cut G) : mass G (outer c)+(removed c).length=G.order := by
  unfold mass removed Graph.order outer
  induction G.verts with
  | nil => rfl
  | cons u us ih =>
    cases e : mid G c u <;> simp [e] <;> omega

theorem stops (c : Cut G) (a : c.a x=true) (b : c.b r=false) :
    ¬WalkAvoid G (removed c) x r := by
  intro w
  induction w with
  | @refl i _ =>
    have := c.closed i i a (.inl rfl);simp [b] at this
  | @step i j z _ e t ih =>
    have h := c.closed i j a (.inr e)
    have f : j ∉ removed c := by cases t <;> assumption
    have jleft : c.a j=true := by
      cases p : c.a j
      · exact False.elim (f ((in_removed c j).mpr ⟨h,p⟩))
      rfl
    exact ih jleft b

theorem lower_cut (conn : IsKConnected G k) (c : Cut G) (u : splits c r) :
    k ≤ (removed c).length := by
  obtain ⟨⟨x,a⟩,b⟩ := u
  apply Nat.le_of_not_gt;intro l
  apply stops c a b
  apply conn.2 (removed c) l
  · simp [in_removed,a]
  simp [in_removed,b]

noncomputable def from_list (G : Graph V) (S : List V) (x : V) : Cut G where
  a i := decide (WalkAvoid G S x i)
  b i := decide (WalkAvoid G S x i ∨ i ∈ S)
  closed := by
    intro i j u p
    have w : WalkAvoid G S x i := of_decide_eq_true u
    apply decide_eq_true
    by_cases q : j ∈ S
    · exact .inr q
    left;rcases p with rfl|p
    · exact w
    exact walkAvoid_symm (.step q (G.symm p) (walkAvoid_symm w))

theorem list_barrier {S : List V} (a : x ∉ S) (b : r ∉ S) (u : ¬WalkAvoid G S x r) :
    ∃ c : Cut G, splits c r ∧ (removed c).length ≤ S.length := by
  let c := from_list G S x
  have l : (removed c).Nodup := G.nodup.filter _
  refine ⟨c,⟨⟨x,decide_eq_true (.refl a)⟩,?_⟩,l.length_le_of_subset ?_⟩
  · simp [c,from_list,u,b]
  intro i p;obtain ⟨h,k⟩ := (in_removed c i).mp p
  simp only [c,from_list,decide_eq_true_eq,decide_eq_false_iff_not] at h k
  exact h.resolve_left k

def Gap (G : Graph V) := ∃ x y, x ≠ y ∧ ¬G.adj x y

theorem narrow_cut (gap : Gap G) :
    ∃ c : Cut G, ∃ r, splits c r ∧ 2 ≤ mass G (outer c) := by
  obtain ⟨x,y,n,e⟩ := gap
  let c : Cut G := {
    a := fun i => decide (i=x)
    b := fun i => decide (i≠y)
    closed := by
      intro i j a p;have l : i=x := of_decide_eq_true a
      subst i;apply decide_eq_true;rintro rfl
      rcases p with p|p
      · exact n p
      exact e p
  }
  have a : c.a x=true := by simp [c]
  have b : c.b y=false := by simp [c]
  have l : leBoard (addBoard (single x 1) (single y 1)) (outer c) := by
    intro i;by_cases q : i=x
    · subst i;simp [outer,addBoard,single,n,mid,a]
    by_cases o : i=y
    · subst i;simp [outer,addBoard,single,q,mid,b]
    simp [addBoard,single,q,o]
  have := mass_mono G l;rw [mass_add,mass_single,mass_single] at this
  exact ⟨c,y,⟨⟨x,a⟩,b⟩,this⟩

theorem connected_iff (gap : Gap G) (k : Nat) :
    IsKConnected G k ↔ ∀ c : Cut G, ∀ r, splits c r → k ≤ (removed c).length := by
  refine ⟨fun h c _ u => lower_cut h c u,?_⟩
  intro h;constructor
  · obtain ⟨c,r,u,p⟩ := narrow_cut gap
    have := partition c;have := h c r u;omega
  intro S l x r a b
  apply Classical.byContradiction;intro no
  obtain ⟨c,t,p⟩ := list_barrier a b no
  have := h c r t;omega

theorem complete_no_cut (full : ¬Gap G) (c : Cut G) (r : V) : ¬splits c r := by
  rintro ⟨⟨x,a⟩,b⟩
  have t : x=r ∨ G.adj x r := by
    by_cases q : x=r
    · exact .inl q
    exact .inr (Classical.byContradiction (fun e => full ⟨x,r,q,e⟩))
  have := c.closed _ _ a t;simp [b] at this
end Prepub.Stack
