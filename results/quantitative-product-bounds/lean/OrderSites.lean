import OrderPlay
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {S T : List V}
def Mid (G : Graph V) (r x : V) :=
  x ≠ r ∧ ¬G.adj x r ∧ ∃ y, G.adj x y ∧ G.adj y r
def Far (G : Graph V) (r x : V) :=
  x ≠ r ∧ ¬G.adj x r ∧ ¬∃ y, G.adj x y ∧ G.adj y r

omit [DecidableEq V] in
theorem far_parent (d : Short G) (f : Far G r x) : ∃ y, G.adj x y ∧ Mid G r y := by
  obtain ⟨i,k,u⟩ := d x r
  cases u with
  | refl => exact (f.1 rfl).elim
  | @step _ y _ n a b =>
    have e : y ≠ r := by intro hy; exact f.2.1 (hy ▸ a)
    have z : ¬G.adj y r := fun l => f.2.2 ⟨y,a,l⟩
    refine ⟨y,a,e,z,?_⟩
    cases b with
    | refl => exact (e rfl).elim
    | @step _ g _ m b c =>
      cases c with
      | refl => exact (z b).elim
      | step v w =>
        cases w with
        | step => omega
        | refl => exact ⟨g,b,v⟩

theorem cheap_gate (q : Quiet G r C) (e : G.adj x r) : C x ≤ 1 := by
  apply Nat.le_of_not_lt; intro n
  exact q.ban ((at_pile (G := G) (x := x) (k := 2) (n := 8) n (by decide)).send e (by decide))

theorem cheap_root (q : Quiet G r C) : C r = 0 := by
  apply Nat.eq_zero_of_not_pos; intro n
  exact q.ban (at_pile n (by decide))

structure Proper (s : Star G r C) : Prop where
  mid : Mid G r s.mid
  kids : ∀ i ∈ s.kids, Far G r i

namespace Star
variable (s : Star G r C)
def sites := if 2 ≤ s.units then s.gate::s.nodes else s.nodes

omit [DecidableEq V] in
theorem no_gate_node (h : Proper s) (e : G.adj x r) : x ∉ s.nodes := by
  intro m; rcases List.mem_cons.mp m with a|a
  · subst x; exact h.mid.2.1 e
  exact (h.kids _ a).2.1 e

omit [DecidableEq V] in
theorem site_nd (h : Proper s) : s.sites.Nodup := by
  unfold sites; split
  · exact List.nodup_cons.mpr ⟨s.no_gate_node h s.out,s.distinct⟩
  exact s.distinct

omit [DecidableEq V] in
theorem site_mem : x ∈ s.sites ↔ x ∈ s.nodes ∨ 2 ≤ s.units ∧ x = s.gate := by
  unfold sites; split
  · next j => simp [j,or_comm]
  · next j => simp [j]

theorem stock_eq (h : Proper s) (q : Quiet G r C) : clip s.sites C = s.stock := by
  unfold sites stock; split
  · next j =>
    have u := s.no_gate_node h s.out
    rw [clip_cons C u,s.gate_empty q j u]
    funext i; simp [addBoard,single]
  rfl

omit [DecidableEq V] in
theorem site_size : s.sites.length = s.shape.size := by
  change s.sites.length = 1+s.kids.length+(if 2 ≤ s.units then 1 else 0)
  unfold sites nodes; split <;> simp <;> omega
end Star

/-- Free sites. A paired far vertex still has a free parent. The gate of
any feasible active star is also free. -/
structure Free (G : Graph V) (r : V) (C : Board V) (S : List V) : Prop where
  nd : S.Nodup
  away : r ∉ S
  parent : ∀ i ∈ S, Far G r i → 2 ≤ C i → ∃ x ∈ S, G.adj i x ∧ Mid G r x
  gates : ∀ t : Star G r C, Proper t → t.nodes ⊆ S → 2 ≤ t.units → t.gate ∈ S

theorem full_free (d : Short G) (C : Board V) (r : V) : Free G r C (G.verts.erase r) := by
  have mem (x : V) : x ∈ G.verts.erase r ↔ x ≠ r := by
    simp [List.Nodup.mem_erase_iff G.nodup,G.complete]
  refine ⟨G.nodup.erase _,by simp [mem],?_,?_⟩
  · intro i _ f _
    obtain ⟨x,a,b⟩ := far_parent d f
    exact ⟨x,(mem x).mpr b.1,a,b⟩
  intro t _ _ _
  exact (mem _).mpr (fun e => G.irrefl r (by have h := t.out; rw [e] at h; exact h))

def omitSites (S T : List V) := S.filter (fun i => decide (i ∉ T))
@[simp] theorem omit_iff : x ∈ omitSites S T ↔ x ∈ S ∧ x ∉ T := by simp [omitSites]
theorem reduced (m : x ∈ S) (u : x ∈ T) : (omitSites S T).length < S.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x,m,by simp [u]⟩

/-- Parent availability is maintained by taking every adjacent paired
leaf that is still free. This avoids selecting a global BFS tree. -/
structure FullStar (G : Graph V) (r : V) (C : Board V) (S : List V) extends Star G r C where
  reg : Proper toStar
  sub : toStar.nodes ⊆ S
  allKids : ∀ i ∈ S, Far G r i → 2 ≤ C i → G.adj i mid → i ∈ kids

theorem full_at (q : Quiet G r C) (f : Free G r C S) (u : x ∈ S) (m : Mid G r x) :
    Nonempty (FullStar G r C S) := by
  obtain ⟨g,a,b⟩ := m.2.2
  let L := S.filter fun i => decide (Far G r i ∧ 2 ≤ C i ∧ G.adj i x)
  have iffL (i : V) : i ∈ L ↔ i ∈ S ∧ Far G r i ∧ 2 ≤ C i ∧ G.adj i x := by simp [L]
  have ed : ∀ i ∈ L, G.adj i x := fun i j => ((iffL i).mp j).2.2.2
  have d : (x::L).Nodup :=
    List.nodup_cons.mpr ⟨fun i => G.irrefl _ (ed x i),f.nd.filter _⟩
  let s : Star G r C := ⟨x,g,L,d,ed,fun i j => ((iffL i).mp j).2.2.1,
    a,b,quiet_cap q d ed a b⟩
  refine ⟨s,⟨m,fun i j => ((iffL i).mp j).2.1⟩,?_,?_⟩
  · intro i k; rcases List.mem_cons.mp k with e|e
    · exact e.symm ▸ u
    exact ((iffL i).mp e).1
  exact fun i j h k e => (iffL i).mpr ⟨j,h,k,e⟩

namespace FullStar
variable (s : FullStar G r C S)

omit [DecidableEq V] in
theorem inside (f : Free G r C S) : s.sites ⊆ S := by
  intro i j; rcases s.site_mem.mp j with u|⟨a,e⟩
  · exact s.sub u
  subst i; exact f.gates s.toStar s.reg s.sub a

theorem shrink : (omitSites S s.sites).length < S.length :=
  reduced (s.sub (.head _)) (s.site_mem.mpr (.inl (.head _)))

theorem free_after (q : Quiet G r C) (f : Free G r C S) :
    Free G r C (omitSites S s.sites) := by
  refine ⟨f.nd.filter _,fun a => f.away (omit_iff.mp a).1,?_,?_⟩
  · intro i n h k
    obtain ⟨j,sep⟩ := omit_iff.mp n
    obtain ⟨x,m,e,u⟩ := f.parent i j h k
    refine ⟨x,omit_iff.mpr ⟨m,?_⟩,e,u⟩
    intro p
    rcases s.site_mem.mp p with l|⟨_,l⟩
    · rcases List.mem_cons.mp l with z|z
      · subst x
        exact sep (s.site_mem.mpr (.inl (.tail _ (s.allKids i j h k e))))
      exact (s.reg.kids x z).2.2 u.2.2
    subst x; exact u.2.1 s.out
  intro t h sub k
  refine omit_iff.mpr ⟨f.gates t h (fun _ i => (omit_iff.mp (sub i)).1) k,?_⟩
  intro n
  rcases s.site_mem.mp n with z|⟨a,e⟩
  · exact s.no_gate_node s.reg t.out z
  have sep : ∀ i ∈ s.nodes, i ∉ t.nodes :=
    fun i j m => (omit_iff.mp (sub m)).2 (s.site_mem.mpr (.inl j))
  exact s.no_gate t q a k sep (e ▸ t.down)
end FullStar

theorem Free.decrease (f : Free G r C S) (q : Quiet G r C) (le : leBoard B C) :
    Free G r B S := by
  refine ⟨f.nd,f.away,fun i j h k => f.parent i j h (Nat.le_trans k (le i)),?_⟩
  intro t h sub k
  let a : Star G r C := ⟨t.mid,t.gate,t.kids,t.distinct,t.edges,
    fun i j => Nat.le_trans (t.keep i j) (le i),t.down,t.out,
    quiet_cap q t.distinct t.edges t.down t.out⟩
  apply f.gates a ⟨h.mid,h.kids⟩ sub
  exact Nat.le_trans k (Nat.add_le_add (le t.mid) (total_le_total
    (by intro i _; unfold pairs; have := le i; omega)))
end ThreeOrder
