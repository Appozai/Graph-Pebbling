import OrderForest
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {S : List V} {l : Parts G r}
structure Event (G : Graph V) (r : V) where
  phase : Round
  group : Parts G r
  short : group.length ≤ phase.limit
  bonus : Board V
  extra : mass G bonus = phase.extra
  win : Solves G (addBoard (purse group) bonus) r
  high : phase = .external → ∀ p ∈ group, 4 ≤ p.cost
  low : phase = .five → ∀ p ∈ group, p.cost ≤ 1

abbrev Events (G : Graph V) (r : V) := List (Event G r)
def removed (E : Events G r) := E.flatMap Event.group
def Event.payment (e : Event G r) := addBoard (purse e.group) e.bonus
def paid (E : Events G r) := pool Event.payment E

theorem purse_append (l k : Parts G r) :
    purse (l++k) = addBoard (purse l) (purse k) := pool_append _ _ _

omit [DecidableEq V] in
theorem tiles_append (l k : Parts G r) :
    tiles (l++k) = tiles l ++ tiles k := by simp [tiles]
omit [DecidableEq V] in
theorem tiles_cons (p : Packet G r) (l : Parts G r) :
    tiles (p::l) = p.sites ++ tiles l := by simp [tiles]

omit [DecidableEq V] in
theorem tiles_member {p : Packet G r} (a : p ∈ l) (b : x ∈ p.sites) : x ∈ tiles l :=
  List.mem_flatMap.mpr ⟨p,a,b⟩

omit [DecidableEq V] in
theorem parts_nd (u : (tiles l).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [tiles_cons,List.Nodup,List.pairwise_append] at u
    obtain ⟨x,b⟩ := p.nonempty
    exact List.nodup_cons.mpr ⟨fun h => u.2.2 x b x (tiles_member h b) rfl,ih u.2.1⟩

omit [DecidableEq V] in
theorem parts_sep (u : (tiles l).Nodup) {p t : Packet G r}
    (a : p ∈ l) (b : t ∈ l) (d : p ≠ t) : ∀ i ∈ p.sites, i ∉ t.sites := by
  have j : (tiles (p::l.erase p)).Nodup :=
    (List.Perm.flatMap_right Packet.sites (List.perm_cons_erase a)).nodup u
  rw [tiles_cons,List.Nodup,List.pairwise_append] at j
  have w := (List.Nodup.mem_erase_iff (parts_nd u)).mpr ⟨Ne.symm d,b⟩
  exact fun i k h => j.2.2 i k i (tiles_member w h) rfl

theorem purse_le {p : Packet G r} (a : p ∈ l) : leBoard p.funds (purse l) :=
  fun i => le_total_of_mem (f := fun t => t.funds i) a

def Shield (l : Parts G r) := ∀ {D : Board V} (s : Star G r D) (h : Proper s),
  Packet.tree s h ∈ l → 4 ≤ s.shape.excess → ∀ i ∈ s.kids,
    ∀ p ∈ l, Packet.tree s h ≠ p → ∀ y, 2 ≤ p.funds y → ¬G.adj y i

theorem protected_forest (q : Quiet G r C) (t : Tiling G r C S l)
    (z : ¬Nonempty (Exposure G r C S)) : Shield l := by
  intro D s h a k i j p b d y g e
  have eq : D = C := t.native _ a
  subst D
  have n : s.nodes ⊆ S := fun _ m =>
    (t.mem _).mp (tiles_member a (s.site_mem.mpr (.inl m)))
  have o : y ∈ p.sites := by
    apply Classical.byContradiction; intro o
    rw [p.off o] at g; omega
  have ys : y ∈ S := (t.mem _).mp (tiles_member b o)
  have yc : 2 ≤ C y := by
    have r1 := purse_le b y
    rw [t.cash] at r1
    exact Nat.le_trans g (Nat.le_trans r1 (clipped S C y))
  have un : 3 ≤ s.units := by
    obtain ⟨c,f,_⟩ := s.shape.classification.2.2.2.1 k
    change 3 ≤ s.shape.units; unfold Shape.units; omega
  have full : ∀ v ∈ S, Far G r v → 2 ≤ C v → G.adj v s.mid → v ∈ s.kids := by
    intro v _ _ u r1
    by_cases m : v ∈ s.nodes
    · rcases List.mem_cons.mp m with m|m
      · subst v; exact (G.irrefl _ r1).elim
      exact m
    exact (s.no_pair q un m u r1).elim
  let f : FullStar G r C S := ⟨s,h,n,full⟩
  exact z ⟨f,k,i,j,y,yc,e,omit_iff.mpr ⟨ys,fun v => parts_sep t.nd a b d y v o⟩⟩

structure Trace (G : Graph V) (r : V) (C : Board V) (S : List V) (E : Events G r)
    (l : Parts G r) : Prop where
  nd : (tiles (removed E ++ l)).Nodup
  mem : ∀ i, i ∈ tiles (removed E ++ l) ↔ i ∈ S
  cash : addBoard (paid E) (purse l) = clip S C

def Exposure.event (e : Exposure G r C S) : Event G r :=
  ⟨.external,[Packet.tree e.s.toStar e.s.reg],by simp [Round.limit],single e.y 2,
    mass_single _ _ _,by
      have h : purse [Packet.tree e.s.toStar e.s.reg] = e.s.stock := by
        funext i; simp [purse,pool,Packet.funds]
      rw [h]; exact e.hit,by
      intro _ p a; simp at a; subst p; rw [Packet.tree_cost]; exact e.large,by simp⟩

theorem peel (q : Quiet G r C) (f : Free G r C S) :
    ∃ E l, Trace G r C S E l ∧ (∀ b ∈ E, b.phase = .external) ∧ Shield l := by
  induction eq : S.length using Nat.strongRecOn generalizing S C with
  | ind n ih =>
    by_cases h : Nonempty (Exposure G r C S)
    · obtain ⟨e⟩ := h
      have q' : Quiet G r e.spare :=
        fun A a k => q A (leBoard_trans a e.smaller) k
      obtain ⟨E,l,t,m,z⟩ := ih _ (show (omitSites S e.s.sites).length < n from
        eq ▸ e.s.shrink) q' ((e.s.free_after q f).decrease q e.smaller) rfl
      have d : tiles (removed (e.event::E) ++ l) = e.s.sites ++ tiles (removed E ++ l) :=
        tiles_cons (Packet.tree e.s.toStar e.s.reg) _
      refine ⟨e.event::E,l,⟨?_,?_,?_⟩,?_,z⟩
      · rw [d]; apply List.pairwise_append.mpr
        exact ⟨e.s.site_nd e.s.reg,t.nd,fun i j a b u =>
          (omit_iff.mp ((t.mem a).mp b)).2 (u ▸ j)⟩
      · intro i; rw [d,List.mem_append,t.mem,omit_iff]
        by_cases a : i ∈ e.s.sites
        · simp [a,e.s.inside f a]
        simp [a]
      · have y : e.event.payment = e.payment := by
          funext i; simp [Event.payment,Exposure.event,Exposure.payment,purse,pool,Packet.funds,addBoard]
        change addBoard (addBoard e.event.payment (paid E)) (purse l) = _
        rw [y,← e.split q f,← t.cash]; funext i; simp [addBoard,Nat.add_assoc]
      intro b a; rcases List.mem_cons.mp a with a|a
      · subst b; rfl
      exact m b a
    obtain ⟨l,t⟩ := tiling q f
    refine ⟨[],l,⟨t.nd,t.mem,?_⟩,by simp,protected_forest q t h⟩
    rw [t.cash]; funext i; simp [addBoard,paid,pool]
end ThreeOrder
