import OrderBook
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {p t : Packet G r}
namespace Packet
theorem cap (p : Packet G r) : p.cost ≤ 5 := (bill_limits (p.bill 0)).1
theorem active (a : 0 < p.cost) : 2 ≤ p.units := by
  have j := (bill_limits (p.bill 0)).2.1
  change 0 < (p.bill 0).cost at a; change 2 ≤ (p.bill 0).units; omega
theorem high (a : 1 < p.cost) : p.units = 3 := by
  have j := (bill_limits (p.bill 0)).2.2.1
  have k : p.units ≤ 3 := by
    cases p with
    | solo x n h => change n ≤ 3; omega
    | tree s h => exact s.cap
  change p.units ≤ 2 → p.cost ≤ 1 at j
  omega

theorem buy (p : Packet G r) {n : Nat} (h : n ≤ p.units) :
    Buy G p.funds p.head n (2*n) := by
  cases p with
  | solo i b u =>
    change n ≤ b at h; exact at_pile (by simp [head,funds,single,h]) (by omega)
  | tree s h => exact s.cash ‹_›

theorem via_gate (a : x ∈ p.sites) (n : x ≠ p.head) (k : x ∉ p.kids) :
    G.adj x r ∧ Buy G p.funds x 1 4 := by
  cases p with
  | solo => simp [sites,head] at *
            contradiction
  | tree s h =>
    rcases s.site_mem.mp a with b|⟨i,b⟩
    · exact (List.mem_cons.mp b).elim (fun z => (n z).elim) (fun z => (k z).elim)
    subst x; exact ⟨s.out,s.gate_unit i⟩

theorem zero_head (a : x ∈ p.sites) (z : mass G p.funds = 0) : x = p.head := by
  by_cases k : x ∈ p.kids
  · have b := p.kid_stock k
    have y : p.funds x ≤ mass G p.funds := le_total_of_mem (G.complete x)
    omega
  apply Classical.byContradiction; intro n
  obtain ⟨D,g,m⟩ := (via_gate a n k).2.get
  have := reach_mass_le G g
  have : D x ≤ mass G D := le_total_of_mem (G.complete x)
  omega

omit [DecidableEq V] in
theorem active_star (a : 2 ≤ p.units) :
    ∃ (D : Board V) (s : Star G r D) (h : Proper s), p = .tree s h := by
  cases p with
  | solo i n h => change 2 ≤ n at a; omega
  | @tree D s h => exact ⟨D,s,h,rfl⟩

theorem ready (a : 3 ≤ p.units) : Solves G (addBoard p.funds (single p.head 1)) r := by
  obtain ⟨_,s,h,rfl⟩ := active_star (p := p) (by omega)
  exact s.pivot a

theorem close (a : 2 ≤ p.units) (h : Delivers G A p.head 4) : Solves G A r := by
  obtain ⟨_,s,_,rfl⟩ := active_star a
  exact s.close h

theorem source (a : 0 < p.cost) : ∃ x ∈ p.kids, Delivers G p.funds x 4 := by
  obtain ⟨_,s,h,rfl⟩ := active_star (active a)
  rw [tree_cost] at a; exact s.source a

theorem accepts (a : 4 ≤ p.cost) (i : x ∈ p.sites) :
    Solves G (addBoard p.funds (single x 1)) r := by
  obtain ⟨_,s,h,rfl⟩ := active_star (active (p := p) (by omega))
  rw [tree_cost] at a
  obtain ⟨c,b,_⟩ := s.shape.classification.2.2.2.1 a
  have u : 3 ≤ s.units := by change 3 ≤ s.shape.units; unfold Shape.units; omega
  rcases s.site_mem.mp i with m|⟨v,e⟩
  · rcases List.mem_cons.mp m with e|e
    · subst x; exact s.pivot u
    exact s.large_hit a e
  subst x; exact s.gate_hit v
end Packet

namespace Scene
variable (s : Scene G r C)

theorem owner (a : x ≠ r) : ∃ p ∈ s.all, x ∈ p.sites :=
  List.mem_flatMap.mp ((s.trace.mem x).mpr ((List.Nodup.mem_erase_iff G.nodup).mpr ⟨a,G.complete x⟩))
theorem live_all : s.live ⊆ s.all := fun _ i => List.mem_append_right _ i
theorem mid_all : s.live ⊆ s.midlist := fun _ i =>
  List.mem_append_right _ (List.mem_append_right _ i)
theorem early_all : s.live ⊆ s.early := fun _ i => List.mem_append_right _ (s.mid_all i)
theorem unique (a : p ∈ s.all) (b : t ∈ s.all) (h : x ∈ p.sites) (k : x ∈ t.sites) : p = t :=
  Classical.byContradiction fun n => parts_sep s.trace.nd a b n x h k

theorem bound (a : p ∈ s.all) : leBoard p.funds C := by
  have u := purse_le a
  intro i
  have b := u i
  have cash := congrFun s.trace.cash i
  have lower : purse (removed s.events) i ≤ paid s.events i := by
    unfold purse paid pool removed; rw [sum_flat]
    apply total_le_total; intro e _
    exact Nat.le_add_right (purse e.group i) _
  unfold all at b; rw [purse_append] at b
  change paid s.events i + purse s.live i = _ at cash
  have k := clipped (G.verts.erase r) C i
  unfold addBoard at b; omega

theorem two (a : p ∈ s.all) (b : t ∈ s.all) (d : p ≠ t) :
    leBoard (addBoard p.funds t.funds) C := by
  intro i
  have j := s.bound a i; have k := s.bound b i
  by_cases h : i ∈ p.sites
  · simp [addBoard,t.off (parts_sep s.trace.nd a b d i h),j]
  simp [addBoard,p.off h,k]

theorem pair_forbidden (q : Quiet G r C) (a : p ∈ s.all) (u : 3 ≤ p.units)
    (b : t ∈ s.all) (d : p ≠ t) (k : x ∈ t.kids) : ¬G.adj x p.head := by
  intro e
  have buy : Buy G t.funds x 2 2 := at_pile (t.kid_stock k) (by decide)
  have j := (p.buy (n := 3) u).join (buy.send e (i := 1) (by decide))
  obtain ⟨D,i,c,m⟩ := j.mono (s.two a b d) (m := 8) (by decide)
  exact q D i c (Packet.close (p := p) (by omega) m)

theorem near_head (q : Quiet G r C) (a : p ∈ s.all) (u : 2 ≤ p.units)
    (b : t ∈ s.all) (d : p ≠ t) (j : x ∈ t.sites) (e : G.adj x p.head) :
    x = t.head ∨ x ∈ t.kids := by
  by_cases k : x ∈ t.kids
  · exact .inr k
  refine .inl (Classical.byContradiction fun n => ?_)
  obtain ⟨g,f⟩ := Packet.via_gate j n k
  have y := ((p.buy (n := 2) u).send (G.symm e) (i := 1) (by decide)).join f
  exact q.ban ((y.send g (i := 1) (by decide)).mono (s.two a b d) (by decide))

omit [DecidableEq V] in
theorem near_kid (k : x ∈ p.kids) (j : y ∈ t.sites) (e : G.adj y x) :
    y = t.head ∨ y ∈ t.kids := by
  by_cases u : y ∈ t.kids
  · exact .inr u
  exact .inl (Classical.byContradiction fun n =>
    (p.kid_far k).2.2 ⟨y,G.symm e,(Packet.via_gate j n u).1⟩)

theorem supplied {m : Mode} (a : p ∈ s.live) (b : x ∈ p.sites)
    (n : ¬m.price ≤ s.price m x) : Solves G p.funds x := by
  by_cases z : mass G p.funds = 0
  · rw [Packet.zero_head b z] at n
    exact (n (s.free_credit m a z)).elim
  exact p.supply (by omega) b

theorem old {m : Mode} (a : p ∈ s.all) (n : ¬m.price ≤ s.price m p.head) :
    p ∈ s.live ∨ (m = .large ∧ p ∈ removed s.first) ∨
      p ∈ s.midlist ∧ ¬Packet.approved m .three p := by
  rcases List.mem_append.mp a with i|i
  · obtain ⟨e,b,c⟩ := List.mem_flatMap.mp i
    have k : ¬p.head ∈ Packet.marked m (some e.phase) p :=
      fun z => n (s.event_credit b c z)
    have h : e ∈ s.events := b
    simp only [events,List.mem_append] at h
    rcases h with ((h|h)|h)|h
    · rw [s.ph1 e h] at k
      by_cases y : m = .large
      · exact .inr (.inl ⟨y,List.mem_flatMap.mpr ⟨e,h,c⟩⟩)
      simp [Packet.marked,Packet.approved,y] at k
    · rw [s.ph2 e h] at k; simp [Packet.marked,Packet.approved] at k
    · rw [s.ph3 e h] at k
      exact .inr (.inr ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,h,c⟩),
        fun u => k (by simp [Packet.marked,u])⟩)
    rw [s.ph4 e h] at k; simp [Packet.marked,Packet.approved] at k
  exact .inl i
end Scene
end ThreeOrder
