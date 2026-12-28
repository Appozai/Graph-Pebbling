import OrderEven
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

namespace Scene
variable (s : Scene G r C) {p t a : Packet G r} {u v : V}

theorem rare_cost (ok : s.Compatible .middle) (z : ∀ b ∈ s.hist .middle, Rare b)
    (i : a ∈ s.all) (j : a ∉ s.live) : a ∈ s.early ∧ a.cost = 5 := by
  obtain ⟨e,m,n⟩ := List.mem_flatMap.mp ((List.mem_append.mp i).resolve_right j)
  have h := z _ (List.mem_map.mpr ⟨e,m,rfl⟩)
  have ⟨b,c⟩ := e.batch_eq .middle (ok e m)
  obtain ⟨k,_,w⟩ := h
  rw [b] at k; rw [c] at w
  have f := w _ (List.mem_map.mpr ⟨a,n,rfl⟩)
  change mass G a.funds = 7 ∧ a.sites.length = 3 at f
  refine ⟨?_,by change 2*mass G a.funds-3*a.sites.length = 5; omega⟩
  change e ∈ s.events at m
  simp only [events,List.mem_append] at m
  rcases m with ((m|m)|m)|m
  · rw [s.ph1 _ m] at k; contradiction
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,m,n⟩)
  · rw [s.ph3 _ m] at k; contradiction
  rw [s.ph4 _ m] at k; contradiction

theorem extra_six (q : Quiet G r C) (ok : s.Compatible .middle)
    (z : ∀ b ∈ s.hist .middle, Rare b)
    (i : p ∈ s.live) (j : t ∈ s.live) (d : p ≠ t) (h : 3 ≤ p.cost) (k : 3 ≤ t.cost)
    (a1 : u ∈ p.kids) (a2 : x ∈ t.kids)
    (p6 : p.funds = single u 6) (t6 : t.funds = single x 6)
    (e : G.adj x v) (f : G.adj v u) :
    1 ≤ s.price .middle v ∨ Supported G r p.funds t.funds v := by
  by_cases n : Mode.middle.price ≤ s.price .middle v
  · exact .inl (Nat.le_trans (by decide : 1 ≤ Mode.middle.price) n)
  obtain ⟨a,b,c⟩ := s.owner (x := v) (by intro eq; subst v; exact (t.kid_far a2).2.1 e)
  have pa : p ≠ a := by
    intro u1; subst a
    rcases near_kid a2 c (G.symm e) with m|m
    · subst v; exact s.pair_forbidden q (s.live_all i)
        (Nat.le_of_eq (Packet.high (p := p) (by omega)).symm) (s.live_all j) d a2 e
    have g := p.kid_stock m
    have ne : v ≠ u := by intro eq; subst v; exact G.irrefl _ f
    simp [p6,single,ne] at g
  have ta : t ≠ a := by
    intro u1; subst a
    rcases near_kid a1 c f with m|m
    · subst v; exact s.pair_forbidden q (s.live_all j)
        (Nat.le_of_eq (Packet.high (p := t) (by omega)).symm) (s.live_all i) (Ne.symm d) a1 (G.symm f)
    have g := t.kid_stock m
    have ne : v ≠ x := by intro eq; subst v; exact G.irrefl _ e
    simp [t6,single,ne] at g
  by_cases l : a ∈ s.live
  · exact .inr ⟨_,s.supplied l c n,lock_triple s.lock3 (by decide) i j l d pa ta⟩
  obtain ⟨early,big⟩ := s.rare_cost ok z b l
  rcases near_kid a2 c (G.symm e) with m|m
  · subst v; exact (s.pair_forbidden q b
      (Nat.le_of_eq (Packet.high (p := a) (by omega)).symm) (s.live_all j) (Ne.symm ta) a2 e).elim
  exact (s.shield_pair early (by omega) m (s.early_all j) (Ne.symm ta) (t.kid_stock a2) e).elim

theorem middle_cover (q : Quiet G r C) (i : p ∈ s.live) (h : 3 ≤ p.units)
    (j : t ∈ s.live) (d : p ≠ t) (k : 0 < t.cost)
    (e : G.adj u p.head) (f : Solves G t.funds u) :
    3 ≤ s.price .middle u ∨ Supported G r p.funds t.funds u ∨
      (u ∈ p.sites ∧ ¬Solves G (addBoard p.funds (single u 1)) r) := by
  by_cases n : Mode.middle.price ≤ s.price .middle u
  · exact .inl n
  obtain ⟨_,z,g,eq⟩ := Packet.active_star (p := p) (by omega)
  have away : u ≠ r := by
    intro y; subst u; rw [eq] at e; exact g.mid.2.1 (G.symm e)
  obtain ⟨a,b,c⟩ := s.owner away
  by_cases pa : p = a
  · subst a; exact .inr (.inr ⟨c,fun sol =>
      lock_pair s.lock3 (by decide) i j d (feed f sol)⟩)
  have m := (s.near_head q (s.live_all i) (by omega) b pa c e).resolve_right
    (fun z => s.pair_forbidden q (s.live_all i) h b pa z e)
  subst u
  have l : a ∈ s.live := by
    rcases s.old b n with m|⟨m,_⟩|⟨m,k1⟩
    · exact m
    · contradiction
    have act : 2 ≤ a.units := Nat.le_of_not_lt (fun y => k1 (by simp [Packet.approved]; omega))
    exact (s.separated i m pa h act e).elim
  have ta : t ≠ a := by
    intro y; subst a; exact s.separated i (s.mid_all j) d h (Packet.active k) e
  exact .inr (.inl ⟨_,s.supplied l c n,lock_triple s.lock3 (by decide) i j l d pa ta⟩)

def Strong (p : Packet G r) := 0 < p.cost ∧ 3 ≤ p.units
theorem mid_end (q : Quiet G r C) (cap : ∀ b ∈ s.live, b.cost ≤ 3)
    (i : p ∈ s.live) (h : Strong p)
    (pref : ∀ b ∈ s.live, Strong b → b.Good → p.Good) : Nonempty (Record G r C) := by
  have n : ¬Ones s.live := by intro y; have a := (y _ i).2 h.1; have := h.2; omega
  have ok := s.ordinary n .middle
  obtain ⟨src,hub,m⟩ := s.hub i (Packet.ready h.2)
  obtain ⟨exc,w⟩ := Packet.exception_site h.1 h.2
  apply s.finalize q ok; rw [s.balance i]
  refine Finish.middle (exc := exc) hub (cap _ i) (fun a j => cap _ (s.donor.mp j).1.2) ?_
  intro t j v u trip
  obtain ⟨⟨d,l⟩,b⟩ := s.donor.mp j
  rcases s.middle_cover q i h.2 l (Ne.symm d) b trip.last trip.atU with a|a|⟨a,y⟩
  · exact .inl a
  · exact .inr (.inl a)
  refine .inr (.inr ⟨w u a y,?_⟩)
  intro large rare
  have p3 := cap p i; have t3 := cap t l
  have np : ¬p.Good := fun j => y (j u a)
  have nt : ¬t.Good := fun g => np (pref t l
    ⟨b,Nat.le_of_eq (Packet.high (p := t) (by omega)).symm⟩ g)
  have leaf : u ∈ p.kids := by
    obtain ⟨_,z,g,eq⟩ := Packet.active_star (Packet.active h.1)
    subst p; exact (Packet.odd_rule z h.2 a y).1
  obtain ⟨pa,pb⟩ := Packet.six (by omega) np leaf
  obtain ⟨ta,tb⟩ := Packet.six (by omega) nt (m _ j)
  exact ⟨pa,ta,s.extra_six q ok rare i l (Ne.symm d) (by omega) (by omega)
    leaf (m _ j) pb tb trip.first trip.second⟩
end Scene
end ThreeOrder
