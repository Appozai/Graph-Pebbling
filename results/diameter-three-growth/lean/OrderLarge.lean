import OrderOwners
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {l : Parts G r} {p t a : Packet G r} {u v w : V} {n : Nat}

theorem lock_pair (h : Lock n l) (k : 2 ≤ n) (i : p ∈ l) (j : t ∈ l) (d : p ≠ t) :
    ¬ Solves G (addBoard p.funds t.funds) r := by
  apply h [p,t] (by simp [d]) _ k
  intro q m; simp at m; rcases m with rfl|rfl <;> assumption

theorem lock_triple (h : Lock n l) (k : 3 ≤ n) (i : p ∈ l) (j : t ∈ l) (b : a ∈ l)
    (d : p ≠ t) (e : p ≠ a) (f : t ≠ a) :
    ¬ Solves G (addBoard p.funds (addBoard t.funds a.funds)) r := by
  apply h [p,t,a] (by simp [d,e,f]) _ k
  intro q m; simp at m; rcases m with rfl|rfl|rfl <;> assumption

omit [DecidableEq V] in
theorem swap_sol (h : Solves G (addBoard A B) r) : Solves G (addBoard B A) r := by
  rw [show addBoard B A = addBoard A B by funext i; simp [addBoard,Nat.add_comm]]
  exact h

namespace Scene
variable (s : Scene G r C)
theorem separated (i : p ∈ s.live) (j : t ∈ s.midlist) (d : p ≠ t)
    (h : 3 ≤ p.units) (k : 2 ≤ t.units) : ¬G.adj t.head p.head := by
  intro e
  exact lock_pair s.lock2 (by decide) (s.mid_all i) j d
    (feed ((t.buy (n := 2) k).send e (i := 1) (by decide)).get (Packet.ready h))

theorem shield_pair (i : p ∈ s.early) (h : 4 ≤ p.cost) (k : x ∈ p.kids)
    (j : t ∈ s.early) (d : p ≠ t) (b : 2 ≤ t.funds y) : ¬ G.adj y x := by
  obtain ⟨D,z,u,rfl⟩ := Packet.active_star (Packet.active (p := p) (by omega))
  rw [Packet.tree_cost] at h
  exact s.shield z u i h x k t j d y b

theorem large_cover (q : Quiet G r C) (i : p ∈ s.live) (h : 4 ≤ p.cost) (k : x ∈ p.kids)
    (j : t ∈ s.live) (d : p ≠ t) (b : 0 < t.cost) (e : G.adj y x) (hit : Solves G t.funds y) :
    3 ≤ s.price .large y ∨ Supported G r p.funds t.funds y := by
  by_cases n : Mode.large.price ≤ s.price .large y
  · exact .inl n
  have far := p.kid_far k
  obtain ⟨a,f,g⟩ := s.owner (x := y) (by intro eq; subst y; exact far.2.1 (G.symm e))
  have pa : p ≠ a := by
    intro u; subst a
    exact lock_pair s.lock3 (by decide) i j d (feed hit (Packet.accepts h g))
  have live : a ∈ s.live := by
    rcases near_kid k g e with z|z
    · subst y
      have low : a.units ≤ 2 := Nat.le_of_not_lt (fun z =>
        s.pair_forbidden q f z (s.live_all i) (Ne.symm pa) k (G.symm e))
      rcases s.old f n with l|⟨_,l⟩|⟨_,l⟩
      · exact l
      · obtain ⟨v,o,m⟩ := List.mem_flatMap.mp l
        have high := Packet.high (p := a) (Nat.lt_of_lt_of_le (by decide : 1 < 4)
          (v.high (s.ph1 _ o) _ m))
        omega
      exact (l (by simp [Packet.approved,low])).elim
    have z1 : a ∈ removed s.first ++ s.early := by
      unfold all events at f
      simp only [append_removed,List.append_assoc] at f; exact f
    rcases List.mem_append.mp z1 with m|m
    · obtain ⟨v,o,l⟩ := List.mem_flatMap.mp m
      have vn : v ∈ s.events := by simp [events,o]
      exact (n (s.event_credit vn l (by rw [s.ph1 _ o]; simp [Packet.marked,z]))).elim
    exact (s.shield_pair (s.early_all i) h k m pa (a.kid_stock z) e).elim
  have ta : t ≠ a := by
    intro u; subst a
    rcases near_kid k g e with z|z
    · subst y
      have win := ((t.buy (n := 2) (Packet.active b)).send e (i := 1) (by decide)).get
      exact lock_pair s.lock3 (by decide) i j d (feed win (Packet.accepts h (p.kid_in k)))
    exact s.shield_pair (s.early_all i) h k (s.early_all j) d (t.kid_stock z) e
  exact .inr ⟨_,s.supplied live g n,lock_triple s.lock3 (by decide) i j live d pa ta⟩

theorem live_nd : s.live.Nodup := by
  have j := parts_nd s.trace.nd
  rw [List.Nodup,List.pairwise_append] at j; exact j.2.1

noncomputable def donors (p : Packet G r) := (s.live.erase p).filter fun a => decide (0 < a.cost)

theorem donor : t ∈ s.donors p ↔ (t ≠ p ∧ t ∈ s.live) ∧ 0 < t.cost := by
  simp [donors,List.Nodup.mem_erase_iff s.live_nd]

theorem balance (i : p ∈ s.live) :
    total s.live Packet.cost = p.cost + total (s.donors p) Packet.cost := by
  have z := perm_sum (List.perm_cons_erase i) Packet.cost
  rw [z,total_cons]; congr 1
  unfold donors
  generalize s.live.erase p = l
  induction l with
  | nil => rfl
  | cons b t ih =>
    by_cases h : 0 < b.cost
    · simp [h,ih]
    simp [show b.cost = 0 by omega,ih]

theorem hub (i : p ∈ s.live) (a : Solves G (addBoard p.funds (single x 1)) r) :
    ∃ src, Hub G r p.funds x (s.donors p) Packet.funds src ∧
      ∀ t ∈ s.donors p, src t ∈ t.kids := by
  letI : Nonempty V := ⟨r⟩
  obtain ⟨src,m⟩ := pick (s.donors p) (fun t y => y ∈ t.kids ∧ Delivers G t.funds y 4)
    (fun t j => Packet.source (s.donor.mp j).2)
  refine ⟨src,⟨(s.live_nd.erase p).filter _,a,fun t j => (m t j).2,?_,?_⟩,fun t j => (m t j).1⟩
  · intro t j; obtain ⟨⟨d,k⟩,_⟩ := s.donor.mp j
    exact lock_pair s.lock3 (by decide) i k (Ne.symm d)
  intro t j b k ne
  obtain ⟨⟨d,u⟩,_⟩ := s.donor.mp j
  obtain ⟨⟨e,v⟩,_⟩ := s.donor.mp k
  exact lock_triple s.lock3 (by decide) i u v (Ne.symm d) (Ne.symm e) ne

theorem big_end (q : Quiet G r C) (i : p ∈ s.live) (h : 4 ≤ p.cost) :
    Nonempty (Record G r C) := by
  have n : ¬Ones s.live := by intro o; have := o _ i; omega
  obtain ⟨w,k,heavy⟩ := Packet.source (p := p) (by omega)
  obtain ⟨src,hub,m⟩ := s.hub i (Packet.accepts h (p.kid_in k))
  apply s.finalize q (s.ordinary n .large)
  rw [s.balance i]
  refine Finish.large hub heavy p.cap (fun a _ => a.cap)
    (fun a j b => Packet.accepts b (a.kid_in (m a j))) ?_
  intro t j v u f
  obtain ⟨⟨d,l⟩,b⟩ := s.donor.mp j
  refine ⟨s.large_cover q i h k l (Ne.symm d) b f.last f.atU,?_⟩
  intro g
  have win := forward (forward heavy (G.symm f.last) (b := 2) (by decide))
    (G.symm f.second) (b := 1) (by decide)
  exact s.large_cover q l g (m _ j) i d (by omega) (G.symm f.first) win
end Scene
end ThreeOrder
