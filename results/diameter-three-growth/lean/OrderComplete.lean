import OrderSpare
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

namespace Scene
variable {s : Scene G r C} {p a t : Packet G r} {f exc : V}
namespace FivePivot
variable (h : FivePivot s p f)
include h

theorem wrong_head (i : t ∈ s.live) (d : t ≠ p)
    (e : G.adj a.head p.head) (l : a ∈ s.live) (pa : p ≠ a)
    (win : Solves G t.funds a.head) (n : ¬Solves G t.funds p.head) : a.cost = 0 := by
  apply Nat.eq_zero_of_not_pos; intro k
  have one := ((a.buy (n := 2) (Packet.active k)).send e (i := 1) (by decide)).get
  by_cases ta : t = a
  · subst a; exact n one
  have fromP := ((p.buy (n := 2) (Packet.active h.pos)).send (G.symm e) (i := 1) (by decide)).get
  have z := Packet.close (Packet.active k)
    (combine (a.buy (n := 2) (Packet.active k)).get (combine fromP win))
  exact lock_triple s.lock3 (by decide) l h.loc i (Ne.symm pa) (Ne.symm ta) (Ne.symm d) z

theorem neighbor (q : Quiet G r C)
    (leaf : ∀ a ∈ s.all, p ≠ a → ∀ x ∈ a.kids, G.adj x p.head → x = exc)
    (i : t ∈ s.live) (d : t ≠ p) (b : 0 < t.cost) (e : G.adj x p.head)
    (win : Solves G t.funds x) (n : ¬Solves G t.funds p.head)
    (nz : x ≠ exc) (free : s.price .five x = 0) :
    x = f ∨ ∃ a ∈ entries s p, t ≠ a ∧ a.cost = 0 ∧ x = a.head := by
  obtain ⟨_,u,g,y⟩ := Packet.active_star (Packet.active h.pos)
  have away : x ≠ r := by intro eq; subst x; rw [y] at e; exact g.mid.2.1 (G.symm e)
  obtain ⟨a,j,k⟩ := s.owner away
  by_cases pa : p = a
  · subst a
    have notHead : x ≠ p.head := by intro z; rw [z] at e; exact G.irrefl _ e
    by_cases kid : x ∈ p.kids
    · rw [h.only] at kid; exact .inl (by simpa using kid)
    obtain ⟨adj,hit⟩ := Packet.via_gate k notHead kid
    exact (lock_pair s.lock3 (by decide) h.loc i (Ne.symm d)
      (forward (combine hit.get win) adj (by decide))).elim
  have r1 := (s.near_head q (s.live_all h.loc) (Packet.active h.pos) j pa k e).resolve_right
    (fun m => nz (leaf a j pa x m e))
  subst x
  have low : ¬Mode.five.price ≤ s.price .five a.head := by rw [free]; decide
  have l : a ∈ s.live := by
    rcases s.old j low with m|⟨m,_⟩|⟨m,z⟩
    · exact m
    · contradiction
    have hi : 4 < a.cost := Nat.lt_of_not_ge (fun l => z (by simp [Packet.approved,l]))
    have act : 3 ≤ a.units := Nat.le_of_eq (Packet.high (p := a) (by omega)).symm
    have hit := ((p.buy (n := 2) (Packet.active h.pos)).send (G.symm e) (i := 1) (by decide)).get
    exact (lock_pair s.lock2 (by decide) m (s.mid_all h.loc) (Ne.symm pa)
      (feed hit (Packet.ready act))).elim
  have z := h.wrong_head i d e l pa win n
  have rich : 0 < mass G a.funds := by
    apply Nat.lt_of_not_ge; intro k
    exact low (s.free_credit .five l (by omega))
  exact .inr ⟨a,mem.mpr ⟨l,.inr ⟨rich,e⟩⟩,fun m => by subst a; omega,z,rfl⟩

theorem finish (q : Quiet G r C) (diam : Short G) : Nonempty (Record G r C) := by
  obtain ⟨exc,k⟩ := h.exceptions q
  obtain ⟨g,m⟩ := h.assign diam
  apply s.finalize q (m := .five) (fun _ _ _ => rfl)
  rw [h.value]
  have z : Slots G p.head (entries s p) (chips p f) g :=
    ⟨s.live_nd.filter _,fun a i => (m a i).1,fun a i => (m a i).2.1,h.locked⟩
  refine Finish.five (exc := exc) z ?_ ?_
  · intro a i
    have := (h.ones _ (mem.mp i).1).1
    unfold weight; split <;> omega
  intro a i b nw ne free
  have d : a ≠ p := by intro e; subst a; simp [weight] at b
  have pos : 0 < a.cost := by simpa [weight,d] using b
  obtain ⟨near,send,_,_,far⟩ := m a i
  rw [show chips p f a = a.funds by simp [chips,d]] at send
  rcases h.neighbor q k (mem.mp i).1 d pos (near.resolve_left nw) send
      (far d pos nw) ne free with y|⟨t,j,u,v,w⟩
  · have ip : p ∈ entries s p := mem.mpr ⟨h.loc,.inl h.pos⟩
    exact ⟨p,ip,d,((m p ip).2.2.1 rfl).trans y.symm⟩
  exact ⟨t,j,u,((m t j).2.2.2.1 v).trans w.symm⟩
end FivePivot

theorem complete (s : Scene G r C) (q : Quiet G r C) (diam : Short G) :
    Nonempty (Record G r C) := by
  by_cases large : ∃ a ∈ s.live, 4 ≤ a.cost
  · obtain ⟨p,i,h⟩ := large
    exact s.big_end q i h
  have cap : ∀ a ∈ s.live, a.cost ≤ 3 := fun a i =>
    Nat.le_of_not_lt fun h => large ⟨a,i,h⟩
  by_cases good : ∃ a ∈ s.live, Strong a ∧ a.Good
  · obtain ⟨p,i,h,k⟩ := good
    exact s.mid_end q cap i h (fun _ _ _ _ => k)
  by_cases sat : ∃ a ∈ s.live, Strong a
  · obtain ⟨p,i,h⟩ := sat
    exact s.mid_end q cap i h (fun a j u k => (good ⟨a,j,u,k⟩).elim)
  have ones : Ones s.live := by
    intro a j
    have k : 0 < a.cost → a.units ≤ 2 := fun h =>
      Nat.le_of_not_lt (fun z => sat ⟨a,j,h,z⟩)
    refine ⟨?_,k⟩
    apply Nat.le_of_not_lt; intro m
    have := k (by omega); have := Packet.high m; omega
  by_cases five : ∃ a ∈ s.live, 0 < a.cost
  · obtain ⟨a,i,b⟩ := five
    obtain ⟨_,f,j,u,e,m⟩ := Packet.five b ((ones _ i).2 b)
    exact FivePivot.finish (s := s) (p := a) (f := f) ⟨ones,i,b,j,u,e,m⟩ q diam
  apply s.finalize q (m := .five) (fun _ _ _ => rfl)
  have z : total s.live Packet.cost = 0 :=
    total_zero_of_all_zero (fun a i => Nat.eq_zero_of_not_pos fun h => five ⟨a,i,h⟩)
  rw [z]; exact .empty
end Scene

theorem records (diam : Short G) (q : Quiet G r C) : Nonempty (Record G r C) := by
  obtain ⟨s⟩ := scene diam q
  exact s.complete q diam

theorem order_bound (conn : Connected G) (diam : Short G) {t : Nat} (pos : 1 ≤ t) :
    piK G conn t ≤ 3*G.order/2 + 8*t - 6 :=
  order_of_records conn diam (fun _ _ q => records diam q) pos

theorem diameter_three (conn : Connected G) (diam : HasDiam G 3) {t : Nat} (pos : 1 ≤ t) :
    piK G conn t ≤ 3*G.order/2 + 8*t - 6 := order_bound conn diam.1 pos

theorem rooted_order_bound (conn : Connected G) (diam : Short G) (r : V) {t : Nat} (pos : 1 ≤ t) :
    piRooted G conn r t ≤ 3*G.order/2 + 8*t - 6 :=
  Nat.le_trans (piRooted_le_piK G conn r t) (order_bound conn diam pos)

theorem every_board (diam : ∀ x y, ∃ d, d ≤ 3 ∧ WalkLen G x y d)
    (r : V) (C : Board V) {t : Nat} (pos : 1 ≤ t)
    (budget : 3*G.order/2 + 8*t - 6 ≤ mass G C) : Delivers G C r t := by
  have conn : Connected G := by
    intro x y; obtain ⟨d,_,w⟩ := diam x y; exact ⟨d,w⟩
  exact (piK_spec G conn t).1 r C (Nat.le_trans (order_bound conn diam pos) budget)

theorem simultaneous_hits (diam : Short G) (r : V) (C : Board V) :
    ∃ h, Delivers G C r h ∧ 2 * mass G C ≤ 3 * (G.order - 1) + 16 * h + 5 := by
  apply strip
  intro B q; obtain ⟨s⟩ := records diam q
  exact account_of_record diam s

end ThreeOrder
