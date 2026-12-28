import OrderRounds
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {α β : Type}
theorem sum_map (l : List α) (f : α → β) (g : β → Nat) :
    total (l.map f) g = total l (fun i => g (f i)) := by
  induction l <;> simp [*]

theorem sum_flat (l : List α) (f : α → List β) (g : β → Nat) :
    total (l.flatMap f) g = total l (fun i => total (f i) g) := by
  induction l <;> simp [total_append, *]

omit [DecidableEq V] in
theorem pool_mass (G : Graph V) (b : α → Board V) (l : List α) :
    mass G (pool b l) = total l (fun p => mass G (b p)) :=
  (swap_total l G.verts b).symm

omit [DecidableEq V] in
theorem pool_at {b : α → Board V} {l : List α} {p : α} (i : p ∈ l) (x : V) :
    b p x ≤ pool b l x := le_total_of_mem (f := fun a => b a x) i

namespace Packet
def head : Packet G r → V
  | .solo i _ _ => i
  | .tree s _ => s.mid
def kids : Packet G r → List V
  | .solo _ _ _ => []
  | .tree s _ => s.kids

variable (p : Packet G r)
omit [DecidableEq V] in
theorem head_in : p.head ∈ p.sites := by
  cases p with
  | solo => exact .head _
  | tree s h => exact s.site_mem.mpr (.inl (.head _))
omit [DecidableEq V] in
theorem kid_nd : p.kids.Nodup := by
  cases p with
  | solo => exact .nil
  | tree s h => exact (List.nodup_cons.mp s.distinct).2
theorem kid_stock (k : x ∈ p.kids) : 2 ≤ p.funds x := by
  cases p with
  | solo => simp [kids] at k
  | tree s h =>
    change x ∈ s.kids at k
    simpa [funds,Star.stock,Star.nodes,clip,k] using s.keep x k

omit [DecidableEq V] in
theorem kid_in (k : x ∈ p.kids) : x ∈ p.sites := by
  cases p with
  | solo => simp [kids] at k
  | tree s h => exact s.site_mem.mpr (.inl (.tail _ k))

omit [DecidableEq V] in
theorem kid_far (k : x ∈ p.kids) : Far G r x := by
  cases p with
  | solo => simp [kids] at k
  | tree s h => exact h.kids x k

theorem kid_count (h : 4 ≤ p.cost) : p.kids.length = p.sites.length - 2 := by
  have u := (bill_limits (p.bill 0)).2.1
  have n : 2 ≤ p.units := by change 4 ≤ (p.bill 0).cost at h; change 2 ≤ (p.bill 0).units; omega
  cases p with
  | solo i b h => change 2 ≤ b at n; omega
  | tree s h =>
    change 2 ≤ s.units at n
    simp [sites,kids,Star.sites,n,Star.nodes]

theorem supply (q : 0 < mass G p.funds) (a : x ∈ p.sites) : Solves G p.funds x := by
  cases p with
  | solo i b h =>
    simp [sites] at a; subst x; rw [funds,mass_single] at q
    exact ⟨_,.refl _,by simp [funds,single]; omega⟩
  | @tree D s h =>
    rcases s.site_mem.mp a with m|⟨u,e⟩
    · rcases List.mem_cons.mp m with e|e
      · subst x
        have k : 1 ≤ s.units := by
          rw [funds,s.mass_eq] at q
          have y := s.shape.parity; have z := s.shape.retained
          unfold Shape.load at q; change 1 ≤ s.shape.units; unfold Shape.units; omega
        exact (s.cash k).get
      have y := s.keep _ e
      exact ⟨_,.refl _,by simp [funds,Star.stock,Star.nodes,clip,e]; omega⟩
    subst x; exact (s.gate_unit u).get

/-- Assign sites once. An external retirement can charge its leaves in
large mode. All other nonempty lists contain just the head. -/
def approved (m : Mode) (j : Round) (p : Packet G r) : Prop :=
  j ≠ .three ∨ (match m with
    | .large => p.units ≤ 2
    | .middle => p.units ≤ 1
    | .five => p.cost ≤ 4)

noncomputable def marked (m : Mode) (j : Option Round) (p : Packet G r) :=
  match j with
  | none => if mass G p.funds = 0 then [p.head] else []
  | some a => if a = Round.external ∧ m = Mode.large then p.kids else
      if approved m a p then [p.head] else []

noncomputable def row (m : Mode) (j : Option Round) (p : Packet G r) :=
  p.bill (marked m j p).length

noncomputable def tariff (m : Mode) (j : Option Round) (p : Packet G r) :=
  clip (marked m j p) (fun _ => m.price)

theorem tariff_mass (m : Mode) (j : Option Round) :
    mass G (tariff m j p) = m.price * (row m j p).holes := by
  have d : (marked m j p).Nodup := by
    cases j <;> simp only [marked] <;> split <;> first | exact p.kid_nd | simp | skip
    split <;> simp
  unfold tariff; rw [clip_mass G d,total_const,Nat.mul_comm]; rfl

theorem live_ok (m : Mode) : 0 < (row m none p).holes →
    (row m none p).load = 0 ∧ (row m none p).holes ≤ (row m none p).size := by
  have k := List.length_pos_of_mem p.head_in
  simp only [row,bill,marked]; split <;> simp_all <;> omega

theorem allowed (m : Mode) (e : Event G r) (a : p ∈ e.group) (late : e.phase = .five → m = .five) :
    Eligible m e.phase (row m (some e.phase) p) := by
  have b := e.high; have c := e.low
  cases h : e.phase with
  | external =>
    have t := b h p a; have u := p.kid_count t
    change 4 ≤ p.cost ∧ (marked m (some .external) p).length ≤
      if m = .large then p.sites.length - 2 else 1
    cases m <;> simp [marked,approved,t,u]
  | adjacent =>
    change (marked m (some .adjacent) p).length ≤ 1; simp [marked,approved]
  | three =>
    cases m <;> simp only [Eligible,row,marked,bill] <;>
      simp [approved] <;> split <;> simp_all [cost,bill,Bill.cost]
  | five =>
    have u := c h p a
    have mh := late h; subst m
    exact ⟨rfl,u,by change (marked .five (some .five) p).length ≤ 1; simp [marked,approved]⟩
end Packet
end ThreeOrder
