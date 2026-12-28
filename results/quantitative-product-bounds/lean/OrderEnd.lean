import OrderLedger
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

/-- Two six-piles leave only one hole to check at the intermediate vertex. -/
theorem two_sixes {v u w : V} (t : Trip G B x w v u)
    (a : Delivers G A u 6) (b : Delivers G B x 6)
    (d : ∃ i, i ≤ 3 ∧ WalkLen G u r i) : ¬Supported G r A B v := by
  rintro ⟨S,q,h⟩
  have k := combine a (forward
    (combine (forward b t.first (b := 3) (by decide)) q) t.second (b := 2) (by decide))
  obtain ⟨D,p,m⟩ := k
  obtain ⟨i,j,e⟩ := d
  have f : 1*2^i ≤ D u := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp <;> omega
  obtain ⟨E,z,l⟩ := delivers_of_walkLen G e f
  exact h ⟨E,reach_trans p z,l⟩

/-- The geometric hypotheses refer to individual open positions.
No injection or bound on the number of donors is an input. -/
inductive Finish (G : Graph V) (r : V) (fee : Board V) :
    (m : Mode) → List (Batch m) → Nat → Prop
  | empty {m : Mode} {hist : List (Batch m)} : Finish G r fee m hist 0
  | large {α : Type} {A : Board V} {w : V} {l : List α} {stock : α → Board V}
      {src : α → V} {p : Nat} {e : α → Nat} {hist : List (Batch .large)}
      (hub : Hub G r A w l stock src)
      (heavy : Delivers G A w 4) (pmax : p ≤ 5)
      (cap : ∀ a ∈ l, e a ≤ 5)
      (big : ∀ a ∈ l, 4 ≤ e a → Solves G (addBoard (stock a) (single (src a) 1)) r)
      (cover : ∀ a ∈ l, ∀ v u, Trip G (stock a) (src a) w v u →
        (3 ≤ fee u ∨ Supported G r A (stock a) u) ∧
        (4 ≤ e a → 3 ≤ fee v ∨ Supported G r (stock a) A v)) :
      Finish G r fee .large hist (p + total l e)
  | middle {α : Type} {A : Board V} {w exc : V} {l : List α} {stock : α → Board V}
      {src : α → V} {p : Nat} {e : α → Nat} {hist : List (Batch .middle)}
      (hub : Hub G r A w l stock src)
      (pmax : p ≤ 3) (cap : ∀ a ∈ l, e a ≤ 3)
      (cover : ∀ a ∈ l, ∀ v u, Trip G (stock a) (src a) w v u →
        3 ≤ fee u ∨ Supported G r A (stock a) u ∨
        (u = exc ∧ (5 < p + e a → (∀ b ∈ hist, Rare b) →
          Delivers G A u 6 ∧ Delivers G (stock a) (src a) 6 ∧
            (1 ≤ fee v ∨ Supported G r A (stock a) v)))) :
      Finish G r fee .middle hist (p + total l e)
  | five {α : Type} {w exc : V} {l : List α} {b : α → Board V}
      {g : α → V} {e : α → Nat} {hist : List (Batch .five)}
      (slots : Slots G w l b g)
      (cap : ∀ a ∈ l, e a ≤ 1)
      (cover : ∀ a ∈ l, 0 < e a → g a ≠ w → g a ≠ exc → fee (g a) = 0 →
        ∃ j ∈ l, a ≠ j ∧ g j = g a) :
      Finish G r fee .five hist (1 + total l e)

theorem finish_bound {fee : Board V} {m : Mode} {hist : List (Batch m)} {d : Nat}
    (diam : Short G) (f : Finish G r fee m hist d) :
    d ≤ mass G fee + 5 + total hist Batch.slack := by
  cases f with
  | empty => omega
  | large h a p b j k => have := large_paths diam h a _ _ b j k; omega
  | five h a b => have := five_paths h _ _ _ a b; omega
  | @middle α A w exc l stock src p e hist h pmax cap cover =>
    suffices p + total l e ≤ 5 + total hist Batch.slack + mass G fee by omega
    apply middle_paths diam h e fee p _ exc pmax cap
    intro a i v u t
    rcases cover a i v u t with q|q|⟨eq,res⟩
    · exact .inl q
    · exact .inr (.inl q)
    refine .inr (.inr ⟨eq,?_⟩)
    by_cases k : 5 < p + e a
    · by_cases y : total hist Batch.slack = 0
      · obtain ⟨a6,b6,c⟩ := res k ((sum_ledger hist).2 y)
        exact .inr (.inr (c.resolve_right (two_sixes t a6 b6 (diam u r))))
      omega
    omega

def Batch.load {m : Mode} (s : Batch m) := s.phase.extra + total s.bills Bill.load
def Batch.size {m : Mode} (s : Batch m) := total s.bills Bill.size

theorem bill_sum (l : List Bill) :
    2*total l Bill.load ≤ 3*total l Bill.size + total l Bill.cost := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [total_cons]; unfold Bill.cost at *; omega

theorem recorded {m : Mode} (hist : List (Batch m)) :
    2*total hist Batch.load ≤ 3*total hist Batch.size + total hist Batch.debit := by
  induction hist with
  | nil => simp
  | cons s t ih =>
    have h := bill_sum s.bills
    simp only [total_cons,Batch.load,Batch.size,Batch.debit] at *
    omega

theorem live_sum {m : Mode} (l : List Bill)
    (empty : ∀ p ∈ l, 0 < p.holes → p.load = 0 ∧ p.holes ≤ p.size) :
    2*total l Bill.load + m.price*total l Bill.holes ≤
      3*total l Bill.size + total l Bill.cost := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have k := ih fun a i => empty _ (.tail _ i)
    have step : 2*p.load + m.price*p.holes ≤ 3*p.size+p.cost := by
      have := empty p (.head _)
      unfold Bill.cost Mode.price; split <;> omega
    simp only [total_cons,Nat.mul_add]
    omega

/-- Local data for an actual play. The hit boards can share vertices,
but their pointwise sum must be affordable from C. -/
structure Record (G : Graph V) (r : V) (C : Board V) where
  mode : Mode
  hist : List (Batch mode)
  live : List Bill
  hits : List (Board V)
  fee : Board V
  count : hits.length = hist.length
  stock : leBoard (pool id hits) C
  wins : ∀ D ∈ hits, Solves G D r
  loads : mass G C = total hist Batch.load + total live Bill.load
  sites : G.order-1 = total hist Batch.size + total live Bill.size
  empty : ∀ p ∈ live, 0 < p.holes → p.load = 0 ∧ p.holes ≤ p.size
  charges : mass G fee ≤ total hist Batch.fee + mode.price*total live Bill.holes
  endgame : Finish G r fee mode hist (total live Bill.cost)

theorem account_of_record (diam : Short G) (s : Record G r C) : Account G r C := by
  refine ⟨s.hits.length,spent_hits G r _ s.stock s.wins,?_⟩
  have a := finish_bound diam s.endgame
  have b := recorded s.hist
  have c := (sum_ledger s.hist).1
  have d := live_sum (m := s.mode) s.live s.empty
  have e := s.charges
  rw [s.loads,s.sites,s.count]
  omega

theorem order_of_records (conn : Connected G) (diam : Short G)
    (pack : ∀ r C, Quiet G r C → Nonempty (Record G r C)) {t : Nat} (pos : 1 ≤ t) :
    piK G conn t ≤ 3*G.order/2 + 8*t - 6 := by
  apply global_bound conn _ pos
  intro r C h
  obtain ⟨s⟩ := pack r C h
  exact account_of_record diam s
end ThreeOrder
