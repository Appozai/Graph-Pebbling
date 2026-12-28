import OrderCount
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {α : Type}

/-- When one more pebble at w solves with A, three disjoint packets
suffice to rule out a collision anywhere in the open neighbourhood. -/
structure Hub (G : Graph V) (r : V) (A : Board V) (w : V)
    (l : List α) (stock : α → Board V) (src : α → V) : Prop where
  distinct : l.Nodup
  ready : Solves G (addBoard A (single w 1)) r
  source : ∀ a ∈ l, Delivers G (stock a) (src a) 4
  pair : ∀ a ∈ l, ¬Solves G (addBoard A (stock a)) r
  triple : ∀ a ∈ l, ∀ b ∈ l, a ≠ b →
    ¬Solves G (addBoard A (addBoard (stock a) (stock b))) r

structure Trip (G : Graph V) (B : Board V) (x w v u : V) : Prop where
  first : G.adj x v
  second : G.adj v u
  last : G.adj u w
  two : Delivers G B v 2
  atU : Solves G B u
  far : ¬G.adj v w
  away : v ≠ w

variable {w : V} {l : List α} {stock : α → Board V} {src : α → V}
theorem trips (diam : Short G) (h : Hub G r A w l stock src) :
    ∃ u v : α → V, (∀ a ∈ l, Trip G (stock a) (src a) w (v a) (u a)) ∧
      ∀ a ∈ l, ∀ b ∈ l, u a = u b → a = b := by
  letI : Nonempty (V × V) := ⟨w,w⟩
  obtain ⟨g,m⟩ := pick l (fun a (t : V × V) =>
    Trip G (stock a) (src a) w t.1 t.2) (by
      intro a i
      rcases route diam (h.source a i) w with win|⟨v,u,b,c,d,e,f,j,k⟩
      · exact (h.pair a i (feed win h.ready)).elim
      exact ⟨(v,u),b,c,d,e,f,j,k⟩)
  refine ⟨fun a => (g a).2, fun a => (g a).1,m,?_⟩
  intro a i b j eq
  apply Classical.byContradiction; intro n
  change (g a).2 = (g b).2 at eq
  have z : Solves G (stock b) (g a).2 := eq.symm ▸ (m b j).atU
  exact h.triple a i b j n (feed
    (forward (combine (m a i).atU z) (m a i).last (by decide)) h.ready)

def Supported (G : Graph V) (r : V) (A B : Board V) (u : V) :=
  ∃ S, Solves G S u ∧ ¬Solves G (addBoard A (addBoard B S)) r

theorem no_support (ready : Solves G (addBoard A (single w 1)) r)
    (adj : G.adj x w) (unit : Solves G B x) : ¬Supported G r A B x := by
  rintro ⟨S,d,e⟩
  exact e (feed (forward (combine unit d) adj (by decide)) ready)

theorem large_paths (diam : Short G) (h : Hub G r A w l stock src)
    (heavy : Delivers G A w 4) (e : α → Nat) (fee : Board V)
    (cap : ∀ a ∈ l, e a ≤ 5)
    (big : ∀ a ∈ l, 4 ≤ e a → Solves G (addBoard (stock a) (single (src a) 1)) r)
    (cover : ∀ a ∈ l, ∀ v u, Trip G (stock a) (src a) w v u →
      (3 ≤ fee u ∨ Supported G r A (stock a) u) ∧
      (4 ≤ e a → 3 ≤ fee v ∨ Supported G r (stock a) A v)) :
    total l e ≤ mass G fee := by
  obtain ⟨u,v,m,sep⟩ := trips diam h
  let g := fun i => if G.adj i w then fee i else 0
  let k := fun i => if G.adj i w then 0 else fee i
  have b : total l (fun _ => 3) ≤ mass G g := by
    apply injected_weight G l h.distinct _ u
    · intro a i
      have t := m a i
      have f := (cover a i _ _ t).1.resolve_right (no_support h.ready t.last t.atU)
      simpa [g,t.last] using f
    exact fun a i b j _ _ => sep a i b j
  have c : total l (fun a => e a - 3) ≤ mass G k := by
    apply injected_weight G l h.distinct _ v
    · intro a i
      have t := m a i
      by_cases large : 4 ≤ e a
      · have unit := forward (forward heavy (G.symm t.last) (b := 2) (by decide))
          (G.symm t.second) (b := 1) (by decide)
        have f := ((cover a i _ _ t).2 large).resolve_right
          (no_support (big a i large) (G.symm t.first) unit)
        have := cap a i
        simp [k,t.far]; omega
      omega
    intro a i b j large _ eq
    apply Classical.byContradiction; intro n
    have two : Delivers G (stock b) (v a) 2 := eq.symm ▸ (m b j).two
    have sol := feed (forward two (G.symm (m a i).first) (b := 1) (by decide))
      (big a i (by omega))
    have up : leBoard (addBoard (stock a) (stock b))
        (addBoard A (addBoard (stock a) (stock b))) := by intro z; unfold addBoard; omega
    exact h.triple a i b j n (solves_mono G up sol)
  have s := add_cost l e (fun _ => 3) (fun a => e a - 3) (by intro a _; omega)
  have q : mass G g + mass G k = mass G fee := split_fee G fee (fun i => G.adj i w)
  omega

/-- One possible exceptional first position. The only expensive exception
requires one spare unit or an additional position off the neighbourhood. -/
theorem middle_paths (diam : Short G) (h : Hub G r A w l stock src)
    (e : α → Nat) (fee : Board V) (p reserve : Nat) (exc : V)
    (pmax : p ≤ 3) (cap : ∀ a ∈ l, e a ≤ 3)
    (cover : ∀ a ∈ l, ∀ v u, Trip G (stock a) (src a) w v u →
      3 ≤ fee u ∨ Supported G r A (stock a) u ∨
        (u = exc ∧ (p+e a ≤ 5 ∨ 1 ≤ reserve ∨ 1 ≤ fee v))) :
    p + total l e ≤ 5 + reserve + mass G fee := by
  obtain ⟨u,v,m,sep⟩ := trips diam h
  let g := fun i => if G.adj i w then fee i else 0
  let k := fun i => if G.adj i w then 0 else fee i
  let f := fun a => e a - g (u a)
  have b := injected_weight G l h.distinct (fun a => g (u a)) u g
    (fun _ _ => Nat.le_refl _) (fun a i b j _ _ => sep a i b j)
  have ex : ∀ a ∈ l, 0 < f a → u a = exc ∧ p+f a ≤ 5+reserve+mass G k := by
    intro a i z
    have t := m a i
    have := cap a i
    rw [show f a = e a - fee (u a) by simp [f,g,t.last]] at z ⊢
    rcases cover a i _ _ t with q|q|⟨eq,q⟩
    · omega
    · exact (no_support h.ready t.last t.atU q).elim
    refine ⟨eq,?_⟩
    have r1 : k (v a) ≤ mass G k := le_total_of_mem (G.complete _)
    rw [show k (v a) = fee (v a) by simp [k,t.far]] at r1
    rcases q with q|q|q <;> omega
  have c := unique_weight l h.distinct f (5+reserve+mass G k-p)
    (by intro a i; by_cases z : 0 < f a
        · have := (ex a i z).2; omega
        omega)
    (fun a i b j y z => sep a i b j ((ex a i y).1.trans (ex b j z).1.symm))
  have s := add_cost l e (fun a => g (u a)) f (by intro a _; unfold f; omega)
  have q : mass G g + mass G k = mass G fee := split_fee G fee (fun i => G.adj i w)
  omega
end ThreeOrder
