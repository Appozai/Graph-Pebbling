import OrderSites
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {S T : List V}

/-- A packet stores its own board, since two historical packets may
have been formed at different times. -/
inductive Packet (G : Graph V) (r : V) where
  | solo (x : V) (n : Nat) (h : n ≤ 1)
  | tree {D : Board V} (s : Star G r D) (h : Proper s)

namespace Packet
def sites : Packet G r → List V
  | .solo x _ _ => [x]
  | .tree s _ => s.sites
def funds : Packet G r → Board V
  | .solo x n _ => single x n
  | .tree s _ => s.stock
def units : Packet G r → Nat
  | .solo _ n _ => n
  | .tree s _ => s.units
variable (p : Packet G r)
def bill (n : Nat) : Bill :=
  ⟨mass G p.funds,p.sites.length,p.units,by
    cases p with
    | solo x n h => exact .inl ⟨rfl,by rw [funds,mass_single]; exact h,h⟩
    | tree s h => exact .inr ⟨s.shape,s.mass_eq,s.site_size,rfl⟩,n⟩
def cost := (p.bill 0).cost
omit [DecidableEq V] in
theorem nd : p.sites.Nodup := by
  cases p with
  | solo => simp [sites]
  | tree s h => exact s.site_nd h

omit [DecidableEq V] in
theorem nonempty : ∃ x, x ∈ p.sites := by
  cases p with
  | solo x n h => exact ⟨x,.head _⟩
  | tree s h => exact ⟨s.mid,s.site_mem.mpr (.inl (.head _))⟩

theorem tree_cost (s : Star G r C) (h : Proper s) :
    (tree s h).cost = s.shape.excess := by
  change 2 * mass G s.stock - 3*s.sites.length = _
  rw [s.mass_eq,s.site_size]; rfl

theorem off (m : x ∉ p.sites) : p.funds x = 0 := by
  cases p with
  | solo y n h => simp [sites] at m; simp [funds,single,m]
  | tree s h =>
    have f : x ∉ s.nodes := fun i => m (s.site_mem.mpr (.inl i))
    simp [funds,Star.stock,clip,f]
end Packet

abbrev Parts (G : Graph V) (r : V) := List (Packet G r)
def tiles (l : Parts G r) := l.flatMap Packet.sites
def purse (l : Parts G r) := pool Packet.funds l

def Native (C : Board V) : Packet G r → Prop
  | .solo _ _ _ => True
  | .tree (D := D) _ _ => D = C

structure Tiling (G : Graph V) (r : V) (C : Board V) (S : List V) (l : Parts G r) : Prop where
  nd : (tiles l).Nodup
  mem : ∀ i, i ∈ tiles l ↔ i ∈ S
  cash : purse l = clip S C
  native : ∀ p ∈ l, Native C p

theorem tiled_cons {p : Packet G r} {l : Parts G r}
    (orig : Native C p) (sub : p.sites ⊆ S) (eq : p.funds = clip p.sites C)
    (u : Tiling G r C (omitSites S p.sites) l) : Tiling G r C S (p::l) := by
  have j : tiles (p::l) = p.sites ++ tiles l := by simp [tiles]
  refine ⟨?_,?_,?_,?_⟩
  case refine_4 =>
    intro a i; rcases List.mem_cons.mp i with rfl|i
    · exact orig
    exact u.native a i
  · rw [j]; apply List.pairwise_append.mpr
    exact ⟨p.nd,u.nd,fun i m a b e => (omit_iff.mp ((u.mem a).mp b)).2 (e ▸ m)⟩
  · intro i; rw [j,List.mem_append,u.mem,omit_iff]
    by_cases k : i ∈ p.sites
    · simp [k,sub k]
    simp [k]
  change addBoard p.funds (purse l) = _
  rw [eq,u.cash]
  funext i; by_cases k : i ∈ p.sites
  · simp [clip,addBoard,k,sub k]
  simp [clip,addBoard,k]

theorem tiling (q : Quiet G r C) (f : Free G r C S) : ∃ l, Tiling G r C S l := by
  induction eq : S.length using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases h : ∃ x ∈ S, Mid G r x
    · obtain ⟨x,a,b⟩ := h
      obtain ⟨s⟩ := full_at q f a b
      obtain ⟨l,k⟩ := ih _ (show (omitSites S s.sites).length < n by rw [← eq]; exact s.shrink) (s.free_after q f) rfl
      exact ⟨Packet.tree s.toStar s.reg::l,tiled_cons rfl (s.inside f) (s.stock_eq s.reg q).symm k⟩
    cases S with
    | nil =>
      refine ⟨[],by simp [tiles],by simp [tiles],?_,by simp⟩
      funext i; simp [purse,pool,clip]
    | cons i rest =>
      have lo : C i ≤ 1 := by
        by_cases a : G.adj i r
        · exact cheap_gate q a
        have z : i ≠ r := by intro u; subst i; exact f.away (.head _)
        have far : Far G r i := ⟨z,a,fun u => h ⟨i,.head _,z,a,u⟩⟩
        apply Nat.le_of_not_lt; intro k
        obtain ⟨x,m,_,u⟩ := f.parent i (.head _) far k
        exact h ⟨x,m,u⟩
      let T := omitSites (i::rest) [i]
      have ff : Free G r C T := by
        refine ⟨f.nd.filter _,fun a => f.away (omit_iff.mp a).1,?_,?_⟩
        · intro x m u k
          obtain ⟨y,j,_,t⟩ := f.parent x (omit_iff.mp m).1 u k
          exact (h ⟨y,j,t⟩).elim
        intro s a b _
        exact (h ⟨s.mid,(omit_iff.mp (b (.head _))).1,a.mid⟩).elim
      obtain ⟨l,k⟩ := ih _ (show T.length < n by rw [← eq]; exact reduced (.head _) (.head _)) ff rfl
      refine ⟨Packet.solo i (C i) lo::l,tiled_cons trivial ?_ ?_ k⟩
      · simp [Packet.sites]
      funext a; by_cases z : a = i <;> simp [Packet.sites,Packet.funds,clip,single,z]

/-- An exposed star may borrow only from another free site. -/
structure Exposure (G : Graph V) (r : V) (C : Board V) (S : List V) where
  s : FullStar G r C S
  large : 4 ≤ s.shape.excess
  x : V
  kid : x ∈ s.kids
  y : V
  pair : 2 ≤ C y
  contact : G.adj y x
  outside : y ∈ omitSites S s.sites

namespace Exposure
variable (e : Exposure G r C S)
def spare := fun i => C i - single e.y 2 i
def payment := addBoard e.s.stock (single e.y 2)

theorem hit : Solves G e.payment r := e.s.borrow e.large e.kid e.contact
theorem smaller : leBoard e.spare C := fun _ => Nat.sub_le _ _

theorem split (q : Quiet G r C) (f : Free G r C S) :
    addBoard e.payment (clip (omitSites S e.s.sites) e.spare) = clip S C := by
  unfold payment; rw [← e.s.stock_eq e.s.reg q]
  funext i
  obtain ⟨a,b⟩ := omit_iff.mp e.outside
  by_cases k : i = e.y
  · subst i; simp [addBoard,clip,a,b,spare,single]; have := e.pair; omega
  by_cases j : i ∈ e.s.sites
  · simp [addBoard,clip,j,e.s.inside f j,k,single]
  simp [addBoard,clip,j,k,spare,single]
end Exposure
end ThreeOrder
