import Abel
import RegularDiameter
/- Starting blocks. Every connected regular graph of diameter at most two has price equal to its
   order and two-pebbling, so everything assembled from such graphs by linked partitions does too. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Abel
namespace Base
set_option autoImplicit false
set_option linter.unusedSectionVars false

def Two {V : Type} (G : Graph V) : Prop := ∀ x y, ∃ n, n ≤ 2 ∧ WalkLen G x y n

theorem Two.dia {V : Type} {G : Graph V} (d : Two G) : Charge.Dia G := by
  intro u v ne na
  obtain ⟨n, le, w⟩ := d u v
  cases w with
  | refl => exact absurd rfl ne
  | step a w => cases w with
    | refl => exact absurd a na
    | step b w => cases w with
      | refl => exact ⟨_, a, G.symm b⟩
      | step _ _ => omega

theorem regular_two {V : Type} [DecidableEq V] {G : Graph V} (c : Connected G) (d : Two G)
    (reg : Charge.Regular G) (r : V) : Full G c :=
  ⟨(Charge.regular_price d.dia reg c r).2, diameter_two c d⟩

theorem transitive_two {V : Type} [DecidableEq V] {G : Graph V} (c : Connected G) (d : Two G) (r : V)
    (tr : TransitiveAt G r) : Full G c :=
  ⟨(Charge.transitive_price d.dia r tr c).2, diameter_two c d⟩

/-- Graphs assembled from closed graphs by linked partitions, repeatedly. -/
inductive Built : ∀ {V : Type} [DecidableEq V] {G : Graph V}, Connected G → Prop
  | block {V : Type} [DecidableEq V] {G : Graph V} (c : Connected G) : Full G c → Built c
  | link {V W : Type} [DecidableEq V] [DecidableEq W] {H : Graph V} {K : Graph W} {X : W → Type}
      [∀ w, DecidableEq (X w)] {P : ∀ w, Graph (X w)} (Q : Parts H K P) (c : ∀ w, Connected (P w))
      (hc : Connected H) (r : V) : (∀ w, Built (c w)) → Built hc

/-- **Everything so assembled has price equal to its order and two-pebbling**, at any diameter. -/
theorem Built.full {V : Type} [DecidableEq V] {G : Graph V} {c : Connected G} (b : Built c) : Full G c := by
  induction b with
  | block c f => exact f
  | link Q c hc r _ ih => exact full_parts Q c ih hc r

section
variable {V : Type} [DecidableEq V] (A : Grp V) {S : V → Prop} {H : Graph V} {N : V → Prop}
local infixl:70 " ⋆ " => A.mul

open Classical in
/-- The graph that `H` induces on `N`. -/
noncomputable def induced (H : Graph V) (N : V → Prop) : Graph {v // N v} where
  verts := H.verts.filterMap fun v => if h : N v then some ⟨v, h⟩ else none
  nodup := by
    refine List.pairwise_filterMap.mpr (H.nodup.imp ?_)
    intro a b n x hx y hy e
    by_cases ha : N a <;> by_cases hb : N b <;> simp [ha, hb] at hx hy
    exact n (by rw [← hx, ← hy] at e; exact congrArg Subtype.val e)
  complete := fun v => List.mem_filterMap.mpr ⟨v.1, H.complete _, by simp [v.2]⟩
  adj := fun a b => H.adj a.1 b.1
  irrefl := fun _ => H.irrefl _
  symm := fun h => H.symm h

/-- A subgroup is a closed starting block when each of its elements is a product of at most two
connecting elements lying in it. -/
theorem good_two (cay : ∀ x y, H.adj x y ↔ ∃ s, S s ∧ y = x ⋆ s) (n : Sub A N)
    (short : ∀ x, N x → x = A.one ∨ S x ∨ ∃ s t, N s ∧ S s ∧ S t ∧ x = s ⋆ t) : Good H N := by
  classical
  have d : Two (induced H N) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, ni, l⟩ := n.inv hx
    have hz : N (i ⋆ y) := n.mul ni hy
    have e : x ⋆ (i ⋆ y) = y := by rw [← A.assoc, l, A.one_mul]
    rcases short _ hz with h | h | ⟨s, t, ns, hs, ht, h⟩
    · have : y = x := by rw [← e, h, A.mul_one]
      subst this; exact ⟨0, by omega, .refl _⟩
    · exact ⟨1, by omega, .step ((cay _ _).mpr ⟨_, h, e.symm⟩) (.refl _)⟩
    · refine ⟨2, by omega, .step (v := ⟨x ⋆ s, n.mul hx ns⟩) ((cay _ _).mpr ⟨s, hs, rfl⟩)
        (.step ((cay _ _).mpr ⟨t, ht, ?_⟩) (.refl _))⟩
      show y = x ⋆ s ⋆ t
      rw [A.assoc, ← h, e]
  have c : Connected (induced H N) := fun x y => by obtain ⟨k, _, w⟩ := d x y; exact ⟨k, w⟩
  have tr : TransitiveAt (induced H N) ⟨A.one, n.one⟩ := by
    rintro ⟨x, hx⟩
    obtain ⟨i, ni, l⟩ := n.inv hx
    have l' : i ⋆ x = A.one := by
      obtain ⟨j, a, b⟩ := A.inv x
      have : i = j := A.cancel (l.trans a.symm)
      rw [this]; exact b
    have shift : ∀ {z u v : V}, H.adj u v → H.adj (z ⋆ u) (z ⋆ v) := fun h => by
      obtain ⟨s, hs, e⟩ := (cay _ _).mp h
      exact (cay _ _).mpr ⟨s, hs, by rw [e, A.assoc]⟩
    refine ⟨{ toFun := fun y => ⟨i ⋆ y.1, n.mul ni y.2⟩
              invFun := fun y => ⟨x ⋆ y.1, n.mul hx y.2⟩
              left_inv := fun y => Subtype.ext (by show x ⋆ (i ⋆ y.1) = y.1; rw [← A.assoc, l, A.one_mul])
              right_inv := fun y => Subtype.ext (by show i ⋆ (x ⋆ y.1) = y.1; rw [← A.assoc, l', A.one_mul])
              map_adj := fun h => shift h
              inv_adj := fun h => shift h }, Subtype.ext l'⟩
  exact ⟨_, inferInstance, induced H N, c, Subtype.val, transitive_two c d _ tr, fun _ _ h => h,
    fun _ _ h => Subtype.ext h, fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩⟩

/-- Sets reached from `N0` by adjoining connecting elements with a power at most four present. -/
inductive Rise (S N0 : V → Prop) : (V → Prop) → Prop
  | base : Rise S N0 N0
  | up {N : V → Prop} {s : V} {m : Nat} : Rise S N0 N → S s → 0 < m → m ≤ 4 → N (pow A s m) →
      Rise S N0 (Cl A N s)

/-- **Abelian Cayley graphs over a starting block of diameter at most two.** -/
theorem rise (comm : Comm A) (cay : ∀ x y, H.adj x y ↔ ∃ s, S s ∧ y = x ⋆ s) (hc : Connected H)
    {N0 : V → Prop} (n0 : Sub A N0)
    (short : ∀ x, N0 x → x = A.one ∨ S x ∨ ∃ s t, N0 s ∧ S s ∧ S t ∧ x = s ⋆ t)
    (T : Rise A S N0 N) (all : ∀ v, N v) : Full H hc := by
  have both : Sub A N ∧ Good H N := by
    clear all
    induction T with
    | base => exact ⟨n0, good_two A cay n0 short⟩
    | @up N s m _ hs mp m4 h ih =>
      obtain ⟨n, g⟩ := ih
      obtain ⟨t, ht, e⟩ := (cay _ _).mp (H.symm ((cay A.one s).mpr ⟨s, hs, (A.one_mul s).symm⟩))
      obtain ⟨k, ⟨kp, kn⟩, least⟩ := nat_least (fun k => 0 < k ∧ N (pow A s k)) ⟨m, mp, h⟩
      have km : k ≤ 4 := by
        apply Classical.byContradiction; intro t
        exact least m (by omega) ⟨mp, h⟩
      exact ⟨cl_sub A comm n e.symm kp kn,
        adjoin A comm cay n g hs ht e.symm kp km kn fun j jp jl t => least j jl ⟨jp, t⟩⟩
  exact good_all both.2 all hc A.one
end
end Base
#print axioms Base.regular_two
#print axioms Base.transitive_two
#print axioms Base.Built.full
#print axioms Base.good_two
#print axioms Base.rise
