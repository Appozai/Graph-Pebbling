import SevenIdle
import SevenGroups
import SevenLawPrice

/-! # The count of blank sites
    `Least G r X m`: `m` is a win of `X` with the fewest arcs. Every graph.
    `Least.tight`: a site that is entered keeps nothing. `Least.root`: exactly one arc enters the root.
    `Least.door`: every site next to the root that sends anything sends it to the root. So only one neighbour of the root is used.
    `Least.count`: over the sites other than the root, `X v + (arcs in) - (arcs out)` adds up to `|X| - 1`.
    `Least.blank`: if `X` has as many pebbles as the graph has sites, the number of blank sites (nothing on them, not entered) is
    exactly the sum of the surpluses `X v + in - out - 1` of the other sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- A win with the fewest arcs. -/
structure Least (G : Graph V) (r : V) (X : Board V) (m : Arcs V) : Prop where
  f : Flow G r X m
  min : ∀ m', Flow G r X m' → size G m ≤ size G m'

theorem least_of_flow {X : Board V} : ∀ (k : Nat) (m : Arcs V), size G m ≤ k → Flow G r X m → ∃ m, Least G r X m := by
  intro k
  induction k with
  | zero => intro m e f; exact ⟨m,f,fun _ _ => by omega⟩
  | succ k ih =>
    intro m e f
    by_cases h : ∃ m', Flow G r X m' ∧ size G m' < size G m
    · obtain ⟨m',f',l⟩ := h; exact ih m' (by omega) f'
    · exact ⟨m,f,fun m' f' => Nat.le_of_not_lt fun l => h ⟨m',f',l⟩⟩

theorem least_of {p : Nat} {X : Board V} (up : HasRootedUpper G r 1 p) (big : p ≤ mass G X) : ∃ m, Least G r X m := by
  obtain ⟨m,f⟩ := flow_of_win (up X big)
  exact least_of_flow _ m (Nat.le_refl _) f

theorem size_take {m : Arcs V} {u w : V} (h : 0 < m u w) : size G (take m u w) + 1 = size G m := by
  have := size_put (G:=G) (take m u w) u w; rw [put_take h] at this; omega

theorem size_into (m : Arcs V) : total G.verts (into G m) = size G m := total_swap G.verts G.verts fun a b => m b a

/-- **Pruning.** If one site `b` spends one pebble too much, arcs can be removed until all accounts balance. -/
theorem prune {X : Board V} : ∀ (k : Nat) (m : Arcs V) (b : V), size G m ≤ k → (∀ a c, 0 < m a c → G.adj a c) → (∀ c, m r c = 0) →
    (∀ v, v ≠ r → 2 * outOf G m v ≤ X v + into G m v + if v = b then 1 else 0) →
    ∃ m', (∀ a c, m' a c ≤ m a c) ∧ (∀ v, v ≠ r → 2 * outOf G m' v ≤ X v + into G m' v) ∧ size G m' + into G m r ≤ size G m + into G m' r ∧
      into G m r ≤ into G m' r + if b = r then 0 else 1 := by
  intro k
  induction k with
  | zero =>
    intro m b e adj stop bal
    refine ⟨m,fun _ _ => Nat.le_refl _,fun v vr => ?_,Nat.le_refl _,by omega⟩
    have : outOf G m v ≤ size G m := le_total_of_mem (f:=outOf G m) (G.complete v)
    omega
  | succ k ih =>
    intro m b e adj stop bal
    by_cases ok : ∀ v, v ≠ r → 2 * outOf G m v ≤ X v + into G m v
    · exact ⟨m,fun _ _ => Nat.le_refl _,ok,Nat.le_refl _,by omega⟩
    · have : ∃ v, v ≠ r ∧ ¬ 2 * outOf G m v ≤ X v + into G m v := by
        apply Classical.byContradiction; intro no; exact ok fun v vr => Classical.byContradiction fun q => no ⟨v,vr,q⟩
      obtain ⟨v,vr,q⟩ := this
      have vb : v = b := by
        apply Classical.byContradiction; intro n
        have := bal v vr; rw [if_neg n] at this; omega
      subst vb
      obtain ⟨c,hc⟩ := of_out (G:=G) (m:=m) (a:=v) (by omega)
      have vc : v ≠ c := adj_ne (adj v c hc)
      have sz := size_take (G:=G) hc
      obtain ⟨m',l,h1,h2,h3⟩ := ih (take m v c) c (by omega) (fun a d h => adj a d (Nat.lt_of_lt_of_le h (take_le m v c a d)))
        (fun d => by have := take_le m v c r d; have := stop d; omega) (fun u ur => by
          have o := take_out (G:=G) hc u
          have i := take_into (G:=G) hc u
          have b := bal u ur
          by_cases x : u = v
          · subst x; rw [if_neg vc] at i; rw [if_pos rfl] at o b; rw [if_neg vc]; omega
          · rw [if_neg x] at o b
            by_cases y : u = c
            · rw [if_pos y] at i ⊢; omega
            · rw [if_neg y] at i ⊢; omega)
      refine ⟨m',fun a d => Nat.le_trans (l a d) (take_le m v c a d),h1,?_⟩
      have i := take_into (G:=G) hc r
      rw [if_neg vr]
      by_cases y : c = r
      · rw [if_pos y.symm] at i; rw [if_pos y] at h3; omega
      · rw [if_neg (Ne.symm y)] at i; rw [if_neg y] at h3; omega

namespace Least
variable {X : Board V} {m : Arcs V}

/-- **A site that is entered keeps nothing.** -/
theorem tight (L : Least G r X m) {v : V} (vr : v ≠ r) (h : 0 < into G m v) : 2 * outOf G m v = X v + into G m v := by
  apply Classical.byContradiction; intro no
  have b := L.f.bal v vr
  have : ∃ a, 0 < m a v := by
    apply Classical.byContradiction; intro q
    have : into G m v = 0 := total_zero_of_all_zero fun a _ => Nat.eq_zero_of_not_pos fun h => q ⟨a,h⟩
    omega
  obtain ⟨a,ha⟩ := this
  have sz := size_take (G:=G) ha
  have := L.min (take m a v) ⟨fun x y h => L.f.adj x y (Nat.lt_of_lt_of_le h (take_le m a v x y)),
    fun y => by have := take_le m a v r y; have := L.f.stop y; omega,
    by have i := take_into (G:=G) ha r; rw [if_neg (Ne.symm vr)] at i; have := L.f.hit; omega,
    fun u ur => by
      have o := take_out (G:=G) ha u
      have i := take_into (G:=G) ha u
      have := L.f.bal u ur
      by_cases x : u = v
      · subst x; rw [if_pos rfl] at i; split at o <;> omega
      · rw [if_neg x] at i; split at o <;> omega⟩
  omega

/-- **One arc enters the root.** -/
theorem root (L : Least G r X m) (xr : X r = 0) : into G m r = 1 := by
  have h := L.f.hit
  apply Classical.byContradiction; intro no
  have : ∃ a, 0 < m a r := by
    apply Classical.byContradiction; intro q
    have : into G m r = 0 := total_zero_of_all_zero fun a _ => Nat.eq_zero_of_not_pos fun h => q ⟨a,h⟩
    omega
  obtain ⟨a,ha⟩ := this
  have sz := size_take (G:=G) ha
  have := L.min (take m a r) ⟨fun x y h => L.f.adj x y (Nat.lt_of_lt_of_le h (take_le m a r x y)),
    fun y => by have := take_le m a r r y; have := L.f.stop y; omega,
    by have i := take_into (G:=G) ha r; rw [if_pos rfl] at i; omega,
    fun u ur => by
      have o := take_out (G:=G) ha u
      have i := take_into (G:=G) ha u
      have := L.f.bal u ur
      rw [if_neg ur] at i; split at o <;> omega⟩
  omega

theorem of_size (L : Least G r X m) {m' : Arcs V} (f : Flow G r X m') (h : size G m' ≤ size G m) : Least G r X m' :=
  ⟨f,fun n g => Nat.le_trans h (L.min n g)⟩

/-- **A neighbour of the root that sends anything sends it to the root.** -/
theorem door (L : Least G r X m) (xr : X r = 0) {v : V} (a : G.adj v r) (h : 0 < outOf G m v) : 0 < m v r := by
  apply Classical.byContradiction; intro no
  obtain ⟨b,hb⟩ := of_out h
  have vr : v ≠ r := adj_ne a
  have br : b ≠ r := fun q => no (q ▸ hb)
  have one := L.root xr
  have sz := size_take (G:=G) hb
  have sp := size_put (G:=G) (take m v b) v r
  obtain ⟨m',l,h1,h2,h3⟩ := prune (X:=X) (r:=r) _ (put (take m v b) v r) b (Nat.le_refl _) (fun x y h => by
      unfold put at h
      by_cases k : x = v ∧ y = r
      · rw [k.1,k.2]; exact a
      · rw [if_neg k] at h; exact L.f.adj x y (Nat.lt_of_lt_of_le h (take_le m v b x y)))
    (fun c => by have := take_le m v b r c; have := L.f.stop c; unfold put; rw [if_neg fun k => vr k.1.symm]; omega)
    (fun u ur => by
      have o := take_out (G:=G) hb u
      have i := take_into (G:=G) hb u
      have := L.f.bal u ur
      rw [out_put,into_put,if_neg ur]
      split at o <;> split at i <;> simp_all <;> omega)
  have ir : into G (put (take m v b) v r) r = 2 := by
    have i := take_into (G:=G) hb r
    rw [if_neg (Ne.symm br)] at i
    rw [into_put,if_pos rfl]; omega
  have f' : 1 ≤ into G m' r → Flow G r X m' := fun h => ⟨fun x y q => by
      have q := Nat.lt_of_lt_of_le q (l x y)
      unfold put at q
      by_cases k : x = v ∧ y = r
      · rw [k.1,k.2]; exact a
      · rw [if_neg k] at q; exact L.f.adj x y (Nat.lt_of_lt_of_le q (take_le m v b x y)),
    fun c => by
      have q := l r c; have := take_le m v b r c; have := L.f.stop c
      unfold put at q; rw [if_neg fun k => vr k.1.symm] at q; omega,by omega,h1⟩
  rw [ir,if_neg br] at h3
  have two : into G m' r ≤ 2 := by rw [← ir]; exact total_le_total fun x _ => l x r
  have g := f' (by omega)
  have := (L.of_size g (by omega)).root xr
  have := L.min m' g
  omega

/-- What `v` keeps or sends. -/
def load (G : Graph V) (X : Board V) (m : Arcs V) (v : V) : Nat := X v + into G m v - outOf G m v

theorem out_le (L : Least G r X m) {v : V} (vr : v ≠ r) : outOf G m v ≤ X v + into G m v := by
  have := L.f.bal v vr; omega

/-- **The count.** -/
theorem count (L : Least G r X m) (xr : X r = 0) : total G.verts (fun v => if v = r then 0 else load G X m v) + 1 = mass G X := by
  have or0 : outOf G m r = 0 := total_zero_of_all_zero fun y _ => L.f.stop y
  have one := L.root xr
  have e : total G.verts (fun v => ((if v = r then 0 else load G X m v) + outOf G m v) + if v = r then 1 else 0) =
      total G.verts (fun v => X v + into G m v) := total_congr fun v _ => by
    by_cases q : v = r
    · subst q; simp only [if_true]; omega
    · have := L.out_le q; simp only [if_neg q]; unfold load; omega
  rw [total_add,total_add,total_add,total_ite_eq G.nodup (G.complete r)] at e
  have h1 : total G.verts (outOf G m) = size G m := rfl
  have h2 := size_into (G:=G) m
  have h3 : mass G X = total G.verts X := rfl
  omega

/-- **Blank sites.** If `X` has as many pebbles as there are sites, the blank sites are counted by the surpluses of the others. -/
theorem blank (L : Least G r X m) (xr : X r = 0) (n : mass G X = G.order) :
    sites G (fun v => v ≠ r ∧ load G X m v = 0) = total G.verts (fun v => if v = r then 0 else load G X m v - 1) := by
  classical
  have c := L.count xr
  have e : total G.verts (fun v => ((if v = r then 0 else load G X m v) + if v ≠ r ∧ load G X m v = 0 then 1 else 0) + if v = r then 1 else 0) =
      total G.verts (fun v => (if v = r then 0 else load G X m v - 1) + 1) := total_congr fun v _ => by
    by_cases q : v = r
    · simp [q]
    · by_cases z : load G X m v = 0
      · simp [q,z]
      · simp only [if_neg q,z,and_false,if_false]; omega
  have d : sites G (fun v => v ≠ r ∧ load G X m v = 0) = total G.verts (fun v => if v ≠ r ∧ load G X m v = 0 then 1 else 0) :=
    total_congr fun v _ => by by_cases h : v ≠ r ∧ load G X m v = 0 <;> simp [h]
  rw [total_add,total_add,total_add,total_ite_eq G.nodup (G.complete r),total_one] at e
  rw [d]; omega

/-- A site carries no load only if it holds nothing and is not entered. -/
theorem load_zero (L : Least G r X m) {v : V} (vr : v ≠ r) : load G X m v = 0 ↔ X v = 0 ∧ into G m v = 0 := by
  have := L.f.bal v vr; unfold load; omega
end Least

/-- **Only one door is used.** Two neighbours of the root cannot both send. -/
theorem Least.one_door {X : Board V} {m : Arcs V} (L : Least G r X m) (xr : X r = 0) {v w : V} (a : G.adj v r) (b : G.adj w r)
    (hv : 0 < outOf G m v) (hw : 0 < outOf G m w) : v = w := by
  apply Classical.byContradiction; intro n
  have h1 := L.door xr a hv
  have h2 := L.door xr b hw
  have one := L.root xr
  have i := take_into (G:=G) h1 r
  rw [if_pos rfl] at i
  have : 0 < take m v r w r := by rw [take_other (Ne.symm n)]; exact h2
  have := le_into (G:=G) (take m v r) w r
  omega

/-- **The component law and the count together.** Lend one pebble to an odd site `t` in a loss at the price. -/
theorem component_count {p : Nat} (s : Short G r A B p) {t : V} (ot : B t % 2 = 1) : ∃ m, Least G r (debt A B t) m ∧
    2 * outOf G m t = A t + B t / 2 + 1 + into G m t ∧
      ∀ x, 2 ≤ B x → x ≠ t → Way G (fun v => B v % 2 = 1) t x → 2 * outOf G m x = A x + B x / 2 + into G m x := by
  have tr : t ≠ r := fun q => by rw [q,s.br] at ot; omega
  obtain ⟨m,L⟩ := least_of (X:=debt A B t) s.up (by
    have := s.size
    have h : mass G (halfFloor B) = pairSum G B := rfl
    rw [debt,mass_add,mass_add,mass_single,h]; exact this)
  have z : debt A B t r = 0 := by rw [debt_at,s.ar,s.br,if_neg tr.symm]
  have hit := L.root z
  refine ⟨m,L,?_,fun x px xt w => ?_⟩
  · have := s.stuck.tight tr L.f
    simp only [addBoard,halfFloor,single,if_true] at this
    omega
  · have b := L.f.bal x fun q => by rw [q,s.br] at px; omega
    rw [debt_at,if_neg xt] at b
    apply Classical.byContradiction; intro no
    exact idle_walk s.bad s.br L.f (by omega) ot px xt (by omega) w
end Seven
#print axioms Seven.Least.door
#print axioms Seven.Least.one_door
#print axioms Seven.Least.count
#print axioms Seven.Least.blank
#print axioms Seven.component_count
