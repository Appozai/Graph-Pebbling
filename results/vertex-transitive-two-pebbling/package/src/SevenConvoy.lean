import SevenBlank
import SevenCollect
import SevenCopies
import SevenSolo

/-! # Transport between two centres
    `T` is any set of odd pairs next to an even site `e`; `g` is an even neighbour of `e` and of the root. `T` and `e` need eight units,
    or four if `g` holds a pebble of the root layer (`eight_units`). A pair `x` outside `T` can add units along a road to `T`.
    `convoy`, `c = 1`: a pair and a road of odd sites add one unit (a ferry).
    `convoy`, `c = 2`: a stack with `2 A x + B x ≥ 6` and a road of solid sites add two units: one line and one ferry use the same road.
    Every graph, every price, every number of pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- **The pairs of `T` pay together**, while other sites play in both layers. -/
theorem collect_in {e : V} (ee : B e % 2 = 0) (er : e ≠ r) {T : V → Prop}
    (hT : ∀ t, T t → 3 ≤ B t ∧ B t % 2 = 1 ∧ G.adj t e ∧ t ≠ r) {m k0 : Arcs V}
    (edge : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0) (some : 1 ≤ into G m r)
    (part : ∀ a b, k0 a b ≤ m a b) (kr : into G k0 r = 0) (ke : into G k0 e = 0) (oe : outOf G k0 e = 0)
    (kT : ∀ t, T t → outOf G k0 t = 0 ∧ into G k0 t ≤ 1 ∧ 2 * outOf G m t ≤ A t + B t / 2 + into G m t)
    (low : ∀ v, v ≠ r → v ≠ e → ¬ T v → 4 * outOf G m v + into G k0 v ≤ 2 * A v + B v + 2 * into G m v + 2 * outOf G k0 v)
    (high : ∀ v, v ≠ r → v ≠ e → ¬ T v → 2 * outOf G m v + 2 * outOf G k0 v ≤ A v + 2 * B v + into G m v + into G k0 v)
    (centre : 4 * outOf G m e ≤ 2 * (A e + B e / 2) + 2 * into G m e + supply G A B T m (fun _ _ => 0)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  let b : V → Nat := fun t => A t + B t / 2 + into G m t - 2 * outOf G m t
  let n : Arcs V := fun a w => if T a ∧ w = e then (b a + 1) / 2 else 0
  let k : Arcs V := fun a w => if T a ∧ w = e then b a % 2 else 0
  have outn : ∀ v, outOf G n v = if T v then (b v + 1) / 2 else 0 := fun v => by
    by_cases h : T v
    · rw [if_pos h]
      have : (fun w => n v w) = fun w => if w = e then (b v + 1) / 2 else 0 := by funext w; simp only [n,h,true_and]
      unfold outOf; rw [this]; exact total_ite_eq G.nodup (G.complete e) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun w _ => by simp only [n,h,false_and,if_false]
  have outk : ∀ v, outOf G k v = if T v then b v % 2 else 0 := fun v => by
    by_cases h : T v
    · rw [if_pos h]
      have : (fun w => k v w) = fun w => if w = e then b v % 2 else 0 := by funext w; simp only [k,h,true_and]
      unfold outOf; rw [this]; exact total_ite_eq G.nodup (G.complete e) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun w _ => by simp only [k,h,false_and,if_false]
  have inn : ∀ v, v ≠ e → into G n v = 0 := fun v h => total_zero_of_all_zero fun u _ => by simp only [n,h,and_false,if_false]
  have ink : ∀ v, v ≠ e → into G k v = 0 := fun v h => total_zero_of_all_zero fun u _ => by simp only [k,h,and_false,if_false]
  have oz : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have sum : into G n e + into G n e = supply G A B T m (fun _ _ => 0) + into G k e := by
    unfold into supply
    rw [← total_add,← total_add]
    refine total_congr fun t _ => ?_
    by_cases h : T t
    · simp only [n,k,h,true_and,and_true,if_true,b,spare,oz]; unfold into; omega
    · simp only [n,k,h,false_and,if_false]
  have te : ¬ T e := fun h => by have := (hT e h).2.1; omega
  refine win_of (m:=addArcs m n) (k:=addArcs k0 k) (fun a w h => ?_) (fun w => ?_) (by rw [into_addArcs]; omega) (fun a w => ?_)
    (by rw [into_addArcs,kr,ink r er.symm]) (fun v vr => ?_) fun v vr => ?_
  · by_cases q : 0 < m a w
    · exact edge a w q
    · by_cases q' : T a ∧ w = e
      · rw [q'.2]; exact (hT a q'.1).2.2.1
      · simp only [addArcs,n,if_neg q'] at h; omega
  · have : ¬ (T r ∧ w = e) := fun h => (hT r h.1).2.2.2 rfl
    have := stop w
    simp only [addArcs,n]; rw [if_neg ‹¬ (T r ∧ w = e)›]; omega
  · have := part a w
    simp only [addArcs,n,k]
    by_cases q : T a ∧ w = e
    · simp only [if_pos q]; omega
    · simp only [if_neg q]; omega
  all_goals
    simp only [into_addArcs,outOf_addArcs]
    rw [outn v,outk v]
    by_cases ve : v = e
    · subst ve
      rw [if_neg te,if_neg te,ke,oe]; omega
    · rw [inn v ve,ink v ve]
      by_cases tv : T v
      · simp only [if_pos tv]
        obtain ⟨h1,h2,h3⟩ := kT v tv
        have t3 := (hT v tv).1
        have t4 := (hT v tv).2.1
        have hb : b v = A v + B v / 2 + into G m v - 2 * outOf G m v := rfl
        omega
      · simp only [if_neg tv]
        have := low v vr ve tv
        have := high v vr ve tv
        omega

open Classical in
/-- **Convoy.** A road from `x` to `y` in `T` adds `c` units. -/
theorem convoy_core {e g x y : V} {c : Nat} (br : B r = 0) (ee : B e % 2 = 0) (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) (og : B g % 2 = 0)
    {T S : V → Prop} (hT : ∀ t, T t → 3 ≤ B t ∧ B t % 2 = 1 ∧ G.adj t e) (Ty : T y) (Tx : ¬ T x) (xr : x ≠ r) (xe : x ≠ e) (xg : x ≠ g)
    (hx : 4 * c ≤ 2 * A x + B x + 2) (hx' : 2 * c + 2 ≤ A x + 2 * B x)
    (hs : ∀ v, S v → ¬ T v ∧ B v % 2 = 1 ∧ 2 * c ≤ 2 * A v + B v + 1 ∧ c + 1 ≤ A v + 2 * B v)
    {l L : Arcs V} (W : Lane2 G S x y l) (lL : ∀ a b, l a b ≤ L a b) (Ladj : ∀ a b, 0 < L a b → 0 < l a b)
    (Lo : ∀ v, outOf G L v = c * outOf G l v) (Li : ∀ v, into G L v = c * into G l v)
    (many : 8 ≤ 2 * (A e + B e / 2) + 4 * min 1 (A g) + supply G A B T (fun _ _ => 0) (fun _ _ => 0) + c) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have ge : g ≠ e := (adj_ne eg).symm
  have gR := adj_ne gr
  have even : ∀ v, B v % 2 = 0 → ¬ T v ∧ ¬ S v := fun v h => ⟨fun q => by have := (hT v q).2.1; omega,fun q => by have := (hs v q).2.1; omega⟩
  have idle : ∀ v, B v % 2 = 0 → v ≠ x → outOf G l v = 0 ∧ into G l v = 0 := fun v h n => by
    have o : outOf G l v = 0 := Nat.eq_zero_of_not_pos fun q => (W.on v q).elim n (even v h).2
    have q := W.bal v
    rw [if_neg n,if_neg (fun k : v = y => (even v h).1 (k ▸ Ty))] at q
    omega
  have li := idle r (by omega) (Ne.symm xr)
  have le := idle e ee (Ne.symm xe)
  have lg := idle g og (Ne.symm xg)
  have atT : ∀ t, T t → outOf G l t = 0 ∧ into G l t = if t = y then 1 else 0 := fun t h => by
    have n : t ≠ x := fun q => Tx (q ▸ h)
    have o : outOf G l t = 0 := Nat.eq_zero_of_not_pos fun q => (W.on t q).elim n fun s => (hs t s).1 h
    have q := W.bal t
    rw [if_neg n] at q; omega
  let j : Nat := 2 - min 1 (A g)
  have jj : j = 2 - min 1 (A g) := rfl
  let d : Arcs V := addArcs (copies j e g) (copies 1 g r)
  have m1 : ∀ v, outOf G (addArcs L d) v = c * outOf G l v + ((if v = e then j else 0) + if v = g then 1 else 0) := fun v => by
    rw [outOf_addArcs,Lo]; simp only [d]; rw [outOf_addArcs,out_copies,out_copies]
  have m2 : ∀ v, into G (addArcs L d) v = c * into G l v + ((if v = g then j else 0) + if v = r then 1 else 0) := fun v => by
    rw [into_addArcs,Li]; simp only [d]; rw [into_addArcs,into_copies,into_copies]
  have z : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have z' : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  have tn : ∀ t, T t → t ≠ e ∧ t ≠ g ∧ t ≠ r := fun t h =>
    ⟨fun q => (even e ee).1 (q ▸ h),fun q => (even g og).1 (q ▸ h),fun q => by have := (hT t h).1; rw [q,br] at this; omega⟩
  have same : supply G A B T (addArcs L d) (fun _ _ => 0) = supply G A B T (fun _ _ => 0) (fun _ _ => 0) + c := by
    have : c = total G.verts (fun t => if t = y then c else 0) := (total_ite_eq G.nodup (G.complete y) c).symm
    rw [this]
    unfold supply
    rw [← total_add]
    refine total_congr fun t _ => ?_
    by_cases h : T t
    · obtain ⟨t1,t2,t3⟩ := tn t h
      obtain ⟨a1,a2⟩ := atT t h
      simp only [if_pos h,spare,m1,m2,z,z',if_neg t1,if_neg t2,if_neg t3,a1,a2,Nat.mul_zero]
      by_cases q : t = y
      · simp only [if_pos q]; omega
      · simp only [if_neg q]; omega
    · have : t ≠ y := fun q => h (q ▸ Ty)
      simp only [if_neg h,if_neg this]
  refine collect_in (e:=e) (T:=T) (m:=addArcs L d) (k0:=l) ee er (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2,(tn t h).2.2⟩)
    (fun a b h => ?_) (fun b => ?_) (by rw [m2,if_pos rfl]; omega) (fun a b => ?_) li.2 le.2 le.1 (fun t h => ?_)
    (fun v vr ve tv => ?_) (fun v vr ve tv => ?_) ?_
  · by_cases q : 0 < L a b
    · exact W.adj a b (Ladj a b q)
    · by_cases q1 : 0 < copies j e g a b
      · exact copies_adj eg q1
      · refine copies_adj (n:=1) gr ?_
        simp only [addArcs,d] at h; omega
  · have : L r b = 0 := Nat.eq_zero_of_not_pos fun q => by have := Ladj r b q; have := le_out (G:=G) l r b; omega
    simp only [addArcs,d,copies_stop er,copies_stop gR,this]
  · have := lL a b; simp only [addArcs]; omega
  · obtain ⟨a1,a2⟩ := atT t h
    obtain ⟨t1,t2,t3⟩ := tn t h
    refine ⟨a1,by rw [a2]; split <;> omega,?_⟩
    rw [m1,a1,if_neg t1,if_neg t2]; omega
  · rw [m1,m2,if_neg ve,if_neg vr]
    by_cases q : v = g
    · subst q; rw [lg.1,lg.2,if_pos rfl,if_pos rfl]; omega
    · rw [if_neg q,if_neg q]
      have w := W.bal v
      have one := W.one v
      rw [if_neg (fun k : v = y => tv (k ▸ Ty))] at w
      by_cases i : v = x
      · subst i; have := W.start; rw [if_pos rfl] at w
        have o : outOf G l v = 1 := by omega
        rw [o,this]; omega
      · rw [if_neg i] at w
        by_cases p : 0 < outOf G l v
        · have s := hs v ((W.on v p).resolve_left i)
          have o : outOf G l v = 1 := by omega
          have o' : into G l v = 1 := by omega
          rw [o,o']; omega
        · have o : outOf G l v = 0 := by omega
          have o' : into G l v = 0 := by omega
          rw [o,o']; omega
  · rw [m1,m2,if_neg ve,if_neg vr]
    by_cases q : v = g
    · subst q; rw [lg.1,lg.2,if_pos rfl,if_pos rfl]; omega
    · rw [if_neg q,if_neg q]
      have w := W.bal v
      have one := W.one v
      rw [if_neg (fun k : v = y => tv (k ▸ Ty))] at w
      by_cases i : v = x
      · subst i; have := W.start; rw [if_pos rfl] at w
        have o : outOf G l v = 1 := by omega
        rw [o,this]; omega
      · rw [if_neg i] at w
        by_cases p : 0 < outOf G l v
        · have s := hs v ((W.on v p).resolve_left i)
          have o : outOf G l v = 1 := by omega
          have o' : into G l v = 1 := by omega
          rw [o,o']; omega
        · have o : outOf G l v = 0 := by omega
          have o' : into G l v = 0 := by omega
          rw [o,o']; omega
  · rw [m1,m2,same,le.1,le.2,if_pos rfl,if_neg (Ne.symm ge),if_neg (Ne.symm ge),if_neg er]; omega
end Seven
#print axioms Seven.collect_in
#print axioms Seven.convoy_core
