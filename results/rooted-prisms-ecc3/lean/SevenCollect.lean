import SevenSpread

/-! # Collecting at an even site
    `collect`: only the total counts at an even site `e`. A set `T` of odd pairs next to `e` supplies `e` together: a pair `t`
    is worth `A t + B t / 2` units, a pebble that reaches `t` in the root layer one more, and an arc out of `t` costs two.
    An arc out of `e` needs four units. Bare pairs, plain pairs and stacks are treated alike.
    `k0` marks arcs out of `T` that are played in the donor layer: such an arc costs one unit, not two. Its target must be odd,
    and takes only one of them.
    This holds for every graph and every pair of layers; no price is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- The units that `t` has left for `e` after its arcs in `m`, of which those in `k0` are played in the donor layer. -/
def spare (G : Graph V) (A B : Board V) (m k0 : Arcs V) (t : V) : Nat :=
  A t + B t / 2 + into G m t + outOf G k0 t - 2 * outOf G m t

open Classical in
/-- All units of `T`. -/
noncomputable def supply (G : Graph V) (A B : Board V) (T : V → Prop) (m k0 : Arcs V) : Nat :=
  total G.verts fun t => if T t then spare G A B m k0 t else 0

open Classical in
theorem collect {e : V} (ee : B e % 2 = 0) (er : e ≠ r) {T : V → Prop}
    (hT : ∀ t, T t → 3 ≤ B t ∧ B t % 2 = 1 ∧ G.adj t e ∧ t ≠ r) {m k0 : Arcs V}
    (edge : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0) (some : 1 ≤ into G m r)
    (part : ∀ a b, k0 a b ≤ m a b) (kr : into G k0 r = 0)
    (kin : ∀ v, v ≠ r → into G k0 v ≤ B v % 2) (kT : ∀ v, 0 < outOf G k0 v → T v) (k1 : ∀ v, outOf G k0 v ≤ 1)
    (kh : ∀ v, 0 < outOf G k0 v → 5 ≤ B v ∨ spare G A B m k0 v % 2 = 0)
    (bal : ∀ v, v ≠ r → v ≠ e → 2 * outOf G m v ≤ A v + B v / 2 + into G m v + outOf G k0 v)
    (centre : 4 * outOf G m e ≤ 2 * (A e + B e / 2) + 2 * into G m e + supply G A B T m k0) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  let b : V → Nat := spare G A B m k0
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
  have sum : 2 * into G n e = supply G A B T m k0 + into G k e := by
    have e2 : into G n e + into G n e = supply G A B T m k0 + into G k e := by
      unfold into supply
      rw [← total_add,← total_add]
      refine total_congr fun t _ => ?_
      by_cases h : T t
      · simp only [n,k,h,true_and,and_true,if_true,b]; omega
      · simp only [n,k,h,false_and,if_false]
    omega
  have te : ¬ T e := fun h => by have := (hT e h).2.1; omega
  have k0e : outOf G k0 e = 0 := Nat.eq_zero_of_not_pos fun h => te (kT e h)
  have ke := kin e er
  have f : Flow G r (fun v => 2 * outOf G m v) m := ⟨edge,stop,by omega,fun v _ => Nat.le_add_right _ _⟩
  refine pay (n:=n) (k:=addArcs k0 k) f some ?_ ?_ ?_ ?_ ?_ ?_
  · intro a w h
    by_cases q : T a ∧ w = e
    · rw [q.2]; exact (hT a q.1).2.2.1
    · simp only [n,if_neg q] at h; omega
  · intro w
    have : ¬ (T r ∧ w = e) := fun h => (hT r h.1).2.2.2 rfl
    simp only [n,if_neg this]
  · intro a w
    have := part a w
    simp only [addArcs,n,k]
    by_cases q : T a ∧ w = e
    · simp only [if_pos q]; omega
    · simp only [if_neg q]; omega
  · rw [into_addArcs,kr,ink r er.symm]
  · intro v vr
    rw [into_addArcs,outOf_addArcs,outn v,outk v]
    have odd := kin v vr
    by_cases ve : v = e
    · subst ve
      rw [if_neg te,if_neg te,k0e]; omega
    · rw [inn v ve,ink v ve]
      have h := bal v vr ve
      by_cases tv : T v
      · simp only [if_pos tv]
        have := (hT v tv).2.1
        have hb : b v = A v + B v / 2 + into G m v + outOf G k0 v - 2 * outOf G m v := rfl
        omega
      · simp only [if_neg tv]
        have : outOf G k0 v = 0 := Nat.eq_zero_of_not_pos fun h => tv (kT v h)
        omega
  · intro v vr
    rw [into_addArcs,outOf_addArcs,outn v,outk v]
    by_cases ve : v = e
    · subst ve
      rw [if_neg te,if_neg te,k0e]; omega
    · rw [inn v ve,ink v ve]
      have h := bal v vr ve
      by_cases tv : T v
      · simp only [if_pos tv]
        have t3 := (hT v tv).1
        have hb : b v = A v + B v / 2 + into G m v + outOf G k0 v - 2 * outOf G m v := rfl
        have one := k1 v
        by_cases z : outOf G k0 v = 0
        · omega
        · have q := kh v (by omega)
          have hq : spare G A B m k0 v = b v := rfl
          rw [hq] at q
          omega
      · simp only [if_neg tv]
        have : outOf G k0 v = 0 := Nat.eq_zero_of_not_pos fun h => tv (kT v h)
        omega

/-- **Eight units next to a door win.** `e` is even, `g` is a neighbour of `e` and of the root. -/
theorem eight_units {e g : V} (br : B r = 0) (ee : B e % 2 = 0) (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r)
    {T : V → Prop} (hT : ∀ t, T t → 3 ≤ B t ∧ B t % 2 = 1 ∧ G.adj t e) (off : ¬ T g)
    (many : 8 ≤ 2 * (A e + B e / 2) + 4 * min 1 (A g) + supply G A B T (fun _ _ => 0) (fun _ _ => 0)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  classical
  have ne : ∀ {u w : V}, G.adj u w → u ≠ w := fun {u w} a q => G.irrefl u (by rwa [← q] at a)
  have ge := ne eg; have gR := ne gr
  let j : Nat := 2 - min 1 (A g)
  let m : Arcs V := fun a b => (if a = e ∧ b = g then j else 0) + oneArc g r a b
  have m1 : ∀ v, outOf G m v = (if v = e then j else 0) + (if v = g then 1 else 0) := fun v => by
    have : outOf G m v = outOf G (fun a b => if a = e ∧ b = g then j else 0) v + outOf G (oneArc g r) v := outOf_addArcs _ _ v
    rw [this,out_oneArc]
    congr 1
    by_cases h : v = e
    · subst h; unfold outOf; simp only [true_and,if_true]; exact total_ite_eq G.nodup (G.complete g) j
    · simp only [h,false_and,if_false]; exact total_zero_of_all_zero fun _ _ => by simp [h]
  have m2 : ∀ v, into G m v = (if v = g then j else 0) + (if v = r then 1 else 0) := fun v => by
    have : into G m v = into G (fun a b => if a = e ∧ b = g then j else 0) v + into G (oneArc g r) v := into_addArcs _ _ v
    rw [this,into_oneArc]
    congr 1
    by_cases h : v = g
    · subst h; unfold into; simp only [and_true,if_true]; exact total_ite_eq G.nodup (G.complete e) j
    · simp only [h,and_false,if_false]; exact total_zero_of_all_zero fun _ _ => by simp [h]
  have z : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have z' : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  have jj : j = 2 - min 1 (A g) := rfl
  have same : supply G A B T m (fun _ _ => 0) = supply G A B T (fun _ _ => 0) (fun _ _ => 0) := by
    unfold supply
    refine total_congr fun t _ => ?_
    by_cases h : T t
    · have t1 : t ≠ e := fun q => by have := (hT t h).2.1; rw [q] at this; omega
      have t2 : t ≠ g := fun q => off (q ▸ h)
      have t3 : t ≠ r := fun q => by have := (hT t h).1; rw [q,br] at this; omega
      simp only [if_pos h,spare,m1,m2,z,z',if_neg t1,if_neg t2,if_neg t3]
    · simp only [if_neg h]
  refine collect (m:=m) (k0:=fun _ _ => 0) ee er (T:=T)
    (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2,fun q => by have := (hT t h).1; rw [q,br] at this; omega⟩)
    ?_ ?_ ?_ (fun _ _ => Nat.zero_le _) (z' r) (fun v _ => by rw [z' v]; exact Nat.zero_le _) (fun v h => by rw [z v] at h; omega)
    (fun v => by rw [z v]; omega) (fun v h => by rw [z v] at h; omega) ?_ ?_
  · intro a b h
    by_cases q : a = e ∧ b = g
    · rw [q.1,q.2]; exact eg
    · have : 0 < oneArc g r a b := by simp only [m,if_neg q] at h; omega
      exact oneArc_edge gr a b this
  · intro b
    simp only [m,oneArc,if_neg (fun h => er h.1.symm : ¬ (r = e ∧ b = g)),if_neg (fun h => gR h.1.symm : ¬ (r = g ∧ b = r))]
  · rw [m2,if_pos rfl]; omega
  · intro v vr ve
    rw [m1,m2,z,if_neg ve,if_neg vr]
    by_cases h : v = g
    · subst h; simp only [if_true]; omega
    · simp only [if_neg h]; omega
  · rw [m1,m2,same,if_pos rfl,if_neg ge,if_neg ge,if_neg er]; omega
end Seven
#print axioms Seven.collect
#print axioms Seven.eight_units
