import SevenHaul

/-! # One load law for hubs and centres
    `y` is any site other than the root, with an odd or an even number of donor pebbles, and `g` a neighbour of `y` and of the root.
    `nearby G A B y g`: the units `A t + B t / 2` of all pairs `t` next to `y`, other than `g`.
    `load_law`: in every losing board `2 A y + B y + nearby + 4 min(1, A g) ≤ 7`.
    `load_road`: at most 6, if another pair has a road of odd sites to `y` itself (odd) or to an odd pair next to `y`.
    So full groups (odd hub, two pairs) and centres (even site, three pairs) obey the same inequality. No price, no distance bound, no
    connectivity, any number of pairs, stacks and even piles allowed. -/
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
/-- The pairs of `T` pay together at `e`, whatever the parity of `e`. -/
theorem collect_any {e : V} (er : e ≠ r) {T : V → Prop} (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ r) {m k0 : Arcs V}
    (edge : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0) (some : 1 ≤ into G m r)
    (part : ∀ a b, k0 a b ≤ m a b) (kr : into G k0 r = 0) (oe : outOf G k0 e = 0)
    (kT : ∀ t, T t → outOf G k0 t = 0 ∧ into G k0 t ≤ B t % 2 ∧ 2 * outOf G m t ≤ A t + B t / 2 + into G m t)
    (low : ∀ v, v ≠ r → v ≠ e → ¬ T v → 4 * outOf G m v + into G k0 v ≤ 2 * A v + B v + 2 * into G m v + 2 * outOf G k0 v)
    (high : ∀ v, v ≠ r → v ≠ e → ¬ T v → 2 * outOf G m v + 2 * outOf G k0 v ≤ A v + 2 * B v + into G m v + into G k0 v)
    (centre : 4 * outOf G m e + into G k0 e ≤ 2 * A e + B e + 2 * into G m e + supply G A B T m (fun _ _ => 0)) :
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
  have te : ¬ T e := fun h => G.irrefl e (hT e h).2.1
  refine win_of (m:=addArcs m n) (k:=addArcs k0 k) (fun a w h => ?_) (fun w => ?_) (by rw [into_addArcs]; omega) (fun a w => ?_)
    (by rw [into_addArcs,kr,ink r er.symm]) (fun v vr => ?_) fun v vr => ?_
  · by_cases q : 0 < m a w
    · exact edge a w q
    · by_cases q' : T a ∧ w = e
      · rw [q'.2]; exact (hT a q'.1).2.1
      · simp only [addArcs,n,if_neg q'] at h; omega
  · have : ¬ (T r ∧ w = e) := fun h => (hT r h.1).2.2 rfl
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
      rw [if_neg te,if_neg te,oe]; omega
    · rw [inn v ve,ink v ve]
      by_cases tv : T v
      · simp only [if_pos tv]
        obtain ⟨h1,h2,h3⟩ := kT v tv
        have t3 := (hT v tv).1
        have hb : b v = A v + B v / 2 + into G m v - 2 * outOf G m v := rfl
        omega
      · simp only [if_neg tv]
        have := low v vr ve tv
        have := high v vr ve tv
        omega

open Classical in
/-- Units of the pairs next to `y`, without the door `g`. -/
noncomputable def nearby (G : Graph V) (A B : Board V) (y g : V) : Nat :=
  total G.verts fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ g then A t + B t / 2 else 0

theorem supply_nearby (y g : V) : supply G A B (fun t => 2 ≤ B t ∧ G.adj t y ∧ t ≠ g) (fun _ _ => 0) (fun _ _ => 0) = nearby G A B y g := by
  classical
  have z : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have z' : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  unfold supply nearby
  refine total_congr fun t _ => ?_
  by_cases h : 2 ≤ B t ∧ G.adj t y ∧ t ≠ g
  · simp only [if_pos h,spare,z,z']; omega
  · simp only [if_neg h]

open Classical in
/-- The common proof: `l` is a ferry that ends at `y` or at an odd pair next to `y`, or nothing (`c = 0`). -/
theorem load_core {y g : V} {c : Nat} (br : B r = 0) (yr : y ≠ r) (yg : G.adj y g) (gr : G.adj g r) {l : Arcs V}
    (ladj : ∀ a b, 0 < l a b → G.adj a b) (lr : outOf G l r = 0 ∧ into G l r = 0) (lg : outOf G l g = 0 ∧ into G l g = 0) (ly : outOf G l y = 0)
    (lT : ∀ t, 2 ≤ B t → G.adj t y → t ≠ g → outOf G l t = 0 ∧ into G l t ≤ B t % 2)
    (lo : ∀ v, v ≠ r → v ≠ y → v ≠ g → ¬ (2 ≤ B v ∧ G.adj v y) → 2 * outOf G l v ≤ B v + into G l v ∧ 4 * outOf G l v ≤ 2 * B v + 2 * into G l v)
    (gain : c ≤ into G l y + total G.verts (fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ g then into G l t else 0))
    (many : 8 ≤ 2 * A y + B y + 4 * min 1 (A g) + nearby G A B y g + c) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have gy : g ≠ y := (adj_ne yg).symm
  have gR := adj_ne gr
  let T : V → Prop := fun t => 2 ≤ B t ∧ G.adj t y ∧ t ≠ g
  have tr : ∀ t, T t → t ≠ r := fun t h q => by have := h.1; rw [q,br] at this; omega
  let j : Nat := 2 - min 1 (A g)
  have jj : j = 2 - min 1 (A g) := rfl
  let d : Arcs V := addArcs (copies j y g) (copies 1 g r)
  have m1 : ∀ v, outOf G (addArcs l d) v = outOf G l v + ((if v = y then j else 0) + if v = g then 1 else 0) := fun v => by
    rw [outOf_addArcs]; simp only [d]; rw [outOf_addArcs,out_copies,out_copies]
  have m2 : ∀ v, into G (addArcs l d) v = into G l v + ((if v = g then j else 0) + if v = r then 1 else 0) := fun v => by
    rw [into_addArcs]; simp only [d]; rw [into_addArcs,into_copies,into_copies]
  have o0 : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have i0 : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  have same : supply G A B T (addArcs l d) (fun _ _ => 0) = nearby G A B y g + total G.verts (fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ g then into G l t else 0) := by
    rw [← supply_nearby]
    unfold supply
    rw [← total_add]
    refine total_congr fun t _ => ?_
    by_cases h : T t
    · have t1 : t ≠ y := adj_ne h.2.1
      have a := (lT t h.1 h.2.1 h.2.2).1
      have h' : 2 ≤ B t ∧ G.adj t y ∧ t ≠ g := h
      simp only [if_pos h,if_pos h',spare,m1,m2,o0,i0,if_neg t1,if_neg h.2.2,if_neg (tr t h),a]; omega
    · have h' : ¬ (2 ≤ B t ∧ G.adj t y ∧ t ≠ g) := h
      simp only [if_neg h,if_neg h']
  refine collect_any (e:=y) (T:=T) (m:=addArcs l d) (k0:=l) yr (fun t h => ⟨h.1,h.2.1,tr t h⟩)
    (fun a b h => ?_) (fun b => ?_) (by rw [m2,if_pos rfl]; omega) (fun a b => by simp only [addArcs]; omega) lr.2 ly (fun t h => ?_)
    (fun v vr ve tv => ?_) (fun v vr ve tv => ?_) ?_
  · by_cases q : 0 < l a b
    · exact ladj a b q
    · by_cases q1 : 0 < copies j y g a b
      · exact copies_adj yg q1
      · refine copies_adj (n:=1) gr ?_
        simp only [addArcs,d] at h; omega
  · have : l r b = 0 := by have := le_out (G:=G) l r b; have := lr.1; omega
    simp only [addArcs,d,copies_stop yr,copies_stop gR,this]
  · have a := lT t h.1 h.2.1 h.2.2
    refine ⟨a.1,a.2,?_⟩
    rw [m1,a.1,if_neg (adj_ne h.2.1),if_neg h.2.2]; omega
  · rw [m1,m2,if_neg ve,if_neg vr]
    by_cases q : v = g
    · subst q; rw [lg.1,lg.2,if_pos rfl,if_pos rfl]; omega
    · rw [if_neg q,if_neg q]
      have := lo v vr ve q fun h => tv ⟨h.1,h.2,q⟩
      omega
  · rw [m1,m2,if_neg ve,if_neg vr]
    by_cases q : v = g
    · subst q; rw [lg.1,lg.2,if_pos rfl,if_pos rfl]; omega
    · rw [if_neg q,if_neg q]
      have := lo v vr ve q fun h => tv ⟨h.1,h.2,q⟩
      omega
  · rw [m1,m2,same,ly,if_pos rfl,if_neg (Ne.symm gy),if_neg (Ne.symm gy),if_neg yr]; omega

/-- **The load law.** -/
theorem load_law (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {y g : V} (yr : y ≠ r) (yg : G.adj y g) (gr : G.adj g r) :
    2 * A y + B y + 4 * min 1 (A g) + nearby G A B y g ≤ 7 := by
  apply Classical.byContradiction; intro no
  have z : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have z' : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  exact bad (load_core (c:=0) (l:=fun _ _ => 0) br yr yg gr (fun _ _ h => absurd h (Nat.lt_irrefl 0)) ⟨z r,z' r⟩ ⟨z g,z' g⟩ (z y)
    (fun t _ _ _ => ⟨z t,by rw [z' t]; exact Nat.zero_le _⟩) (fun v _ _ _ _ => by rw [z v,z' v]; omega) (Nat.zero_le _) (by omega))

/-- **A road lowers the bound.** The road ends at `y`, if `y` is odd, or at an odd pair next to `y`. -/
theorem load_road (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {y g x z : V} (yr : y ≠ r) (yg : G.adj y g) (gr : G.adj g r)
    (og : B g % 2 = 0) (px : 2 ≤ B x) (xy : x ≠ y) (xg : x ≠ g) (nx : ¬ G.adj x y) (oz : B z % 2 = 1)
    (hz : z = y ∨ (2 ≤ B z ∧ G.adj z y)) (w : Way G (fun v => B v % 2 = 1) z x) :
    2 * A y + B y + 4 * min 1 (A g) + nearby G A B y g ≤ 6 := by
  classical
  apply Classical.byContradiction; intro no
  obtain ⟨z,⟨oz,hz⟩,w⟩ := first_hit (T:=fun v => B v % 2 = 1 ∧ (v = y ∨ (2 ≤ B v ∧ G.adj v y))) ⟨oz,hz⟩ w
  have xz : x ≠ z := fun q => by rcases hz with h | h; exact xy (q.trans h); exact nx (q ▸ h.2)
  obtain ⟨l,W⟩ := w.lane xz
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  have zr : z ≠ r := fun q => by rw [q,br] at oz; omega
  have zg : z ≠ g := fun q => by rw [q] at oz; omega
  have idle : ∀ v, v ≠ x → v ≠ z → (B v % 2 = 0 ∨ v = y ∨ (2 ≤ B v ∧ G.adj v y)) → outOf G l v = 0 ∧ into G l v = 0 := fun v n n' h => by
    rcases lane_at W n' with a | ⟨_,_,_,s⟩ | a
    · exact absurd a.1 n
    · rcases h with h | h
      · have := s.1; omega
      · exact absurd ⟨s.1,h⟩ s.2
    · exact a.2
  have atz : outOf G l z = 0 ∧ into G l z = 1 := by
    have q := W.bal z; have o := W.stop
    rw [if_pos rfl,if_neg (Ne.symm xz)] at q; omega
  have ly : outOf G l y = 0 := by
    by_cases q : y = z
    · rw [q]; exact atz.1
    · exact (idle y (Ne.symm xy) q (.inr (.inl rfl))).1
  refine bad (load_core (c:=1) (l:=l) br yr yg gr W.adj (idle r (Ne.symm xr) (Ne.symm zr) (.inl (by omega)))
    (idle g (Ne.symm xg) (Ne.symm zg) (.inl og)) ly (fun t pt a tg => ?_) (fun v vr vy vg hv => ?_) ?_ (by omega))
  · by_cases q : t = z
    · subst q; rw [atz.1,atz.2,oz]; exact ⟨rfl,Nat.le_refl _⟩
    · have := idle t (fun k => nx (k ▸ a)) q (.inr (.inr ⟨pt,a⟩))
      rw [this.1,this.2]; exact ⟨rfl,Nat.zero_le _⟩
  · have vz : v ≠ z := fun q => by rcases hz with h | h; exact vy (q.trans h); exact hv (q ▸ h)
    rcases lane_at W vz with ⟨a,b,c⟩ | ⟨_,b,c,s⟩ | ⟨_,b,c⟩
    · subst a; rw [b,c]; omega
    · have := s.1; rw [b,c]; omega
    · rw [b,c]; omega
  · rcases hz with h | h
    · subst h; rw [atz.2]; omega
    · have : (if 2 ≤ B z ∧ G.adj z y ∧ z ≠ g then into G l z else 0) ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ g then into G l t else 0) :=
        le_total_of_mem (f:=fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ g then into G l t else 0) (G.complete z)
      rw [if_pos ⟨h.1,h.2,zg⟩,atz.2] at this; omega
end Seven
#print axioms Seven.collect_any
#print axioms Seven.load_law
#print axioms Seven.load_road
