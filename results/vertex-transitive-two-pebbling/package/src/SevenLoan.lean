import SevenHeads

/-! # Debts and reserves
    `Loan`: a one-layer board `X` obtained from `A + ⌊B/2⌋` by lending one pebble to each debt (`Q`) and taking one from each
    reserve (`z b`, one for every even site `b` in `E`). At most four sites (`S`) hold more than one pebble of `X`.
    `four_lines`: if `X` wins, the two layers win. The tight debts pay different sites, and an even site is paid back by its
    reserve. The one clash is paid by a second pair of the reserve.
    The only shape excluded by hypothesis `hole`: two debts next to one site with `2A + B = 1` that no reserve can reach and
    that is next to the root or to an even site outside `E`.
    Any graph, any root. No price, distance or connectivity. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

structure Loan (G : Graph V) (r : V) (A B X : Board V) (Q S E : V → Prop) (z : V → V) : Prop where
  ar : A r = 0
  br : B r = 0
  xr : X r = 0
  four : sites G S ≤ 4
  few : ∀ v, v ≠ r → ¬ S v → X v ≤ 1
  most : ∀ v, X v ≤ 3
  debt : ∀ v, Q v → S v ∧ v ≠ r ∧ X v = 3 ∧ 2 * A v + B v = 5 ∧ 3 ≤ B v ∧ B v % 2 = 1
  keep : ∀ v, v ≠ r → ¬ Q v → 2 * X v ≤ 2 * A v + B v
  even : ∀ b, E b → b ≠ r ∧ B b % 2 = 0
  res : ∀ b, E b → z b ≠ r ∧ ¬ Q (z b) ∧ G.adj (z b) b ∧ B (z b) % 2 = 1 ∧ 3 ≤ B (z b) ∧ 5 ≤ 2 * A (z b) + B (z b) ∧
    2 * X (z b) + 3 ≤ 2 * A (z b) + B (z b)
  inj : ∀ b b', E b → E b' → z b = z b' → b = b'
  to : ∀ v w, (Q v ∨ ∃ b, E b ∧ v = z b) → G.adj v w → w ≠ r ∧ (B w % 2 = 1 ∨ E w)
  hole : ∀ h x y, Q x → Q y → x ≠ y → G.adj x h → G.adj y h → 2 * A h + B h = 1 →
    (∃ b, E b ∧ G.adj (z b) h) ∨ ∀ c, G.adj h c → c ≠ r ∧ (B c % 2 = 1 ∨ E c)

theorem sites_le_one {p : V → Prop} (h : ∀ a b, p a → p b → a = b) : sites G p ≤ 1 := by
  apply Classical.byContradiction; intro no
  obtain ⟨a,pa⟩ := sites_some (G:=G) (p:=p) (by omega)
  obtain ⟨b,pb,n⟩ := sites_two (G:=G) (p:=p) (by omega) a
  exact n (h b a pb pa)

open Classical in
/-- Each member `a` of `T` moves once to `β a`. -/
noncomputable def sendTo (T : V → Prop) (β : V → V) : Arcs V := fun a w => if T a ∧ w = β a then 1 else 0
open Classical in
/-- Each member `b` of `F` receives one pebble from `z b`. -/
noncomputable def drawn (F : V → Prop) (z : V → V) : Arcs V := fun a w => if F w ∧ a = z w then 1 else 0

open Classical in
theorem send_out (T : V → Prop) (β : V → V) (a : V) : outOf G (sendTo T β) a = if T a then 1 else 0 := by
  unfold outOf sendTo
  by_cases t : T a
  · rw [if_pos t]
    have : (fun w => if T a ∧ w = β a then 1 else 0) = fun w => if w = β a then 1 else 0 := by
      funext w; by_cases q : w = β a <;> simp [t,q]
    rw [this,total_ite_eq G.nodup (G.complete _)]
  · rw [if_neg t]; exact total_zero_of_all_zero fun w _ => if_neg fun q => t q.1

theorem send_into (T : V → Prop) (β : V → V) (w : V) : into G (sendTo T β) w = sites G (fun a => T a ∧ w = β a) := by
  unfold into sendTo sites; exact total_congr fun a _ => by by_cases q : T a ∧ w = β a <;> simp only [q,if_true,if_false,and_self,ite_self]

open Classical in
theorem draw_into (F : V → Prop) (z : V → V) (w : V) : into G (drawn F z) w = if F w then 1 else 0 := by
  unfold into drawn
  by_cases t : F w
  · rw [if_pos t]
    have : (fun a => if F w ∧ a = z w then 1 else 0) = fun a => if a = z w then 1 else 0 := by
      funext a; by_cases q : a = z w <;> simp [t,q]
    rw [this,total_ite_eq G.nodup (G.complete _)]
  · rw [if_neg t]; exact total_zero_of_all_zero fun a _ => if_neg fun q => t q.1

theorem draw_out (F : V → Prop) (z : V → V) (a : V) : outOf G (drawn F z) a = sites G (fun w => F w ∧ a = z w) := by
  unfold outOf drawn sites; exact total_congr fun w _ => by by_cases q : F w ∧ a = z w <;> simp only [q,if_true,if_false,and_self,ite_self]

variable {A B X : Board V} {Q S E : V → Prop} {z : V → V} {m : Arcs V}

theorem Loan.flow_four (K : Loan G r A B X Q S E z) (f : Flow G r X m) (src : Sourced G m) : Four G r m S := by
  classical
  refine ⟨src,f.stop,K.four,fun v vr => ?_,fun v vr two => ?_⟩
  all_goals
    have b := f.bal v vr
    have t := K.most v
    rw [sites_at]
    by_cases s : S v
    · rw [if_pos s]; omega
    · rw [if_neg s]; have := K.few v vr s; omega

open Classical in
/-- **The general payment.** `T` pays along `β`, the even sites in `F` are paid by their reserves, and `n0`, `k0` are extra arcs. -/
theorem Loan.settled (K : Loan G r A B X Q S E z) {X' : Board V} (x0 : X' r = 0) (f : Flow G r X' m) {T F : V → Prop} {β : V → V} {n0 k0 : Arcs V}
    (hT : ∀ x, T x → 0 < m x (β x) ∧ β x ≠ r) (hF : ∀ b, F b → E b)
    (edge : ∀ a b, 0 < n0 a b → G.adj a b) (stop : ∀ b, n0 r b = 0)
    (part : ∀ a b, sendTo T β a b + k0 a b ≤ m a b + n0 a b) (kr : into G k0 r = 0)
    (ok : ∀ v, v ≠ r →
      4 * (outOf G m v + (sites G (fun w => F w ∧ v = z w) + outOf G n0 v)) +
          (sites G (fun a => T a ∧ v = β a) + (if F v then 1 else 0) + into G k0 v) ≤
        2 * A v + B v + 2 * (into G m v + ((if F v then 1 else 0) + into G n0 v)) +
          2 * ((if T v then 1 else 0) + sites G (fun w => F w ∧ v = z w) + outOf G k0 v) ∧
      2 * (outOf G m v + (sites G (fun w => F w ∧ v = z w) + outOf G n0 v)) +
          2 * ((if T v then 1 else 0) + sites G (fun w => F w ∧ v = z w) + outOf G k0 v) ≤
        A v + 2 * B v + (into G m v + ((if F v then 1 else 0) + into G n0 v)) +
          (sites G (fun a => T a ∧ v = β a) + (if F v then 1 else 0) + into G k0 v)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  refine pay (n:=addArcs (drawn F z) n0) (k:=addArcs (addArcs (sendTo T β) (drawn F z)) k0) f
    (by have := f.hit; omega) (edge_add ?_ edge) (stop_add ?_ stop) ?_ ?_ ?_ ?_
  · intro a b h
    unfold drawn at h
    split at h
    · next q => rw [q.2]; exact (K.res b (hF b q.1)).2.2.1
    · omega
  · intro b; unfold drawn; exact if_neg fun q => (K.res b (hF b q.1)).1 q.2.symm
  · intro a b; have := part a b; simp only [addArcs]; omega
  · rw [into_addArcs,into_addArcs,kr,send_into,draw_into,if_neg fun q => (K.even r (hF r q)).1 rfl]
    have : sites G (fun a => T a ∧ r = β a) = 0 := by
      apply Nat.eq_zero_of_not_pos; intro p
      obtain ⟨a,ta,q⟩ := sites_some p
      exact (hT a ta).2 q.symm
    omega
  · intro v vr
    rw [into_addArcs,into_addArcs,into_addArcs,outOf_addArcs,outOf_addArcs,outOf_addArcs,send_into,draw_into,send_out,draw_out]
    exact (ok v vr).1
  · intro v vr
    rw [into_addArcs,into_addArcs,into_addArcs,outOf_addArcs,outOf_addArcs,outOf_addArcs,send_into,draw_into,send_out,draw_out]
    exact (ok v vr).2

/-- What a reserve may owe. -/
theorem Loan.duty_le (K : Loan G r A B X Q S E z) {F : V → Prop} (hF : ∀ b, F b → E b) (v : V) :
    sites G (fun w => F w ∧ v = z w) ≤ 1 :=
  sites_le_one fun a b h h' => K.inj a b (hF a h.1) (hF b h'.1) (h.2.symm.trans h'.2)

open Classical in
/-- **One site.** A site that takes at most one unit, and has a paid even donor pile if it takes one, stays balanced. -/
theorem Loan.site (K : Loan G r A B X Q S E z) {v : V} (b : 2 * outOf G m v ≤ X v + into G m v) {F T : V → Prop}
    (hF : ∀ b, F b → E b) (hT : ∀ v, T v ↔ Q v ∧ 2 * outOf G m v = 3 + into G m v) (vr : v ≠ r) {u : Nat} (one : u ≤ 1)
    (paid : 1 ≤ u → B v % 2 = 1 ∨ F v) :
    4 * (outOf G m v + sites G (fun w => F w ∧ v = z w)) + (u + (if F v then 1 else 0)) ≤
        2 * A v + B v + 2 * (into G m v + (if F v then 1 else 0)) +
          2 * ((if T v then 1 else 0) + sites G (fun w => F w ∧ v = z w)) ∧
      2 * (outOf G m v + sites G (fun w => F w ∧ v = z w)) +
          2 * ((if T v then 1 else 0) + sites G (fun w => F w ∧ v = z w)) ≤
        A v + 2 * B v + (into G m v + (if F v then 1 else 0)) + (u + (if F v then 1 else 0)) := by
  have d := K.duty_le hF v
  by_cases q : Q v
  · obtain ⟨_,_,x3,five,three,odd⟩ := K.debt v q
    have nf : ¬ F v := fun h => by have := (K.even v (hF v h)).2; omega
    have d0 : sites G (fun w => F w ∧ v = z w) = 0 := by
      apply Nat.eq_zero_of_not_pos; intro p
      obtain ⟨w,h,e⟩ := sites_some p
      exact (K.res w (hF w h)).2.1 (e ▸ q)
    rw [d0,if_neg nf]
    by_cases t : T v
    · have := ((hT v).1 t).2
      rw [if_pos t]; omega
    · have : ¬ 2 * outOf G m v = 3 + into G m v := fun h => t ((hT v).2 ⟨q,h⟩)
      rw [if_neg t]; omega
  · have nt : ¬ T v := fun t => q ((hT v).1 t).1
    have k := K.keep v vr q
    rw [if_neg nt]
    by_cases p : 1 ≤ sites G (fun w => F w ∧ v = z w)
    · obtain ⟨w,h,e⟩ := sites_some p
      obtain ⟨_,_,_,odd,three,_,low⟩ := K.res w (hF w h)
      rw [← e] at odd three low
      have nf : ¬ F v := fun h => by have := (K.even v (hF v h)).2; omega
      rw [if_neg nf]; omega
    · by_cases h : F v
      · rw [if_pos h]; omega
      · rw [if_neg h]
        by_cases w : 1 ≤ u
        · have := (paid w).resolve_right h; omega
        · omega

open Classical in
/-- The tight debts pay different sites. -/
theorem Loan.apart (K : Loan G r A B X Q S E z) (f : Flow G r X m) {T : V → Prop}
    (hT : ∀ v, T v ↔ Q v ∧ 2 * outOf G m v = 3 + into G m v) {β : V → V} (arc : ∀ x, T x → 0 < m x (β x))
    (inj : ∀ x y, T x → T y → β x = β y → x = y) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have to : ∀ x, T x → β x ≠ r ∧ (B (β x) % 2 = 1 ∨ E (β x)) := fun x t =>
    K.to x _ (.inl ((hT x).1 t).1) (f.adj _ _ (arc x t))
  refine K.settled K.xr f (T:=T) (F:=fun w => E w ∧ ∃ x, T x ∧ w = β x) (β:=β) (n0:=fun _ _ => 0) (k0:=fun _ _ => 0)
    (fun x t => ⟨arc x t,(to x t).1⟩) (fun b h => h.1) (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun _ => rfl) ?_ (into_blank r) ?_
  · intro a b; unfold sendTo; split
    · next q => rw [q.2]; have := arc a q.1; omega
    · omega
  · intro v vr
    have one : sites G (fun a => T a ∧ v = β a) ≤ 1 :=
      sites_le_one fun a b h h' => inj a b h.1 h'.1 (h.2.symm.trans h'.2)
    have s := K.site (f.bal v vr) (F:=fun w => E w ∧ ∃ x, T x ∧ w = β x) (fun b h => h.1) hT vr one (fun p => by
      obtain ⟨a,t,e⟩ := sites_some p
      rcases (to a t).2 with o | o
      · exact .inl (e ▸ o)
      · exact .inr ⟨e ▸ o,a,t,e⟩)
    rw [out_blank,into_blank]
    constructor
    · have := s.1; omega
    · have := s.2; omega
end Seven
#print axioms Seven.Loan.apart
