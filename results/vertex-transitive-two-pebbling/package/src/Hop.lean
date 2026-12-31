import CutClose
import Sparse
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Hop
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w q a b j l : V} {B : Board V} {F : TokenFrame G r} {n : Nat}

theorem some_of {P : V → Prop} (h : 1 ≤ sites G P) : ∃ v, P v := by
  classical
  apply Classical.byContradiction; intro no
  have : sites G P = 0 := total_zero_of_all_zero fun v _ => ite_eq_right fun p => no ⟨v, p⟩
  omega

theorem less_one (P : V → Prop) (a : V) : sites G P ≤ sites G (fun v => P v ∧ v ≠ a) + 1 := by
  rw [← sites_eq (G := G) a]
  refine Nat.le_trans (sites_mono fun v p => ?_) (sites_or _ _)
  by_cases e : v = a
  · exact .inr e
  · exact .inl ⟨p, e⟩

theorem drop {P : V → Prop} (h : P a) : sites G (fun v => P v ∧ v ≠ a) + 1 ≤ sites G P := by
  classical
  rw [← sites_eq (G := G) a]
  unfold sites
  rw [← total_add]
  apply total_le_total; intro v _
  by_cases e : v = a
  · subst e; simp [h]
  · by_cases p : P v <;> simp [e, p]

/-- **Regenerating hop.** Four pebbles put one on any site two steps away; the occupied site between keeps its pebble. -/
theorem hop4 (xw : G.adj x w) (wq : G.adj w q) (ne : x ≠ q) (bx : 4 ≤ B x) (bw : 1 ≤ B w) :
    CoversDist G B (fun v => if v = q then B v + 1 else if v = x then B v - 4 else B v) := by
  have xw' : x ≠ w := diff xw
  have wq' : w ≠ q := diff wq
  obtain ⟨C, s, c1, c2, c3⟩ := EccTwo.push xw (by omega : 2 ≤ B x)
  obtain ⟨D, t, d1, d2, d3⟩ := EccTwo.push (B := C) xw (by omega : 2 ≤ C x)
  obtain ⟨E, k, e1, e2, e3⟩ := EccTwo.push (B := D) wq (by omega : 2 ≤ D w)
  refine ⟨E, .tail (.tail (.tail (.refl _) s) t) k, fun v => ?_⟩
  show (if v = q then B v + 1 else if v = x then B v - 4 else B v) ≤ E v
  by_cases i : v = q
  · subst i; rw [ite_eq_left rfl, e2, d3 _ (Ne.symm ne) (Ne.symm wq'), c3 _ (Ne.symm ne) (Ne.symm wq')]; exact Nat.le_refl _
  rw [ite_eq_right i]
  by_cases i' : v = x
  · subst i'; rw [ite_eq_left rfl, e3 _ xw' i]; omega
  rw [ite_eq_right i']
  by_cases i2 : v = w
  · subst i2; omega
  · rw [e3 _ i2 i, d3 _ i' i2, c3 _ i' i2]; exact Nat.le_refl _

/-- Two hops onto one site. -/
theorem pair_hop (ab : a ≠ b) (aq : a ≠ q) (bq : b ≠ q) (ba : 4 ≤ B a) (bb : 4 ≤ B b)
    (au : G.adj a u) (uq : G.adj u q) (bu : 1 ≤ B u) (bw : G.adj b w) (wq : G.adj w q) (pw : 1 ≤ B w) (wa : w ≠ a) :
    ∃ C, CoversDist G B C ∧ ∀ v, v ≠ a → v ≠ b → B v + (if v = q then 2 else 0) ≤ C v := by
  refine ⟨_, Odd.covers_trans (hop4 au uq aq ba bu) (hop4 bw wq bq ?_ ?_), fun v va vb => ?_⟩
  · simp only [ite_eq_right bq, ite_eq_right (Ne.symm ab)]; exact bb
  · simp only [ite_eq_right (diff wq), ite_eq_right wa]; exact pw
  · by_cases i : v = q
    · simp only [ite_eq_left i]; omega
    · simp only [ite_eq_right i, ite_eq_right va, ite_eq_right vb]; omega

/-- Two disjoint wins after some moves. -/
theorem win_of {C W W' : Board V} (cv : CoversDist G B C) (s : Solves G W r) (t : Solves G W' r)
    (le : ∀ v, W v + W' v ≤ C v) : Delivers G B r 2 :=
  Linked.covers_delivers cv (delivers_mono G (fun v => le v) (delivers_plus (i := 1) (j := 1) s t))

/-! ### Sharper row count -/

open Classical in
/-- What an empty middle with two arrivals falls short of. -/
noncomputable def slk (F : TokenFrame G r) (B : Board V) (y : V) : Nat :=
  if F.Big B y ∧ B y = 0 then 4 - loadAt F B y else 0

open Classical in
theorem row_soft (h : AtGate.Expensive G r B) (p : Packed G B) (F : TokenFrame G r) (m : Mid G r y) :
    B y + (if 0 < B y then 1 else 0) + loadAt F B y + (if Leak F B y then 1 else 0) + slk F B y ≤
    2 + 2*(if F.Big B y then 1 else 0) + (if Hot F B y then 1 else 0) + (if Red F B y then 1 else 0) := by
  have k := AtGate.row_bound h p F m
  unfold slk
  by_cases e : F.Big B y ∧ B y = 0
  · have low := light_sum p F e.2
    have t := F.rest_le h.co m
    have eq := F.rest_mid B m
    have two := e.1.2
    have nl : ¬ Leak F B y := fun i => by
      rcases i.2 with o | o
      · exact TokenFrame.not_outer_of_mid m o
      · have := o.2; omega
    rw [ite_eq_left e, ite_eq_right nl, ite_eq_left e.1, e.2]
    simp only [Nat.lt_irrefl, ite_false]
    omega
  · rw [ite_eq_right e]; exact k

open Classical in
theorem pressure (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (high : 2*G.order + 1 ≤ mass G B + supportSize G B) (F : TokenFrame G r) :
    sites G (Leak F B) + 3 + mass G (slk F B) + 2*(sites G (Cut.Gate G r B) - sites G (F.Big B)) ≤ sites G (Hot F B) ∧
    sites G (F.Big B) ≤ sites G (Cut.Gate G r B) := by
  let Gt := Cut.Gate G r B
  let out := fun v => if Outer G r v then B v - 1 else 0
  have go : mass G (loadAt F B) = mass G out := Seven.push (G:=G) G.verts F.a (Outer G r) (fun v => B v - 1)
  have pay : sites G (F.Big B) ≤ sites G Gt := by
    apply inject_sites (fun x v => F.z x = v)
    · intro x b
      obtain ⟨e,n⟩ := F.mid _ b.1
      exact ⟨F.z x,⟨n,F.big_nbr h.co b e n⟩,rfl⟩
    intro x y w a b e f
    exact F.z_inj h.co a b (e.trans f.symm)
  have totalBound : mass G B + supportSize G B + mass G (loadAt F B) + sites G (Leak F B) + mass G (slk F B) +
      mass G (single r 2) + 2*sites G Gt ≤ 2*mass G (fun _ => 1) + mass G out +
      2*sites G (F.Big B) + sites G (Hot F B) + sites G (Red F B) := by
    rw [support_count]
    unfold mass sites
    simp only [← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    have off : ¬ Mid G r v → loadAt F B v = 0 := by
      intro n
      apply total_zero_of_all_zero
      intro x _
      exact ite_eq_right fun f : Outer G r x ∧ F.a x = v => n (f.2 ▸ (F.outer x f.1).2)
    simp only [Gt,Cut.Gate,out,single]
    by_cases m : Mid G r v
    · have a := row_soft h p F m
      rw [ite_eq_right m.1,ite_eq_right (fun t : G.adj v r ∧ B v = 0 => m.2.1 t.1)]
      omega
    have ns : slk F B v = 0 := ite_eq_right fun t => m t.1.1
    rw [off m, ns]
    by_cases o : Outer G r v
    · rw [ite_eq_right o.1,ite_eq_right (fun t : G.adj v r ∧ B v = 0 => o.2.1 t.1),ite_eq_left o]
      by_cases l : Leak F B v
      · rw [ite_eq_left l,l.1]; simp <;> omega
      rw [ite_eq_right l]; split <;> omega
    have nl : ¬ Leak F B v := fun t => m (t.2.resolve_left o).1
    rw [ite_eq_right nl,ite_eq_right o]
    by_cases e : v=r
    · subst v; simp [costly_root h.co,G.irrefl] <;> omega
    have near := near_of e o m
    have low := TokenFrame.near_le h.co near
    rw [ite_eq_right e]
    simp only [near,true_and]
    split <;> split <;> omega
  rw [mass_single,show mass G (fun _ => 1) = G.order from Seven.total_one] at totalBound
  refine ⟨?_, pay⟩
  change sites G (Leak F B) + 3 + mass G (slk F B) + 2*(sites G Gt - sites G (F.Big B)) ≤ _
  by_cases existsRed : ∃ y, Red F B y
  · obtain ⟨y,t⟩ := existsRed
    have a : sites G (Hot F B) ≤ 1 := by
      rw [← sites_eq (G:=G) y]
      exact sites_mono fun _ j => AtGate.lone_red h p t diam j
    have b : sites G (Red F B) ≤ sites G (Hot F B) := sites_mono fun _ i => i.1
    omega
  have red : sites G (Red F B) = 0 := total_zero_of_all_zero fun v _ => ite_eq_right fun f => existsRed ⟨v,f⟩
  omega

/-- One empty middle with two arrivals already pays one. -/
theorem slk_pos (h : AtGate.Expensive G r B) (p : Packed G B) (big : F.Big B y) (zero : B y = 0) :
    4 - F.got B y ≤ mass G (slk F B) ∧ 1 ≤ 4 - F.got B y := by
  classical
  have low := light_sum p F zero
  have t := F.rest_le h.co big.1
  have eq := F.rest_mid B big.1
  have one : slk F B y ≤ mass G (slk F B) := by
    rw [← mass_single G y (slk F B y)]
    refine total_le_total fun v _ => ?_
    by_cases i : v = y
    · subst i; simp [single]
    · simp [single, i]
  have : slk F B y = 4 - loadAt F B y := ite_eq_left ⟨big, zero⟩
  omega
end Hop
