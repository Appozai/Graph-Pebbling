import Grow
/- Crowded boards, whole theorem: large balls of radius `k` plus degree about 4^k force two-pebbling. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law
namespace Grow
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {B : Board V}

/-- `m` pairs next to `v` are moved onto `v`, changing at most `m` other sites. -/
theorem pull (v : V) : ∀ (m : Nat) (B : Board V),
    m ≤ (open Classical in total G.verts fun a => if G.adj a v then B a / 2 else 0) →
    ∃ (E : Board V) (F : V → Prop), Reach G B E ∧ B v + m ≤ E v ∧ sites G F ≤ m ∧ ∀ x, ¬ F x → x ≠ v → E x = B x := by
  classical
  intro m
  induction m with
  | zero => exact fun B _ => ⟨B, fun _ => False, .refl _, Nat.le_refl _,
      Nat.le_of_eq (total_zero_of_all_zero fun v _ => by simp), fun _ _ _ => rfl⟩
  | succ m ih =>
    intro B le
    obtain ⟨a, av, a2⟩ : ∃ a, G.adj a v ∧ 2 ≤ B a := by
      apply Classical.byContradiction; intro no
      have : (total G.verts fun a => if G.adj a v then B a / 2 else 0) = 0 := total_zero_of_all_zero fun a _ => by
        by_cases k : G.adj a v
        · have : ¬ 2 ≤ B a := fun j => no ⟨a, k, j⟩
          rw [ite_eq_left k]; omega
        · rw [ite_eq_right k]
      omega
    have ne : a ≠ v := fun i => G.irrefl v (by rw [i] at av; exact av)
    have c1 : ∀ x, Cut.mv a v B x = if x = a then B a - 2 else if x = v then B v + 1 else B x := fun x => by
      unfold Cut.mv
      by_cases i : x = a
      · subst i; simp [ne]
      · by_cases j : x = v
        · subst j; simp [i]
        · simp [i, j]
    have keep : (total G.verts fun x => if G.adj x v then B x / 2 else 0) ≤
        (total G.verts fun x => if G.adj x v then Cut.mv a v B x / 2 else 0) + 1 := by
      rw [← total_ite_eq G.nodup (G.complete a) 1, ← total_add]
      refine total_le_total fun x _ => ?_
      by_cases k : G.adj x v
      · rw [ite_eq_left k, ite_eq_left k, c1]
        have xv : x ≠ v := fun i => G.irrefl v (by rw [i] at k; exact k)
        by_cases i : x = a
        · subst i; simp; omega
        · simp [i, Ne.symm i, xv]
      · rw [ite_eq_right k]; exact Nat.zero_le _
    obtain ⟨E, F, re, ev, sf, same⟩ := ih (Cut.mv a v B) (by omega)
    refine ⟨E, fun x => F x ∨ x = a, reach_trans (reach_step (Cut.mv_step av a2)) re, ?_, ?_, fun x i j => ?_⟩
    · rw [c1] at ev; simp [Ne.symm ne] at ev; omega
    · have := sites_or (G := G) F fun x => x = a
      rw [sites_eq] at this; omega
    · rw [same x (fun k => i (.inl k)) j, c1]; simp [show x ≠ a from fun k => i (.inr k), j]

/-- A pile walks along a path; only its own site pays. -/
theorem push : ∀ {v t : V} {j : Nat}, WalkLen G v t j → ∀ (M : Nat) (E : Board V), M * 2 ^ j ≤ E v →
    ∃ E1 : Board V, Reach G E E1 ∧ M ≤ E1 t ∧ (∀ x, x ≠ v → E x ≤ E1 x) ∧ E v ≤ E1 v + M * 2 ^ j := by
  intro v t j w
  induction w with
  | refl a => exact fun M E l => ⟨E, .refl _, by simpa using l, fun _ _ => Nat.le_refl _, Nat.le_add_right _ _⟩
  | @step a b c j e _ ih =>
    intro M E l
    have ab : a ≠ b := fun i => G.irrefl a (by rw [← i] at e; exact e)
    have many : ∀ i (E : Board V), 2 * i ≤ E a → ∃ E1 : Board V, Reach G E E1 ∧ E b + i ≤ E1 b ∧
        (∀ x, x ≠ a → E x ≤ E1 x) ∧ E a ≤ E1 a + 2 * i := by
      intro i
      induction i with
      | zero => exact fun E _ => ⟨E, .refl _, Nat.le_refl _, fun _ _ => Nat.le_refl _, Nat.le_refl _⟩
      | succ i ih =>
        intro E l
        have c1 : ∀ x, Cut.mv a b E x = if x = a then E a - 2 else if x = b then E b + 1 else E x := fun x => by
          unfold Cut.mv
          by_cases i : x = a
          · subst i; simp [ab]
          · by_cases j : x = b
            · subst j; simp [i]
            · simp [i, j]
        obtain ⟨E1, re, eb, ex, ea⟩ := ih (Cut.mv a b E) (by rw [c1]; simp; omega)
        refine ⟨E1, reach_trans (reach_step (Cut.mv_step e (by omega))) re, ?_, fun x n => ?_, ?_⟩
        · rw [c1] at eb; simp [Ne.symm ab] at eb; omega
        · refine Nat.le_trans ?_ (ex x n)
          rw [c1]; simp only [n, ite_false]; split
          · rename_i i; subst i; omega
          · exact Nat.le_refl _
        · rw [c1] at ea; simp at ea; omega
    have pw : M * 2 ^ (j+1) = 2 * (M * 2 ^ j) := by rw [Nat.pow_succ]; ac_rfl
    obtain ⟨E1, r1, b1, x1, a1⟩ := many (M * 2 ^ j) E (by omega)
    obtain ⟨E2, r2, t2, x2, b2⟩ := ih M E1 (by omega)
    refine ⟨E2, reach_trans r1 r2, t2, fun x n => ?_, ?_⟩
    · by_cases k : x = b
      · subst k; omega
      · exact Nat.le_trans (x1 x n) (x2 x k)
    · have := x2 a ab; omega

/-- The degree the crowded argument asks for: about `128 * (D+1)^2 * 4^k`. -/
def gate (D k : Nat) : Nat := 16 * ((D+1) * ((8 * ((D+1) * 2 ^ k) + 2) * 2 ^ k))

theorem n4 {b K X d : Nat} (b2 : 2 ≤ b) (K1 : 1 ≤ K) (hX : X = (8 * (b * K) + 2) * K) (deg : 16 * (b * X) ≤ d) :
    4 * (b * (X + 1 + 2 * K * (2 * b))) ≤ d ∧ 3 * (8 * (b * K) + 2 * K) ≤ 2 * d ∧ 8 * (b * K) + 2 * K ≤ d ∧
      4 * (b * (2 * K * (2 * b))) ≤ d := by
  have e1 : b * (2 * K * (2 * b)) = b * (4 * (b * K)) := by rw [show 2 * K * (2 * b) = 2 * 2 * (b * K) by ac_rfl]
  have x1 : 8 * (b * K) + 2 ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ K1
  have x2 := Nat.mul_le_mul_left b x1
  have x3 : b * K * 1 ≤ b * (b * K) := by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_left _ (by omega)
  have x4 : 2 * K ≤ b * K := Nat.mul_le_mul_right _ b2
  have x5 : b * (8 * (b * K) + 2) = 8 * (b * (b * K)) + 2 * b := by rw [Nat.mul_add, Nat.mul_left_comm]; omega
  have x6 : b * (X + 1 + 2 * K * (2 * b)) = b * X + b + b * (4 * (b * K)) := by rw [Nat.mul_add, Nat.mul_add, e1, Nat.mul_one]
  have x7 : b * (4 * (b * K)) = 4 * (b * (b * K)) := Nat.mul_left_comm _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **Crowded boards win.** If balls of radius `k` are larger than `16 (D+1) 4^D` and the degree is at least
`gate D k` (about 4^k), the graph has two-pebbling. -/
theorem crowd (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D) {k : Nat}
    (big : 16 * ((D+1) * 4 ^ D) ≤ ball c k r) (deg : gate D k ≤ sites G (G.adj r)) : HasGlobal2PP G c := by
  classical
  refine (one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => ?_
  obtain ⟨d, hd⟩ : ∃ d, d = sites G (G.adj r) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = D + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ k := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; exact Nat.pow_pos (by decide)
  obtain ⟨X, hX⟩ : ∃ X, X = (8 * (b * K) + 2) * K := ⟨_, rfl⟩
  have dg : 16 * (b * X) ≤ d := by rw [hX, hb, hK, hd]; exact deg
  obtain ⟨s1, s2, s3, s4⟩ := n4 (by omega) K1 hX dg
  let Z := fun v => B v = 0
  obtain ⟨z, hz⟩ : ∃ z, z = sites G Z := ⟨_, rfl⟩
  have z0 : zeroCount G B = z := by rw [hz]; exact Cut.zeros G B
  have few := few_holes c tr le sc bad
  have wid : TenAtoms.width G r ≤ d + 1 := by
    have := sites_or (G := G) (fun v => v = r) (G.adj r)
    rw [sites_eq] at this
    show sites G (fun u => u = r ∨ G.adj r u) ≤ _
    omega
  have wid' : d ≤ TenAtoms.width G r := by rw [hd]; exact sites_mono fun _ i => .inr i
  have wn := TenNext.width_le_order G r
  have zlow : 8 * (b * K) + 2 * K ≤ z + 1 := by
    have : 8 * (b * K) + 2 * K - 1 ≤ z := by
      rw [← z0]
      exact (TenNext.ordinary_holes c (TenAtoms.connected_of_width c tr (by omega) (by omega)) sc bad).1
    omega
  have above : z < pairSum G B := by
    have a := Middle.score_pairs (H := G) B
    have s := support_zero_sum G B
    have o := Chain.order_le G c r
    unfold score at a
    have : piRooted G c r 1 ≤ piK G c 1 := piRooted_le_piK G c r 1
    omega
  have rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d := fun v => ⟨_, le v r, (Prepub.Demand.metric c v r).1⟩
  obtain ⟨S, h, h0, aut, bal⟩ := balanced tr
  obtain ⟨p, rt⟩ := routes rad
  have n0 : 0 < G.order := order_pos G r
  have bK : 1 ≤ b * K := Nat.mul_pos (by omega) K1
  have dga : ∀ a, sites G (G.adj a) = d := fun a => (same_degree tr a).trans hd.symm
  have pos : 0 < G.order * (h * d) := Nat.mul_pos n0 (Nat.mul_pos h0 (by omega))
  have big' : 8 * ((D+1) * sites G Z) < ball c k r := by
    refine Nat.lt_of_lt_of_le ?_ big
    rw [← hz, ← hb]
    have := Nat.mul_lt_mul_of_pos_left (show z < 2 * 4 ^ D by omega) (show 0 < b by omega)
    rw [Nat.mul_left_comm] at this; omega
  have near := good_near (p := p) bal c tr dga pos Z big'
  -- a target near the root
  obtain ⟨t, tk, tg⟩ := near r
  have stop : ∀ {T : Nat}, Delivers G B t T → T < 2 * K := fun {T} hT => by
    have a := capped c bad t T hT
    have b := Nat.pow_le_pow_right (show 0 < 2 by decide) tk
    rw [← hK] at b; omega
  by_cases top : ∀ v, (total G.verts fun a => if G.adj a v then B a / 2 else 0) ≤ X
  · -- pairs are spread out
    let Q := fun w => 8 * blocked G S r p D Z w ≤ G.order * (h * d)
    have badw : 2 * (total G.verts fun w => if Q w then 0 else B w / 2) ≤ z := by
      have l := load (G := G) (r := r) (p := p) (D := D) bal Z (fun a => B a / 2) X top
      rw [← hb, ← hz] at l
      refine n3 (X := X) (b := b) (n := G.order) (h := h) (d := d) ?_ rfl dg (Nat.le_trans ?_ (Nat.mul_le_mul_left 8 l))
      · refine Nat.mul_pos ?_ (Nat.mul_pos (by omega) (Nat.mul_pos n0 h0))
        rw [hX]; exact Nat.mul_pos (by omega) K1
      · rw [← scale_right, ← total_scale_left]
        refine total_le_total fun w _ => ?_
        by_cases k : Q w
        · rw [ite_eq_left k, Nat.zero_mul]; exact Nat.zero_le _
        · rw [ite_eq_right k, Nat.mul_left_comm 8 (B w / 2)]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_le k))
    have cap := stop ⟨B, .refl _, Nat.le_refl _⟩
    have good : pairSum G B ≤ (total G.verts fun v => if Q v ∧ v ≠ t then B v / 2 else 0) +
        (total G.verts fun w => if Q w then 0 else B w / 2) + B t / 2 := by
      rw [← total_ite_eq G.nodup (G.complete t) (B t / 2), ← total_add, ← total_add]
      refine total_le_total fun v _ => ?_
      by_cases k : Q v
      · by_cases e : v = t
        · subst e; simp
        · simp [k, e]
      · simp [k]
    have win : Delivers G B t (2 * K) := by
      refine core (F0 := fun _ => False) (Q := Q) bal aut rt dga pos (fun v e => .inl e) tg (fun w q => q) ?_ ?_
      · rw [show sites G (fun _ : V => False) = 0 from total_zero_of_all_zero fun v _ => by simp, Nat.zero_add, ← hb]
        exact s4
      · rw [← hb, show 2 * K * (2 * b) = 2 * 2 * (b * K) by ac_rfl]; omega
    have := stop win
    omega
  · -- one vertex has many pairs next to it
    obtain ⟨v, hv⟩ : ∃ v, X < total G.verts fun a => if G.adj a v then B a / 2 else 0 :=
      Classical.byContradiction fun no => top fun v => Nat.le_of_not_lt fun l => no ⟨v, l⟩
    obtain ⟨E, F, re, ev, sf, same⟩ := pull (G := G) v X B (Nat.le_of_lt hv)
    obtain ⟨u, uk, ug⟩ := near v
    obtain ⟨E1, r1, u1, x1, _⟩ := push (Prepub.Demand.metric c v u).1 (8 * (b * K) + 2) E (by
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) uk)) ?_
      rw [← hK, ← hX]; omega)
    have rr := reach_trans re r1
    by_cases ut : u = t
    · subst ut
      have := stop ⟨E1, rr, u1⟩
      have : K ≤ b * K := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have win : Delivers G E1 t (2 * K) := by
      refine core (Z := Z) (F0 := fun x => F x ∨ x = v) (Q := fun w => w = u) bal aut rt dga pos (fun x e => ?_) tg
        (fun w q => by rw [q]; exact ug) ?_ ?_
      · by_cases f : F x
        · exact .inr (.inl f)
        by_cases i : x = v
        · exact .inr (.inr i)
        have := x1 x i
        rw [same x f i] at this
        exact .inl (show B x = 0 by omega)
      · have := sites_or (G := G) F fun x => x = v
        rw [sites_eq] at this
        rw [← hb]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) _))) s1
      · refine Nat.lt_of_lt_of_le ?_ (le_total_of_mem (f := fun v => if v = u ∧ v ≠ t then E1 v / 2 else 0) (G.complete u))
        rw [← hb, show 2 * K * (2 * b) = 2 * 2 * (b * K) by ac_rfl]
        simp only [ne_eq, ut, not_false_eq_true, and_self, ite_true]; omega
    obtain ⟨T, rt', tt⟩ := win
    have := stop ⟨T, reach_trans rr rt', tt⟩
    omega
end Grow
#print axioms Grow.crowd
