import Odd
/- A lower bound that sees every way into the root at once, and the odd cycles. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Root Middle Far
namespace Odd
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {H : Graph V} {r : V}

def weigh (H : Graph V) (w : V → Nat) (B : Board V) : Nat := total H.verts fun v => B v * w v

theorem weigh_add (w : V → Nat) (A B : Board V) : weigh H w (addBoard A B) = weigh H w A + weigh H w B := by
  unfold weigh; rw [← total_add]; apply total_congr; intro v _; exact Nat.add_mul _ _ _

theorem weigh_single (w : V → Nat) (v : V) (k : Nat) : weigh H w (single v k) = k * w v := by
  refine Eq.trans (total_congr fun x _ => ?_) (total_ite_eq H.nodup (H.complete v) (k * w v))
  by_cases e : x = v
  · subst e; simp [single]
  · simp [single, e]

/-- **Several weights at once.** Each weight at most doubles along an edge that does not enter the root, and
each edge into the root is guarded by some weight. A board light for all of them cannot reach the root. -/
theorem guarded {I : Type} (w : I → V → Nat) (T : Nat)
    (step : ∀ i u v, H.adj u v → v ≠ r → w i v ≤ 2 * w i u) (enter : ∀ u, H.adj u r → ∃ i, T ≤ 2 * w i u)
    {B : Board V} (z : B r = 0) (low : ∀ i, weigh H (w i) B < T) : ¬ Delivers H B r 1 := by
  have inv : ∀ {A E : Board V}, Reach H A E → A r = 0 → (∀ i, weigh H (w i) A < T) →
      E r = 0 ∧ ∀ i, weigh H (w i) E < T := by
    intro A E h
    induction h with
    | refl => exact fun a b => ⟨a, b⟩
    | @tail C E _ s ih =>
      intro a b
      obtain ⟨c0, cl⟩ := ih a b
      obtain ⟨u, v, uv, two, hu, hv, rest⟩ := s
      have ne : u ≠ v := fun e => H.irrefl u (by rw [← e] at uv; exact uv)
      let R : Board V := fun x => if x = u then C u - 2 else C x
      have ec : C = addBoard R (single u 2) := by
        funext x; by_cases i : x = u
        · subst i; simp [R, addBoard, single]; omega
        · simp [R, addBoard, single, i]
      have ee : E = addBoard R (single v 1) := by
        funext x; by_cases i : x = u
        · subst i; simp [R, addBoard, single, ne]; omega
        · by_cases j : x = v
          · subst j; simp [R, addBoard, single, i]; omega
          · simp [R, addBoard, single, i, j]; exact rest x i j
      have wc : ∀ i, weigh H (w i) C = weigh H (w i) R + 2 * w i u := fun i => by
        rw [← weigh_single, ← weigh_add, ← ec]
      have we : ∀ i, weigh H (w i) E = weigh H (w i) R + 1 * w i v := fun i => by
        rw [← weigh_single, ← weigh_add, ← ee]
      have vr : v ≠ r := fun e => by
        subst e
        obtain ⟨i, h⟩ := enter u uv
        have := cl i; rw [wc i] at this; omega
      refine ⟨?_, fun i => ?_⟩
      · by_cases i : r = u
        · subst i; omega
        · rw [rest r i (Ne.symm vr)]; exact c0
      · have := cl i; have := step i u v uv vr
        rw [we i]; rw [wc i] at *; omega
  rintro ⟨E, h, one⟩
  have := (inv h z low).1
  omega

theorem mod3 : ∀ k, 2 ^ k % 3 ≠ 0
  | 0 => by decide
  | k + 1 => by have := mod3 k; rw [Nat.pow_succ]; omega

/-- Weights of the two ways round. -/
def way (k : Nat) : Bool → Fin (2*k+3+2) → Nat
  | true, v => 2 ^ (2*k+5 - v.1)
  | false, v => if v.1 = 0 then 2 ^ (2*k+5) else 2 ^ v.1

theorem pow_le {a b : Nat} (h : a ≤ b + 1) : 2 ^ a ≤ 2 * 2 ^ b := by
  rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) h

/-- The cycle on `2k+5` vertices has price at least `2 * (2^(k+3) / 3) + 1`. -/
theorem odd_low (k : Nat) : 2 * (2 ^ (k+3) / 3) + 1 ≤ piK (Ring (2*k+3)) (ring_connected _) 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (k+3) / 3 := ⟨_, rfl⟩
  have m3 : 3 * m < 2 ^ (k+3) := by have := mod3 (k+3); omega
  let x : Fin (2*k+3+2) := ⟨k+2, by omega⟩
  let y : Fin (2*k+3+2) := ⟨k+3, by omega⟩
  let B : Board (Fin (2*k+3+2)) := addBoard (single x m) (single y m)
  have T : 2 ^ (2*k+5) = 2 ^ (k+3) * 2 ^ (k+2) := by rw [← Nat.pow_add]; congr 1; omega
  have pp : 2 ^ (k+3) = 2 * 2 ^ (k+2) := by rw [Nat.pow_succ]; omega
  have light : m * 2 ^ (k+3) + m * 2 ^ (k+2) < 2 ^ (2*k+5) := by
    rw [T]
    have : m * 2 ^ (k+3) + m * 2 ^ (k+2) = 3 * m * 2 ^ (k+2) := by
      rw [pp, ← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
    rw [this]; exact Nat.mul_lt_mul_of_pos_right m3 (Nat.pow_pos (by omega))
  have no := guarded (H := Ring (2*k+3)) (r := ⟨0, by omega⟩) (way k) (2 ^ (2*k+5))
    (fun i u v a n => by
      have n : v.1 ≠ 0 := fun e => n (Fin.ext e)
      have hu := u.2; have hv := v.2
      have c : v.1 = u.1 + 1 ∨ u.1 = v.1 + 1 ∨ u.1 = 0 := by
        rcases a with a | a
        · have := congrArg Fin.val a; rw [nxt_val] at this; split at this <;> omega
        · have := congrArg Fin.val a; rw [nxt_val] at this; split at this <;> omega
      cases i
      · simp only [way, n, if_false]
        split
        · exact pow_le (by omega)
        · exact pow_le (by omega)
      · exact pow_le (by omega))
    (fun u a => by
      have hu := u.2
      have c : u.1 = 1 ∨ u.1 = 2*k+4 := by
        rcases a with a | a
        · have := congrArg Fin.val a; rw [nxt_val] at this; simp only at this; split at this <;> omega
        · have := congrArg Fin.val a; rw [nxt_val] at this; simp only at this; split at this <;> omega
      rcases c with c | c
      · exact ⟨true, by simp only [way, c]; exact pow_le (by omega)⟩
      · refine ⟨false, ?_⟩
        have : ¬ u.1 = 0 := by omega
        simp only [way, this, if_false]; rw [c]; exact pow_le (by omega))
    (B := B) (by
      have a : (⟨0, by omega⟩ : Fin (2*k+3+2)) ≠ x := fun e => by have := congrArg Fin.val e; simp [x] at this
      have b : (⟨0, by omega⟩ : Fin (2*k+3+2)) ≠ y := fun e => by have := congrArg Fin.val e; simp [y] at this
      show (if _ = x then m else 0) + (if _ = y then m else 0) = 0
      rw [if_neg a, if_neg b])
    (fun i => by
      show weigh _ _ (addBoard _ _) < _
      rw [weigh_add, weigh_single, weigh_single]
      cases i
      · show m * (if k+2 = 0 then 2 ^ (2*k+5) else 2 ^ (k+2)) + m * (if k+3 = 0 then 2 ^ (2*k+5) else 2 ^ (k+3)) < _
        rw [if_neg (by omega), if_neg (by omega)]; omega
      · show m * 2 ^ (2*k+5 - (k+2)) + m * 2 ^ (2*k+5 - (k+3)) < _
        rw [show 2*k+5 - (k+2) = k+3 by omega, show 2*k+5 - (k+3) = k+2 by omega]; exact light)
  have := piK_gt_of_fail (Ring (2*k+3)) (ring_connected _) 1 no
  rw [show mass (Ring (2*k+3)) B = m + m by rw [mass_add, mass_single, mass_single]] at this
  omega

theorem one_site (e : V) (B : Board V) (h : On (fun v => v = e) B) : supportSize H B ≤ 1 := by
  rw [support_count]
  refine Nat.le_trans (total_le_total (g := fun v => if v = e then 1 else 0) fun v _ => ?_)
    (Nat.le_of_eq (total_ite_eq H.nodup (H.complete e) 1))
  by_cases i : v = e
  · simp only [i, ite_true]; split <;> omega
  · have : B v = 0 := by apply Classical.byContradiction; intro n; exact i (h v n)
    simp [this]

/-- **Every odd cycle** on `2k+5` vertices has price `2 * (2^(k+3) / 3) + 1` and two-pebbling. -/
theorem odd_cycle (k : Nat) : piK (Ring (2*k+3)) (ring_connected _) 1 = 2 * (2 ^ (k+3) / 3) + 1 ∧
    HasGlobal2PP (Ring (2*k+3)) (ring_connected _) := by
  let p : Nat → Fin (2*k+3+2) := fun i => if h : i < 2*k+3+2 then ⟨i, h⟩ else ⟨0, by omega⟩
  let s : Nat → Fin (2*k+3+2) := fun i => ⟨2*k+4-i, by omega⟩
  have pv : ∀ i, i < 2*k+5 → (p i).1 = i := fun i h => by simp [p, h]
  have sv : ∀ i, (s i).1 = 2*k+4-i := fun i => rfl
  have up : ∀ (u v : Fin (2*k+3+2)), v.1 = u.1 + 1 → (Ring (2*k+3)).adj u v := fun u v h => .inl (by
    apply Fin.ext; rw [nxt_val]; have := v.2; split <;> omega)
  have dn : ∀ (u v : Fin (2*k+3+2)), v.1 = u.1 + 1 → (Ring (2*k+3)).adj v u := fun u v h => (up u v h).symm
  have hp := path (H := Ring (2*k+3)) p (k+1) 0 fun i h => dn _ _ (by rw [pv _ (by omega), pv _ (by omega)])
  have hs := path (H := Ring (2*k+3)) s k 0 fun i h => up _ _ (by rw [sv, sv]; omega)
  have pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have m3 := mod3 (k+3)
  have e1 : 2 ^ (k+1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have e3 : 2 ^ (k+3) = 8 * 2 ^ k := by rw [Nat.pow_add]; omega
  have gate : (Ring (2*k+3)).adj (s 0) (p 0) := .inl (by
    apply Fin.ext; rw [nxt_val, pv _ (by omega), sv]; split <;> omega)
  let x : Fin (2*k+3+2) := ⟨k+2, by omega⟩
  let y : Fin (2*k+3+2) := ⟨k+3, by omega⟩
  have xy : (Ring (2*k+3)).adj x y := up _ _ rfl
  have J := Odd.join (X := fun v => v = x) (Y := fun v => v = y) (a := 1) (b := 1)
    (F := 2 * (2 ^ (k+3) / 3) + 1) hp hs gate (Nat.pow_pos (by omega)) pos
    (fun v h => ⟨p (k+1), ⟨k+1, Nat.le_refl _, by rw [Nat.zero_add]⟩, by
      rw [h]; exact dn _ _ (by rw [pv _ (by omega)])⟩)
    (fun v h => ⟨s k, ⟨k, Nat.le_refl _, by rw [Nat.zero_add]⟩, by
      rw [h]; exact up _ _ (by rw [sv]; show _ = k + 3 + 1; omega)⟩)
    (fun v h => ⟨y, rfl, by rw [h]; exact xy⟩) (fun v h => ⟨x, rfl, by rw [h]; exact xy.symm⟩)
    (one_site x) (one_site y) (by rw [e1, e3] at *; omega) (by rw [e3] at *; omega)
  have z : p 0 = ⟨0, by omega⟩ := Fin.ext (pv 0 (by omega))
  rw [z] at J
  refine Root.settles (ring_connected _) (ring_transitive _) (.ready J) (fun v => ?_) (odd_low k)
  have hv := v.2
  by_cases a : v.1 ≤ k+1
  · exact .inl (.inl ⟨v.1, a, by rw [Nat.zero_add]; exact Fin.ext (pv _ (by omega)).symm⟩)
  by_cases b : v.1 = k+2
  · exact .inr (.inl (Fin.ext b))
  by_cases c : v.1 = k+3
  · exact .inr (.inr (Fin.ext c))
  · exact .inl (.inr ⟨2*k+4-v.1, by omega, by rw [Nat.zero_add]; exact Fin.ext (by rw [sv]; omega)⟩)
end Odd
#print axioms Odd.guarded
#print axioms Odd.odd_cycle
