import FactorPrice

namespace BipartiteSquare

variable {V : Type} {G : Graph V} {C : Board V} {z : V}

def occupied (G : Graph V) (C : Board V) : Nat :=
  BipartiteBalance.total G.verts (fun v => min (C v) 1)

def Supplies (G : Graph V) (C : Board V) (z : V) (k : Nat) : Prop :=
  ∃ D, Reach G C D ∧ k ≤ D z

def StandardTPP (G : Graph V) (P k : Nat) : Prop :=
  ∀ z C, k * P + 1 ≤ mass G C + occupied G C → Supplies G C z k

theorem occupied_le_order (G : Graph V) (C : Board V) :
    occupied G C ≤ G.verts.length := by
  rw [← total_const_one]
  exact total_le_total _ _ _ (fun _ _ => Nat.min_le_right _ _)

theorem occupied_origin [DecidableEq V] (G : Graph V) (C : Board V) (o : V) :
    occupied G C + C o ≤ mass G C + 1 := by
  have h := total_le_total G.verts
    (fun v => min (C v) 1 + if v = o then C o else 0)
    (fun v => C v + if v = o then 1 else 0) (by
      intro v _
      by_cases he : v = o
      · subst v; simp; omega
      · simp [he]; omega)
  rw [BipartiteBalance.total_add, BipartiteBalance.total_add,
      total_ite_eq G.nodup (G.complete o), total_ite_eq G.nodup (G.complete o)] at h
  exact h

theorem supplies_add {A B : Board V} {i j : Nat}
    (hab : boardAdd A B = C) (ha : Supplies G A z i) (hb : Supplies G B z j) :
    Supplies G C z (i + j) := by
  rcases ha with ⟨D,hD,hd⟩
  rcases hb with ⟨E,hE,he⟩
  subst C
  exact ⟨_, hD.superpose hE, Nat.add_le_add hd he⟩

theorem split_price [DecidableEq V] {K : Nat}
    (hK : ∀ A, K ≤ mass G A → Solves G A z)
    (k : Nat) (hb : k * K ≤ mass G C) : Supplies G C z k := by
  induction k generalizing C with
  | zero => exact ⟨C, .refl C, Nat.zero_le _⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hb
    rcases exists_subboard_of_le_mass G.verts G.nodup C K
      (show K ≤ mass G C by omega) with ⟨A, hA, _, hmass⟩
    let B : Board V := fun v => C v - A v
    have heq : boardAdd B A = C := by
      funext v
      exact Nat.sub_add_cancel (hA v)
    have hsum : mass G B + mass G A = mass G C := by
      unfold mass
      rw [← BipartiteBalance.total_add]
      exact congrArg (BipartiteBalance.total G.verts) heq
    change mass G A = K at hmass
    exact supplies_add heq (ih (by omega)) (hK A (by omega))

theorem push_weight [DecidableEq V] {o : V} {xs : List V} {k : Nat}
    (hd : (o :: xs).Nodup) (hc : AdjChain G (o :: xs))
    (hl : (o :: xs).getLast (by simp) = z)
    (hb : k * 2 ^ xs.length ≤ pathWeight C (o :: xs)) :
    Supplies G C z k := by
  rcases path_push xs o C hd hc with ⟨D,hr,_,hh⟩
  rw [hl] at hh
  exact ⟨D,hr,Nat.le_trans ((Nat.le_div_iff_mul_le (two_pow_pos _)).mpr hb) hh⟩

/-- A path needs P units for a delivery. When direct pushing falls short,
reserve one delivery with the off-path piles and P - b units at the origin.
The initial support pays for the deficit at the origin. -/
theorem path_reserve [DecidableEq V] {A : Board V} {o : V} {p : List V}
    {P b k : Nat} (hk : 2 ≤ k)
    (hsize : 2 * occupied G C ≤ P)
    (hbudget : k * P + 1 ≤ mass G C + occupied G C)
    (hr : Reach G C A) (ho : A o = C o)
    (hd : p.Nodup) (hc : AdjChain G p) (hne : p ≠ [])
    (hh : p.head hne = o) (hl : p.getLast hne = z)
    (hP : P = 2 ^ (p.length - 1))
    (hw : A o + 2 * mass G C ≤ pathWeight A p + 2 * A o + b)
    (hb : b ≤ P)
    (help : 0 < b → ∀ R : Board V, R o = P - b →
      (∀ v, v ∉ p → R v = A v) → Solves G R z) :
    Supplies G C z k := by
  cases p with
  | nil => contradiction
  | cons a xs =>
    change a = o at hh
    subst a
    simp only [List.length_cons, Nat.add_sub_cancel] at hP
    suffices hs : Supplies G A z k by
      rcases hs with ⟨D,hD,he⟩
      exact ⟨D,hr.trans hD,he⟩
    by_cases direct : k * P ≤ pathWeight A (o :: xs)
    · exact push_weight hd hc hl (hP ▸ direct)
    have hor := occupied_origin G C o
    have hkp := Nat.mul_le_mul_right P hk
    have hpos : 0 < b := by omega
    have havail : P - b ≤ A o := by omega
    let R : Board V := fun v => if v = o then P - b else if v ∈ xs then 0 else A v
    let S : Board V := fun v => A v - R v
    have hro : R o = P - b := by simp [R]
    have hR := help hpos R hro (by
      intro v hv
      simp only [List.mem_cons, not_or] at hv
      simp [R,hv.1,hv.2])
    have hsum : boardAdd S R = A := by
      funext v
      apply Nat.sub_add_cancel
      unfold R
      split
      · subst v; exact havail
      · split <;> omega
    have htail : pathWeight S xs = pathWeight A xs := by
      apply pathWeight_congr
      intro v hv
      have hvo : v ≠ o := fun he => (List.nodup_cons.mp hd).1 (he ▸ hv)
      simp [S,R,hvo,hv]
    have hso : S o + (P - b) = A o := by
      unfold S
      rw [hro]
      exact Nat.sub_add_cancel havail
    have hweight : pathWeight S (o :: xs) + (P - b) = pathWeight A (o :: xs) := by
      cases xs with
      | nil => exact hso
      | cons v vs => simp only [pathWeight]; rw [htail]; omega
    have he : (k - 1) * P + P = k * P := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hS : Supplies G S z (k - 1) :=
      push_weight hd hc hl (by rw [← hP]; omega)
    exact (show k - 1 + 1 = k by omega) ▸
      (supplies_add (j := 1) hsum hS hR)

end BipartiteSquare
