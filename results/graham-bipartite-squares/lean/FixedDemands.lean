import FixedLoss

/- All positive demands in any prescribed finite range, with any prescribed
   additive excess. No assumption about plays being acyclic or monotone. -/
namespace BipartiteSquare.Many

/-- P suffices at every vertex for k simultaneous pebbles, and P-1 fails at r.
    Thus P is both the global price and the price at r. -/
def ExactAtWorst {V : Type} (G : Graph V) (r : V) (k P : Nat) : Prop :=
  (∀ (C : Board V) (v : V), P ≤ mass G C → Delivers G C v k) ∧
  ∃ C : Board V, mass G C + 1 = P ∧ ¬ Delivers G C r k

theorem partition_bound {V : Type} [DecidableEq V] {G : Graph V} {P : Nat}
    (hp : HasUpperPrice G P) (k : Nat) (C : Board V) (r : V)
    (h : k * P ≤ mass G C) : Delivers G C r k := by
  induction k generalizing C with
  | zero => exact ⟨C, Reach.refl C, Nat.zero_le _⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have hc : P ≤ mass G C := by omega
    obtain ⟨A, hle, _, hA⟩ := exists_subboard_of_le_mass G.verts G.nodup C P hc
    have hmA : mass G A = P := hA
    let B : Board V := fun v => C v - A v
    have split : boardAdd A B = C := by
      funext v
      exact Nat.add_sub_of_le (hle v)
    have hadd : mass G C = mass G A + mass G B := by
      rw [← split]; exact total_add_fn _ A B
    obtain ⟨A', hrA, ha⟩ := hp A r (Nat.le_of_eq hmA.symm)
    obtain ⟨B', hrB, hb⟩ := ih B (by omega)
    refine ⟨boardAdd A' B', ?_, ?_⟩
    · rw [← split]
      exact hrA.superpose hrB
    · change k + 1 ≤ A' r + B' r
      omega

theorem price_all {L : Nat} (hL : 4 ≤ L) (k : Nat) (hk : 1 ≤ k) :
    ExactAtWorst (JGraph L hL) (pD L) k (k * FParam L) := by
  refine ⟨partition_bound (factor_exact_price hL).2.1 k, ?_⟩
  let G := JGraph L hL
  let n := k * FParam L - 1
  let C : Board (JVert L) := fun v => if v = p0 L then n else 0
  have hpos := Nat.mul_le_mul hk (show 1 ≤ FParam L from two_pow_pos (DParam L))
  have hm : mass G C = n := total_ite_eq G.nodup (G.complete (p0 L)) n
  have hw : rankWeight G JVert.rank C = n := by
    unfold rankWeight
    have heq : (fun v => C v * 2 ^ v.rank) = C := by
      funext v
      by_cases hv : v = p0 L
      · subst hv; simp [C, p0, JVert.rank]
      · simp [C, hv]
    rw [heq]; exact hm
  refine ⟨C, ?_, ?_⟩
  · change mass G C + 1 = k * FParam L
    unfold n at hm
    omega
  · rintro ⟨E, hr, hv⟩
    obtain ⟨y, hs, hc⟩ := reach_to_arc_counts hr
    have hloss := rankWeight_dissipation (JGraph_rank_valid hL) hs hc
    have he : k * FParam L ≤ rankWeight G JVert.rank E :=
      Nat.le_trans (Nat.mul_le_mul_right (FParam L) hv)
        (single_le_total (G.complete (pD L)) (fun v => E v * 2 ^ v.rank))
    change rankWeight G JVert.rank E + 3 * downLoss G JVert.rank y =
      rankWeight G JVert.rank C at hloss
    unfold n at hw
    omega

theorem square_product_identity (s t L : Nat) :
    s * FParam L * (t * FParam L) = s * t * 2 ^ (2 * DParam L) := by
  have hsq : FParam L * FParam L = 2 ^ (2 * DParam L) := by
    unfold FParam; rw [← Nat.pow_add]; congr 1; omega
  rw [← hsq]
  ac_rfl

theorem exact_margin {L : Nat} (hL21 : 2 ^ 21 ≤ L) (K : Nat) (hK : 1 ≤ K) :
    let hL := (L_ge_2pow21_bounds hL21).1
    mass (Cart (JGraph L hL) (JGraph L hL)) (stock K hL) + 1 +
      (24 * UParam * K) * BParam L =
      K * 2 ^ (2 * DParam L) + (3 * L) * BParam L := by
  dsimp only
  rw [stock_mass K hL21, Nat.mul_assoc (24 * UParam) K, Nat.mul_assoc 3 L]
  have h := (pile_eq K hL21 hK).1
  omega

/-- For each cap N and desired excess R, a *single* bipartite graph and root
    work for all positive s,t with st ≤ N. The losing board may depend on st. -/
theorem simultaneous_range (N R : Nat) :
    ∃ (V : Type) (G : Graph V) (r : V) (F : Nat),
      Connected G ∧ Bipartite G ∧ 0 < F ∧
      (∀ k : Nat, 1 ≤ k → ExactAtWorst G r k (k * F)) ∧
      ∀ s t : Nat, 1 ≤ s → 1 ≤ t → s * t ≤ N →
        ∃ X : Board (V × V),
          s * F * (t * F) + R ≤ mass (Cart G G) X ∧
          (∀ v, X v = 0 ∨ 3 ≤ X v) ∧
          ¬ Delivers (Cart G G) X (r,r) (s * t) := by
  let L := 2^21 + 8 * UParam * N + R
  have hl : 2^21 ≤ L := by unfold L; omega
  have hL := (L_ge_2pow21_bounds hl).1
  refine ⟨JVert L, JGraph L hL, pD L, FParam L, JGraph_connected hL,
          JGraph_bipartite hL, two_pow_pos _, price_all hL, ?_⟩
  intro s t hs ht hst
  have hK : 1 ≤ s * t := Nat.mul_le_mul hs ht
  refine ⟨stock (s*t) hL, ?_, ?_, stock_not_solves (s*t) hl hK⟩
  · rw [square_product_identity]
    have hcoef : 24 * UParam * (s * t) + (R + 1) ≤ 3 * L := by
      unfold L UParam
      omega
    have hmul := Nat.mul_le_mul_right (BParam L) hcoef
    rw [Nat.add_mul] at hmul
    have hb : R + 1 ≤ (R + 1) * BParam L := by
      have hb1 : 1 ≤ BParam L := two_pow_pos _
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hb1)
    have hm := exact_margin hl (s*t) hK
    dsimp only at hm
    omega
  · intro v
    rcases stock_support_no_one_two (s*t) hl hK v with h | h | h
    · exact Or.inl h
    · exact Or.inr (Nat.le_of_eq h.symm)
    · exact Or.inr h

end BipartiteSquare.Many
#print BipartiteSquare.Many.ExactAtWorst
#print BipartiteSquare.Many.Delivers
#check BipartiteSquare.Many.simultaneous_range
#print axioms BipartiteSquare.Many.price_all
#print axioms BipartiteSquare.Many.exact_margin
#print axioms BipartiteSquare.Many.simultaneous_range
