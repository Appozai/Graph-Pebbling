import TowerEndpoints
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperE
open BipartiteSquare (JVert JGraph DParam FParam pD UParam BParam L_ge_2pow21_bounds)

namespace Tower
set_option maxHeartbeats 1800000
variable {L : Nat} (hL : 4 ≤ L)

theorem connected : Connected (H hL) :=
  CliqueLift.connected copies (pos hL) (WordBridge.connected (BipartiteSquare.JGraph_connected hL))

theorem project : IsWeakCover (H hL) (J hL) Sigma.fst :=
  CliqueLift.cover copies _ (pos hL)

theorem class_zero :
    piK (H hL) (connected hL) 1 = (H hL).order ∧
    ∀ x, piRooted (H hL) (connected hL) x 1 = (H hL).order := by
  have le := piK_le_of_upper _ (connected hL) 1 (upper hL)
  have lo (x) := PaperD.piRooted_ge_order _ (connected hL) x
  exact ⟨Nat.le_antisymm le (Nat.le_trans (lo (path hL).o) (piRooted_le_piK _ _ _ _)),
    fun x => Nat.le_antisymm (Nat.le_trans (piRooted_le_piK _ _ _ _) le) (lo x)⟩

theorem all_k {k : Nat} (hk : 1 ≤ k) :
    piK (H hL) (connected hL) k = k * FParam L := by
  have hj := WordBridge.connected (BipartiteSquare.JGraph_connected hL)
  have a := WordBridge.project_price (connected hL) hj (project hL) k
  rw [WordBridge.exact_global hL hj hk] at a
  have b := piK_mul_le _ (connected hL) k
  rw [(class_zero hL).1,order] at b
  exact Nat.le_antisymm b a

/-- The class-0 transfer has no remaining graph or price hypotheses. -/
theorem unbounded (R : Nat) :
    ∃ (V : Type) (_ : DecidableEq V) (G : Graph V) (hc : Connected G),
      piK G hc 1 = G.order ∧
      G.order * G.order + R < piK (Cart G G) (Cart_connected hc hc) 1 := by
  let L := R + 2^21
  have h : 4 ≤ L := by unfold L; omega
  exact ⟨X L,inferInstance,H h,connected h,
    WordBridge.class_zero_transfer R rfl h (connected h) (project h) (order h) (upper h)⟩

/-- A single Class-0 graph violates all prescribed demand products up to N. -/
theorem simultaneous (N R : Nat) :
    ∃ (V : Type) (_ : DecidableEq V) (G : Graph V) (hc : Connected G),
      piK G hc 1 = G.order ∧
      (∀ x, piRooted G hc x 1 = G.order) ∧
      (∀ k, 1 ≤ k → piK G hc k = k*G.order) ∧
      ∀ s t : Nat, 1 ≤ s → 1 ≤ t → s*t ≤ N →
        piK G hc s * piK G hc t + R < piK (Cart G G) (Cart_connected hc hc) (s*t) := by
  let L := 2^21 + 8*UParam*N + R
  have hl : 2^21 ≤ L := by unfold L; omega
  let h := (L_ge_2pow21_bounds hl).1
  refine ⟨X L,inferInstance,H h,connected h,(class_zero h).1,(class_zero h).2,?_,?_⟩
  · intro k hk; rw [all_k h hk,order]
  intro s t hs ht hst
  have hc := WordBridge.connected (BipartiteSquare.JGraph_connected h)
  have hK : 1 ≤ s*t := Nat.mul_le_mul hs ht
  have lift := WordBridge.project_price (Cart_connected (connected h) (connected h))
    (Cart_connected hc hc) ((project h).cart (project h)) (s*t)
  apply Nat.lt_of_lt_of_le _ lift
  let JJ := JGraph L h
  let B := BipartiteSquare.Many.stock (s*t) h
  have fail : ¬ Delivers (WordBridge.graph (BipartiteSquare.Cart JJ JJ)) B
      (pD L,pD L) (s*t) :=
    fun hw => BipartiteSquare.Many.stock_not_solves (s*t) hl hK (WordBridge.delivers_iff.mp hw)
  have gt := piK_gt_of_fail (WordBridge.graph (BipartiteSquare.Cart JJ JJ))
    (Cart_connected hc hc) (s*t) fail
  rw [WordBridge.mass_eq] at gt
  rw [all_k h hs, all_k h ht]
  apply Nat.lt_of_le_of_lt _ gt
  rw [BipartiteSquare.Many.square_product_identity]
  have hcoef : 24 * UParam * (s*t) + (R+1) ≤ 3*L := by unfold L UParam; omega
  have hmul := Nat.mul_le_mul_right (BParam L) hcoef
  rw [Nat.add_mul] at hmul
  have hb : R+1 ≤ (R+1) * BParam L := by
    have hb1 : 1 ≤ BParam L := BipartiteSquare.two_pow_pos _
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hb1)
  have hm := BipartiteSquare.Many.exact_margin hl (s*t) hK
  dsimp only at hm
  unfold JJ B
  omega

def GrahamForClassZero : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (G : Graph V) (K : Graph W)
    (hc : Connected G) (hd : Connected K),
    piK G hc 1 = G.order → piK K hd 1 = K.order →
    piK (Cart G K) (Cart_connected hc hd) 1 ≤ piK G hc 1 * piK K hd 1

theorem refutes_graham_for_class_zero : ¬ GrahamForClassZero := by
  intro claim
  obtain ⟨V,inst,G,hc,h0,gt⟩ := unbounded 0
  have le := claim V V G G hc hc h0 h0
  rw [h0] at le
  exact Nat.not_le_of_gt gt le

end Tower
