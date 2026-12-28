import LastSingle
import ClassZeroSquare
open GraphPebbling GraphPebbling.Core
open BipartiteSquare (JGraph FParam BParam JVert DParam pD)
namespace LastSites
variable {L : Nat}

abbrev J (h : 4 ≤ L) := WordBridge.graph (JGraph L h)

theorem jc (h : 4 ≤ L) : Connected (J h) :=
  WordBridge.connected (BipartiteSquare.JGraph_connected h)

theorem lower_price (h : 4 ≤ L) {k : Nat} (hk : 1 ≤ k) :
    k * (FParam L * FParam L) + L * BParam L ≤
      piK (Cart (J h) (J h)) (Cart_connected (jc h) (jc h)) k + unitCost * (k * BParam L) := by
  obtain ⟨n,m,fail⟩ := failure h hk
  have l := piK_gt_of_fail (Cart (J h) (J h)) (Cart_connected (jc h) (jc h))
    (k:=k) (r:=(pD L,pD L)) (B:=stock h n) (fun a =>
      fail ((WordBridge.delivers_iff (G:=Y h)).mp a))
  rw [← WordBridge.mass_eq] at m
  change mass (Cart (J h) (J h)) _ + _ + _ = _ at m
  omega

theorem square_bonus (h : 4 ≤ L) {s t : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (enough : unitCost * (s*t) ≤ L) :
    piK (J h) (jc h) s * piK (J h) (jc h) t + (L-unitCost*(s*t))*BParam L ≤
      piK (Cart (J h) (J h)) (Cart_connected (jc h) (jc h)) (s*t) := by
  have l := lower_price h (show 1 ≤ s*t from Nat.mul_pos hs ht)
  rw [← Nat.mul_assoc unitCost] at l
  rw [WordBridge.exact_global h (jc h) hs,WordBridge.exact_global h (jc h) ht,
    Nat.mul_mul_mul_comm, Nat.sub_mul]
  have := Nat.mul_le_mul_right (BParam L) enough
  omega

theorem class_zero_bonus (h : 4 ≤ L) {s t : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (enough : unitCost * (s*t) ≤ L) :
    piK (Tower.H h) (Tower.connected h) s * piK (Tower.H h) (Tower.connected h) t +
    (L-unitCost*(s*t))*BParam L ≤ piK (Cart (Tower.H h) (Tower.H h))
      (Cart_connected (Tower.connected h) (Tower.connected h)) (s*t) := by
  have u := square_bonus h hs ht enough
  rw [WordBridge.exact_global h (jc h) hs,WordBridge.exact_global h (jc h) ht] at u
  rw [Tower.all_k h hs,Tower.all_k h ht]
  exact Nat.le_trans u (WordBridge.project_price
    (Cart_connected (Tower.connected h) (Tower.connected h))
    (Cart_connected (jc h) (jc h)) ((Tower.project h).cart (Tower.project h)) _)

def firstL := unitCost + 1

theorem first_ok : 4 ≤ firstL := by decide

theorem one_bonus (h : 4 ≤ L) (limit : firstL ≤ L) :
    FParam L * FParam L + BParam L ≤
      piK (Cart (J h) (J h)) (Cart_connected (jc h) (jc h)) 1 := by
  have b := lower_price h (Nat.le_refl 1)
  have e := Nat.mul_le_mul_right (BParam L) limit
  unfold firstL at e
  rw [Nat.succ_mul] at e
  rw [Nat.one_mul,Nat.one_mul] at b
  omega

/-- A concrete multiplicative lower certificate for both classes of squares. -/
theorem first_pair :
    let h := first_ok
    let G := J h
    let H := Tower.H h
    let p := FParam firstL
    piK G (jc h) 1 = p ∧ PaperD.HasGlobal2PP G (jc h) ∧
    (∃ col : JVert firstL → Bool, ∀ i j, G.adj i j → col i ≠ col j) ∧
    piK H (Tower.connected h) 1 = p ∧ H.order = p ∧
    p*p+BParam firstL ≤ piK (Cart G G) (Cart_connected (jc h) (jc h)) 1 ∧
    p*p+BParam firstL ≤ piK (Cart H H)
      (Cart_connected (Tower.connected h) (Tower.connected h)) 1 := by
  let h := first_ok
  have a := one_bonus h (Nat.le_refl _)
  refine ⟨WordBridge.exact_one h (jc h),WordBridge.global_two h (jc h),
    BipartiteSquare.JGraph_bipartite h,(Tower.class_zero h).1.trans (Tower.order h),Tower.order h,
    a,?_⟩
  exact Nat.le_trans a (WordBridge.project_price
    (Cart_connected (Tower.connected h) (Tower.connected h))
    (Cart_connected (jc h) (jc h)) ((Tower.project h).cart (Tower.project h)) _)

end LastSites
