import SevenWork

/-! A sufficient test on the donor alone. It is NOT met by every tight donor:
    order-twelve donors can fail this single-copy test while still winning in the prism. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven

section
variable {V : Type} [DecidableEq V]

/-- `Q`: chosen pair sites of `E` clear of the reserved stock `S`, all neighbours odd,
    no neighbour shared. -/
def Saves (G : Graph V) (S E Q : Board V) : Prop :=
  (∀ x, Q x ≤ 1) ∧ (∀ x, 1 ≤ Q x → S x + 2 ≤ E x) ∧
  (∀ x w, 1 ≤ Q x → G.adj x w → E w % 2 = 1) ∧
  (∀ x y w, 1 ≤ Q x → 1 ≤ Q y → G.adj x w → G.adj y w → x = y)

/-- The donor `B` makes up its whole surplus over `p` in one of three ways. -/
def Covers (G : Graph V) (r : V) (p : Nat) (B : Board V) : Prop :=
  (∃ R : Board V, (∀ v, R v ≤ 1) ∧ R r = 0 ∧ (∀ v, 1 ≤ R v → Ready G r B v) ∧
    mass G B ≤ mass G R + p) ∨
  (∃ E Q : Board V, Reach G B E ∧ Saves G (fun _ => 0) E Q ∧
    mass G B ≤ pairSum G E + mass G Q + p) ∨
  (∃ (E Q : Board V) (m a b d : V), Reach G B E ∧ G.adj m r ∧ G.adj a m ∧ G.adj b m ∧
    G.adj d m ∧ a ≠ b ∧ b ≠ d ∧ d ≠ a ∧ a ≠ r ∧ b ≠ r ∧ d ≠ r ∧ leBoard (stock a b d) E ∧
    Saves G (stock a b d) E Q ∧ mass G B ≤ pairSum G E + mass G Q + 1 + p)

/-- A donor that covers its surplus wins against every receiver of the complementary mass. -/
theorem Covers.wins {G : Graph V} {r : V} {p : Nat} {A B : Board V}
    (up : HasRootedUpper G r 1 p) (h : Covers G r p B) (size : 2 * p ≤ mass G A + mass G B) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  rcases h with ⟨R,small,root,ready,big⟩ | ⟨E,Q,w,⟨small,pair,odd,apart⟩,big⟩ |
    ⟨E,Q,m,a,b,d,w,mr,am,bm,dm,ab,bd,da,ar,br,dr,hs,⟨small,pair,odd,apart⟩,big⟩
  · exact first_use small root ready (up _ (by rw [mass_add]; omega))
  · exact savings_after up w small (fun x h => by have := pair x h; omega) odd apart (by omega)
  · exact star_savings up w mr am bm dm ab bd da ar br dr hs small pair odd apart (by omega)
end
end Seven
