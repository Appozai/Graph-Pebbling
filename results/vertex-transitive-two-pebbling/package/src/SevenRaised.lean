import SevenParts

/-! # At most two private plain pairs at a near centre, for every number of pairs

    Raising two pairs by one pebble in `A + ⌊B/2⌋` and lowering a third by one reaches the rooted price, giving a winning play that lifts back to the two layers via `two_debts` and `triple_near`.
    - `near_tied_le_two`: in a loss that is one pebble short, an even site within two steps of the root is the only even neighbour of at most two odd pairs with at least two pebbles in `A + ⌊B/2⌋`.
    - `nearLeft_iff`, `manyTight_iff`, `goal_iff_sharp`: equivalence of `NearLeft`, `ManyTight`, and `Goal` with this exclusion added. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- No near even site has three private pairs. -/
def FewPrivate {V : Type} [DecidableEq V] (G : Graph V) (r : V) (A B : Board V) : Prop :=
  ∀ e, e ≠ r → B e % 2 = 0 → Close G r e → sites G (fun x => Tied G r B e x ∧ 2 ≤ A x + B x / 2) ≤ 2

theorem near_tied_le_two {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {p : Nat} (s : Short G r A B p) :
    FewPrivate G r A B := by
  intro e er ee near
  apply Nat.le_of_not_lt; intro h
  obtain ⟨x,X⟩ := sites_some (G:=G) (p:=fun x => Tied G r B e x ∧ 2 ≤ A x + B x / 2) (by omega)
  obtain ⟨x',X',n⟩ := sites_two (G:=G) (p:=fun x => Tied G r B e x ∧ 2 ≤ A x + B x / 2) (by omega) x
  have third : ∃ z, (Tied G r B e z ∧ 2 ≤ A z + B z / 2) ∧ z ≠ x ∧ z ≠ x' := by
    apply Classical.byContradiction; intro no
    have le := sites_mono (G:=G) (p:=fun x => Tied G r B e x ∧ 2 ≤ A x + B x / 2) (q:=fun v => v = x ∨ v = x') fun v k =>
      Classical.byContradiction fun q => no ⟨v,k,fun a => q (.inl a),fun a => q (.inr a)⟩
    have two : sites G (fun v => v = x ∨ v = x') ≤ 2 := by
      have o := total_le_total (xs:=G.verts) (f:=fun v => @ite Nat (v = x ∨ v = x') (Classical.propDecidable _) 1 0)
        (g:=fun v => (if v = x then 1 else 0) + if v = x' then 1 else 0) fun v _ => by
          by_cases a : v = x
          · simp [a]
          · by_cases b : v = x' <;> simp [a,b]
      rw [total_add,total_ite_eq G.nodup (G.complete x),total_ite_eq G.nodup (G.complete x')] at o
      exact o
    omega
  obtain ⟨z,Z,zx,zx'⟩ := third
  exact triple_near s.up s.size s.bad s.ar s.br er ee near X.1 X'.1 Z.1 n.symm zx.symm zx'.symm X.2 X'.2 Z.2

/-- Intermediate branch predicate: `NearLeft` with the exclusion. -/
def NearSharp : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * piRooted G c r 1 → FewWin G c r A B → SixLoss G c r A B → FewPrivate G r A B →
      ∀ e f w w', TwoCentres G r B e f → Close G r e → Close G r f → Heavy G B e → Heavy G B f → ¬ G.adj e r → ¬ G.adj f r →
        G.adj e w → G.adj w r → B w = 0 → G.adj f w' → G.adj w' r → B w' = 0 →
        ¬ (A w = 1 ∧ A w' = 1) → (w = w' → B e = 0 ∧ B f = 0 ∧ A w = 0) →
        (w ≠ w' → ∀ x q, 2 ≤ B x → B x % 2 = 1 → x ≠ q → (A w = 1 ∨ 4 ≤ remWeight G A B e w x) →
          (A w' = 1 ∨ 4 ≤ remWeight G A B f w' x) →
          (∀ v, B v % 2 = 1 → A v = 0 → (G.adj v r ∨ G.adj v w ∨ G.adj v w') → v = q) →
          ¬ (¬ G.adj q r ∨ ¬ ∃ u, (B u % 2 = 1 ∧ u ≠ q) ∧ (u = x ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ q) u x) ∧ G.adj u q)) →
        ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

/-- Intermediate branch predicate: `ManyTight` with the exclusion. -/
def ManySharp : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, piRooted G c r 1 = G.order → mass G A + mass G B = 2 * G.order → FewWin G c r A B →
      oddCount G B + pairSum G B = G.order + 1 → 7 ≤ pairSum G B + pairSum G A → Costly G r (addBoard B (halfFloor A)) →
      2 ≤ sites G (Rich G r (addBoard B (halfFloor A))) → FewPrivate G r A B →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem nearLeft_iff : NearLeft ↔ NearSharp :=
  ⟨fun h V _ G c r d k b A B m few L _ => h V G c r d k b A B m few L,
    fun h V _ G c r d k b A B m few L => h V G c r d k b A B m few L (near_tied_le_two L.s)⟩

theorem manyTight_iff : ManyTight ↔ ManySharp :=
  ⟨fun h V _ G c r d k b A B e m few s f co rich _ => h V G c r d k b A B e m few s f co rich,
    fun h V _ G c r d k b A B e m few s f co rich sat =>
      h V G c r d k b A B e m few s f co rich (near_tied_le_two (short_of_loss c (by omega) sat.1 (by omega))) sat⟩

/-- **`Goal` with the two sharper parts.** -/
theorem goal_iff_sharp : Goal ↔ NearSharp ∧ FarLeft 0 ∧ FarLeft 1 ∧ FarLeft 2 ∧ ManySharp ∧ ManyDouble := by
  rw [goal_iff_parts,nearLeft_iff,manyTight_iff]
end Seven
#print axioms Seven.near_tied_le_two
#print axioms Seven.nearLeft_iff
#print axioms Seven.manyTight_iff
#print axioms Seven.goal_iff_sharp
