import Linked
/- Families closed by linked partitions, at every diameter:
   products with complete graphs, graphs with a closed spanning subgraph, and every connected
   Cayley graph of an abelian group whose connecting elements have order at most four. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked
namespace Chain
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Price equal to order, and two-pebbling. -/
def Full {V : Type} [DecidableEq V] (G : Graph V) (c : Connected G) : Prop :=
  piK G c 1 = G.order ∧ HasGlobal2PP G c

section
variable {V W : Type} [DecidableEq V] [DecidableEq W] {H : Graph V} {K : Graph W}
  {X : W → Type} [∀ w, DecidableEq (X w)] {P : ∀ w, Graph (X w)}

theorem order_le (G : Graph V) (c : Connected G) (r : V) : G.order ≤ piK G c 1 :=
  Nat.le_trans (piRooted_ge_order G c r) (piRooted_le_piK G c r 1)

theorem parts_connected (Q : Parts H K P) (c : ∀ w, Connected (P w)) : Connected H := by
  have inside : ∀ w {x y : X w} {d : Nat}, WalkLen (P w) x y d → WalkLen H (Q.e w x) (Q.e w y) d := by
    intro w x y d h
    induction h with
    | refl => exact .refl _
    | step a _ ih => exact .step (Q.hom w a) ih
  intro u v
  obtain ⟨w, x, rfl⟩ := Q.cover u
  obtain ⟨w', y, rfl⟩ := Q.cover v
  by_cases i : w = w'
  · subst i; obtain ⟨d, h⟩ := c w x y; exact ⟨d, inside w h⟩
  · obtain ⟨z, a⟩ := Q.link i x
    obtain ⟨d, h⟩ := c w' z y
    exact ⟨_, .step a (inside w' h)⟩

/-- **Linked partitions keep the class.** -/
theorem full_parts (Q : Parts H K P) (c : ∀ w, Connected (P w)) (f : ∀ w, Full (P w) (c w))
    (hc : Connected H) (r : V) : Full H hc := by
  have o : (total K.verts fun w => piK (P w) (c w) 1) = H.order := by
    rw [← Seven.total_one (G := H), Q.sum]
    apply total_congr; intro w _
    rw [(f w).1]; exact Seven.total_one.symm
  have lo := order_le H hc r
  have hi := Q.price c (fun w => (f w).2) hc
  exact ⟨by omega, Q.two c (fun w => (f w).2) hc (by omega)⟩
end

/-- One vertex. -/
def dot : Graph Unit where
  verts := [()]
  nodup := by simp
  complete := fun _ => by simp
  adj := fun _ _ => False
  irrefl := fun _ h => h
  symm := fun h => h

theorem dot_connected : Connected dot := fun _ _ => ⟨0, .refl _⟩

theorem dot_full : Full dot dot_connected := by
  constructor
  · apply Nat.le_antisymm
    · refine piK_le_of_upper dot _ 1 fun r B h => ⟨B, .refl _, ?_⟩
      simpa [dot, mass, total, Graph.order] using h
    · exact order_le dot _ ()
  · intro r B h
    have lo := order_le dot dot_connected ()
    have o : dot.order = 1 := rfl
    have m : mass dot B = B () := by simp [dot, mass, total]
    have s := support_le (G := dot) B
    exact ⟨B, .refl _, show 2 ≤ B () by omega⟩

section
variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- **Spanning subgraphs.** If `G` maps bijectively into `H` keeping edges, has two-pebbling, and
the prices agree, then `H` has two-pebbling. -/
def spanParts {U : Type} [DecidableEq U] {G : Graph U} {H : Graph V} (e : U → V)
    (hom : ∀ {x y}, G.adj x y → H.adj (e x) (e y)) (inj : ∀ {x y}, e x = e y → x = y)
    (sur : ∀ v, ∃ x, e x = v) : Parts H dot (fun _ => G) where
  e := fun _ => e
  hom := fun _ => hom
  inj := fun _ => inj
  apart := fun _ => rfl
  cover := fun v => ⟨(), sur v⟩
  link := fun h => absurd rfl h

theorem spanning {U : Type} [DecidableEq U] {G : Graph U} {H : Graph V} (c : Connected G) (hc : Connected H)
    (e : U → V) (hom : ∀ {x y}, G.adj x y → H.adj (e x) (e y)) (inj : ∀ {x y}, e x = e y → x = y)
    (sur : ∀ v, ∃ x, e x = v) (t : HasGlobal2PP G c) (p : piK G c 1 ≤ piK H hc 1) : HasGlobal2PP H hc :=
  (spanParts e hom inj sur).two (fun _ => c) (fun _ => t) hc (by simpa [dot, total] using p)

theorem spanning_full {U : Type} [DecidableEq U] {G : Graph U} {H : Graph V} (c : Connected G) (hc : Connected H)
    (e : U → V) (hom : ∀ {x y}, G.adj x y → H.adj (e x) (e y)) (inj : ∀ {x y}, e x = e y → x = y)
    (sur : ∀ v, ∃ x, e x = v) (f : Full G c) (r : V) : Full H hc :=
  full_parts (spanParts e hom inj sur) (fun _ => c) (fun _ => f) hc r

def cartParts (G : Graph V) (K : Graph W) (all : ∀ i j, i ≠ j → K.adj i j) :
    Parts (Cart G K) K (fun _ => G) where
  e := fun w v => (v, w)
  hom := fun _ _ _ a => .inr ⟨rfl, a⟩
  inj := fun _ _ _ h => congrArg Prod.fst h
  apart := fun h => congrArg Prod.snd h
  cover := fun p => ⟨p.2, p.1, rfl⟩
  link := fun n x => ⟨x, .inl ⟨rfl, all _ _ n⟩⟩

/-- **Products with a complete graph**, price version. -/
theorem cart_two {G : Graph V} {K : Graph W} (all : ∀ i j, i ≠ j → K.adj i j) (c : Connected G)
    (hc : Connected (Cart G K)) (t : HasGlobal2PP G c)
    (p : K.order * piK G c 1 ≤ piK (Cart G K) hc 1) : HasGlobal2PP (Cart G K) hc :=
  (cartParts G K all).two (fun _ => c) (fun _ => t) hc (by
    rw [total_const]; exact p)

theorem cart_full {G : Graph V} {K : Graph W} (all : ∀ i j, i ≠ j → K.adj i j) (c : Connected G)
    (hc : Connected (Cart G K)) (f : Full G c) (r : V × W) : Full (Cart G K) hc :=
  full_parts (cartParts G K all) (fun _ => c) (fun _ => f) hc r
end

/-! ### Cayley graphs -/
structure Grp (V : Type) where
  mul : V → V → V
  one : V
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv : ∀ a, ∃ b, mul a b = one ∧ mul b a = one

section
variable {V : Type} [DecidableEq V] (A : Grp V) {S : V → Prop} {H : Graph V}

theorem Grp.cancel {a b c : V} (h : A.mul a b = A.mul a c) : b = c := by
  obtain ⟨i, _, l⟩ := A.inv a
  rw [← A.one_mul b, ← A.one_mul c, ← l, A.assoc, A.assoc, h]

/-- The set `N` carries a spanning copy, inside `H`, of a closed graph. -/
def Good (H : Graph V) (N : V → Prop) : Prop :=
  ∃ (X : Type) (_ : DecidableEq X) (G : Graph X) (c : Connected G) (e : X → V), Full G c ∧
    (∀ x y, G.adj x y → H.adj (e x) (e y)) ∧ (∀ x y, e x = e y → x = y) ∧ ∀ v, N v ↔ ∃ x, e x = v

theorem good_one (a : V) : Good H (fun v => v = a) :=
  ⟨Unit, inferInstance, dot, dot_connected, fun _ => a, dot_full, fun _ _ h => h.elim, fun _ _ _ => rfl,
    fun _ => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩⟩

theorem good_all {N : V → Prop} (g : Good H N) (all : ∀ v, N v) (hc : Connected H) (r : V) : Full H hc := by
  obtain ⟨X, _, G, c, e, f, hom, inj, on⟩ := g
  exact spanning_full c hc e (hom _ _) (inj _ _) (fun v => (on v).mp (all v)) f r

/-- **Translates.** If left translates of a good set are disjoint and pairwise linked by right
multiplication with connecting elements, their union is good. -/
theorem good_step (cay : ∀ x y, H.adj x y ↔ ∃ s, S s ∧ y = A.mul x s) {N : V → Prop} (good : Good H N) {a0 : V} (n0 : N a0)
    {W : Type} [DecidableEq W] (K : Graph W) (w0 : W) (g : W → V)
    (apart : ∀ w w' a b, N a → N b → A.mul (g w) a = A.mul (g w') b → w = w')
    (meet : ∀ w w' a, w ≠ w' → N a → ∃ s b, S s ∧ N b ∧ A.mul (A.mul (g w) a) s = A.mul (g w') b) :
    Good H (fun x => ∃ w a, N a ∧ x = A.mul (g w) a) := by
  obtain ⟨X, _, G, c, e, f, hom, inj, on⟩ := good
  obtain ⟨x0, _⟩ := (on a0).mp n0
  have ine : ∀ x, N (e x) := fun x => (on _).mpr ⟨x, rfl⟩
  let e' : X × W → V := fun p => A.mul (g p.2) (e p.1)
  have inj' : ∀ p q, e' p = e' q → p = q := by
    intro p q h
    have i : p.2 = q.2 := apart _ _ _ _ (ine _) (ine _) h
    have : e p.1 = e q.1 := A.cancel (a := g p.2) (by simpa [e', i] using h)
    exact Prod.ext (inj _ _ this) i
  let Y : Graph (X × W) := {
    verts := (Cart G K).verts, nodup := (Cart G K).nodup, complete := (Cart G K).complete
    adj := fun p q => H.adj (e' p) (e' q), irrefl := fun _ => H.irrefl _, symm := fun h => H.symm h }
  have Q : Parts Y K (fun _ => G) := {
    e := fun w x => (x, w)
    hom := fun w x y a => by
      obtain ⟨s, hs, h⟩ := (cay _ _).mp (hom _ _ a)
      exact (cay _ _).mpr ⟨s, hs, by show A.mul (g w) (e y) = _; rw [h, A.assoc]⟩
    inj := fun _ _ _ h => congrArg Prod.fst h
    apart := fun h => congrArg Prod.snd h
    cover := fun p => ⟨p.2, p.1, rfl⟩
    link := fun {w w'} n x => by
      obtain ⟨s, b, hs, nb, h⟩ := meet w w' (e x) n (ine x)
      obtain ⟨y, rfl⟩ := (on b).mp nb
      exact ⟨y, (cay _ _).mpr ⟨s, hs, h.symm⟩⟩ }
  have yc := parts_connected Q fun _ => c
  refine ⟨X × W, inferInstance, Y, yc, e', full_parts Q (fun _ => c) (fun _ => f) yc (x0, w0),
    fun _ _ h => h, inj', fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨w, a, na, rfl⟩
    obtain ⟨x, rfl⟩ := (on a).mp na
    exact ⟨(x, w), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, _, ine p.1, rfl⟩
end
end Chain
