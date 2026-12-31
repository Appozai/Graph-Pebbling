import Middle
import GrowthWindow
/- Graphs whose price is 2^diameter, above their order. Even cycles of every length, and everything
   built from such graphs by linked doubling, for example even cycles times cubes. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Root
namespace Far
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {H : Graph V} {r : V}

/-- Price exactly 2^diameter, and two-pebbling. -/
def Sharp (H : Graph V) (hc : Connected H) (D : Nat) : Prop :=
  HasDiam H D ∧ piK H hc 1 = 2 ^ D ∧ HasGlobal2PP H hc

/-- A certificate of total 2^diameter at one root settles a vertex-transitive graph. -/
theorem settles {S : V → Prop} {f D : Nat} (hc : Connected H) (dm : HasDiam H D) (tr : TransitiveAt H r)
    (R : Ready H S r f) (all : ∀ v, S v) (le : f ≤ 2 ^ D) : Sharp H hc D := by
  have lo := stack_lower hc dm 1
  obtain ⟨p, t⟩ := Root.settles hc tr (.ready R) all (by omega)
  exact ⟨dm, by omega, t⟩

/-- A path of length `n` costs `2^n` at its end. -/
theorem path (p : Nat → V) : ∀ n a, (∀ i, i < n → H.adj (p (a+i+1)) (p (a+i))) →
    Ready H (fun v => ∃ i, i ≤ n ∧ v = p (a+i)) (p a) (2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro a _
    have : (fun v => ∃ i, i ≤ 0 ∧ v = p (a+i)) = fun v => v = p a := by
      funext v; apply propext
      refine ⟨fun ⟨i, h, e⟩ => ?_, fun e => ⟨0, by omega, e⟩⟩
      have : i = 0 := by omega
      subst this; exact e
    rw [this]; exact Root.point _
  | succ n ih =>
    intro a h
    have o := ih (a+1) fun i l => by
      have := h (i+1) (by omega)
      rwa [show a + (i+1) + 1 = a+1+i+1 by omega, show a + (i+1) = a+1+i by omega] at this
    have J := Middle.edge (Root.point (H := H) (p a)) o (h 0 (by omega)) (Nat.pow_pos (by omega))
    have e : 1 + (2 * 2 ^ n - 1) = 2 ^ (n+1) := by
      have : 0 < 2 ^ n := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]; omega
    rw [e] at J
    have s : (fun v => v = p a ∨ ∃ i, i ≤ n ∧ v = p (a+1+i)) = fun v => ∃ i, i ≤ n+1 ∧ v = p (a+i) := by
      funext v; apply propext
      constructor
      · rintro (e | ⟨i, l, e⟩)
        · exact ⟨0, by omega, e⟩
        · exact ⟨i+1, by omega, by rw [e]; congr 1; omega⟩
      · rintro ⟨i, l, e⟩
        cases i with
        | zero => exact .inl e
        | succ i => exact .inr ⟨i, by omega, by rw [e]; congr 1; omega⟩
    rwa [s] at J

/-- Two arms from the root and one vertex joining their ends: total 2^(n+2). -/
theorem arms (p s : Nat → V) (e : V) (n : Nat) (hp : ∀ i, i < n+1 → H.adj (p (i+1)) (p i))
    (hs : ∀ i, i < n → H.adj (s (i+1)) (s i)) (gate : H.adj (s 0) (p 0)) (ep : H.adj e (p (n+1))) (es : H.adj e (s n)) :
    Ready H (fun v => ((∃ i, i ≤ n+1 ∧ v = p i) ∨ (∃ i, i ≤ n ∧ v = s i)) ∨ v = e) (p 0) (2 ^ (n+2)) := by
  have a := path (H := H) p (n+1) 0 fun i l => by simpa using hp i l
  have b := path (H := H) s n 0 fun i l => by simpa using hs i l
  simp only [Nat.zero_add] at a b
  have J := Middle.join (E := fun v => v = e) (c := 1) a b gate (Nat.pow_pos (by omega))
    (fun v h => ⟨_, ⟨n+1, by omega, rfl⟩, h ▸ ep⟩) (fun v h => ⟨_, ⟨n, by omega, rfl⟩, h ▸ es⟩)
    (Root.point e).size
  have t : 2 ^ (n+1) + (2 * 2 ^ n - 1) + 1 = 2 ^ (n+2) := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  rwa [t] at J

/-! ### Even cycles -/
/-- The next vertex of the cycle. -/
def nxt {n : Nat} (x : Fin n) : Fin n := if h : x.1 + 1 < n then ⟨x.1+1, h⟩ else ⟨0, by have := x.2; omega⟩
def prv {n : Nat} (x : Fin n) : Fin n := if x.1 = 0 then ⟨n-1, by have := x.2; omega⟩ else ⟨x.1-1, by have := x.2; omega⟩

theorem nxt_val {n : Nat} (x : Fin n) : (nxt x).1 = if x.1 + 1 < n then x.1 + 1 else 0 := by
  unfold nxt; split <;> simp_all
theorem prv_val {n : Nat} (x : Fin n) : (prv x).1 = if x.1 = 0 then n - 1 else x.1 - 1 := by
  unfold prv; split <;> simp_all
theorem nxt_prv {n : Nat} (x : Fin n) : nxt (prv x) = x := by
  apply Fin.ext; rw [nxt_val, prv_val]; have := x.2; split <;> split <;> omega
theorem prv_nxt {n : Nat} (x : Fin n) : prv (nxt x) = x := by
  apply Fin.ext; rw [prv_val, nxt_val]; have := x.2; split <;> split <;> omega

/-- The cycle on `n+2` vertices. -/
def Ring (n : Nat) : Graph (Fin (n+2)) where
  verts := List.finRange (n+2)
  nodup := List.nodup_finRange _
  complete := List.mem_finRange
  adj := fun x y => y = nxt x ∨ x = nxt y
  irrefl := fun x h => by
    have h : x = nxt x := h.elim id id
    have b := x.2; have := congrArg Fin.val h; rw [nxt_val] at this; split at this <;> omega
  symm := fun h => h.symm

theorem ring_transitive (n : Nat) : TransitiveAt (Ring n) ⟨0, by omega⟩ := by
  have go : ∀ k (h : k < n+2), ∃ e : GraphIso (Ring n) (Ring n), e.toFun ⟨k, h⟩ = ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro h
      exact ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
               map_adj := fun h => h, inv_adj := fun h => h }, rfl⟩
    | succ k ih =>
      intro h
      obtain ⟨e, he⟩ := ih (by omega)
      have a : ∀ {x y : Fin (n+2)}, (Ring n).adj x y → (Ring n).adj (prv x) (prv y) := fun {x y} t => by
        rcases t with t | t
        · left; rw [t, prv_nxt, nxt_prv]
        · right; rw [t, prv_nxt, nxt_prv]
      have b : ∀ {x y : Fin (n+2)}, (Ring n).adj x y → (Ring n).adj (nxt x) (nxt y) := fun {x y} t => by
        rcases t with t | t
        · left; rw [t]
        · right; rw [t]
      refine ⟨{ toFun := fun x => e.toFun (prv x), invFun := fun x => nxt (e.invFun x)
                left_inv := fun x => by rw [e.left_inv, nxt_prv]
                right_inv := fun x => by rw [prv_nxt, e.right_inv]
                map_adj := fun t => e.map_adj (a t), inv_adj := fun t => b (e.inv_adj t) }, ?_⟩
      show e.toFun (prv _) = _
      have : prv (⟨k+1, h⟩ : Fin (n+2)) = ⟨k, by omega⟩ := by
        apply Fin.ext; rw [prv_val]; simp
      rw [this]; exact he
  exact fun x => go x.1 x.2

theorem ring_down (n : Nat) : ∀ k (h : k < n+2), WalkLen (Ring n) ⟨k, h⟩ ⟨0, by omega⟩ k := by
  intro k
  induction k with
  | zero => intro h; exact .refl _
  | succ k ih =>
    intro h
    refine .step (v := ⟨k, by omega⟩) (.inr ?_) (ih (by omega))
    apply Fin.ext; rw [nxt_val]; simp; omega

theorem ring_up (n : Nat) : ∀ j k (h : k < n+2), k + (j+1) = n+2 → WalkLen (Ring n) ⟨k, h⟩ ⟨0, by omega⟩ (j+1) := by
  intro j
  induction j with
  | zero =>
    intro k h e
    refine .step (.inl ?_) (.refl _)
    apply Fin.ext; rw [nxt_val]; simp; omega
  | succ j ih =>
    intro k h e
    refine .step (v := ⟨k+1, by omega⟩) (.inl ?_) (ih (k+1) (by omega) (by omega))
    apply Fin.ext; rw [nxt_val]; simp; omega

/-- Distance to vertex zero is at least the shorter way round. -/
theorem ring_low {n : Nat} {x y : Fin (n+2)} {d : Nat} (w : WalkLen (Ring n) x y d) (h : y.1 = 0) :
    x.1 ≤ d ∨ n + 2 ≤ x.1 + d := by
  induction w with
  | refl => left; omega
  | @step u v z d a w ih =>
    have ih := ih h
    have hu := u.2; have hv := v.2
    rcases a with a | a
    · have := congrArg Fin.val a; rw [nxt_val] at this; split at this <;> omega
    · have := congrArg Fin.val a; rw [nxt_val] at this; split at this <;> omega

theorem ring_diam (k : Nat) : HasDiam (Ring (2*k+2)) (k+2) := by
  refine ⟨fun u v => ?_, ⟨k+2, by omega⟩, ⟨0, by omega⟩, ring_down _ _ _, fun d w => ?_⟩
  · obtain ⟨e, he⟩ := ring_transitive (2*k+2) v
    have back : ∀ {d}, WalkLen (Ring (2*k+2)) (e.toFun u) ⟨0, by omega⟩ d → WalkLen (Ring (2*k+2)) u v d := fun w => by
      have := e.symm.map_walkLen w
      rw [← he] at this
      rwa [show e.symm.toFun (e.toFun u) = u from e.left_inv u, show e.symm.toFun (e.toFun v) = v from e.left_inv v] at this
    have b := (e.toFun u).2
    by_cases i : (e.toFun u).1 ≤ k+2
    · exact ⟨_, i, back (ring_down _ _ b)⟩
    · refine ⟨(2*k+2+2 - (e.toFun u).1 - 1) + 1, by omega, back (ring_up _ _ _ b (by omega))⟩
  · have t : k + 2 ≤ d ∨ 2*k+2+2 ≤ k + 2 + d := ring_low w rfl
    show k + 2 ≤ d
    omega

theorem ring_connected (n : Nat) : Connected (Ring n) := fun u v => by
  obtain ⟨e, he⟩ := ring_transitive n v
  have := e.symm.map_walkLen (ring_down n _ (e.toFun u).2)
  rw [← he] at this
  exact ⟨_, by rwa [show e.symm.toFun (e.toFun u) = u from e.left_inv u, show e.symm.toFun (e.toFun v) = v from e.left_inv v] at this⟩

/-- **Every even cycle** on `2(k+2)` vertices has price `2^(k+2)` and two-pebbling. -/
theorem even_cycle (k : Nat) : Sharp (Ring (2*k+2)) (ring_connected _) (k+2) := by
  let p : Nat → Fin (2*k+2+2) := fun i => if h : i < 2*k+2+2 then ⟨i, h⟩ else ⟨0, by omega⟩
  let s : Nat → Fin (2*k+2+2) := fun i => ⟨2*k+3-i, by omega⟩
  have pv : ∀ i, i < 2*k+4 → (p i).1 = i := fun i h => by simp [p, h]
  have A := arms (H := Ring (2*k+2)) p s ⟨k+2, by omega⟩ k
    (fun i h => .inr (by apply Fin.ext; rw [nxt_val, pv _ (by omega), pv _ (by omega)]; split <;> omega))
    (fun i h => .inl (by apply Fin.ext; rw [nxt_val]; simp only [s]; split <;> omega))
    (.inl (by apply Fin.ext; rw [nxt_val, pv _ (by omega)]; simp only [s]; split <;> omega))
    (.inr (by
      apply Fin.ext; rw [nxt_val, pv _ (by omega), ite_eq_left (show k + 1 + 1 < 2*k+2+2 by omega)]))
    (.inl (by
      apply Fin.ext; rw [nxt_val, ite_eq_left (show k + 2 + 1 < 2*k+2+2 by omega)]
      show 2*k+3-k = k+2+1; omega))
  have z : p 0 = ⟨0, by omega⟩ := Fin.ext (pv 0 (by omega))
  rw [z] at A
  refine settles _ (ring_diam k) (ring_transitive _) A (fun v => ?_) (Nat.le_refl _)
  have hv := v.2
  by_cases a : v.1 ≤ k+1
  · exact .inl (.inl ⟨v.1, a, Fin.ext (pv _ (by omega)).symm⟩)
  by_cases b : v.1 = k+2
  · exact .inr (Fin.ext b)
  · exact .inl (.inr ⟨2*k+3-v.1, by omega, Fin.ext (by simp only [s]; omega)⟩)

/-! ### Linked doubling -/
section
variable {W : Type} [DecidableEq W] {K : Graph W} {X : W → Type} [∀ w, DecidableEq (X w)] {P : ∀ w, Graph (X w)}

/-- **Linked parts of price `2^D`**: if there are `2^m` of them and the diameter grows by `m`, the whole
graph has price `2^(D+m)` and two-pebbling. -/
theorem parts (Q : Parts H K P) (c : ∀ w, Connected (P w)) {D m : Nat} (f : ∀ w, Sharp (P w) (c w) D)
    (hc : Connected H) (o : K.order = 2 ^ m) (dm : HasDiam H (D+m)) : Sharp H hc (D+m) := by
  have t : (total K.verts fun w => piK (P w) (c w) 1) = 2 ^ (D+m) := by
    rw [total_congr fun w _ => (f w).2.1, total_const]
    show K.order * _ = _; rw [o, Nat.pow_add, Nat.mul_comm]
  have lo := stack_lower hc dm 1
  have up := Q.price c (fun w => (f w).2.2) hc
  exact ⟨dm, by omega, Q.two c (fun w => (f w).2.2) hc (by omega)⟩
end

theorem cart_walk {U W : Type} {G : Graph U} {K : Graph W} {p q : U × W} {d : Nat} (w : WalkLen (Cart G K) p q d) :
    ∃ a b, a + b = d ∧ WalkLen G p.1 q.1 a ∧ WalkLen K p.2 q.2 b := by
  induction w with
  | refl => exact ⟨0, 0, rfl, .refl _, .refl _⟩
  | step h _ ih =>
    obtain ⟨a, b, e, x, y⟩ := ih
    rcases h with ⟨i, h⟩ | ⟨i, h⟩
    · exact ⟨a, b+1, by omega, i ▸ x, .step h y⟩
    · exact ⟨a+1, b, by omega, .step h x, i ▸ y⟩

theorem walk_cart {U W : Type} {G : Graph U} {K : Graph W} {x y : U} {i j : W} {a b : Nat} (p : WalkLen G x y a)
    (q : WalkLen K i j b) : WalkLen (Cart G K) (x, i) (y, j) (a+b) := by
  have one : ∀ {x y a}, WalkLen G x y a → WalkLen (Cart G K) (x, i) (y, i) a := fun p => by
    induction p with
    | refl => exact .refl _
    | @step u v _ _ h _ ih => exact .step (v := (v, i)) (.inr ⟨rfl, h⟩) ih
  have two : ∀ {i j b}, WalkLen K i j b → WalkLen (Cart G K) (y, i) (y, j) b := fun q => by
    induction q with
    | refl => exact .refl _
    | @step u v _ _ h _ ih => exact .step (v := (y, v)) (.inl ⟨rfl, h⟩) ih
  exact walkLen_trans (one p) (two q)

theorem cart_diam {U W : Type} {G : Graph U} {K : Graph W} {a b : Nat} (g : HasDiam G a) (k : HasDiam K b) :
    HasDiam (Cart G K) (a+b) := by
  refine ⟨fun u v => ?_, ?_⟩
  · obtain ⟨c, hc, p⟩ := g.1 u.1 v.1
    obtain ⟨d, hd, q⟩ := k.1 u.2 v.2
    exact ⟨c+d, by omega, walk_cart p q⟩
  · obtain ⟨x, y, p, lp⟩ := g.2
    obtain ⟨i, j, q, lq⟩ := k.2
    refine ⟨(x, i), (y, j), walk_cart p q, fun d w => ?_⟩
    obtain ⟨c, e, h, s, t⟩ := cart_walk w
    have := lp c s; have := lq e t; omega

/-- The edge. -/
def Two : Graph (Fin 2) where
  verts := List.finRange 2
  nodup := List.nodup_finRange _
  complete := List.mem_finRange
  adj := fun x y => x ≠ y
  irrefl := fun _ h => h rfl
  symm := fun h => h.symm

theorem two_diam : HasDiam Two 1 :=
  ⟨fun u v => if h : u = v then ⟨0, by omega, h ▸ .refl _⟩ else ⟨1, by omega, .step h (.refl _)⟩,
    0, 1, .step (by show (0 : Fin 2) ≠ 1; decide) (.refl _), fun d w => by
      cases w with
      | step _ _ => omega⟩

theorem prism {U : Type} [DecidableEq U] {G : Graph U} {c : Connected G} {D : Nat} (f : Sharp G c D)
    (hc : Connected (Cart G Two)) : Sharp (Cart G Two) hc (D+1) :=
  parts (cartParts G Two fun _ _ n => n) (fun _ => c) (fun _ => f) hc rfl (cart_diam f.1 two_diam)

/-- `G` times the `m`-cube. -/
def Cubed (U : Type) : Nat → Type
  | 0 => U
  | m+1 => Cubed U m × Fin 2

def cubedDec (U : Type) [DecidableEq U] : ∀ m, DecidableEq (Cubed U m)
  | 0 => inferInstanceAs (DecidableEq U)
  | m+1 => @instDecidableEqProd _ _ (cubedDec U m) _

instance (U : Type) [DecidableEq U] (m : Nat) : DecidableEq (Cubed U m) := cubedDec U m

def cubed {U : Type} (G : Graph U) : ∀ m, Graph (Cubed U m)
  | 0 => G
  | m+1 => Cart (cubed G m) Two

theorem two_connected : Connected Two := fun u v => by
  obtain ⟨d, _, w⟩ := two_diam.1 u v; exact ⟨d, w⟩

theorem cubed_connected {U : Type} {G : Graph U} (c : Connected G) : ∀ m, Connected (cubed G m)
  | 0 => c
  | m+1 => Cart_connected (cubed_connected c m) two_connected

theorem cubed_sharp {U : Type} [DecidableEq U] {G : Graph U} {c : Connected G} {D : Nat} (f : Sharp G c D) :
    ∀ m, Sharp (cubed G m) (cubed_connected c m) (D+m)
  | 0 => f
  | m+1 => prism (cubed_sharp f m) (cubed_connected c (m+1))

/-- **Even cycles times cubes**: every length, every cube dimension. -/
theorem even_cycle_cube (k m : Nat) :
    Sharp (cubed (Ring (2*k+2)) m) (cubed_connected (ring_connected _) m) (k+2+m) :=
  cubed_sharp (even_cycle k) m
end Far
#print axioms Far.settles
#print axioms Far.arms
#print axioms Far.even_cycle
#print axioms Far.parts
#print axioms Far.even_cycle_cube
