import OddCycle
/- A finite list of automorphisms that carries every vertex to every vertex equally often. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven
namespace Sym
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem total_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) : total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [total, ih]
  | swap x y l => simp only [total]; omega
  | trans _ _ a b => exact a.trans b

theorem total_map {α β : Type} (g : α → β) (f : β → Nat) : ∀ xs : List α, total (xs.map g) f = total xs fun x => f (g x)
  | [] => rfl
  | x :: xs => by simp only [List.map, total, total_map g f xs]

theorem swap {α β : Type} (f : α → β → Nat) (ys : List β) : ∀ xs : List α,
    (total xs fun a => total ys fun b => f a b) = total ys fun b => total xs fun a => f a b
  | [] => (total_zero_of_all_zero fun _ _ => rfl).symm
  | x :: xs => by
    show total ys (f x) + _ = _
    rw [swap f ys xs, ← total_add]; rfl

theorem scale_right {α : Type} (xs : List α) (c : Nat) (f : α → Nat) : (total xs fun x => f x * c) = total xs f * c := by
  rw [Nat.mul_comm, ← total_scale_left]; exact total_congr fun x _ => Nat.mul_comm _ _

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- All maps that move only the listed points. -/
def maps (vs : List V) : List V → List (V → V)
  | [] => [fun v => v]
  | x :: xs => (maps vs xs).flatMap fun f => vs.map fun w => fun v => if v = x then w else f v

theorem mem_maps (vs : List V) (all : ∀ v, v ∈ vs) : ∀ (xs : List V) (f : V → V), (∀ v, v ∉ xs → f v = v) → f ∈ maps vs xs
  | [], f, h => by
    have : f = fun v => v := funext fun v => h v (by simp)
    simp [maps, this]
  | x :: xs, f, h => by
    simp only [maps, List.mem_flatMap, List.mem_map]
    by_cases i : x ∈ xs
    · refine ⟨f, mem_maps vs all xs f (fun v n => h v fun m => ?_), f x, all _, funext fun v => ?_⟩
      · rcases List.mem_cons.mp m with e | e
        · exact n (e ▸ i)
        · exact n e
      · by_cases e : v = x <;> simp [e]
    · refine ⟨fun v => if v = x then x else f v, mem_maps vs all xs _ (fun v n => ?_), f x, all _, funext fun v => ?_⟩
      · by_cases e : v = x
        · simp [e]
        · simp only [e, if_false]; exact h v (by simp [e, n])
      · by_cases e : v = x <;> simp [e]

def comp (a b : GraphIso G G) : GraphIso G G where
  toFun := fun v => a.toFun (b.toFun v)
  invFun := fun v => b.invFun (a.invFun v)
  left_inv := fun v => by rw [a.left_inv, b.left_inv]
  right_inv := fun v => by rw [b.right_inv, a.right_inv]
  map_adj := fun h => a.map_adj (b.map_adj h)
  inv_adj := fun h => b.inv_adj (a.inv_adj h)

theorem automorphisms (G : Graph V) : ∃ S : List (V → V), S.Nodup ∧ ∀ f, f ∈ S ↔ ∃ e : GraphIso G G, e.toFun = f := by
  classical
  obtain ⟨S, n, m⟩ := Cut.dedupe ((maps G.verts G.verts).filter fun f => decide (∃ e : GraphIso G G, e.toFun = f))
  refine ⟨S, n, fun f => ?_⟩
  rw [m, List.mem_filter]
  constructor
  · exact fun h => of_decide_eq_true h.2
  · exact fun h => ⟨mem_maps _ G.complete _ f fun v n => (n (G.complete v)).elim, decide_eq_true h⟩

theorem reindex {S : List (V → V)} (n : S.Nodup) (m : ∀ f, f ∈ S ↔ ∃ e : GraphIso G G, e.toFun = f)
    (e : GraphIso G G) (g : (V → V) → Nat) : (total S fun f => g fun v => e.toFun (f v)) = total S g := by
  refine (total_map (fun (f : V → V) v => e.toFun (f v)) g S).symm.trans (total_perm ?_ g)
  apply (List.perm_ext_iff_of_nodup ?_ n).mpr
  · intro f
    rw [List.mem_map, m]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := (m a).mp ha
      exact ⟨comp e b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨fun v => e.invFun (b.toFun v), (m _).mpr ⟨comp e.symm b, rfl⟩, funext fun v => e.right_inv _⟩
  · refine List.Pairwise.map _ (fun a b ne h => ne ?_) n
    funext v
    have := congrArg e.invFun (congrFun h v)
    simpa only [e.left_inv] using this

/-- **Balanced symmetries.** On a vertex-transitive graph some list of automorphisms sends every vertex to
every vertex the same number of times. -/
theorem balanced (tr : TransitiveAt G r) : ∃ (S : List (V → V)) (h : Nat), 0 < h ∧
    (∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f) ∧
    ∀ a v, (total S fun f => if f a = v then 1 else 0) = h := by
  obtain ⟨S, n, m⟩ := automorphisms G
  let ct := fun a v => total S fun f => if f a = v then 1 else 0
  have same : ∀ a v, ct a v = ct a r := fun a v => by
    obtain ⟨e, he⟩ := tr v
    have := reindex n m e fun f => if f a = r then 1 else 0
    rw [show ct a r = _ from this.symm]
    refine total_congr fun f _ => ?_
    by_cases i : f a = v
    · simp [i, he]
    · have : e.toFun (f a) ≠ r := fun j => i (by
        have := congrArg e.invFun (j.trans he.symm); simpa only [e.left_inv] using this)
      simp [i, this]
  have sum : ∀ a, G.order * ct a r = total S fun _ => 1 := fun a => by
    have := swap (fun (v : V) (f : V → V) => if f a = v then 1 else 0) S G.verts
    rw [total_congr fun v _ => same a v, total_const] at this
    refine this.trans (total_congr fun f _ => ?_)
    refine (total_congr fun v _ => ?_).trans (total_ite_eq G.nodup (G.complete (f a)) 1)
    by_cases i : f a = v
    · simp [i]
    · simp [i, Ne.symm i]
  have pos : 0 < G.order := List.length_pos_of_mem (G.complete r)
  refine ⟨S, ct r r, ?_, fun f h => (m f).mp h, fun a v => ?_⟩
  · refine Nat.lt_of_lt_of_le ?_ (le_total_of_mem (f := fun f : V → V => if f r = r then 1 else 0)
      ((m fun v => v).mpr ⟨⟨fun v => v, fun v => v, fun _ => rfl, fun _ => rfl, fun h => h, fun h => h⟩, rfl⟩))
    simp
  · show ct a v = ct r r
    rw [same a v]
    exact Nat.eq_of_mul_eq_mul_left pos ((sum a).trans (sum r).symm)
end Sym
#print axioms Sym.balanced
