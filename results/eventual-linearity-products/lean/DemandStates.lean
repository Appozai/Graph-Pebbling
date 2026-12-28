import DemandChain
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {C A : Board V} {t q : Nat} {y : V}

def encode (q : Nat) (B : Board V) : List V → Nat
  | [] => 0
  | x::xs => B x % q + q * encode q B xs

theorem pack_lt {r s a b : Nat} (ha : a < r) (hb : b < s) :
    a + r * b < r*s := by
  have c := Nat.mul_le_mul_left r hb
  change r * (b+1) ≤ r*s at c
  rw [Nat.mul_succ] at c; omega

theorem unpack {a b c e r : Nat} (ha : a < r) (hb : b < r)
    (eq : a + r*c = b + r*e) : a = b ∧ c = e := by
  have t := congrArg (fun n => n % r) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at t
  exact ⟨t,Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (by omega)⟩

theorem code_bound (hq : 0 < q) (B : Board V) (l : List V) :
    encode q B l < q^l.length := by
  induction l with
  | nil => simp [encode]
  | cons x l ih =>
    rw [encode,List.length_cons,Nat.pow_succ,Nat.mul_comm (q^l.length)]
    exact pack_lt (Nat.mod_lt _ hq) ih

theorem code_inj (hq : 0 < q) (B D : Board V) (l : List V)
    (eq : encode q B l = encode q D l) : ∀ x ∈ l, B x % q = D x % q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [encode,encode] at eq
    obtain ⟨a,b⟩ := unpack (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) eq
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact a
    exact ih b z h

theorem distinct_count (f : Nat → Nat) (l : List Nat) (nd : l.Nodup)
    (inj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨y,m,e⟩ := List.mem_map.mp h
      have eq := inj y (by simp [m]) x (by simp) e
      exact nd.1 (eq ▸ m)
    exact ih nd.2 (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))

def cutoff (n q : Nat) : Nat := q^n * (2*(n*(q-1)) + n) + 1

theorem peel_or_bound [DecidableEq V] (hq : 0 < q)
    (big : t*q ≤ mass G C + G.order)
    (win : Delivers G (addBoard C A) y t) (hard : ¬ Peel G q C A y t) :
    t ≤ cutoff G.order q := by
  obtain ⟨P,h⟩ := chain win
  let U := fun i => realPart C (P (i+1))
  let d := fun i => (i+1)*q + G.order*(q-1) - mass G (U i)
  let f := fun i => encode q (U i) G.verts + q^G.order * d i
  have bounds (i : Nat) (hi : i ∈ List.range (t-1)) :
      mass G (U i) < (i+1)*q + G.order*(q-1) ∧ d i < 2*(G.order*(q-1))+G.order :=
    chain_bounds h hq big hard _ (by omega) (by rw [List.mem_range] at hi; omega)
  have no (i j : Nat) (hi : i ∈ List.range (t-1)) (hj : j ∈ List.range (t-1))
      (lt : i < j) (e : f i = f j) : False := by
    obtain ⟨a,b⟩ := unpack (code_bound hq (U i) G.verts) (code_bound hq (U j) G.verts) e
    have u := (bounds i hi).1
    have v := (bounds j hj).1
    apply hard
    apply matched h hq (show i+1 < j+1 by omega) (by rw [List.mem_range] at hj; omega)
    · exact fun x => code_inj hq (U j) (U i) _ a.symm x (G.complete x)
    change mass G (U j) + (i+1)*q = mass G (U i) + (j+1)*q
    unfold d at b
    omega
  have nd := distinct_count f (List.range (t-1)) List.nodup_range (by
    intro i hi j hj e
    have : ¬ i < j := fun lt => no i j hi hj lt e
    have : ¬ j < i := fun lt => no j i hj hi lt e.symm
    omega)
  have sub : (List.range (t-1)).map f ⊆
      List.range (q^G.order * (2*(G.order*(q-1))+G.order)) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (pack_lt (code_bound hq (U i) G.verts) (bounds i hi).2)
  have l := nd.length_le_of_subset sub
  rw [List.length_map,List.length_range,List.length_range] at l
  unfold cutoff
  omega

end Prepub.Demand
