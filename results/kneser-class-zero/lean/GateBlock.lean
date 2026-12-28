import GateFloor
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000
abbrev Six := Fin 6
abbrev Four := Fin 4
def edge (a : Six) : Four × Four :=
  match a with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (2,3)
def sixList : List Six := [0,1,2,3,4,5]
def fourList : List Four := [0,1,2,3]
def rk (k : Nat) := if k ≤ 2 then k else if k=3 then 2 else 3
def bits (a : Nat) (e : Six) : Bool := a.testBit e.val
def act (m : Six → Bool) (e : Six) := if m e then 1 else 0
def choose (e : Six) (b : Bool) := if b then (edge e).swap else edge e
abbrev Entry6 := Six × Bool
def first (a : Entry6) := (choose a.1 a.2).1
def second (a : Entry6) := (choose a.1 a.2).2
def goodList (m : Six → Bool) : List Entry6 → Bool
  | [] => true
  | a::l => m a.1 && l.all (fun b => decide (first a ≠ first b ∧ first a ≠ second b)) && goodList m l

def mask (m : Six → Bool) : Nat :=
  act m 0 + 2*act m 1 + 4*act m 2 + 8*act m 3 + 16*act m 4 + 32*act m 5

theorem encode (m : Six → Bool) : mask m < 64 ∧ bits (mask m) = m := by
  have test : ∀ a b c d e f : Bool,
      let t : Six → Bool := fun i => match i with
        | 0 => a
        | 1 => b
        | 2 => c
        | 3 => d
        | 4 => e
        | 5 => f
      mask t < 64 ∧ ∀ i, bits (mask t) i=t i := by decide
  specialize test (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
  refine ⟨test.1,?_⟩
  funext i; match i with
  | 0 => exact test.2 0
  | 1 => exact test.2 1
  | 2 => exact test.2 2
  | 3 => exact test.2 3
  | 4 => exact test.2 4
  | 5 => exact test.2 5
def witness (x : Fin 64) : List Entry6 :=
  (if x.val < 32 then (if x.val < 16 then (if x.val < 8 then (if x.val < 4 then (if x.val < 2 then (if x.val < 1 then [] else [(0,false)]) else (if x.val < 3 then [(1,false)] else [(0,true),(1,false)])) else (if x.val < 6 then (if x.val < 5 then [(2,false)] else [(0,true),(2,false)]) else (if x.val < 7 then [(1,true),(2,false)] else [(0,true),(1,false)]))) else (if x.val < 12 then (if x.val < 10 then (if x.val < 9 then [(3,false)] else [(0,false),(3,false)]) else (if x.val < 11 then [(1,false),(3,false)] else [(0,false),(3,false)])) else (if x.val < 14 then (if x.val < 13 then [(2,false),(3,false)] else [(0,false),(3,false)]) else (if x.val < 15 then [(1,false),(3,false)] else [(0,true),(1,true),(2,false)])))) else (if x.val < 24 then (if x.val < 20 then (if x.val < 18 then (if x.val < 17 then [(4,false)] else [(0,false),(4,false)]) else (if x.val < 19 then [(1,false),(4,false)] else [(0,false),(4,false)])) else (if x.val < 22 then (if x.val < 21 then [(2,false),(4,false)] else [(0,false),(4,false)]) else (if x.val < 23 then [(1,false),(4,false)] else [(0,true),(1,true),(2,false)]))) else (if x.val < 28 then (if x.val < 26 then (if x.val < 25 then [(3,true),(4,false)] else [(0,false),(3,false)]) else (if x.val < 27 then [(1,false),(3,false)] else [(0,false),(3,true),(4,false)])) else (if x.val < 30 then (if x.val < 29 then [(2,false),(3,false)] else [(0,false),(3,true),(4,false)]) else (if x.val < 31 then [(1,false),(3,true),(4,false)] else [(0,false),(3,true),(4,false)]))))) else (if x.val < 48 then (if x.val < 40 then (if x.val < 36 then (if x.val < 34 then (if x.val < 33 then [(5,false)] else [(0,false),(5,false)]) else (if x.val < 35 then [(1,false),(5,false)] else [(0,false),(5,false)])) else (if x.val < 38 then (if x.val < 37 then [(2,false),(5,false)] else [(0,false),(5,false)]) else (if x.val < 39 then [(1,false),(5,false)] else [(0,true),(1,false),(5,false)]))) else (if x.val < 44 then (if x.val < 42 then (if x.val < 41 then [(3,false),(5,false)] else [(0,false),(3,false)]) else (if x.val < 43 then [(1,false),(3,false)] else [(0,false),(3,false),(5,false)])) else (if x.val < 46 then (if x.val < 45 then [(2,false),(3,false)] else [(0,false),(3,false),(5,false)]) else (if x.val < 47 then [(1,false),(3,false),(5,false)] else [(0,false),(3,false),(5,false)])))) else (if x.val < 56 then (if x.val < 52 then (if x.val < 50 then (if x.val < 49 then [(4,false),(5,false)] else [(0,false),(4,false)]) else (if x.val < 51 then [(1,false),(4,false)] else [(0,false),(4,false),(5,false)])) else (if x.val < 54 then (if x.val < 53 then [(2,false),(4,false)] else [(0,false),(4,false),(5,false)]) else (if x.val < 55 then [(1,false),(4,false),(5,false)] else [(0,false),(4,false),(5,false)]))) else (if x.val < 60 then (if x.val < 58 then (if x.val < 57 then [(3,false),(5,false)] else [(0,false),(3,false),(5,false)]) else (if x.val < 59 then [(1,false),(3,false),(5,false)] else [(0,false),(3,false),(5,false)])) else (if x.val < 62 then (if x.val < 61 then [(2,false),(3,false),(5,false)] else [(0,false),(3,false),(5,false)]) else (if x.val < 63 then [(1,false),(3,false),(5,false)] else [(0,false),(3,false),(5,false)]))))))
theorem block_choice (m : Six → Bool) : ∃ l : List Entry6,
    goodList m l=true ∧ (l.map Prod.fst).Nodup ∧ l.length=rk (total sixList (act m)) := by
  have check : ∀ j : Fin 64, goodList (bits j.val) (witness j)=true ∧
      ((witness j).map Prod.fst).Nodup ∧ (witness j).length=rk (total sixList (act (bits j.val))) := by decide
  obtain ⟨u,v⟩ := encode m
  have t := check ⟨mask m,u⟩
  exact ⟨_,by simpa only [v] using t⟩

structure Block where
  src : Six → Pt
  dst : Four → Pt

def sites (t : Block) := sixList.map t.src
def ends (t : Block) := fourList.map t.dst
def arcOf (t : Block) (a : Entry6) : Arc := (t.src a.1,t.dst (first a),t.dst (second a))
def healthy (w : Board Pt) (p : Nat) (t : Block) :=
  (∀ a b, clean w (arcOf t (a,b)) ∧ w (t.src a)=p) ∧
  (∀ i j, i ≠ j → t.src i ≠ t.src j) ∧
  ∀ i j, i ≠ j → t.dst i ≠ t.dst j
instance (w : Board Pt) (p : Nat) (t : Block) : Decidable (healthy w p t) := by
  unfold healthy; infer_instance

def size (C : Board Pt) (t : Block) := total (sites t) (busy C)
def payout (C : Board Pt) (t : Block) := rk (size C t)
theorem raw_map {A B : Type} (xs : List A) (f : A → B) (g : B → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by induction xs <;> simp_all
theorem there (t : Block) (a : Entry6) :
    (arcOf t a).1 ∈ sites t ∧ (arcOf t a).2.1 ∈ ends t ∧ (arcOf t a).2.2 ∈ ends t := by
  have q : ∀ i, i ∈ sixList := by decide
  have r : ∀ i, i ∈ fourList := by decide
  exact ⟨List.mem_map.mpr ⟨_,q a.1,rfl⟩,List.mem_map.mpr ⟨_,r (first a),rfl⟩,
    List.mem_map.mpr ⟨_,r (second a),rfl⟩⟩
end Prepub.K94.Packing
