import SolePile
open GraphPebbling.Core
namespace Five
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
abbrev I := Fin 5
abbrev J := Fin 14
abbrev L := Fin 60
abbrev K : Nat := 2^60
abbrev upper : Nat := 388 * 2^55
abbrev lower : Nat := 391 * 2^55
def mask (j : J) : Nat :=
  [7,11,13,14,22,25,7,11,13,14,19,21,26,28][j.val]'(by have := j.isLt; exact this)
def inc (j : J) (i : I) : Bool := (mask j).testBit i.val
def color (j : J) : Bool := decide (6 ≤ j.val)
def quota (i : I) : Nat := if i = 4 then 4 else 1
inductive V where
  | line (i : I) (l : L)
  | spur (i : I)
  | hub (i : I)
  | gate (j : J)
  | mid (j : J)
  | dest (b : Bool)
deriving DecidableEq, Repr
open V
def raw := (List.finRange 5).flatMap (fun i => spur i :: hub i ::
    (List.finRange 60).map (line i)) ++
    (List.finRange 14).flatMap (fun j => [gate j,mid j]) ++ [dest false,dest true]

private theorem uniq (l : List V) :
    ∃ a : List V, a.Nodup ∧ (∀ i, i ∈ l → i ∈ a) ∧ a.length ≤ l.length := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨a,n,c,h⟩ := ih
    by_cases m : x ∈ a
    · exact ⟨a,n,by intro i p; rcases List.mem_cons.mp p with rfl|b;exact m;exact c _ b,
        by simp; omega⟩
    exact ⟨x::a,List.nodup_cons.mpr ⟨m,n⟩,by
      intro i p; exact List.mem_cons.mpr ((List.mem_cons.mp p).imp_right (c i)),by simp [h]⟩

inductive Edge : V → V → Prop where
  | along (i : I) (a b : L) (e : b.val=a.val+1) : Edge (line i a) (line i b)
  | entry (i : I) : Edge (line i 24) (spur i)
  | center (i : I) : Edge (spur i) (hub i)
  | clique (i j : I) (ne : i ≠ j) : Edge (hub i) (hub j)
  | port (i : I) (j : J) (p : inc j i = true) : Edge (line i 59) (gate j)
  | links (i j : J) (ne : i ≠ j) : Edge (gate i) (gate j)
  | up (j : J) : Edge (gate j) (mid j)
  | across (i j : J) (ne : i ≠ j) : Edge (mid i) (mid j)
  | last (j : J) : Edge (mid j) (dest (color j))

private theorem loop (a : V) (e : Edge a a) : False := by
  cases e <;> first | omega | exact (by contradiction)

noncomputable def G : Graph V where
  verts := (uniq raw).choose
  nodup := (uniq raw).choose_spec.1
  complete := by
    intro v; apply (uniq raw).choose_spec.2.1
    cases v with
    | line i l =>
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩))⟩
    | spur i =>
      apply List.mem_append_left;apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩
    | hub i =>
      apply List.mem_append_left;apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩
    | gate j =>
      apply List.mem_append_left;apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,by simp⟩
    | mid j =>
      apply List.mem_append_left;apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,by simp⟩
    | dest b => cases b <;> simp [raw]
  adj a b := Edge a b ∨ Edge b a
  irrefl a e := e.elim (loop a) (loop a)
  symm e := e.symm
theorem small : G.order ≤ 340 :=
  Nat.le_trans (uniq raw).choose_spec.2.2 (by decide)
theorem triples : ∀ i j k : I, ∃ g : J, inc g i ∧ inc g j ∧ inc g k := by decide
theorem gate_site : ∀ g : J, ∃ i : I, inc g i := by decide
theorem color_site : ∀ b : Bool, ∀ i : I, ∃ g : J, color g = b ∧ inc g i := by decide

def five (f : I → Nat) := f 0 + f 1 + f 2 + f 3 + f 4
def covers (c : I → Nat) (g : J) := ∀ i, inc g i = true → c i = 2
instance (c : I → Nat) (g : J) : Decidable (covers c g) := by unfold covers; infer_instance
def fee (c : I → Nat) (g : J) : Nat := if covers c g then 2 else 1
def charge (c : I → Nat) := five (fun i => c i * quota i)
def choice (a b : J) (i : I) : Nat :=
  if (if !inc a 4 then inc a i else if !inc b 4 then inc b i else inc a i || inc b i)
  then 2 else 1
theorem conflict : ∀ a b : J, color a = false → color b = true →
    charge (choice a b) < 4*fee (choice a b) a + 4*fee (choice a b) b := by decide
theorem range_choice (a b : J) (i : I) : choice a b i = 1 ∨ choice a b i = 2 := by
  unfold choice; split <;> split <;> try split <;> simp
  all_goals simp
end Five
