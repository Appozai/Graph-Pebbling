import GridSchedule
open GraphPebbling.Core GraphPebbling.PaperE
namespace Prepub.Grid
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {U V X Y : Type} [DecidableEq U] [DecidableEq V] [DecidableEq X] [DecidableEq Y]
  {F : Graph U} {G : Graph V} {H : Graph X} {K : Graph Y}

/-- An arm starts at the target. Chords and additional vertices are allowed. -/
structure Arm (G : Graph V) (r : V) (a : Nat) where
  atV : Fin (a+1) → V
  root : atV 0=r
  inj : ∀ i j, atV i=atV j → i=j
  edge : ∀ {i j}, (PathGraph (a+1)).adj i j → G.adj (atV i) (atV j)

def Select (G : Graph V) (r : V) (b : Nat) := ∀ (C : Board V) (q : Nat),
  b*q ≤ mass G C → ∃ a, ∃ f : Arm G r a, 2^a*q ≤ mass (PathGraph (a+1)) (fun i => C (f.atV i))

variable {r : V} {a b : Nat}

theorem one_arm (f : Arm G r a) (p : ∀ v, ∃ i, f.atV i=v) : Select G r (2^a) := by
  intro C q m
  refine ⟨a,f,Nat.le_trans m ?_⟩
  rw [←pushBoard_mass (PathGraph (a+1)) G f.atV]
  apply mass_mono;intro v;obtain ⟨i,rfl⟩ := p v
  exact pushBoard_ge_point _ f.atV (fun i => C (f.atV i)) i

theorem two_arms (f : Arm G r a) (g : Arm G r b)
    (p : ∀ v, (∃ i, f.atV i=v) ∨ ∃ j,g.atV j=v) : Select G r (2^a+2^b) := by
  intro C q m
  let A := fun i => C (f.atV i)
  let B := fun j => C (g.atV j)
  have t : leBoard C (addBoard (pushBoard (PathGraph (a+1)) f.atV A)
      (pushBoard (PathGraph (b+1)) g.atV B)) := by
    intro v;unfold addBoard;rcases p v with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact Nat.le_add_right_of_le (pushBoard_ge_point _ f.atV A i)
    exact Nat.le_add_left_of_le (pushBoard_ge_point _ g.atV B j)
  have u := mass_mono G t
  rw [mass_add,pushBoard_mass,pushBoard_mass] at u
  rw [Nat.add_mul] at m
  by_cases e : 2^a*q ≤ mass (PathGraph (a+1)) A
  · exact ⟨a,f,e⟩
  exact ⟨b,g,show 2^b*q ≤ mass (PathGraph (b+1)) B by omega⟩

theorem select_larger (s : Select G r a) (m : a ≤ b) : Select G r b :=
  fun C q h => s C q (Nat.le_trans (Nat.mul_le_mul_right _ m) h)

def leftSegment {m : Nat} (r : Fin m) : Arm (PathGraph m) r r.val where
  atV i := ⟨r.val-i.val,by omega⟩
  root := Fin.ext (by simp)
  inj := by
    intro i j e;apply Fin.ext;have := congrArg Fin.val e;dsimp at this;omega
  edge := by
    intro i j h
    change i.val+1=j.val ∨ j.val+1=i.val at h
    change r.val-i.val+1=r.val-j.val ∨ r.val-j.val+1=r.val-i.val
    omega

def rightSegment {m : Nat} (r : Fin m) : Arm (PathGraph m) r (m-1-r.val) where
  atV i := ⟨r.val+i.val,by omega⟩
  root := Fin.ext (by simp)
  inj := by
    intro i j e;apply Fin.ext;have := congrArg Fin.val e;dsimp at this;omega
  edge := by
    intro i j h
    change i.val+1=j.val ∨ j.val+1=i.val at h
    change r.val+i.val+1=r.val+j.val ∨ r.val+j.val+1=r.val+i.val
    omega

theorem split_pow (p : 1 ≤ a) (q : 1 ≤ b) : 2^a+2^b ≤ 2^(a+b) := by
  have i := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show a+1 ≤ a+b by omega)
  have j := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show b+1 ≤ a+b by omega)
  rw [Nat.pow_succ] at i j;omega

def armCost {m : Nat} (r : Fin m) :=
  if r.val=0 ∨ r.val=m-1 then 2^(m-1) else 2^r.val+2^(m-1-r.val)

theorem armCost_le {m : Nat} (r : Fin m) : armCost r ≤ 2^(m-1) := by
  unfold armCost;split
  · omega
  have := split_pow (a:=r.val) (b:=m-1-r.val) (by omega) (by omega)
  rwa [show r.val+(m-1-r.val)=m-1 by omega] at this

theorem path_select {m : Nat} (r : Fin m) : Select (PathGraph m) r (armCost r) := by
  have left (v : Fin m) (p : v.val ≤ r.val) : ∃ i,(leftSegment r).atV i=v := by
    refine ⟨⟨r.val-v.val,by omega⟩,?_⟩
    apply Fin.ext;dsimp [leftSegment];omega
  have right (v : Fin m) (p : r.val ≤ v.val) : ∃ i,(rightSegment r).atV i=v := by
    refine ⟨⟨v.val-r.val,by omega⟩,?_⟩
    apply Fin.ext;dsimp [rightSegment];omega
  unfold armCost;split
  · rename_i h;rcases h with q|q
    · have t := one_arm (rightSegment r) (fun v => right v (by omega))
      simpa [q] using t
    have t := one_arm (leftSegment r) (fun v => left v (by omega))
    exact select_larger t (Nat.pow_le_pow_right (by decide) (by omega))
  exact two_arms (leftSegment r) (rightSegment r) (fun v =>
    (Nat.le_total v.val r.val).elim (fun p => .inl (left v p)) (fun p => .inr (right v p)))
end Prepub.Grid
