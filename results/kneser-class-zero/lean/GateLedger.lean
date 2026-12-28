import GateSurplus
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {C : Board Pt}

def busy (C : Board Pt) (x : Pt) := if 2 ≤ C x then 1 else 0
def count (C : Board Pt) := total sources (busy C)
def capped (C : Board Pt) := total sources (fun x => min (C x/2) 3)
def bonusSum (C : Board Pt) :=
  credit w0 C + credit w1 C + credit w2 C + credit w3 C + credit w4 C

theorem mem {v : Pt} : v ∈ sources ↔ net v=7 := by
  simp [sources,graph.complete]
theorem unique_sources : sources.Nodup := graph.nodup.filter _

theorem base_sum (C : Board Pt) :
    base w0 C + base w1 C + base w2 C + base w3 C + base w4 C = 7*count C := by
  unfold base count; simp only [←total_scale_left,←total_add]
  apply total_congr
  intro x hx
  have v := mem.mp hx
  unfold net at v
  unfold value busy
  split <;> omega

theorem pairs (C : Board Pt) :
    mass graph (zPairs C) = total sources (fun x => C x/2) := by
  unfold zPairs mass sources
  generalize graph.verts = xs
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases e : net v = 7 <;> simp [e,ih]

theorem split_pairs (C : Board Pt) :
    2*mass graph (zPairs C) = 2*capped C + (excessPairs w0 C + excessPairs w1 C +
      excessPairs w2 C + excessPairs w3 C + excessPairs w4 C) := by
  rw [pairs]
  unfold capped excessPairs
  simp only [←total_scale_left,←total_add]
  apply total_congr
  intro x hx
  have q := (low_props _ (mem.mp hx)).2.1
  have id (w : Board Pt) : 4*over w C x = extra w x * (C x/2-3) := by
    unfold over extra; split <;> simp
  have v := congrArg (fun z => z*(C x/2-3)) q
  simp only [Nat.add_mul,←id] at v
  omega

theorem ledger (h : ¬ Solves graph C 0) :
    8*mass graph C + 4*mass graph (zEven C) + mass graph (excess C) +
      7*count C + bonusSum C ≤ 1040 + 2*capped C := by
  have a := (charged band0 h).1
  have b := (charged band1 h).1
  have c := (charged band2 h).1
  have d := (charged band3 h).1
  have e := (charged band4 h).1
  have := split_pairs C
  have := base_sum C
  have t := accounting h
  unfold bonusSum; unfold bill at t
  omega

theorem bounded (k : Nat) (small : ∀ x, net x=7 → C x < 2*k+2) :
    mass graph (zPairs C) ≤ k*count C := by
  rw [pairs]; unfold count; rw [←total_scale_left]
  apply total_le_total; intro x hx
  have := small x (mem.mp hx)
  unfold busy; split <;> simp <;> omega

theorem cap_limit (C : Board Pt) :
    capped C ≤ 3*count C ∧ capped C ≤ mass graph (zPairs C) := by
  rw [pairs]
  unfold capped count
  rw [←total_scale_left]
  constructor
  · apply total_le_total; intro x _; unfold busy; split <;> omega
  apply total_le_total; intro x _; omega

theorem none {C : Board Pt} (h : ¬ ∃ x, net x=7 ∧ 2 ≤ C x) : count C=0 :=
  total_zero_of_all_zero (by
    intro x hx
    simp [busy,show ¬2 ≤ C x from fun t => h ⟨x,mem.mp hx,t⟩])

theorem positive {x : Pt} (j : net x=7) (b : 2 ≤ C x) : 1 ≤ count C := by
  have h := le_total_of_mem (f:=busy C) (mem.mpr j)
  unfold count; unfold busy at *; simpa [b] using h

theorem large (h : ¬ Solves graph C 0) {x : Pt} (j : net x=7) (b : 8 ≤ C x) :
    20 ≤ bonusSum C := by
  obtain ⟨a,d,e,f,g⟩ := (low_props x j).1
  have := big_credit band0 h a b
  have := big_credit band1 h d b
  have := big_credit band2 h e b
  have := big_credit band3 h f b
  have := big_credit band4 h g b
  unfold bonusSum; omega

theorem medium (h : ¬ Solves graph C 0) (small : ∀ x, net x=7 → C x < 8)
    {x : Pt} (j : net x=7) (b : 4 ≤ C x) :
    12 ≤ bonusSum C ∧ (6 ≤ C x → 16 ≤ bonusSum C) := by
  have v := (low_props x j).2.1
  have a := fun r => bonus band0 h small (x:=x) r b
  have d := fun r => bonus band1 h small (x:=x) r b
  have e := fun r => bonus band2 h small (x:=x) r b
  have f := fun r => bonus band3 h small (x:=x) r b
  have g := fun r => bonus band4 h small (x:=x) r b
  unfold extra at v
  unfold bonusSum
  split at v <;> split at v <;> split at v <;> split at v <;> split at v <;> omega

theorem below130 (h : ¬ Solves graph C 0) : mass graph C ≤ 130 := by
  have := ledger h; have := cap_limit C; omega
end Prepub.K94.Packing
