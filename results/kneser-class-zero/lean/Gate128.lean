import GateThree
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {C : Board Pt}

def gap (C : Board Pt) (i : Idx) := 196 - tally (chart i) C + 8*C (hub i)
def sumFive (f : Idx → Nat) := f 0 + f 1 + f 2 + f 3 + f 4

theorem gates (C : Board Pt) : 8*sumFive (fun i => C (hub i)) = mass graph (excess C) := by
  have eq : excess C = addBoard (addBoard (addBoard (addBoard
      (single (hub 0) (8*C (hub 0))) (single (hub 1) (8*C (hub 1))))
      (single (hub 2) (8*C (hub 2)))) (single (hub 3) (8*C (hub 3)))) (single (hub 4) (8*C (hub 4))) := by
    have v : ∀ x, net x-8 = (if x=hub 0 then 8 else 0) + (if x=hub 1 then 8 else 0) +
        (if x=hub 2 then 8 else 0) + (if x=hub 3 then 8 else 0) + (if x=hub 4 then 8 else 0) := by decide
    have u (x y : Pt) : (if x=y then 8 else 0)*C x = single y (8*C y) x := by
      by_cases t : x=y <;> simp [single,t]
    funext x; unfold excess; rw [v]; simp only [Nat.add_mul,u,addBoard]
  rw [eq]; simp only [mass_add,mass_single,sumFive,Nat.mul_add]

theorem gap_sum (h : Losing C) :
    sumFive (gap C) + 8*mass graph C + 4*mass graph (zEven C) =
      1040+2*mass graph (zPairs C) := by
  have a := plain ok0 h; have b := plain ok1 h; have c := plain ok2 h
  have d := plain ok3 h; have e := plain ok4 h
  have v := accounting h
  rw [←gates] at v
  unfold sumFive bill at v
  dsimp only at v
  change (196-tally w0 C+8*C (hub 0))+(196-tally w1 C+8*C (hub 1))+
    (196-tally w2 C+8*C (hub 2))+(196-tally w3 C+8*C (hub 3))+
    (196-tally w4 C+8*C (hub 4))+_+_ = _
  omega

theorem three_small (f : Idx → Nat) (m : sumFive f < 24) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i < 8 ∧ f j < 8 ∧ f k < 8 := by
  apply Classical.byContradiction; intro no
  have cut (i j k : Idx) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      8 ≤ f i ∨ 8 ≤ f j ∨ 8 ≤ f k := by
    have bad := fun r t u => no ⟨i,j,k,a,b,c,r,t,u⟩
    apply Classical.byContradiction; intro e; exact bad (by omega) (by omega) (by omega)
  have := cut 0 1 2 (by decide) (by decide) (by decide)
  have := cut 0 1 3 (by decide) (by decide) (by decide)
  have := cut 0 1 4 (by decide) (by decide) (by decide)
  have := cut 0 2 3 (by decide) (by decide) (by decide)
  have := cut 0 2 4 (by decide) (by decide) (by decide)
  have := cut 0 3 4 (by decide) (by decide) (by decide)
  have := cut 1 2 3 (by decide) (by decide) (by decide)
  have := cut 1 2 4 (by decide) (by decide) (by decide)
  have := cut 1 3 4 (by decide) (by decide) (by decide)
  have := cut 2 3 4 (by decide) (by decide) (by decide)
  unfold sumFive at m; omega

def Quiet (C : Board Pt) := ∀ x, net x=7 → C x ≤ 1

theorem calm_of (u : Quiet C) (i : Idx) : Calm (chart i) C :=
  fun x a b => u x (((sizes i).2 x).2 a b)

theorem pairless (u : Quiet C) : mass graph (zPairs C)=0 := by
  rw [pairs]
  exact total_zero_of_all_zero fun x j => by have := u x (mem.mp j); omega

theorem good_of (u : Quiet C) (i : Idx) (t : gap C i < 8) : Good C i := by
  unfold gap at t
  exact ⟨⟨calm_of u i,by unfold Close; omega⟩,by omega⟩

theorem no_small (h : Losing C) (u : Quiet C) : 24 ≤ sumFive (gap C) := by
  apply Nat.le_of_not_gt; intro lt
  obtain ⟨i,j,k,a,b,c,p,q,r⟩ := three_small _ lt
  exact forbid h (good_of u i p) (good_of u j q) (good_of u k r) a b c

theorem quiet_cap (h : Losing C) (u : Quiet C) :
    8*mass graph C+4*mass graph (zEven C) ≤ 1016 := by
  have := gap_sum h; have := no_small h u; have := pairless u; omega

theorem local128 (C : Board Pt) (m : 128 ≤ mass graph C) : Solves graph C 0 := by
  apply Classical.byContradiction
  intro bad
  have := quiet_cap bad (quiet bad m)
  omega

theorem upper128 : HasUpperPrice graph 128 := transport 128 local128

theorem bounds128 : 126 ≤ piK graph connected 1 ∧ piK graph connected 1 ≤ 128 :=
  ⟨bounds.1,piK_le_of_upper _ connected _ upper128⟩
end Prepub.K94.Packing
