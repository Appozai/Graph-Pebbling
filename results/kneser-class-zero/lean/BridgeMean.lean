import BridgeCost
open GraphPebbling.Core Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r g h x y z : V} {C D : Board V} {L : Rooms G r}

variable {T : Marks L} (M : Bridges T)
noncomputable def edgeBit (i j : V) := flag (M.linkAt i j)
omit [DecidableEq V] in
theorem multsum (f : Board V) (u : ∀ i, ¬G.adj r i → f i=0) :
    mass G (fun i => mass G (fun j => edgeBit M i j * (f i+f j))) =
    M.d*mass G f + M.d*mass G f := by
  have rowEq (i) (q : G.adj r i) : mass G (edgeBit M i)=M.d := M.row i q
  have sym (j i) : edgeBit M j i=edgeBit M i j := by
    have e : M.linkAt j i ↔ M.linkAt i j := ⟨M.sym,M.sym⟩
    simp [edgeBit,e]
  have row (i : V) : mass G (fun j => edgeBit M i j * f i) = M.d * f i := by
    by_cases q : G.adj r i
    · rw [←rowEq i q]
      unfold mass;rw [Nat.mul_comm (total _ _),←total_scale_left]
      apply total_congr;intro j _;exact Nat.mul_comm _ _
    simp only [u i q,Nat.mul_zero]
    exact total_zero_of_all_zero (fun _ _ => rfl)
  have eq : (fun i => mass G (fun j => edgeBit M i j * (f i + f j))) =
      addBoard (fun i => M.d*f i) (fun i => mass G (fun j => edgeBit M j i * f j)) := by
    funext i
    rw [show (fun j => edgeBit M i j * (f i+f j)) =
        addBoard (fun j => edgeBit M i j * f i) (fun j => edgeBit M j i * f j)
        by funext j; simp only [addBoard,Nat.mul_add,sym j i],mass_add,row]
    rfl
  rw [eq,mass_add,swap_sums G (fun i j => edgeBit M j i*f j)]
  simp only [row]; simp only [mass,total_scale_left]

noncomputable def doubleSum (G : Graph V) (f : V → Board V) :=
  mass G (fun i => mass G (f i))

theorem addtwice (G : Graph V) (f e : V → Board V) :
    doubleSum G (fun i j => f i j + 2*e i j) = doubleSum G f + 2*doubleSum G e := by
  simp only [doubleSum,mass,total_add,total_scale_left]

include M in
theorem adjusted (bad : Miss G C r) :
    mass G (countAt T C) ≤ mass G (quota L) + mass G (missBit L C) := by
  have a (g) (q : ¬G.adj r g) : countAt T C g = 0 := by
    apply total_zero_of_all_zero;intro x _
    have n : ¬inside L g x := fun v => q (owner L v)
    have b : ¬T.tag g x := fun v => q (T.valid v).1
    simp [tally,n,b]
  have b (g) (q : ¬G.adj r g) : quota L g=0 := by
    apply total_zero_of_all_zero;intro x _
    exact ite_eq_right (show ¬inside L g x from fun v => q (owner L v))
  let pair := fun (f : Board V) i j => edgeBit M i j*(f i + f j)
  have t : doubleSum G (pair (countAt T C)) ≤
      doubleSum G (fun i j => pair (quota L) i j + 2*fee M C i j) := by
    apply mass_mono;intro i;apply mass_mono;intro j
    by_cases q : M.linkAt i j
    · simpa [pair,edgeBit,flag,q] using compare_fee M bad q
    simp [pair,edgeBit,flag,q]
  rw [addtwice G (pair (quota L)) (fee M C)] at t
  have l (f : Board V) (h : ∀ i, ¬G.adj r i → f i=0) :
      doubleSum G (pair f) = M.d *mass G f + M.d*mass G f := multsum M f h
  rw [l _ a,l _ b] at t
  have p : doubleSum G (fee M C) ≤ M.d * mass G (missBit L C) := fees M C
  apply Nat.le_of_mul_le_mul_left _ M.pos
  rw [Nat.mul_add];omega

theorem fullcount (T : Marks L) (bad : Miss G C r) :
    mass G C + mass G (missBit L C) ≤ mass G (countAt T C) + mass G (freeCount L) := by
  unfold countAt;rw [swap_sums G (fun g x => tally T g x (C x))]
  rw [←mass_add,←mass_add];apply mass_mono; intro x
  change C x + missBit L C x ≤ mass G (fun i => tally T i x (C x)) + freeCount L x
  by_cases t : x=r
  · subst x;rw [zero bad,show missBit L C r=0 by simp [missBit,flag,loose]];omega
  by_cases p : ∃ i, inside L i x
  · obtain ⟨i,u⟩ := p
    have l := le_total_of_mem (f:=fun g => tally T g x (C x)) (G.complete i)
    change tally T i x (C x) ≤ mass G _ at l
    rw [show tally T i x (C x)=C x by simp [tally,u]] at l
    rw [show missBit L C x=0 by simp [missBit,flag,show ¬loose L x from fun a => a.2 i u]];omega
  have e : loose L x := ⟨t,fun i v => p ⟨i,v⟩⟩
  obtain ⟨i,j,n,u,v⟩ := T.twice x e
  have q : leBoard (addBoard (single i (C x/2)) (single j (C x/2)))
      (fun g => tally T g x (C x)) := by
    intro z;by_cases a : z=i
    · subst z;simp [tally,u,e.2 i,addBoard,single,n]
    by_cases b : z=j
    · subst z;simp [tally,v,e.2 j,addBoard,single,a]
    simp [addBoard,single,a,b]
  have w := mass_mono G q;rw [mass_add,mass_single,mass_single] at w
  simp [freeCount,missBit,flag,e];split <;> omega

include M in
theorem bridge_price : HasRootedUpper G r 1 G.order := by
  intro C m;apply Classical.byContradiction;intro no
  have := fullcount T (C:=C) no;have := adjusted M (C:=C) no;have := account L;omega
end Prepub.Paired
