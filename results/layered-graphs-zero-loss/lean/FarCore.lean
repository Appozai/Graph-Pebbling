import EccTwo
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.Far
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

def Away (G : Graph V) (r x : V) := x ≠ r ∧ ¬ G.adj x r
def Exit (G : Graph V) (r x : V) := ∃ g, G.adj x g ∧ G.adj g r
def Fast (G : Graph V) (r : V) (B : Board V) (x : V) :=
  ∃ g, G.adj x g ∧ G.adj g r ∧ B g=1

noncomputable def far (G : Graph V) (r : V) : List V := by
  classical
  exact G.verts.filter (fun x => decide (Away G r x))
omit [DecidableEq V] in
theorem mem (v : V) : v ∈ far G r ↔ Away G r v := by
  classical
  simp [far,G.complete]
omit [DecidableEq V] in
theorem nodup (G : Graph V) (r : V) : (far G r).Nodup := by
  classical
  exact G.nodup.filter _

def occ (B : Board V) (x : V) := if B x=0 then 0 else 1
noncomputable def gates (G : Graph V) (r : V) (B : Board V) : Board V := by
  classical
  exact fun v => if G.adj v r then B v else 0
def P (G : Graph V) (B : Board V) := mass G (pairs B)
noncomputable def S (G : Graph V) (r : V) (B : Board V) := total (far G r) (occ B)

structure Minimal (G : Graph V) (c : Connected G) (r : V) (B : Board V) : Prop where
  fail : IsOdd2PPFailure G r (piRooted G c r 1) B
  min : ∀ C, IsOdd2PPFailure G r (piRooted G c r 1) C → mass G B ≤ mass G C

variable {c : Connected G} (d : Minimal G c r B)
include d

theorem score : piRooted G c r 1 + 1 ≤ ceilHalfMass G B :=
  (odd2PP_threshold_iff G _ _).mp d.fail.2

theorem odd (v : V) : B v=0 ∨ B v%2=1 := by
  by_cases p : B v=0
  · exact .inl p
  right; apply Classical.byContradiction; intro h
  have e : ceilHalfMass G B = ceilHalfMass G (decAt B v) := by
    apply total_congr; intro x _
    by_cases q : x=v
    · subst x; simp [decAt]; omega
    simp [decAt,q]
  have f : IsOdd2PPFailure G r (piRooted G c r 1) (decAt B v) := by
    refine ⟨fun w => d.fail.1 (delivers_mono G ?_ w),(odd2PP_threshold_iff G _ _).mpr (e ▸ score d)⟩
    intro x; unfold decAt; split <;> subst_vars <;> omega
  have := d.min _ f
  have := mass_decAt G (show 1 ≤ B v by omega)
  omega

theorem filled {x y : V} (b : 2 ≤ B x) (e : G.adj x y) : 1 ≤ B y := by
  by_cases u : 1 ≤ B y
  · exact u
  obtain ⟨C,j,l,m,o⟩ := EccTwo.push e b
  have eq : addBoard (fun z => (C z+1)/2) (single x 1) =
      addBoard (fun z => (B z+1)/2) (single y 1) := by
    funext z
    have ne : x ≠ y := fun p => G.irrefl x (p ▸ e)
    by_cases t : z=x
    · subst z; simp [single,addBoard,ne]; omega
    by_cases i : z=y
    · subst z; simp [single,addBoard,t]; omega
    simp [single,addBoard,t,i,o z t i]
  have k := congrArg (mass G) eq
  rw [mass_add,mass_add,mass_single,mass_single] at k
  change ceilHalfMass G C+1=ceilHalfMass G B+1 at k
  have f : IsOdd2PPFailure G r (piRooted G c r 1) C := by
    refine ⟨?_,(odd2PP_threshold_iff G _ _).mpr (by have := score d; omega)⟩
    rintro ⟨E,p,t⟩; exact d.fail.1 ⟨_,reach_head j p,t⟩
  have := d.min _ f; have := step_mass G j; omega

theorem zero : B r=0 :=
  (thm_odd2pp_failure_structure_part3 G c r _ (Nat.le_refl _) B d.fail).1

theorem gate {v : V} (e : G.adj v r) : B v ≤ 1 :=
  (thm_odd2pp_failure_structure_part3 G c r _ (Nat.le_refl _) B d.fail).2.2 v e

theorem deep {x : V} (h : 2 ≤ B x) : Away G r x ∧ ¬Exit G r x := by
  have no : x ≠ r := by intro t; subst x; have := zero d; omega
  refine ⟨⟨no,fun e => by have := gate d e; omega⟩,?_⟩
  rintro ⟨v,e,g⟩
  have := filled d h e
  have := (thm_odd2pp_failure_structure_part4 G c r _ (Nat.le_refl _) B d.fail).2.1 x v e g h
  omega

theorem budget : P G B + mass G (gates G r B) + S G r B = ceilHalfMass G B ∧
    mass G B = P G B + ceilHalfMass G B := by
  classical
  have sp : total G.verts (fun v => if Away G r v then occ B v else 0) = S G r B := by
    unfold S far
    induction G.verts with
    | nil => rfl
    | cons v l ih =>
      by_cases h : Away G r v <;> simp [h,ih]
  constructor
  · rw [← sp]
    unfold P mass ceilHalfMass
    rw [← total_add,← total_add]; apply total_congr
    intro v _
    by_cases e : G.adj v r
    · have := gate d e; simp [gates,Away,e,pairs]; omega
    by_cases i : v=r
    · subst v; simp [gates,Away,pairs,zero d]
    have := odd d v
    simp [gates,pairs,Away,e,i,occ]; split <;> omega
  unfold P mass ceilHalfMass; rw [← total_add]; apply total_congr
  intro v _; unfold pairs; omega

theorem cheap {A : Board V} (sub : leBoard A B) (win : Solves G A r) :
    P G B+2 ≤ mass G A := by
  have := EccTwo.cheap_forbidden c d.fail.1 A sub win
  have := budget d; have := score d; omega

theorem many : 3 ≤ P G B := by
  apply Nat.le_of_not_gt; intro q
  have o : oddCount G B ≤ supportSize G B := by
    unfold oddCount; rw [filter_len_eq_total_prop,support_count]
    apply total_le_total; intro v _; split <;> split <;> omega
  have := d.fail.2
  exact d.fail.1 (root_routing c r B (by omega) (.inr (show P G B ≤ 2 by omega)))

theorem pairs_far : P G B = total (far G r) (pairs B) := by
  classical
  unfold P mass far
  induction G.verts with
  | nil => rfl
  | cons v l ih =>
    by_cases h : Away G r v
    · simp [h,ih]
    have b : B v ≤ 1 := Nat.le_of_not_gt (fun p => h (deep d p).1)
    simp [h,pairs,show B v/2=0 by omega] at ih ⊢
    exact ih

theorem hot : ∃ x, 2 ≤ B x := by
  obtain ⟨x,h⟩ := remove_one G (pairs B) (show 1 ≤ P G B by have := many d; omega)
  exact ⟨x,by unfold pairs at h; omega⟩

omit d [DecidableEq V] in
theorem Scap (G : Graph V) (r : V) (B : Board V) : S G r B ≤ (far G r).length := by
  unfold S; rw [← Nat.mul_one (far G r).length,← total_const]
  apply total_le_total; intro x _; unfold occ; split <;> omega

theorem price (M : Nat) (j : Nat)
    (lo : mass G (gates G r B)+M ≤ piRooted G c r 1 + j) :
    M+1 ≤ P G B + S G r B + j := by
  have := budget d; have := score d; omega

#print axioms deep
#print axioms many
end Prepub.Far
