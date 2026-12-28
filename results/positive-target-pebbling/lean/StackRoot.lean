import StrongTarget
import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.Stack
open scoped Classical
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x : V} {k t m : Nat}

/-- A two-sided separation, with the specified root on the right. -/
def splits (c : Cut G) (r : V) := (∃ x, c.a x=true) ∧ c.b r=false

theorem absent (sh : Shared G) (C : Board V) (e : C r=0) (pos : 1 ≤ t)
    (cheap : G.order+2*t ≤ mass G C+2)
    (cut : ∀ c : Cut G, splits c r → mass G (outer c) + 4*t ≤ mass G C+2) :
    CoversDist G C (single r t) := by
  have de := decomp G C
  have emp (x) (a : 1 ≤ single r t x) : C x=0 := by
    by_cases h : x=r
    · subst x;exact e
    simp [single,h] at a
  have sop : supportSize G (single r t)=1 := by
    rw [support_count,show (fun i => if 0 < single r t i then 1 else 0)=single r 1 by
      funext i;by_cases v : i=r <;> simp [single,v] <;> omega,mass_single]
  have base : mass G (spare C)+1 ≤ G.order := by
    rw [←mass_single G r 1,←mass_add]
    rw [show G.order=mass G (fun _ => 1) by unfold Graph.order mass;rw [total_const,Nat.mul_one]]
    apply mass_mono;intro i
    by_cases n : i=r
    · subst i;simp [spare,addBoard,single,e]
    simp [addBoard,single,n,spare];omega
  let l := 2*t-mass G (pairs C)
  have v : Valid G (pairs C) (spare C) (single r t) l := by
    intro c;unfold cap l
    by_cases u : ∃ i,c.a i=true
    · cases b : c.b r with
      | false =>
        have := cut c ⟨u,b⟩
        have := count_out c C _ emp
        omega
      | true =>
        have a : part G c.b (single r t)=t := by
          rw [part,show (fun i => if c.b i then single r t i else 0)=single r t by
            funext i;by_cases p : i=r <;> simp [single,p,b],mass_single]
        omega
    have h : part G (outside G c) (pairs C)=mass G (pairs C) := by
      apply total_congr;intro i _
      have f : c.a i=false := by cases w : c.a i <;> first | rfl | exact False.elim (u ⟨i,w⟩)
      simp [outside,f]
    omega
  apply coversDist_mono G _ (route sh (fun _ => 0) v (by rw [mass_single];unfold l;omega))
  intro z;simp only [pile,pairs,spare];omega

theorem stacked (sh : Shared G) (C : Board V)
    (cheap : G.order+2*t ≤ mass G C+2)
    (cut : ∀ c : Cut G, splits c r → mass G (outer c)+4*t ≤ mass G C+2) :
    CoversDist G C (single r t) := by
  induction t generalizing C with
  | zero => exact noDemand G _ (mass_single G r 0)
  | succ t ih =>
    by_cases p : 1 ≤ C r
    · have l := mass_decAt G p
      apply coversDist_of_decAt G p (show 1 ≤ single r (t+1) r by simp [single])
      rw [show decAt (single r (t+1)) r=single r t by
        funext i;by_cases v : i=r <;> simp [decAt,single,v]]
      exact ih _ (by omega) (by intro c e;have := cut c e;omega)
    exact absent sh C (by omega) (by omega) cheap cut

theorem root_iff (con : Connected G) (ord : 2 ≤ G.order) (sh : Shared G) (r : V)
    (pos : 1 ≤ t) (m : Nat) :
    piRooted G con r t ≤ m ↔ G.order+2*t ≤ m+2 ∧
      ∀ c : Cut G, splits c r → mass G (outer c)+4*t ≤ m+2 := by
  constructor
  · intro q;refine ⟨by have := piRooted_ge_n_add_2t_sub_2 G con ord r t pos;omega,?_⟩
    rintro c ⟨⟨x,a⟩,b⟩;have := sep_root con c a b pos;omega
  rintro ⟨p,u⟩
  apply piRooted_le_of_upper G con
  intro C h;apply delivers_iff_coversDist_single.mpr
  exact stacked sh C (by omega) (by intro c s;have := u c s;omega)

theorem global_iff (con : Connected G) (ord : 2 ≤ G.order) (sh : Shared G)
    (pos : 1 ≤ t) (m : Nat) : piK G con t ≤ m ↔ G.order+2*t ≤ m+2 ∧
      ∀ c : Cut G, ∀ r, splits c r → mass G (outer c)+4*t ≤ m+2 := by
  constructor
  · intro q
    refine ⟨by have := piK_ge_n_add_2t_sub_2 G con ord t pos;omega,?_⟩
    intro c r;exact ((root_iff con ord sh r pos m).mp
      (Nat.le_trans (piRooted_le_piK G con r t) q)).2 c
  rintro ⟨p,u⟩;apply piK_le_of_upper G con
  intro r C l
  have := (root_iff con ord sh r pos m).mpr ⟨p,fun c => u c r⟩
  exact (piRooted_spec G con r t).1 C (by omega)
end Prepub.Stack
