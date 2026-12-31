import TenAtoms
import BallPrice
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B C : Board V} {k q : Nat}

/-- A local bound on how many pebbles can be delivered to any one vertex. -/
def Limited (G : Graph V) (B : Board V) (q : Nat) : Prop :=
  ∀ v t, Delivers G B v t → t ≤ q

theorem limited_of_failure {D : Nat} (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d)
    (bad : ¬ Delivers G B r 2) : Limited G B (2 * 2^D - 1) := by
  intro v t h
  obtain ⟨d,le,w⟩ := rad v
  obtain ⟨E,a,u⟩ := h
  have p : 2^d ≤ 2^D := Nat.pow_le_pow_right (by decide) le
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨F,b,f⟩ := delivers_of_walkLen G (k:=2) (B:=E) w (by omega)
  exact bad ⟨F,reach_trans a b,f⟩

/-- A small cut about every candidate target, charging pairs and occupied odd boundary. -/
theorem small_cut (lim : Limited G B q) (many : q < pairSum G B) (x : V) :
    ∃ t : Prepub.Cut G, t.b x = false ∧
      part G (outside G t) (pairs B) + part G (mid G t) (spare B) ≤ q := by
  have no : ¬ Valid G (pairs B) (spare B) (single x (q+1)) (q+1) := by
    intro val
    have eq : mass G (pairs B) = pairSum G B := rfl
    have a := routeAux (.inr (by rw [mass_single]; omega)) (fun _ => 0) val
      (by rw [mass_single]; omega)
    have l : leBoard (pile (pairs B) (spare B) (fun _ => 0)) B := by
      intro v; simp only [pile,pairs,Prepub.spare]; omega
    have h := lim x (q+1) (delivers_iff_coversDist_single.mpr (coversDist_mono G l a))
    omega
  obtain ⟨t,h⟩ := Classical.not_forall.mp no
  unfold cap at h
  refine ⟨t,?_,by omega⟩
  cases b : t.b x with
  | false => rfl
  | true =>
    have eq : part G t.b (single x (q+1)) = q+1 := by
      have e : (fun v => if t.b v then single x (q+1) v else 0) = single x (q+1) := by
        funext v; by_cases u : v=x <;> simp [u,single,b]
      unfold part; rw [e,mass_single]
    omega

def Rim (G : Graph V) (A : V → Prop) (v : V) : Prop :=
  ¬ A v ∧ ∃ u, A u ∧ G.adj u v

theorem rim_size (conn : IsKConnected G k) {A : V → Prop} {x w : V}
    (ax : A x) (aw : ¬ A w) (rw : ¬ Rim G A w) :
    k ≤ sites G (Rim G A) := by
  classical
  let S := G.verts.filter fun v => decide (Rim G A v)
  have mem : ∀ v, v ∈ S ↔ Rim G A v := fun v => by simp [S,G.complete]
  have len : S.length = sites G (Rim G A) := by
    unfold S sites; rw [filter_len_eq_total_prop]
  apply Nat.le_of_not_lt
  intro lt
  have path := conn.2 S (by omega) w x (fun h => rw ((mem _).mp h))
    (fun h => ((mem _).mp h).1 ax)
  have stay : ∀ {u v}, WalkAvoid G S u v → A v → A u := by
    intro u v p
    induction p with
    | refl => exact id
    | @step a b _ off ab _ ih =>
      intro av
      exact Classical.byContradiction fun n => off ((mem a).mpr ⟨n,b,ih av,G.symm ab⟩)
  exact aw (stay path ax)

/-- One occupied component is cut off from the remaining stock. A rim vertex may
    receive one pebble from this component, independently of all later components. -/
structure Region (G : Graph V) (C : Board V) (q k : Nat) (A : V → Prop) where
  occupied : ∀ u, A u → 0 < C u
  count : k ≤ sites G (Rim G A)
  send : ∀ v, Rim G A v → Delivers G (cut C A) v 1
  small : sites G (fun v => Rim G A v ∧ 0 < C v) ≤ q
  pairs : ∀ D : Board V, (∀ v, ¬ A v → ¬ Rim G A v → D v = C v) →
      pairSum G C ≤ pairSum G D + q
  source : ∃ x, A x ∧ 2 ≤ C x

theorem exists_region (conn : IsKConnected G k)
    (lim : Limited G B q) (many : q < pairSum G B) (le : leBoard C B)
    {x : V} (cx : 2 ≤ C x) :
    ∃ A, Nonempty (Region G C q k A) := by
  classical
  obtain ⟨t,bx,small⟩ := small_cut lim many x
  let T := fun v => t.b v = false ∧ 0 < C v
  let A := Join G T x
  have a : A x := .refl ⟨bx,by omega⟩
  have inside : ∀ v, A v → t.a v = false := by
    intro v av
    cases e : t.a v
    · rfl
    have := t.closed v v e (.inl rfl)
    have := av.last.1
    simp_all
  have out : ∀ v, Rim G A v → t.a v = false := by
    rintro v ⟨_,u,j,e⟩
    cases w : t.a v
    · rfl
    have n := t.closed v u w (.inr (G.symm e))
    exact absurd n (by rw [j.last.1]; decide)
  have rim : ∀ v, Rim G A v → 0 < C v → t.b v = true := by
    rintro v ⟨nv,u,j,e⟩ cv
    cases b : t.b v
    · exact (nv (.tail j e ⟨b,cv⟩)).elim
    · rfl
  obtain ⟨w,tw⟩ : ∃ w, t.a w = true := by
    apply Classical.byContradiction
    intro none
    have l : pairSum G B ≤ part G (outside G t) (pairs B) := by
      apply total_le_total
      intro v _
      have h : t.a v = false := by cases a : t.a v; rfl; exact (none ⟨v,a⟩).elim
      simp [outside,h,pairs]
    omega
  refine ⟨A,⟨⟨fun _ j => j.last.2,rim_size conn a (fun h => by have := inside w h; simp_all)
    (fun h => by have := out w h; simp_all),?_,?_,?_,x,a,cx⟩⟩⟩
  · rintro v ⟨nv,u,j,e⟩
    have b : Join G A x u := by
      clear e
      change Join G T x u at j
      induction j with
      | refl => exact .refl a
      | tail h g z ih => exact .tail ih g (.tail h g z)
    apply Can.deliver.mp
    apply (Seven.go b e nv).more
    intro y
    by_cases h : A y
    · have pos := h.last.2
      by_cases i : y=x
      · subst y; simp [addBoard,onSet,cut,single,a]; omega
      simp [addBoard,onSet,cut,single,h,i]; omega
    have n : y ≠ x := fun i => h (i.symm ▸ a)
    simp [addBoard,onSet,cut,single,h,n]
  · apply Nat.le_trans _ small
    unfold sites part mass
    rw [← total_add]
    apply total_le_total
    intro v _
    split
    next h =>
      have a0 := out v h.1
      have b1 := rim v h.1 h.2
      have := le v
      have := h.2
      simp only [outside,mid,a0,b1,Bool.not_false,Bool.true_and,ite_true,pairs,Prepub.spare]
      omega
    next => omega
  · intro D eq
    suffices bd : pairSum G C ≤ pairSum G D + part G (outside G t) (pairs B) by omega
    unfold pairSum part mass
    rw [← total_add]
    apply total_le_total
    intro v _
    cases av : t.a v with
    | false => have := le v; simp [outside,pairs,av]; omega
    | true =>
      have s := eq v (fun h => by have := inside v h; simp_all)
        (fun h => by have := out v h; simp_all)
      rw [s]; omega
end TenNext
#print axioms TenNext.exists_region
