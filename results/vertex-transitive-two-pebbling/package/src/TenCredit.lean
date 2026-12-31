import TenBounds
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

/-- Every middle has an alternative gate after excluding one prescribed site. -/
def Wide (G : Graph V) (r : V) : Prop :=
  ∀ x, Mid G r x → ∀ a, ∃ y, G.adj x y ∧ G.adj y r ∧ y ≠ a

theorem gates_unique (bad : ¬ Delivers G B r 2) {x y : V}
    (xr : G.adj x r) (yr : G.adj y r) (p : 2 ≤ B x) (q : 2 ≤ B y) : x = y := by
  apply Classical.byContradiction
  intro n
  apply bad
  refine (delivers_split G B r 1 1).mpr ⟨single x 2,single y 2,?_,near_two xr (lone x 2),near_two yr (lone y 2)⟩
  intro v
  by_cases a : v = x
  · subst v; simp [addBoard,single,n,p]
  by_cases b : v = y
  · subst v; simp [addBoard,single,Ne.symm n,q]
  simp [addBoard,single,a,b]

/-- With two possible exits, avoid leaving three pebbles at the last gate.
    This improves the ordinary distance-two credit bound by one. -/
theorem credit_one (wide : Wide G r) (zero : B r = 0)
    (cap : ∀ y, G.adj y r → B y ≤ 2) (off : ∀ x, Outer G r x → B x ≤ 1)
    (fail : ¬ Delivers G B r 2) : mass G (credit G r B) ≤ G.order + 1 := by
  classical
  induction hn : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases act : ∃ x, ¬ G.adj x r ∧ 2 ≤ B x
    · obtain ⟨x,far,k⟩ := act
      have mid : Mid G r x := by
        have ne : x ≠ r := fun e => by subst x; omega
        exact ⟨ne,far,Classical.byContradiction fun t => by have := off x ⟨ne,far,t⟩; omega⟩
      obtain ⟨y,e,g,small⟩ : ∃ y, G.adj x y ∧ G.adj y r ∧ B y ≤ 1 := by
        by_cases q : ∃ a, G.adj a r ∧ 2 ≤ B a
        · obtain ⟨a,ar,pa⟩ := q
          obtain ⟨y,e,g,ne⟩ := wide x mid a
          exact ⟨y,e,g,by have h : ¬ 2 ≤ B y := fun t => ne (gates_unique fail g ar t pa); omega⟩
        obtain ⟨y,e,g⟩ := mid.2.2
        exact ⟨y,e,g,by have h : ¬ 2 ≤ B y := fun u => q ⟨y,g,u⟩; omega⟩
      obtain ⟨C,l,a,b,o⟩ := EccTwo.push e k
      have z : C r=0 := (o r (Ne.symm mid.1) (fun t => G.irrefl r (t ▸ g))).trans zero
      have f : ¬ Delivers G C r 2 := by
        rintro ⟨F,j,h⟩; exact fail ⟨F,reach_head l j,h⟩
      have m := step_mass G l
      have cap' : ∀ u, G.adj u r → C u ≤ 2 := by
        intro u ur
        by_cases uy : u=y
        · subst u; omega
        rw [o u (fun t => far (t ▸ ur)) uy]
        exact cap u ur
      have off' : ∀ u, Outer G r u → C u ≤ 1 := by
        intro u ou
        rw [o u (fun t => ou.2.2 (t.symm ▸ mid.2.2)) (fun t => ou.2.1 (t.symm ▸ g))]
        exact off u ou
      have q := ih _ (show mass G C < n by omega) z cap' off' f rfl
      have eq : addBoard (credit G r C) (single x 1) =
          addBoard (credit G r B) (single y 1) := by
        funext v
        have ne : x ≠ y := fun t => G.irrefl x (t ▸ e)
        by_cases vx : v=x
        · subst v; simp [credit,addBoard,single,ne,far]; omega
        by_cases vy : v=y
        · subst v; simp [credit,addBoard,single,vx,g,b]
        simp [credit,addBoard,single,vx,vy,o v vx vy]
      have v := congrArg (mass G) eq
      rw [mass_add,mass_add,mass_single,mass_single] at v; omega
    obtain ⟨x,bd⟩ : ∃ x, ∀ v, 2 ≤ B v → v=x := by
      by_cases p : ∃ x, 2 ≤ B x
      · obtain ⟨x,k⟩ := p
        have a : ∀ v, 2 ≤ B v → G.adj v r :=
          fun v t => Classical.byContradiction fun u => act ⟨v,u,t⟩
        exact ⟨x,fun v t => gates_unique fail (a v t) (a x k) t k⟩
      exact ⟨r,fun v t => (p ⟨v,t⟩).elim⟩
    have cl : leBoard (credit G r B) (addBoard (fun _ => 1) (single x 1)) := by
      intro v
      by_cases u : 2 ≤ B v
      · have g : G.adj v r := Classical.byContradiction fun t => act ⟨v,t,u⟩
        have l := cap v g
        simp [credit,addBoard,single,g,← bd v u]; omega
      simp only [credit,addBoard,single]; split <;> omega
    have v := mass_mono G cl
    rw [mass_add,mass_single,show mass G (fun _ => 1) = G.order from Seven.total_one] at v
    exact v

theorem reaches_rest (F : TokenFrame G r) (z : B r = 0) : Reach G B (F.rest B) := by
  have z' : F.rest B r = 0 := by
    have no : ¬ Outer G r r := fun t => t.1 rfl
    have nm : ¬ Mid G r r := fun t => t.1 rfl
    simp [TokenFrame.rest,no,nm,z]
  have same : ∀ C : Board V, C r = 0 → cut C (fun v => v ≠ r) = C := by
    intro C h
    funext v
    by_cases e : v = r <;> simp [cut,e,h]
  have s := TokenFrame.settle (TokenFrame.closed_all (F:=F) (C:=B))
  rwa [same B z,same (F.rest B) z'] at s

open Classical in
noncomputable def loadAt (F : TokenFrame G r) (B : Board V) (y : V) : Nat :=
  total G.verts fun x => if Outer G r x ∧ F.a x = y then B x - 1 else 0

def Paid (F : TokenFrame G r) (B : Board V) : Prop :=
  ∀ y, Mid G r y → B y + (if 0 < B y then 1 else 0) + loadAt F B y ≤ 2 + 2 * (F.rest B y / 2)

theorem credit_score (F : TokenFrame G r) (z : B r = 0) (pay : Paid F B) :
    mass G B + supportSize G B + 2 ≤ 2 * mass G (credit G r (F.rest B)) := by
  classical
  let extra := fun x => if Outer G r x then B x - 1 else 0
  have eq : mass G (loadAt F B) = mass G extra :=
    Seven.push (G:=G) G.verts F.a (Outer G r) (fun v => B v - 1)
  rw [support_count]
  conv => lhs; rhs; rw [← mass_single G r 2]
  apply Nat.le_of_add_le_add_right (b := mass G (loadAt F B))
  conv => rhs; rw [eq]
  unfold mass
  simp only [← total_scale_left,← total_add]
  apply total_le_total
  intro v _
  have off : ¬ Mid G r v → loadAt F B v = 0 := by
    intro h
    apply total_zero_of_all_zero
    intro x _
    have no : ¬ (Outer G r x ∧ F.a x = v) := fun t => h (t.2 ▸ (F.outer x t.1).2)
    exact ite_eq_right no
  by_cases o : Outer G r v
  · have m : ¬ Mid G r v := fun t => o.2.2 t.2.2
    simp only [extra,ite_eq_left o,off m,single,ite_eq_right o.1,credit,ite_eq_right o.2.1]
    split <;> omega
  by_cases m : Mid G r v
  · have p := pay v m
    simp only [extra,ite_eq_right o,single,ite_eq_right m.1,credit,ite_eq_right m.2.1]
    omega
  simp only [off m,extra,ite_eq_right o]
  by_cases e : v=r
  · subst v; simp [single,credit,z,G.irrefl] <;> omega
  have g := near_of e o m
  simp only [single,ite_eq_right e,credit,ite_eq_left g,F.rest_near B g]
  split <;> omega

theorem paid_solves (c : Connected G) (wide : Wide G r) (F : TokenFrame G r)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (pay : Paid F B) : Delivers G B r 2 := by
  apply Classical.byContradiction
  intro bad
  have z := root_empty c s bad
  have rs := reaches_rest F z
  have fail : ¬ Delivers G (F.rest B) r 2 :=
    fun ⟨E,q,e⟩ => bad ⟨E,reach_trans rs q,e⟩
  have z' : F.rest B r = 0 := by
    have no : ¬ Outer G r r := fun t => t.1 rfl
    have nm : ¬ Mid G r r := fun t => t.1 rfl
    simp [TokenFrame.rest,no,nm,z]
  have n := piRooted_ge_order G c r
  have p := piRooted_le_piK G c r 1
  have sz := support_zero_sum G B
  have pos : 1 ≤ zeroCount G B := by
    have m : r ∈ G.verts.filter (fun v => decide (B v = 0)) := by simp [G.complete,z]
    exact List.length_pos_of_mem m
  have cap : ∀ v, G.adj v r → F.rest B v ≤ 2 := by
    intro v g
    rw [F.rest_near B g]
    apply Nat.le_of_not_gt
    intro big
    have l : leBoard (single v 2) B := by
      intro t; by_cases e : t=v <;> simp [single,e] <;> omega
    have a := cheap_forbidden c bad _ l (near_two g (lone v 2))
    rw [mass_single] at a
    omega
  have b := credit_one wide z' cap (fun v h => by rw [F.rest_outer B h]; omega) fail
  have a := credit_score F z pay
  omega
end TenNext
#check TenNext.paid_solves
#print axioms TenNext.paid_solves
