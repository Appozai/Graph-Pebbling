import TenFork
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {x y : V}

/-- Each distance-three vertex may choose a middle with two gates, a gate
    shared via two different middles, or a route through a listed exception. -/
def Flexible (G : Graph V) (r : V) (Q : V → Prop) (x y : V) : Prop :=
  G.adj x y ∧ Mid G r y ∧ (Fork G r x y ∨
    ∀ b, G.adj y b → G.adj b r → (∀ w, G.adj y w → G.adj w r → w = b) → Q b)

def FlexCover (G : Graph V) (r : V) (Q : V → Prop) : Prop :=
  ∀ x, Outer G r x → ∃ y, Flexible G r Q x y

theorem flex_row (Q : V → Prop) (F : TokenFrame G r)
    (ok : ∀ x, Outer G r x → Flexible G r Q x (F.a x))
    (co : Costly G r B) (packed : Packed G B) (my : Mid G r y) :
    B y + (if 0 < B y then 1 else 0) + loadAt F B y ≤ 2 + 2 * mass G (bill Q F B y) := by
  classical
  have e : loadAt F B y ≤ 2 * F.got B y := by
    unfold loadAt TokenFrame.got
    rw [← total_scale_left]
    apply total_le_total
    intro v _
    split <;> omega
  have cap := F.rest_le co my
  rw [F.rest_mid B my] at cap
  by_cases t : 2 ≤ B y + F.got B y
  case neg => split <;> omega
  have big : F.Big B y := ⟨my,by rw [F.rest_mid B my]; exact t⟩
  suffices many : 2 ≤ mass G (bill Q F B y) ∨
      (1 ≤ mass G (bill Q F B y) ∧ ∀ x, Outer G r x → 3 ≤ B x → F.a x = y → Fork G r x y) by
    rcases many with m | ⟨m,f⟩
    · split <;> omega
    have h := fork_paid F (fun W l s => Nat.le_trans (by decide : 7 ≤ 9) (co W l s)) packed f my
    rw [F.rest_mid B my] at h
    omega
  obtain ⟨b,edge,n⟩ := my.2.2
  by_cases h : ∀ w, G.adj y w → G.adj w r → w = b
  · by_cases z : Q b
    · left
      rw [← mass_single G b 2]
      apply mass_mono
      intro v
      by_cases a : v=b
      · subst v; simp [bill,single,big,edge,n,z]
      simp [single,a]
    right
    refine ⟨?_,?_⟩
    · rw [← mass_single G b 1]
      apply mass_mono
      intro v
      by_cases a : v=b
      · subst v; simp [bill,single,big,edge,n,z]
      simp [single,a]
    intro x ox _ ax
    have a := ok x ox
    rw [ax] at a
    exact a.2.2.resolve_right (fun p => z (p b edge n h))
  obtain ⟨w,hw⟩ := Classical.not_forall.mp h
  have j : G.adj y w := Classical.byContradiction (fun u => hw fun a => (u a).elim)
  have k : G.adj w r := Classical.byContradiction (fun u => hw fun _ a => (u a).elim)
  have ne : w ≠ b := fun a => hw (fun _ _ => a)
  have l : leBoard (addBoard (single b 1) (single w 1)) (bill Q F B y) := by
    intro v
    by_cases a : v=b
    · subst v; simp [addBoard,single,Ne.symm ne,bill,big,edge,n]
    by_cases i : v=w
    · subst v; simp [addBoard,single,ne,bill,big,j,k]
    simp [addBoard,single,a,i]
  have m := mass_mono G l
  rw [mass_add,mass_single,mass_single] at m
  exact .inl m

open Classical in
theorem flex_account (d : Within G r) (Q : V → Prop) (cover : FlexCover G r Q)
    (co : Costly G r B) (packed : Packed G B) :
    mass G B + supportSize G B + 2 ≤ 2*G.order + 2*sites G Q := by
  obtain ⟨base⟩ := exists_frame d
  let a := fun x => if h : Outer G r x then Classical.choose (cover x h) else x
  have ok : ∀ x, Outer G r x → Flexible G r Q x (a x) := by
    intro x hx
    simp only [a,dite_eq_left hx]
    exact Classical.choose_spec (cover x hx)
  let F : TokenFrame G r := ⟨a,base.z,fun x h => ⟨(ok x h).1,(ok x h).2.1⟩,base.mid⟩
  let out := fun x => if Outer G r x then B x - 1 else 0
  let extra := fun x => if Q x then 1 else 0
  let pay := fun x => if G.adj x r ∧ B x = 0 then 1 + extra x else 0
  have got : mass G (loadAt F B) = mass G out :=
    Seven.push (G := G) G.verts F.a (Outer G r) (fun x => B x - 1)
  have cols : mass G (fun v => mass G (bill Q F B v)) ≤ mass G pay := by
    unfold mass
    rw [Seven.total_swap]
    apply total_le_total
    intro v _
    exact column Q F co v
  have claim : mass G B + supportSize G B + mass G (single r 2) + mass G (loadAt F B) + 2*mass G pay ≤
      2*mass G (fun _ => 1) + 2*mass G extra + 2*mass G (fun v => mass G (bill Q F B v)) + mass G out := by
    rw [support_count]
    unfold mass
    simp only [← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    simp only [out,pay,single]
    have off : ¬ Mid G r v → loadAt F B v = 0 := by
      intro h
      apply total_zero_of_all_zero
      intro x _
      have z : ¬ (Outer G r x ∧ F.a x = v) := fun t => h (t.2 ▸ (F.outer x t.1).2)
      exact ite_eq_right z
    by_cases o : Outer G r v
    · have m : ¬ Mid G r v := fun u => o.2.2 u.2.2
      rw [ite_eq_left o,off m,ite_eq_right o.1,ite_eq_right (fun h : G.adj v r ∧ B v = 0 => o.2.1 h.1)]
      split <;> omega
    rw [ite_eq_right o]
    by_cases m : Mid G r v
    · rw [ite_eq_right m.1,ite_eq_right (fun h : G.adj v r ∧ B v = 0 => m.2.1 h.1)]
      have j := flex_row Q F ok co packed m
      unfold mass at j
      rw [total_scale_left]
      omega
    rw [off m]
    by_cases e : v = r
    · subst v
      simp [costly_root co,G.irrefl] <;> omega
    have n := near_of e o m
    have l := TokenFrame.near_le co n
    rw [ite_eq_right e]
    simp only [n,true_and]
    split <;> split <;> omega
  rw [mass_single,show mass G (fun _ => 1) = G.order from Seven.total_one] at claim
  have exEq : sites G Q = mass G extra := rfl
  omega

theorem flex_sufficient (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    {k : Nat} (conn : IsKConnected G k) (high : 7 ≤ k + (piK G c 1 - G.order))
    (Q : V → Prop) (h : FlexCover G r Q) (few : sites G Q ≤ piK G c 1 - G.order + 1) :
    HasGlobal2PP G c := by
  apply (one_root_iff c r tr).mpr
  intro B s
  apply Classical.byContradiction
  intro bad
  obtain ⟨C,sc,no,pack⟩ := minimal_failure c s bad
  have p := piRooted_le_piK G c r 1
  have n := piRooted_ge_order G c r
  have u := support_zero_sum G C
  have z := (ordinary_holes c conn sc no).1
  have co := costly_of_big (piRooted_spec G c r 1).1 (C:=C) (by omega) no
  have := flex_account d Q h co pack
  omega

theorem flexible_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (degree : 10 ≤ TenAtoms.width G r)
    (Q : V → Prop) (h : FlexCover G r Q) (few : sites G Q ≤ piK G c 1 - G.order + 1) :
    HasGlobal2PP G c := by
  have a := width_le_order G r
  have k : IsKConnected G 7 := TenAtoms.connected_of_width c tr (by omega) (by omega)
  exact flex_sufficient c tr d k (by omega) Q h few
end TenNext
#check TenNext.flex_sufficient
#check TenNext.flexible_nine
#print axioms TenNext.flex_row
#print axioms TenNext.flex_account
#print axioms TenNext.flex_sufficient
#print axioms TenNext.flexible_nine
