import CrossCharge
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open Classical in
theorem row_bound (h : Guard G r B) (p : Packed G B) (F : TokenFrame G r) (m : Mid G r y) :
    B y + (if 0 < B y then 1 else 0) + loadAt F B y + (if Leak F B y then 1 else 0) ≤
    2 + 2*(if F.Big B y then 1 else 0) + (if Hot F B y then 1 else 0) + (if Red F B y then 1 else 0) := by
  by_cases e : B y = 0
  · have low := light_sum p F e
    have k := F.rest_le h.co m
    have eq := F.rest_mid B m
    by_cases big : F.Big B y
    · rw [ite_eq_left big]; rw [e]; simp only [Nat.lt_irrefl,ite_false]
      split <;> omega
    have a : ¬ 2 ≤ F.rest B y := fun b => big ⟨m,b⟩
    rw [e]; simp only [Nat.lt_irrefl,ite_false]
    split <;> omega
  have t : ¬ Leak F B y := fun i => e i.1
  rw [ite_eq_right t,ite_eq_left (Nat.pos_of_ne_zero e)]
  by_cases big : F.Big B y
  · rw [ite_eq_left big]
    by_cases a : Hot F B y
    · rw [ite_eq_left a]
      have le := (info h p a).2.2.2
      rw [ite_eq_left (Nat.pos_of_ne_zero e)] at le
      by_cases j : Red F B y
      · rw [ite_eq_left j]; omega
      have b : ¬ 6 ≤ B y + 1 + loadAt F B y := fun l => j ⟨a,by rw [ite_eq_left (Nat.pos_of_ne_zero e)]; exact l⟩
      omega
    have b : ¬ 5 ≤ B y + 1 + loadAt F B y := fun l => a ⟨m,by rw [ite_eq_left (Nat.pos_of_ne_zero e)]; exact l⟩
    omega
  have a : ¬ 2 ≤ F.rest B y := fun b => big ⟨m,b⟩
  have := F.rest_mid B m
  have := bound F B y
  omega

open Classical in
theorem guard_ceiling (h : Guard G r B) (p : Packed G B) (diam : ∀ u, Within G u) :
    mass G B + supportSize G B ≤ 2*G.order := by
  obtain ⟨F⟩ := exists_frame (diam r)
  let Gate := fun v => G.adj v r ∧ B v = 0
  let out := fun v => if Outer G r v then B v - 1 else 0
  have go : mass G (loadAt F B) = mass G out :=
    Seven.push (G:=G) G.verts F.a (Outer G r) (fun v => B v - 1)
  have pay : sites G (F.Big B) ≤ sites G Gate := by
    apply inject_sites (fun x v => F.z x = v)
    · intro x b
      obtain ⟨e,n⟩ := F.mid _ b.1
      exact ⟨F.z x,⟨n,F.big_nbr h.co b e n⟩,rfl⟩
    intro x y w a b e f
    exact F.z_inj h.co a b (e.trans f.symm)
  have totalBound : mass G B + supportSize G B + mass G (loadAt F B) + sites G (Leak F B) +
      mass G (single r 2) + 2*sites G Gate ≤ 2*mass G (fun _ => 1) + mass G out +
      2*sites G (F.Big B) + sites G (Hot F B) + sites G (Red F B) := by
    rw [support_count]
    unfold mass sites
    simp only [← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    have off : ¬ Mid G r v → loadAt F B v = 0 := by
      intro n
      apply total_zero_of_all_zero
      intro x _
      exact ite_eq_right fun f : Outer G r x ∧ F.a x = v => n (f.2 ▸ (F.outer x f.1).2)
    simp only [Gate,out,single]
    by_cases m : Mid G r v
    · have a := row_bound h p F m
      rw [ite_eq_right m.1,ite_eq_right (fun t : G.adj v r ∧ B v = 0 => m.2.1 t.1)]
      omega
    rw [off m]
    by_cases o : Outer G r v
    · rw [ite_eq_right o.1,ite_eq_right (fun t : G.adj v r ∧ B v = 0 => o.2.1 t.1),ite_eq_left o]
      by_cases l : Leak F B v
      · rw [ite_eq_left l,l.1]; simp <;> omega
      rw [ite_eq_right l]; split <;> omega
    have nl : ¬ Leak F B v := fun t => m (t.2.resolve_left o).1
    rw [ite_eq_right nl,ite_eq_right o]
    by_cases e : v=r
    · subst v; simp [costly_root h.co,G.irrefl] <;> omega
    have near := near_of e o m
    have low := TokenFrame.near_le h.co near
    rw [ite_eq_right e]
    simp only [near,true_and]
    split <;> split <;> omega
  rw [mass_single,show mass G (fun _ => 1) = G.order from Seven.total_one] at totalBound
  have := count h p diam F
  omega

theorem ceiling (h : Hard G r B) (p : Packed G B) (diam : ∀ u, Within G u) :
    mass G B + supportSize G B ≤ 2*G.order :=
  guard_ceiling h.guard p diam

theorem small_loss (c : Connected G) (diam : ∀ u, Within G u)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    ∃ C, 2*piK G c 1 + 1 ≤ mass G C + supportSize G C ∧ ¬ Delivers G C r 2 ∧
      Packed G C ∧ zeroCount G C + (piK G c 1 - G.order) ≤ 10 ∧ mass G C ≤ piRooted G c r 1 + 11 := by
  obtain ⟨C,t,f,p⟩ := minimal_failure c s bad
  have pr := piRooted_le_piK G c r 1
  have pn := piRooted_ge_order G c r
  have z := support_zero_sum G C
  have cut : ¬ Hard G r C := fun h => by have := ceiling h p diam; omega
  have le : mass G C ≤ piRooted G c r 1 + 11 := by
    apply Nat.le_of_not_lt
    intro b
    exact cut fun W l d => by have := cheap_forbidden c f W l d; omega
  exact ⟨C,t,f,p,by omega,le⟩

theorem diameter_three (c : Connected G) (diam : ∀ u, Within G u)
    {k : Nat} (conn : IsKConnected G k) (big : 11 ≤ k + (piK G c 1 - G.order)) :
    HasGlobal2PP G c := by
  intro r B s
  apply Classical.byContradiction; intro bad
  obtain ⟨C,t,f,_,l,_⟩ := small_loss c diam s bad
  have := (ordinary_holes c conn t f).1
  omega

theorem all_centers (tr : TransitiveAt G r) (d : Within G r) : ∀ u, Within G u := by
  intro u x
  obtain ⟨e,t⟩ := tr u
  obtain ⟨n,k,a⟩ := d (e.toFun x)
  rw [← t] at a
  have w := e.symm.map_walkLen a
  change WalkLen G (e.invFun (e.toFun x)) (e.invFun (e.toFun u)) n at w
  rw [e.left_inv,e.left_inv] at w
  exact ⟨n,k,w⟩

theorem degree_fifteen (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (degree : 16 ≤ TenAtoms.width G r) : HasGlobal2PP G c := by
  have w := width_le_order G r
  have k : IsKConnected G 11 := TenAtoms.connected_of_width c tr (by omega) (by omega)
  exact diameter_three c (all_centers tr d) k (by omega)
end TenCross
#check TenCross.diameter_three
#check TenCross.degree_fifteen
#print axioms TenCross.ceiling
#print axioms TenCross.small_loss
#print axioms TenCross.diameter_three
#print axioms TenCross.degree_fifteen
