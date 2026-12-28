import TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.EccTwo
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

theorem push {x y : V} (edge : G.adj x y) (big : 2 ≤ B x) :
    ∃ C, Step G B C ∧ C x+2=B x ∧ C y=B y+1 ∧
      (∀ z, z ≠ x → z ≠ y → C z=B z) := by
  let C := fun z => if z=x then B x-2 else if z=y then B y+1 else B z
  have ne : x ≠ y := fun t => G.irrefl x (t ▸ edge)
  have a : C x+2=B x := by simp [C]; omega
  have b : C y=B y+1 := by simp [C,Ne.symm ne]
  have c : ∀ z, z ≠ x → z ≠ y → C z=B z := by intro z i j; simp [C,i,j]
  exact ⟨_,⟨x,y,edge,big,a,b,c⟩,a,b,c⟩

theorem cheap_forbidden (c : Connected G) (fail : ¬ Delivers G B r 2) (A : Board V)
    (le : leBoard A B) (sol : Solves G A r) :
    mass G B < piRooted G c r 1 + mass G A := by
  let R : Board V := fun x => B x-A x
  have eq : addBoard A R=B := by
    funext x; have := le x; simp only [R,addBoard]; omega
  have k := mass_add G A R
  rw [eq] at k
  have f : ¬ Solves G R r := by
    intro s; apply fail
    exact (delivers_split G B r 1 1).mpr ⟨A,R,by rw [eq]; exact leBoard_refl _,sol,s⟩
  have := piRooted_gt_of_fail G c r 1 f
  omega

noncomputable def credit (G : Graph V) (r : V) (B : Board V) : Board V := by
  classical
  exact fun x => if G.adj x r then B x else 1+B x/2

theorem credit_bound (ecc : HasRootEccAtMostTwo G r) (zero : B r = 0)
    (fail : ¬ Delivers G B r 2) : mass G (credit G r B) ≤ G.order + 2 := by
  classical
  induction hn : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases act : ∃ x, ¬ G.adj x r ∧ 2 ≤ B x
    · obtain ⟨x,far,k⟩ := act
      obtain ⟨y,e,g⟩ : ∃ y, G.adj x y ∧ G.adj y r := by
        rcases ecc x with eq|t|p
        · subst x; omega
        · exact False.elim (far t)
        exact p
      obtain ⟨C,l,a,b,o⟩ := push e k
      have z : C r=0 := (o r (fun t => by subst x; omega)
        (fun t => G.irrefl r (t ▸ g))).trans zero
      have f : ¬ Delivers G C r 2 := by
        rintro ⟨F,j,h⟩; exact fail ⟨F,reach_head l j,h⟩
      have m := step_mass G l
      have q := ih _ (show mass G C < n by omega) z f rfl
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
    obtain ⟨x,bound⟩ : ∃ x, leBoard (credit G r B)
        (addBoard (fun _ => 1) (single x 2)) := by
      by_cases p : ∃ x, 2 ≤ B x
      · obtain ⟨x,k⟩ := p
        have e : G.adj x r := Classical.byContradiction (fun t => act ⟨x,t,k⟩)
        have cap : B x ≤ 3 := by
          apply Nat.le_of_not_gt; intro q; apply fail
          exact delivers_of_walkLen G (.step e (.refl _)) (by simp; omega)
        refine ⟨x,?_⟩
        intro v
        by_cases i : v=x
        · subst v; simp [credit,addBoard,single,e]; omega
        have u : B v ≤ 1 := by
          apply Nat.le_of_not_gt; intro j
          have d : G.adj v r := Classical.byContradiction (fun t => act ⟨v,t,j⟩)
          apply fail
          refine (delivers_split G B r 1 1).mpr ⟨single v 2,single x 2,?_,?_,?_⟩
          · intro z
            by_cases a : z=v
            · subst z; simp [addBoard,single,i]; omega
            by_cases b : z=x
            · subst z; simp [addBoard,single,a,k]
            simp [addBoard,single,a,b]
          · exact delivers_of_walkLen G (.step d (.refl _)) (by simp [single])
          · exact delivers_of_walkLen G (.step e (.refl _)) (by simp [single])
        simp [credit,addBoard,single,i]; split <;> omega
      refine ⟨r,?_⟩
      intro z
      have k : B z ≤ 1 := Nat.le_of_not_gt (fun u => p ⟨z,u⟩)
      simp only [credit,addBoard]; split <;> omega
    have v := mass_mono G bound
    rw [mass_add,mass_single] at v
    have one : mass G (fun _ => 1)=G.order := by unfold mass Graph.order; rw [total_const,Nat.mul_one]
    omega

theorem rooted_standard (c : Connected G) (ecc : HasRootEccAtMostTwo G r) :
    HasRooted2PP G c r := by
  classical
  intro B h
  induction hn : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases small : mass G (pairs B) ≤ 2
    · exact root_routing c r B h (.inr small)
    apply Classical.byContradiction; intro fail
    have ord := piRooted_ge_order G c r
    have ss : supportSize G B ≤ G.order := List.length_filter_le _ _
    have zero : B r=0 := by
      by_cases q : 1 ≤ B r
      · have b : leBoard (single r 1) B := by
          intro v; by_cases a : v=r <;> simp [single,a,q]
        have l := cheap_forbidden c fail _ b ⟨_,.refl _,by simp [single]⟩
        rw [mass_single] at l; omega
      omega
    have sr : supportSize G B + 1 ≤ G.order := by
      rw [← mass_single G r 1,support_count]
      unfold Graph.order mass
      rw [← total_add,← Nat.mul_one G.verts.length,← total_const]
      apply total_le_total
      intro v _
      by_cases e : v=r
      · subst v; simp [zero,single]
      simp [single,e]; split <;> omega
    have gates : ∀ x, G.adj x r → B x ≤ 1 := by
      intro x e; apply Nat.le_of_not_gt; intro j
      have b : leBoard (single x 2) B := by
        intro v; by_cases a : v=x <;> simp [single,a] <;> omega
      have l := cheap_forbidden c fail _ b
        (delivers_of_walkLen G (.step e (.refl _)) (by simp [single]))
      rw [mass_single] at l; omega
    have upper := credit_bound ecc zero fail
    have t : mass G (pairs B) + supportSize G B + 1 ≤ mass G (credit G r B) := by
      rw [← mass_single G r 1,support_count]
      unfold mass
      rw [← total_add,← total_add]
      apply total_le_total
      intro v _
      by_cases a : v=r
      · subst v; simp [zero,pairs,credit,G.irrefl,single]
      by_cases g : G.adj v r
      · have := gates v g
        simp [pairs,credit,g,single,a]; split <;> omega
      simp [pairs,credit,g,single,a]; split <;> omega
    have large : piRooted G c r 1 + 3 ≤ mass G B := by omega
    have pile3 : ∃ x, 3 ≤ B x := by
      apply Classical.byContradiction; intro no
      have l : mass G B ≤ mass G (credit G r B) := by
        apply mass_mono; intro v
        have k : B v ≤ 2 := Nat.le_of_not_gt (fun p => no ⟨v,p⟩)
        unfold credit; split <;> omega
      omega
    obtain ⟨x,big⟩ := pile3
    obtain ⟨y,e,f⟩ : ∃ y, G.adj x y ∧ G.adj y r := by
      rcases ecc x with q|q|q
      · subst x; omega
      · have := gates x q; omega
      exact q
    have ne : x ≠ y := fun a => G.irrefl x (a ▸ e)
    by_cases occ : 1 ≤ B y
    · let W := addBoard (single x 2) (single y 1)
      have sub : leBoard W B := by
        intro v
        by_cases a : v=x
        · subst v; simp [W,addBoard,single,ne]; omega
        by_cases b : v=y
        · subst v; simp [W,addBoard,single,a,occ]
        simp [W,addBoard,single,a,b]
      have s : Solves G W r := by
        have k := reach_add_right G (single y 1) (reach_edge_push G e 1)
        rw [show addBoard (single y 1) (single y 1) = single y 2 by
              funext v; unfold addBoard single; split <;> omega] at k
        exact ⟨_,reach_trans k (reach_edge_push G f 1),by simp [single]⟩
      have := cheap_forbidden c fail _ sub s
      unfold W at this; rw [mass_add,mass_single,mass_single] at this; omega
    obtain ⟨C,l,a,b,o⟩ := push e (show 2 ≤ B x by omega)
    have m := step_mass G l
    have sc : supportSize G B + 1 = supportSize G C := by
      rw [← mass_single G y 1,support_count,support_count]
      unfold mass; rw [← total_add]
      apply total_congr; intro v _
      by_cases i : v=x
      · subst v; simp [single,ne,show 0 < C x by omega,show 0 < B x by omega]
      by_cases j : v=y
      · subst v; simp [single,show B y=0 by omega,show C y=1 by omega]
      simp [single,j,o v i j]
    obtain ⟨E,v,w⟩ := ih _ (show mass G C<n by omega) (B:=C) (by omega) rfl
    exact fail ⟨E,reach_head l v,w⟩

theorem global_standard (c : Connected G) (ecc : ∀ r, HasRootEccAtMostTwo G r) :
    HasGlobal2PP G c := by
  intro r B h
  have := piRooted_le_piK G c r 1
  exact rooted_standard c (ecc r) B (by omega)

#print axioms rooted_standard
#print axioms global_standard
end Prepub.EccTwo

namespace Prepub.EccTwo
variable {V : Type} [DecidableEq V] {G : Graph V}
theorem diameter_two (c : Connected G)
    (d : ∀ x y, ∃ n, n ≤ 2 ∧ WalkLen G x y n) : HasGlobal2PP G c := by
  apply global_standard c
  intro r x
  obtain ⟨n,b,p⟩ := d x r
  cases p with
  | refl => exact .inl rfl
  | @step _ y _ k e q =>
    cases q with
    | refl => exact .inr (.inl e)
    | step f t =>
      cases t with
      | refl => exact .inr (.inr ⟨_,e,f⟩)
      | step => omega

def TransitiveAt (G : Graph V) (r : V) :=
  ∀ x, ∃ e : GraphIso G G, e.toFun x = r

theorem transport_support (e : GraphIso G G) (B : Board V) :
    supportSize G (e.mapBoard B) = supportSize G B := by
  rw [support_count,support_count]
  exact e.mapBoard_mass (fun v => if 0 < B v then 1 else 0)

theorem one_root_iff (c : Connected G) (r : V) (tr : TransitiveAt G r) :
    HasGlobal2PP G c ↔ HasRootedStdTPP G r (piK G c 1) 2 := by
  refine ⟨fun h => h r,?_⟩
  intro h x B t
  obtain ⟨e,i⟩ := tr x
  have d := h (e.mapBoard B) (by rw [transport_support,e.mapBoard_mass]; exact t)
  rw [← i] at d
  have j := e.symm.map_delivers d
  have b : e.symm.mapBoard (e.mapBoard B) = B := by
    funext v; change B (e.invFun (e.toFun v))=B v; rw [e.left_inv]
  rw [b,show e.symm.toFun (e.toFun x) = x from e.left_inv x] at j
  exact j
#print axioms diameter_two
#print axioms one_root_iff
end Prepub.EccTwo
