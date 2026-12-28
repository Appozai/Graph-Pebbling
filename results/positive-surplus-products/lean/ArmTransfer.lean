import ArmSelection
open GraphPebbling.Core GraphPebbling.PaperE
namespace Prepub.Grid
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {U V X Y : Type} [DecidableEq U] [DecidableEq V] [DecidableEq X] [DecidableEq Y]
  {F : Graph U} {G : Graph V} {H : Graph X} {K : Graph Y}

theorem transport_trace {f : U → V} (inj : ∀ i j,f i=f j → i=j)
    (edges : ∀ i j,F.adj i j → G.adj (f i) (f j))
    {A B : Board U} {C : Board V} (l : Reach F A B) (start : ∀ i,C (f i)=A i) :
    ∃ D,Reach G C D ∧ ∀ i,D (f i)=B i := by
  induction l with
  | refl => exact ⟨C,.refl _,start⟩
  | @tail B E _ s ih =>
    obtain ⟨D,d,e⟩ := ih
    obtain ⟨x,y,p,k,u,v,m⟩ := s
    have a := edges x y p
    have n : f y ≠ f x := by intro h;rw [h] at a;exact G.irrefl _ a
    let D' : Board V := fun t => if t=f x then E x else if t=f y then E y else D t
    refine ⟨D',.tail d ⟨f x,f y,a,?_,?_,?_,?_⟩,?_⟩
    · rw [e];exact k
    · simp [D',e,u]
    · simp [D',e,n,v]
    · intro t b c;simp [D',b,c]
    intro i
    by_cases q : f i=f x
    · have := inj _ _ q;subst i;simp [D']
    by_cases o : f i=f y
    · have := inj _ _ o;subst i;simp [D',n]
    simp [D',q,o,e,m i (by rintro rfl;exact q rfl) (by rintro rfl;exact o rfl)]

theorem transport_three {F' : Graph U} {G' : Graph V} {f : U → V}
    (inj : ∀ i j,f i=f j → i=j)
    (e : ∀ i j,F.adj i j → G.adj (f i) (f j))
    (e' : ∀ i j,F'.adj i j → G'.adj (f i) (f j))
    {r : U} {C : Board V} (s : Three F F' (fun i => C (f i)) r) :
    Three G G' C (f r) := by
  obtain ⟨A,B,E,l,m,n,p⟩ := s
  obtain ⟨A',a,u⟩ := transport_trace (C:=C) inj e l (fun _ => rfl)
  obtain ⟨B',b,v⟩ := transport_trace inj e' m u
  obtain ⟨E',c,w⟩ := transport_trace inj e n v
  exact ⟨A',B',E',a,b,c,by rw [w];exact p⟩

def Alternating (F : Graph U) (G : Graph V) (C : Board (U × V)) (r : U × V) :=
  Three (axis F G true) (axis F G false) C r ∨ Three (axis F G false) (axis F G true) C r

theorem subrectangle {a b : Nat} {s : U} {t : V}
    (f : Arm F s a) (g : Arm G t b) (C : Board (U × V))
    (h : 2^a*2^b ≤ mass (Cart (PathGraph (a+1)) (PathGraph (b+1)))
      (fun w => C (f.atV w.1,g.atV w.2))) : Alternating F G C (s,t) := by
  let j := fun w : Fin (a+1) × Fin (b+1) => (f.atV w.1,g.atV w.2)
  let z : Fin (a+1) × Fin (b+1) := (0,0)
  have root : j z=(s,t) := Prod.ext f.root g.root
  have inj : ∀ x y,j x=j y → x=y :=
    fun x y e => Prod.ext (f.inj _ _ (congrArg Prod.fst e)) (g.inj _ _ (congrArg Prod.snd e))
  have edge (i : Bool) (x y) (e : (axis (PathGraph (a+1)) (PathGraph (b+1)) i).adj x y) :
      (axis F G i).adj (j x) (j y) := by
    cases i
    · exact ⟨congrArg f.atV e.1,g.edge e.2⟩
    exact ⟨congrArg g.atV e.1,f.edge e.2⟩
  have corners := corner (a+1) (b+1) (by omega) (by omega) (fun i => C (j i))
    (by rw [show a+1+(b+1)-2=a+b by omega,Nat.pow_add];exact h)
  rw [←root]
  rcases corners with p|p
  · exact .inl (transport_three (r:=z) inj (edge true) (edge false) p)
  exact .inr (transport_three (r:=z) inj (edge false) (edge true) p)

theorem by_first (F : Graph U) (G : Graph V) (C : Board (U × V)) :
    mass (Cart F G) C = mass F (fun u => mass G (fun v => C (u,v))) := by
  simp only [mass,Cart]
  have row (u) : total (G.verts.map (fun v => (u,v))) C = total G.verts (fun v => C (u,v)) := by
    induction G.verts with
    | nil => rfl
    | cons v vs ih => simp [total_cons,ih]
  induction F.verts with
  | nil => rfl
  | cons u us ih => simp only [List.flatMap_cons,total_append,total_cons,row,ih]

theorem select_product {s : U} {t : V} {a b : Nat} (first : Select F s a) (second : Select G t b)
    (C : Board (U × V)) (h : a*b ≤ mass (Cart F G) C) : Alternating F G C (s,t) := by
  rw [by_first] at h
  obtain ⟨l,f,m⟩ := first _ b h
  let D := fun w : Fin (l+1) × V => C (f.atV w.1,w.2)
  have u : b*2^l ≤ mass (Cart (PathGraph (l+1)) G) D := by
    rw [Nat.mul_comm,by_first];exact m
  rw [GraphPebbling.PaperD.mass_cart_eq_sum_fibres] at u
  obtain ⟨k,g,n⟩ := second _ (2^l) u
  apply subrectangle f g C
  rw [GraphPebbling.PaperD.mass_cart_eq_sum_fibres,Nat.mul_comm]
  exact n

theorem all_targets {m n : Nat} (C : Board (Fin m × Fin n)) (r : Fin m × Fin n)
    (h : armCost r.1 * armCost r.2 ≤ mass (Cart (PathGraph m) (PathGraph n)) C) :
    Alternating (PathGraph m) (PathGraph n) C r :=
  select_product (path_select r.1) (path_select r.2) C h

theorem global_three {m n : Nat} (C : Board (Fin m × Fin n)) (r : Fin m × Fin n)
    (h : 2^(m+n-2) ≤ mass (Cart (PathGraph m) (PathGraph n)) C) :
    Alternating (PathGraph m) (PathGraph n) C r := by
  apply all_targets
  have := r.1.isLt;have := r.2.isLt
  rw [show m+n-2=m-1+(n-1) by omega,Nat.pow_add] at h
  exact Nat.le_trans (Nat.mul_le_mul (armCost_le r.1) (armCost_le r.2)) h
end Prepub.Grid
