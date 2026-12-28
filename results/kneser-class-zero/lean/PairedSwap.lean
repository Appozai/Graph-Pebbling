import PairedRoute
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

theorem inv_mass (G : Graph V) (p : V → V) (inv : ∀ i, p (p i)=i) (f : Board V) :
    mass G (fun i => f (p i))=mass G f := by
  have e (j : V) : (fun i => single (p i) (f (p i)) j) = single (p j) (f j) := by
    funext i;by_cases h : j=p i
    · subst j;simp [single,inv]
    have m : i ≠ p j := by intro a;apply h;rw [a,inv]
    simp [single,h,m]
  have t := swap_sums G (fun i => single (p i) (f (p i)))
  simp only [mass_single,e] at t
  exact t

theorem lift_inv (p : U → U) (inv : ∀ i, p (p i)=i) :
    ∃ f : V → V, (∀ i, f (f i)=i) ∧ (∀ x i,K.set (f x) i=K.set x (p i)) := by
  have t (x : V) := K.full (fun i => K.set x (p i)) (fun i => K.bit _ _)
    ((inv_mass A p inv _).trans (K.size x))
  let f := fun x => Classical.choose (t x)
  have m (x i) : K.set (f x) i=K.set x (p i) := congrFun (Classical.choose_spec (t x)) i
  refine ⟨f,?_,m⟩
  intro x;apply K.inj;funext i;rw [m,m,inv]

noncomputable def partners (r g : V) : Board V := fun h => if together K r g h then 1 else 0

theorem transported (p : U → U) (_inv : ∀ i, p (p i)=i) (f : V → V)
    (q : ∀ x i,K.set (f x) i=K.set x (p i)) (a : together K r g h) :
    together K (f r) (f g) (f h) := by
  refine ⟨(K.edge _ _).mpr ?_,(K.edge _ _).mpr ?_,?_⟩
  · intro i;rw [q,q];exact (K.edge _ _).mp a.1 _
  · intro i;rw [q,q];exact (K.edge _ _).mp a.2.1 _
  intro i;rw [q,q,q];exact a.2.2 _

theorem perm_degree (p : U → U) (inv : ∀ i, p (p i)=i) (f : V → V)
    (u : ∀ x,f (f x)=x) (q : ∀ x i,K.set (f x) i=K.set x (p i))
    (r g : V) : mass G (partners K r g)=mass G (partners K (f r) (f g)) := by
  rw [←inv_mass G f u (partners K (f r) (f g))]
  apply total_congr;intro h _
  have e : together K (f r) (f g) (f h) ↔ together K r g h := by
    refine ⟨fun b => ?_,transported K p inv f q⟩
    simpa only [u] using transported K p inv f q b
  simp [partners,e]

theorem regular (a : G.adj r g) (b : G.adj r h) :
    mass G (partners K r g)=mass G (partners K r h) := by
  induction hn : mass A (outer K h g) using Nat.strongRecOn generalizing g with
  | ind n ih =>
    by_cases t : mass A (outer K h g)=0
    · have e : leBoard (K.set g) (K.set h) := by
        intro i
        have l := le_total_of_mem (f:=outer K h g) (A.complete i)
        change outer K h g i ≤ mass A _ at l;rw [t] at l;unfold outer at l;omega
      have := K.inj _ _ (funext (total_tight (G:=A) e (by rw [K.size,K.size];omega)))
      rw [this]
    have := inner_mass K h g
    obtain ⟨i,u⟩ := positive_site (A:=A) (B:=outer K h g) (by omega)
    obtain ⟨j,v⟩ := positive_site (A:=A) (B:=outer K g h) (by omega)
    unfold outer at u v
    have := K.bit g i;have := K.bit h j
    have ne : i ≠ j := by rintro rfl;omega
    have ri : K.set r i=0 := by have := (K.edge _ _).mp a i;omega
    have rj : K.set r j=0 := by have := (K.edge _ _).mp b j;omega
    let p := fun z => if z=i then j else if z=j then i else z
    have inv (z) : p (p z)=z := by
      by_cases l : z=i
      · subst z;simp [p,Ne.symm ne]
      by_cases m : z=j
      · subst z;simp [p,l]
      simp [p,l,m]
    obtain ⟨f,w,q⟩ := lift_inv K p inv
    have fix : f r=r := by
      apply K.inj;funext z;rw [q]
      by_cases l : z=i
      · subst z;simp [p,ri,rj]
      by_cases m : z=j
      · subst z;simp [p,l,ri,rj]
      simp [p,l,m]
    have u' : G.adj r (f g) := by
      apply (K.edge _ _).mpr;intro z
      have := (K.edge _ _).mp a (p z)
      rw [q];rw [←q r,fix] at this;exact this
    have eq : addBoard (outer K h (f g)) (single i 1)=outer K h g := by
      funext z;unfold addBoard outer;rw [q]
      by_cases l : z=i
      · subst z;simp [p,single];omega
      by_cases m : z=j
      · subst z;simp [p,single,l];omega
      simp [p,single,l,m]
    have m := congrArg (mass A) eq
    rw [mass_add,mass_single] at m
    have same := perm_degree K p inv f w q r g
    rw [fix] at same
    exact same.trans (ih _ (show mass A (outer K h (f g)) < n by omega) u' rfl)
end Prepub.Paired
