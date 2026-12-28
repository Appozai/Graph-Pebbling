import PrismTight
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {C F : Board V} {x y z u : V}

def Home (L : Levels G r) (x u : V) := ∀ y, G.adj x y → L.d y=2 → y=u
def Free (C F : Board V) (u : V) := F u=0 ∨ C u+F u≤1

theorem Tight.route (h : Tight L C F) (du : L.d u=2) (f : Free C F u)
    (a : ∃ w, L.d w=3 ∧ 2≤C w) :
    ∃ x y F', L.d x=3 ∧ 2≤C x ∧ G.adj x y ∧ L.d y=2 ∧ (y=u → Home L x u) ∧
      Tight L (sweep C x y) F' ∧ Free (sweep C x y) F' u ∧
      (∀ v, L.d v=3 → C v=0 → F v≤1 → F' v≤1) := by
  classical
  obtain ⟨x,dx,k,last⟩ : ∃ x, L.d x=3 ∧ 2≤C x ∧
      (C x=7 → ∀ w, L.d w=3 → 2≤C w → C w=7) := by
    by_cases j : ∃ x, L.d x=3 ∧ 2≤C x ∧ C x≠7
    · obtain ⟨x,c,p,t⟩ := j; exact ⟨x,c,p,by omega⟩
    obtain ⟨x,c,p⟩ := a
    exact ⟨x,c,p,fun _ w z i => Classical.byContradiction (fun q => j ⟨w,z,i,q⟩)⟩
  obtain ⟨y,e,dy,b⟩ : ∃ y, G.adj x y ∧ L.d y=2 ∧ (y=u → Home L x u) := by
    by_cases j : ∃ y, G.adj x y ∧ L.d y=2 ∧ y≠u
    · obtain ⟨y,c,p,t⟩ := j; exact ⟨y,c,p,fun w => (t w).elim⟩
    obtain ⟨y,c,p⟩ := L.down x (by omega)
    exact ⟨y,c,by omega,fun _ v l q => Classical.byContradiction (fun t => j ⟨v,l,q,t⟩)⟩
  have lev : L.d x=L.d y+1 := by omega
  have known : F y=0 := by
    by_cases p : 0<F y
    · have := ((h.st y p).2.2 x dx e).1 dy; omega
    omega
  let D := addBoard F (single x (2-C x%2))
  have miss : u≠x := fun i => by subst u; omega
  have c : Free (sweep C x y) D u := by
    unfold Free at *
    by_cases p : u=y
    · subst u; left; simp [D,single,addBoard,miss,known]
    simpa [sweep,D,single,addBoard,miss,p] using f
  by_cases sev : C x=7
  · obtain ⟨z,l,n,d⟩ := h.path x dx y e
    have m : F z=0 := by
      by_cases p : 0<F z
      · exact (((h.st z p).2.2 x dx l).2 sev).elim
      omega
    have st := reserve h.ban h.st dx sev l d (last sev) e dy n
    have t := linear_bill h.ban (by omega) e lev k
    simp only [sev,↓reduceIte] at t st
    refine ⟨x,y,addBoard D (single z 1),dx,k,e,dy,b,⟨h.path,denied_sweep h.ban e lev,?_,?_⟩,?_,?_⟩
    · unfold D; rw [sev]; exact st
    · unfold D; rw [mass_add,mass_add,mass_single,mass_single,sev]; have := h.high; omega
    · by_cases i : u=z
      · subst z
        have q := (denied_sweep h.ban l (by omega)).cap u
        simp [sweep,du,miss,sev] at q
        right; simp [sweep,D,addBoard,single,n,miss,m]; omega
      unfold Free at *
      simpa [addBoard,single,i] using c
    intro v _ r _
    have g : v≠x := fun i => by subst v; omega
    by_cases j : v=z
    · subst v; simp [D,addBoard,single,g,m]
    simp [D,addBoard,single,g,j]; assumption
  refine ⟨x,y,D,dx,k,e,dy,b,(h.exact_step (by omega) e lev k sev (by omega)).1,c,?_⟩
  intro v _ z f
  have g : v≠x := fun i => by subst v; omega
  simpa [D,addBoard,single,g] using f

theorem Tight.nonzero (h : Tight L C F) (dx : L.d x=3) (f : F x≤1) : C x≠0 := by
  intro t
  induction n : mass G C using Nat.strongRecOn generalizing C F with
  | ind j ih =>
    by_cases a : ∃ w, L.d w=3 ∧ 2≤C w
    · obtain ⟨w,dw,k⟩ := a
      obtain ⟨u,e,l⟩ := L.down w (by omega)
      have free : Free C F u := by
        left; by_cases i : 0<F u
        · have := ((h.st u i).2.2 w dw e).1 (by omega); omega
        omega
      obtain ⟨w,v,F',d,p,edge,b,_,k,_,g⟩ := h.route (by omega : L.d u=2) free ⟨w,dw,k⟩
      have xy : x≠w := fun i => by subst x; omega
      have xv : x≠v := fun i => by subst x; omega
      exact ih _ (by have := less edge p; omega) k (g x dx t f) (by simp [sweep,xy,xv,t]) rfl
    exact h.extra x (by omega) (by omega) (fun w d _ =>
      by have i : C w≤1 := Nat.le_of_not_gt (fun j => a ⟨w,d,j⟩); omega)

end Prepub.Prism
