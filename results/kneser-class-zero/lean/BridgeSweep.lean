import PairedClass
open GraphPebbling.Core Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r g h x y z : V} {C D : Board V} {L : Rooms G r}

structure Marks {G : Graph V} {r : V} (L : Rooms G r) where
  tag : V → V → Prop
  valid : ∀ {g x}, tag g x → G.adj r g ∧ loose L x ∧ ∃ y, inside L g y ∧ G.adj x y
  twice : ∀ x, loose L x → ∃ g h, g ≠ h ∧ tag g x ∧ tag h x

variable (T : Marks L)
def apart (g h : V) := g ≠ h ∧ ∀ x, T.tag g x → ¬ T.tag h x
noncomputable def tally (g x : V) (n : Nat) :=
  if inside L g x then n else if T.tag g x then n/2 else 0
noncomputable def countAt (C : Board V) (g : V) := mass G (fun x => tally T g x (C x))

theorem turn (bad : Miss G C r) (a : apart T g h) (p : T.tag g x) (k : 2 ≤ C x) :
    ∃ D, Miss G D r ∧ mass G D < mass G C ∧ countAt T D g=countAt T C g ∧
      countAt T D h=countAt T C h ∧ ∀ z, loose L z → D z%2=C z%2 := by
  obtain ⟨_,l,y,u,b⟩ := T.valid p
  obtain ⟨D,d,s,t,m⟩ := move bad b k
  have n : x ≠ y := by rintro rfl;exact G.irrefl _ b
  have q := step_mass G (show Step G C D from ⟨x,y,b,k,s,t,m⟩)
  have j : ¬inside L h y := fun v => a.1 (only L u v)
  have w : ¬T.tag h y := fun v => (T.valid v).2.1.2 g u
  refine ⟨D,d,by omega,alter (tally T g) n m ?_ ?_,?_,?_⟩
  · simp [tally,p,l.2 g];omega
  · simp [tally,u,t]
  · apply total_congr;intro z _
    by_cases i : z=x
    · subst z;simp [tally,l.2 h,a.2 _ p]
    by_cases o : z=y
    · subst z;simp [tally,j,w]
    rw [m z i o]
  intro z f
  by_cases i : z=x
  · subst z;omega
  rw [m z i (by rintro rfl;exact f.2 g u)]

theorem clear_eq (q : ∀ x, T.tag g x → C x ≤ 1) : countAt T C g=stock L C g := by
  apply total_congr;intro x _
  by_cases t : T.tag g x
  · have := q x t;simp [tally,t,show C x/2=0 by omega]
  simp [tally,t]

theorem sweep_two (bad : Miss G C r) (a : apart T g h) :
    ∃ D, Miss G D r ∧ stock L D g=countAt T C g ∧ stock L D h=countAt T C h ∧
      ∀ z, loose L z → D z%2=C z%2 := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    have step {E : Board V} (d : Miss G E r) (m : mass G E < mass G C)
        (q : countAt T E g=countAt T C g) (w : countAt T E h=countAt T C h)
        (p : ∀ z, loose L z → E z%2=C z%2) :
        ∃ D, Miss G D r ∧ stock L D g=countAt T C g ∧ stock L D h=countAt T C h ∧
          ∀ z, loose L z → D z%2=C z%2 := by
      obtain ⟨D,l,u,v,j⟩ := ih _ (show mass G E < n by omega) d rfl
      exact ⟨D,l,u.trans q,v.trans w,fun z t => (j z t).trans (p z t)⟩
    by_cases f : ∃ x,T.tag g x ∧ 2 ≤ C x
    · obtain ⟨x,p,k⟩ := f
      obtain ⟨E,d,m,q,w,t⟩ := turn T bad a p k
      exact step d m q w t
    by_cases j : ∃ x,T.tag h x ∧ 2 ≤ C x
    · obtain ⟨x,p,k⟩ := j
      obtain ⟨E,d,m,w,q,t⟩ := turn T bad (g:=h) (h:=g)
        ⟨Ne.symm a.1,fun x u v => a.2 x v u⟩ p k
      exact step d m q w t
    exact ⟨C,bad,(clear_eq T (fun x u => Nat.le_of_not_gt (fun k => f ⟨x,u,k⟩))).symm,
      (clear_eq T (fun x u => Nat.le_of_not_gt (fun k => j ⟨x,u,k⟩))).symm,fun _ _ => rfl⟩

def way (L : Rooms G r) (C : Board V) (g h : V) :=
  ∀ x, L.site g x → ∃ y z, L.site h y ∧ loose L z ∧ G.adj x z ∧ G.adj z y ∧ 1 ≤ C z

theorem below (bad : Miss G C r) (a : G.adj r g) (b : G.adj r h) (n : g ≠ h)
    (u : way L C g h) (v : way L C h g) (full : stock L C g=quota L g+1) :
    stock L C h < quota L h := by
  have low (x) (t : L.site h x) : C x ≤ 1 := by
    apply Nat.le_of_not_gt;intro k
    obtain ⟨y,z,j,l,p,q,w⟩ := v x t
    obtain ⟨D,d,_,s,m⟩ := move bad p k
    have f : stock L D g=stock L C g := by
      apply total_congr;intro i _;split
      · rename_i o
        exact m i (by rintro rfl;exact n (only L o (.inr t))) (by rintro rfl;exact l.2 g o)
      rfl
    exact enter_full L d a (f.trans full) j (l.2 g) q (by omega)
  have le : leBoard (fun i => if inside L h i then C i else 0)
      (fun i => if inside L h i then 1 else 0) := by
    intro i;dsimp only;split
    · rename_i t
      rcases t with ⟨_,rfl⟩|t
      · exact Nat.le_of_not_gt (fun p => (far bad p).2 (G.symm b))
      exact low _ t
    exact Nat.le_refl _
  apply Nat.lt_of_not_ge;intro ge
  have eq := total_tight (G:=G) le ge
  have ones (i : V) (t : inside L h i) : C i=1 := by simpa [t] using eq i
  obtain ⟨_,_,x,t,k⟩ := (normal L bad a).2 full
  obtain ⟨y,z,j,l,p,q,w⟩ := u x t
  obtain ⟨D,d,_,s,m⟩ := move bad p (by omega)
  obtain ⟨E,e,_,o,i⟩ := move d q (by omega)
  have hy : h ≠ y := by rintro rfl;exact G.irrefl _ (L.valid j).2.1
  have hx : h ≠ x := by rintro rfl;exact (L.valid t).2.2.2 b
  have hz : h ≠ z := by rintro rfl;exact l.2 _ (.inl ⟨b,rfl⟩)
  have dy := m y (by rintro rfl;exact n (L.unique t j)) (by rintro rfl;exact G.irrefl _ q)
  have := ones y (.inr j)
  have := root_block e (y:=y) (by omega) (show Common G r y h from ⟨b,(L.valid j).2.1⟩)
  have := m h hx hz;have := i h hz hy;have := ones h (.inl ⟨b,rfl⟩);omega
end Prepub.Paired
