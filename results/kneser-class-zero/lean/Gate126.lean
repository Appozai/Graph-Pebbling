import GateSpend
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
variable {C : Board Pt} {x y : Pt}

theorem separate (a : net x=7) (b : net y=7) (n : x ≠ y) :
    ∃ u v, Mid u ∧ Mid v ∧ graph.adj x u ∧ graph.adj x v ∧ u ≠ v ∧
      u ≠ (exits y).1 ∧ u ≠ (exits y).2 := by
  obtain ⟨g,s,t,l,r⟩ := labels x a
  have j := (labels y b).1
  have ne : (exits x).1 ≠ (exits x).2 := by intro h; rw [h] at g; exact Nat.lt_irrefl _ g
  have k : exits x ≠ exits y := fun e => n (unique_exits a b e)
  by_cases q : (exits x).1 ≠ (exits y).1 ∧ (exits x).1 ≠ (exits y).2
  · exact ⟨_,_,s,t,l,r,ne,q⟩
  have v : ¬ ((exits x).1=(exits y).1 ∧ (exits x).2=(exits y).2) :=
    fun z => k (Prod.ext z.1 z.2)
  refine ⟨_,_,t,s,r,l,Ne.symm ne,?_⟩
  by_cases h : (exits x).1=(exits y).1
  · exact ⟨fun e => ne (h.trans e.symm),fun e => v ⟨h,e⟩⟩
  have w : (exits x).1=(exits y).2 := Classical.byContradiction (fun e => q ⟨h,e⟩)
  rw [w] at g
  exact ⟨fun e => by rw [e] at g;exact Nat.lt_asymm g j,fun e => ne (w.trans e.symm)⟩

theorem two_sources (l : Thin C) (p : PairsZ C=3) :
    ∃ x y, net x=7 ∧ net y=7 ∧ x ≠ y ∧ 2 ≤ C x ∧ 2 ≤ C y := by
  obtain ⟨x,a,b⟩ := source (C:=C) (by omega)
  apply Classical.byContradiction; intro no
  have k := total_le_total (xs:=sources) (f:=fun y => C y/2) (g:=single x 2) (by
    intro y j
    by_cases r : x=y
    · subst y;have := l x a;simp [single];omega
    have t : ¬2 ≤ C y := fun v => no ⟨x,y,a,mem.mp j,r,b,v⟩
    omega)
  unfold single at k; rw [total_ite_eq unique_sources (mem.mpr a)] at k
  unfold PairsZ at p;rw [pairs] at p;omega

theorem two_holes (h : Losing C) (l : Thin C) (p : PairsZ C=3) :
    ∃ D, Losing D ∧ mass graph D+2=mass graph C ∧ PairsZ D=1 ∧ Em D=Em C ∧ 2 ≤ Y D := by
  obtain ⟨x,y,a,b,n,s,t⟩ := two_sources l p
  obtain ⟨u,v,j,k,e,f,z,w,r⟩ := separate a b n
  obtain ⟨A,m,i,q⟩ := force_even h a s j k e f z
  have g : 2 ≤ A y := by
    rw [q y (Ne.symm n) (by rintro rfl;exact j.1 b) (by rintro rfl;exact k.1 b)]
    exact t
  obtain ⟨ne,c,d,o,o'⟩ := labels y b
  obtain ⟨D,m',i',q'⟩ := force_even m.loss b g c d o o' (by intro e;rw [e] at ne;exact Nat.lt_irrefl _ ne)
  have h1 := m.down;have h2 := m'.down;have h3 := m.pair;have h4 := m'.pair
  refine ⟨D,m'.loss,by omega,by omega,m'.even.trans m.even,?_⟩
  have ev : D u%2=0 := by rw [q' u (by rintro rfl;exact j.1 b) w r];exact i
  have y2 := submass (fun v => if net v=7 then 0 else voids D v)
    (show [u,(exits y).1].Nodup by simp [w])
  change _ ≤ Y D at y2
  simp [j.1,j.2,c.1,c.2,voids,ev,i'] at y2
  exact y2

theorem terminal (h : Losing C) (m : 121 ≤ mass graph C) (p : PairsZ C=1)
    (z : Em C=0) : Y C ≤ 1 := by
  obtain ⟨x,a,b⟩ := source (C:=C) (by omega)
  have := pressure h a b 3 (by omega);have := bookY h;omega

theorem local126 (C : Board Pt) (m : 126 ≤ mass graph C) : Solves graph C 0 := by
  apply Classical.byContradiction;intro h
  have l : Thin C := tiny h m
  rcases limited h m with ⟨a,b,z⟩|⟨a,b,z⟩
  · obtain ⟨D,d,_,q,p,v⟩ := trim h l 1 (by decide) (by omega)
    obtain ⟨x,g,t⟩ := source (C:=D) (by omega)
    have := pressure d g t 1 (by omega); have := bookY d; omega
  obtain ⟨A,d,k,q,p,v⟩ := trim h l 3 (by decide) (by omega)
  obtain ⟨D,r,j,u,s,w⟩ := two_holes d k p
  have := terminal r (by omega) u (by omega);omega

theorem upper126 : HasUpperPrice graph 126 := transport 126 local126

theorem exact126 : piK graph connected 1=126 :=
  Nat.le_antisymm (piK_le_of_upper graph connected 1 upper126) bounds.1

theorem every_root (r : Pt) : piRooted graph connected r 1 = graph.order := by
  have := piRooted_le_piK graph connected r 1
  have := piRooted_ge_order graph connected r
  have := exact126;have := graph_order; omega

theorem exact_price : HasExactPrice graph 126 := by
  rw [←exact126]
  exact piK_spec graph connected 1

theorem at_every_root (r : Pt) : HasExactRootedPrice graph r 1 126 := by
  rw [←graph_order,←every_root r]
  exact piRooted_spec graph connected r 1

theorem class_zero : piK graph connected 1 = graph.order :=
  exact126.trans graph_order.symm
end Prepub.K94.Packing
