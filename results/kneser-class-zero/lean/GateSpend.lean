import GateSparse
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 34000000
set_option maxRecDepth 6000
variable {C D : Board Pt} {x y : Pt}
def home (x : Pt) : Idx :=
  if w0 x=2 then 0 else if w1 x=2 then 1 else if w2 x=2 then 2 else if w3 x=2 then 3 else 4
def exits (x : Pt) := (parent (home x) x,sister (home x) x)
def Mid (v : Pt) := net v ≠ 7 ∧ tagged v=true

theorem labels (x : Pt) (a : net x=7) :
    (exits x).1 < (exits x).2 ∧ Mid (exits x).1 ∧ Mid (exits x).2 ∧
      graph.adj x (exits x).1 ∧ graph.adj x (exits x).2 := by
  have r : ∀ x, net x=7 → (exits x).1 < (exits x).2 ∧
      (net (exits x).1 ≠ 7 ∧ tagged (exits x).1=true) ∧
      (net (exits x).2 ≠ 7 ∧ tagged (exits x).2=true) ∧
      disj x (exits x).1 ∧ disj x (exits x).2 := by unfold disj;decide
  exact r x a

theorem unique_exits (a : net x=7) (b : net y=7) (e : exits x=exits y) : x=y := by
  have n : (sources.map exits).Nodup := by decide
  suffices ∀ l : List Pt, (l.map exits).Nodup → x ∈ l → y ∈ l → x=y from
    this sources n (mem.mpr a) (mem.mpr b)
  intro l; induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_cons]
    rintro ⟨k,u⟩ (h|h) (j|j)
    · exact h.trans j.symm
    · subst t;exact False.elim (k (List.mem_map.mpr ⟨y,j,e.symm⟩))
    · subst t;exact False.elim (k (List.mem_map.mpr ⟨x,h,e⟩))
    exact ih u h j

def Thin (C : Board Pt) := ∀ v, net v=7 → C v<6
structure Paid (C D : Board Pt) : Prop where
  loss : Losing D
  down : mass graph D+1=mass graph C
  pair : PairsZ D+1=PairsZ C
  even : Em D=Em C
  mono : ∀ v, net v=7 → D v ≤ C v

theorem spend (h : Losing C) (a : net x=7) (b : 2 ≤ C x) (e : graph.adj x y) (r : Mid y) :
    ∃ D, Paid C D ∧ D y=C y+1 ∧ ∀ z, z ≠ x → z ≠ y → D z=C z := by
  obtain ⟨D,d,k,u,m⟩ := step h e b
  have n : x ≠ y := by rintro rfl;exact r.1 a
  have j := r.1
  have l := ledger_step n k u m (fun z v => if net z=7 then v/2 else 0) 1 0
    (by simp [a];omega) (by simp [j])
  have f := ledger_step n k u m (fun z v => if net z=7 then 1-v%2 else 0) 0 0
    (by simp [a];omega) (by simp [j])
  simp only [Nat.add_zero] at l f
  refine ⟨D,⟨d,step_mass graph ⟨x,y,e,b,k,u,m⟩,l,f,?_⟩,u,m⟩
  intro z t
  by_cases q : z=x
  · subst z;omega
  rw [m z q (by rintro rfl;exact j t)]; exact Nat.le_refl _

theorem trim (h : Losing C) (l : Thin C) (k : Nat) (a : 1 ≤ k) (r : k ≤ PairsZ C) :
    ∃ D, Losing D ∧ Thin D ∧ mass graph D+PairsZ C=mass graph C+k ∧ PairsZ D=k ∧ Em D=Em C := by
  induction hn : PairsZ C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases e : PairsZ C=k
    · exact ⟨C,h,l,by omega,e,rfl⟩
    obtain ⟨x,g,b⟩ := source (C:=C) (by omega)
    obtain ⟨_,j,_,p,_⟩ := labels x g
    obtain ⟨A,u,_,_⟩ := spend h g b p j
    have t := u.pair
    have s := u.down
    have w : Thin A := fun v m => Nat.lt_of_le_of_lt (u.mono v m) (l v m)
    obtain ⟨D,d,f,q,z,v⟩ := ih _ (show PairsZ A < n by omega) u.loss w (by omega) rfl
    exact ⟨D,d,f,by omega,z,v.trans u.even⟩

theorem force_even (h : Losing C) (a : net x=7) (b : 2 ≤ C x)
    {u v : Pt} (c : Mid u) (d : Mid v) (e : graph.adj x u) (f : graph.adj x v) (n : u ≠ v) :
    ∃ D, Paid C D ∧ D u%2=0 ∧
      (∀ z, z ≠ x → z ≠ u → z ≠ v → D z=C z) := by
  by_cases q : C u%2=1
  · obtain ⟨D,k,j,r⟩ := spend h a b e c
    exact ⟨D,k,by omega,fun z l m _ => r z l m⟩
  obtain ⟨D,k,j,r⟩ := spend h a b f d
  have := r u (by rintro rfl;exact c.1 a) n
  exact ⟨D,k,by omega,fun z l _ m => r z l m⟩
end Prepub.K94.Packing
