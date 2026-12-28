import GateActive
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {w C B : Board Pt}

def Fixed (w C B : Board Pt) := ∀ x, 0 < w x → B x=C x
def Calm (w C : Board Pt) := ∀ x, 0 < w x → w x < 4 → C x ≤ 1
def Losing (C : Board Pt) := ¬ Solves graph C 0
def Close (w C : Board Pt) := 188 < tally w C

theorem fixed_tally (f : Fixed w C B) : tally w B = tally w C := by
  have v : (fun x => w x * B x) = fun x => w x * C x := by
    funext x
    by_cases t : 0 < w x
    · rw [f x t]
    simp [show w x=0 by omega]
  have k : holes w B=holes w C := by
    funext x
    unfold holes; split
    · rw [f x (by omega)]
    rfl
  unfold tally wt
  rw [v,k]

theorem fixed_calm (f : Fixed w C B) (a : Calm w C) : Calm w B := by
  intro x p q; rw [f x p]; exact a x p q

theorem step {x y : Pt} (h : Losing C) (g : graph.adj x y) (u : 2 ≤ C x) :
    ∃ D, Losing D ∧ D x+2=C x ∧ D y=C y+1 ∧ ∀ z, z ≠ x → z ≠ y → D z=C z := by
  let D z := if z=x then C z-2 else if z=y then C z+1 else C z
  have ne : y ≠ x := by rintro rfl; exact graph.irrefl _ g
  have a : D x+2=C x := by simp [D]; omega
  have b : D y=C y+1 := by simp [D,ne]
  have e (z) (m : z ≠ x) (n : z ≠ y) : D z=C z := by simp [D,m,n]
  have s : Step graph C D := ⟨x,y,g,u,a,b,e⟩
  exact ⟨D,fun ⟨_,q,v⟩ => h ⟨_,reach_head s q,v⟩,a,b,e⟩

theorem hole_bound (s : Certified w) (h : Losing C) (a : Board Pt)
    (valid : ∀ x, a x ≠ 0 → 1 < w x ∧ a x ≤ w x ∧ Below w C x ∧ C x%2=0) :
    tally w C + mass graph a ≤ 196 := by
  obtain ⟨D,_,same,st,par⟩ := normalize s.strategy h
  have le : leBoard (addBoard (addBoard (fun x => w x * D x) (holes w C)) a) w := by
    intro x
    by_cases z : a x=0
    · simp only [addBoard,z,holes,Nat.add_zero]
      by_cases p : w x=1
      · have := st x (by omega)
        have := par x (by intro y u v; omega)
        simp [p]; omega
      simp only [p,↓reduceIte,Nat.add_zero]
      by_cases u : w x=0
      · simp [u]
      simpa using Nat.mul_le_mul_left (w x) (st x (by omega))
    obtain ⟨u,v,q,t⟩ := valid x z
    have := st x (by omega)
    have := par x q
    have d : D x = 0 := by omega
    simpa [addBoard,holes,show w x ≠ 1 by omega,d] using v
  have r := mass_mono graph le
  rw [mass_add,mass_add,s.cost] at r
  unfold tally; rw [←same]; exact r

theorem one_hole (s : Certified w) (h : Losing C) {x : Pt} (t : 1 < w x)
    (q : Below w C x) (z : C x%2=0) : tally w C + w x ≤ 196 := by
  have v := hole_bound s h (single x (w x)) (by
    intro y m
    by_cases e : y=x
    · subst y; exact ⟨t,by simp [single],q,z⟩
    simp [single,e] at m)
  rwa [mass_single] at v

theorem single_even (s : Certified w) (h : Losing C) (c : Calm w C) (l : Close w C)
    {x y : Pt} (a : w x=4) (b : w y=4) (u : C x%2=0) (v : C y%2=0) : x=y := by
  apply Classical.byContradiction; intro ne
  have z := hole_bound s h (addBoard (single x 4) (single y 4)) (by
    intro i e
    by_cases k : i=x
    · subst i; exact ⟨by omega,by simp [addBoard,single,ne,a],by unfold Below; rw [a]; exact c,u⟩
    by_cases m : i=y
    · subst i; exact ⟨by omega,by simp [addBoard,single,k,b],by unfold Below; rw [b]; exact c,v⟩
    simp [addBoard,single,k,m] at e)
  rw [mass_add,mass_single,mass_single] at z
  unfold Close at l; omega

theorem enter (s : Certified w) (h : Losing C) (c : Calm w C) (l : Close w C)
    {x y : Pt} (a : w x=0) (b : w y=4) (e : graph.adj x y) (odd : C y%2=1) : C x ≤ 1 := by
  apply Nat.le_of_not_gt; intro big
  obtain ⟨D,bad,_,j,m⟩ := step h e big
  have q : Below w D y := by
    intro z u v; rw [m z (by rintro rfl; omega) (by rintro rfl; omega)]
    exact c z u (by omega)
  have k := one_hole s bad (x:=y) (by omega) q (by omega)
  have same : holes w D=holes w C := by
    funext z; unfold holes; split
    · rw [m z (by rintro rfl; omega) (by rintro rfl; omega)]
    rfl
  have up : (fun v => w v*D v) = addBoard (fun v => w v*C v) (single y 4) := by
    funext v
    by_cases n : v=x
    · subst v; simp [a,addBoard,single,show x ≠ y by rintro rfl; omega]
    by_cases u : v=y
    · subst v; simp [b,addBoard,single,j,Nat.mul_add]
    simp [addBoard,single,u,m v n u]
  unfold Close tally wt at l
  unfold tally wt at k
  rw [same,up,mass_add,mass_single] at k; omega
end Prepub.K94.Packing
