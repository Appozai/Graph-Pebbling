import PebblingCore
open GraphPebbling.Core
namespace Prepub.Charge
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {r x y z : V}
def Dia (G : Graph V) := ∀ u v, u ≠ v → ¬G.adj u v → ∃ j, G.adj u j ∧ G.adj v j
def Miss (G : Graph V) (B : Board V) (r : V) := ¬Solves G B r
def Common (G : Graph V) (u v j : V) := G.adj u j ∧ G.adj v j
def Rich (G : Graph V) (r y : V) := ∃ u v, u ≠ v ∧ Common G r y u ∧ Common G r y v
def Other (G : Graph V) (r x y : V) := ∃ j, Common G r y j ∧ ¬G.adj x j
def Bypass (G : Graph V) (r : V) := ∀ x, x ≠ r → ¬ G.adj x r → ¬ Rich G r x →
  ∃ y z, y ≠ z ∧ G.adj x y ∧ G.adj x z ∧ y ≠ r ∧ z ≠ r ∧ ¬G.adj r y ∧ ¬G.adj r z ∧
    Other G r x y ∧ Other G r x z

omit [DecidableEq V] in
theorem zero (h : Miss G B r) : B r=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun a => h ⟨_,.refl _,a⟩))
theorem move (h : Miss G B r) (e : G.adj x y) (a : 2 ≤ B x) :
    ∃ C, Miss G C r ∧ C x+2=B x ∧ C y=B y+1 ∧ ∀ z, z ≠ x → z ≠ y → C z=B z := by
  let C i := if i=x then B i-2 else if i=y then B i+1 else B i
  have ne : y ≠ x := by rintro rfl;exact G.irrefl _ e
  have q : C x+2=B x := by simp [C];omega
  have w : C y=B y+1 := by simp [C,ne]
  have t (z) (i : z ≠ x) (j : z ≠ y) : C z=B z := by simp [C,i,j]
  have s : Step G B C := ⟨x,y,e,a,q,w,t⟩
  exact ⟨_,fun ⟨_,k,p⟩ => h ⟨_,reach_head s k,p⟩,q,w,t⟩

theorem far (h : Miss G B r) (p : 2 ≤ B x) : x ≠ r ∧ ¬ G.adj x r := by
  refine ⟨by rintro rfl;have := zero h;omega,fun e => ?_⟩
  exact h (delivers_of_walkLen G (.step e (.refl _)) (by simp;omega))

theorem limit (d : Dia G) (h : Miss G B r) (x : V) : B x ≤ 3 := by
  apply Nat.le_of_not_gt; intro p
  have f := far h (x:=x) (by omega)
  obtain ⟨j,a,b⟩ := d _ _ f.1 f.2
  exact h (delivers_of_walkLen G (.step a (.step (G.symm b) (.refl _))) (by simp;omega))

theorem no_edge (d : Dia G) (h : Miss G B r) (a : B x=3) (b : 2 ≤ B y) :
    ¬G.adj y x := by
  intro e
  obtain ⟨_,q,_,v,_⟩ := move h e b
  have := limit d q x; omega

theorem blocked (d : Dia G) (h : Miss G B r) (a : B x=3) (n : x ≠ y)
    (b : 2 ≤ B y) (e : Common G x y z) : B z=0 := by
  obtain ⟨C,q,_,v,m⟩ := move h e.2 b
  have g : x ≠ z := by rintro rfl;exact G.irrefl _ e.1
  have := no_edge d q (x:=x) (y:=z) ((m x n g).trans a)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun p => this (by omega) (G.symm e.1)))

theorem root_block (h : Miss G B r) (b : 2 ≤ B y) (e : Common G r y z) : B z=0 := by
  obtain ⟨C,q,_,v,m⟩ := move h e.2 b
  exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun p =>
    (far q (x:=z) (by omega)).2 (G.symm e.1)))

theorem exclusive (h : Miss G B r) (a : 2 ≤ B x) (b : 2 ≤ B y)
    (p : Common G r x z) (q : Common G r y z) : x=y := by
  apply Classical.byContradiction;intro n
  obtain ⟨C,l,_,v,m⟩ := move h p.2 a
  have g : y ≠ z := by rintro rfl;exact G.irrefl _ q.2
  have := root_block l (y:=y) (by rw [m y (Ne.symm n) g];exact b) q;omega

theorem private_edge (d : Dia G) (h : Miss G B r) (a : B x=3) {i j : V}
    (b : 2 ≤ B i) (c : 2 ≤ B j) (n : i ≠ x) (u : j ≠ x)
    (p : Common G x i z) (q : Common G x j z) : i=j := by
  apply Classical.byContradiction;intro ne
  obtain ⟨C,l,_,v,m⟩ := move h p.2 b
  have g : j ≠ z := by rintro rfl;exact G.irrefl _ q.2
  have f : x ≠ z := by rintro rfl;exact G.irrefl _ p.1
  have := blocked d l ((m x (Ne.symm n) f).trans a) (Ne.symm u)
    (by rw [m j (Ne.symm ne) g];exact c) q;omega

def Pivot (B : Board V) (x : V) := ∀ y, B y=3 → B x=3
def Ask (G : Graph V) (B : Board V) (r x i j : V) :=
  (2 ≤ B i ∧ Common G r i j) ∨ (B i=3 ∧ i ≠ x ∧ Common G x i j)
noncomputable def cell (G : Graph V) (B : Board V) (r x i j : V) :=
  if Ask G B r x i j then 1 else 0
def occ (B : Board V) (x : V) := if B x=0 then 0 else 1

theorem no_share (d : Dia G) (h : Miss G B r) (a : Pivot B x) {i j t : V}
    (p : Ask G B r x i t) (q : Ask G B r x j t) : i=j := by
  rcases p with ⟨b,e⟩|⟨b,n,e⟩ <;> rcases q with ⟨c,f⟩|⟨c,u,f⟩
  · exact exclusive h b c e f
  · exact exclusive h b (show 2 ≤ B j by omega) e ⟨e.1,f.2⟩
  · exact (exclusive h c (show 2 ≤ B i by omega) f ⟨f.1,e.2⟩).symm
  exact private_edge d h (a i b) (by omega) (by omega) n u e f

theorem vacant (d : Dia G) (h : Miss G B r) (a : Pivot B x) {i j : V}
    (p : Ask G B r x i j) : B j=0 ∧ j ≠ r := by
  rcases p with ⟨b,e⟩|⟨b,n,e⟩
  · exact ⟨root_block h b e,by rintro rfl;exact G.irrefl _ e.1⟩
  exact ⟨blocked d h (a i b) (Ne.symm n) (by omega) e,by rintro rfl;exact (far h (x:=i) (by omega)).2 e.2⟩
end Prepub.Charge
