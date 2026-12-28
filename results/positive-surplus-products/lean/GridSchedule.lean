import GridMoves
import PaperE_PositiveProducts_Part1
open GraphPebbling.Core GraphPebbling.PaperE
namespace Prepub.Grid
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G H : Graph V}

omit [DecidableEq V] in
theorem row (b i t : Nat) (f : Nat → V) (B : Board V) (z : i=0 → B (f 0)=0) :
    let v j := B (f j) + (if j=0 then t else 0)
    let r := sum (b+1) (fun j => B (f j))
    (if i=0 then 2*r else r)+t ≤ W (b+1) v := by
  dsimp only
  rw [show (if i=0 then 2*sum (b+1) (fun j => B (f j)) else sum (b+1) (fun j => B (f j))) =
        (if i=0 then 2 else 1)*sum (b+1) (fun j => B (f j)) by split <;> simp,
      add_W,W_site,← mul_sum]
  simp only [Nat.zero_lt_succ,↓reduceIte,Nat.pow_zero,Nat.one_mul]
  apply Nat.add_le_add_right; apply le_sum
  intro j _
  by_cases e : j=0
  · subst j; by_cases m : i=0 <;> simp [m] <;> have := z m <;> omega
  apply Nat.mul_le_mul_right
  have k := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show 1 ≤ j by omega)
  split <;> omega

theorem assemble {a b : Nat} {f : Nat → Nat → V} (ix : Index a b f)
    (vert : ∀ i j, i<a → j ≤ b → G.adj (f i j) (f (i+1) j))
    (horiz : ∀ i j, i ≤ a → j<b → H.adj (f i j) (f i (j+1)))
    (side : b ≤ a) (K : Graph V) (C : Board V) (big : 2^(a+b) ≤ mass K C) :
    Three G H C (f a b) := by
  let p := C (f 0 0)
  let B := fun v => if v=f 0 0 then 0 else C v
  have eq : addBoard B (single (f 0 0) p)=C := by
    funext v; by_cases e : v=f 0 0 <;> simp [B,addBoard,single,e,p]
  let R := fun i => sum (b+1) (fun j => B (f i j))
  have m : 2^a*2^b ≤ sum (a+1) R + p := by
    rw [← Nat.pow_add,← show mass K B = sum (a+1) R from area K ix B,
        ← mass_single K (f 0 0) p,← mass_add,eq]
    exact big
  obtain ⟨q,t,qk,tk,k⟩ := distribute a (2^b) p R
    (Nat.pow_le_pow_right (by decide) side) (Nat.pow_pos (by decide)) m
  let F := fun i => f i 0
  let J := fun i => f i b
  let X := addBoard B (line (a+1) F t)
  have u : CoversDist G C X := by
    rw [← eq]
    exact coversDist_add G (stay (leBoard_refl B))
      (fanout (f:=F) (fun i h => vert i 0 h (by omega)) t tk)
  have v : CoversDist H X (line (a+1) J q) := by
    have expanded : X = many (a+1) (fun i => addBoard
        (line (b+1) (f i) (fun j => B (f i j))) (single (f i 0) (t i))) := by
      rw [many_add]
      change X=addBoard (matrix a b f B) (line (a+1) F t)
      rw [reconstruct ix]
    rw [expanded]; apply many_play
    intro i hi
    let A := fun j => B (f i j) + (if j=0 then t i else 0)
    have elem : line (b+1) (f i) A =
        addBoard (line (b+1) (f i) (fun j => B (f i j))) (single (f i 0) (t i)) := by
      funext x
      have z : (fun j => single (f i j) (A j) x) =
          fun j => single (f i j) (B (f i j)) x + (if j=0 then single (f i 0) (t i) x else 0) := by
        funext j; by_cases o : j=0
        · subst j; simp [A,single]; split <;> omega
        simp [A,o]
      unfold line many addBoard
      rw [z,add_sum,sum_site]; simp
    change CoversDist H (addBoard _ _) (single (f i b) (q i))
    rw [← elem]
    apply sweep (fun j hj => horiz i j (by omega) hj)
    exact Nat.le_trans (k i (by omega)) (row b i (t i) (f i) B (by intro e; subst i; simp [B]))
  exact execute u v (sweep (fun i h => vert i b h (by omega)) q (by simpa using qk))

/-- A stage is a Reach in a spanning subgraph allowing one coordinate only. -/
def axis {U W : Type} (G : Graph U) (H : Graph W) (first : Bool) : Graph (U × W) where
  verts := (Cart G H).verts
  nodup := (Cart G H).nodup
  complete := (Cart G H).complete
  adj x y := if first then x.2=y.2 ∧ G.adj x.1 y.1 else x.1=y.1 ∧ H.adj x.2 y.2
  irrefl x := by split <;> intro h <;> first | exact G.irrefl _ h.2 | exact H.irrefl _ h.2
  symm := by
    intro x y h
    cases first <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
    · exact ⟨h.1.symm,H.symm h.2⟩
    exact ⟨h.1.symm,G.symm h.2⟩

theorem valid_stage {U W : Type} {G : Graph U} {H : Graph W} {i : Bool}
    {B C : Board (U × W)} (h : Reach (axis G H i) B C) : Reach (Cart G H) B C := by
  induction h with
  | refl => exact .refl _
  | tail _ t ih =>
    obtain ⟨x,y,e,m,p,q,o⟩ := t
    refine .tail ih ⟨x,y,?_,m,p,q,o⟩
    cases i
    · exact .inl e
    · exact .inr e

def atIndex (a i : Nat) : Fin (a+1) := ⟨a-i,by omega⟩
theorem next (a i : Nat) (h : i<a) : (PathGraph (a+1)).adj (atIndex a i) (atIndex a (i+1)) :=
  .inr (by simp [atIndex]; omega)

def CornerThree (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (C : Board (Fin m × Fin n)) :=
  let V := axis (PathGraph m) (PathGraph n) true
  let H := axis (PathGraph m) (PathGraph n) false
  let r : Fin m × Fin n := (⟨0,hm⟩,⟨0,hn⟩)
  Three V H C r ∨ Three H V C r

theorem corner (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (C : Board (Fin m × Fin n))
    (massC : 2^(m+n-2) ≤ mass (Cart (PathGraph m) (PathGraph n)) C) :
    CornerThree m n hm hn C := by
  cases m with
  | zero => omega
  | succ a =>
    cases n with
    | zero => omega
    | succ b =>
      let P := Cart (PathGraph (a+1)) (PathGraph (b+1))
      let f := fun i j => (atIndex a i,atIndex b j)
      have z : f a b = (⟨0,hm⟩,⟨0,hn⟩) := by simp [f,atIndex]
      have ix : Index a b f := by
        rintro ⟨x,y⟩
        refine ⟨a-x.val,b-y.val,by omega,by omega,?_⟩
        intro i j hi hj; simp [f,atIndex,Fin.ext_iff]; omega
      have m : 2^(a+b) ≤ mass P C := by
        rw [show a.succ + b.succ - 2=a+b by omega] at massC; exact massC
      by_cases e : b ≤ a
      · left; rw [← z]
        exact assemble (G:=axis (PathGraph (a+1)) (PathGraph (b+1)) true)
          (H:=axis (PathGraph (a+1)) (PathGraph (b+1)) false) ix (fun i _ h _ => ⟨rfl,next a i h⟩)
          (fun _ j _ h => ⟨rfl,next b j h⟩) e P C m
      right; rw [← z]
      have flip : Index b a (fun i j => f j i) := by
        intro v; obtain ⟨i,j,u,w,t⟩ := ix v
        exact ⟨j,i,w,u,fun x y l k => (t y x k l).trans and_comm⟩
      exact assemble (G:=axis (PathGraph (a+1)) (PathGraph (b+1)) false)
          (H:=axis (PathGraph (a+1)) (PathGraph (b+1)) true) flip (fun i _ h _ => ⟨rfl,next b i h⟩)
        (fun _ j _ h => ⟨rfl,next a j h⟩) (by omega) P C (by rw [Nat.add_comm]; exact m)

#print axioms corner
#print axioms valid_stage
end Prepub.Grid
