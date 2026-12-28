import TenCharge
import ZeroLoss
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism
open Prepub.TwoFar (mark count positive)
namespace Prepub.Ten
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B C : Board V} {x y z u v w g : V}

def layer (L : Levels G r) (B : Board V) (n : Nat) (i : V) := if L.d i=n then B i else 0

theorem put (L : Levels G r) (B : Board V) (j n : Nat) (x : V) (k : Nat) (d : L.d x=n) :
    mass G (layer L (addBoard B (single x k)) j) =
      mass G (layer L B j) + (if n=j then k else 0) := by
  have a : layer L (addBoard B (single x k)) j =
      addBoard (layer L B j) (single x (if n=j then k else 0)) := by
    funext i; by_cases e : i=x
    · subst i; simp [layer,addBoard,single,d]; split <;> simp
    simp [layer,addBoard,single,e]
  rw [a,mass_add,mass_single]

theorem Shared.total (s : Shared L C x y z) (h : NoTen L C)
    (dz : L.d z=3) (bz : C z=0)
    (t : ∀ i, L.d i=3 → i≠x → i≠y → C i≤1) (k m : Nat)
    (q : (k=1 ∧ m=4) ∨ (k=2 ∧ m=1)) :
    charge L k C + 1 ≤ mass G (layer L C 1)+k*mass G (layer L C 2)+
      m*num L 3+k*3+k*3 := by
  classical
  have o : leBoard (addBoard (fun i => due k (L.d i) (C i)) (single z 1))
      (addBoard (addBoard (addBoard (addBoard (layer L C 1) (fun i => k*layer L C 2 i))
        (fun i => m*mark (fun j => L.d j=3) i)) (single x (k*3))) (single y (k*3))) := by
    intro i
    by_cases a : i=z
    · subst i; rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [due,layer,dz,bz,addBoard,single,mark,Ne.symm (ne s.ex),Ne.symm (ne s.ey)]
    by_cases b : i=x
    · subst i; rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [due,layer,s.dx,s.bx,addBoard,single,mark,ne s.ex,s.n]
    by_cases d : i=y
    · subst i; rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [due,layer,s.dy,s.byy,addBoard,single,mark,ne s.ey,Ne.symm s.n]
    have cap := pilecap h.block i
    have bd := L.bound i
    rcases (show L.d i=0 ∨ L.d i=1 ∨ L.d i=2 ∨ L.d i=3 by omega) with e|e|e|e
    · rw [e] at cap; simp [due,layer,e,addBoard,single,mark,a,b,d]; omega
    · simp [due,layer,e,addBoard,single,mark,a,b,d]
    · simp [due,layer,e,addBoard,single,mark,a,b,d]
    have := t i e b d
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [due,layer,e,addBoard,single,mark,a,b,d] <;> omega
  have a := mass_mono G o; simp only [mass_add,mass_single] at a
  unfold charge num count mass; rw [←total_scale_left,←total_scale_left]; exact a

theorem Shared.finish (s : Shared L C x y z) (h : NoTen L C)
    (dz : L.d z=3) (bz : C z=0) (n : G.order≤13)
    (p : 2*G.order+1≤charge L 1 C) (q : 2*G.order≤charge L 2 C+2)
    (t : ∀ i, L.d i=3 → i≠x → i≠y → C i≤1) : False := by
  obtain ⟨u,e,du⟩ := L.down x (by rw [s.dx]; decide)
  obtain ⟨v,f,dv⟩ := L.down y (by rw [s.dy]; decide)
  obtain ⟨w,g,dw⟩ := L.down z (by omega)
  rw [s.dx] at du; rw [s.dy] at dv
  have a : L.d u=2 := by omega
  have b : L.d v=2 := by omega
  have c : L.d w=2 := by omega
  let H := boost C u v w
  have j : Caps L H := s.boosted h e a f b g c
  obtain ⟨i,k,l⟩ := j.room
  have G1 : mass G (layer L C 1)+count G (site L H)≤num L 1 := by
    have m : mass G (layer L H 1) = mass G (layer L C 1) := by
      unfold H boost; rw [put L _ 1 2 _ _ c,put L _ 1 2 _ _ b,put L _ 1 2 _ _ a]; simp
    rw [←m]; exact j.gate_sum
  have G2 : mass G (layer L C 2)+7 ≤ num L 2+2*count G (site L H) := by
    have m : mass G (layer L H 2) = mass G (layer L C 2)+7 := by
      unfold H boost; rw [put L _ 2 2 _ _ c,put L _ 2 2 _ _ b,put L _ 2 2 _ _ a]; simp [Nat.add_assoc]
    rw [←m]; exact j.mid_sum
  have m := s.total h dz bz t 1 4 (by decide)
  have m' := s.total h dz bz t 2 1 (by decide)
  omega

theorem Shared.impossible (s : Shared L C x y z) (h : NoTen L C)
    (lip : ∀ i j, G.adj i j → L.d i ≤ L.d j+1) (n : G.order≤13)
    (b : 2*G.order≤mass G C+2) : False := by
  obtain ⟨dz,bz⟩ := s.empty h lip
  obtain ⟨p,q⟩ := start h dz bz b
  clear b
  induction l : mass G C using Nat.strongRecOn generalizing C with
  | ind j ih =>
    by_cases t : ∃ i, L.d i=3 ∧ i≠x ∧ i≠y ∧ 2≤C i
    · obtain ⟨i,d,ix,iy,k⟩ := t
      obtain ⟨v,a,r⟩ := L.down i (by omega)
      have m : L.d v=2 := by omega
      have f : Shared L (sweep C i v) x y z := by
        have xv : x≠v := fun o => by subst v; have := s.dx; omega
        have yv : y≠v := fun o => by subst v; have := s.dy; omega
        exact ⟨s.dx,s.dy,s.ex,s.ey,s.n,by simp [sweep,Ne.symm ix,xv,s.bx],
          by simp [sweep,Ne.symm iy,yv,s.byy]⟩
      have z' : sweep C i v z=0 := by
        have zi : z≠i := fun t => by subst i; omega
        have zv : z≠v := fun t => by subst v; omega
        simp [sweep,zi,zv,bz]
      have h1 := increase (B:=C) 1 (by decide) d m a
      have h2 := increase (B:=C) 2 (by decide) d m a
      exact ih _ (by have := less a k; omega) f (under_sweep h a r) z' (by omega) (by omega) rfl
    exact s.finish h dz bz n p q (fun i d ix iy => Nat.le_of_not_gt (fun k => t ⟨i,d,ix,iy,k⟩))
end Prepub.Ten
