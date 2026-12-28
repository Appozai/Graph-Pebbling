import PrismPack
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1750000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {C F : Board V} {x y z u : V}

structure Tight (L : Levels G r) (C F : Board V) : Prop where
  path : Bypass L
  ban : Denied L C
  st : Stable L C F
  high : 2*G.order ≤ account L C+mass G F+2

theorem Tight.extra (h : Tight L C F) (v : V) (l : 2≤L.d v)
    (p : C v+F v≤1)
    (nd : ∀ w, L.d w=3 → G.adj w v → (L.d v=2 → C w≤1) ∧ C w≠7) : False := by
  have st : Stable L C (addBoard F (single v 1)) := by
    intro i a
    by_cases e : i=v
    · subst i; exact ⟨l,by simp [addBoard,single]; omega,nd⟩
    simp only [addBoard,single,e,↓reduceIte,Nat.add_zero] at a ⊢
    exact h.st i a
  have k := packing h.path h.ban st
  rw [mass_add,mass_single] at k
  have := h.high; omega

theorem Tight.exact_step (h : Tight L C F) (d : 2≤L.d x)
    (e : G.adj x y) (l : L.d x=L.d y+1) (p : 2≤C x) (k : C x≠7)
    (late : L.d x=2 → ∀ w, L.d w=3 → C w≤1) :
    Tight L (sweep C x y) (addBoard F (single x (2-C x%2))) ∧
    bill (L.d x) (sweep C x y x) + bill (L.d y) (sweep C x y y) + (2-C x%2)
      ≤ bill (L.d x) (C x) + bill (L.d y) (C y) := by
  have st := clear h.ban h.st d e l p late
  have b := denied_sweep h.ban e l
  have u := packing h.path b st
  have t := h.high
  have v := accounting L C e
  have a := linear_bill h.ban d e l p
  simp only [k,↓reduceIte] at a
  rw [mass_add,mass_single] at u
  exact ⟨⟨h.path,b,st,by rw [mass_add,mass_single]; omega⟩,by omega⟩

theorem Tight.shape (h : Tight L C F) (d : L.d x=3) :
    C x≤1 ∨ C x=3 ∨ C x=5 ∨ C x=6 ∨ C x=7 ∨ F x>0 := by
  by_cases i : 0<F x
  · omega
  have b := h.ban.cap x
  rw [d] at b
  by_cases k : C x=2 ∨ C x=4
  · obtain ⟨y,e,l⟩ := L.down x (by omega)
    have a := (h.exact_step (by omega) e l (by omega) (by omega) (by omega)).2
    have p := (denied_sweep h.ban e l).cap y
    have dy : L.d y=2 := by omega
    simp [sweep,Ne.symm (ne e),bill,d,dy] at p a
    omega
  omega

theorem Tight.finish_two (h : Tight L C F) (a : L.d u=2)
    (f : F u=0 ∨ C u+F u≤1) (empty : ∀ w, L.d w=3 → C w≤1) :
    C u=3 := by
  have b := h.ban.cap u; rw [a] at b
  by_cases t : C u≤1
  · exact (h.extra u (by omega) (by omega) (fun w i _ => by have := empty w i; omega)).elim
  obtain ⟨y,e,l⟩ := L.down u (by omega)
  have k := (h.exact_step (by omega) e l (by omega) (by omega) (fun _ => empty)).2
  have dy : L.d y=1 := by omega
  simp [sweep,Ne.symm (ne e),bill,a,dy] at k
  omega
end Prepub.Prism
