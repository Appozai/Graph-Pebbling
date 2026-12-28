import PrismCharge
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1750000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {C F : Board V} {x y z : V}

theorem reserve (h : Denied L C) (st : Stable L C F)
    (d : L.d x=3) (s : C x=7) (e : G.adj x z) (t : 2≤L.d z)
    (last : ∀ w, L.d w=3 → 2≤C w → C w=7) (a : G.adj x y)
    (u : L.d y=2) (n : z≠y) :
    Stable L (sweep C x y) (addBoard (addBoard F (single x (2-C x%2))) (single z 1)) := by
  have k := clear h st (by omega) a (by omega) (by omega) (by omega)
  have f : F z=0 := by
    by_cases p : 0<F z
    · exact ((st z p).2.2 x d e).2 s |>.elim
    omega
  intro v j
  by_cases i : v=z
  · subst v
    have p := reverse_fire h d s e t
    refine ⟨t,by simp [sweep,addBoard,single,f,n,Ne.symm (ne e)]; omega,?_⟩
    intro w dw wv
    have l : w≠y := fun i => by subst w; omega
    by_cases b : w=x
    · subst w; simp [sweep,s]
    have small : C w≤1 := Nat.le_of_not_gt (fun m =>
      b (separate h dw (last w dw m) wv d s e))
    simp only [sweep,b,l,↓reduceIte]; omega
  simp only [addBoard,single,i,↓reduceIte,Nat.add_zero] at j ⊢
  exact k v j

theorem less (e : G.adj x y) (p : 2≤C x) : mass G (sweep C x y)<mass G C := by
  let D := fun i => if i=x then C x%2 else C i
  have a : C=addBoard D (single x (2*(C x/2))) := by
    funext i; by_cases t : i=x <;> simp [D,addBoard,single,t] <;> omega
  have b : sweep C x y=addBoard D (single y (C x/2)) := by
    funext i; by_cases t : i=x
    · subst i; simp [D,sweep,addBoard,single,ne e]
    by_cases l : i=y <;> simp [D,addBoard,single,sweep,t,l] <;> subst_vars <;> simp [Ne.symm (ne e)]
  have h := mass_add G D (single x (2*(C x/2)))
  rw [← a,mass_single] at h
  rw [b,mass_add,mass_single]; omega

omit [DecidableEq V] in
theorem pick (L : Levels G r) (C : Board V) (a : ∃ x, 2≤C x) (h : Denied L C) :
    ∃ x, 2≤L.d x ∧ 2≤C x ∧
      (L.d x=2 → ∀ w, L.d w=3 → C w≤1) ∧
      (C x=7 → ∀ w, L.d w=3 → 2≤C w → C w=7) := by
  classical
  by_cases k : ∃ x, L.d x=3 ∧ 2≤C x ∧ C x≠7
  · obtain ⟨x,d,b,j⟩ := k; exact ⟨x,by omega,b,by omega,by omega⟩
  have last : ∀ w, L.d w=3 → 2≤C w → C w=7 := fun w d s =>
    Classical.byContradiction (fun n => k ⟨w,d,s,n⟩)
  by_cases u : ∃ x, L.d x=3 ∧ 2≤C x
  · obtain ⟨x,d,b⟩ := u; exact ⟨x,by omega,b,by omega,fun _ => last⟩
  obtain ⟨x,b⟩ := a
  have q := h.cap x
  have g : 2≤L.d x := by
    by_cases l : L.d x=0
    · rw [l] at q; omega
    by_cases l : L.d x=1
    · rw [l] at q; omega
    omega
  exact ⟨x,g,b,fun _ w d => Nat.le_of_not_gt (fun t => u ⟨w,d,t⟩),fun _ => last⟩

theorem packing (path : Bypass L) (h : Denied L C) (st : Stable L C F) :
    account L C+mass G F+2 ≤ 2*G.order := by
  induction n : mass G C using Nat.strongRecOn generalizing C F with
  | ind j ih =>
    by_cases a : ∃ x, 2≤C x
    · obtain ⟨x,d,p,late,last⟩ := pick L C a h
      obtain ⟨y,e,l⟩ := L.down x (by omega)
      have step := @ih _ (show mass G (sweep C x y)<j by have := less e p; omega)
      have u := denied_sweep h e l
      have v := linear_bill h d e l p
      by_cases m : C x=7
      · have dx : L.d x=3 := by
          have := L.bound x; have k := h.cap x
          by_cases i : L.d x=2
          · rw [i] at k; omega
          omega
        obtain ⟨z,b,t,k⟩ := path x dx y e
        have more := step u (reserve h st dx m b k (last m) e (by omega) t) rfl
        rw [mass_add,mass_add,mass_single,mass_single] at more
        simp only [m,↓reduceIte] at v more; omega
      have more := step u (clear h st d e l p late) rfl
      rw [mass_add,mass_single] at more
      simp only [m,↓reduceIte] at v; omega
    have lim (v) : C v≤1 := Nat.le_of_not_gt (fun t => a ⟨v,t⟩)
    have b : mass G (addBoard (addBoard (fun v => bill (L.d v) (C v)) F) (single r 2)) ≤
        mass G (fun _ => 2) := by
      apply mass_mono; intro v
      have w := lim v
      by_cases i : v=r
      · subst v
        have k := h.cap r; rw [L.zero] at k
        have f : F r=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt
          (fun j => by have := (st r j).1; rw [L.zero] at this; omega))
        simp [addBoard,single,bill,f,show C r=0 by omega]
      simp only [addBoard,single,i,↓reduceIte,Nat.add_zero]
      by_cases q : 0<F v
      · have t := st v q; have := L.bound v
        unfold bill; split <;> (try split) <;> omega
      unfold bill; split <;> (try split) <;> omega
    rw [mass_add,mass_add,mass_single,show mass G (fun _ => 2) = 2*G.order by
      simp [mass,total_const,Graph.order,Nat.mul_comm]] at b
    exact b

theorem cheap_eleven (d : Within G r) (c : IsKConnected G 2) (B : Board V)
    (l : 2*G.order < mass G B+2) :
    ∃ A, leBoard A B ∧ mass G A ≤ 11 ∧ Solves G A r := by
  obtain ⟨L,p,_⟩ := build r d c
  apply Classical.byContradiction; intro no
  have b : Denied L B := by
    left
    intro A sub k s
    have m : mass G A ≤ price3 L A := by
      apply mass_mono; intro z
      have a : 1 ≤ cost3 L z := Nat.pow_pos (by decide)
      exact Nat.le_mul_of_pos_left _ a
    exact no ⟨A,sub,by omega,s⟩
  have h := packing p b (F:=fun _ => 0) (by intro v j; exact (Nat.lt_irrefl _ j).elim)
  have a : mass G B ≤ account L B := by
    apply mass_mono; intro i
    simp only [bill]; split <;> (try split) <;> omega
  omega
#print axioms cheap_eleven
end Prepub.Prism
