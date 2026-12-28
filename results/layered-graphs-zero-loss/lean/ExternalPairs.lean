import AttachPlay
open GraphPebbling.Core GraphPebbling.PaperD
namespace External
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {t : Nat} {J : Graph (V ⊕ Fin t)}

theorem one_missing {B C : Board V} (p : Reach G B C) (A : Board V) (x : V)
    (diff : leBoard B (addBoard A (single x 1))) :
    ∃ E y, Reach G A E ∧ leBoard C (addBoard E (single y 1)) := by
  induction p with
  | refl => exact ⟨A,x,.refl _,diff⟩
  | @tail F L _ st ih =>
    obtain ⟨E,y,h,g⟩ := ih
    obtain ⟨u,v,edge,ge,a,b,rest⟩ := st
    have ne : v ≠ u := fun e => by subst v; exact G.irrefl _ edge
    unfold leBoard addBoard single at g
    by_cases stock : 2 ≤ E u
    · let E' z := if z=u then E z-2 else if z=v then E z+1 else E z
      have m : Step G E E' := ⟨u,v,edge,stock,by simp [E'];omega,by simp [E',ne],
        by intro z s k; simp [E',s,k]⟩
      refine ⟨E',y,.tail h m,?_⟩
      intro z
      have := g z
      unfold addBoard single E'
      by_cases s : z=u
      · subst z; simp only [↓reduceIte]; omega
      by_cases k : z=v
      · subst z; simp only [ne,↓reduceIte]; omega
      simp only [s,k,↓reduceIte,rest z s k]; exact this
    have uy : u=y := by
      have := g u
      split at this
      · assumption
      omega
    subst y
    refine ⟨E,v,h,?_⟩
    intro z
    have := g z
    unfold addBoard single
    by_cases s : z=u
    · subst z; simp [Ne.symm ne] at *; omega
    by_cases k : z=v
    · subst z; simp [ne] at *; omega
    simp [s,k,rest z s k] at *; omega

theorem drop_one {A B : Board V} {q : Nat} {x : V}
    (diff : leBoard B (addBoard A (single x 1))) (ok : Delivers G B r q) :
    Delivers G A r (q-1) := by
  obtain ⟨C,p,g⟩ := ok
  obtain ⟨E,y,h,k⟩ := one_missing p A x diff
  have a := k r
  unfold addBoard single at a
  exact ⟨E,h,by split at a <;> omega⟩

def inner (A : Board (V ⊕ Fin t)) : Board V := fun x => A (.inl x)
def credit (A : Board (V ⊕ Fin t)) := total (List.finRange t) (fun i => A (.inr i)/2)

omit [DecidableEq V] in
theorem in_credit {A B : Board (V ⊕ Fin t)} (v : Fin t)
    (b : B (.inr v) = A (.inr v) + 1) (g : ∀ i, i ≠ v → B (.inr i) = A (.inr i)) :
    credit B ≤ credit A + 1 := by
  unfold credit
  rw [←total_ite_eq (List.nodup_finRange t) (List.mem_finRange v) 1,←total_add]
  apply total_le_total
  intro i _
  split
  · rename_i a; subst i; omega
  rename_i h; rw [g i h]; omega

omit [DecidableEq V] in
theorem out_credit {A B : Board (V ⊕ Fin t)} (u : Fin t)
    (a : B (.inr u)+2 = A (.inr u)) (g : ∀ i, i ≠ u → B (.inr i) = A (.inr i)) :
    credit B+1 = credit A := by
  unfold credit
  rw [←total_ite_eq (List.nodup_finRange t) (List.mem_finRange u) 1,←total_add]
  apply total_congr
  intro i _
  split
  · rename_i z; subst i; omega
  rename_i h; rw [g i h]; omega

theorem retreat (same : ∀ x y, J.adj (.inl x) (.inl y) → G.adj x y)
    (gate : ∀ x w, J.adj (.inl x) (.inr w) → x=r ∨ G.adj x r)
    (sep : ∀ u v, ¬ J.adj (.inr u) (.inr v))
    {A B : Board (V ⊕ Fin t)} (step : Step J A B) (q : Nat)
    (ok : Delivers G (inner B) r (q-credit B)) :
    Delivers G (inner A) r (q-credit A) := by
  obtain ⟨u,v,e,h,a,b,g⟩ := step
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      have eq : credit B = credit A := by
        apply total_congr; intro i _; rw [g (.inr i) (by simp) (by simp)]
      rw [eq] at ok
      have mv : Step G (inner A) (inner B) :=
        ⟨x,y,same x y e,h,a,b,fun z u v => g _ (by simpa) (by simpa)⟩
      obtain ⟨E,p,k⟩ := ok
      exact ⟨E,reach_head mv p,k⟩
    | inr w =>
      have z := in_credit w b (fun i ne => g _ (by simp) (by simpa))
      have next : ∀ y, y ≠ x → inner B y = inner A y :=
        fun y ne => g _ (by simpa) (by simp)
      change inner B x+2 = inner A x at a
      have reach : ∃ C, Reach G (inner A) C ∧ leBoard (addBoard (inner B) (single r 1)) C := by
        rcases gate x w e with hit|direct
        · subst x
          refine ⟨_,.refl _,?_⟩
          intro y; unfold addBoard single; split
          · rename_i z; subst y; omega
          rename_i k; rw [next y k]; omega
        have ne : x ≠ r := fun g => by subst x; exact G.irrefl _ direct
        refine ⟨_,reach_step ⟨x,r,direct,h,?_,?_,?_⟩,leBoard_refl _⟩
        · simp [addBoard,single,ne,a]
        · simp [addBoard,single,next r (Ne.symm ne)]
        intro y hy hr; simp [addBoard,single,hr,next y hy]
      obtain ⟨C,p,ge⟩ := reach
      obtain ⟨F,s,k⟩ := ok
      obtain ⟨E,u,tg⟩ := reach_mono G ge (reach_add_right G (single r 1) s)
      have t1 := tg r
      simp [addBoard,single] at t1
      exact ⟨E,reach_trans p u,by omega⟩
  | inr w =>
    cases v with
    | inr j => exact False.elim (sep w j e)
    | inl y =>
      have z := out_credit w a (fun i ne => g _ (by simpa) (by simp))
      have diff : leBoard (inner B) (addBoard (inner A) (single y 1)) := by
        intro i
        simp only [inner,addBoard,single]
        split
        · rename_i c; subst i; omega
        rw [g _ (by simp) (by simpa)]; omega
      rw [←z,Nat.sub_add_eq]
      exact drop_one diff ok

/-- Initially isolated single pebbles outside the core add no delivery
capacity when every external vertex only meets the closed neighbourhood
of the target. More generally each outside pair adds at most one. -/
theorem restrict (same : ∀ x y, J.adj (.inl x) (.inl y) → G.adj x y)
    (gate : ∀ x w, J.adj (.inl x) (.inr w) → x=r ∨ G.adj x r)
    (sep : ∀ u v, ¬ J.adj (.inr u) (.inr v))
    (A : Board (V ⊕ Fin t)) (q : Nat) (ok : Delivers J A (.inl r) q) :
    Delivers G (inner A) r (q-credit A) := by
  have aux {B C} (p : Reach J B C) :
      Delivers G (inner C) r (q-credit C) → Delivers G (inner B) r (q-credit B) := by
    induction p with
    | refl => exact id
    | tail _ step ih => exact fun h => ih (retreat same gate sep step q h)
  obtain ⟨C,p,h⟩ := ok
  exact aux p ⟨_,.refl _,Nat.le_trans (Nat.sub_le _ _) h⟩
end External
