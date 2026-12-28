import GateBlock
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {w C : Board Pt} {p : Nat} {t : Block}

def Rich (w : Board Pt) (p : Nat) (C : Board Pt) (xs ys : List Pt) (k : Nat) : Prop :=
  ∃ es : List Arc, ready w es=true ∧ (es.map Prod.fst).Nodup ∧ es.length=k ∧
    ∀ e ∈ es, 2 ≤ C e.1 ∧ w e.1=p ∧ e.1 ∈ xs ∧ e.2.1 ∈ ys ∧ e.2.2 ∈ ys

theorem singles (C : Board Pt) (ok : healthy w p t) :
    Rich w p C (sites t) (ends t) (payout C t) := by
  let m := fun j => decide (2 ≤ C (t.src j))
  have eq : size C t=total sixList (act m) := by
    unfold size sites; rw [raw_map]; apply total_congr; intro x _; simp [act,m,busy]
  obtain ⟨l,a,b,c⟩ := block_choice m
  unfold payout; rw [eq,←c]
  suffices ∀ s, goodList m s=true → (s.map Prod.fst).Nodup →
      Rich w p C (sites t) (ends t) s.length ∧ ready w (s.map (arcOf t))=true ∧
      ∀ e ∈ s, 2 ≤ C (t.src e.1) from (this l a b).1
  intro s
  have g : goodList m s=true → ready w (s.map (arcOf t))=true ∧ ∀ e ∈ s, 2 ≤ C (t.src e.1) := by
    induction s with
    | nil => simp [ready]
    | cons e es ih =>
      simp only [goodList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] 
      rintro ⟨⟨me,z⟩,q⟩
      obtain ⟨r,k⟩ := ih q
      refine ⟨?_,?_⟩
      · simp only [List.map_cons,ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
        refine ⟨⟨(ok.1 e.1 e.2).1,?_⟩,r⟩
        intro f v; obtain ⟨i,a,rfl⟩ := List.mem_map.mp v
        exact ⟨Nat.le_of_eq ((ok.1 e.1 e.2).2.trans (ok.1 i.1 i.2).2.symm),
          ok.2.2 _ _ (z i a).1,ok.2.2 _ _ (z i a).2⟩
      intro i a
      rcases List.mem_cons.mp a with rfl|f
      · exact of_decide_eq_true me
      exact k _ f
  intro l h
  obtain ⟨r,k⟩ := g l
  refine ⟨⟨s.map (arcOf t),r,?_,List.length_map _,?_⟩,r,k⟩
  · have j : ((s.map Prod.fst).map t.src).Nodup :=
      h.map t.src ok.2.1
    simp only [List.map_map] at j ⊢; exact j
  intro f v; obtain ⟨i,a,rfl⟩ := List.mem_map.mp v
  exact ⟨k i a,(ok.1 i.1 i.2).2,there t i⟩

theorem merge_ready {a b : List Arc} (sa : ready w a=true) (sb : ready w b=true)
    (u : ∀ e ∈ a, ∀ f ∈ b, w e.1 ≤ w f.1 ∧ e.2.1 ≠ f.2.1 ∧ e.2.1 ≠ f.2.2) :
    ready w (a++b)=true := by
  induction a with
  | nil => exact sb
  | cons e a ih =>
    simp only [List.cons_append,ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at sa ⊢
    refine ⟨⟨sa.1.1,?_⟩,ih sa.2 (fun f v => u _ (.tail _ v))⟩
    intro f v; exact (List.mem_append.mp v).elim (sa.1.2 f) (u e (by simp) f)

def rankOf (C : Board Pt) (ts : List Block) := total ts (payout C)
theorem pack_all (C : Board Pt) (ts : List Block) (ok : ∀ t ∈ ts, healthy w p t)
    (s : (ts.flatMap sites).Nodup) (d : (ts.flatMap ends).Nodup) :
    Rich w p C (ts.flatMap sites) (ts.flatMap ends) (rankOf C ts) := by
  induction ts with
  | nil => exact ⟨[],rfl,by simp,rfl,by simp⟩
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.nodup_append] at s d ⊢
    obtain ⟨a,q,n,l,u⟩ := singles C (ok t (by simp))
    obtain ⟨b,r,m,k,v⟩ := ih (fun t j => ok _ (.tail _ j)) s.2.1 d.2.1
    refine ⟨a++b,merge_ready q r ?_,?_,by rw [List.length_append,l,k];rfl,?_⟩
    · intro e x f y
      obtain ⟨_,g,_,i,_⟩ := u e x
      obtain ⟨_,h,_,j,z⟩ := v f y
      exact ⟨by omega,d.2.2 _ i _ j,d.2.2 _ i _ z⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨n,m,?_⟩
      intro x e y f
      obtain ⟨i,t,rfl⟩ := List.mem_map.mp e
      obtain ⟨j,b,rfl⟩ := List.mem_map.mp f
      exact s.2.2 _ (u i t).2.2.1 _ (v j b).2.2.1
    intro e j
    rcases List.mem_append.mp j with x|y
    · obtain ⟨l,g,h,i,z⟩ := u _ x
      exact ⟨l,g,List.mem_append_left _ h,List.mem_append_left _ i,List.mem_append_left _ z⟩
    obtain ⟨l,g,h,i,z⟩ := v _ y
    exact ⟨l,g,List.mem_append_right _ h,List.mem_append_right _ i,List.mem_append_right _ z⟩
end Prepub.K94.Packing
