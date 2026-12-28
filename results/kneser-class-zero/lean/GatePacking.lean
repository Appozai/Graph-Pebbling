import GateSwitch
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2000000
variable {w C : Board Pt}

abbrev Arc := Pt × Pt × Pt
abbrev arc (e : Arc) : Fork Pt := ⟨e.2.1,e.2.2,single e.1 2⟩
def clean (w : Board Pt) (e : Arc) : Prop :=
  e.2.1 ≠ e.2.2 ∧ disj e.1 e.2.1 ∧ disj e.1 e.2.2 ∧
  1 ≤ w e.1 ∧ w e.1 ≤ 2 ∧ w e.2.1=2*w e.1 ∧ w e.2.2=2*w e.1
instance (w : Board Pt) (e : Arc) : Decidable (clean w e) := by unfold clean disj; infer_instance

def ready (w : Board Pt) : List Arc → Bool
  | [] => true
  | e::es => decide (clean w e) &&
    es.all (fun f => decide (w e.1 ≤ w f.1 ∧ e.2.1 ≠ f.2.1 ∧ e.2.1 ≠ f.2.2)) && ready w es

def pick (C : Board Pt) (es : List Arc) :=
  (es.filter (fun e => decide (2 ≤ C e.1))).map arc

def value (w C : Board Pt) (x : Pt) := if 2 ≤ C x then w x else 0

theorem selected (es : List Arc) (h : ready w es = true) (C : Board Pt) :
    Ordered graph w (pick C es) ∧
    (∀ f ∈ pick C es, w f.left ≤ 4) ∧
    gain w (pick C es) = 2*total (es.map Prod.fst) (value w C) := by
  induction es with
  | nil => simp [pick,Ordered,gain]
  | cons e es ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨⟨ne,a,b,p,q,i,j⟩,le⟩,ok⟩ := h
    obtain ⟨ord,limit,v⟩ := ih ok
    by_cases big : 2 ≤ C e.1
    · have k : Usable graph w (arc e) :=
        fork_walk (d:=1) ne (by omega) (by omega) (by omega) (by decide)
          (.step a (.refl _)) (.step b (.refl _))
      have sub : pick C (e::es)=arc e :: pick C es := by simp [pick,big]
      rw [sub]
      refine ⟨⟨k,?_,ord⟩,?_,?_⟩
      · intro f mem
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
        have m := (List.mem_filter.mp hg).1
        have l := le g m
        have good : ∀ x ∈ es, clean w x := by
          clear m hg l
          suffices ∀ t, ready w t=true → ∀ x ∈ t, clean w x from this es ok
          intro t; induction t with
          | nil => simp
          | cons x xs ih =>
            simp only [ready,Bool.and_eq_true,decide_eq_true_eq]
            rintro ⟨⟨hx,_⟩,hxs⟩ y w'
            rcases List.mem_cons.mp w' with rfl|r
            · exact hx
            exact ih hxs y r
        have := good g m
        exact ⟨by change w e.2.1 ≤ w g.2.1; unfold clean at this; omega,l.2⟩
      · intro f mem
        rcases List.mem_cons.mp mem with rfl|t
        · change w e.2.1 ≤ 4; omega
        exact limit f t
      · change w e.2.1 + gain w (pick C es) = _
        rw [v,List.map_cons,total_cons]
        simp only [value,big,↓reduceIte]; omega
    have sub : pick C (e::es)=pick C es := by simp [pick,big]
    rw [sub]
    exact ⟨ord,limit,by rw [v,List.map_cons,total_cons];simp [value,big]⟩

theorem paid (es : List Arc) (h : (es.map Prod.fst).Nodup) (C : Board Pt) :
    leBoard (funds (pick C es)) C := by
  intro x
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at h
    by_cases big : 2 ≤ C e.1
    · rw [show pick C (e::es)=arc e :: pick C es by simp [pick,big]]
      change single e.1 2 x + funds (pick C es) x ≤ _
      by_cases t : x=e.1
      · subst x
        have v : funds (pick C es) e.1=0 := by
          apply total_zero_of_all_zero
          intro f a
          obtain ⟨g,r,rfl⟩ := List.mem_map.mp a
          have ne : e.1 ≠ g.1 := fun q => h.1 (List.mem_map.mpr ⟨g,(List.mem_filter.mp r).1,q.symm⟩)
          simp [single,ne]
        simpa [v,single] using big
      simpa [single,t] using ih h.2
    rw [show pick C (e::es)=pick C es by simp [pick,big]]
    exact ih h.2

def sources := graph.verts.filter (fun x => decide (net x=7))
def base (w C : Board Pt) := total sources (value w C)

structure Packing (w : Board Pt) where
  a : List Arc
  b : List Arc
  left : ready w a=true
  right : ready w b=true
  nd : (a.map Prod.fst ++ b.map Prod.fst).Nodup
  cover : ∀ x, net x=7 ↔ x ∈ a.map Prod.fst ++ b.map Prod.fst

theorem split (p : Packing w) (C : Board Pt) :
    ∃ fs, Valid w C fs ∧ (∀ f ∈ fs, w f.left ≤ 4) ∧ base w C ≤ gain w fs := by
  obtain ⟨a,b,_⟩ := List.nodup_append.mp p.nd
  obtain ⟨h,k,m⟩ := selected _ p.left C
  obtain ⟨u,v,n⟩ := selected _ p.right C
  have e : base w C = total (p.a.map Prod.fst ++ p.b.map Prod.fst) (value w C) := by
    exact total_nodup_perm_eq _ _ (graph.nodup.filter _) p.nd
      (by intro x; simp [graph, p.cover x]) _
  rw [total_append] at e
  by_cases t : base w C ≤ gain w (pick C p.a)
  · exact ⟨_,⟨h,paid _ a C⟩,k,t⟩
  exact ⟨_,⟨u,paid _ b C⟩,v,by omega⟩
end Prepub.K94.Packing
