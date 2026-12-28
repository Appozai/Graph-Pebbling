import BlockPool
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Parity
set_option maxHeartbeats 1300000
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem isolate {a : X} {l : List X} (h : a ∈ l) : ∃ r, l.Perm (a::r) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | w
    · exact ⟨_,.refl _⟩
    obtain ⟨r,g⟩ := ih w
    exact ⟨x::r,(g.cons x).trans (.swap _ _ _)⟩

omit [DecidableEq Y] in
theorem collide (f : Y → X) (U : List X) (ys : List Y)
    (h : ∀ y ∈ ys, f y ∈ U) (big : U.length < ys.length) :
    ∃ a b r, ys.Perm (a::b::r) ∧ f a = f b := by
  have nd : ¬ (ys.map f).Nodup := by
    intro n
    have le := List.Nodup.length_le_of_subset n (show ys.map f ⊆ U by
      intro x k; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp k; exact h y hy)
    rw [List.length_map] at le
    omega
  clear big h
  induction ys with
  | nil => exact False.elim (nd (by simp))
  | cons a ys ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    by_cases z : f a ∈ ys.map f
    · obtain ⟨b,hb,e⟩ := List.mem_map.mp z
      obtain ⟨r,p⟩ := isolate hb
      exact ⟨a,b,r,p.cons a,e.symm⟩
    obtain ⟨b,c,r,p,e⟩ := ih (fun n => nd ⟨z,n⟩)
    exact ⟨b,c,a::r,(p.cons a).trans ((List.Perm.swap _ _ _).trans
      ((List.Perm.swap _ _ _).cons b)),e⟩

theorem front (x : X) (xs : List X) (big : 2 ≤ xs.length) :
    ∃ a b r, xs.Perm (a::b::r) ∧ (x ∈ xs → x=a) := by
  by_cases h : x ∈ xs
  · obtain ⟨l,p⟩ := isolate h
    have := p.length_eq
    cases l with
    | nil => simp at this; omega
    | cons b r => exact ⟨_,_,_,p,fun _ => rfl⟩
  cases xs with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil => simp at big
    | cons b r => exact ⟨a,b,r,.refl _,fun z => False.elim (h z)⟩

def Valid (f : Y → X) (ys : List Y) (xs : List X) (edges : List (Y × X)) : Prop :=
  (∀ y, (edges.map Prod.fst).count y ≤ ys.count y) ∧
  (∀ a ∈ edges, f a.1 ≠ a.2) ∧
  (edges.map Prod.snd).Nodup ∧
  (∀ x ∈ edges.map Prod.snd, x ∈ xs) ∧
  (∀ x, ((edges.map (fun e => f e.1)).count x + (edges.map Prod.snd).count x)%2 = xs.count x%2)

theorem plan (f : Y → X) (U xs : List X) (ys : List Y)
    (colors : ∀ y ∈ ys, f y ∈ U) (sub : xs ⊆ U) (nd : xs.Nodup)
    (even : xs.length%2=0) (big : U.length+xs.length ≤ ys.length+1) :
    ∃ edges, Valid f ys xs edges ∧ edges.length ≤ xs.length ∧
      (xs.length = U.length → 0 < xs.length → edges.length < xs.length) := by
  by_cases empty : xs = []
  · subst xs; exact ⟨[],by simp [Valid]⟩
  have pos : 2 ≤ xs.length := by
    have h : xs.length ≠ 0 := by simpa using empty
    omega
  obtain ⟨a,b,r,p,eq⟩ := collide f U ys colors (by omega)
  obtain ⟨x,y,z,g,head⟩ := front (f a) xs pos
  have elen := g.length_eq
  simp only [List.length_cons] at elen
  have plen := p.length_eq
  simp only [List.length_cons] at plen
  have dn := g.nodup_iff.mp nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at dn
  have lift (j) (hj : j ∈ z) : j ∈ xs :=
    g.mem_iff.mpr (by simp [hj])
  have col (w) (hw : w ∈ r) : f w ∈ U := colors w (p.mem_iff.mpr (by simp [hw]))
  obtain ⟨es,⟨stock,sep,unique,sites,par⟩,cap,_⟩ := plan f U z r col
    (by intro i h; exact sub (lift _ h)) dn.2.2 (by omega) (by omega)
  have nx : x ∉ es.map Prod.snd := fun h => dn.1.2 (sites x h)
  have ny : y ∉ es.map Prod.snd := fun h => dn.2.1 (sites y h)
  have fa : f a ≠ y := fun h => dn.1.1 ((head (g.mem_iff.mpr (by simp [h]))).symm.trans h)
  by_cases e : f a=x
  · refine ⟨(a,y)::es,⟨?_,?_,?_,?_,?_⟩,by simp;omega,by simp;omega⟩
    · intro w; rw [p.count_eq w]; have h := stock w
      simp only [List.map_cons,List.count_cons]; omega
    · intro pair hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact fa
      exact sep _ hp
    · simpa using And.intro ny unique
    · intro i hi; rcases List.mem_cons.mp hi with rfl | hi
      · exact g.mem_iff.mpr (by simp)
      exact lift _ (sites _ hi)
    intro i
    rw [g.count_eq i]
    simp only [List.map_cons,List.count_cons,e]
    have := par i; omega
  refine ⟨(a,x)::(b,y)::es,⟨?_,?_,?_,?_,?_⟩,by simp;omega,?_⟩
  · intro w; rw [p.count_eq w]; have h := stock w
    simp only [List.map_cons,List.count_cons]; omega
  · intro pair hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact e
    rcases List.mem_cons.mp hp with rfl | hp
    · exact eq ▸ fa
    exact sep _ hp
  · simp [dn.1.1,nx,ny,unique]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact g.mem_iff.mpr (by simp)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact g.mem_iff.mpr (by simp)
    exact lift _ (sites _ hi)
  · intro i
    rw [g.count_eq i]
    simp only [List.map_cons,List.count_cons,←eq]
    have := par i; split <;> omega
  intro full _
  have n : f a ∉ xs := fun h => e (head h)
  have dn' : (f a::xs).Nodup := List.nodup_cons.mpr ⟨n,nd⟩
  have le := List.Nodup.length_le_of_subset dn' (show f a::xs ⊆ U by
    intro i h
    rcases List.mem_cons.mp h with rfl|h
    · exact colors a (p.mem_iff.mpr (by simp))
    exact sub h)
  rw [List.length_cons] at le; omega
termination_by xs.length
decreasing_by have hh := g.length_eq; simp only [List.length_cons] at hh; omega
end Parity
