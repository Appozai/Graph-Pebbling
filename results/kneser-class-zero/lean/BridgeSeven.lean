import BridgeClass
import PaperG_K73
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

open GraphPebbling.PaperG

theorem numbering (A : Graph U) {n : Nat} (t : A.order=n) :
    ∃ f : Fin n → U, (∀ i j,f i=f j → i=j) ∧ ∀ u,∃ i,f i=u := by
  unfold Graph.order at t
  subst n
  refine ⟨A.verts.get,?_,fun u => List.get_of_mem (A.complete u)⟩
  intro i j q
  have l := List.pairwise_iff_getElem.mp A.nodup
  by_cases a : i.val<j.val
  · exact False.elim (l i j i.isLt j.isLt a q)
  by_cases b : j.val<i.val
  · exact False.elim (l j i j.isLt i.isLt b q.symm)
  exact Fin.ext (by omega)

variable {f : Fin 7 → U}
def tripleOn (f : Fin 7 → U) (a : Triple7) : Board U :=
  addBoard (addBoard (single (f a.a) 1) (single (f a.b) 1)) (single (f a.c) 1)

theorem three_mass (A : Graph U) (f : Fin 7 → U) (a : Triple7) :
    mass A (tripleOn f a)=3 := by simp [tripleOn,mass_add,mass_single]

theorem tripleValue (inj : ∀ i j,f i=f j → i=j) (a : Triple7) (i : Fin 7) :
    tripleOn f a (f i)=(if a.contains i then 1 else 0) := by
  have iff (x y) : f x=f y ↔ x=y := ⟨inj x y,congrArg f⟩
  have := a.hab;have := a.hbc
  simp only [tripleOn,addBoard,single,iff,Triple7.contains,decide_eq_true_eq]
  split <;> split <;> split <;> split <;> omega

theorem three_inj (inj : ∀ i j,f i=f j → i=j) (a b : Triple7)
    (e : tripleOn f a=tripleOn f b) : a=b := by
  have eq (i) := congrFun e (f i)
  have matchAt (i) : (i=a.a ∨ i=a.b ∨ i=a.c) ↔ (i=b.a ∨ i=b.b ∨ i=b.c) := by
    have u := eq i
    simp only [tripleValue inj,Triple7.contains,decide_eq_true_eq] at u
    split at u <;> split at u <;> simp_all only [Nat.zero_ne_one,Nat.one_ne_zero]
  have ha := (matchAt a.a).mp (.inl rfl)
  have hb := (matchAt a.b).mp (.inr (.inl rfl))
  have hc := (matchAt a.c).mp (.inr (.inr rfl))
  cases a;cases b;simp only at ha hb hc;congr 1 <;> omega

theorem three_edge (inj : ∀ i j,f i=f j → i=j) (sur : ∀ u,∃ i,f i=u) (a b : Triple7) :
    K73Graph.adj a b ↔ ∀ u, tripleOn f a u=0 ∨ tripleOn f b u=0 := by
  change (List.finRange 7).all (fun i => !(a.contains i && b.contains i))=true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h u;obtain ⟨i,rfl⟩ := sur u;have := h i (List.mem_finRange i)
    rw [tripleValue inj,tripleValue inj]
    cases p : a.contains i <;> cases q : b.contains i <;> simp [p,q] at this ⊢
  intro h i _;have := h (f i)
  rw [tripleValue inj,tripleValue inj] at this
  cases p : a.contains i <;> cases q : b.contains i <;> simp [p,q] at this ⊢

theorem sorted_three (a b c : Fin 7) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ t : Triple7, ∀ i,t.contains i=true → i=a ∨ i=b ∨ i=c := by
  have e : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨ (b<c ∧ c<a) ∨
      (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by omega
  rcases e with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact ⟨⟨a,b,c,p,q⟩,by simp [Triple7.contains]⟩
  · exact ⟨⟨a,c,b,p,q⟩,by simp [Triple7.contains]⟩
  · exact ⟨⟨b,a,c,p,q⟩,by simp [Triple7.contains]⟩
  · exact ⟨⟨b,c,a,p,q⟩,by simp [Triple7.contains]⟩
  · exact ⟨⟨c,a,b,p,q⟩,by simp [Triple7.contains]⟩
  exact ⟨⟨c,b,a,p,q⟩,by simp [Triple7.contains]⟩

theorem tripleFull (inj : ∀ i j,f i=f j → i=j) (sur : ∀ u,∃ i,f i=u)
    (B : Board U) (bit : ∀ i,B i ≤ 1) (m : mass A B=3) :
    ∃ a,tripleOn f a=B := by
  obtain ⟨x,p⟩ := positive_site (A:=A) (B:=B) (by omega)
  have v : B x=1 := by have := bit x;omega
  have := drop_mass A v
  obtain ⟨y,z,n,b,c⟩ := two_sites (A:=A) (B:=dropAt B x)
    (by omega) (fun i => Nat.le_trans (Nat.sub_le _ _) (bit i))
  obtain ⟨i,rfl⟩ := sur x;obtain ⟨j,rfl⟩ := sur y;obtain ⟨l,rfl⟩ := sur z
  have ij : i≠j := by rintro rfl;simp [dropAt,single,v] at b
  have il : i≠l := by rintro rfl;simp [dropAt,single,v] at c
  obtain ⟨a,e⟩ := sorted_three i j l ij il (fun u => n (congrArg f u))
  refine ⟨a,funext (total_tight (G:=A) ?_ (by rw [m,three_mass];omega))⟩
  intro u;obtain ⟨w,rfl⟩ := sur u
  rw [tripleValue inj];split
  · rename_i t
    unfold dropAt at b c
    rcases e w t with rfl|rfl|rfl <;> omega
  omega
end Prepub.Paired
