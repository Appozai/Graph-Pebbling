import TreePrice
open GraphPebbling.Core
namespace Prepub.Tree.Spider
set_option maxHeartbeats 2400000

inductive Site (m : Nat) where
  | hub
  | a (j : Fin m)
  | b (j : Fin m)
  | c (j : Fin m)
  deriving DecidableEq
open Site
variable {m : Nat}
def arm (j : Fin m) : List (Site m) := [a j,b j,c j]

theorem unique (l : List (Fin m)) (u : l.Nodup) : (l.flatMap arm).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨e,g⟩ := List.nodup_cons.mp u
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨by simp [arm],ih g,?_⟩
    intro z j w k
    obtain ⟨y,v,o⟩ := List.mem_flatMap.mp k
    have d : x ≠ y := by rintro rfl; contradiction
    simp [arm] at j o
    rcases j with rfl|rfl|rfl <;> rcases o with rfl|rfl|rfl <;> simp [d]

def back : Site m → Site m
  | hub => hub
  | a _ => hub
  | b j => a j
  | c j => b j

def star (m : Nat) : Graph (Site m) where
  verts := hub :: (List.finRange m).flatMap arm
  nodup := List.nodup_cons.mpr ⟨by simp [List.mem_flatMap,arm],unique _ (List.nodup_finRange m)⟩
  complete := by
    intro v
    cases v with
    | hub => simp
    | a j | b j | c j =>
      right
      exact List.mem_flatMap.mpr ⟨j,by simp,by simp [arm]⟩
  adj x y := (x ≠ hub ∧ back x=y) ∨ (y ≠ hub ∧ back y=x)
  irrefl := by intro x; cases x <;> simp [back]
  symm h := h.symm

theorem size : (star m).order = 3*m+1 := by
  have l (xs : List (Fin m)) : (xs.flatMap arm).length = 3*xs.length := by
    induction xs with
    | nil => simp
    | cons _ _ ih => rw [List.flatMap_cons,List.length_append,ih]; simp [arm]; omega
  simp [Graph.order,star,l]

theorem toHub (x : Site m) : ∃ d, WalkLen (star m) x hub d := by
  have step (x : Site m) (n : x ≠ hub) : (star m).adj x (back x) := .inl ⟨n,rfl⟩
  cases x with
  | hub => exact ⟨0,.refl _⟩
  | a j => exact ⟨1,.step (step (a j) (by simp)) (.refl _)⟩
  | b j => exact ⟨2,.step (step (b j) (by simp)) (.step (step (a j) (by simp)) (.refl _))⟩
  | c j => exact ⟨3,.step (step (c j) (by simp)) (.step (step (b j) (by simp))
      (.step (step (a j) (by simp)) (.refl _)))⟩

theorem conn (m : Nat) : Connected (star m) := by
  intro x y
  obtain ⟨_,u⟩ := toHub x
  obtain ⟨_,v⟩ := toHub y
  exact ⟨_,walkLen_trans u (walkLen_symm v)⟩

def first : Site m → Site m
  | hub => hub
  | a j | b j | c j => a j

def parent (r : Site m) : Site m → Site m
  | hub => first r
  | a j => if r=b j ∨ r=c j then b j else hub
  | b j => if r=c j then c j else a j
  | c j => b j

theorem side (r x : Site m) (h : x ≠ hub) :
    (x ≠ r ∧ parent r x = back x) ∨ (back x ≠ r ∧ parent r (back x) = x) := by
  cases x with
  | hub => contradiction
  | a j =>
    by_cases p : r=b j ∨ r=c j ∨ r=a j
    · rcases p with rfl|rfl|rfl <;> simp [parent,back,first]
    left; simp only [not_or] at p
    exact ⟨Ne.symm p.2.2,by simp [parent,back,p.1,p.2.1]⟩
  | b j =>
    by_cases p : r=c j ∨ r=b j
    · rcases p with rfl|rfl <;> simp [parent,back]
    simp only [not_or] at p
    exact .inl ⟨Ne.symm p.2,by simp [parent,back,p.1]⟩
  | c j =>
    by_cases p : r=c j
    · subst r; simp [parent,back]
    exact .inl ⟨Ne.symm p,rfl⟩

def tree (r : Site m) : Rooting (star m) r where
  up := parent r
  edge := by
    intro x h
    cases x with
    | hub => cases r <;> simp_all [star,parent,first,back]
    | a j => simp only [parent]; split <;> simp [star,back]
    | b j => simp only [parent]; split <;> simp [star,back]
    | c j => exact .inl ⟨by simp,rfl⟩
  sides := by
    intro x y e
    rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact side r x h
    exact (side r y h).symm

theorem sum (A : Board (Site m)) : mass (star m) A =
    A hub + total (List.finRange m) (fun j => A (a j) + A (b j) + A (c j)) := by
  have l (xs : List (Fin m)) : total (xs.flatMap arm) A =
      total xs (fun j => A (a j) + A (b j) + A (c j)) := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons,total_append,ih]; simp [arm]; omega
  unfold mass
  rw [show (star m).verts = _ from rfl]
  exact congrArg (fun n => A hub+n) (l (List.finRange m))

theorem many (r : Site m) : m ≤ 1 + leaves (tree r) := by
  rw [← bonus_mass,sum]
  have le (j : Fin m) : 1 ≤ bonus (tree r) (c j) := by
    by_cases e : c j=r
    · simp [bonus,addBoard,single,e]
    have h : ¬ Branch (tree r) (c j) := by
      rintro ⟨y,_,k⟩
      change parent r y = c j at k
      cases y with
      | hub => cases r <;> simp [parent,first] at k
      | a u => simp only [parent] at k; split at k <;> contradiction
      | b u =>
        simp only [parent] at k
        split at k
        · rename_i p; cases k; exact e p.symm
        contradiction
      | c u => contradiction
    simp [bonus,addBoard,single,tip,h]
  have h := total_le_total (xs:=List.finRange m) (f:=fun _ => 1)
    (g:=fun j => bonus (tree r) (a j)+bonus (tree r) (b j)+bonus (tree r) (c j))
    (by intro j _; have := le j; omega)
  rw [total_const,List.length_finRange] at h; omega
end Prepub.Tree.Spider
