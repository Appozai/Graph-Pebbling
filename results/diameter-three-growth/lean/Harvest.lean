import ThreeGrowth
open GraphPebbling.Core
namespace TriGrowth.Small
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {k : Nat} {B C D : Board (TkVert k)} {x y t : TkVert k} {m n : Nat}

def front (C : Board (TkVert k)) : Board (TkVert k)
  | .a => C .a
  | .g i => C (.g i)
  | _ => 0

def back (C : Board (TkVert k)) : Board (TkVert k)
  | .g _ | .a => 0
  | v => C v

def rows (C : Board (TkVert k)) (i : Fin k) := C (.u i) + C (.x i)/2
def cols (C : Board (TkVert k)) (i : Fin k) := C (.w i) + C (.x i)/2

def A (C : Board (TkVert k)) :=
  C .a/2 + total (List.finRange k) (fun i => C (.g i)/2)
def Z (C : Board (TkVert k)) :=
  C .z + total (List.finRange k) (fun i => rows C i/2)
def W (C : Board (TkVert k)) :=
  total (List.finRange k) (fun i => cols C i/2)

def gj (C : Board (TkVert k)) (j : Fin k) := A C + (C (.g j)-C (.g j)/2)
def wj (C : Board (TkVert k)) (j : Fin k) := W C + (cols C j-cols C j/2)
def uj (C : Board (TkVert k)) (j : Fin k) := (Z C-rows C j/2)/2 + rows C j

theorem move_half (h : Delivers (TkGraph k) B x n) (a : (TkGraph k).adj x y) :
    Delivers (TkGraph k) B y (n/2) := by
  obtain ⟨D,d,w⟩ := h
  obtain ⟨E,e,t⟩ := inward (B:=D) (u:=x) (v:=y) (n:=n/2) (.inr a) (by omega)
  exact ⟨E,reach_trans d e,t⟩

theorem merge (a : Delivers (TkGraph k) (front C) y n)
    (b : Delivers (TkGraph k) (back C) y m) : Delivers (TkGraph k) C y (n+m) := by
  apply (delivers_split _ _ _ _ _).mpr
  exact ⟨_,_,by intro v;cases v <;> simp [front,back,addBoard],a,b⟩

theorem include_back (h : Delivers (TkGraph k) (back C) y n) : Delivers (TkGraph k) C y n :=
  delivers_mono _ (by intro v;cases v <;> simp [back]) h

theorem include_front (h : Delivers (TkGraph k) (front C) y n) : Delivers (TkGraph k) C y n :=
  delivers_mono _ (by intro v;cases v <;> simp [front]) h

theorem near_cap (fail : ¬Solves (TkGraph k) C t) (a : x=t ∨ (TkGraph k).adj x t)
    (b : Delivers (TkGraph k) C x n) : n ≤ 1 := by
  apply Nat.le_of_not_gt;intro q;apply fail
  obtain ⟨D,d,u⟩ := b
  obtain ⟨E,e,w⟩ := inward (B:=D) (u:=x) (v:=t) (n:=1) a (by omega)
  exact ⟨E,reach_trans d e,w⟩

theorem cap_zero (fail : ¬Solves (TkGraph k) C t)
    (b : Delivers (TkGraph k) C t n) : n=0 := by
  obtain ⟨D,d,u⟩ := b
  exact Nat.eq_zero_of_not_pos (fun q => fail ⟨D,d,by omega⟩)

theorem here (B : Board (TkVert k)) (x : TkVert k) : Delivers (TkGraph k) B x (B x) :=
  ⟨_,.refl _,Nat.le_refl _⟩

theorem gather_g (C : Board (TkVert k)) (j : Fin k) :
    Delivers (TkGraph k) (front C) (.g j) (gj C j) := by
  let B : Board (TkVert k) := fun v => match v with
    | .g i => C (.g i)
    | _ => 0
  let f := fun i => C (.g i)/2 + if i=j then C (.g j)-C (.g j)/2 else 0
  have l : Delivers (TkGraph k) B (.g j) (total (List.finRange k) f) := by
    apply packed;intro i
    by_cases q : i=j
    · subst i;refine ⟨_,.refl _,?_⟩;simp [box,B,f];omega
    apply inward (u:=.g i) (v:=.g j) (.inr q);simp [box,B,f,q];omega
  have s : Delivers (TkGraph k) (single .a (C .a)) (.g j) (C .a/2) := by
    apply inward (k:=k) (u:=.a) (v:=.g j) (.inr True.intro);simp [single];omega
  have val := (delivers_split _ (front C) _ _ _).mpr
    ⟨_,_,by intro v;cases v <;> simp [front,B,single,addBoard],s,l⟩
  unfold f at val
  rw [total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange j),←Nat.add_assoc] at val
  exact val

theorem gather_w (C : Board (TkVert k)) (j : Fin k) :
    Delivers (TkGraph k) (back C) (.w j) (wj C j) := by
  let f := fun i => cols C i/2 + if i=j then cols C j-cols C j/2 else 0
  suffices Delivers (TkGraph k) (back C) (.w j) (total (List.finRange k) f) by
    unfold f at this
    rw [total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange j)] at this;exact this
  apply packed;intro i
  by_cases q : i=j
  · subst i
    have h := reach_add_right (TkGraph k) (single (.w j) (C (.w j)))
      (reach_edge_push (TkGraph k) (u:=.x j) (v:=.w j) rfl (C (.x j)/2))
    have le : leBoard (addBoard (single (.x j) (2*(C (.x j)/2))) (single (.w j) (C (.w j))))
        (box (back C) j) := by
      intro v;cases v <;> simp [box,back,addBoard,single] <;> split <;> subst_vars <;> omega
    obtain ⟨E,r,p⟩ := reach_mono _ le h
    exact ⟨E,r,by have := p (.w j);simp [f,cols,addBoard,single] at *;omega⟩
  have := via (back C) i (.w i) (.w j) rfl (by simp [box]) (.inr q)
  simpa [f,q,cols,back] using this
end TriGrowth.Small
