import ZLMoves
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
open Prepub.TwoFar (mark count positive count_sel mem_sel selected two_sel)
namespace Prepub.Zero
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v g : V} {Q : V → Board V} {T U : V → Prop}

omit [DecidableEq V] in
theorem mark_le (T : V → Prop) (v : V) : mark T v≤1 := by
  classical
  unfold mark; split <;> decide

theorem many_sites (G : Graph V) (l : List V) (n : l.Nodup) (a : ∀ i ∈ l, T i) :
    l.length ≤ count G T := by
  rw [← count_sel]
  exact nodup_sub_length_le n (fun i h => (mem_sel _ _ _).mpr (a i h))

omit [DecidableEq V] in
theorem tiny (G : Graph V) (k : ∀ x y, T x → T y → x=y) : count G T≤1 := by
  apply Nat.le_of_not_gt; intro h
  obtain ⟨x,y,n,b,c⟩ := two_sel G T h
  exact n (k _ _ b c)

omit [DecidableEq V] in
theorem three (G : Graph V) (h : 3≤count G T) :
    ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ T x ∧ T y ∧ T z := by
  classical
  have l := count_sel G T
  have n : (selected G T).Nodup := G.nodup.filter _
  cases a : selected G T with
  | nil => simp [a] at l; omega
  | cons i s =>
    cases s with
    | nil => simp [a] at l; omega
    | cons j s =>
      cases s with
      | nil => simp [a] at l; omega
      | cons k s =>
        rw [a] at n; simp only [List.nodup_cons,List.mem_cons,not_or] at n
        exact ⟨i,j,k,n.1.1,n.1.2.1,n.2.1.1,(mem_sel G T _).mp (by simp [a]),
          (mem_sel G T _).mp (by simp [a]),(mem_sel G T _).mp (by simp [a])⟩

omit [DecidableEq V] in
theorem incidence (G : Graph V) (T U : V → Prop) (R : V → V → Prop) (m k : Nat)
    (give : ∀ x, T x → m≤count G (fun y => U y ∧ R x y))
    (take : ∀ y, U y → count G (fun x => T x ∧ R x y)≤k) :
    m*count G T ≤ k*count G U := by
  classical
  let F x := mark (fun y => T x ∧ U y ∧ R x y)
  have j : m*count G T ≤ mass G (fun x => mass G (F x)) := by
    unfold count mass; rw [← total_scale_left]
    apply total_le_total; intro x _
    by_cases p : T x
    · simpa [count,F,mark,p,mass] using give x p
    simp [mark,p]
  rw [swap_sum] at j
  apply Nat.le_trans j
  unfold count mass; rw [← total_scale_left]
  apply total_le_total; intro y _
  by_cases q : U y
  · have eq : (fun i => F i y) = mark (fun x => T x ∧ R x y) := by
      funext i; simp [F,mark,q]
    rw [eq]; simp [mark,q]; exact take y q
  simp [F,mark,q,total_const]

omit [DecidableEq V] in
theorem injection (G : Graph V) (T U : V → Prop) (R : V → V → Prop)
    (give : ∀ x, T x → ∃ y, U y ∧ R x y)
    (take : ∀ y, U y → ∀ x z, T x → T z → R x y → R z y → x=z) :
    count G T ≤ count G U := by
  have l := incidence G T U R 1 1 (fun x h => (positive _ _).mpr (give x h))
    (fun y u => tiny G (fun x z a b => take y u x z a.1 b.1 a.2 b.2))
  simpa using l

def raw (L : Levels G r) (B : Board V) (u : V) := if L.d u=2 then B u/2 else 0
def freeGate (G : Graph V) (r : V) (B : Board V) (v : V) := G.adj v r ∧ B v=0
def mid (L : Levels G r) (B : Board V) (v : V) := L.d v=2 ∧ B v%2=0
def evenDeep (L : Levels G r) (B : Board V) (v : V) := L.d v=3 ∧ B v%2=0 ∧ 2≤B v
def spare (L : Levels G r) (B : Board V) (Q : V → Board V) (y : V) :=
  B y=0 ∧ ((L.d y=2 ∧ load G Q y=0) ∨ L.d y=3)
def pureGroup (G : Graph V) (B : Board V) (Q : V → Board V) (u : V) :=
  load G Q u=3 ∧ ∀ x, 0<Q u x → B x%2=1
def mixed (G : Graph V) (B : Board V) (Q : V → Board V) (u : V) :=
  load G Q u=3 ∧ ¬pureGroup G B Q u

theorem Quiet.sum (h : Quiet L B) (a : Assignment L B Q) :
    P G B = mass G (raw L B) + mass G (load G Q) := by
  rw [a.total]; unfold P pairSum mass; rw [← total_add]
  apply total_congr; intro i _
  by_cases w : 2≤B i
  · have := h.depth w; have := L.bound i
    unfold raw pay; split <;> split <;> omega
  unfold raw pay; split <;> split <;> omega

theorem Quiet.resources (h : Quiet L B) :
    count G (freeGate G r B) + count G (mid L B) + count G (evenDeep L B) + 1 ≤ M G B := by
  classical
  rw [show 1 = mass G (single r 1) from (mass_single _ _ _).symm]
  unfold count M mass
  simp only [← total_add]
  apply total_le_total; intro i _
  by_cases e : i=r
  · subst i; simp [freeGate,mid,evenDeep,mark,ev,single,G.irrefl,L.zero,h.root]
  by_cases z : G.adj i r
  · have := h.lip i r z; have := L.zero
    simp [mark,ev,freeGate,mid,evenDeep,single,e,z,show L.d i≠2 by omega,show L.d i≠3 by omega]
    split <;> (try split) <;> omega
  simp [mark,ev,freeGate,mid,evenDeep,single,e,z]
  by_cases a : L.d i=2 <;> by_cases b : L.d i=3 <;> by_cases c : B i%2=0 <;> simp [a,b,c] <;> (try split) <;> omega

theorem Quiet.hot (h : Quiet L B) (a : Assignment L B Q) : ∃ u, 2≤load G Q u := by
  classical
  apply Classical.byContradiction; intro no
  let T v := L.d v=2 ∧ 2≤B v
  have m : mass G (load G Q) ≤ count G (mid L B) := by
    apply mass_mono; intro v
    by_cases j : 0<load G Q v
    · obtain ⟨x,k⟩ := pos (G:=G) (A:=Q v) j
      have l := h.still x v (by have := a.one v x; omega) (a.legal v x k).2.2
      have r : load G Q v≤1 := Nat.le_of_not_gt (fun i => no ⟨_,i⟩)
      simpa [mark,mid,a.site j,l] using r
    omega
  have z : mass G (raw L B) ≤ count G T := by
    apply mass_mono; intro v
    by_cases j : L.d v=2
    · obtain ⟨g,e,_,f⟩ := exit j
      have := h.outer e f
      simp [raw,mark,T,j]; split <;> omega
    simp [raw,j]
  have k := (thm_odd2pp_failure_structure_part4 _ h.con _ _ (Nat.le_refl _) _ h.fail).2
  have l : count G T≤count G (freeGate G r B) := by
    apply injection G _ _ G.adj
    · intro v j
      obtain ⟨g,e,_,f⟩ := exit j.1
      exact ⟨g,⟨f,k.1 v g e f j.2⟩,e⟩
    intro g t x y i j e f
    exact Classical.byContradiction (fun n => by have := k.2 x y g n e f t.1 i.2; have := j.2; omega)
  have := h.resources; have := h.sum a; have := h.many; omega
end Prepub.Zero
