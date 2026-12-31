import BridgeRoute
import SevenOneFill
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross
variable {m a k n : Nat} {A C : V → Prop}

variable {Z : V → Prop} {P : V → Board V} {s : V → V} {E T : Board V}

-- Two virtual pebbles can reach the same point with their partners
-- supplied simultaneously. The terminal vertex has no charge.
def Meet (G : Graph V) (B : Board V) (x y : V) : Prop :=
  ∃ v P Q, Partners G x v P ∧ Partners G y v Q ∧ CoversDist G B (addBoard P Q)

def Apart (G : Graph V) (B : Board V) (Z : V → Prop) : Prop :=
  ∀ x y, Z x → Z y → x ≠ y → ¬ Meet G B x y

def reserved (G : Graph V) (P : V → Board V) : Board V :=
  fun v => total G.verts (fun i => P i v)

noncomputable def marks (G : Graph V) (Z : V → Prop) (s : V → V) : Board V :=
  fun v => sites G (fun i => Z i ∧ s i = v)

def updateAt {X : Type} (f : V → X) (x : V) (z : X) := fun i => if i=x then z else f i

theorem reserved_inc (P : V → Board V) (x u : V) :
    reserved G (updateAt P x (addBoard (P x) (single u 1))) =
    addBoard (reserved G P) (single u 1) := by
  funext v
  unfold reserved addBoard
  conv => rhs; arg 2; rw [← total_ite_eq G.nodup (G.complete x) (single u 1 v)]
  rw [← total_add]
  apply total_congr
  intro i _
  by_cases e : i=x <;> simp [updateAt,e]

theorem marks_move (hx : Z x) (atU : s x = u) (v : V) (a : V) :
    marks G Z (updateAt s x v) a + single u 1 a = marks G Z s a + single v 1 a := by
  classical
  unfold marks sites
  have j (z : V) : single z 1 a = total G.verts (fun i => if i=x then single z 1 a else 0) :=
    (total_ite_eq G.nodup (G.complete x) _).symm
  rw [j u,j v,← total_add,← total_add]
  apply total_congr
  intro i _
  by_cases e : i=x
  · subst i
    by_cases au : a=u <;> by_cases av : a=v <;> simp_all [updateAt,single,eq_comm]
  simp [updateAt,e]

theorem marks_le (h : Apart G B Z) (q : Reach G B (addBoard T (reserved G P)))
    (path : ∀ i, Z i → Partners G i (s i) (P i)) (u : V) : marks G Z s u ≤ 1 := by
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨x,hx,xt⟩ := sites_some (G:=G) (p:=fun i => Z i ∧ s i=u) (by
    change 1 < sites G (fun i => Z i ∧ s i=u) at big; omega)
  obtain ⟨y,⟨hy,yt⟩,ne⟩ := sites_two (G:=G) (p:=fun i => Z i ∧ s i=u) big x
  apply h y x hy hx ne
  refine ⟨u,P y,P x,yt ▸ path y hy,xt ▸ path x hx,_,q,?_⟩
  exact fun v => Nat.le_trans (Seven.pay_two (G:=G) (k:=fun i => P i v) ne) (Nat.le_add_left _ _)

theorem joint_trace (h : Apart G B Z) (play : Reach G (topUp B Z) E) :
    ∃ T P s, E = addBoard T (marks G Z s) ∧ Reach G B (addBoard T (reserved G P)) ∧
      ∀ i, Z i → Partners G i (s i) (P i) := by
  classical
  induction play with
  | refl =>
    refine ⟨B,fun _ _ => 0,id,?_,?_,fun i _ => .nil⟩
    · funext a
      have t : (fun i => Z i ∧ id i = a) = (fun i => Z a ∧ i=a) := by
        funext i; apply propext; simp only [id_eq]; constructor <;> rintro ⟨z,rfl⟩ <;> exact ⟨z,rfl⟩
      unfold topUp addBoard marks
      rw [t]
      by_cases pos : Z a
      · simp [pos,sites_eq]
      have z : sites G (fun i => Z a ∧ i=a) = 0 :=
        total_zero_of_all_zero fun _ _ => ite_eq_right fun w => pos w.1
      rw [z,ite_eq_right pos,Nat.add_zero]
    have z : addBoard B (reserved G (fun _ _ => 0)) = B := by
      funext a
      have : total G.verts (fun _ => 0) = 0 := total_zero_of_all_zero fun _ _ => rfl
      simp [reserved,addBoard,this]
    rw [z]; exact .refl _
  | @tail U E _ step ih =>
    obtain ⟨T,P,s,eq,q,p⟩ := ih
    subst U
    obtain ⟨u,v,uv,hi,hu,hv,other⟩ := step
    unfold addBoard at hi hu hv
    by_cases m : 1 ≤ marks G Z s u
    · obtain ⟨x,hx,sx⟩ := sites_some (G:=G) (p:=fun i => Z i ∧ s i=u) m
      have := marks_le h q p u
      let T' := leftOver T (single u 1)
      have less : leBoard (single u 1) T := by
        intro a; by_cases e : a=u
        · subst a; simp [single]; omega
        simp [single,e]
      have cut : addBoard (single u 1) T' = T := split_eq less
      refine ⟨T',updateAt P x (addBoard (P x) (single u 1)),updateAt s x v,?_,?_,?_⟩
      · funext a
        have j := marks_move (G:=G) hx sx v a
        have k := congrFun cut a
        unfold addBoard at k ⊢
        have ne := diff uv
        by_cases au : a=u
        · subst a; simp [single,ne] at j k; omega
        by_cases av : a=v
        · subst a; simp [single,Ne.symm ne] at j k; omega
        rw [other a au av]
        simp [single,au,av] at j k; unfold addBoard; omega
      · rw [reserved_inc]
        rwa [show addBoard T' (addBoard (reserved G P) (single u 1)) =
            addBoard T (reserved G P) by
              funext a; have t := congrFun cut a; unfold addBoard at t ⊢; omega]
      intro i zi
      by_cases e : i=x
      · subst i; simp only [updateAt,ite_true]
        exact (show Partners G x u (P x) by rw [← sx]; exact p x hx).snoc uv
      simpa [updateAt,e] using p i zi
    obtain ⟨R,move,ru,rv,ro⟩ := EccTwo.push uv (by omega : 2 ≤ T u)
    refine ⟨R,P,s,?_,.tail q (step_add_right G _ move),p⟩
    funext a
    by_cases au : a=u
    · subst a; unfold addBoard; omega
    by_cases av : a=v
    · subst a; unfold addBoard; omega
    rw [other a au av]
    simp only [addBoard,ro a au av]

end TenBridge
#print axioms TenBridge.marks_le
#print axioms TenBridge.joint_trace
