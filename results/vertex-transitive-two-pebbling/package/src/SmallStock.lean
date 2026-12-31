import SmallGuard
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.SmallPrice
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v g : V}
  {B : Board V} {c : Connected G} {T U : V → Prop}

structure Stock (G : Graph V) (c : Connected G) (r : V) (B : Board V) : Prop where
  fail : IsOdd2PPFailure G r (piRooted G c r 1) B
  size : 2*piRooted G c r 1 ≤ mass G B+2
  odds : 4≤oddCount G B ∨ 2*piRooted G c r 1 ≤ mass G B+1

def helpers (B : Board V) (x i : V) := i≠x ∧ 1≤B i
def remote (G : Graph V) (B : Board V) (x i : V) := helpers B x i ∧ ¬ G.adj x i

theorem Stock.ban (h : Stock G c r B) {A : Board V} (s : leBoard A B)
    (l : mass G A+2 ≤ piRooted G c r 1) (w : Solves G A r) : False := by
  have := EccTwo.cheap_forbidden c h.fail.1 A s w
  have := h.size; omega

theorem Stock.zero (h : Stock G c r B) : B r=0 :=
  (thm_odd2pp_failure_structure_part3 G c r _ (Nat.le_refl _) B h.fail).1

theorem Stock.gate (h : Stock G c r B) (k : G.adj g r) : B g≤1 :=
  (thm_odd2pp_failure_structure_part3 G c r _ (Nat.le_refl _) B h.fail).2.2 g k

theorem Stock.helpers (_h : Stock G c r B) (o : 4≤oddCount G B) (x : V) : 3≤count G (SmallPrice.helpers B x) := by
  classical
  have m : oddCount G B ≤ count G (SmallPrice.helpers B x)+1 := by
    rw [show 1=mass G (single x 1) from (mass_single _ _ _).symm]
    unfold oddCount count mass; rw [filter_len_eq_total_prop,←total_add]
    apply total_le_total; intro i _
    by_cases t : i=x <;> by_cases p : 1≤B i <;> simp [mark,SmallPrice.helpers,single,t,p] <;>
      (try split) <;> omega
  omega

theorem Stock.edge (h : Stock G c r B) (d : distant G r x) (b : 4≤B x)
    (e : G.adj x u) (a : G.adj u g) (f : G.adj g r) : B g=0 := by
  apply Nat.eq_zero_of_le_zero; apply Nat.le_of_not_gt; intro p
  have k := via (send (parcel e 2) a (k:=1) (by decide)) f 1 1 (by decide)
  apply h.ban _ (by rw [mass_add,mass_single,mass_single]; have := high_price c d; omega) k
  have n : x≠g := fun t => d.1.2 (t ▸ f)
  intro i; by_cases j : i=x
  · subst i; simp [addBoard,single,n,b]
  by_cases t : i=g <;> simp [addBoard,single,j,t,Ne.symm n] <;> omega

theorem Stock.short (h : Stock G c r B) (d : distant G r x) (b : 4≤B x)
    (e : G.adj x u) (a : G.adj u v) (p : 1≤B v)
    (k : G.adj v g) (f : G.adj g r) : B g=0 := by
  apply Nat.eq_zero_of_le_zero; apply Nat.le_of_not_gt; intro m
  have w := via (via (send (parcel e 2) a (k:=1) (by decide)) k 1 1 (by decide)) f 1 1 (by decide)
  apply h.ban _ (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; have := high_price c d; omega) w
  have n : x≠g := fun t => d.1.2 (t ▸ f)
  have l : x≠v := fun t => d.2 ⟨_,t ▸ k,f⟩
  intro i; by_cases j : i=x
  · subst i; simp [addBoard,single,n,l,b]
  by_cases t : i=v
  · subst i; simp [addBoard,single,j,ne k,p]
  by_cases q : i=g <;> simp [addBoard,single,j,t,q,Ne.symm n,Ne.symm (ne k)] <;> omega

theorem Stock.remote_small (h : Stock G c r B) (d : distant G r x) (b : 4≤B x)
    (s : ∀ i, T i → remote G B x i) (few : count G T ≤ 2) :
    8+count G T ≤ piRooted G c r 1 := by
  classical
  let A := addBoard (single x 7) (mark T)
  have z : A r=0 := by
    have m : ¬T r := fun t => by have := (s _ t).1.2; have := h.zero; omega
    simp [A,addBoard,single,mark,Ne.symm d.1.1,m]
  have loss : ¬Solves G A r := by
    apply blocked z; intro g j
    have n : g≠x := fun t => d.1.2 (t ▸ j)
    have xx : ¬T x := fun t => (s _ t).1.1 rfl
    by_cases p : T g
    · have o := (s _ p).1.2
      let f := fun i => if i=x then round 1 else if G.adj x i then lin 2 else
        if T i then (if G.adj i g then round 4 else round 2) else lin 4
      apply guard_stack A d.1 j 8 f
      · intro u v au av e
        by_cases l : u=x
        · subst u; simp [f,e,Ne.symm (ne e),rate,round,lin]
        have hi : rate (f v)≤8 := by unfold f; split <;> (try split) <;> (try split) <;> (try split) <;> decide
        by_cases q : G.adj x u
        · have w (t : G.adj v g) : ¬T v := fun k => by
            have := h.short d b q e (s _ k).1.2 t j; omega
          by_cases t : G.adj v g
          · simp [f,l,q,w t]; split <;> (try split) <;> decide
          have m : (f u).w=2 := by simp [f,l,q,lin]
          rw [m]; simp [f,t]; split <;> (try split) <;> (try split) <;> decide
        by_cases tu : T u
        · have vu : v≠u := Ne.symm (ne e)
          have gu : g≠u := fun j' => au.2 (j' ▸ j)
          have gv : g≠v := fun j' => av.2 (j' ▸ j)
          have tv : ¬T v := by
            intro tv
            have := Zero.many_sites (T:=T) G [g,v,u] (by simp [gu,gv,vu]) (by
              intro i a; simp only [List.mem_cons,List.not_mem_nil,or_false] at a
              rcases a with rfl|rfl|rfl <;> assumption)
            simp at this; omega
          simp [f,l,q,tu,tv]; split <;> (try split) <;> (try split) <;> decide
        have m : (f u).w=4 := by simp [f,l,q,tu,lin]
        rw [m]; exact hi
      · intro i _ t
        have a : i≠x := fun k => d.2 ⟨_,k ▸ t,j⟩
        have q : ¬G.adj x i := fun e => by have := h.edge d b e t j; omega
        simp [f,a,q,t]; split <;> decide
      · intro y _ m
        by_cases w : T y
        · simp [A,addBoard,single,mark,m,w,f,(s _ w).2]; split <;> decide
        simp [A,addBoard,single,m,mark,w,energy]
      simp [A,addBoard,single,mark,n,p,f,xx,energy,round]
    let f := fun i => if i=x then round 1 else if G.adj x i then lin 2 else round 2
    apply guard_stack A d.1 j 4 f
    · intro u v au av e
      by_cases l : u=x
      · subst u; simp [f,e,Ne.symm (ne e),rate,round,lin]
      have k : (f u).w=2 := by simp [f,l]; split <;> rfl
      rw [k]; unfold f; split <;> (try split) <;> decide
    · intro i _ t
      have a : i≠x := fun k => d.2 ⟨_,k ▸ t,j⟩
      simp [f,a]; split <;> decide
    · intro y _ m
      by_cases w : T y
      · simp [A,addBoard,single,mark,m,w,f,(s _ w).2,round,energy]
      simp [A,addBoard,single,m,mark,w,energy]
    simp [A,addBoard,single,mark,n,p,f,xx,energy,round]
  have := piRooted_gt_of_fail G c r 1 loss
  unfold A at this; rw [mass_add,mass_single] at this; change 8+mass G (mark T) ≤ _; omega
end Prepub.SmallPrice
