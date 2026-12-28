import SmallStock
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.SmallPrice
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v g : V}
  {B : Board V} {c : Connected G} {T U : V → Prop}

theorem Stock.remotes (h : Stock G c r B) (d : distant G r x) (b : 4≤B x)
    (p : piRooted G c r 1≤9) : 8+count G (remote G B x) ≤ piRooted G c r 1 := by
  classical
  apply h.remote_small d b (fun _ t => t)
  apply Nat.le_of_not_gt; intro k
  obtain ⟨i,j,n,a,w⟩ := two_sel G (remote G B x) (by omega)
  let T y := y=i ∨ y=j
  have z : count G T = 2 := by
    have e : mark T = addBoard (single i 1) (single j 1) := by
      funext y; by_cases l : y=i
      · subst y; simp [mark,single,addBoard,T,n]
      simp [mark,single,addBoard,T,l]
    unfold count; rw [e,mass_add,mass_single,mass_single]
  have := h.remote_small (T:=T) d b (by
    intro y t; rcases t with rfl|rfl <;> assumption) (by omega)
  omega

theorem Stock.unique (h : Stock G c r B) (d : distant G r x) (b : 4≤B x)
    (a : G.adj x u) (k : G.adj u g) (i : 1≤B u)
    (q : G.adj x v) (l : G.adj v g) (j : 1≤B v) (e : G.adj g r) : u=v := by
  apply Classical.byContradiction; intro n
  have w := send (meet (via (parcel a 1) k 1 1 (by decide)) (via (parcel q 1) l 1 1 (by decide))) e (k:=1) (by decide)
  apply h.ban _ (by simp only [mass_add,mass_single]; have := high_price c d; omega) w
  intro y
  by_cases t : y=x
  · subst y; simp [addBoard,single,ne a,ne q,b]
  by_cases m : y=u
  · subst y; simp [addBoard,single,t,n,i]
  by_cases r : y=v
  · subst y; simp [addBoard,single,t,m,j]
  simp [addBoard,single,t,m,r]

theorem Stock.eight (h : Stock G c r B) (d : distant G r x)
    (o : 4≤oddCount G B) (p : piRooted G c r 1≤8) : B x≤3 := by
  classical
  apply Nat.le_of_not_gt; intro b
  have j := h.remotes d b (by omega)
  let T := SmallPrice.helpers B x
  have neighbor (i) (t : T i) : G.adj x i := by
    apply Classical.byContradiction; intro no
    have := (positive G (remote G B x)).mpr ⟨i,t,no⟩; omega
  let A := addBoard (single x 5) (mark T)
  have z : A r=0 := by
    have m : ¬T r := fun t => d.1.2 (neighbor _ t)
    simp [A,addBoard,single,mark,Ne.symm d.1.1,m]
  have loss : ¬Solves G A r := by
    apply blocked z; intro g e
    let U i := T i ∧ G.adj i g
    have sm : count G U ≤ 1 :=
      Zero.tiny G (fun u v i j => h.unique d b (neighbor _ i.1) i.2 i.1.2
        (neighbor _ j.1) j.2 j.1.2 e)
    let f := fun i => if G.adj i g then lin 2 else round 1
    let w := atGate G r g 4 f
    refine ⟨w,?_,gate_rule e 4 f ?_ ?_⟩
    · have l : leBoard (fun i => energy (w i) (A i)) (addBoard (single x 4) (Zero.twice (mark U))) := by
        intro i
        by_cases s : i=g
        · subst i
          have n : g≠x := fun t => d.1.2 (t ▸ e)
          have q : ¬T g := fun t => d.2 ⟨_,neighbor _ t,e⟩
          simp [w,A,atGate,single,addBoard,mark,q,n,energy,lin]
        by_cases t : i=x
        · subst i
          have n : ¬G.adj x g := fun t => d.2 ⟨_,t,e⟩
          have q : ¬T x := fun t => t.1 rfl
          simp [w,A,atGate,single,addBoard,mark,q,s,energy,round,d.1,f,n]
        by_cases a : Away G r i
        · by_cases v : G.adj i g <;> by_cases l : T i <;>
            simp [w,A,atGate,single,addBoard,mark,s,t,a,v,l,U,f,energy,round,lin,Zero.twice]
        simp [w,A,atGate,s,a,lin,energy]
      have t := mass_mono G l; rw [mass_add,mass_single,Zero.double_m] at t
      change totalE G w A ≤ 4+2*count G U at t
      have v : (w g).w=4 := by simp [w,atGate,lin]
      rw [v]; omega
    · intro u v _ _ _; unfold f; split <;> split <;> decide
    intro u _ a; simp [f,a,lin]
  have := piRooted_gt_of_fail G c r 1 loss
  unfold A at this; rw [mass_add,mass_single] at this
  have t : 3 ≤ mass G (mark T) := h.helpers o x; omega

theorem Stock.nine (h : Stock G c r B) (d : distant G r x)
    (o : 4≤oddCount G B) (p : piRooted G c r 1=9) : B x≤5 := by
  classical
  apply Nat.le_of_not_gt; intro b
  have j := h.remotes d (by omega) (by omega)
  have q := deep_size c d
  have m : count G (SmallPrice.helpers B x)+1 ≤ count G (remote G B x)+count G (distant G r) := by
    rw [show 1=mass G (single x 1) from (mass_single _ _ _).symm]
    unfold count mass; rw [← total_add,← total_add]
    apply total_le_total; intro i _
    by_cases t : i=x
    · subst i; simp [mark,SmallPrice.helpers,single,d]
    by_cases s : SmallPrice.helpers B x i
    · by_cases e : G.adj x i
      · have a : distant G r i := by
          refine ⟨⟨fun z => d.1.2 (z ▸ e),fun k => d.2 ⟨_,e,k⟩⟩,?_⟩
          rintro ⟨g,k,l⟩
          have v := send (send (meet (parcel e 3) (show Delivers G (single i 1) i 1 from
            ⟨_,.refl _,by simp [single]⟩)) k (k:=2) (by decide)) l (k:=1) (by decide)
          apply h.ban _ (by rw [mass_add,mass_single,mass_single]; omega) v
          intro z; by_cases y : z=x
          · subst z; simp [addBoard,single,ne e]; omega
          by_cases o : z=i
          · subst z; simp [addBoard,single,t,s.2]
          simp [addBoard,single,o,y]
        simp [mark,single,t,s,a]
      simp [mark,single,t,s,show remote G B x i from ⟨s,e⟩]
    simp [mark,single,t,s]
  have := h.helpers o x; omega
end Prepub.SmallPrice
