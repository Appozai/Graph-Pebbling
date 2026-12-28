import TenPrism
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism Prepub.Ten
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.Last
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B C : Board V} {x y z u v w g : V} {c : Connected G}

def high (L : Levels G r) (B : Board V) (i : V) := L.d i=3 ∧ 4≤B i
def maxed (L : Levels G r) (B : Board V) (i : V) := L.d i=3 ∧ B i=7
def close (G : Graph V) (i g : V) := ∃ u, G.adj i u ∧ G.adj u g
def Lip (L : Levels G r) := ∀ i j, G.adj i j → L.d i≤L.d j+1

omit [DecidableEq V] in
theorem far3 (l : Lip L) (d : L.d x=3) : SmallPrice.distant G r x := by
  have := L.zero
  refine ⟨⟨fun e => by subst x; omega,fun a => by have := l _ _ a; omega⟩,?_⟩
  rintro ⟨g,e,k⟩; have := l _ _ e; have := l _ _ k; omega

theorem disjoint (_l : Lip L) (h : Blocked L B) (a : high L B x) (b : high L B y)
    (e : G.adj g r) (i : close G x g) (j : close G y g) : x=y := by
  apply Classical.byContradiction; intro n
  obtain ⟨u,t,f⟩ := i; obtain ⟨v,s,k⟩ := j
  have q := send (meet (send (parcel t 2) f (k:=1) (by decide))
    (send (parcel s 2) k (k:=1) (by decide))) e (k:=1) (by decide)
  apply h _ _ (by rw [price_add,price_single,price_single]; simp [cost3,a.1,b.1]) q
  intro z; by_cases w : z=x
  · subst z; simp [addBoard,single,n,a.2]
  by_cases m : z=y
  · subst z; simp [addBoard,single,w,b.2]
  simp [addBoard,single,m,w]

noncomputable def frozen (G : Graph V) (r g : V) (i : V) : Nat := by
  classical
  exact if i=g then 8 else if Away G r i then
    (if G.adj i g then 4 else if close G i g then 2 else 1) else 0

theorem slope (e : G.adj g r) (a : Away G r x) (b : G.adj x y) :
    frozen G r g y≤2*frozen G r g x := by
  classical
  have n : x≠g := fun t => a.2 (t ▸ e)
  by_cases q : y=g
  · subst y; simp [frozen,n,a,b]
  by_cases s : G.adj y g
  · have c : close G x g := ⟨_,b,s⟩
    simp [frozen,q,n,a,s,c]; split <;> (try split) <;> omega
  simp [frozen,q,n,a,s]; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem low (l : Lip L) (d : L.d x=3) (e : G.adj g r) :
    frozen G r g x ≤ 2 ∧ (¬close G x g → frozen G r g x=1) := by
  classical
  have m := far3 l d
  have n : x≠g := fun t => m.1.2 (t ▸ e)
  have a : ¬G.adj x g := fun h => m.2 ⟨_,h,e⟩
  simp [frozen,m.1,n,a]; split <;> simp_all

theorem small (c : Connected G) (A : Board V) (z : A r=0)
    (p : ∀ g, G.adj g r → mass G (fun i => frozen G r g i * A i)<16) :
    mass G A < piRooted G c r 1 := by
  classical
  apply piRooted_gt_of_fail G c r 1; apply blocked z; intro g e
  refine ⟨fun v => lin (frozen G r g v),?_,fun x y a b => slope e a b⟩
  change mass G (fun i => frozen G r g i*A i)<2*frozen G r g g
  simpa [show frozen G r g g=8 by simp [frozen]] using p g e

omit [DecidableEq V] in
theorem load_add (G : Graph V) (f A B : Board V) :
    mass G (fun i => f i * addBoard A B i) =
    mass G (fun i => f i*A i)+mass G (fun i => f i*B i) := by
  simp [addBoard,mass,Nat.mul_add,total_add]

theorem load_one (G : Graph V) (f : Board V) (x : V) (k : Nat) :
    mass G (fun i => f i * single x k i) = f x*k := by
  have e : (fun i => f i * single x k i) = single x (f x*k) := by
    funext i; by_cases d : i=x <;> simp [single,d]
  rw [e,mass_single]

theorem few (l : Lip L) (h : Blocked L B) (c : Connected G) (lo : 10≤piRooted G c r 1) (p : piRooted G c r 1≤11) :
    9+count G (high L B) ≤ piRooted G c r 1 := by
  classical
  by_cases q : piRooted G c r 1≤10
  · suffices count G (high L B)≤1 by omega
    apply Zero.tiny G; intro x y a b; apply Classical.byContradiction; intro n
    have t := small (r:=r) c (addBoard (single x 5) (single y 5))
      (by simp [addBoard,single,Ne.symm (far3 l a.1).1.1,Ne.symm (far3 l b.1).1.1]) (by
        intro g e; rw [load_add,load_one,load_one]
        have i := low l a.1 e; have k := low l b.1 e
        by_cases m : close G x g
        · have := k.2 (fun t => n (disjoint l h a b e m t)); omega
        have := i.2 m; omega)
    rw [mass_add,mass_single,mass_single] at t; omega
  suffices count G (high L B)≤2 by omega
  apply Nat.le_of_not_gt; intro k
  obtain ⟨x,y,z,n,t,m,a,b,d⟩ := Zero.three G k
  have v := small (r:=r) c (addBoard (addBoard (single x 4) (single y 4)) (single z 3))
    (by simp [addBoard,single,Ne.symm (far3 l a.1).1.1,Ne.symm (far3 l b.1).1.1,
      Ne.symm (far3 l d.1).1.1]) (by
      intro g e; rw [load_add,load_add,load_one,load_one,load_one]
      have i := low l a.1 e; have j := low l b.1 e; have k := low l d.1 e
      by_cases m' : close G x g
      · have := j.2 (fun t => n (disjoint l h a b e m' t))
        have := k.2 (fun p => t (disjoint l h a d e m' p)); omega
      have := i.2 m'
      by_cases o : close G y g
      · have := k.2 (fun r => m (disjoint l h b d e o r)); omega
      have := j.2 o; omega)
  rw [mass_add,mass_add,mass_single,mass_single,mass_single] at v; omega
end Prepub.Last
