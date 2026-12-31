import PeakBand
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenPeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross TenBridge
variable {m a k n : Nat} {A C : V → Prop}

variable {b i j l t s : V}


-- Outside the occupied three-step neighborhood of the donors, the last
-- intermediate site of every short route from a donor must be empty.
theorem barrier (p : Packed G B) (diam : ∀ v, Within G v)
    (out : ¬ Band F B 3 v) (pos : 1 ≤ B v) (d : Source F B j z) :
    ∃ t w, G.adj z t ∧ G.adj t w ∧ G.adj w v ∧ B w=0 ∧ w ≠ r := by
  obtain ⟨k,b,q⟩ := diam v z
  cases q with
  | refl => exact (out (.start 3 d)).elim
  | @step _ t _ _ e q =>
    have p1 : Band F B 1 t := .step (.start 0 d) e (p z d.2.2 _ e)
    cases q with
    | refl => exact (out (p1.mono (by decide))).elim
    | @step _ w _ _ f q =>
      cases q with
      | refl => exact (out ((Band.step p1 f pos).mono (by decide))).elim
      | step g q =>
        cases q with
        | step => omega
        | refl =>
          exact ⟨t,w,e,f,g,Nat.eq_zero_of_not_pos (fun l => out (.step (.step p1 f l) g pos)),
            fun eq => d.2.1.1.2.2 ⟨t,e,eq ▸ f⟩⟩

-- When the occupied distance is four or five, a hole on another
-- donor's short route cannot lie next to the root.
def Obstacle (G : Graph V) (r : V) (B : Board V) (z v : V) :=
  ∃ t w, G.adj z t ∧ G.adj t w ∧ G.adj w v ∧ B w=0 ∧ w≠r ∧ ¬ G.adj w r

theorem exposed (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ v, Within G v)
    (out : ¬ Band F B 3 v) (pos : 1 ≤ B v) (near : Band F B 5 v) :
    ∃ i, Hot F B i ∧ ∀ j z, Donor F B i j z → Obstacle G r B z v := by
  obtain ⟨i,W,a,l,m,hit,f⟩ := near.stock h p
  refine ⟨i,a,?_⟩
  intro j z d
  obtain ⟨t,w,e,g,u,bw,nw⟩ := barrier p diam out pos
    (show Source F B j z from ⟨d.hot,d.feed,d.large⟩)
  refine ⟨t,w,e,g,u,bw,nw,?_⟩
  intro wr
  have mid : Mid G r t := ⟨fun eq => d.feed.1.2.1 (eq ▸ e),
    fun tr => d.feed.1.2.2 ⟨t,e,tr⟩,w,g,wr⟩
  have wz : W z = 0 := Classical.byContradiction fun n => ((f z n).2 _ _ d).1 rfl
  have wt : W t = 0 := Classical.byContradiction fun n => ((f t n).2 _ _ d).2 e mid
  have ok : leBoard (addBoard W (TenCross.toll z t)) B := by
    intro k
    by_cases kz : k=z
    · subst k
      have := d.large
      simp [TenCross.toll,addBoard,single,diff e,wz]; omega
    by_cases kt : k=t
    · subst k
      simp [TenCross.toll,addBoard,single,kz,wt,p z d.large t e]
    simp [TenCross.toll,addBoard,single,kz,kt,l k]
  have := h _ ok (near_two wr (delivers_plus (i:=1) (j:=1) (move_one (k:=1) (G.symm u) hit) (relay e g)))
  rw [mass_add,TenCross.toll,mass_add,mass_single,mass_single] at this
  omega

theorem more_donors (h : AtGate.Expensive G r B) (p : Packed G B)
    (diam : ∀ v, Within G v) (sc : 2*G.order+1 ≤ mass G B + supportSize G B)
    (i : V) (F : TokenFrame G r) : ∃ j z, Donor F B i j z := by
  have enough : 2 ≤ sites G (Hot F B) := by have := AtGate.pressure (n:=0) h p diam sc F; omega
  obtain ⟨j,t,ne⟩ := sites_two enough i
  obtain ⟨z,f,b⟩ := (AtGate.info h p t).2.2.1
  exact ⟨j,z,t,ne,f,b⟩

theorem extend (h : AtGate.Expensive G r B) (p : Packed G B)
    (diam : ∀ v, Within G v) (sc : 2*G.order+1 ≤ mass G B + supportSize G B)
    (full : Full G r B) (s : Band F B 3 u) (e : G.adj u v) (pv : 1 ≤ B v) :
    Band F B 3 v := by
  apply Classical.byContradiction; intro out
  obtain ⟨i,_,t⟩ := exposed h p diam out pv ((Band.step s e pv).mono (by decide))
  obtain ⟨j,z,d⟩ := more_donors h p diam sc i F
  obtain ⟨_,w,_,_,_,zero,ne,far⟩ := t j z d
  have := full w ne far; omega

theorem missing_beyond (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (holes : zeroCount G B ≤ k)
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (p : Packed G B) (money : piRooted G c r 1 + 10 ≤ mass G B) :
    ∃ v, v ≠ r ∧ ¬ G.adj v r ∧ B v = 0 := by
  classical
  apply Classical.byContradiction; intro none
  have full : Full G r B := fun v ne far => Nat.le_of_not_lt fun s => none ⟨v,ne,far,by omega⟩
  have h : AtGate.Expensive G r B := fun W le win => by have := cheap_forbidden c bad W le win; omega
  have root := root_empty c sc bad
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have high : 2*G.order+1 ≤ mass G B + supportSize G B := by omega
  have diam := all_centers tr d
  obtain ⟨F⟩ := exists_frame d
  obtain ⟨i,x,f⟩ := more_donors h p diam high r F
  let S := G.verts.filter (fun v => decide (B v=0 ∧ v≠r))
  have sr : r ∉ S := by simp [S]
  have sx : x ∉ S := by have := f.large; simp [S]; omega
  have len : S.length < k := by
    have z : sites G (fun v => B v=0) = zeroCount G B := by
      unfold zeroCount sites
      rw [filter_len_eq_total_prop]
      apply total_congr; intro v _
      by_cases h : B v = 0 <;> simp [h]
    have l : S.length = sites G (fun v => B v=0 ∧ v≠r) := by
      unfold S sites
      rw [filter_len_eq_total_prop]
      apply total_congr; intro v _
      by_cases b : B v=0 ∧ v≠r <;> simp [b]
    have := sites_drop (G:=G) (p:=fun v => B v=0) (a:=r) root
    omega
  have path := conn.2 S len r x sr sx
  have run : ∀ u v, WalkAvoid G S u v → Band F B 3 v → u ≠ r ∧ Band F B 3 u := by
    intro u v q
    induction q with
    | @refl u hu =>
      intro t
      have pos : 1 ≤ B u := by
        cases t with
        | start _ a => have := a.2.2; omega
        | step _ _ a => exact a
      exact ⟨by intro e; subst u; omega,t⟩
    | @step a b _ ha ab _ ih =>
      intro t
      obtain ⟨_,b3⟩ := ih t
      have ne : a≠r := by
        intro eq; subst a
        obtain ⟨_,W,_,l,m,w,_⟩ := b3.stock h p
        have := h W l (near_two (G.symm ab) w); omega
      have pos : 1 ≤ B a := by
        apply Nat.le_of_not_lt; intro small
        exact ha (List.mem_filter.mpr ⟨G.complete a,decide_eq_true ⟨by omega,ne⟩⟩)
      exact ⟨ne,extend h p diam high full b3 (G.symm ab) pos⟩
  exact (run r x path (.start _ ⟨f.hot,f.feed,f.large⟩)).1 rfl

end TenPeak
#print axioms TenPeak.exposed
#print axioms TenPeak.missing_beyond
