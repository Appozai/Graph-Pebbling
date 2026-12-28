import SevenHubFamily

/-! # Pairs that reach a door directly
    `Served x d`: a pair site `x` is on or next to a solid site that is next to the empty root neighbour `d`.
    * `two_servers`: two pairs served by the same door make a hub, and a door serves at most two pairs.
    * `served_le`: in a loss of mass at least `2p` with the induction hypothesis there are at most as many served pairs as
      empty sites other than the root, plus the number of poor hubs. A hub is poor if it touches at most one empty site
      away from the root.
    Any graph of the induction class, any number of pairs, any `p`, any other sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- The pair on `x` reaches the empty root neighbour `d` over the solid site `z`. -/
structure Served (G : Graph V) (r : V) (A B : Board V) (z x d : V) : Prop where
  dr : G.adj d r
  cd : Clear A B r d
  zd : G.adj z d
  xz : x = z ∨ G.adj x z
  sz : Solid A B r z
  sx : Solid A B r x
  bx : 3 ≤ B x

namespace Served
variable {A B : Board V} {z z' x x' d d' : V}

theorem hub (h : Served G r A B z x d) (h' : Served G r A B z x' d) (ne : x ≠ x') : Hub G r A B z x x' d :=
  ⟨h.dr,h.cd.2.1,h.cd.2.2,h.zd,h.xz,h'.xz,ne,h.sz,h.sx,h'.sx,h.bx,h'.bx⟩

theorem zone (h : Served G r A B z x d) : Zone G r A B z x := ⟨h.sx,h.xz.imp id fun a => .edge (G.symm a)⟩

/-- Two pairs served by the same door use the same site next to it. -/
theorem same {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (h : Served G r A B z x d) (h' : Served G r A B z' x' d) (ne : x ≠ x') : z = z' := by
  by_cases k : Zone G r A B z z'
  · have zx := h.zone
    have b : Of G (Solid A B r) x z := ⟨h.sz,zx.2.symm⟩
    have b' : Of G (Solid A B r) x z' := ⟨h'.sz,zx.2.symm.trans h.sz k.2⟩
    exact one_neighbour hd hk below big bad h.dr h.cd.2.1 h.cd.2.2 h.sx h.bx b b' h.zd h'.zd
  · -- different zones: the two pebbles meet on the door
    exfalso
    apply bad
    have apart := zones_apart (G:=G) h.sz h'.sz k
    have wn := h.cd.1
    have c1 := h.sz; have c2 := h.sx; have c3 := h'.sz; have c4 := h'.sx
    have n1 : z ≠ d := adj_ne h.zd
    have n2 : z' ≠ d := adj_ne h'.zd
    have z1 : Zone G r A B z z := ⟨h.sz,.refl z⟩
    have z2 : Zone G r A B z' z' := ⟨h'.sz,.refl z'⟩
    have a1 := apart z z1; have a2 := apart x h.zone
    have z3 := h'.zone
    have b1 := h.bx; have b2 := h'.bx
    have dd := h.cd
    refine lanes_any (L0:=hopTo x z ++ (hopTo x' z' ++ [(z,d,fun _ => False),(z',d,fun _ => False),
        (d,r,fun _ => False)])) (L1:=[])
      (.hopTo h.xz c2.1 <| .hopTo h'.xz c4.1 <| .move h.zd c1.1 <| .move h'.zd c3.1 <| .move h.dr wn .nil) .nil
      (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
    simp only [uses_hopTo,gots_hopTo]
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    unfold Solid Clear at *
    grind
end Served

/-- An injection does not raise the number of sites. -/
theorem sites_inj {P Q : V → Prop} (f : V → V) (to : ∀ v, P v → Q (f v)) (inj : ∀ a b, P a → P b → f a = f b → a = b) :
    sites G P ≤ sites G Q := by
  classical
  rw [← times_sum (G:=G) P f]
  unfold sites
  refine total_le_total fun v _ => ?_
  by_cases h : Q v
  · rw [if_pos h]; exact times_le fun i j hi hj a b => inj i j hi hj (a.symm.trans b)
  · rw [if_neg h,times_zero fun j hj e => h (by rw [e]; exact to j hj)]; exact Nat.zero_le _

theorem times_two {J : V → Prop} {g : V → V} {v a b : V} (two : ∀ i, J i → v = g i → i = a ∨ i = b) :
    times G J g v ≤ 2 := by
  classical
  have : times G J g v ≤ total G.verts (fun i => (if i = a then 1 else 0) + if i = b then 1 else 0) := by
    unfold times
    refine total_le_total fun i _ => ?_
    by_cases q : J i ∧ v = g i
    · rw [if_pos q]; rcases two i q.1 q.2 with e | e <;> simp [e]
    · rw [if_neg q]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at this
  exact this

/-- A hub that touches at most one empty site away from the root. -/
def Poor (G : Graph V) (r : V) (A B : Board V) (z : V) : Prop :=
  (∃ x x' w, Hub G r A B z x x' w) ∧ sites G (Reached G r A B fun i => i = z) ≤ 1

/-- The pair on `x` reaches some empty root neighbour directly. -/
def Direct (G : Graph V) (r : V) (A B : Board V) (x : V) : Prop := ∃ z d, Served G r A B z x d

/-- **Direct pairs against empty sites.** -/
theorem served_le {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    sites G (Direct G r A B) ≤ sites G (Clear A B r) + sites G (Poor G r A B) := by
  classical
  have ex : ∀ x, ∃ t : V × V, Direct G r A B x → Served G r A B t.1 x t.2 := fun x => by
    by_cases h : Direct G r A B x
    · obtain ⟨z,d,q⟩ := h; exact ⟨(z,d),fun _ => q⟩
    · exact ⟨(x,x),fun q => absurd q h⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice ex
  let Q := Direct G r A B
  let near : V → Prop := fun d => Clear A B r d ∧ G.adj d r
  let far : V → Prop := fun d => Clear A B r d ∧ ¬ G.adj d r
  -- doors with two pairs
  let D : V → Prop := fun d => ∃ x x', Q x ∧ Q x' ∧ x ≠ x' ∧ (f x).2 = d ∧ (f x').2 = d
  have hubD : ∀ d, D d → ∃ z x x', Q x ∧ Q x' ∧ (f x).2 = d ∧ (f x').2 = d ∧ Hub G r A B z x x' d := by
    rintro d ⟨x,x',qx,qx',ne,e,e'⟩
    have h := hf x qx; have h' := hf x' qx'
    rw [e] at h; rw [e'] at h'
    have s := h.same hd hk below big bad h' ne
    rw [← s] at h'
    exact ⟨_,x,x',qx,qx',e,e',h.hub h' ne⟩
  -- a door serves at most two pairs
  have count : sites G Q ≤ sites G near + sites G D := by
    rw [← times_sum (G:=G) Q fun x => (f x).2]
    have : total G.verts (times G Q fun x => (f x).2) ≤
        total G.verts (fun d => (if near d then 1 else 0) + if D d then 1 else 0) := by
      refine total_le_total fun d _ => ?_
      by_cases n : near d
      · rw [if_pos n]
        by_cases t : D d
        · rw [if_pos t]
          obtain ⟨z,x,x',qx,qx',e,e',h⟩ := hubD d t
          refine times_two (a:=x) (b:=x') fun i qi ei => ?_
          apply Classical.byContradiction; intro no
          have hi := hf i qi
          have hx := hf x qx
          rw [← ei] at hi; rw [e] at hx
          have ix : i ≠ x := fun q => no (.inl q)
          have ix' : i ≠ x' := fun q => no (.inr q)
          have s := hi.same hd hk below big bad ⟨h.wr,⟨adj_ne h.wr,h.aw,h.bw⟩,h.zw,h.xz,h.sz,h.sx,h.bx⟩ ix
          have zi := hi.zone
          rw [s] at zi
          have := (h.exact bad zi).2
          rw [if_neg no] at this
          have := hi.bx
          omega
        · rw [if_neg t]
          exact times_le fun i j qi qj ei ej => Classical.byContradiction fun ne => t ⟨i,j,qi,qj,ne,ei.symm,ej.symm⟩
      · have : times G Q (fun x => (f x).2) d = 0 := times_zero fun i qi e => n (by
          have h := hf i qi; rw [e]; exact ⟨h.cd,h.dr⟩)
        rw [this]; exact Nat.zero_le _
    rw [total_add] at this
    have e1 : total G.verts (fun d => if near d then 1 else 0) = sites G near := by
      unfold sites; exact total_congr fun v _ => by by_cases h : near v <;> simp [h]
    have e2 : total G.verts (fun d => if D d then 1 else 0) = sites G D := by
      unfold sites; exact total_congr fun v _ => by by_cases h : D v <;> simp [h]
    omega
  -- one hub site for every such door
  have ex' : ∀ d, ∃ z, D d → ∃ x x', Hub G r A B z x x' d := fun d => by
    by_cases t : D d
    · obtain ⟨z,x,x',_,_,_,_,h⟩ := hubD d t; exact ⟨z,fun _ => ⟨x,x',h⟩⟩
    · exact ⟨d,fun q => absurd q t⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ex'
  let J : V → Prop := fun z => (∃ d, D d ∧ z = g d) ∧ ¬ Poor G r A B z
  have uniq : ∀ {z x x' d t y y' e}, Hub G r A B z x x' d → Hub G r A B t y y' e → Zone G r A B z t → d = e :=
    fun {z x x' d t y y' e} h k zt => (h.only_door hd hk below big bad k.wr ⟨adj_ne k.wr,k.aw,k.bw⟩ ⟨t,zt,k.zw⟩).symm
  have size : sites G D ≤ sites G J + sites G (Poor G r A B) := by
    refine Nat.le_trans (sites_inj (G:=G) (Q:=fun z => J z ∨ Poor G r A B z) g (fun d t => ?_) fun a b ta tb e => ?_)
      (sites_or _ _)
    · by_cases p : Poor G r A B (g d)
      · exact .inr p
      · exact .inl ⟨⟨d,t,rfl⟩,p⟩
    · obtain ⟨x,x',h⟩ := hg a ta
      obtain ⟨y,y',k⟩ := hg b tb
      exact uniq h k (by rw [← e]; exact h.zone_z)
  have split : sites G near + sites G far ≤ sites G (Clear A B r) := by
    unfold sites
    rw [← total_add]
    refine total_le_total fun v _ => ?_
    by_cases a : Clear A B r v <;> by_cases b : G.adj v r <;> simp [near,far,a,b]
  by_cases some : ∃ z, J z
  · have more := hubs_touch_more hd hk below big bad (sites G J) J rfl some
      (fun z ⟨⟨d,t,e⟩,_⟩ => by obtain ⟨x,x',h⟩ := hg d t; exact ⟨x,x',d,by rw [e]; exact h⟩)
      (fun i j ⟨⟨d,t,e⟩,_⟩ ⟨⟨d',t',e'⟩,_⟩ ne zij => by
        obtain ⟨x,x',h⟩ := hg d t
        obtain ⟨y,y',k⟩ := hg d' t'
        rw [← e] at h; rw [← e'] at k
        exact ne (by rw [e,e',uniq h k zij]))
      (fun z ⟨⟨d,t,e⟩,np⟩ => by
        obtain ⟨x,x',h⟩ := hg d t
        rw [← e] at h
        apply Classical.byContradiction; intro few
        exact np ⟨⟨x,x',d,h⟩,by omega⟩)
    have := sites_mono (G:=G) (p:=Reached G r A B J) (q:=far) fun y h => ⟨h.1,h.2.1⟩
    show sites G Q ≤ _
    omega
  · have z : sites G J = 0 := by
      apply Nat.eq_zero_of_not_pos; intro q
      exact some (sites_some (G:=G) q)
    show sites G Q ≤ _
    omega
end Seven
#print axioms Seven.Served.same
#print axioms Seven.served_le
