import SevenFourLines
import SevenOneCentre

/-! # Six plain pairs around two centres
    `loan_of_plain`: any choice of two reserves (one next to each centre), an idle pair and three debts among six plain pairs
    is a `Loan`. `plain_two_holes`: a six-pair loss with two centres and plain pairs has at least three holes (`A = 0`, `B = 1`).
    `no_plain_empty`: so some site other than the root has `A = 1` and `B = 0`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `z` and `z'` can serve the two centres, one each. -/
def Pair2 (Se Sf : V → Prop) (z z' : V) : Prop := z ≠ z' ∧ ((Se z ∧ Sf z') ∨ (Se z' ∧ Sf z))

variable {P Se Sf N1 N2 : V → Prop}

theorem partner (six : sites G P = 6) (cover : ∀ v, P v → Se v ∨ Sf v) (pe : ∀ v, Se v → P v) (pf : ∀ v, Sf v → P v)
    (some : ∃ v, Se v) (some' : ∃ v, Sf v) {a : V} (ha : P a) : ∃ a', P a' ∧ Pair2 Se Sf a a' := by
  have other : ∃ v, P v ∧ v ≠ a := sites_two (G:=G) (by omega) a
  rcases cover a ha with s | s
  · by_cases h : ∃ v, Sf v ∧ v ≠ a
    · obtain ⟨v,hv,n⟩ := h; exact ⟨v,pf v hv,n.symm,.inl ⟨s,hv⟩⟩
    · obtain ⟨v,hv⟩ := some'
      have va : v = a := Classical.byContradiction fun n => h ⟨v,hv,n⟩
      obtain ⟨w,pw,n⟩ := other
      refine ⟨w,pw,n.symm,.inr ⟨(cover w pw).resolve_right fun q => h ⟨w,q,n⟩,va ▸ hv⟩⟩
  · by_cases h : ∃ v, Se v ∧ v ≠ a
    · obtain ⟨v,hv,n⟩ := h; exact ⟨v,pe v hv,n.symm,.inr ⟨hv,s⟩⟩
    · obtain ⟨v,hv⟩ := some
      have va : v = a := Classical.byContradiction fun n => h ⟨v,hv,n⟩
      obtain ⟨w,pw,n⟩ := other
      refine ⟨w,pw,n.symm,.inl ⟨va ▸ hv,(cover w pw).resolve_left fun q => h ⟨w,q,n⟩⟩⟩

/-- `N` is met by a reserve or holds at most one debt. -/
def Met (P N : V → Prop) (z z' u : V) : Prop :=
  N z ∨ N z' ∨ ∀ x y, P x → P y → x ≠ z → x ≠ z' → x ≠ u → y ≠ z → y ≠ z' → y ≠ u → N x → N y → x = y

/-- **The choice.** Two sets of pairs can both be met. -/
theorem choice2 (six : sites G P = 6) (cover : ∀ v, P v → Se v ∨ Sf v) (pe : ∀ v, Se v → P v) (pf : ∀ v, Sf v → P v)
    (some : ∃ v, Se v) (some' : ∃ v, Sf v) :
    ∃ z z' u, P z ∧ P z' ∧ P u ∧ u ≠ z ∧ u ≠ z' ∧ Pair2 Se Sf z z' ∧ Met P N1 z z' u ∧ Met P N2 z z' u := by
  have third : ∀ z z', ∃ u, P u ∧ u ≠ z ∧ u ≠ z' := by
    intro z z'
    apply Classical.byContradiction; intro no
    have h := sites_mono (G:=G) (p:=P) (q:=fun v => v = z ∨ v = z') fun v pv => by
      by_cases a : v = z
      · exact .inl a
      · exact .inr (Classical.byContradiction fun b => no ⟨v,pv,a,b⟩)
    have h' := sites_or (G:=G) (fun v => v = z) (fun v => v = z')
    rw [sites_eq,sites_eq] at h'; omega
  have small : ∀ M K : V → Prop, sites G (fun v => P v ∧ M v) ≤ 2 →
      ∃ z z' u, P z ∧ P z' ∧ P u ∧ u ≠ z ∧ u ≠ z' ∧ Pair2 Se Sf z z' ∧ Met P M z z' u ∧ Met P K z z' u := by
    intro M K le
    obtain ⟨a,pa,ka⟩ : ∃ a, P a ∧ (K a ∨ ∀ v, P v → ¬ K v) := by
      by_cases h : ∃ v, P v ∧ K v
      · obtain ⟨v,p,k⟩ := h; exact ⟨v,p,.inl k⟩
      · obtain ⟨v,p⟩ := sites_some (G:=G) (p:=P) (by omega)
        exact ⟨v,p,.inr fun w q k => h ⟨w,q,k⟩⟩
    obtain ⟨a',pa',pr⟩ := partner six cover pe pf some some' pa
    have metK : ∀ u, Met P K a a' u := fun u => ka.elim .inl fun h => .inr (.inr fun x y px _ _ _ _ _ _ _ kx _ => (h x px kx).elim)
    by_cases hit : M a ∨ M a'
    · obtain ⟨u,pu,n,n'⟩ := third a a'
      exact ⟨a,a',u,pa,pa',pu,n,n',pr,hit.elim .inl fun h => .inr (.inl h),metK u⟩
    · by_cases h : ∃ v, P v ∧ M v
      · obtain ⟨u,pu,mu⟩ := h
        refine ⟨a,a',u,pa,pa',pu,fun q => hit (.inl (q ▸ mu)),fun q => hit (.inr (q ▸ mu)),pr,.inr (.inr ?_),metK u⟩
        intro x y px py _ _ xu _ _ yu mx my
        have d := sites_drop (G:=G) (p:=fun v => P v ∧ M v) (a:=u) ⟨pu,mu⟩
        exact (sites_only (G:=G) (p:=fun v => (P v ∧ M v) ∧ v ≠ u) (by omega) ⟨⟨px,mx⟩,xu⟩ ⟨⟨py,my⟩,yu⟩).symm
      · obtain ⟨u,pu,n,n'⟩ := third a a'
        exact ⟨a,a',u,pa,pa',pu,n,n',pr,.inr (.inr fun x y px _ _ _ _ _ _ _ mx _ => (h ⟨x,px,mx⟩).elim),metK u⟩
  by_cases l1 : sites G (fun v => P v ∧ N1 v) ≤ 2
  · exact small N1 N2 l1
  by_cases l2 : sites G (fun v => P v ∧ N2 v) ≤ 2
  · obtain ⟨z,z',u,a,b,c,d,e,f,g,h⟩ := small N2 N1 l2
    exact ⟨z,z',u,a,b,c,d,e,f,h,g⟩
  by_cases both : ∃ a, P a ∧ N1 a ∧ N2 a
  · obtain ⟨a,pa,h1,h2⟩ := both
    obtain ⟨a',pa',pr⟩ := partner six cover pe pf some some' pa
    obtain ⟨u,pu,n,n'⟩ := third a a'
    exact ⟨a,a',u,pa,pa',pu,n,n',pr,.inl h1,.inl h2⟩
  have dis : ∀ v, P v ∧ N1 v → ¬ (P v ∧ N2 v) := fun v h h' => both ⟨v,h.1,h.2,h'.2⟩
  have sum := sites_apart (G:=G) dis
  have all : ∀ v, P v → N1 v ∨ N2 v := fun v pv =>
    (sites_full (G:=G) (p:=fun v => (P v ∧ N1 v) ∨ (P v ∧ N2 v)) (q:=P) (fun v h => h.elim And.left And.left)
      (by omega) v pv).imp And.right And.right
  -- each centre can be served from its own side
  have cross : ∀ M K : V → Prop, (∀ v, P v → M v ∨ K v) → (∃ v, P v ∧ K v) → (∀ v, M v → K v → P v → False) →
      ∀ s, Sf s → M s → ∃ a b, P a ∧ P b ∧ M a ∧ K b ∧ Pair2 Se Sf a b := by
    intro M K mk ⟨k,pk,kk⟩ d s hs ms
    by_cases h : ∃ b, Se b ∧ K b
    · obtain ⟨b,hb,kb⟩ := h
      exact ⟨s,b,pf s hs,pe b hb,ms,kb,fun q => d s ms (q ▸ kb) (pf s hs),.inr ⟨hb,hs⟩⟩
    · obtain ⟨t,ht⟩ := some
      have mt := (mk t (pe t ht)).resolve_right fun q => h ⟨t,ht,q⟩
      have fk := (cover k pk).resolve_left fun q => h ⟨k,q,kk⟩
      exact ⟨t,k,pe t ht,pk,mt,kk,fun q => d t mt (q ▸ kk) (pe t ht),.inl ⟨ht,fk⟩⟩
  obtain ⟨s,hs⟩ := some'
  have ex1 := sites_some (G:=G) (p:=fun v => P v ∧ N1 v) (by omega)
  have ex2 := sites_some (G:=G) (p:=fun v => P v ∧ N2 v) (by omega)
  rcases all s (pf s hs) with q | q
  · obtain ⟨a,b,pa,pb,ma,kb,pr⟩ := cross N1 N2 all ex2 (fun v h h' p => both ⟨v,p,h,h'⟩) s hs q
    obtain ⟨u,pu,n,n'⟩ := third a b
    exact ⟨a,b,u,pa,pb,pu,n,n',pr,.inl ma,.inr (.inl kb)⟩
  · obtain ⟨a,b,pa,pb,ma,kb,pr⟩ := cross N2 N1 (fun v p => (all v p).symm) ex1 (fun v h h' p => both ⟨v,p,h',h⟩) s hs q
    obtain ⟨u,pu,n,n'⟩ := third a b
    exact ⟨a,b,u,pa,pb,pu,n,n',pr,.inr (.inl kb),.inl ma⟩

theorem named_two {H : V → Prop} (d : V) (h : sites G H ≤ 2) : ∃ a b, ∀ v, H v → v = a ∨ v = b := by
  by_cases s : ∃ v, H v
  · obtain ⟨a,ha⟩ := s
    have e := sites_drop (G:=G) ha
    by_cases t : ∃ v, H v ∧ v ≠ a
    · obtain ⟨b,hb⟩ := t
      refine ⟨a,b,fun v hv => ?_⟩
      by_cases q : v = a
      · exact .inl q
      · exact .inr (sites_only (G:=G) (p:=fun v => H v ∧ v ≠ a) (by omega) hb ⟨hv,q⟩)
    · exact ⟨a,a,fun v hv => .inl (Classical.byContradiction fun q => t ⟨v,hv,q⟩)⟩
  · exact ⟨d,d,fun v hv => (s ⟨v,hv⟩).elim⟩

open Classical in
/-- **Six plain pairs as a loan.** -/
theorem loan_of_plain {c : Connected G} {A B : Board V} (L : SixLoss G c r A B) (pl : Plain A B) {e f ze zf u : V}
    (C : TwoCentres G r B e f) (pe : 2 ≤ B ze) (pf : 2 ≤ B zf) (pu : 2 ≤ B u) (ne : ze ≠ zf) (ue : u ≠ ze) (uf : u ≠ zf)
    (ae : G.adj ze e) (af : G.adj zf f)
    (hole : ∀ h x y, 2 ≤ B x → 2 ≤ B y → x ≠ y → x ≠ ze → x ≠ zf → x ≠ u → y ≠ ze → y ≠ zf → y ≠ u →
      G.adj x h → G.adj y h → A h = 0 → B h = 1 → G.adj ze h ∨ G.adj zf h ∨ ∀ c, G.adj h c → c ≠ r ∧ (B c % 2 = 1 ∨ c = e ∨ c = f)) :
    ∃ X, Solves G X r ∧ Loan G r A B X (fun v => 2 ≤ B v ∧ v ≠ ze ∧ v ≠ zf ∧ v ≠ u) (fun v => (2 ≤ B v ∧ v ≠ ze) ∧ v ≠ zf)
      (fun v => v = e ∨ v = f) (fun b => if b = e then ze else zf) := by
  have br := L.s.br; have ar := L.s.ar
  have six : sites G (fun v => 2 ≤ B v) = 6 := (sites_pairs pl).trans L.six
  have d1 := sites_drop (G:=G) (p:=fun v => 2 ≤ B v) pe
  have d2 := sites_drop (G:=G) (p:=fun v => 2 ≤ B v ∧ v ≠ ze) (a:=zf) ⟨pf,ne.symm⟩
  have d3 := sites_drop (G:=G) (p:=fun v => (2 ≤ B v ∧ v ≠ ze) ∧ v ≠ zf) (a:=u) ⟨⟨pu,ue⟩,uf⟩
  let Q : V → Prop := fun v => 2 ≤ B v ∧ v ≠ ze ∧ v ≠ zf ∧ v ≠ u
  have three : sites G Q = 3 := by
    have : sites G Q = sites G (fun v => ((2 ≤ B v ∧ v ≠ ze) ∧ v ≠ zf) ∧ v ≠ u) :=
      Nat.le_antisymm (sites_mono fun v h => ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩) (sites_mono fun v h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩)
    omega
  let X : Board V := fun v => A v + B v / 2 + (if Q v then 1 else 0) - (if v = ze then 1 else 0) - (if v = zf then 1 else 0)
  have pair : ∀ v, 2 ≤ B v → B v = 3 ∧ A v = 1 := pl
  have nr : ∀ v, 2 ≤ B v → v ≠ r := fun v h q => by rw [q,br] at h; omega
  have xze : X ze = 1 := by
    have := pair ze pe
    simp only [X,if_true,if_neg ne,if_neg (fun q : Q ze => q.2.1 rfl),this.1,this.2]
  have xzf : X zf = 1 := by
    have := pair zf pf
    simp only [X,if_true,if_neg ne.symm,if_neg (fun q : Q zf => q.2.2.1 rfl),this.1,this.2]
  have xq : ∀ v, Q v → X v = 3 := fun v q => by
    have := pair v q.1
    simp only [X,if_pos q,if_neg q.2.1,if_neg q.2.2.1,this.1,this.2]
  have xo : ∀ v, ¬ Q v → v ≠ ze → v ≠ zf → X v = A v + B v / 2 := fun v q a b => by
    simp only [X,if_neg q,if_neg a,if_neg b]; omega
  have mass : mass G X + 2 = mass G A + pairSum G B + 3 := by
    have e : (fun v => (X v + if v = ze then 1 else 0) + if v = zf then 1 else 0) =
        fun v => (A v + B v / 2) + if Q v then 1 else 0 := by
      funext v
      by_cases a : v = ze
      · subst a
        have := pair v pe
        rw [xze,if_pos rfl,if_neg ne,if_neg (fun q : Q v => q.2.1 rfl),this.1,this.2]
      by_cases b : v = zf
      · subst b
        have := pair v pf
        rw [xzf,if_pos rfl,if_neg a,if_neg (fun q : Q v => q.2.2.1 rfl),this.1,this.2]
      by_cases q : Q v
      · have := pair v q.1; rw [xq v q,if_neg a,if_neg b,if_pos q,this.1,this.2]
      · rw [xo v q a b,if_neg a,if_neg b,if_neg q]
    have h := congrArg (total G.verts) e
    rw [total_add,total_add,total_add,total_add,total_ite_eq G.nodup (G.complete ze),total_ite_eq G.nodup (G.complete zf)] at h
    have h3 : total G.verts (fun v => if Q v then 1 else 0) = 3 := by
      rw [← three]; unfold sites
      exact total_congr fun v _ => by by_cases q : Q v <;> simp only [q,if_true,if_false,ite_self]
    have h4 : total G.verts (fun v => B v / 2) = pairSum G B := rfl
    rw [h3,h4] at h
    exact h
  have even : ∀ b, b = e ∨ b = f → b ≠ r ∧ B b % 2 = 0 := by
    rintro b (q | q)
    · rw [q]; exact ⟨C.er,C.ee⟩
    · rw [q]; exact ⟨C.fr,C.ef⟩
  have zval : ∀ b, b = e ∨ b = f → ((if b = e then ze else zf) = ze ∧ b = e) ∨ ((if b = e then ze else zf) = zf ∧ b = f) := by
    rintro b (q | q)
    · exact .inl ⟨if_pos q,q⟩
    · exact .inr ⟨if_neg fun k => C.ne (k.symm.trans q),q⟩
  refine ⟨X,L.s.up X (by have := L.s.size; omega),?_⟩
  refine ⟨ar,br,?_,by omega,?_,?_,?_,?_,even,?_,?_,?_,?_⟩
  · rw [xo r (fun q => by have := q.1; omega) (fun q => nr ze pe q.symm) (fun q => nr zf pf q.symm),ar,br]
  · intro v vr s
    by_cases a : v = ze
    · rw [a,xze]; exact Nat.le_refl _
    by_cases b : v = zf
    · rw [b,xzf]; exact Nat.le_refl _
    have low : ¬ 2 ≤ B v := fun h => s ⟨⟨h,a⟩,b⟩
    rw [xo v (fun q => low q.1) a b]; have := L.one v; omega
  · intro v
    by_cases a : v = ze
    · rw [a,xze]; omega
    by_cases b : v = zf
    · rw [b,xzf]; omega
    by_cases q : Q v
    · rw [xq v q]; omega
    · rw [xo v q a b]; have := L.one v
      by_cases h : 2 ≤ B v
      · have := pair v h; omega
      · omega
  · intro v q
    have := pair v q.1
    exact ⟨⟨⟨q.1,q.2.1⟩,q.2.2.1⟩,nr v q.1,xq v q,by omega,by omega,by omega⟩
  · intro v vr q
    by_cases a : v = ze
    · rw [a,xze]; have := pair ze pe; omega
    by_cases b : v = zf
    · rw [b,xzf]; have := pair zf pf; omega
    rw [xo v q a b]; omega
  · intro b hb
    rcases zval b hb with ⟨k,q⟩ | ⟨k,q⟩ <;> rw [k,q]
    · have := pair ze pe; exact ⟨nr ze pe,fun h => h.2.1 rfl,ae,by omega,by omega,by omega,by omega⟩
    · have := pair zf pf; exact ⟨nr zf pf,fun h => h.2.2.1 rfl,af,by omega,by omega,by omega,by omega⟩
  · intro b b' hb hb' q
    rcases zval b hb with ⟨k,i⟩ | ⟨k,i⟩ <;> rcases zval b' hb' with ⟨k',i'⟩ | ⟨k',i'⟩ <;> rw [k,k'] at q
    · rw [i,i']
    · exact (ne q).elim
    · exact (ne q.symm).elim
    · rw [i,i']
  · intro v w h a
    have pv : 2 ≤ B v := by
      rcases h with h | ⟨b,hb,q⟩
      · exact h.1
      · rcases zval b hb with ⟨k,_⟩ | ⟨k,_⟩ <;> rw [q,k] <;> assumption
    refine ⟨fun q => L.off v pv (q ▸ a),?_⟩
    by_cases o : B w % 2 = 1
    · exact .inl o
    · exact .inr (C.only v w pv a (by omega))
  · intro h x y qx qy ne' ax ay hh
    rcases hole h x y qx.1 qy.1 ne' qx.2.1 qx.2.2.1 qx.2.2.2 qy.2.1 qy.2.2.1 qy.2.2.2 ax ay (by omega) (by omega) with k | k | k
    · exact .inl ⟨e,.inl rfl,by rw [if_pos rfl]; exact k⟩
    · exact .inl ⟨f,.inr rfl,by rw [if_neg C.ne.symm]; exact k⟩
    · exact .inr k

/-- **At least three holes.** -/
theorem plain_two_holes {c : Connected G} {A B : Board V} (L : SixLoss G c r A B) (pl : Plain A B) {e f : V}
    (C : TwoCentres G r B e f) (two : sites G (fun v => A v = 0 ∧ B v = 1) ≤ 2) : False := by
  classical
  obtain ⟨h1,h2,all⟩ := named_two (G:=G) r two
  have six : sites G (fun v => 2 ≤ B v) = 6 := (sites_pairs pl).trans L.six
  have near : ∀ v, 2 ≤ B v → (2 ≤ B v ∧ G.adj v e) ∨ (2 ≤ B v ∧ G.adj v f) := by
    intro v h
    obtain ⟨y,a,ey⟩ := fill_needed L.s.up L.s.bad L.s.size h
    rcases C.only v y h a ey with q | q
    · subst q; exact .inl ⟨h,a⟩
    · subst q; exact .inr ⟨h,a⟩
  obtain ⟨z,z',u,pz,pz',pu,uz,uz',⟨zz,serve⟩,m1,m2⟩ := choice2 (G:=G) (P:=fun v => 2 ≤ B v) (Se:=fun v => 2 ≤ B v ∧ G.adj v e)
    (Sf:=fun v => 2 ≤ B v ∧ G.adj v f) (N1:=fun v => G.adj v h1) (N2:=fun v => G.adj v h2) six near (fun v h => h.1)
    (fun v h => h.1) C.one C.two
  have hole : ∀ h x y, 2 ≤ B x → 2 ≤ B y → x ≠ y → x ≠ z → x ≠ z' → x ≠ u → y ≠ z → y ≠ z' → y ≠ u →
      G.adj x h → G.adj y h → A h = 0 → B h = 1 → G.adj z h ∨ G.adj z' h := by
    intro h x y px py n a b c' a' b' c'' ax ay ah bh
    rcases all h ⟨ah,bh⟩ with q | q <;> subst q
    · rcases m1 with k | k | k
      · exact .inl k
      · exact .inr k
      · exact (n (k x y px py a b c' a' b' c'' ax ay)).elim
    · rcases m2 with k | k | k
      · exact .inl k
      · exact .inr k
      · exact (n (k x y px py a b c' a' b' c'' ax ay)).elim
  rcases serve with ⟨s,s'⟩ | ⟨s,s'⟩
  · obtain ⟨X,win,K⟩ := loan_of_plain L pl C pz pz' pu zz uz uz' s.2 s'.2 (fun h x y px py n a b c' a' b' c'' ax ay ah bh =>
      (hole h x y px py n a b c' a' b' c'' ax ay ah bh).imp id .inl)
    exact L.s.bad (four_lines K win)
  · obtain ⟨X,win,K⟩ := loan_of_plain L pl C pz' pz pu zz.symm uz' uz s.2 s'.2 (fun h x y px py n a b c' a' b' c'' ax ay ah bh =>
      (hole h x y px py n b a c' b' a' c'' ax ay ah bh).symm.imp id .inl)
    exact L.s.bad (four_lines K win)

/-- **Such a loss has a site with `A = 1` and `B = 0`.** -/
theorem no_plain_empty {c : Connected G} {A B : Board V} (L : SixLoss G c r A B) (pl : Plain A B) {e f : V}
    (C : TwoCentres G r B e f) : ∃ g, g ≠ r ∧ A g = 1 ∧ B g = 0 := by
  classical
  apply Classical.byContradiction; intro no
  have low : ∀ v, B v % 2 = 0 → B v = 0 := fun v h => by
    by_cases q : 2 ≤ B v
    · have := (pl v q).1; omega
    · omega
  have zero : ∀ v, B v % 2 = 0 → A v = 0 := fun v h => by
    by_cases q : v = r
    · rw [q]; exact L.s.ar
    · have := L.one v
      exact Nat.eq_zero_of_not_pos fun p => no ⟨v,q,by omega,low v h⟩
  have h1 := sites_empty (G:=G) r L.one
  have h2 := (sites_evens (G:=G) B).trans L.five
  have h3 := sites_apart (G:=G) (p:=fun v => B v % 2 = 0) (q:=fun v => A v = 0 ∧ B v = 1) (fun v h h' => by omega)
  have h4 := sites_mono (G:=G) (p:=fun v => B v % 2 = 0 ∨ (A v = 0 ∧ B v = 1)) (q:=fun v => A v = 0) fun v h =>
    h.elim (zero v) And.left
  have := L.massA
  exact plain_two_holes L pl C (by omega)
end Seven
#print axioms Seven.plain_two_holes
#print axioms Seven.no_plain_empty
