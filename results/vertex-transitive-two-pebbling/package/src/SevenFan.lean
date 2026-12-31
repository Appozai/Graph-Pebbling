import SevenCoreFrame

/-! # Two disjoint walks to a pair

If no single site separates `s` from the pair `z`, `z'`, there are walks from `s` to `z` and to `z'`
with no common inner site. Walks are `Way`s, so the two paths are kept as two disjoint sets. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {S : V → Prop} {z z' a b s : V}

theorem Way.rev (w : Way G S b a) : Way G S a b := by
  induction w with
  | edge h => exact Way.edge (G.symm h)
  | step h sc _ ih => exact ih.snoc sc (G.symm h)

theorem Way.append {T : V → Prop} (w : Way G S b a) (tb : T b) (v : Way G T z b) :
    Way G (fun c => S c ∨ T c) z a := by
  induction w with
  | edge h => exact Way.step h (Or.inr tb) (v.mono fun _ => Or.inr)
  | step h sc _ ih => exact Way.step h (Or.inl sc) ih

/-- Every inner site keeps its own walk to the end. -/
theorem Way.keep (w : Way G S b a) : Way G (fun c => S c ∧ Way G S b c) b a := by
  induction w with
  | edge h => exact Way.edge h
  | step h sc w ih => exact Way.step h ⟨sc,w⟩ ih

/-- A walk need not come back to its start. -/
theorem Way.simple (w : Way G S b a) : Way G (fun c => S c ∧ c ≠ a) b a := by
  have aux : ∀ {e}, Way G S b e → Way G (fun c => S c ∧ c ≠ a) b e ∨ Way G (fun c => S c ∧ c ≠ a) b a := by
    intro e w
    induction w with
    | edge h => exact Or.inl (Way.edge h)
    | @step e f h sf _ ih =>
      rcases ih with q | q
      · by_cases fa : f = a
        · subst fa; exact Or.inr q
        · exact Or.inl (Way.step h ⟨sf,fa⟩ q)
      · exact Or.inr q
  exact (aux w).elim id id

/-- First meeting with a set. -/
theorem Way.meet {P : V → Prop} (w : Way G S b a) :
    Way G (fun c => S c ∧ ¬ P c) b a ∨ ∃ y, P y ∧ Way G (fun c => S c ∧ ¬ P c) y a := by
  induction w with
  | edge h => exact Or.inl (Way.edge h)
  | @step e f h sf _ ih =>
    rcases Classical.em (P f) with p | p
    · exact Or.inr ⟨f,p,Way.edge h⟩
    · rcases ih with q | ⟨y,py,q⟩
      · exact Or.inl (Way.step h ⟨sf,p⟩ q)
      · exact Or.inr ⟨y,py,Way.step h ⟨sf,p⟩ q⟩

/-- Walks from `s` to `z` and `z'` with no common inner site. -/
def Fork (G : Graph V) (S : V → Prop) (z z' s : V) : Prop :=
  ∃ P Q : V → Prop, Way G P z s ∧ Way G Q z' s ∧ (∀ c, P c → ¬ Q c) ∧
    (∀ c, P c → S c) ∧ (∀ c, Q c → S c) ∧ ¬ P s ∧ ¬ Q s

theorem Fork.swap (f : Fork G S z z' s) : Fork G S z' z s := by
  obtain ⟨P,Q,p,q,d,i,j,k,l⟩ := f
  exact ⟨Q,P,q,p,fun c a b => d c b a,j,i,l,k⟩

/-- A walk from `s` to the pair that avoids `q`. -/
def Avoid (G : Graph V) (S : V → Prop) (z z' q s : V) : Prop :=
  (z ≠ q ∧ Way G (fun c => S c ∧ c ≠ q) z s) ∨ (z' ≠ q ∧ Way G (fun c => S c ∧ c ≠ q) z' s)

theorem Avoid.swap {q : V} (h : Avoid G S z z' q s) : Avoid G S z' z q s := Or.symm h

/-- **Splice.** A neighbour of a forked site that can avoid it is forked. -/
theorem Fork.splice {g w : V} (f : Fork G S z z' g) (sg : S g) (wg : G.adj w g)
    (av : Avoid G S z z' g w) : Fork G S z z' w := by
  have ne : w ≠ g := adj_ne wg
  obtain ⟨P0,Q0,p0,q0,dis0,iP0,iQ0,nP0,nQ0⟩ := f
  -- every site of the sets has its own walk
  let P : V → Prop := fun c => P0 c ∧ Way G P0 z c
  let Q : V → Prop := fun c => Q0 c ∧ Way G Q0 z' c
  have p : Way G P z g := p0.keep
  have q : Way G Q z' g := q0.keep
  have tP : ∀ c, P c → Way G P z c := fun c h => h.2.keep
  have tQ : ∀ c, Q c → Way G Q z' c := fun c h => h.2.keep
  have dis : ∀ c, P c → ¬ Q c := fun c a b => dis0 c a.1 b.1
  have iP : ∀ c, P c → S c := fun c a => iP0 c a.1
  have iQ : ∀ c, Q c → S c := fun c a => iQ0 c a.1
  have nP : ¬ P g := fun a => nP0 a.1
  have nQ : ¬ Q g := fun a => nQ0 a.1
  clear_value P Q
  clear p0 q0 dis0 iP0 iQ0 nP0 nQ0 P0 Q0
  -- the statement is symmetric in the two branches
  have main : ∀ {z z' : V} {P Q : V → Prop}, Way G P z g → Way G Q z' g → (∀ c, P c → Way G P z c) →
      (∀ c, P c → ¬ Q c) → (∀ c, P c → S c) → (∀ c, Q c → S c) → ¬ P g → ¬ Q g → ¬ Q w →
      (P w ∨ (∃ N : V → Prop, (∀ c, N c → S c ∧ c ≠ g ∧ ¬ P c ∧ ¬ Q c) ∧ ¬ P w ∧
        (Way G N z w ∨ ∃ y, P y ∧ Way G N y w))) → Fork G S z z' w := by
    intro z z' P Q _ q tP dis iP iQ nP nQ qw h
    have far : Way G (fun c => c = g ∨ Q c) z' w := Way.step wg (Or.inl rfl) (q.mono fun _ => Or.inr)
    have nf : ¬ (w = g ∨ Q w) := fun h => h.elim ne qw
    have iF : ∀ c, (c = g ∨ Q c) → S c := fun c h => h.elim (fun e => e ▸ sg) (iQ c)
    rcases h with pw | ⟨N,hN,pw,h⟩
    · refine ⟨fun c => P c ∧ c ≠ w,_,(tP w pw).simple,far,?_,fun c h => iP c h.1,iF,fun h => h.2 rfl,nf⟩
      intro c h k
      rcases k with k | k
      · exact nP (k ▸ h.1)
      · exact dis c h.1 k
    · have done : ∀ T : V → Prop, (∀ c, T c → N c ∨ P c) → Way G T z w → Fork G S z z' w := by
        intro T hT t
        refine ⟨fun c => T c ∧ c ≠ w,_,t.simple,far,?_,?_,iF,fun h => h.2 rfl,nf⟩
        · intro c h k
          rcases hT c h.1 with n | n
          · rcases k with k | k
            · exact (hN c n).2.1 k
            · exact (hN c n).2.2.2 k
          · rcases k with k | k
            · exact nP (k ▸ n)
            · exact dis c n k
        · intro c h
          rcases hT c h.1 with n | n
          · exact (hN c n).1
          · exact iP c n
      rcases h with t | ⟨y,py,t⟩
      · exact done N (fun _ => Or.inl) t
      · exact done _ (fun _ h => h) (t.append py (tP y py))
  have dis' : ∀ c, Q c → ¬ P c := fun c a b => dis c b a
  rcases Classical.em (P w) with pw | pw
  · exact main p q tP dis iP iQ nP nQ (dis w pw) (Or.inl pw)
  rcases Classical.em (Q w) with qw | qw
  · exact (main q p tQ dis' iQ iP nQ nP pw (Or.inl qw)).swap
  let N : V → Prop := fun c => (S c ∧ c ≠ g) ∧ ¬ (P c ∨ Q c)
  have hN : ∀ c, N c → S c ∧ c ≠ g ∧ ¬ P c ∧ ¬ Q c :=
    fun c h => ⟨h.1.1,h.1.2,fun k => h.2 (Or.inl k),fun k => h.2 (Or.inr k)⟩
  have hN' : ∀ c, N c → S c ∧ c ≠ g ∧ ¬ Q c ∧ ¬ P c :=
    fun c h => ⟨h.1.1,h.1.2,fun k => h.2 (Or.inr k),fun k => h.2 (Or.inl k)⟩
  have toP : (Way G N z w ∨ ∃ y, P y ∧ Way G N y w) → Fork G S z z' w := fun h =>
    main p q tP dis iP iQ nP nQ qw (Or.inr ⟨N,hN,pw,h⟩)
  have toQ : (Way G N z' w ∨ ∃ y, Q y ∧ Way G N y w) → Fork G S z z' w := fun h =>
    (main q p tQ dis' iQ iP nQ nP pw (Or.inr ⟨N,hN',qw,h⟩)).swap
  rcases av with ⟨_,t⟩ | ⟨_,t⟩
  · rcases t.meet (P:=fun c => P c ∨ Q c) with h | ⟨y,py | qy,h⟩
    · exact toP (Or.inl h)
    · exact toP (Or.inr ⟨y,py,h⟩)
    · exact toQ (Or.inr ⟨y,qy,h⟩)
  · rcases t.meet (P:=fun c => P c ∨ Q c) with h | ⟨y,py | qy,h⟩
    · exact toQ (Or.inl h)
    · exact toP (Or.inr ⟨y,py,h⟩)
    · exact toQ (Or.inr ⟨y,qy,h⟩)

/-- Next to one of the pair. -/
theorem fork_end {w : V} (wz : G.adj w z) (av : Avoid G S z z' z w) : Fork G S z z' w := by
  rcases av with ⟨h,_⟩ | ⟨_,t⟩
  · exact absurd rfl h
  · exact ⟨fun _ => False,fun c => (S c ∧ c ≠ z) ∧ c ≠ w,Way.edge wz,t.simple,fun _ h => h.elim,
      fun _ h => h.elim,fun _ h => h.1.1,id,fun h => h.2 rfl⟩

/-- A walk avoids `u` or gives a walk from `u` that is not longer. -/
theorem WayN.cut {u : V} : ∀ (n : Nat) (c : V), WayN G S b n c → c ≠ b → c ≠ u → b ≠ u →
    Way G (fun e => S e ∧ e ≠ u) b c ∨ ∃ k, k < n ∧ WayN G S b k u
  | 0, c, h, cb, _, _ => absurd h cb
  | n+1, c, ⟨e,ce,h,w⟩, cb, cu, bu => by
    by_cases eb : e = b
    · subst eb; exact Or.inl (Way.edge ce)
    have se : S e := h.resolve_left eb
    by_cases eu : e = u
    · subst eu; exact Or.inr ⟨n,Nat.lt_succ_self n,w⟩
    rcases WayN.cut n e w eb eu bu with q | ⟨k,l,q⟩
    · exact Or.inl (Way.step ce ⟨se,eu⟩ q)
    · exact Or.inr ⟨k,Nat.lt_succ_of_lt l,q⟩

/-- **Fork or cut**, for sites of `S`. -/
theorem fork_or_cut (nz : ¬ S z) (nz' : ¬ S z') : ∀ (n : Nat) (u : V), S u →
    (WayN G S z n u ∨ WayN G S z' n u) →
    Fork G S z z' u ∨ ∃ q, q ≠ u ∧ ¬ Avoid G S z z' q u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u su h
    have uz : u ≠ z := fun e => nz (e ▸ su)
    have uz' : u ≠ z' := fun e => nz' (e ▸ su)
    match n, ih, h with
    | 0, _, h => exact (h.elim uz uz').elim
    | n+1, ih, h =>
      -- the next site
      have next : (∃ c, G.adj u c ∧ S c ∧ (WayN G S z n c ∨ WayN G S z' n c)) ∨ G.adj u z ∨ G.adj u z' := by
        rcases h with ⟨c,a,h,w⟩ | ⟨c,a,h,w⟩
        · rcases h with e | sc
          · exact Or.inr (Or.inl (e ▸ a))
          · exact Or.inl ⟨c,a,sc,Or.inl w⟩
        · rcases h with e | sc
          · exact Or.inr (Or.inr (e ▸ a))
          · exact Or.inl ⟨c,a,sc,Or.inr w⟩
      rcases next with ⟨c,a,sc,w⟩ | a | a
      · have cu : c ≠ u := (adj_ne a).symm
        rcases ih n (Nat.lt_succ_self n) c sc w with f | ⟨q,qc,cut⟩
        · rcases Classical.em (Avoid G S z z' c u) with av | av
          · exact Or.inl (f.splice sc a av)
          · exact Or.inr ⟨c,cu,av⟩
        · by_cases qu : q = u
          · subst qu
            have cz : c ≠ z := fun e => nz (e ▸ sc)
            have cz' : c ≠ z' := fun e => nz' (e ▸ sc)
            rcases w with w | w
            · rcases WayN.cut n c w cz cu uz.symm with t | ⟨k,l,t⟩
              · exact absurd (Or.inl ⟨uz.symm,t⟩) cut
              · exact ih k (Nat.lt_succ_of_lt l) q su (Or.inl t)
            · rcases WayN.cut n c w cz' cu uz'.symm with t | ⟨k,l,t⟩
              · exact absurd (Or.inr ⟨uz'.symm,t⟩) cut
              · exact ih k (Nat.lt_succ_of_lt l) q su (Or.inr t)
          · refine Or.inr ⟨q,qu,fun av => cut ?_⟩
            exact av.imp (fun h => ⟨h.1,Way.step (G.symm a) ⟨su,Ne.symm qu⟩ h.2⟩)
              (fun h => ⟨h.1,Way.step (G.symm a) ⟨su,Ne.symm qu⟩ h.2⟩)
      · rcases Classical.em (Avoid G S z z' z u) with av | av
        · exact Or.inl (fork_end a av)
        · exact Or.inr ⟨z,uz.symm,av⟩
      · rcases Classical.em (Avoid G S z z' z' u) with av | av
        · exact Or.inl (fork_end a av.swap).swap
        · exact Or.inr ⟨z',uz'.symm,av⟩

/-- **Two disjoint walks to a pair.** -/
theorem fork (nz : ¬ S z) (nz' : ¬ S z') (sz : s ≠ z) (sz' : s ≠ z')
    (h : ∀ q, q ≠ s → Avoid G S z z' q s) : Fork G S z z' s := by
  let T : V → Prop := fun c => S c ∨ c = s
  have tz : ¬ T z := fun h => h.elim nz sz.symm
  have tz' : ¬ T z' := fun h => h.elim nz' sz'.symm
  have lift : ∀ q, q ≠ s → Avoid G T z z' q s := fun q qs =>
    (h q qs).imp (fun k => ⟨k.1,k.2.mono fun _ e => ⟨Or.inl e.1,e.2⟩⟩)
      (fun k => ⟨k.1,k.2.mono fun _ e => ⟨Or.inl e.1,e.2⟩⟩)
  have start : ∃ n, WayN G T z n s ∨ WayN G T z' n s := by
    rcases lift z sz.symm with ⟨e,_⟩ | ⟨_,w⟩
    · exact absurd rfl e
    · obtain ⟨n,k⟩ := (w.mono (T:=T) fun _ e => e.1).len
      exact ⟨n,Or.inr k⟩
  obtain ⟨n,w⟩ := start
  rcases fork_or_cut tz tz' n s (Or.inr rfl) w with ⟨P,Q,p,q,d,i,j,k,l⟩ | ⟨q,qs,cut⟩
  · exact ⟨P,Q,p,q,d,fun c h => (i c h).resolve_right (fun e => k (e ▸ h)),
      fun c h => (j c h).resolve_right (fun e => l (e ▸ h)),k,l⟩
  · exact absurd (lift q qs) cut
end Seven
#print axioms Seven.fork
