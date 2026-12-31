import SevenPass

/-! # Four lines win
    The clash case of `Loan`, and the theorem `four_lines`: a board that is a `Loan` with a one-layer win of `X` wins. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
variable {A B X : Board V} {Q S E T : V → Prop} {z : V → V} {m : Arcs V}

/-- `x` and `y` pay `b`, everyone else pays along `γ`. -/
def forked (x y b : V) (γ : V → V) : V → V := fun v => if v = x ∨ v = y then b else γ v

theorem forked_two {x y b : V} {γ : V → V} (off : ∀ w, T w → w ≠ x → w ≠ y → γ w ≠ b) :
    sites G (fun a => T a ∧ b = forked x y b γ a) ≤ 2 := by
  have h := sites_or (G:=G) (fun v => v = x) (fun v => v = y)
  rw [sites_eq,sites_eq] at h
  refine Nat.le_trans (sites_mono fun a q => ?_) h
  apply Classical.byContradiction; intro no
  have n := off a q.1 (fun k => no (.inl k)) (fun k => no (.inr k))
  have e := q.2
  unfold forked at e; rw [if_neg no] at e; exact n e.symm

theorem forked_some {x y b v : V} {γ : V → V} (p : 1 ≤ sites G (fun a => T a ∧ v = forked x y b γ a)) :
    v = b ∨ ∃ w, T w ∧ w ≠ x ∧ w ≠ y ∧ v = γ w := by
  obtain ⟨a,t,e⟩ := sites_some p
  unfold forked at e
  by_cases q : a = x ∨ a = y
  · rw [if_pos q] at e; exact .inl e
  · rw [if_neg q] at e; exact .inr ⟨a,t,fun k => q (.inl k),fun k => q (.inr k),e⟩

theorem forked_one {x y b v : V} {γ : V → V} (vb : v ≠ b)
    (lone : ∀ w w', T w → T w' → w ≠ x → w ≠ y → w' ≠ x → w' ≠ y → w = w') :
    sites G (fun a => T a ∧ v = forked x y b γ a) ≤ 1 := by
  have off : ∀ a, T a ∧ v = forked x y b γ a → a ≠ x ∧ a ≠ y := fun a h => by
    have e := h.2; unfold forked at e
    by_cases q : a = x ∨ a = y
    · rw [if_pos q] at e; exact absurd e vb
    · exact ⟨fun k => q (.inl k),fun k => q (.inr k)⟩
  exact sites_le_one fun a a' h h' => lone a a' h.1 h'.1 (off a h).1 (off a h).2 (off a' h').1 (off a' h').2

/-- **The clash is paid.** -/
theorem Loan.clash (K : Loan G r A B X Q S E z) (f : Flow G r X m) (src : Sourced G m)
    (short : ∀ a b, G.adj a b → PathTo m a b → 0 < m a b)
    (hT : ∀ v, T v ↔ Q v ∧ 2 * outOf G m v = 3 + into G m v) {x y b : V} (tx : T x) (ty : T y) (C : Clash G m S x y b)
    (lone : ∀ w w', T w → T w' → w ≠ x → w ≠ y → w' ≠ x → w' ≠ y → w = w') :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  classical
  have mx : 0 < m x b := by have := out_one (G:=G) C.xb; have := C.x2; omega
  have my : 0 < m y b := by have := out_one (G:=G) C.yb; have := C.y2; omega
  have ax := f.adj _ _ mx; have ay := f.adj _ _ my
  obtain ⟨br,kind⟩ := K.to x b (.inl ((hT x).1 tx).1) ax
  have to : ∀ {w c : V}, T w → 0 < m w c → c ≠ r ∧ (B c % 2 = 1 ∨ E c) := fun {w c} t h =>
    K.to w c (.inl ((hT w).1 t).1) (f.adj _ _ h)
  have qb : ¬ Q b := fun q => C.off (K.debt b q).1
  have tb : ¬ T b := fun t => qb ((hT b).1 t).1
  have cyc : ∀ {a}, PathTo m a a → False := fun p => PathTo.irrefl src p
  -- targets of a third tight debt
  have up : ∀ w, T w → w ≠ x → w ≠ y → ∃ c, 0 < m w c ∧ c ≠ b ∧ PathTo m c b := by
    intro w t wx wy
    obtain ⟨c,mc,l⟩ := (C.all w (K.debt w ((hT w).1 t).1).1).first
    have cb : c ≠ b := fun q => by rw [q] at mc; exact (C.only w mc).elim wx wy
    exact ⟨c,mc,cb,l.resolve_left cb⟩
  have avoid : ∀ e0 w, T w → w ≠ x → w ≠ y → ∃ c, 0 < m w c ∧ c ≠ b ∧ c ≠ e0 := by
    intro e0 w t wx wy
    apply Classical.byContradiction; intro no
    have all : ∀ c, 0 < m w c → c = e0 := fun c h => Classical.byContradiction fun q =>
      no ⟨c,h,fun k => by rw [k] at h; exact (C.only w h).elim wx wy,q⟩
    obtain ⟨c,mc,_,p⟩ := up w t wx wy
    have e := all c mc
    rw [e] at p
    have o := out_one (G:=G) all
    have i := le_into (G:=G) m w e0
    have := C.thin e0 p
    have := ((hT w).1 t).2
    omega
  have pick : ∀ P : V → Prop, (∀ w, T w → w ≠ x → w ≠ y → ∃ c, 0 < m w c ∧ c ≠ b ∧ P c) →
      ∃ γ : V → V, ∀ w, T w → w ≠ x → w ≠ y → 0 < m w (γ w) ∧ γ w ≠ b ∧ P (γ w) := by
    intro P h
    have : ∀ w, ∃ c, T w → w ≠ x → w ≠ y → 0 < m w c ∧ c ≠ b ∧ P c := by
      intro w
      by_cases q : T w ∧ w ≠ x ∧ w ≠ y
      · obtain ⟨c,k⟩ := h w q.1 q.2.1 q.2.2; exact ⟨c,fun _ _ _ => k⟩
      · exact ⟨w,fun a b' c => (q ⟨a,b',c⟩).elim⟩
    exact ⟨fun w => Classical.choose (this w),fun w => Classical.choose_spec (this w)⟩
  have arcs : ∀ γ : V → V, (∀ w, T w → w ≠ x → w ≠ y → 0 < m w (γ w)) → ∀ w, T w → 0 < m w (forked x y b γ w) := by
    intro γ h w t
    unfold forked
    by_cases q : w = x ∨ w = y
    · rw [if_pos q]; rcases q with q | q <;> rw [q] <;> assumption
    · rw [if_neg q]; exact h w t (fun k => q (.inl k)) (fun k => q (.inr k))
  have part : ∀ (γ : V → V) (n0 k0 : Arcs V), (∀ w, T w → w ≠ x → w ≠ y → 0 < m w (γ w)) →
      (∀ u w, k0 u w ≤ m u w + n0 u w) → (∀ u w, T u → k0 u w = 0) →
      ∀ u w, sendTo T (forked x y b γ) u w + k0 u w ≤ m u w + n0 u w := by
    intro γ n0 k0 h le off u w
    unfold sendTo
    by_cases q : T u ∧ w = forked x y b γ u
    · rw [if_pos q,off u w q.1,q.2]; have := arcs γ h u q.1; omega
    · rw [if_neg q]; have := le u w; omega
  have bal := f.bal b br
  rw [C.four] at bal
  have thinb := K.few b br C.off
  have keep := K.keep b br qb
  have noDuty : ∀ {F : V → Prop} {v : V}, (∀ w, F w → v ≠ z w) → sites G (fun w => F w ∧ v = z w) = 0 := by
    intro F v h
    apply Nat.eq_zero_of_not_pos; intro p
    obtain ⟨w,q,e⟩ := sites_some p
    exact h w q e
  have noneL : ∀ u w, (fun _ _ => 0 : Arcs V) u w ≤ m u w + (fun _ _ => 0 : Arcs V) u w := fun _ _ => Nat.zero_le _
  by_cases odd : B b % 2 = 1
  · have nE : ¬ E b := fun h => by have := (K.even b h).2; omega
    by_cases hole : 2 * A b + B b = 1 ∧ outOf G m b = 2
    · rcases K.hole b x y ((hT x).1 tx).1 ((hT y).1 ty).1 C.ne ax ay hole.1 with ⟨e0,he,adj⟩ | exits
      · -- a reserve next to `b` pays the second unit
        obtain ⟨γ,hγ⟩ := pick (fun c => c ≠ e0) (avoid e0)
        obtain ⟨zr,zq,_,zo,z3,z5,zl⟩ := K.res e0 he
        have zb : z e0 ≠ b := adj_ne adj
        have tz : ¬ T (z e0) := fun t => zq ((hT _).1 t).1
        let F : V → Prop := fun w => E w ∧ ∃ a, T a ∧ w = forked x y b γ a
        have hF : ∀ w, F w → E w := fun w h => h.1
        have e0F : ¬ F e0 := by
          rintro ⟨_,a,t,e⟩
          unfold forked at e
          by_cases q : a = x ∨ a = y
          · rw [if_pos q] at e; exact nE (e ▸ he)
          · rw [if_neg q] at e
            exact (hγ a t (fun k => q (.inl k)) (fun k => q (.inr k))).2.2 e.symm
        have d0 : sites G (fun w => F w ∧ z e0 = z w) = 0 := noDuty fun w h e => e0F (K.inj e0 w he h.1 e ▸ h)
        refine K.settled K.xr f (T:=T) (F:=F) (β:=forked x y b γ) (n0:=oneArc (z e0) b) (k0:=oneArc (z e0) b)
          (fun w t => ⟨arcs γ (fun w t a b => (hγ w t a b).1) w t,(to t (arcs γ (fun w t a b => (hγ w t a b).1) w t)).1⟩) hF
          (oneArc_edge adj) (oneArc_stop zr)
          (part γ _ _ (fun w t a b => (hγ w t a b).1) (fun u w => Nat.le_add_left _ _)
            (fun u w t => by unfold oneArc; exact if_neg fun (q : u = z e0 ∧ w = b) => tz (q.1 ▸ t)))
          (by rw [into_oneArc,if_neg br.symm]) ?_
        intro v vr
        rw [out_oneArc,into_oneArc]
        by_cases vb : v = b
        · subst vb
          have u2 := forked_two (G:=G) (T:=T) (x:=x) (y:=y) (fun w t a b => (hγ w t a b).2.1)
          rw [noDuty (F:=F) (fun w h e => by have := K.res w h.1; rw [← e] at this; omega),if_neg (fun h : F v => nE h.1),
            if_neg tb,if_neg zb.symm,if_pos rfl,C.four]
          omega
        · have u1 := forked_one (G:=G) (γ:=γ) vb lone
          have s := K.site (f.bal v vr) hF hT vr u1 (fun p => by
            rcases forked_some p with q | ⟨w,t,a,c,e⟩
            · exact absurd q vb
            · rcases (to t (hγ w t a c).1).2 with o | o
              · exact .inl (e ▸ o)
              · exact .inr ⟨e ▸ o,w,t,by unfold forked; rw [if_neg (fun k => k.elim a c)]; exact e⟩)
          rw [if_neg vb]
          by_cases vz : v = z e0
          · subst vz
            have := f.bal (z e0) zr
            rw [d0,if_neg tz,if_neg (fun h : F (z e0) => by have := (K.even _ h.1).2; omega),if_pos rfl]
            omega
          · rw [if_neg vz]; constructor
            · have := s.1; omega
            · have := s.2; omega
      · -- the site itself passes a unit on
        obtain ⟨γ,hγ⟩ := pick (fun c => PathTo m c b) up
        obtain ⟨c0,mc⟩ := of_out (show 0 < outOf G m b by omega)
        obtain ⟨cr,ck⟩ := exits c0 (f.adj _ _ mc)
        have cb : c0 ≠ b := fun q => by rw [q] at mc; exact cyc (.edge mc)
        have cγ : ∀ w, T w → w ≠ x → w ≠ y → c0 ≠ γ w := fun w t a c q =>
          cyc (.step mc (q ▸ (hγ w t a c).2.2))
        let F : V → Prop := fun w => E w ∧ ((∃ a, T a ∧ w = forked x y b γ a) ∨ w = c0)
        have hF : ∀ w, F w → E w := fun w h => h.1
        refine K.settled K.xr f (T:=T) (F:=F) (β:=forked x y b γ) (n0:=fun _ _ => 0) (k0:=oneArc b c0)
          (fun w t => ⟨arcs γ (fun w t a b => (hγ w t a b).1) w t,(to t (arcs γ (fun w t a b => (hγ w t a b).1) w t)).1⟩) hF
          (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun _ => rfl)
          (part γ _ _ (fun w t a b => (hγ w t a b).1) (fun u w => by have := oneArc_le mc u w; omega)
            (fun u w t => by unfold oneArc; exact if_neg fun (q : u = b ∧ w = c0) => tb (q.1 ▸ t)))
          (by rw [into_oneArc,if_neg cr.symm]) ?_
        intro v vr
        rw [out_oneArc,into_oneArc,out_blank,into_blank]
        by_cases vb : v = b
        · subst vb
          have u2 := forked_two (G:=G) (T:=T) (x:=x) (y:=y) (fun w t a b => (hγ w t a b).2.1)
          rw [noDuty (F:=F) (fun w h e => by have := K.res w h.1; rw [← e] at this; omega),if_neg (fun h : F v => nE h.1),
            if_neg tb,if_neg cb.symm,if_pos rfl,C.four]
          omega
        · have u1 := forked_one (G:=G) (γ:=γ) vb lone
          have tot : sites G (fun a => T a ∧ v = forked x y b γ a) + (if v = c0 then 1 else 0) ≤ 1 := by
            by_cases q : v = c0
            · have : sites G (fun a => T a ∧ v = forked x y b γ a) = 0 := by
                apply Nat.eq_zero_of_not_pos; intro p
                rcases forked_some p with k | ⟨w,t,a,c,e⟩
                · exact vb k
                · exact cγ w t a c (q ▸ e)
              rw [if_pos q,this]; exact Nat.le_refl _
            · rw [if_neg q]; exact u1
          have s := K.site (f.bal v vr) hF hT vr tot (fun p => by
            by_cases q : v = c0
            · subst q; exact ck.imp id fun o => ⟨o,.inr rfl⟩
            · rw [if_neg q] at p
              rcases forked_some p with k | ⟨w,t,a,c,e⟩
              · exact absurd k vb
              · rcases (to t (hγ w t a c).1).2 with o | o
                · exact .inl (e ▸ o)
                · exact .inr ⟨e ▸ o,.inl ⟨w,t,by unfold forked; rw [if_neg (fun k => k.elim a c)]; exact e⟩⟩)
          rw [if_neg vb]
          constructor
          · have := s.1; omega
          · have := s.2; omega
    · -- `b` takes both units
      obtain ⟨γ,hγ⟩ := pick (fun _ => True) (fun w t a c => by obtain ⟨c',h,k,_⟩ := up w t a c; exact ⟨c',h,k,trivial⟩)
      let F : V → Prop := fun w => E w ∧ ∃ a, T a ∧ w = forked x y b γ a
      have hF : ∀ w, F w → E w := fun w h => h.1
      refine K.settled K.xr f (T:=T) (F:=F) (β:=forked x y b γ) (n0:=fun _ _ => 0) (k0:=fun _ _ => 0)
        (fun w t => ⟨arcs γ (fun w t a b => (hγ w t a b).1) w t,(to t (arcs γ (fun w t a b => (hγ w t a b).1) w t)).1⟩) hF
        (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun _ => rfl)
        (part γ _ _ (fun w t a b => (hγ w t a b).1) noneL (fun _ _ _ => rfl)) (into_blank r) ?_
      intro v vr
      rw [out_blank,into_blank]
      by_cases vb : v = b
      · subst vb
        have u2 := forked_two (G:=G) (T:=T) (x:=x) (y:=y) (fun w t a b => (hγ w t a b).2.1)
        rw [if_neg (fun h : F v => nE h.1),if_neg tb,C.four]
        have d1 := K.duty_le hF v
        by_cases p : 1 ≤ sites G (fun w => F w ∧ v = z w)
        · obtain ⟨w,h,e⟩ := sites_some p
          have := K.res w h.1; rw [← e] at this; omega
        · omega
      · have u1 := forked_one (G:=G) (γ:=γ) vb lone
        have s := K.site (f.bal v vr) hF hT vr u1 (fun p => by
          rcases forked_some p with q | ⟨w,t,a,c,e⟩
          · exact absurd q vb
          · rcases (to t (hγ w t a c).1).2 with o | o
            · exact .inl (e ▸ o)
            · exact .inr ⟨e ▸ o,w,t,by unfold forked; rw [if_neg (fun k => k.elim a c)]; exact e⟩)
        constructor
        · have := s.1; omega
        · have := s.2; omega
  · -- `b` is even, so it has its own reserve
    have he : E b := kind.resolve_left odd
    obtain ⟨zr,zq,zadj,zo,z3,z5,zl⟩ := K.res b he
    have zb : z b ≠ b := adj_ne zadj
    have even0 : B b % 2 = 0 := (K.even b he).2
    have dutyb : ∀ {F : V → Prop}, (∀ w, F w → E w) → sites G (fun w => F w ∧ b = z w) = 0 := fun hF =>
      noDuty fun w h e => by have := (K.res w (hF w h)).2.2.2.1; rw [← e] at this; exact odd this
    obtain ⟨γ,hγ⟩ := pick (fun _ => True) (fun w t a c => by obtain ⟨c',h,k,_⟩ := up w t a c; exact ⟨c',h,k,trivial⟩)
    have F4 := K.flow_four f src
    by_cases hole : 2 * A b + B b = 0 ∧ outOf G m b = 2
    · -- the reserve is not before `b`
      have nz : ¬ PathTo m (z b) b := fun p => by
        rcases C.only _ (short _ _ zadj p) with e | e
        · exact zq (e ▸ ((hT x).1 tx).1)
        · exact zq (e ▸ ((hT y).1 ty).1)
      by_cases used : into G m (z b) = 0
      · -- an unused reserve sends a root arc
        have oz : outOf G m (z b) = 0 := by
          apply Nat.eq_zero_of_not_pos; intro o
          have g := F4.gain _ zr
          rw [sites_at] at g
          exact nz (C.all _ (Classical.byContradiction fun n => by rw [if_neg n] at g; omega))
        let F : V → Prop := fun w => E w ∧ w ≠ b ∧ ∃ a, T a ∧ w = forked x y b γ a
        have hF : ∀ w, F w → E w := fun w h => h.1
        have d0 : sites G (fun w => F w ∧ z b = z w) = 0 := noDuty fun w h e => h.2.1 (K.inj b w he h.1 e).symm
        refine K.settled K.xr f (T:=T) (F:=F) (β:=forked x y b γ) (n0:=oneArc (z b) b) (k0:=fun _ _ => 0)
          (fun w t => ⟨arcs γ (fun w t a b => (hγ w t a b).1) w t,(to t (arcs γ (fun w t a b => (hγ w t a b).1) w t)).1⟩) hF
          (oneArc_edge zadj) (oneArc_stop zr)
          (part γ _ _ (fun w t a b => (hγ w t a b).1) (fun u w => Nat.zero_le _) (fun u w t => rfl)) (into_blank r) ?_
        intro v vr
        rw [out_oneArc,into_oneArc,out_blank,into_blank]
        by_cases vb : v = b
        · subst vb
          have u2 := forked_two (G:=G) (T:=T) (x:=x) (y:=y) (fun w t a b => (hγ w t a b).2.1)
          rw [dutyb hF,if_neg (fun h : F v => h.2.1 rfl),if_neg tb,if_neg zb.symm,if_pos rfl,C.four]
          omega
        · have u1 := forked_one (G:=G) (γ:=γ) vb lone
          by_cases vz : v = z b
          · subst vz
            rw [d0,if_neg (fun t : T (z b) => zq ((hT _).1 t).1),if_neg (fun h : F (z b) => by have := (K.even _ h.1).2; omega),
              if_pos rfl,if_neg zb,used,oz]
            omega
          · have s := K.site (f.bal v vr) hF hT vr u1 (fun p => by
              rcases forked_some p with q | ⟨w,t,a,c,e⟩
              · exact absurd q vb
              · rcases (to t (hγ w t a c).1).2 with o | o
                · exact .inl (e ▸ o)
                · exact .inr ⟨e ▸ o,vb,w,t,by unfold forked; rw [if_neg (fun k => k.elim a c)]; exact e⟩)
            rw [if_neg vb,if_neg vz]; constructor
            · have := s.1; omega
            · have := s.2; omega
      · -- a used reserve comes after `b`: one line from `x` to the reserve is dropped
        have pz : PathTo m b (z b) := ((C.after F4 (Nat.pos_of_ne_zero used)).resolve_left zb).resolve_left nz
        obtain ⟨m1,c⟩ := cut_path src pz
        have xne : x ≠ b := adj_ne ax
        have yne : y ≠ b := adj_ne ay
        have nbx : ¬ PathTo m b x := fun p => cyc (.step mx p)
        have nby : ¬ PathTo m b y := fun p => cyc (.step my p)
        have m1x : 0 < m1 x b := by rw [c.same x b xne nbx]; exact mx
        have hs : ∀ v, outOf G (take m1 x b) v + (if v = x then 1 else 0) = outOf G m1 v := take_out m1x
        have hi : ∀ v, into G (take m1 x b) v + (if v = b then 1 else 0) = into G m1 v := take_into m1x
        generalize hm2 : take m1 x b = m2 at hs hi
        have le2 : ∀ u v, m2 u v ≤ m u v := fun u v => by rw [← hm2]; exact Nat.le_trans (take_le _ _ _ _ _) (c.le u v)
        have xz : x ≠ z b := fun e => zq (e ▸ ((hT x).1 tx).1)
        have o2x : outOf G m2 x = 1 := by
          have h1 := hs x; rw [if_pos rfl] at h1
          have : outOf G m1 x = outOf G m x := total_congr fun v _ => c.same x v xne nbx
          have := C.x2; omega
        let T2 : V → Prop := fun v => Q v ∧ 2 * outOf G m2 v = 3 + into G m2 v
        have hT2 : ∀ v, T2 v ↔ Q v ∧ 2 * outOf G m2 v = 3 + into G m2 v := fun v => Iff.rfl
        have sub : ∀ v, T2 v → T v ∧ v ≠ x ∧ ∀ w, m2 v w = m v w := by
          intro v t
          have vx : v ≠ x := fun e => by have := t.2; rw [e,o2x] at this; omega
          have pv := C.all v (K.debt v t.1).1
          have vb : v ≠ b := fun e => qb (e ▸ t.1)
          have nv : ¬ PathTo m b v := fun p => cyc (p.trans pv)
          have eq : ∀ w, m2 v w = m v w := fun w => by rw [← hm2,take_other vx]; exact c.same v w vb nv
          refine ⟨(hT v).2 ⟨t.1,?_⟩,vx,eq⟩
          have h1 : outOf G m2 v = outOf G m v := total_congr fun w _ => eq w
          have h2 := hs v; rw [if_neg vx] at h2
          have h3 := hi v; rw [if_neg vb] at h3
          have h4 := c.keep v
          have vz : v ≠ z b := fun e => zq (e ▸ t.1)
          rw [if_neg vb,if_neg vz] at h4
          have := t.2; omega
        have arc2 : ∀ w, T2 w → 0 < m2 w (forked x y b γ w) := fun w t => by
          rw [(sub w t).2.2]; exact arcs γ (fun w t a b => (hγ w t a b).1) w (sub w t).1
        have lone2 : ∀ w w', T2 w → T2 w' → w ≠ x → w ≠ y → w' ≠ x → w' ≠ y → w = w' := fun w w' t t' =>
          lone w w' (sub w t).1 (sub w' t').1
        have cr := c.keep r
        have zero : ∀ {n : Arcs V}, (∀ y, n r y = 0) → outOf G n r = 0 := fun h => total_zero_of_all_zero fun y _ => h y
        rw [zero f.stop,zero fun y => by have := f.stop y; have := c.le r y; omega,if_neg br.symm,if_neg zr.symm] at cr
        have ir := hi r; rw [if_neg br.symm] at ir
        have bal2 : ∀ v, v ≠ r → v ≠ z b → 2 * outOf G m2 v ≤ X v + into G m2 v := by
          intro v vr vz
          have h1 := f.bal v vr
          have h2 := c.keep v; rw [if_neg vz] at h2
          have h3 := hs v; have h4 := hi v; have h5 := c.out_le v
          by_cases vb : v = b
          · subst vb
            rw [if_pos rfl] at h2 h4; rw [if_neg xne.symm] at h3
            have := c.out; have := C.four; omega
          · rw [if_neg vb] at h2 h4; omega
        let F : V → Prop := fun w => E w ∧ w ≠ b ∧ ∃ a, T2 a ∧ w = forked x y b γ a
        have hF : ∀ w, F w → E w := fun w h => h.1
        have d0 : sites G (fun w => F w ∧ z b = z w) = 0 := noDuty fun w h e => h.2.1 (K.inj b w he h.1 e).symm
        refine K.settled (X' := fun v => X v + if v = z b then 1 else 0) (by rw [if_neg zr.symm,K.xr])
          (m:=m2) ⟨fun u v h => f.adj u v (Nat.lt_of_lt_of_le h (le2 u v)),
            fun v => Nat.eq_zero_of_not_pos fun h => by have := le2 r v; have := f.stop v; omega,?_,fun v vr => ?_⟩
          (T:=T2) (F:=F) (β:=forked x y b γ) (n0:=fun _ _ => 0) (k0:=fun _ _ => 0)
          (fun w t => ⟨arc2 w t,(to (sub w t).1 (arcs γ (fun w t a b => (hγ w t a b).1) w (sub w t).1)).1⟩) hF
          (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun _ => rfl) (fun u w => ?_) (into_blank r) ?_
        · have := f.hit; rw [if_neg zr.symm]; omega
        · by_cases vz : v = z b
          · have h1 := f.bal v vr
            have h2 := c.keep v
            have h3 := hs v; have h4 := hi v; have h5 := c.out_le v
            have h6 := c.into
            subst vz
            rw [if_neg zb,if_pos rfl] at h2; rw [if_neg zb] at h4; rw [if_neg xz.symm] at h3
            rw [if_pos rfl]; omega
          · rw [if_neg vz]; exact bal2 v vr vz
        · unfold sendTo
          by_cases q : T2 u ∧ w = forked x y b γ u
          · rw [if_pos q,q.2]; have := arc2 u q.1; omega
          · rw [if_neg q]; omega
        · intro v vr
          rw [out_blank,into_blank]
          by_cases vb : v = b
          · subst vb
            have u1 : sites G (fun a => T2 a ∧ v = forked x y v γ a) ≤ 1 := by
              have k : ∀ a, T2 a ∧ v = forked x y v γ a → a = y := fun a h => by
                obtain ⟨t,ax',_⟩ := sub a h.1
                apply Classical.byContradiction; intro ay'
                have e := h.2; unfold forked at e
                rw [if_neg (fun k => k.elim ax' ay')] at e
                exact (hγ a t ax' ay').2.1 e.symm
              exact sites_le_one fun a a' h h' => (k a h).trans (k a' h').symm
            have h2 := c.keep v; have h3 := hs v; have h4 := hi v; have h5 := c.out; have h6 := C.four
            rw [if_pos rfl,if_neg zb.symm] at h2; rw [if_pos rfl] at h4; rw [if_neg xne.symm] at h3
            rw [dutyb hF,if_neg (fun h : F v => h.2.1 rfl),if_neg (fun t : T2 v => qb t.1)]
            omega
          · have u1 := forked_one (G:=G) (γ:=γ) vb lone2
            by_cases vz : v = z b
            · subst vz
              have h1 := f.bal _ vr
              have h2 := c.keep (z b)
              have h3 := hs (z b); have h4 := hi (z b); have h5 := c.out_le (z b)
              rw [if_neg zb,if_pos rfl] at h2; rw [if_neg zb] at h4; rw [if_neg xz.symm] at h3
              rw [d0,if_neg (fun t : T2 (z b) => zq t.1),if_neg (fun h : F (z b) => by have := (K.even _ h.1).2; omega)]
              omega
            · have s := K.site (bal2 v vr vz) hF hT2 vr u1 (fun p => by
                rcases forked_some p with q | ⟨w,t,a,c,e⟩
                · exact absurd q vb
                · rcases (to (sub w t).1 (hγ w (sub w t).1 a c).1).2 with o | o
                  · exact .inl (e ▸ o)
                  · exact .inr ⟨e ▸ o,vb,w,t,by unfold forked; rw [if_neg (fun k => k.elim a c)]; exact e⟩)
              constructor
              · have := s.1; omega
              · have := s.2; omega
    · -- `b` takes both units and its reserve helps once
      let F : V → Prop := fun w => E w ∧ ∃ a, T a ∧ w = forked x y b γ a
      have hF : ∀ w, F w → E w := fun w h => h.1
      have Fb : F b := ⟨he,x,tx,by unfold forked; rw [if_pos (Or.inl rfl)]⟩
      refine K.settled K.xr f (T:=T) (F:=F) (β:=forked x y b γ) (n0:=fun _ _ => 0) (k0:=fun _ _ => 0)
        (fun w t => ⟨arcs γ (fun w t a b => (hγ w t a b).1) w t,(to t (arcs γ (fun w t a b => (hγ w t a b).1) w t)).1⟩) hF
        (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun _ => rfl)
        (part γ _ _ (fun w t a b => (hγ w t a b).1) noneL (fun _ _ _ => rfl)) (into_blank r) ?_
      intro v vr
      rw [out_blank,into_blank]
      by_cases vb : v = b
      · subst vb
        have u2 := forked_two (G:=G) (T:=T) (x:=x) (y:=y) (fun w t a b => (hγ w t a b).2.1)
        rw [dutyb hF,if_pos Fb,if_neg tb,C.four]
        omega
      · have u1 := forked_one (G:=G) (γ:=γ) vb lone
        have s := K.site (f.bal v vr) hF hT vr u1 (fun p => by
          rcases forked_some p with q | ⟨w,t,a,c,e⟩
          · exact absurd q vb
          · rcases (to t (hγ w t a c).1).2 with o | o
            · exact .inl (e ▸ o)
            · exact .inr ⟨e ▸ o,w,t,by unfold forked; rw [if_neg (fun k => k.elim a c)]; exact e⟩)
        constructor
        · have := s.1; omega
        · have := s.2; omega

/-- **Four lines win.** -/
theorem four_lines (K : Loan G r A B X Q S E z) (win : Solves G X r) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨m,f,src,short⟩ := straight_flow win
  have hT : ∀ v, (Q v ∧ 2 * outOf G m v = 3 + into G m v) ↔ Q v ∧ 2 * outOf G m v = 3 + into G m v := fun v => Iff.rfl
  rcases heads (T:=fun v => Q v ∧ 2 * outOf G m v = 3 + into G m v) (K.flow_four f src)
    (fun v t => ⟨(K.debt v t.1).1,t.2⟩) with ⟨β,arc,inj⟩ | ⟨x,y,b,tx,ty,C,lone⟩
  · exact K.apart f hT arc inj
  · exact K.clash f src short hT tx ty C lone
end Seven
#print axioms Seven.four_lines
