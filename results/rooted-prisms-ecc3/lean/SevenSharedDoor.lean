import SevenRootWalk

/-! # One shared door: what both splits have in common
    `Shared`: the door `w` is next to both centres `e`, `f`; `u` is the fifth even site; each unit can be spared while the others pay a donor pair on `w`.
    `lane`: units have no odd way to the root. `solid_door`: no unit reaches a solid site next to `w`. `solid_root`: no unit has a solid way to the root.
    `gate`: off any one site a unit reaches `w`, or it reaches `u` and `u` reaches the root. `two_holes`: two units on different holes win. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B D : Board V}

/-- The last site of a walk. -/
theorem last_site {X : V → Prop} {w s : V} (q : Way G X w s) : G.adj s w ∨ ∃ c, X c ∧ G.adj c w ∧ Way G X c s := by
  cases q.rev with
  | edge h => exact .inl (G.symm h)
  | step h x p => exact .inr ⟨_,x,G.symm h,p.rev⟩

theorem list_sites : ∀ {l : List V} {p : V → Prop}, l.Nodup → (∀ v, v ∈ l → p v) → l.length ≤ sites G p
  | [], _, _, _ => Nat.zero_le _
  | a :: l, p, nd, h => by
    have ih := list_sites (l:=l) (p:=fun v => p v ∧ v ≠ a) (List.nodup_cons.1 nd).2 fun v m => ⟨h v (List.mem_cons_of_mem _ m),fun q => (List.nodup_cons.1 nd).1 (q ▸ m)⟩
    have := sites_drop (G:=G) (h a (List.mem_cons_self ..))
    simp only [List.length_cons]; omega

/-- One shared door. -/
structure Shared (G : Graph V) (r : V) (A : Board V) (e f w u : V) (μ : V → Nat) : Prop where
  nm : Nm r e f w u
  up : HasRootedUpper G r 1 G.order
  ew : G.adj e w
  fw : G.adj f w
  wr : G.adj w r
  away : ∀ x, μ x ≠ 0 → Op r [e,f,w,u] x ∧ ¬ G.adj x w ∧ ¬ G.adj x u ∧ ¬ G.adj x r
  ar : A r = 0
  aw : A w = 0
  zero : sites G (fun v => A v = 0 ∧ v ≠ r) ≤ 6
  spare : ∀ x, μ x ≠ 0 → ∃ ρ : V → Nat, 1 ≤ ρ x ∧ Bq G r A e f w u 0 0 2 0 0 ρ (fun _ => False)

namespace Shared
variable {e f w u : V} {μ : V → Nat}

theorem lane (S : Shared G r A e f w u μ) {x : V} (hx : μ x ≠ 0) : ¬ Way G (Op r [e,f,w,u]) r x := fun q => by
  obtain ⟨ρ,h1,h⟩ := S.spare x hx
  have := ((h.goO S.nm (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) q (fun v o => ⟨o,id⟩) Nm.or' (S.away x hx).1 (fun v o => by
    by_cases vx : v = x
    · subst vx; simp; omega
    · simp [vx]) (by names S.nm)).hop_wr S.nm S.wr 1 (by omega)).root S.nm
  omega

theorem ctw (S : Shared G r A e f w u μ) (a b c d k : Nat) : ct e f w u a b c d k w = c := by simp [ct,S.nm.ew.symm,S.nm.fw.symm]
theorem cte (S : Shared G r A e f w u μ) (a b c d k : Nat) : ct e f w u a b c d k e = a := by simp [ct]
theorem ctf (S : Shared G r A e f w u μ) (a b c d k : Nat) : ct e f w u a b c d k f = b := by simp [ct,S.nm.ef.symm]

/-- No unit reaches a solid site next to the door. -/
theorem solid_door (S : Shared G r A e f w u μ) {x q : V} (hx : μ x ≠ 0) (oq : Op r [e,f,w,u] q) (qw : G.adj q w) (aq : 1 ≤ A q) :
    ¬ Way G (Op r [e,f,w,u]) q x := fun way => by
  obtain ⟨ρ,h1,h⟩ := S.spare x hx
  have hx' := S.away x hx
  obtain ⟨D,l,d1,_,d3⟩ := h.goIn (ρ:=fun _ => 0) way (fun v o => ⟨o,id⟩) hx'.1 oq id (fun k => hx'.2.1 (k ▸ qw)) (fun v o => by
    by_cases vx : v = x
    · subst vx; simp; omega
    · simp [vx])
  have dw := d3 w Nm.ow; rw [S.ctw] at dw
  exact root_fork l S.wr (.inl rfl) S.nm.wr oq.1 (adj_ne qw) (adj_ne qw) aq (by omega) dw (fun k => absurd rfl k) (S:=fun _ => False) (.edge qw) fun v k => k.elim

/-- No unit has a solid way to the root. -/
theorem solid_root (S : Shared G r A e f w u μ) {x : V} {T : V → Prop} (hx : μ x ≠ 0) (hT : ∀ v, T v → 1 ≤ A v ∧ (Op r [e,f,w,u] v ∨ v = u)) : ¬ Way G T r x := fun way => by
  obtain ⟨ρ,h1,h⟩ := S.spare x hx
  have hx' := S.away x hx
  cases way with
  | edge k => exact hx'.2.2.2 k
  | @step _ c k tc way =>
    have oc : Op r [e,f,w,u] c := (hT c tc).2.resolve_right fun q => hx'.2.2.1 (q ▸ k)
    obtain ⟨D,l,d1,_,_⟩ := h.goIn (ρ:=fun _ => 0) (X:=fun _ => False) (.edge k) (fun v o => o.elim) hx'.1 oc id (adj_ne k) (fun v o => by
      by_cases vx : v = x
      · subst vx; simp; omega
      · simp [vx])
    exact root_fin l oc.1 (hT c tc).1 (by omega) way fun v t => ⟨(hT v t).1,fun q => by have := (hT v t).1; rw [q,S.ar] at this; omega⟩

/-- **The gate off one site.** -/
theorem gate (S : Shared G r A e f w u μ) (noe : ¬ Way G (Op r [e,f,w,u]) r e) (nof : ¬ Way G (Op r [e,f,w,u]) r f) {x d : V} (hx : μ x ≠ 0) (xd : x ≠ d) :
    Way G (fun v => Op r [e,f,w,u] v ∧ v ≠ d) w x ∨ (Way G (fun v => Op r [e,f,w,u] v ∧ v ≠ d) u x ∧ Way G (fun v => Op r [e,f,w,u] v ∧ v ≠ d) r u) := by
  have ox := (S.away x hx).1
  have nx := Nm.iff.1 ox
  have fix : ∀ {a b}, Way G (Op r [d,e,f,w,u]) b a → Way G (fun v => Op r [e,f,w,u] v ∧ v ≠ d) b a := fun q => q.mono fun v h => by
    unfold Op at h; simp at h; exact ⟨Nm.iff.2 (by grind),h.2.1⟩
  have all : ∀ {a b}, Way G (fun v => Op r [e,f,w,u] v ∧ v ≠ d) b a → Way G (Op r [e,f,w,u]) b a := fun q => q.mono fun _ h => h.1
  rcases gate_any S.up (l:=[d,e,f,w,u]) (by simp) nx.1 (by simp [nx,xd]) with q | ⟨z,zl,zr,q,q'⟩
  · exact absurd (all (fix q)) (S.lane hx)
  · by_cases zw : z = w
    · exact .inl (zw ▸ fix q)
    · by_cases zu : z = u
      · exact .inr ⟨zu ▸ fix q,zu ▸ fix q'⟩
      · by_cases ze : z = e
        · exact absurd (ze ▸ all (fix q')) noe
        · by_cases zf : z = f
          · exact absurd (zf ▸ all (fix q')) nof
          · exact absurd (way_join (all (fix q)) (Nm.iff.2 ⟨zr,ze,zf,zw,zu⟩) (all (fix q'))) (S.lane hx)

/-- A unit that reaches the door does so through a hole next to it. -/
theorem door_hole (S : Shared G r A e f w u μ) {x : V} {X : V → Prop} (hx : μ x ≠ 0) (hX : ∀ v, X v → Op r [e,f,w,u] v) (q : Way G X w x) :
    ∃ c, X c ∧ G.adj c w ∧ A c = 0 ∧ Way G X c x := by
  rcases last_site q with k | ⟨c,xc,cw,k⟩
  · exact absurd k (S.away x hx).2.1
  · exact ⟨c,xc,cw,Nat.eq_zero_of_not_pos fun a => S.solid_door hx (hX c xc) cw a (k.mono hX),k⟩

/-- No seven root-layer blanks. -/
theorem not_seven (S : Shared G r A e f w u μ) {l : List V} (nd : l.Nodup) (h : ∀ v, v ∈ l → A v = 0 ∧ v ≠ r) : l.length ≤ 6 :=
  Nat.le_trans (list_sites (G:=G) (p:=fun v => A v = 0 ∧ v ≠ r) nd h) S.zero

/-- Three holes fill the count: `u` and all other odd sites are solid. -/
theorem full (S : Shared G r A e f w u μ) (ae : A e = 0) (af : A f = 0) {a b c : V} (oa : Op r [e,f,w,u] a) (ob : Op r [e,f,w,u] b) (oc : Op r [e,f,w,u] c)
    (ha : A a = 0) (hb : A b = 0) (hc : A c = 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {v : V} (hv : Op r [e,f,w,u] v ∨ v = u) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) : 1 ≤ A v := by
  have N := S.nm
  apply Classical.byContradiction; intro no
  have oa := Nm.iff.1 oa; have ob := Nm.iff.1 ob; have oc := Nm.iff.1 oc
  have hv' : v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ w := by
    rcases hv with h | h
    · have := Nm.iff.1 h; grind
    · subst h; exact ⟨N.zr,N.ez.symm,N.fz.symm,N.wz.symm⟩
  have := S.not_seven (l:=[e,f,w,a,b,c,v]) (by
    have := N.ef; have := N.ew; have := N.fw
    simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]; grind) (by
    have := N.er; have := N.fr; have := N.wr; have := S.aw
    intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy; grind)
  simp at this

/-- **Two units on different holes win.** -/
theorem two_holes (S : Shared G r A e f w u μ) (noe : ¬ Way G (Op r [e,f,w,u]) r e) (nof : ¬ Way G (Op r [e,f,w,u]) r f) (ae : A e = 0) (af : A f = 0) {x y : V}
    (hx : μ x ≠ 0) (hy : μ y ≠ 0) (ax : A x = 0) (ay : A y = 0) (xy : x ≠ y) (way : Way G (Op r [e,f,w,u]) w x) : False := by
  obtain ⟨q,oq,qw,aq,_⟩ := S.door_hole hx (fun _ h => h) way
  have ox := S.away x hx; have oy := S.away y hy
  have xq : x ≠ q := fun k => ox.2.1 (k ▸ qw)
  have yq : y ≠ q := fun k => oy.2.1 (k ▸ qw)
  have solid : ∀ v, (Op r [e,f,w,u] v ∨ v = u) → v ≠ x → v ≠ y → v ≠ q → 1 ≤ A v := fun v h a b c => S.full ae af ox.1 oy.1 oq ax ay aq xy xq yq h a b c
  rcases S.gate noe nof hx xq with k | ⟨k1,k2⟩
  · obtain ⟨p,op,pw,ap,_⟩ := S.door_hole hx (fun _ h => h.1) k
    have := solid p (.inl op.1) (fun k => ox.2.1 (k ▸ pw)) (fun k => oy.2.1 (k ▸ pw)) op.2
    omega
  · have k : Way G (fun v => (Op r [e,f,w,u] v ∨ v = u) ∧ v ≠ q) r x :=
      way_join (k1.mono fun v h => ⟨.inl h.1,h.2⟩) ⟨.inr rfl,fun k => Nm.oz (k ▸ oq)⟩ (k2.mono fun v h => ⟨.inl h.1,h.2⟩)
    have fin : ∀ {t}, μ t ≠ 0 → ¬ Way G (fun v => ((Op r [e,f,w,u] v ∨ v = u) ∧ v ≠ q) ∧ ¬ (v = x ∨ v = y)) t r := fun {t} ht k =>
      S.solid_root ht (fun v h => ⟨solid v h.1.1 (fun q => h.2 (.inl q)) (fun q => h.2 (.inr q)) h.1.2,h.1.1⟩) k.rev
    rcases k.rev.meet (P:=fun v => v = x ∨ v = y) with k | ⟨t,ht,k⟩
    · exact fin hx k
    · rcases ht with rfl | rfl
      · exact fin hx k
      · exact fin hy k
end Shared
end Seven
#print axioms Seven.Shared.two_holes
