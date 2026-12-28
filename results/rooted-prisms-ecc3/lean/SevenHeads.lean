import SevenLines

/-! # Tight debts have different targets
    A *tight* source sends out exactly `(3 + in)/2`, so it has at least one arc in and two out.
    `heads`: in an acyclic flow with at most four sources, the tight ones have pairwise different targets, or there is one
    `Clash`: two of them send everything to one site `b`, and nothing at all is lost on the way to `b`.
    Any graph, no pebbles. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {m : Arcs V} {S T : V → Prop}

/-- Two tight sources that send everything to `b`. -/
structure Clash (G : Graph V) (m : Arcs V) (S : V → Prop) (x y b : V) : Prop where
  ne : x ≠ y
  xb : ∀ c, 0 < m x c → c = b
  yb : ∀ c, 0 < m y c → c = b
  x2 : outOf G m x = 2
  y2 : outOf G m y = 2
  four : into G m b = 4
  off : ¬ S b
  only : ∀ a, 0 < m a b → a = x ∨ a = y
  all : ∀ s, S s → PathTo m s b
  thin : ∀ c, PathTo m c b → into G m c ≤ 1

theorem only_four (h : sites G S ≤ 4) {a b c d : V} (sa : S a) (sb : S b) (sc : S c) (sd : S d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∀ v, S v → v = a ∨ v = b ∨ v = c ∨ v = d := by
  intro v sv
  apply Classical.byContradiction; intro no
  have h1 := sites_drop (G:=G) (p:=S) sa
  have h2 := sites_drop (G:=G) (p:=fun v => S v ∧ v ≠ a) (a:=b) ⟨sb,ab.symm⟩
  have h3 := sites_drop (G:=G) (p:=fun v => (S v ∧ v ≠ a) ∧ v ≠ b) (a:=c) ⟨⟨sc,ac.symm⟩,bc.symm⟩
  have h4 := sites_drop (G:=G) (p:=fun v => ((S v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) (a:=d) ⟨⟨⟨sd,ad.symm⟩,bd.symm⟩,cd.symm⟩
  have h5 := sites_drop (G:=G) (p:=fun v => (((S v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) ∧ v ≠ d) (a:=v)
    ⟨⟨⟨⟨sv,fun q => no (.inl q)⟩,fun q => no (.inr (.inl q))⟩,fun q => no (.inr (.inr (.inl q)))⟩,
      fun q => no (.inr (.inr (.inr q)))⟩
  omega

theorem two_into {e x y : V} (n : x ≠ y) : m x e + m y e ≤ into G m e := by
  have le : total G.verts (fun u => (if u = x then m x e else 0) + (if u = y then m y e else 0)) ≤ into G m e := by
    refine total_le_total fun u _ => ?_
    by_cases a : u = x
    · subst a; simp only [if_true,if_neg n]; omega
    by_cases b : u = y
    · subst b; simp only [if_true,if_neg n.symm]; omega
    · simp only [if_neg a,if_neg b]; omega
  rw [total_add,total_ite_eq G.nodup (G.complete x),total_ite_eq G.nodup (G.complete y)] at le
  exact le

/-- Two tight sources without different targets clash. -/
theorem clash_of (F : Four G r m S) {x y : V} (ne : x ≠ y) (tx : 2 * outOf G m x = 3 + into G m x)
    (ty : 2 * outOf G m y = 3 + into G m y) (same : ∀ c c', 0 < m x c → 0 < m y c' → c = c') : ∃ b, Clash G m S x y b := by
  obtain ⟨b,hb⟩ := of_out (show 0 < outOf G m y by omega)
  obtain ⟨c,hc⟩ := of_out (show 0 < outOf G m x by omega)
  have xb : ∀ c, 0 < m x c → c = b := fun c h => same c b h hb
  have yb : ∀ c', 0 < m y c' → c' = b := fun c' h => (same c c' hc h).symm.trans (xb c hc)
  have ox := out_one (G:=G) xb
  have oy := out_one (G:=G) yb
  have two := two_into (G:=G) (m:=m) (e:=b) ne
  obtain ⟨one,thin⟩ := F.one_in b
  have le : sites G (fun v => PathTo m v b ∧ S v) ≤ sites G S := sites_mono fun v h => h.2
  have four := F.four
  have off : ¬ S b := by
    intro s
    have d := sites_drop (G:=G) (p:=S) s
    have : sites G (fun v => PathTo m v b ∧ S v) ≤ sites G (fun v => S v ∧ v ≠ b) :=
      sites_mono fun v h => ⟨h.2,fun q => by have p := h.1; rw [q] at p; exact PathTo.irrefl F.src p⟩
    omega
  refine ⟨b,ne,xb,yb,by omega,by omega,by omega,off,?_,?_,?_⟩
  · intro a ha
    apply Classical.byContradiction; intro no
    have := three_into (G:=G) (m:=m) (e:=b) (x:=x) (x':=y) (z:=a) ne (fun q => no (.inl q.symm)) (fun q => no (.inr q.symm))
    omega
  · intro s hs
    exact (sites_full (G:=G) (p:=fun v => PathTo m v b ∧ S v) (q:=S) (fun v h => h.2) (by omega) s hs).1
  · intro c p
    apply Classical.byContradiction; intro no
    have := thin c p (by omega)
    omega

/-- **Different targets, or one clash.** -/
theorem heads (F : Four G r m S) (ht : ∀ v, T v → S v ∧ 2 * outOf G m v = 3 + into G m v) :
    (∃ β : V → V, (∀ x, T x → 0 < m x (β x)) ∧ ∀ x y, T x → T y → β x = β y → x = y) ∨
    ∃ x y b, T x ∧ T y ∧ Clash G m S x y b ∧
      ∀ w w', T w → T w' → w ≠ x → w ≠ y → w' ≠ x → w' ≠ y → w = w' := by
  classical
  have cyc : ∀ {a}, PathTo m a a → False := fun p => PathTo.irrefl F.src p
  by_cases e1 : ∃ x, T x
  · obtain ⟨x1,t1,f1⟩ := first_of (m:=m) (G:=G) F.src e1
    have k1 := ht x1 t1
    -- a source that is not tight comes before `x1`
    obtain ⟨u,pu,su⟩ : ∃ u, PathTo m u x1 ∧ S u := by
      have := (F.one_in x1).1
      exact sites_some (G:=G) (p:=fun v => PathTo m v x1 ∧ S v) (by omega)
    have tu : ¬ T u := fun t => f1 u t pu
    obtain ⟨h1,g1⟩ := of_out (show 0 < outOf G m x1 by omega)
    by_cases e2 : ∃ x, T x ∧ x ≠ x1
    · obtain ⟨x2,⟨t2,n2⟩,f2⟩ := first_of (m:=m) (G:=G) (T:=fun x => T x ∧ x ≠ x1) F.src e2
      have k2 := ht x2 t2
      by_cases e3 : ∃ x, (T x ∧ x ≠ x1) ∧ x ≠ x2
      · obtain ⟨x3,⟨⟨t3,n3⟩,n3'⟩,f3⟩ := first_of (m:=m) (G:=G) (T:=fun x => (T x ∧ x ≠ x1) ∧ x ≠ x2) F.src e3
        have k3 := ht x3 t3
        have un : ∀ {x}, T x → u ≠ x := fun t q => tu (q ▸ t)
        have only := only_four F.four su k1.1 k2.1 k3.1 (un t1) (un t2) (un t3) n2.symm n3.symm n3'.symm
        have alone : ∀ v, T v → v = x1 ∨ v = x2 ∨ v = x3 := fun v tv =>
          (only v (ht v tv).1).resolve_left fun q => tu (q ▸ tv)
        -- only `u` cannot feed two of them
        have feed : ∀ {s t : V}, s ≠ t → ¬ PathTo m s t → ¬ PathTo m t s → 1 ≤ into G m s → 1 ≤ into G m t →
            (∀ v, v = x1 ∨ v = x2 ∨ v = x3 → ¬ PathTo m v s ∧ ¬ PathTo m v t) → False := by
          intro s t ne st ts a b no
          have h := F.two_in ne st ts
          have : sites G (fun v => (PathTo m v s ∨ PathTo m v t) ∧ S v) ≤ sites G (fun v => v = u) :=
            sites_mono fun v q => (only v q.2).resolve_right fun c => q.1.elim (no v c).1 (no v c).2
          rw [sites_eq] at this; omega
        have p12 : PathTo m x1 x2 := by
          apply Classical.byContradiction; intro no
          refine feed n2.symm no (f1 x2 t2) (by omega) (by omega) fun v c => ?_
          rcases c with c | c | c <;> subst c
          · exact ⟨fun p => cyc p,no⟩
          · exact ⟨f1 _ t2,fun p => cyc p⟩
          · exact ⟨f1 _ t3,f2 _ ⟨t3,n3⟩⟩
        obtain ⟨b1,m1,l1⟩ := p12.first
        have build : ∀ b2 b3, 0 < m x2 b2 → 0 < m x3 b3 → b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
            ∃ β : V → V, (∀ x, T x → 0 < m x (β x)) ∧ ∀ x y, T x → T y → β x = β y → x = y := by
          intro b2 b3 m2 m3 d12 d13 d23
          refine ⟨fun v => if v = x1 then b1 else if v = x2 then b2 else b3,fun x tx => ?_,fun x y tx ty => ?_⟩
          · rcases alone x tx with c | c | c <;> subst c
            · simp only [if_true]; exact m1
            · simp only [if_neg n2,if_true]; exact m2
            · simp only [if_neg n3,if_neg n3']; exact m3
          · rcases alone x tx with c | c | c <;> rcases alone y ty with c' | c' | c' <;> subst c <;> subst c' <;>
              simp only [if_true,if_neg n2,if_neg n3,if_neg n3'] <;> intro q
            all_goals first | trivial | rfl | exact absurd q d12 | exact absurd q d13 | exact absurd q d23 | exact absurd q.symm d12 | exact absurd q.symm d13 | exact absurd q.symm d23
        -- an arc back to `b1` closes a cycle
        have back : ∀ {a}, 0 < m a b1 → PathTo m a x2 := fun {a} h => by
          rcases l1 with q | q
          · rw [q] at h; exact .edge h
          · exact .step h q
        by_cases p23 : PathTo m x2 x3
        · obtain ⟨b2,m2,l2⟩ := p23.first
          obtain ⟨b3,m3⟩ := of_out (show 0 < outOf G m x3 by omega)
          refine .inl (build b2 b3 m2 m3 ?_ ?_ ?_)
          · intro q; exact cyc (back (q ▸ m2))
          · intro q; exact f2 x3 ⟨t3,n3⟩ (back (q ▸ m3))
          · intro q
            rcases l2 with w | w
            · rw [← q,w] at m3; exact cyc (.edge m3)
            · rw [← q] at m3; exact cyc (.step m3 w)
        · by_cases dif : ∃ b2 b3, 0 < m x2 b2 ∧ 0 < m x3 b3 ∧ b2 ≠ b3
          · obtain ⟨b2,b3,m2,m3,d⟩ := dif
            refine .inl (build b2 b3 m2 m3 ?_ ?_ d)
            · intro q; exact cyc (back (q ▸ m2))
            · intro q; exact f2 x3 ⟨t3,n3⟩ (back (q ▸ m3))
          · obtain ⟨b,C⟩ := clash_of F n3'.symm k2.2 k3.2 fun c c' h h' =>
              Classical.byContradiction fun q => dif ⟨c,c',h,h',q⟩
            refine .inr ⟨x2,x3,b,t2,t3,C,fun w w' tw tw' a a' c c' => ?_⟩
            have q := (alone w tw).resolve_right fun k => k.elim a a'
            have q' := (alone w' tw').resolve_right fun k => k.elim c c'
            rw [q,q']
      · have alone : ∀ v, T v → v = x1 ∨ v = x2 := fun v tv => by
          by_cases a : v = x1
          · exact .inl a
          · exact .inr (Classical.byContradiction fun b => e3 ⟨v,⟨tv,a⟩,b⟩)
        by_cases dif : ∃ b1 b2, 0 < m x1 b1 ∧ 0 < m x2 b2 ∧ b1 ≠ b2
        · obtain ⟨b1,b2,m1,m2,d⟩ := dif
          refine .inl ⟨fun v => if v = x1 then b1 else b2,fun x tx => ?_,fun x y tx ty => ?_⟩
          · rcases alone x tx with c | c <;> subst c
            · simp only [if_true]; exact m1
            · simp only [if_neg n2]; exact m2
          · rcases alone x tx with c | c <;> rcases alone y ty with c' | c' <;> subst c <;> subst c' <;>
              simp only [if_true,if_neg n2] <;> intro q
            all_goals first | trivial | rfl | exact absurd q d | exact absurd q.symm d
        · obtain ⟨b,C⟩ := clash_of F n2.symm k1.2 k2.2 fun c c' h h' =>
            Classical.byContradiction fun q => dif ⟨c,c',h,h',q⟩
          exact .inr ⟨x1,x2,b,t1,t2,C,fun w w' tw _ a a' _ _ => ((alone w tw).elim a a').elim⟩
    · have alone : ∀ v, T v → v = x1 := fun v tv => Classical.byContradiction fun a => e2 ⟨v,tv,a⟩
      exact .inl ⟨fun _ => h1,fun x tx => by rw [alone x tx]; exact g1,fun x y tx ty _ => by rw [alone x tx,alone y ty]⟩
  · exact .inl ⟨id,fun x tx => (e1 ⟨x,tx⟩).elim,fun x _ tx => (e1 ⟨x,tx⟩).elim⟩
end Seven
#print axioms Seven.heads
