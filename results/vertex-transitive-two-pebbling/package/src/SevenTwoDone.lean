import SevenTwoLow

/-! # Weight two, `e` not joined to the root: closed
    `back_flow`: two units next to `e` can raise `x1` and `g` by one each. `two_unjoined`: the board wins. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- Two sites with at most one each and two in all. -/
theorem at_two {a b : V} (ab : a ≠ b) {d : ∀ v : V, Decidable (v = a ∨ v = b)} {i : V → Nat} (ha : i a ≤ 1) (hb : i b ≤ 1)
    (sum : total G.verts (fun v => @ite Nat (v = a ∨ v = b) (d v) (i v) 0) = 2) : i a = 1 ∧ i b = 1 := by
  have s : total G.verts (fun v => (if v = a then i a else 0) + if v = b then i b else 0) = 2 := by
    refine Eq.trans (total_congr fun v _ => ?_) sum
    by_cases va : v = a
    · subst va; simp only [true_or,if_true,if_neg ab]; omega
    · by_cases vb : v = b
      · subst vb; simp only [or_true,if_true,if_neg va]; omega
      · simp only [va,vb,or_self,if_false]
  rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at s
  omega

namespace FarCtx
variable {c : Connected G} {e f g h x1 x2 y : V}

open Classical in
/-- **Two units next to `e` raise `x1` and `g`.** Sites in `K`, a set apart from the pairs next to `e`, keep their pebbles. -/
theorem back_flow (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (bf0 : B f = 0) {t : V} (nt : Ne G B e t) (cut : ¬ Way G (fun v => Md B y v ∧ v ≠ t) g x1) {K : V → Prop}
    (hK : ∀ t, Ne G B e t → ∀ v, Md B y v → (v = t ∨ Way G (Md B y) v t) → ¬ K v) :
    ∃ B' : Board V, ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧ B' x1 = B x1 + 1 ∧ B' g = 1 ∧
      2 ≤ total G.verts (fun t => if Ne G B e t then B' t / 2 else 0) ∧ (∀ v, v ≠ x1 → v ≠ g → ¬ Ne G B e v → B v / 2 ≤ B' v / 2) ∧
      ∀ v, (¬ Md B y v ∨ K v) → ¬ Ne G B e v → v ≠ x1 → v ≠ g → B' v = B v := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega⟩
  have xg := (oh T.odd1).1
  have mg : ¬ Md B y g := fun k => (oh k.1).1 rfl
  have nf : ∀ {t}, Ne G B e t → t ≠ f := fun nt q => by have := nt.1; rw [q] at this; omega
  have mt : ∀ {t}, Ne G B e t → Md B y t := fun nt => ⟨ctx.near_or_f T nt (nf nt),(NN nt).1⟩
  obtain ⟨t',nt',un⟩ := other_unit (k:=2) w4 nt
  have wx := ctx.x_to_g T w4 noe
  obtain ⟨B1,i,l1,u1,s1,k1,sum⟩ := flow_two ctx.L.s.bad (a:=t) (b:=t') (Pass:=fun v => Md B y v ∧ ¬ K v) (Sink:=fun v => v = x1 ∨ v = g) (cs:=fun _ => 1)
    un (fun v k => k.1.1) (fun v k => by
      rcases k with k | k
      · subst k; exact ⟨(NN nt).2.1.symm,(NN nt').2.1.symm,(oh T.odd1).2,Nat.le_refl _⟩
      · subst k; exact ⟨(NN nt).2.2.2.2.2.1.symm,(NN nt').2.2.2.2.2.1.symm,ctx.gr',Nat.le_refl _⟩) br
    (fun z zt _ => by
      obtain ⟨s,hs,sz,w⟩ := both_ways mg xg wx cut z
      exact ⟨s,hs,sz,(Way.keep2 w).mono fun v k => ⟨⟨k.1.1,hK t nt v k.1.1 (.inr (k.2.rev.mono fun _ j => j.1))⟩,k.1.2⟩⟩)
    ⟨g,.inr rfl,(Way.keep2 (ctx.near_g T w4 noe nt')).mono fun v k => ⟨k.1,hK t' nt' v k.1 (.inr k.2.rev)⟩⟩
  obtain ⟨i1,i2⟩ := at_two xg (k1 x1 (.inl rfl)).1 (k1 g (.inr rfl)).1 sum
  refine ⟨B1,l1,by rw [(k1 x1 (.inl rfl)).2,i1],by rw [(k1 g (.inr rfl)).2,i2,ctx.bg0],?_,fun v a b n => ?_,fun v k n a b => ?_⟩
  · have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B1 v / 2) (a:=t) (b:=t') fun v k =>
      u1 v fun q => q.elim (NN k).2.1 (NN k).2.2.2.2.2.1
    omega
  · have := u1 v (fun q => q.elim a b)
    have e1 : single t 1 v = 0 := if_neg fun q => n (by rw [q]; exact nt)
    have e2 : single t' 1 v = 0 := if_neg fun q => n (by rw [q]; exact nt')
    omega
  · exact s1 v (fun j => k.elim (fun q => q j.1) fun q => j.2 q) (fun q => q.elim a b) (fun q => n (by rw [q]; exact nt)) fun q => n (by rw [q]; exact nt')

open Classical in
/-- A walk without holes from `f` to `g` avoids both away units. -/
theorem fg_avoid (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (way : Way G (Sd A B y) g f) : Way G (fun v => Sd A B y v ∧ v ≠ x1 ∧ v ≠ x2) g f := by
  rcases meet_at x1 way.rev with q | q
  · rcases meet_at x2 q with p | p
    · exact (p.mono fun _ k => ⟨k.1.1,k.1.2,k.2⟩).rev
    · exact (ctx.win_solid T.symm w4 (p.mono fun _ k => .inl k.1.1).rev).elim
  · exact (ctx.win_solid T w4 (q.mono fun _ k => .inl k.1).rev).elim

open Classical in
/-- Both away units on two solid sites: they meet at `f`. -/
theorem win_pair (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (n12 : x1 ≠ x2) (a1 : 1 ≤ A x1) (a2 : 1 ≤ A x2) (way : Way G (Sd A B y) g f) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have p1 := T.a1.1; have p2 := T.a2.1
  have x1f := adj_ne T.f1; have x2f := adj_ne T.f2
  have xr : x1 ≠ r ∧ x2 ≠ r := ⟨fun q => by rw [q,br] at p1; omega,fun q => by rw [q,br] at p2; omega⟩
  let w : V → Nat := fun v => single x1 1 v + single x2 1 v
  have w1 : w x1 = 1 := by simp only [w,single,if_true,if_neg n12]
  have w2 : w x2 = 1 := by simp only [w,single,if_true,if_neg n12.symm]
  have w0 : ∀ v, v ≠ x1 → v ≠ x2 → w v = 0 := fun v a b => by simp only [w,single,if_neg a,if_neg b]
  have l1 := lifts ctx.L.s.bad (w:=w) fun v => by
    by_cases v1 : v = x1
    · rw [v1,w1]; omega
    · by_cases v2 : v = x2
      · rw [v2,w2]; omega
      · rw [w0 v v1 v2]; omega
  have l2 := fun q => l1 (hop0 T.f1 (by show 2 ≤ A x1 + w x1; omega) q)
  have l3 := fun q => l2 (hop0 T.f2 (by show 2 ≤ hop (fun v => A v + w v) x1 f x2; simp only [hop,if_neg n12.symm,if_neg x2f]; omega) q)
  refine ctx.finish_near T l3 (by show B r - 2 * w r = 0; rw [br]; omega) ?_ (w:=fun _ => 0) (fun v => Nat.zero_le _) rfl (s:=f) ?_ ctx.gf.symm ctx.C.fr
    ((ctx.fg_avoid T w4 way).mono fun v k => ?_) (k:=4) (Nat.le_trans (Nat.le_of_eq w4.symm) (near_left0 fun t nt => ?_)) (by omega)
  · simp only [hop,if_neg xr.1.symm,if_neg xr.2.symm,if_neg ctx.C.fr.symm,w0 r xr.1.symm xr.2.symm]; exact ctx.L.s.ar
  · simp only [hop,if_neg x1f.symm,if_neg x2f.symm,if_true]; omega
  · have vf : v ≠ f := fun q => by have := k.1.1.1; have := ctx.C.ef; rw [q] at *; omega
    have := k.1.2
    simp only [hop,if_neg k.2.1,if_neg k.2.2,if_neg vf]; omega
  · show B t / 2 ≤ (B t - 2 * w t) / 2 - 0
    rw [w0 t (NN nt).2.1 (NN nt).2.2.1]; omega

open Classical in
/-- `f` holds one unit, `x1` is solid. -/
theorem win_f1 (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (bf : 2 ≤ B f) (a1 : 1 ≤ A x1) (way : Way G (Sd A B y) g f) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have ef := ctx.C.ef
  have p1 := T.a1.1; have p2 := T.a2.1
  have x1f := adj_ne T.f1; have x2f := adj_ne T.f2
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r ∧ v ≠ f := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega,
    fun q => by rw [q] at o; omega⟩
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Md B y) (fun v k => k.1) br (oh T.odd2).1 p2 (ctx.x_to_g T.symm w4 noe)
  have bx : 2 ≤ B1 x1 := by
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · rw [q,c1,← q]; omega
    · have := u1 x1 n; omega
  have b1f : B1 f = B f := s1 f x2f.symm ctx.gf.symm fun k => (oh k.1).2.2 rfl
  have b1r : B1 r = 0 := by rw [s1 r (oh T.odd2).2.1.symm ctx.gr'.symm fun k => (oh k.1).2.1 rfl]; exact br
  have w0 : ∀ v, v ≠ x1 → single x1 1 v = 0 := fun v a => if_neg a
  have w1 : single x1 1 x1 = 1 := if_pos rfl
  have l2 := lifts l1 (w:=single x1 1) fun v => by
    by_cases v1 : v = x1
    · rw [v1,w1]; omega
    · rw [w0 v v1]; omega
  have l3 := fun q => l2 (hop0 T.f1 (by show 2 ≤ A x1 + single x1 1 x1; omega) q)
  refine ctx.finish_near T l3 (by show B1 r - 2 * single x1 1 r = 0; omega) ?_ (w:=single f 1) (fun v => ?_) (if_neg ctx.gf) (s:=f) ?_ ctx.gf.symm ctx.C.fr
    ((ctx.fg_avoid T w4 way).mono fun v k => ?_) (k:=3) ?_ ?_
  · simp only [hop,if_neg (oh T.odd1).2.1.symm,if_neg ctx.C.fr.symm]; rw [w0 r (oh T.odd1).2.1.symm]; exact ctx.L.s.ar
  · by_cases vf : v = f
    · rw [vf]; have : single f 1 f = 1 := if_pos rfl
      rw [this,w0 f x1f.symm]; omega
    · have : single f 1 v = 0 := if_neg vf
      rw [this]; omega
  · have : single f 1 f = 1 := if_pos rfl
    simp only [hop,if_neg x1f.symm,if_true]; omega
  · have := k.1.2
    simp only [hop,if_neg k.2.1,if_neg (oh k.1.1.1).2.2]; omega
  · have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => (B1 v - 2 * single x1 1 v) / 2 - single f 1 v) (a:=f) fun v nv => by
      have := u1 v (NN nv).2.2.1
      have := w0 v (NN nv).2.1
      omega
    omega
  · have := w0 g (oh T.odd1).1.symm
    show 4 ≤ 2 * (B1 g - 2 * single x1 1 g) + 3; omega

open Classical in
/-- `f` holds one unit and both away units sit at one site. -/
theorem win_f2 (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (b5 : B x1 = 5) {t : V} (nt : Ne G B e t) (tf : t ≠ f) (bf : 2 ≤ B f) (way : Way G (Sd A B y) g f) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have ef := ctx.C.ef
  have x1f := adj_ne T.f1
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r ∧ v ≠ f := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega,
    fun q => by rw [q] at o; omega⟩
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Md B y) (fun v k => k.1) br (NN nt).2.2.2.2.2.1 nt.1 (ctx.near_g T w4 noe nt)
  have bx := u1 x1 (NN nt).2.1.symm
  have b1f : B1 f = B f := s1 f tf.symm ctx.gf.symm fun k => (oh k.1).2.2 rfl
  have b1r : B1 r = 0 := by rw [s1 r (NN nt).2.2.2.2.1.symm ctx.gr'.symm fun k => (oh k.1).2.1 rfl]; exact br
  have w0 : ∀ v, v ≠ x1 → single x1 2 v = 0 := fun v a => if_neg a
  have w1 : single x1 2 x1 = 2 := if_pos rfl
  have l2 := lifts l1 (w:=single x1 2) fun v => by
    by_cases v1 : v = x1
    · rw [v1,w1]; omega
    · rw [w0 v v1]; omega
  have l3 := fun q => l2 (hop0 T.f1 (by show 2 ≤ A x1 + single x1 2 x1; omega) q)
  refine ctx.finish_near T l3 (by show B1 r - 2 * single x1 2 r = 0; omega) ?_ (w:=single f 1) (fun v => ?_) (if_neg ctx.gf) (s:=f) ?_ ctx.gf.symm ctx.C.fr
    ((ctx.fg_avoid T w4 way).mono fun v k => ?_) (k:=2) ?_ ?_
  · simp only [hop,if_neg (oh T.odd1).2.1.symm,if_neg ctx.C.fr.symm]; rw [w0 r (oh T.odd1).2.1.symm]; exact ctx.L.s.ar
  · by_cases vf : v = f
    · rw [vf]; have : single f 1 f = 1 := if_pos rfl
      rw [this,w0 f x1f.symm]; omega
    · have : single f 1 v = 0 := if_neg vf
      rw [this]; omega
  · have : single f 1 f = 1 := if_pos rfl
    simp only [hop,if_neg x1f.symm,if_true]; omega
  · have := k.1.2
    simp only [hop,if_neg k.2.1,if_neg (oh k.1.1.1).2.2]; omega
  · have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => (B1 v - 2 * single x1 2 v) / 2 - single f 1 v) (a:=f) (b:=t) fun v nv => by
      have := w0 v (NN nv).2.1
      by_cases vt : v = t
      · have e1 : single t 1 v = 1 := if_pos vt
        have : B1 v = B v - 2 := by rw [vt]; exact c1
        omega
      · have := u1 v vt; omega
    omega
  · have := w0 g (oh T.odd1).1.symm
    show 4 ≤ 2 * (B1 g - 2 * single x1 2 g) + 2; omega

open Classical in
/-- `x1` is solid, and one site next to `e` cuts `x2` off `g`. -/
theorem win_back0 (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (bf0 : B f = 0) (a1 : 1 ≤ A x1) {t : V} (nt : Ne G B e t) (cut : ¬ Way G (fun v => Md B y v ∧ v ≠ t) g x2)
    (way : Way G (Sd A B y) g f) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have x1f := adj_ne T.f1; have x2f := adj_ne T.f2
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r ∧ v ≠ f := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega,
    fun q => by rw [q] at o; omega⟩
  obtain ⟨B1,l1,b2,bg,near,u1,s1⟩ := ctx.back_flow T.symm w4 noe bf0 nt cut (K:=fun _ => False) (fun _ _ _ _ _ k => k)
  have nx1 : ¬ Ne G B e x1 := fun q => T.a1.2.1 q.2
  have b1r : B1 r = 0 := by rw [s1 r (.inl fun k => (oh k.1).2.1 rfl) (fun q => (NN q).2.2.2.2.1 rfl) (oh T.odd2).2.1.symm ctx.gr'.symm]; exact br
  let w : V → Nat := fun v => single x1 1 v + single x2 2 v
  have w0 : ∀ v, v ≠ x1 → v ≠ x2 → w v = 0 := fun v a b => by simp only [w,single,if_neg a,if_neg b]
  have l2 := lifts l1 (w:=w) fun v => by
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · by_cases v1 : v = x1
      · have : w v = 3 := by simp only [w,single,if_pos v1,if_pos (v1.trans q)]
        rw [this,v1,q,b2,← q]; omega
      · rw [w0 v v1 (fun k => v1 (k.trans q.symm))]; omega
    · by_cases v1 : v = x1
      · have : w v = 1 := by simp only [w,single,if_pos v1,if_neg (v1 ▸ n : v ≠ x2)]
        have := u1 x1 n (oh T.odd1).1 nx1
        rw [v1] at *; omega
      · by_cases v2 : v = x2
        · have : w v = 2 := by simp only [w,single,if_neg v1,if_pos v2]
          rw [this,v2,b2]; omega
        · rw [w0 v v1 v2]; omega
  have wx1 : 1 ≤ w x1 := by simp only [w,single,if_true]; omega
  have l3 := fun q => l2 (hop0 T.f1 (by show 2 ≤ A x1 + w x1; omega) q)
  refine ctx.finish_near T l3 (by show B1 r - 2 * w r = 0; omega) ?_ (w:=fun _ => 0) (fun v => Nat.zero_le _) rfl (s:=x2) ?_ (oh T.odd2).1 (oh T.odd2).2.1
    (way_join (.edge T.f2) ?_ ((ctx.fg_avoid T w4 way).mono fun v k => ?_)) (k:=2) (Nat.le_trans near (near_left0 fun t nt => ?_)) ?_
  · simp only [hop,if_neg (oh T.odd1).2.1.symm,if_neg ctx.C.fr.symm]; rw [w0 r (oh T.odd1).2.1.symm (oh T.odd2).2.1.symm]; exact ctx.L.s.ar
  · by_cases q : x2 = x1
    · have : w x1 = 3 := by simp only [w,single,if_true,if_pos q.symm]
      rw [q]; simp only [hop,if_true]; omega
    · have : w x2 = 2 := by simp only [w,single,if_true,if_neg q]
      simp only [hop,if_neg q,if_neg x2f]; omega
  · simp only [hop,if_neg x1f.symm,if_true]; omega
  · have := k.1.2
    simp only [hop,if_neg k.2.1,if_neg (oh k.1.1.1).2.2]; omega
  · show B1 t / 2 ≤ (B1 t - 2 * w t) / 2 - 0
    rw [w0 t (NN nt).2.1 (NN nt).2.2.1]; omega
  · show 4 ≤ 2 * (B1 g - 2 * w g) + 2
    rw [w0 g (oh T.odd1).1.symm (oh T.odd2).1.symm]; omega

open Classical in
/-- `f` is solid, `x1` is solid, the hole `q` between `f` and `g` is apart from all pairs, and one site next to `e` cuts `x1` off `g`. -/
theorem win_back1 (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (bf0 : B f = 0) (af : 1 ≤ A f) (a1 : 1 ≤ A x1) {t : V} (nt : Ne G B e t) (cut : ¬ Way G (fun v => Md B y v ∧ v ≠ t) g x1)
    {q : V} (mq : Md B y q) (qf : Way G (Sd A B y) q f) (gq : Way G (Sd A B y) g q) (nq : ∀ t, Ne G B e t → t ≠ q ∧ ¬ Way G (Md B y) q t)
    (q1 : q ≠ x1) (q2 : q ≠ x2) (n1 : ¬ Way G (Ov B) q x1) (n2 : ¬ Way G (Ov B) q x2) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have p1 := T.a1.1; have p2 := T.a2.1
  have x1f := adj_ne T.f1; have x2f := adj_ne T.f2
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r ∧ v ≠ f := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega,
    fun q => by rw [q] at o; omega⟩
  obtain ⟨B1,l1,b1,bg,near,u1,s1⟩ := ctx.back_flow T w4 noe bf0 nt cut (K:=fun v => v = q ∨ Way G (Md B y) q v) fun t nt v mv k j => by
    rcases j with j | j
    · subst j
      rcases k with k | k
      · exact (nq t nt).1 k.symm
      · exact (nq t nt).2 k
    · rcases k with k | k
      · subst k; exact (nq v nt).2 j
      · exact (nq t nt).2 (way_join k mv j)
  have nx2 : ¬ Ne G B e x2 := fun q => T.a2.2.1 q.2
  have nK : ∀ {v}, (v = q ∨ Way G (Md B y) q v) → ¬ Ne G B e v ∧ v ≠ x1 ∧ v ≠ x2 := fun {v} k => by
    refine ⟨fun nv => ?_,fun j => ?_,fun j => ?_⟩
    · rcases k with k | k
      · exact (nq v nv).1 k
      · exact (nq v nv).2 k
    · rcases k with k | k
      · exact q1 (k.symm.trans j)
      · exact n1 (j ▸ k.mono fun _ k => k.1)
    · rcases k with k | k
      · exact q2 (k.symm.trans j)
      · exact n2 (j ▸ k.mono fun _ k => k.1)
  have b1r : B1 r = 0 := by rw [s1 r (.inl fun k => (oh k.1).2.1 rfl) (fun q => (NN q).2.2.2.2.1 rfl) (oh T.odd1).2.1.symm ctx.gr'.symm]; exact br
  have w0 : ∀ v, v ≠ x1 → single x1 1 v = 0 := fun v a => if_neg a
  have w1 : single x1 1 x1 = 1 := if_pos rfl
  have l2 := lifts l1 (w:=single x1 1) fun v => by
    by_cases v1 : v = x1
    · rw [v1,w1]; omega
    · rw [w0 v v1]; omega
  let D : Board V := fun v => B1 v - 2 * single x1 1 v
  have D1 : D x1 = B x1 - 1 := by show B1 x1 - 2 * single x1 1 x1 = _; omega
  have D0 : ∀ v, v ≠ x1 → D v = B1 v := fun v a => by show B1 v - 2 * single x1 1 v = _; rw [w0 v a]; omega
  have l3 : ¬ Solves (Cart G K2Graph) (two (fun v => A v + single x1 1 v) (hop D x1 f)) (r,0) := fun q => l2 (hop1 T.f1 (by show 2 ≤ D x1; have := T.odd1; omega) q)
  have px2 : 2 ≤ hop D x1 f x2 := by
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · rw [← q]; simp only [hop,if_true]; omega
    · have := u1 x2 n.symm (oh T.odd2).1 nx2
      simp only [hop,if_neg n.symm,if_neg x2f]; rw [D0 x2 n.symm]; omega
  have l4 := fun q => l3 (hop1 T.f2 px2 q)
  let E : Board V := hop (hop D x1 f) x2 f
  have E0 : ∀ v, v ≠ x1 → v ≠ x2 → v ≠ f → E v = B1 v := fun v a b d => by
    show hop (hop D x1 f) x2 f v = _
    simp only [hop,if_neg a,if_neg b,if_neg d]; exact D0 v a
  have Ef : 2 ≤ E f := by show 2 ≤ hop (hop D x1 f) x2 f f; simp only [hop,if_neg x2f.symm,if_neg x1f.symm,if_true]; omega
  have keepB : ∀ {v}, Md B y v → (v = q ∨ Way G (Md B y) q v) → E v = B v := fun {v} m k => by
    rw [E0 v (nK k).2.1 (nK k).2.2 (oh m.1).2.2]; exact s1 v (.inr k) (nK k).1 (nK k).2.1 (oh m.1).1
  have Er : E r = 0 := by rw [E0 r (oh T.odd1).2.1.symm (oh T.odd2).2.1.symm ctx.C.fr.symm]; exact b1r
  obtain ⟨F,l5,cF,dF,uF,sF⟩ := push_unit (B:=E) l4 (S:=fun v => Sd A B y v ∧ Way G (Sd A B y) q v) (fun v k => by
    rw [keepB k.1.1 (.inr (k.2.mono fun _ k => k.1))]; exact k.1.1.1) Er (oh mq.1).2.2.symm Ef qf.keep
  have Fq : 2 ≤ F q := by rw [dF,keepB mq (.inl rfl)]; have := mq.1; omega
  have e1 : single q 1 q = 1 := if_pos rfl
  refine ctx.finish_near T l5 (by
      rw [sF r ctx.C.fr.symm (oh mq.1).2.1.symm fun k => (oh k.1.1.1).2.1 rfl]; exact Er) (by
      show A r + single x1 1 r = 0; rw [w0 r (oh T.odd1).2.1.symm]; exact ctx.L.s.ar) (w:=single q 1) (fun v => ?_) (if_neg (oh mq.1).1.symm) (s:=x1)
    (by show 2 ≤ A x1 + single x1 1 x1 + single q 1 x1; omega) (oh T.odd1).1 (oh T.odd1).2.1
    (way_join (.edge T.f1) (by show 1 ≤ A f + single x1 1 f + single q 1 f; omega)
      (way_join (qf.mono fun v k => by have := k.2; show 1 ≤ A v + single x1 1 v + single q 1 v; omega) (by show 1 ≤ A q + single x1 1 q + single q 1 q; rw [e1]; omega)
        (gq.mono fun v k => by have := k.2; show 1 ≤ A v + single x1 1 v + single q 1 v; omega)))
    (k:=2) (Nat.le_trans near (near_left0 fun t nt => ?_)) ?_
  · by_cases vq : v = q
    · rw [vq,e1]; omega
    · have : single q 1 v = 0 := if_neg vq
      rw [this]; omega
  · have tf : t ≠ f := fun q => by have := nt.1; rw [q] at this; omega
    have : single q 1 t = 0 := if_neg (nq t nt).1
    have := uF t tf
    rw [E0 t (NN nt).2.1 (NN nt).2.2.1 tf] at this; omega
  · rw [sF g ctx.gf (oh mq.1).1.symm fun k => (oh k.1.1.1).1 rfl,E0 g (oh T.odd1).1.symm (oh T.odd2).1.symm ctx.gf]; omega

open Classical in
/-- `x1` solid and at most one hole on a walk from `x1` to `g`: the board wins. -/
theorem lone_hole (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (a1 : 1 ≤ A x1) {S : V → Prop} (hS : ∀ v, S v → Md B y v) (few : ∀ u v, S u → S v → A u = 0 → A v = 0 → u = v) (W : Way G S g x1) : False := by
  rcases first_hole (Z:=fun v => A v = 0) W with q | ⟨z,sz,az,wa,wg⟩
  · exact ctx.win_solid T w4 (q.mono fun v k => .inl ⟨hS v k.1,k.2⟩)
  · have wg' : Way G (fun v => S v ∧ ¬ v = z) g z := ((meet_at z wg.rev).elim id id).rev
    exact ctx.win_hole T w4 a1 (hS z sz) az (wa.mono fun v k => .inl ⟨hS v k.1,k.2⟩) (wg'.mono fun v k => .inl ⟨hS v k.1,fun av => k.2 (few v z k.1 sz av az)⟩)
      (link12 T (wa.mono fun v k => (hS v k.1).1))

open Classical in
/-- A unit next to `e` outside `f` sits on a bare odd site. -/
theorem near_hole (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) {t : V} (nt : Ne G B e t) (tf : t ≠ f) : Md B y t ∧ A t = 0 :=
  ⟨⟨ctx.near_or_f T nt tf,((ctx.sites2 T).2.2.2.2.2.2 nt).1⟩,(ctx.two_bare T w4 noe).2 t nt (.inl tf)⟩

open Classical in
/-- `f` bare with at most one unit, a walk without holes from `f` to `g`, and `x1` solid. -/
theorem solid_low (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (few : sites G (fun v => Md B y v ∧ A v = 0) ≤ 2) (a1 : 1 ≤ A x1) (way : Way G (Sd A B y) g f) : False := by
  obtain ⟨_,_,_,_,_,_,NN⟩ := ctx.sites2 T
  by_cases bf : 2 ≤ B f
  · exact ctx.win_f1 T w4 noe bf a1 way
  have bf0 : B f = 0 := by have := ctx.C.ef; omega
  obtain ⟨t,nt,_⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2) (by omega)
  have tf : t ≠ f := fun q => by have := nt.1; rw [q] at this; omega
  have ht := ctx.near_hole T w4 noe nt tf
  by_cases e12 : x1 = x2
  · refine ctx.win_back0 T w4 noe bf0 a1 nt (fun W => ?_) way
    refine ctx.lone_hole T w4 a1 (S:=fun v => Md B y v ∧ v ≠ t) (fun v k => k.1) (fun u v ku kv au av => Classical.byContradiction fun uv => ?_) (e12 ▸ W)
    have := sites_ge_three (G:=G) (P:=fun v => Md B y v ∧ A v = 0) uv ku.2 kv.2 ⟨ku.1,au⟩ ⟨kv.1,av⟩ ht; omega
  · by_cases a2 : 1 ≤ A x2
    · exact ctx.win_pair T w4 e12 a1 a2 way
    · refine ctx.win_back0 T w4 noe bf0 a1 nt (fun W => ?_) way
      have W' : Way G (fun v => (Md B y v ∧ v ≠ t) ∧ ¬ v = x2) g x2 := ((meet_at x2 W.rev).elim id id).rev
      refine ctx.win_solid T.symm w4 (W'.mono fun v k => .inl ⟨k.1.1,fun av => ?_⟩)
      have := sites_ge_three (G:=G) (P:=fun v => Md B y v ∧ A v = 0) k.1.2 k.2 (NN nt).2.2.1 ⟨k.1.1,av⟩ ht ⟨⟨T.odd2,(ctx.sites2 T).2.1.symm⟩,by omega⟩; omega

open Classical in
/-- `f` solid, one hole `q` on a walk from `f` to `g`, and `x1` solid. -/
theorem solid_high (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (few : sites G (fun v => Md B y v ∧ A v = 0) ≤ 3) (af : 1 ≤ A f) (a1 : 1 ≤ A x1) {q : V} (mq : Md B y q) (aq : A q = 0)
    (qf : Way G (Sd A B y) q f) (gq : Way G (Sd A B y) g q) (q1 : q ≠ x1) (q2 : q ≠ x2) : False := by
  obtain ⟨_,_,_,_,_,_,NN⟩ := ctx.sites2 T
  have Fq : Way G (Aw A B y f) q x1 := way_join (.edge T.f1) (.inr ⟨rfl,af⟩) (qf.mono fun _ k => .inl k)
  have Gq : Way G (Aw A B y f) g q := gq.mono fun _ k => .inl k
  have n2 : ¬ Way G (Ov B) q x2 := fun w => ctx.win_hole T w4 a1 mq aq Fq Gq (.inr w)
  have n1 : ¬ Way G (Ov B) q x1 := fun w => (link12 T w).elim q2 n2
  have full : Way G (fun v => 1 ≤ A v + (single x1 1 v + single q 1 v)) g x1 := by
    have conv : ∀ {a b}, Way G (Aw A B y f) a b → Way G (fun v => 1 ≤ A v + (single x1 1 v + single q 1 v)) a b := fun p => p.mono fun v k => by
      rcases k with k | ⟨k,a⟩
      · have := k.2; omega
      · rw [k]; omega
    have e1 : single q 1 q = 1 := if_pos rfl
    exact way_join (conv Fq) (by show 1 ≤ A q + (single x1 1 q + single q 1 q); omega) (conv Gq)
  by_cases nq : Ne G B e q
  · exact ctx.win_near T w4 noe a1 nq full
  by_cases some : ∃ s, Ne G B e s ∧ Way G (Md B y) q s
  · obtain ⟨s,ns,w⟩ := some
    exact ctx.win_unit T w4 noe a1 mq ns (fun k => nq (k ▸ ns)) w n2 q2 q1 full
  have bf0 : B f = 0 := by
    have := ctx.C.ef
    refine Classical.byContradiction fun k => some ⟨f,ctx.f_near (by omega),qf.mono fun _ k => k.1⟩
  obtain ⟨t,nt,_⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2) (by omega)
  have tf : t ≠ f := fun q => by have := nt.1; rw [q] at this; omega
  have ht := ctx.near_hole T w4 noe nt tf
  have tq : t ≠ q := fun k => nq (k ▸ nt)
  refine ctx.win_back1 T w4 noe bf0 af a1 nt (fun W => ?_) mq qf gq (fun t nt => ⟨fun k => nq (k ▸ nt),fun w => some ⟨t,nt,w⟩⟩) q1 q2 n1 n2
  refine ctx.lone_hole T w4 a1 (S:=fun v => (Md B y v ∧ v ≠ t) ∧ Way G (fun v => Md B y v ∧ v ≠ t) x1 v) (fun v k => k.1.1)
    (fun u v ku kv au av => Classical.byContradiction fun uv => ?_) (Way.keep2 W)
  have nq' : ∀ {v}, (Md B y v ∧ v ≠ t) ∧ Way G (fun v => Md B y v ∧ v ≠ t) x1 v → v ≠ q := fun {v} k j => n1 (j ▸ (k.2.rev.mono fun _ k => k.1.1))
  have := sites_ge_four (G:=G) (P:=fun v => Md B y v ∧ A v = 0) uv ku.1.2 (nq' ku) kv.1.2 (nq' kv) tq ⟨ku.1.1,au⟩ ⟨kv.1.1,av⟩ ht ⟨mq,aq⟩; omega

open Classical in
/-- **Weight two, `e` not joined to the root: impossible.** -/
theorem two_unjoined (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  obtain ⟨ae,bare⟩ := ctx.two_bare T w4 noe
  have few := ctx.two_few T ae
  have free := ctx.f_free T w4 noe
  have ef := ctx.C.ef
  have nMf : ¬ Md B y f := fun k => by have := k.1; omega
  have m1 : Md B y x1 := ⟨T.odd1,yx1.symm⟩
  have m2 : Md B y x2 := ⟨T.odd2,yx2.symm⟩
  have a1f := ctx.L.one f
  have wx := ctx.x_to_g T w4 noe
  -- a pair next to `e` outside `f`
  have outer : B f ≤ 3 → ∃ t, Ne G B e t ∧ t ≠ f := fun b3 => by
    by_cases bf : 2 ≤ B f
    · obtain ⟨t,nt,un⟩ := other_unit (k:=2) w4 (ctx.f_near bf)
      refine ⟨t,nt,fun q => ?_⟩
      have := un f
      rw [q] at this; simp only [single,if_true] at this; omega
    · obtain ⟨t,nt,_⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2) (by omega)
      exact ⟨t,nt,fun q => by have := nt.1; rw [q] at this; omega⟩
  by_cases af : A f = 0
  · rw [af] at few
    rcases level_two (M:=Md B y) (Z:=fun v => A v = 0) (a:=f) (b:=g) ctx.gf free nMf few with way | R
    · by_cases b4 : 4 ≤ B f
      · exact ctx.win_stack T w4 noe b4 way
      by_cases a1 : 1 ≤ A x1
      · exact ctx.solid_low T w4 noe few a1 way
      by_cases a2 : 1 ≤ A x2
      · exact ctx.solid_low T.symm w4 noe few a2 way
      obtain ⟨t,nt,tf⟩ := outer (by omega)
      have ht := ctx.near_hole T w4 noe nt tf
      rcases T.count with ⟨e12,b5⟩ | ⟨n12,_,_⟩
      · by_cases bf : 2 ≤ B f
        · exact ctx.win_f2 T w4 noe b5 nt tf bf way
        · refine ctx.win_bare T w4 noe b5 nt (wx.mono fun v k => ?_)
          by_cases av : A v = 0
          · have s1 : single x1 2 x1 = 2 := if_pos rfl
            have s2 : single t 1 t = 1 := if_pos rfl
            rcases sites_mem_of_le_two (G:=G) (P:=fun v => Md B y v ∧ A v = 0) (NN nt).2.1 ht ⟨m1,by omega⟩ few v ⟨k,av⟩ with j | j
            · rw [j]; omega
            · rw [j]; omega
          · omega
      · have := sites_ge_three (G:=G) (P:=fun v => Md B y v ∧ A v = 0) n12 (NN nt).2.1.symm (NN nt).2.2.1.symm ⟨m1,by omega⟩ ⟨m2,by omega⟩ ht; omega
    · by_cases a1 : A x1 = 0
      · exact ctx.win_solid T w4 ((R x1 m1 a1).mono fun _ k => .inl k)
      · rcases first_hole (Z:=fun v => A v = 0) wx with q | ⟨z,mz,az,wa,_⟩
        · exact ctx.win_solid T w4 (q.mono fun _ k => .inl k)
        · exact ctx.win_hole T w4 (by omega) mz az (wa.mono fun _ k => .inl k) ((R z mz az).mono fun _ k => .inl k) (link12 T (wa.mono fun _ k => k.1.1))
  · have af1 : 1 ≤ A f := by omega
    have few3 : sites G (fun v => Md B y v ∧ A v = 0) ≤ 3 := by omega
    have through : ∀ {x}, G.adj x f → Way G (Sd A B y) g f → Way G (Aw A B y f) g x := fun a w => way_join (.edge a) (.inr ⟨rfl,af1⟩) (w.mono fun _ k => .inl k)
    rcases level_one (M:=Md B y) (Z:=fun v => A v = 0) (a:=f) (b:=g) ctx.gf free nMf few3 with way | ⟨q,mq,aq,qf,gq⟩
    · exact ctx.win_solid T w4 (through T.f1 way)
    · by_cases q1 : q = x1
      · exact ctx.win_solid T w4 (q1 ▸ gq.mono fun _ k => .inl k)
      by_cases q2 : q = x2
      · exact ctx.win_solid T.symm w4 (q2 ▸ gq.mono fun _ k => .inl k)
      by_cases a1 : 1 ≤ A x1
      · exact ctx.solid_high T w4 noe few3 af1 a1 mq aq qf gq q1 q2
      by_cases a2 : 1 ≤ A x2
      · exact ctx.solid_high T.symm w4 noe few3 af1 a2 mq aq qf gq q2 q1
      have b3 : B f ≤ 3 := Nat.le_of_not_lt fun k => af (bare f (ctx.f_near (by omega)) (.inr k))
      obtain ⟨t,nt,tf⟩ := outer b3
      have ht := ctx.near_hole T w4 noe nt tf
      rcases T.count with ⟨e12,b5⟩ | ⟨n12,_,_⟩
      · -- one bare site with both away units
        have fin : ∀ {S : V → Prop}, Way G S g f → (∀ v, S v → A v = 0 → v = x1 ∨ v = t) → False := fun {S} w hS => by
          have s1 : single x1 2 x1 = 2 := if_pos rfl
          have s2 : single t 1 t = 1 := if_pos rfl
          refine ctx.win_bare T w4 noe b5 nt (way_join (.edge T.f1) (by show 1 ≤ A f + _; omega) (w.mono fun v k => ?_))
          by_cases av : A v = 0
          · rcases hS v k av with j | j
            · rw [j]; omega
            · rw [j]; omega
          · omega
        by_cases third : ∃ z, (Md B y z ∧ A z = 0) ∧ z ≠ x1 ∧ z ≠ t
        · obtain ⟨z,hz,z1,zt⟩ := third
          refine fin (free z fun k => nMf (k ▸ hz.1)) fun v k av => ?_
          rcases sites_mem_of_le_three (G:=G) (P:=fun v => Md B y v ∧ A v = 0) z1 zt (NN nt).2.1.symm hz ⟨m1,by omega⟩ ht few3 v ⟨k.1,av⟩ with j | j | j
          · exact (k.2 j).elim
          · exact .inl j
          · exact .inr j
        · refine fin (free e ctx.C.ne) fun v k av => Classical.byContradiction fun no => third ⟨v,⟨k.1,av⟩,fun j => no (.inl j),fun j => no (.inr j)⟩
      · have q1' := q1; have q2' := q2
        have hq : ∀ v, Md B y v ∧ A v = 0 → v = x1 ∨ v = x2 ∨ v = q :=
          sites_mem_of_le_three (G:=G) (P:=fun v => Md B y v ∧ A v = 0) n12 (Ne.symm q1) (Ne.symm q2) ⟨m1,by omega⟩ ⟨m2,by omega⟩ ⟨mq,aq⟩ few3
        rcases last_hole (Z:=fun v => A v = 0) (free q fun k => nMf (k ▸ mq)) with w | ⟨z,mz,az,w,_⟩
        · exact ctx.win_solid T w4 (through T.f1 (w.mono fun _ k => ⟨k.1.1,k.2⟩))
        · rcases hq z ⟨mz.1,az⟩ with j | j | j
          · exact ctx.win_solid T w4 (j ▸ w.mono fun _ k => .inl ⟨k.1.1,k.2⟩)
          · exact ctx.win_solid T.symm w4 (j ▸ w.mono fun _ k => .inl ⟨k.1.1,k.2⟩)
          · exact mz.2 j
end FarCtx
end Seven
#print axioms Seven.FarCtx.back_flow
#print axioms Seven.FarCtx.win_back0
#print axioms Seven.FarCtx.win_back1
#print axioms Seven.FarCtx.two_unjoined
