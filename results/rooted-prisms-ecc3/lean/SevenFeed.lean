import SevenServed

/-! # Feeds around a centre
    `e` is a centre. A loaded site `x` is next to `e` and has a pebble of `A` and at least three of `B`. A `Feed` is a set
    of lanes on a set `K` of sites. It brings `a` pebbles in the root layer and `b` in the donor layer to a site `w`, and it
    needs `m` pebbles of the root layer at `e`.
    * `Feed.merge`: two feeds on disjoint sets add up. * `Feed.help`: a loaded site outside `K` lowers the need by one.
    * `Feed.close`: if enough loaded sites are left over and `w` is next to the root, the two layers win.
    * `feed_*`: the feeds over one site `y` between the loaded sites and `w`.
    Any graph; no distance, connectivity or price hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A site next to `e` with a pebble of `A` and at least three of `B`. -/
structure Pump (G : Graph V) (r : V) (A B : Board V) (e x : V) : Prop where
  a : 1 ≤ A x
  b : 3 ≤ B x
  xe : G.adj x e
  xr : x ≠ r

/-- Lanes on `K` that bring `a` and `b` pebbles to `w` and need `m` pebbles at `(e,0)`. -/
def Feed (G : Graph V) (r : V) (A B : Board V) (e : V) (K : V → Prop) (w : V) (m a b : Nat) : Prop :=
  ∃ L0 L1 : Run V, Runs G r L0 ∧ Runs G r L1 ∧
    (∀ v, K v → 2 * uses L0 v + uses L1 v ≤ 2 * A v + B v + 2 * gots L0 v + gots L1 v ∧
      uses L0 v + 2 * uses L1 v ≤ A v + 2 * B v + gots L0 v + 2 * gots L1 v) ∧
    (∀ v, ¬ K v → v ≠ e → uses L0 v = 0 ∧ uses L1 v = 0) ∧
    uses L1 e = 0 ∧ uses L0 e ≤ m + gots L0 e ∧ a ≤ gots L0 w ∧ b ≤ gots L1 w

theorem uses_append (L L' : Run V) (v : V) : uses (L ++ L') v = uses L v + uses L' v := by simp [uses]
theorem gots_append (L L' : Run V) (v : V) : gots (L ++ L') v = gots L v + gots L' v := by simp [gots]
theorem Runs.append {L L' : Run V} (h : Runs G r L) (h' : Runs G r L') : Runs G r (L ++ L') := fun t ht =>
  (List.mem_append.mp ht).elim (h t) (h' t)

variable {A B : Board V} {e : V}

theorem Feed.merge {K K' : V → Prop} {w : V} {m a b m' a' b' : Nat} (h : Feed G r A B e K w m a b)
    (h' : Feed G r A B e K' w m' a' b') (apart : ∀ v, K v → ¬ K' v) (ke : ¬ K e) (ke' : ¬ K' e) :
    Feed G r A B e (fun v => K v ∨ K' v) w (m + m') (a + a') (b + b') := by
  obtain ⟨L0,L1,r0,r1,p,o,e1,e0,ga,gb⟩ := h
  obtain ⟨M0,M1,s0,s1,p',o',f1,f0,ga',gb'⟩ := h'
  refine ⟨L0 ++ M0,L1 ++ M1,r0.append s0,r1.append s1,?_,?_,?_,?_,?_,?_⟩
  · intro v k
    simp only [uses_append,gots_append]
    rcases k with k | k
    · have := p v k; have := o' v (apart v k) (fun q => ke (q ▸ k)); omega
    · have := p' v k; have := o v (fun q => apart v q k) (fun q => ke' (q ▸ k)); omega
  · intro v k ve
    have := o v (fun q => k (.inl q)) ve; have := o' v (fun q => k (.inr q)) ve
    simp only [uses_append]; omega
  · simp only [uses_append]; omega
  · simp only [uses_append,gots_append]; omega
  · simp only [gots_append]; omega
  · simp only [gots_append]; omega

theorem Feed.help {K : V → Prop} {w h : V} {m a b : Nat} (f : Feed G r A B e K w (m + 1) a b)
    (p : Pump G r A B e h) (kh : ¬ K h) : Feed G r A B e (fun v => K v ∨ v = h) w m a b := by
  obtain ⟨L0,L1,r0,r1,q,o,e1,e0,ga,gb⟩ := f
  have he := adj_ne p.xe
  have u1 : ∀ v, uses ((h,e,fun _ => False) :: L0) v = (if v = h then 2 else 0) + uses L0 v := fun v => by simp [uses]
  have g1 : ∀ v, gots ((h,e,fun _ => False) :: L0) v = (if v = e then 1 else 0) + gots L0 v := fun v => by simp [gots]
  refine ⟨(h,e,fun _ => False) :: L0,L1,.move p.xe p.xr r0,r1,?_,?_,e1,?_,?_,gb⟩
  · intro v k
    rw [u1,g1]
    by_cases vh : v = h
    · have := o h kh he; have := p.a; have := p.b
      rw [vh,if_pos rfl,if_neg he]; omega
    · have := q v (k.resolve_right vh)
      rw [if_neg vh]; omega
  · intro v k ve
    have := o v (fun z => k (.inl z)) ve
    rw [u1,if_neg (fun z => k (.inr z))]; omega
  · rw [u1,g1,if_neg (Ne.symm he),if_pos rfl]; omega
  · rw [g1]; omega

/-- Distinct members outside a short list. -/
theorem fresh {X : V → Prop} : ∀ (l : List V), l.length < sites G X → ∃ x, X x ∧ x ∉ l
  | [], h => by
    obtain ⟨x,hx⟩ := sites_some (G:=G) (p:=X) (by simp only [List.length_nil] at h; omega)
    exact ⟨x,hx,by simp⟩
  | a :: l, h => by
    have q : sites G X ≤ 1 + sites G (fun v => X v ∧ v ≠ a) := by
      by_cases xa : X a
      · exact Nat.le_of_eq (sites_drop xa)
      · have := sites_mono (G:=G) (p:=X) (q:=fun v => X v ∧ v ≠ a) fun v hv => ⟨hv,fun z => xa (z ▸ hv)⟩
        omega
    obtain ⟨x,⟨hx,xa⟩,xl⟩ := fresh (X:=fun v => X v ∧ v ≠ a) l (by simp only [List.length_cons] at h; omega)
    exact ⟨x,hx,by simp [xa,xl]⟩

theorem Feed.finish {K : V → Prop} {w : V} {m a b : Nat} (f : Feed G r A B e K w m a b) (me : m ≤ A e)
    (kw : ¬ K w) (we : w ≠ e) (wr : G.adj w r) (low : 4 ≤ 2 * A w + B w + 2 * a + b)
    (high : 2 ≤ A w + 2 * B w + a + 2 * b) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨L0,L1,r0,r1,q,o,e1,e0,ga,gb⟩ := f
  have wn := adj_ne wr
  have u1 : ∀ v, uses ((w,r,fun _ => False) :: L0) v = (if v = w then 2 else 0) + uses L0 v := fun v => by simp [uses]
  have g1 : ∀ v, gots ((w,r,fun _ => False) :: L0) v = (if v = r then 1 else 0) + gots L0 v := fun v => by simp [gots]
  refine lanes_any (L0:=(w,r,fun _ => False) :: L0) (L1:=L1) (.move wr wn r0) r1 (by rw [g1,if_pos rfl]; omega) ?_
  intro v vr
  rw [u1,g1,if_neg vr]
  by_cases vw : v = w
  · have := o w kw we
    rw [vw,if_pos rfl]; omega
  rw [if_neg vw]
  by_cases ve : v = e
  · rw [ve]; omega
  by_cases k : K v
  · have := q v k; omega
  · have := o v k ve; omega

/-- **Closing.** `X` has at least `c` loaded sites, and those used by the feed are in the list `l`. -/
theorem Feed.close {X : V → Prop} {c : Nat} (load : ∀ x, X x → Pump G r A B e x) (many : c ≤ sites G X) {w : V}
    {a b : Nat} (xw : ¬ X w) (we : w ≠ e) (wr : G.adj w r) (low : 4 ≤ 2 * A w + B w + 2 * a + b)
    (high : 2 ≤ A w + 2 * B w + a + 2 * b) : ∀ (m : Nat) (l : List V) (K : V → Prop), Feed G r A B e K w m a b →
      (∀ v, K v → X v → v ∈ l) → ¬ K w → l.length + m ≤ c + A e → Solves (Cart G K2Graph) (two A B) (r,0)
  | 0, l, K, f, kl, kw, size => f.finish (Nat.zero_le _) kw we wr low high
  | m + 1, l, K, f, kl, kw, size => by
    by_cases me : m + 1 ≤ A e
    · exact f.finish me kw we wr low high
    obtain ⟨h,xh,hl⟩ := fresh (G:=G) (X:=X) l (by omega)
    refine Feed.close load many xw we wr low high m (h :: l) _ (f.help (load h xh) fun k => hl (kl h k xh)) ?_ ?_ ?_
    · intro v k xv
      rcases k with k | k
      · exact List.mem_cons_of_mem _ (kl v k xv)
      · rw [k]; exact List.mem_cons_self ..
    · rintro (k | k)
      · exact kw k
      · exact xw (k ▸ xh)
    · simp only [List.length_cons]; omega

/-! ## The feeds over one site -/

/-- Pebbles from the centre alone. -/
theorem feed_centre {w : V} (ew : G.adj e w) (er : e ≠ r) : Feed G r A B e (fun _ => False) w 4 2 0 := by
  have := adj_ne ew
  refine ⟨[(e,w,fun _ => False),(e,w,fun _ => False)],[],.move ew er <| .move ew er .nil,.nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- A loaded site next to `w`, with help from the centre. -/
theorem feed_next {w x : V} (p : Pump G r A B e x) (er : e ≠ r) (xw : G.adj x w) :
    Feed G r A B e (fun v => v = x) w 2 1 1 := by
  have := adj_ne xw; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  refine ⟨[(e,x,fun _ => False),(x,w,fun _ => False)],[(x,w,fun _ => False)],
    .move (G.symm xe) er <| .move xw xr .nil,.move xw xr .nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- One loaded site over a site with a pebble of `A`. -/
theorem feed_solid {w x y : V} (p : Pump G r A B e x) (xy : G.adj x y) (yw : G.adj y w) (yr : y ≠ r) (ye : y ≠ e)
    (ay : 1 ≤ A y) : Feed G r A B e (fun v => v = x ∨ v = y) w 0 1 0 := by
  have := adj_ne xy; have := adj_ne yw; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  refine ⟨[(x,y,fun _ => False),(y,w,fun _ => False)],[],
    .move xy xr <| .move yw yr .nil,.nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- One loaded site over a solid site, with help. -/
theorem feed_solid' {w x y : V} (p : Pump G r A B e x) (er : e ≠ r) (xy : G.adj x y) (yw : G.adj y w) (yr : y ≠ r)
    (ye : y ≠ e) (xw : x ≠ w) (ay : 1 ≤ A y) (oy : 1 ≤ B y) :
    Feed G r A B e (fun v => v = x ∨ v = y) w 2 1 1 := by
  have := adj_ne xy; have := adj_ne yw; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  refine ⟨[(e,x,fun _ => False),(x,y,fun _ => False),(y,w,fun _ => False)],[(x,y,fun _ => False),(y,w,fun _ => False)],
    .move (G.symm xe) er <| .move xy xr <| .move yw yr .nil,.move xy xr <| .move yw yr .nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- Two loaded sites over one solid site, with help. -/
theorem feed_solid_two {w x x' y : V} (p : Pump G r A B e x) (p' : Pump G r A B e x') (ne : x ≠ x') (er : e ≠ r)
    (xy : G.adj x y) (xy' : G.adj x' y) (yw : G.adj y w) (yr : y ≠ r) (ye : y ≠ e) (xw : x ≠ w) (xw' : x' ≠ w)
    (ay : 1 ≤ A y) (oy : 1 ≤ B y) : Feed G r A B e (fun v => v = x ∨ v = x' ∨ v = y) w 2 2 0 := by
  have := adj_ne xy; have := adj_ne xy'; have := adj_ne yw; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  have ⟨a',b',xe',xr'⟩ := p'; have := adj_ne xe'
  refine ⟨[(e,x,fun _ => False),(x,y,fun _ => False),(x',y,fun _ => False),(y,w,fun _ => False),(y,w,fun _ => False)],
    [(x,y,fun _ => False)],
    .move (G.symm xe) er <| .move xy xr <| .move xy' xr' <| .move yw yr <| .move yw yr .nil,.move xy xr .nil,
    ?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- Two loaded sites over any site. -/
theorem feed_two {w x x' y : V} (p : Pump G r A B e x) (p' : Pump G r A B e x') (ne : x ≠ x')
    (xy : G.adj x y) (xy' : G.adj x' y) (yw : G.adj y w) (yr : y ≠ r) (ye : y ≠ e) (xw : x ≠ w) (xw' : x' ≠ w) :
    Feed G r A B e (fun v => v = x ∨ v = x' ∨ v = y) w 0 1 0 := by
  have := adj_ne xy; have := adj_ne xy'; have := adj_ne yw; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  have ⟨a',b',xe',xr'⟩ := p'; have := adj_ne xe'
  refine ⟨[(x,y,fun _ => False),(x',y,fun _ => False),(y,w,fun _ => False)],[],
    .move xy xr <| .move xy' xr' <| .move yw yr .nil,.nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- Two loaded sites over a site with a donor pebble, with help. -/
theorem feed_two' {w x x' y : V} (p : Pump G r A B e x) (p' : Pump G r A B e x') (ne : x ≠ x') (er : e ≠ r)
    (xy : G.adj x y) (xy' : G.adj x' y) (yw : G.adj y w) (yr : y ≠ r) (ye : y ≠ e) (xw : x ≠ w) (xw' : x' ≠ w)
    (oy : 1 ≤ B y) : Feed G r A B e (fun v => v = x ∨ v = x' ∨ v = y) w 2 1 1 := by
  have := adj_ne xy; have := adj_ne xy'; have := adj_ne yw; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  have ⟨a',b',xe',xr'⟩ := p'; have := adj_ne xe'
  refine ⟨[(e,x,fun _ => False),(x,y,fun _ => False),(x',y,fun _ => False),(y,w,fun _ => False)],
    [(x,y,fun _ => False),(y,w,fun _ => False)],
    .move (G.symm xe) er <| .move xy xr <| .move xy' xr' <| .move yw yr .nil,.move xy xr <| .move yw yr .nil,
    ?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- Three loaded sites over a site with a donor pebble, with help. -/
theorem feed_three {w x x' x2 y : V} (p : Pump G r A B e x) (p' : Pump G r A B e x') (p2 : Pump G r A B e x2)
    (ne : x ≠ x') (n1 : x ≠ x2) (n2 : x' ≠ x2) (er : e ≠ r)
    (xy : G.adj x y) (xy' : G.adj x' y) (xy2 : G.adj x2 y) (yw : G.adj y w) (yr : y ≠ r) (ye : y ≠ e)
    (xw : x ≠ w) (xw' : x' ≠ w) (xw2 : x2 ≠ w) (oy : 1 ≤ B y) :
    Feed G r A B e (fun v => v = x ∨ v = x' ∨ v = x2 ∨ v = y) w 2 2 0 := by
  have := adj_ne xy; have := adj_ne xy'; have := adj_ne xy2; have := adj_ne yw
  have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  have ⟨a',b',xe',xr'⟩ := p'; have := adj_ne xe'
  have ⟨a2,b2,xe2,xr2⟩ := p2; have := adj_ne xe2
  refine ⟨[(e,x,fun _ => False),(x,y,fun _ => False),(x',y,fun _ => False),(x2,y,fun _ => False),
      (y,w,fun _ => False),(y,w,fun _ => False)],[(x,y,fun _ => False)],
    .move (G.symm xe) er <| .move xy xr <| .move xy' xr' <| .move xy2 xr2 <| .move yw yr <| .move yw yr .nil,
    .move xy xr .nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- One loaded site over a site with a donor pebble, with help. -/
theorem feed_one {w x y : V} (p : Pump G r A B e x) (er : e ≠ r) (xy : G.adj x y) (yw : G.adj y w) (yr : y ≠ r)
    (ye : y ≠ e) (xw : x ≠ w) (oy : 1 ≤ B y) : Feed G r A B e (fun v => v = x ∨ v = y) w 2 1 0 := by
  have := adj_ne xy; have := adj_ne yw; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  refine ⟨[(e,x,fun _ => False),(x,y,fun _ => False),(y,w,fun _ => False)],[(x,y,fun _ => False)],
    .move (G.symm xe) er <| .move xy xr <| .move yw yr .nil,.move xy xr .nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- The centre over a neighbour with a pebble of `A`. -/
theorem feed_pass {w u : V} (er : e ≠ r) (eu : G.adj e u) (uw : G.adj u w) (ur : u ≠ r) (we : w ≠ e)
    (au : 1 ≤ A u) : Feed G r A B e (fun v => v = u) w 2 1 0 := by
  have := adj_ne eu; have := adj_ne uw
  refine ⟨[(e,u,fun _ => False),(u,w,fun _ => False)],[],.move eu er <| .move uw ur .nil,.nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- The centre and one loaded site over a common neighbour with a donor pebble. -/
theorem feed_pass_one {w u x : V} (p : Pump G r A B e x) (er : e ≠ r) (eu : G.adj e u) (xu : G.adj x u) (uw : G.adj u w)
    (ur : u ≠ r) (we : w ≠ e) (xw : x ≠ w) (ou : 1 ≤ B u) :
    Feed G r A B e (fun v => v = x ∨ v = u) w 4 1 1 := by
  have := adj_ne eu; have := adj_ne uw; have := adj_ne xu; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  refine ⟨[(e,x,fun _ => False),(e,u,fun _ => False),(x,u,fun _ => False),(u,w,fun _ => False)],
    [(x,u,fun _ => False),(u,w,fun _ => False)],
    .move (G.symm xe) er <| .move eu er <| .move xu xr <| .move uw ur .nil,.move xu xr <| .move uw ur .nil,
    ?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- The centre and two loaded sites over a common neighbour with a donor pebble. -/
theorem feed_pass_two {w u x x' : V} (p : Pump G r A B e x) (p' : Pump G r A B e x') (ne : x ≠ x') (er : e ≠ r)
    (eu : G.adj e u) (xu : G.adj x u) (xu' : G.adj x' u) (uw : G.adj u w) (ur : u ≠ r) (we : w ≠ e) (xw : x ≠ w)
    (xw' : x' ≠ w) (ou : 1 ≤ B u) : Feed G r A B e (fun v => v = x ∨ v = x' ∨ v = u) w 4 2 0 := by
  have := adj_ne eu; have := adj_ne uw; have := adj_ne xu; have := adj_ne xu'
  have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  have ⟨a',b',xe',xr'⟩ := p'; have := adj_ne xe'
  refine ⟨[(e,x,fun _ => False),(e,u,fun _ => False),(x,u,fun _ => False),(x',u,fun _ => False),(u,w,fun _ => False),
      (u,w,fun _ => False)],[(x,u,fun _ => False)],
    .move (G.symm xe) er <| .move eu er <| .move xu xr <| .move xu' xr' <| .move uw ur <| .move uw ur .nil,
    .move xu xr .nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind
end Seven
#print axioms Seven.Feed.close
#print axioms Seven.feed_pass_two
