import SevenFeed

/-! # A centre with many loaded sites does not lose
    `Crown`: `e` is a centre with at least `k ≥ 5` loaded sites whose other neighbours all have odd donor piles, every
    site is within distance three of the root, and at most `k + 2` sites are empty in the root layer (the root is one). For
    `k = 5` it is also asked that `e` has an even neighbour other than the root and that at most five sites have an even
    donor pile. `Crown.false`: such a board wins.
    Every loaded site needs its own way to the root. A way over a site `y` costs an empty site of `A` for each loaded site
    that uses it, and one more for the door of a site used only once. So the empty sites run out, or the count is exact and
    then the centre has a way of its own.
    Every order and every `k ≥ 5`; no price, connectivity or induction hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Two pebbles from the centre over any site. -/
theorem feed_centre_two {A B : Board V} {e w u : V} (er : e ≠ r) (eu : G.adj e u) (uw : G.adj u w) (ur : u ≠ r)
    (we : w ≠ e) : Feed G r A B e (fun v => v = u) w 4 1 0 := by
  have := adj_ne eu; have := adj_ne uw
  refine ⟨[(e,u,fun _ => False),(e,u,fun _ => False),(u,w,fun _ => False)],[],
    .move eu er <| .move eu er <| .move uw ur .nil,.nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- Three pebbles from the centre over a site with a pebble of `A`. -/
theorem feed_centre_three {A B : Board V} {e w u : V} (er : e ≠ r) (eu : G.adj e u) (uw : G.adj u w) (ur : u ≠ r)
    (we : w ≠ e) (au : 1 ≤ A u) : Feed G r A B e (fun v => v = u) w 6 2 0 := by
  have := adj_ne eu; have := adj_ne uw
  refine ⟨[(e,u,fun _ => False),(e,u,fun _ => False),(e,u,fun _ => False),(u,w,fun _ => False),(u,w,fun _ => False)],[],
    .move eu er <| .move eu er <| .move eu er <| .move uw ur <| .move uw ur .nil,.nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- Two pebbles from the centre and one loaded site over a common neighbour with a donor pebble. -/
theorem feed_pass_three {A B : Board V} {e w u x : V} (p : Pump G r A B e x) (er : e ≠ r) (eu : G.adj e u)
    (xu : G.adj x u) (uw : G.adj u w) (ur : u ≠ r) (we : w ≠ e) (xw : x ≠ w) (ou : 1 ≤ B u) :
    Feed G r A B e (fun v => v = x ∨ v = u) w 6 2 0 := by
  have := adj_ne eu; have := adj_ne uw; have := adj_ne xu; have ⟨a,b,xe,xr⟩ := p; have := adj_ne xe
  refine ⟨[(e,x,fun _ => False),(e,u,fun _ => False),(e,u,fun _ => False),(x,u,fun _ => False),(u,w,fun _ => False),
      (u,w,fun _ => False)],[(x,u,fun _ => False)],
    .move (G.symm xe) er <| .move eu er <| .move eu er <| .move xu xr <| .move uw ur <| .move uw ur .nil,
    .move xu xr .nil,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil] <;> grind

/-- A site within distance three of the root, spelled out. -/
theorem Within.cases (d : Within G r) (x : V) :
    x = r ∨ G.adj x r ∨ (∃ w, G.adj x w ∧ G.adj w r) ∨ ∃ y w, G.adj x y ∧ G.adj y w ∧ G.adj w r := by
  obtain ⟨k,hk,w⟩ := d x
  cases w with
  | refl => exact .inl rfl
  | step a w =>
    cases w with
    | refl => exact .inr (.inl a)
    | step b w =>
      cases w with
      | refl => exact .inr (.inr (.inl ⟨_,a,b⟩))
      | step c w =>
        cases w with
        | refl => exact .inr (.inr (.inr ⟨_,_,a,b,c⟩))
        | step _ _ => omega

structure Crown (G : Graph V) (r : V) (A B : Board V) (e : V) (X : V → Prop) (k : Nat) : Prop where
  bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)
  ar : A r = 0
  br : B r = 0
  er : e ≠ r
  load : ∀ x, X x → Pump G r A B e x
  off : ∀ x, X x → ¬ G.adj x r
  many : 5 ≤ k
  some : k ≤ sites G X
  odd : ∀ x w, X x → G.adj x w → w = e ∨ B w % 2 = 1
  ee : B e % 2 = 0
  near : Within G r
  zeros : sites G (fun v => A v = 0) ≤ k + 2
  tight : k = 5 → (∃ v, v ≠ r ∧ G.adj e v ∧ B v % 2 = 0) ∧ sites G (fun v => B v % 2 = 0) ≤ 5

namespace Crown
variable {A B : Board V} {e : V} {X : V → Prop} {k : Nat}

theorem five (C : Crown G r A B e X k) : 5 ≤ sites G X := Nat.le_trans C.many C.some

/-- Closing for a crown. -/
theorem closeK (C : Crown G r A B e X k) {w : V} (we : w ≠ e) (wr : G.adj w r) {m a b : Nat} {K : V → Prop}
    (f : Feed G r A B e K w m a b) (l : List V) (kl : ∀ v, K v → X v → v ∈ l) (kw : ¬ K w)
    (size : l.length + m ≤ k + A e) (low : 4 ≤ 2 * A w + B w + 2 * a + b) (high : 2 ≤ A w + 2 * B w + a + 2 * b) :
    False :=
  C.bad (Feed.close C.load C.some (fun h => C.off w h wr) we wr low high m l K f kl kw size)

theorem close (C : Crown G r A B e X k) {w : V} (we : w ≠ e) (wr : G.adj w r) {m a b : Nat} {K : V → Prop}
    (f : Feed G r A B e K w m a b) (l : List V) (kl : ∀ v, K v → X v → v ∈ l) (kw : ¬ K w)
    (size : l.length + m ≤ 5 + A e) (low : 4 ≤ 2 * A w + B w + 2 * a + b) (high : 2 ≤ A w + 2 * B w + a + 2 * b) :
    False :=
  C.closeK we wr f l kl kw (by have := C.many; omega) low high

/-- The centre is not next to the root. -/
theorem s1 (C : Crown G r A B e X k) : ¬ G.adj e r := by
  intro er
  apply C.bad
  obtain ⟨x,hx,_⟩ := fresh (G:=G) (X:=X) [] (by have := C.five; simp only [List.length_nil]; omega)
  obtain ⟨y,hy,n⟩ := fresh (G:=G) (X:=X) [x] (by have := C.five; simp only [List.length_cons,List.length_nil]; omega)
  have ne : y ≠ x := by simpa using n
  have p := C.load x hx; have p' := C.load y hy
  obtain ⟨a,b,xe,xr⟩ := p; obtain ⟨a',b',ye,yr⟩ := p'
  have h1 := adj_ne xe; have h2 := adj_ne ye; have h3 := adj_ne er
  refine lanes_any (L0:=[(x,e,fun _ => False),(y,e,fun _ => False),(e,r,fun _ => False)]) (L1:=[])
    (.move xe xr <| .move ye yr <| .move er h3 .nil) .nil
    (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  grind

/-- The centre is not at distance two. -/
theorem s2 (C : Crown G r A B e X k) {w : V} (ew : G.adj e w) (wr : G.adj w r) : False :=
  C.close (adj_ne ew).symm wr (feed_centre ew C.er) [] (fun _ h => h.elim) id
    (by simp only [List.length_nil]; omega) (by omega) (by omega)

/-- No loaded site is at distance two. -/
theorem s3 (C : Crown G r A B e X k) {x w : V} (hx : X x) (xw : G.adj x w) (wr : G.adj w r) : False := by
  have we : w ≠ e := fun q => C.s1 (q ▸ wr)
  have o := (C.odd x w hx xw).resolve_left we
  exact C.close we wr (feed_next (C.load x hx) C.er xw) [x] (fun v k _ => by simp [k])
    (fun q => adj_ne xw q.symm) (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- `y` lies between a loaded site and the door `w`. -/
structure Mid1 (G : Graph V) (r : V) (B : Board V) (e : V) (X : V → Prop) (x y w : V) : Prop where
  hx : X x
  xy : G.adj x y
  yw : G.adj y w
  wr : G.adj w r
  ye : y ≠ e
  yr : y ≠ r
  yX : ¬ X y
  oy : B y % 2 = 1
  we : w ≠ e
  xw : x ≠ w

theorem mid (C : Crown G r A B e X k) {x y w : V} (hx : X x) (xy : G.adj x y) (yw : G.adj y w) (wr : G.adj w r) :
    Mid1 G r B e X x y w := by
  have ye : y ≠ e := fun q => C.s2 (q ▸ yw) wr
  have yr : y ≠ r := fun q => C.off x hx (q ▸ xy)
  exact ⟨hx,xy,yw,wr,ye,yr,fun h => C.s3 h yw wr,(C.odd x y hx xy).resolve_left ye,fun q => C.s1 (q ▸ wr),
    fun q => C.off x hx (q ▸ wr)⟩

theorem reach (C : Crown G r A B e X k) (x : V) (hx : X x) : ∃ y w, G.adj x y ∧ G.adj y w ∧ G.adj w r := by
  rcases Within.cases C.near x with q | q | ⟨w,a,b⟩ | q
  · exact absurd q (C.load x hx).xr
  · exact absurd q (C.off x hx)
  · exact (C.s3 hx a b).elim
  · exact q

variable {x x' x2 y y' w : V}

/-- A solid site serves one loaded site. -/
theorem f1 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (M' : Mid1 G r B e X x' y w) (ne : x ≠ x') (a : 1 ≤ A y) :
    False :=
  C.close M.we M.wr (feed_solid_two (C.load x M.hx) (C.load x' M'.hx) ne C.er M.xy M'.xy M.yw M.yr M.ye M.xw M'.xw a
      (by have := M.oy; omega)) [x,x']
    (fun v k xv => by rcases k with k | k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k | k); exact M.xw k.symm; exact M'.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- A site serves at most two loaded sites. -/
theorem f1' (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (M' : Mid1 G r B e X x' y w) (M2 : Mid1 G r B e X x2 y w)
    (ne : x ≠ x') (n1 : x ≠ x2) (n2 : x' ≠ x2) : False :=
  C.close M.we M.wr (feed_three (C.load x M.hx) (C.load x' M'.hx) (C.load x2 M2.hx) ne n1 n2 C.er M.xy M'.xy M2.xy
      M.yw M.yr M.ye M.xw M'.xw M2.xw (by have := M.oy; omega)) [x,x',x2]
    (fun v k xv => by rcases k with k | k | k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k | k | k); exact M.xw k.symm; exact M'.xw k.symm; exact M2.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- The feed of one loaded site over its own site. -/
theorem one (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) :
    Feed G r A B e (fun v => v = x ∨ v = y) w 2 1 0 :=
  feed_one (C.load x M.hx) C.er M.xy M.yw M.yr M.ye M.xw (by have := M.oy; omega)

/-- Doors are empty in the root layer. -/
theorem f2 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) : A w = 0 := by
  apply Classical.byContradiction; intro no
  exact C.close M.we M.wr (C.one M) [x]
    (fun v k xv => by rcases k with k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k); exact M.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- The door of a solid site is empty in the donor layer too. -/
theorem f3 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (a : 1 ≤ A y) : B w = 0 := by
  apply Classical.byContradiction; intro no
  exact C.close M.we M.wr (feed_solid' (C.load x M.hx) C.er M.xy M.yw M.yr M.ye M.xw a (by have := M.oy; omega)) [x]
    (fun v k xv => by rcases k with k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k); exact M.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- So is the door of a site that serves two loaded sites. -/
theorem f3' (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (M' : Mid1 G r B e X x' y w) (ne : x ≠ x') : B w = 0 := by
  apply Classical.byContradiction; intro no
  exact C.close M.we M.wr (feed_two' (C.load x M.hx) (C.load x' M'.hx) ne C.er M.xy M'.xy M.yw M.yr M.ye M.xw M'.xw
      (by have := M.oy; omega)) [x,x']
    (fun v k xv => by rcases k with k | k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k | k); exact M.xw k.symm; exact M'.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- A solid site shares its door with no other site. -/
theorem f4 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (N : Mid1 G r B e X x' y' w) (nx : x ≠ x') (ny : y ≠ y')
    (a : 1 ≤ A y) : False := by
  have fx : Feed G r A B e (fun v => v = x ∨ v = y) w 0 1 0 :=
    feed_solid (C.load x M.hx) M.xy M.yw M.yr M.ye a
  have m := fx.merge (C.one N) (by
      rintro v (k | k) (q | q)
      · exact nx (k.symm.trans q)
      · exact N.yX (by rw [← q,k]; exact M.hx)
      · exact M.yX (by rw [← k,q]; exact N.hx)
      · exact ny (k.symm.trans q))
    (by rintro (k | k); exact adj_ne (C.load x M.hx).xe k.symm; exact M.ye k.symm)
    (by rintro (k | k); exact adj_ne (C.load x' N.hx).xe k.symm; exact N.ye k.symm)
  exact C.close M.we M.wr m [x,x']
    (fun v k xv => by
      rcases k with (k | k) | (k | k)
      · simp [k]
      · exact absurd (k ▸ xv) M.yX
      · simp [k]
      · exact absurd (k ▸ xv) N.yX)
    (by rintro ((k | k) | (k | k)); exact M.xw k.symm; exact adj_ne M.yw k.symm; exact N.xw k.symm; exact adj_ne N.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- A site that serves two loaded sites shares its door with no other site. -/
theorem f4' (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (M' : Mid1 G r B e X x2 y w) (N : Mid1 G r B e X x' y' w)
    (n2 : x ≠ x2) (nx : x ≠ x') (nx' : x2 ≠ x') (ny : y ≠ y') : False := by
  have fx : Feed G r A B e (fun v => v = x ∨ v = x2 ∨ v = y) w 0 1 0 :=
    feed_two (C.load x M.hx) (C.load x2 M'.hx) n2 M.xy M'.xy M.yw M.yr M.ye M.xw M'.xw
  have m := fx.merge (C.one N) (by
      rintro v (k | k | k) (q | q)
      · exact nx (k.symm.trans q)
      · exact N.yX (by rw [← q,k]; exact M.hx)
      · exact nx' (k.symm.trans q)
      · exact N.yX (by rw [← q,k]; exact M'.hx)
      · exact M.yX (by rw [← k,q]; exact N.hx)
      · exact ny (k.symm.trans q))
    (by rintro (k | k | k); exact adj_ne (C.load x M.hx).xe k.symm; exact adj_ne (C.load x2 M'.hx).xe k.symm; exact M.ye k.symm)
    (by rintro (k | k); exact adj_ne (C.load x' N.hx).xe k.symm; exact N.ye k.symm)
  exact C.close M.we M.wr m [x,x2,x']
    (fun v k xv => by
      rcases k with (k | k | k) | (k | k)
      · simp [k]
      · simp [k]
      · exact absurd (k ▸ xv) M.yX
      · simp [k]
      · exact absurd (k ▸ xv) N.yX)
    (by
      rintro ((k | k | k) | (k | k))
      · exact M.xw k.symm
      · exact M'.xw k.symm
      · exact adj_ne M.yw k.symm
      · exact N.xw k.symm
      · exact adj_ne N.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- With a pebble of `A` at the centre no two sites share a door. -/
theorem f5 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (N : Mid1 G r B e X x' y' w) (nx : x ≠ x') (ny : y ≠ y')
    (ae : 1 ≤ A e) : False := by
  have m := (C.one M).merge (C.one N) (by
      rintro v (k | k) (q | q)
      · exact nx (k.symm.trans q)
      · exact N.yX (by rw [← q,k]; exact M.hx)
      · exact M.yX (by rw [← k,q]; exact N.hx)
      · exact ny (k.symm.trans q))
    (by rintro (k | k); exact adj_ne (C.load x M.hx).xe k.symm; exact M.ye k.symm)
    (by rintro (k | k); exact adj_ne (C.load x' N.hx).xe k.symm; exact N.ye k.symm)
  exact C.close M.we M.wr m [x,x']
    (fun v k xv => by
      rcases k with (k | k) | (k | k)
      · simp [k]
      · exact absurd (k ▸ xv) M.yX
      · simp [k]
      · exact absurd (k ▸ xv) N.yX)
    (by rintro ((k | k) | (k | k)); exact M.xw k.symm; exact adj_ne M.yw k.symm; exact N.xw k.symm; exact adj_ne N.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- A site that serves two loaded sites is not next to the centre. -/
theorem f7 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (M' : Mid1 G r B e X x' y w) (ne : x ≠ x')
    (eu : G.adj e y) (size : 6 ≤ k + A e) : False :=
  C.closeK M.we M.wr (feed_pass_two (C.load x M.hx) (C.load x' M'.hx) ne C.er eu M.xy M'.xy M.yw M.yr M.we M.xw M'.xw
      (by have := M.oy; omega)) [x,x']
    (fun v k xv => by rcases k with k | k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k | k); exact M.xw k.symm; exact M'.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- Nor is a site that serves one, if its door has a donor pebble. -/
theorem f8 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (eu : G.adj e y) (ow : 1 ≤ B w) : False :=
  C.close M.we M.wr (feed_pass_one (C.load x M.hx) C.er eu M.xy M.yw M.yr M.we M.xw (by have := M.oy; omega)) [x]
    (fun v k xv => by rcases k with k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k); exact M.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- Nor is any site that serves one, if there are enough loaded sites. -/
theorem f8' (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (eu : G.adj e y) (size : 7 ≤ k + A e) : False :=
  C.closeK M.we M.wr (feed_pass_three (C.load x M.hx) C.er eu M.xy M.yw M.yr M.we M.xw (by have := M.oy; omega)) [x]
    (fun v k xv => by rcases k with k | k <;> simp [k]; exact absurd (k ▸ xv) M.yX)
    (by rintro (k | k); exact M.xw k.symm; exact adj_ne M.yw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- A neighbour of the centre at distance two is empty in the root layer. -/
theorem f9 (C : Crown G r A B e X k) {u w : V} (eu : G.adj e u) (uw : G.adj u w) (wr : G.adj w r) (ur : u ≠ r)
    (size : 6 ≤ k + A e) : A u = 0 := by
  apply Classical.byContradiction; intro no
  have we : w ≠ e := fun q => C.s1 (q ▸ wr)
  have ux : ¬ X u := fun h => C.s3 h uw wr
  exact C.closeK we wr (feed_centre_three C.er eu uw ur we (by omega)) [] (fun v k xv => absurd (k ▸ xv) ux)
    (fun k => adj_ne uw k.symm) (by simp only [List.length_nil]; omega) (by omega) (by omega)

/-- Its door is empty in the root layer too. -/
theorem f10 (C : Crown G r A B e X k) {u w : V} (eu : G.adj e u) (uw : G.adj u w) (wr : G.adj w r) (ur : u ≠ r) :
    A w = 0 := by
  apply Classical.byContradiction; intro no
  have we : w ≠ e := fun q => C.s1 (q ▸ wr)
  have ux : ¬ X u := fun h => C.s3 h uw wr
  exact C.close we wr (feed_centre_two C.er eu uw ur we) [] (fun v k xv => absurd (k ▸ xv) ux)
    (fun k => adj_ne uw k.symm) (by simp only [List.length_nil]; omega) (by omega) (by omega)

/-- It does not share its door with a solid site. -/
theorem f11 (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (a : 1 ≤ A y) {u : V} (eu : G.adj e u) (uw : G.adj u w)
    (ur : u ≠ r) (uy : u ≠ y) : False := by
  have ux : ¬ X u := fun h => C.s3 h uw M.wr
  have fx : Feed G r A B e (fun v => v = x ∨ v = y) w 0 1 0 := feed_solid (C.load x M.hx) M.xy M.yw M.yr M.ye a
  have m := fx.merge (feed_centre_two (w:=w) C.er eu uw ur M.we) (by
      rintro v (k | k) q
      · exact ux (by rw [← q,k]; exact M.hx)
      · exact uy (q.symm.trans k))
    (by rintro (k | k); exact adj_ne (C.load x M.hx).xe k.symm; exact M.ye k.symm) (fun k => adj_ne eu k)
  exact C.close M.we M.wr m [x]
    (fun v k xv => by
      rcases k with (k | k) | k
      · simp [k]
      · exact absurd (k ▸ xv) M.yX
      · exact absurd (k ▸ xv) ux)
    (by rintro ((k | k) | k); exact M.xw k.symm; exact adj_ne M.yw k.symm; exact adj_ne uw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)

/-- Nor with a site that serves two. -/
theorem f11' (C : Crown G r A B e X k) (M : Mid1 G r B e X x y w) (M' : Mid1 G r B e X x' y w) (ne : x ≠ x') {u : V}
    (eu : G.adj e u) (uw : G.adj u w) (ur : u ≠ r) (uy : u ≠ y) (size : 6 ≤ k + A e) : False := by
  have ux : ¬ X u := fun h => C.s3 h uw M.wr
  have fx : Feed G r A B e (fun v => v = x ∨ v = x' ∨ v = y) w 0 1 0 :=
    feed_two (C.load x M.hx) (C.load x' M'.hx) ne M.xy M'.xy M.yw M.yr M.ye M.xw M'.xw
  have m := fx.merge (feed_centre_two (w:=w) C.er eu uw ur M.we) (by
      rintro v (k | k | k) q
      · exact ux (by rw [← q,k]; exact M.hx)
      · exact ux (by rw [← q,k]; exact M'.hx)
      · exact uy (q.symm.trans k))
    (by rintro (k | k | k); exact adj_ne (C.load x M.hx).xe k.symm; exact adj_ne (C.load x' M'.hx).xe k.symm; exact M.ye k.symm)
    (fun k => adj_ne eu k)
  exact C.closeK M.we M.wr m [x,x']
    (fun v k xv => by
      rcases k with (k | k | k) | k
      · simp [k]
      · simp [k]
      · exact absurd (k ▸ xv) M.yX
      · exact absurd (k ▸ xv) ux)
    (by
      rintro ((k | k | k) | k)
      · exact M.xw k.symm
      · exact M'.xw k.symm
      · exact adj_ne M.yw k.symm
      · exact adj_ne uw k.symm)
    (by simp only [List.length_cons,List.length_nil]; omega) (by omega) (by omega)
end Crown

/-! ## Counting -/

theorem times_eq (J : V → Prop) (g : V → V) (v : V) : times G J g v = sites G (fun j => J j ∧ v = g j) := by
  classical
  unfold times sites
  exact total_congr fun j _ => by by_cases h : J j ∧ v = g j <;> simp [h]

theorem times_le_two {J : V → Prop} {g : V → V} {v : V}
    (no : ∀ i j k, J i → J j → J k → v = g i → v = g j → v = g k → i ≠ j → i ≠ k → j ≠ k → False) :
    times G J g v ≤ 2 := by
  apply Classical.byContradiction; intro h
  rw [times_eq] at h
  obtain ⟨a,ha,_⟩ := fresh (G:=G) (X:=fun j => J j ∧ v = g j) [] (by simp only [List.length_nil]; omega)
  obtain ⟨b,hb,nb⟩ := fresh (G:=G) (X:=fun j => J j ∧ v = g j) [a] (by simp only [List.length_cons,List.length_nil]; omega)
  obtain ⟨c,hc,nc⟩ := fresh (G:=G) (X:=fun j => J j ∧ v = g j) [a,b] (by simp only [List.length_cons,List.length_nil]; omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nb nc
  exact no a b c ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 (Ne.symm nb) (Ne.symm nc.1) (Ne.symm nc.2)

theorem sites_apart {p q : V → Prop} (h : ∀ v, p v → ¬ q v) : sites G p + sites G q = sites G (fun v => p v ∨ q v) := by
  classical
  unfold sites
  rw [← total_add]
  refine total_congr fun v _ => ?_
  by_cases a : p v
  · simp [a,h v a]
  · simp [a]

namespace Crown
variable {A B : Board V} {e : V} {X : V → Prop} {k : Nat}

/-- **A crown does not lose.** -/
theorem false (C : Crown G r A B e X k) : False := by
  classical
  obtain ⟨Y,hY⟩ := Classical.axiomOfChoice (r := fun x y => X x → ∃ w, G.adj x y ∧ G.adj y w ∧ G.adj w r) fun x => by
    by_cases hx : X x
    · obtain ⟨y,w,h⟩ := C.reach x hx; exact ⟨y,fun _ => ⟨w,h⟩⟩
    · exact ⟨x,fun h => absurd h hx⟩
  obtain ⟨W,hW⟩ := Classical.axiomOfChoice (r := fun y w => (∃ w, G.adj y w ∧ G.adj w r) → G.adj y w ∧ G.adj w r) fun y => by
    by_cases h : ∃ w, G.adj y w ∧ G.adj w r
    · obtain ⟨w,q⟩ := h; exact ⟨w,fun _ => q⟩
    · exact ⟨y,fun q => absurd q h⟩
  have M : ∀ x, X x → Mid1 G r B e X x (Y x) (W (Y x)) := fun x hx => by
    obtain ⟨w,a,b,c⟩ := hY x hx
    obtain ⟨b',c'⟩ := hW (Y x) ⟨w,b,c⟩
    exact C.mid hx a b' c'
  -- the sites in use, those with their own door, and the rest
  let P : V → Prop := fun y => ∃ x, X x ∧ y = Y x
  let Two : V → Prop := fun y => ∃ x x', X x ∧ X x' ∧ x ≠ x' ∧ y = Y x ∧ y = Y x'
  let H : V → Prop := fun y => P y ∧ A y = 0
  let Gd : V → Prop := fun y => P y ∧ (1 ≤ A y ∨ Two y)
  let Sg : V → Prop := fun y => P y ∧ ¬ (1 ≤ A y ∨ Two y)
  let ZD : V → Prop := fun w => G.adj w r ∧ A w = 0
  let DE : V → Prop := fun w => G.adj w r ∧ B w % 2 = 0
  have at' : ∀ {y x}, X x → y = Y x → Mid1 G r B e X x y (W y) := fun {y x} hx q => by rw [q]; exact M x hx
  -- how often a site is used
  have t0 : ∀ y, ¬ P y → times G X Y y = 0 := fun y h => times_zero fun x hx q => h ⟨x,hx,q⟩
  have t1 : ∀ y, ¬ Two y → times G X Y y ≤ 1 := fun y h => times_le fun i j hi hj a b =>
    Classical.byContradiction fun ne => h ⟨i,j,hi,hj,ne,a,b⟩
  have t2 : ∀ y, times G X Y y ≤ 2 := fun y => times_le_two fun i j k hi hj hk a b c ij ik jk =>
    C.f1' (at' hi a) (at' hj b) (at' hk c) ij ik jk
  have solid : ∀ y, 1 ≤ A y → ¬ Two y := by
    rintro y ay ⟨x,x',hx,hx',ne,a,b⟩; exact C.f1 (at' hx a) (at' hx' b) ne ay
  have sum := times_sum (G:=G) X Y
  have c1 : sites G X ≤ sites G H + sites G Gd := by
    rw [← sum]; unfold sites; rw [← total_add]
    refine total_le_total fun y _ => ?_
    by_cases py : P y
    · by_cases ay : 1 ≤ A y
      · have := t1 y (solid y ay)
        rw [if_pos (show Gd y from ⟨py,.inl ay⟩)]; omega
      · rw [if_pos (show H y from ⟨py,by omega⟩)]
        by_cases tw : Two y
        · rw [if_pos (show Gd y from ⟨py,.inr tw⟩)]; exact t2 y
        · have := t1 y tw; omega
    · rw [t0 y py]; exact Nat.zero_le _
  have c2 : sites G X ≤ sites G Gd + (sites G Gd + sites G Sg) := by
    rw [← sum]; unfold sites; rw [← total_add,← total_add]
    refine total_le_total fun y _ => ?_
    by_cases py : P y
    · by_cases g : 1 ≤ A y ∨ Two y
      · rw [if_pos (show Gd y from ⟨py,g⟩)]; have := t2 y; omega
      · rw [if_pos (show Sg y from ⟨py,g⟩)]; have := t1 y (fun q => g (.inr q)); omega
    · rw [t0 y py]; exact Nat.zero_le _
  -- doors
  have share : ∀ a b, Gd a → P b → a ≠ b → W a = W b → False := by
    rintro a b ⟨⟨x,hx,ax⟩,g⟩ ⟨x',hx',bx⟩ ne q
    have N := at' hx' bx
    rw [← q] at N
    have other : ∀ z, a = Y z → z ≠ x' := fun z h i => ne (h.trans ((congrArg Y i).trans bx.symm))
    rcases g with g | ⟨z,z',hz,hz',nz,e1,e2⟩
    · exact C.f4 (at' hx ax) N (other x ax) ne g
    · exact C.f4' (at' hz e1) (at' hz' e2) N nz (other z e1) (other z' e2) ne
  have door : ∀ y, P y → ZD (W y) := by
    rintro y ⟨x,hx,q⟩; have m := at' hx q; exact ⟨m.wr,C.f2 m⟩
  have doorE : ∀ y, Gd y → DE (W y) := by
    rintro y ⟨⟨x,hx,q⟩,g⟩
    have m := at' hx q
    refine ⟨m.wr,?_⟩
    rcases g with g | ⟨z,z',hz,hz',nz,e1,e2⟩
    · rw [C.f3 m g]
    · rw [C.f3' (at' hz e1) (at' hz' e2) nz]
  have even2 : k = 5 → sites G DE ≤ 2 := by
    intro k5
    obtain ⟨⟨v,vr,ev,bv⟩,evens⟩ := C.tight k5
    have d1 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by have := C.br; omega)
    have d2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0 ∧ v ≠ r) (a:=e) ⟨C.ee,C.er⟩
    have d3 := sites_drop (G:=G) (p:=fun v => (B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=v) ⟨⟨bv,vr⟩,(adj_ne ev).symm⟩
    have m := sites_mono (G:=G) (p:=DE) (q:=fun u => ((B u % 2 = 0 ∧ u ≠ r) ∧ u ≠ e) ∧ u ≠ v) fun w h =>
      ⟨⟨⟨h.2,adj_ne h.1⟩,fun q => C.s1 (q ▸ h.1)⟩,fun q => C.s2 ev (q ▸ h.1)⟩
    omega
  have gd2 : sites G Gd ≤ sites G DE :=
    sites_inj W doorE fun a b ha hb q => Classical.byContradiction fun ne => share a b ha hb.1 ne q
  have gdz : sites G Gd ≤ sites G ZD :=
    sites_inj W (fun y h => door y h.1) fun a b ha hb q => Classical.byContradiction fun ne => share a b ha hb.1 ne q
  -- empty sites of the root layer
  have PH : ∀ y, P y → ¬ G.adj y r ∧ y ≠ r ∧ y ≠ e := by
    rintro y ⟨x,hx,q⟩; have m := at' hx q
    exact ⟨fun h => C.s3 hx m.xy h,m.yr,m.ye⟩
  have HZ : ∀ v, H v → ¬ ZD v := fun v h z => (PH v h.1).1 z.1
  have all := sites_apart (G:=G) HZ
  have z1 := sites_drop (G:=G) (p:=fun v => A v = 0) (a:=r) C.ar
  have many := C.many
  have some := C.some
  have zeros := C.zeros
  have inZ : ∀ v, H v ∨ ZD v → A v = 0 ∧ v ≠ r := by
    rintro v (h | h)
    · exact ⟨h.2,(PH v h.1).2.1⟩
    · exact ⟨h.2,adj_ne h.1⟩
  have p2 : sites G Gd + sites G Sg = sites G P := by
    rw [sites_apart (G:=G) (p:=Gd) (q:=Sg) fun v a b => b.2 a.2]
    have a1 := sites_mono (G:=G) (p:=fun v => Gd v ∨ Sg v) (q:=P) fun v h => h.elim (·.1) (·.1)
    have a2 := sites_mono (G:=G) (p:=P) (q:=fun v => Gd v ∨ Sg v) fun v h => by
      by_cases g : 1 ≤ A v ∨ Two v
      · exact .inl ⟨h,g⟩
      · exact .inr ⟨h,g⟩
    omega
  rcases Within.cases C.near e with q | q | ⟨w,a,b⟩ | ⟨u,w,eu,uw,wr⟩
  · exact C.er q
  · exact C.s1 q
  · exact C.s2 a b
  have ur : u ≠ r := fun q => C.s1 (q ▸ eu)
  by_cases ae : 1 ≤ A e
  · -- a pebble of `A` at the centre
    have inj : ∀ a b, P a → P b → W a = W b → a = b := by
      rintro a b ⟨x,hx,ax⟩ ⟨x',hx',bx⟩ q
      apply Classical.byContradiction; intro ne
      have N := at' hx' bx
      rw [← q] at N
      exact C.f5 (at' hx ax) N (fun i => ne (ax.trans ((congrArg Y i).trans bx.symm))) ne ae
    have p1 : sites G P ≤ sites G ZD := sites_inj W door inj
    have z2 := sites_mono (G:=G) (p:=fun v => H v ∨ ZD v) (q:=fun v => A v = 0 ∧ v ≠ r) inZ
    have au := C.f9 eu uw wr ur (by omega)
    by_cases hu : P u
    · by_cases tw : Two u
      · obtain ⟨x,x',hx,hx',ne,a,b⟩ := tw
        exact C.f7 (at' hx a) (at' hx' b) ne eu (by omega)
      · have ngd : ¬ Gd u := fun g => g.2.elim (fun q => by omega) tw
        obtain ⟨x,hx,a⟩ := hu
        by_cases k6 : 6 ≤ k
        · exact C.f8' (at' hx a) eu (by omega)
        · have k5 : k = 5 := by omega
          have e2 := even2 k5
          refine C.f8 (at' hx a) eu ?_
          apply Classical.byContradiction; intro no
          have dw := door u ⟨x,hx,a⟩
          have d := sites_drop (G:=G) (p:=DE) (a:=W u) ⟨dw.1,by omega⟩
          have m := sites_inj (G:=G) (P:=Gd) (Q:=fun v => DE v ∧ v ≠ W u) W
            (fun y g => ⟨doorE y g,fun q => share y u g ⟨x,hx,a⟩ (fun i => ngd (i ▸ g)) q⟩)
            fun a b ha hb q => Classical.byContradiction fun ne => share a b ha hb.1 ne q
          omega
    · -- `u` is one more empty site, so the count is exact
      have d := sites_drop (G:=G) (p:=fun v => A v = 0 ∧ v ≠ r) (a:=u) ⟨au,ur⟩
      have m := sites_mono (G:=G) (p:=fun v => H v ∨ ZD v) (q:=fun v => (A v = 0 ∧ v ≠ r) ∧ v ≠ u) fun v h =>
        ⟨inZ v h,fun q => h.elim (fun h => hu (q ▸ h.1)) fun h => C.s2 eu (q ▸ h.1)⟩
      have aw := C.f10 eu uw wr ur
      have ex : ∃ y, P y ∧ W y = w := by
        apply Classical.byContradiction; intro no
        have d := sites_drop (G:=G) (p:=ZD) (a:=w) ⟨wr,aw⟩
        have m := sites_inj (G:=G) (P:=P) (Q:=fun v => ZD v ∧ v ≠ w) W
          (fun y py => ⟨door y py,fun q => no ⟨y,py,q⟩⟩) inj
        omega
      obtain ⟨y,py,q⟩ := ex
      have uy : u ≠ y := fun i => hu (i ▸ py)
      have g : 1 ≤ A y ∨ Two y := by
        apply Classical.byContradiction; intro ng
        have d := sites_drop (G:=G) (p:=Sg) (a:=y) ⟨py,ng⟩
        omega
      rcases g with g | ⟨z,z',hz,hz',nz,e1,e2⟩
      · obtain ⟨x,hx,yx⟩ := py
        have M' := at' hx yx
        rw [q] at M'
        exact C.f11 M' g eu uw ur uy
      · have M1 := at' hz e1
        have M2 := at' hz' e2
        rw [q] at M1 M2
        exact C.f11' M1 M2 nz eu uw ur uy (by omega)
  · -- the centre is empty in the root layer
    have z2 := sites_drop (G:=G) (p:=fun v => A v = 0 ∧ v ≠ r) (a:=e) ⟨by omega,C.er⟩
    have inE : ∀ v, H v ∨ ZD v → (A v = 0 ∧ v ≠ r) ∧ v ≠ e := fun v h =>
      ⟨inZ v h,fun q => h.elim (fun h => (PH v h.1).2.2 q) fun h => C.s1 (q ▸ h.1)⟩
    have z3 := sites_mono (G:=G) (p:=fun v => H v ∨ ZD v) (q:=fun v => (A v = 0 ∧ v ≠ r) ∧ v ≠ e) inE
    have none : sites G Sg = 0 := by
      apply Classical.byContradiction; intro no
      obtain ⟨y,py,ng⟩ := sites_some (G:=G) (p:=Sg) (by omega)
      have d := sites_drop (G:=G) (p:=ZD) (a:=W y) (door y py)
      have m := sites_inj (G:=G) (P:=Gd) (Q:=fun v => ZD v ∧ v ≠ W y) W
        (fun z g => ⟨door z g.1,fun q => share z y g py (fun i => ng (i ▸ g.2)) q⟩)
        fun a b ha hb q => Classical.byContradiction fun ne => share a b ha hb.1 ne q
      omega
    by_cases k5 : k = 5
    · have := even2 k5; omega
    have au := C.f9 eu uw wr ur (by omega)
    have hu : P u := by
      apply Classical.byContradiction; intro no
      have d := sites_drop (G:=G) (p:=fun v => (A v = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=u) ⟨⟨au,ur⟩,(adj_ne eu).symm⟩
      have m := sites_mono (G:=G) (p:=fun v => H v ∨ ZD v) (q:=fun v => ((A v = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ u) fun v h =>
        ⟨inE v h,fun q => h.elim (fun h => no (q ▸ h.1)) fun h => C.s2 eu (q ▸ h.1)⟩
      omega
    have tw : Two u := by
      apply Classical.byContradiction; intro no
      have d := sites_drop (G:=G) (p:=Sg) (a:=u) ⟨hu,fun g => g.elim (fun q => by omega) no⟩
      omega
    obtain ⟨x,x',hx,hx',ne,a,b⟩ := tw
    exact C.f7 (at' hx a) (at' hx' b) ne eu (by omega)
end Crown
end Seven
#print axioms Seven.Crown.false
