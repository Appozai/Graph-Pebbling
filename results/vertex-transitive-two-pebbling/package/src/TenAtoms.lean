import TenBounds
/-!
Vertex cuts in finite connected vertex-transitive graphs. Work with two
nonempty separated shores. A minimum cut maximizes their combined size m.
An atom is a shore of least size a among maximizers.
-/
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub.EccTwo
namespace TenAtoms
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
  {A B C D : V → Prop} {a m : Nat}

structure Sep (G : Graph V) (A C : V → Prop) : Prop where
  left : ∃ v, A v
  right : ∃ v, C v
  apart : ∀ x y, A x → C y → x ≠ y ∧ ¬ G.adj x y

theorem Sep.swap (s : Sep G A C) : Sep G C A :=
  ⟨s.right,s.left, fun x y i j => ⟨(s.apart y x j i).1.symm,fun e => (s.apart y x j i).2 (G.symm e)⟩⟩

theorem Sep.dis (s : Sep G A C) (v : V) (h : A v) : ¬ C v :=
  fun j => (s.apart v v h j).1 rfl

def gap (A C : V → Prop) (v : V) := ¬ A v ∧ ¬ C v

theorem size_gap (s : Sep G A C) :
    sites G A + sites G C + sites G (gap A C) = G.order := by
  classical
  rw [sites_apart s.dis, ← total_one (G := G)]
  unfold sites
  rw [← total_add]
  refine total_congr fun v _ => ?_
  by_cases ha : A v <;> by_cases hc : C v <;> simp [gap,ha,hc]

theorem ie (G : Graph V) (A B : V → Prop) :
    sites G (fun v => A v ∧ B v) + sites G (fun v => A v ∨ B v) =
      sites G A + sites G B := by
  classical
  unfold sites
  rw [← total_add,← total_add]
  refine total_congr fun v _ => ?_
  by_cases ha : A v <;> by_cases hb : B v <;> simp [ha,hb]

theorem least {X : Type} (P : X → Prop) (f : X → Nat) (u : X) (ok : P u) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  suffices h : ∀ n, ∀ x, f x = n → P x → ∃ z, P z ∧ ∀ y, P y → f z ≤ f y from h _ u rfl ok
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx px
    by_cases better : ∃ y, P y ∧ f y < n
    · obtain ⟨y,py,lt⟩ := better
      exact ih _ lt y rfl py
    exact ⟨x,px,fun y py => Nat.le_of_not_lt fun lt => better ⟨y,py,hx ▸ lt⟩⟩

structure Best (G : Graph V) (m a : Nat) : Prop where
  upper : ∀ {A C : V → Prop}, Sep G A C → sites G A + sites G C ≤ m
  lower : ∀ {A C : V → Prop}, Sep G A C → sites G A + sites G C = m → a ≤ sites G A

structure Atom (G : Graph V) (m a : Nat) (A C : V → Prop) : Prop extends Sep G A C where
  sum : sites G A + sites G C = m
  small : sites G A = a

theorem choose (s : Sep G A C) :
    ∃ m a, Best G m a ∧ ∃ X Y, Atom G m a X Y := by
  let f := fun p : (V → Prop) × (V → Prop) => sites G (gap p.1 p.2)
  obtain ⟨⟨X,Y⟩,h,lo⟩ := least (fun p => Sep G p.1 p.2) f (A,C) s
  let m := sites G X + sites G Y
  have up : ∀ {U W}, Sep G U W → sites G U + sites G W ≤ m := by
    intro U W hw
    have b : sites G (gap X Y) ≤ sites G (gap U W) := lo (U,W) hw
    have c := size_gap (G := G) (A := X) (C := Y) h
    have d := size_gap hw
    unfold m; omega
  obtain ⟨⟨I,J⟩,⟨p,e⟩,l⟩ := least (fun q : (V → Prop) × (V → Prop) =>
    Sep G q.1 q.2 ∧ sites G q.1 + sites G q.2 = m) (fun q => sites G q.1) (X,Y) ⟨h,rfl⟩
  exact ⟨m,sites G I,⟨up,fun {U W} u w => l (U,W) ⟨u,w⟩⟩,I,J,⟨p,e,rfl⟩⟩

/-- An atom that meets a shore of a maximum separation stays in that shore
whenever the opposite shore is at least as large as the atom. -/
theorem inside (f : Best G m a) (s : Atom G m a A C) (t : Sep G B D)
    (u : sites G B + sites G D = m) (v : a ≤ sites G D)
    {x : V} (ax : A x) (bx : B x) : ∀ y, A y → B y := by
  have i : Sep G (fun y => A y ∧ B y) (fun z => C z ∨ D z) := by
    obtain ⟨z,z1⟩ := s.right
    exact ⟨⟨x,ax,bx⟩,⟨z,.inl z1⟩,fun y z hy hz =>
      hz.elim (s.apart y z hy.1) (t.apart y z hy.2)⟩
  have b := f.upper i
  have p := ie G A B
  have q := ie G C D
  have sa := s.small
  have sc := s.sum
  have one := sites_drop (G := G) (p := fun y => A y ∧ B y) (a := x) ⟨ax,bx⟩
  have j : Sep G (fun y => A y ∨ B y) (fun z => C z ∧ D z) :=
    ⟨⟨x,.inl ax⟩,sites_some (G:=G) (p:=fun z => C z ∧ D z) (by omega),fun y z hy hz =>
      hy.elim (fun h => s.apart y z h hz.1) (fun h => t.apart y z h hz.2)⟩
  have b' := f.upper j
  have small := f.lower i (by omega)
  intro y h
  exact (sites_full (G:=G) (p:=fun z => A z ∧ B z) (q:=A) (fun _ t => t.1) (by omega) y h).2

theorem block (f : Best G m a) (s : Atom G m a A C) (t : Atom G m a B D)
    {x : V} (ax : A x) (off : gap B D x) : ∀ y, A y → gap B D y := by
  intro y ay
  have lo := f.lower t.toSep.swap (by rw [Nat.add_comm,t.sum])
  exact ⟨fun by' => off.1 (inside f s t.toSep t.sum lo ay by' x ax),
    fun dy => off.2 (inside f s t.toSep.swap (by rw [Nat.add_comm,t.sum])
      (Nat.le_of_eq t.small.symm) ay dy x ax)⟩

def pre (e : GraphIso G G) (S : V → Prop) (x : V) := S (e.toFun x)

theorem pre_sites (e : GraphIso G G) (S : V → Prop) : sites G (pre e S) = sites G S := by
  classical
  exact e.symm.mapBoard_mass (fun v => if S v then 1 else 0)

theorem transport (s : Atom G m a A C) (e : GraphIso G G) :
    Atom G m a (pre e A) (pre e C) := by
  have lift : ∀ S : V → Prop, (∃ x, S x) → ∃ y, pre e S y := by
    rintro S ⟨x,h⟩
    exact ⟨e.invFun x,by unfold pre; rwa [e.right_inv]⟩
  refine ⟨⟨lift _ s.left,lift _ s.right,?_⟩,by rw [pre_sites,pre_sites,s.sum],
    by rw [pre_sites,s.small]⟩
  intro x y hx hy
  have p := s.apart _ _ hx hy
  exact ⟨fun eq => p.1 (congrArg e.toFun eq),fun ex => p.2 (e.map_adj ex)⟩

theorem through (tr : TransitiveAt G r) (s : Atom G m a A C) (v : V) :
    ∃ X Y, Atom G m a X Y ∧ X v := by
  obtain ⟨x,hx⟩ := s.left
  obtain ⟨e,i⟩ := tr x
  obtain ⟨u,j⟩ := tr v
  refine ⟨_,_,transport (transport s e.symm) u,?_⟩
  change A (e.invFun (u.toFun v))
  rwa [j,← i,e.left_inv]


theorem touches (f : Best G m a) (s : Sep G A C) (sum : sites G A + sites G C = m)
    {w : V} (hw : gap A C w) : ∃ x, A x ∧ G.adj w x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨y,cy⟩ := s.right
  have t : Sep G A (fun v => C v ∨ v = w) := by
    refine ⟨s.left,⟨y,.inl cy⟩,?_⟩
    rintro x z ax (cz|rfl)
    · exact s.apart x z ax cz
    exact ⟨fun e => hw.1 (e ▸ ax),fun e => no ⟨x,ax,G.symm e⟩⟩
  have p := f.upper t
  have eq := sites_apart (G:=G) (p:=C) (q:=fun v => v = w) (fun v h e => hw.2 (e ▸ h))
  rw [sites_eq] at eq
  omega

theorem has_gap (c : Connected G) (s : Sep G A C) : ∃ w, gap A C w := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,ax⟩ := s.left
  obtain ⟨z,cz⟩ := s.right
  have edge : ∀ u v, A u → G.adj u v → A v := fun u v h e =>
    Classical.byContradiction fun j => no ⟨v,j,fun k => (s.apart u v h k).2 e⟩
  have path : ∀ {u v d}, WalkLen G u v d → A u → A v := by
    intro u v d walk
    induction walk with
    | refl => exact id
    | step e _ ih => exact fun h => ih (edge _ _ h e)
  obtain ⟨_,p⟩ := c x z
  exact s.dis z (path p ax) cz

/-- Every minimum separator contains at least two atoms' worth of vertices. -/
theorem twice (c : Connected G) (tr : TransitiveAt G r)
    (f : Best G m a) (s : Atom G m a A C) : 2*a + m ≤ G.order := by
  obtain ⟨w,hw⟩ := has_gap c s.toSep
  obtain ⟨x,ax,wx⟩ := touches f s.toSep s.sum hw
  obtain ⟨z,cz,wz⟩ := touches f s.toSep.swap (by rw [Nat.add_comm,s.sum]) (w:=w) ⟨hw.2,hw.1⟩
  obtain ⟨B,D,t,bw⟩ := through tr s w
  obtain ⟨X,Y,u,xz⟩ := through tr s z
  have off := block f t s bw hw
  have sub : ∀ v, X v → C v := inside f u s.toSep.swap (by rw [Nat.add_comm,s.sum])
    (Nat.le_of_eq s.small.symm) xz cz
  have i : gap B D x := ⟨fun bx => (off x bx).1 ax,fun dx => (t.apart _ _ bw dx).2 wx⟩
  have j : gap B D z := ⟨fun bz => (off z bz).2 cz,fun dz => (t.apart _ _ bw dz).2 wz⟩
  have many : sites G (fun v => A v ∨ X v) ≤ sites G (gap B D) :=
    sites_mono fun v h => h.elim (block f s t ax i v) (block f u t xz j v)
  have dis := sites_apart (G:=G) (p:=A) (q:=X) fun v av xv => s.dis v av (sub v xv)
  have e := size_gap t.toSep
  rw [t.sum] at e
  rw [s.small,u.small] at dis
  omega

/-- Size of the closed neighbourhood, including the centre. -/
noncomputable def width (G : Graph V) (v : V) : Nat :=
  sites G (fun u => u = v ∨ G.adj v u)

theorem shore_bound (s : Atom G m a A C) {v : V} (h : A v) :
    width G v + m ≤ G.order + a := by
  have sub : width G v ≤ sites G (fun u => A u ∨ gap A C u) := by
    apply sites_mono
    rintro y (e|e)
    · exact .inl (e.symm ▸ h)
    by_cases hy : A y
    · exact .inl hy
    exact .inr ⟨hy,fun cy => (s.apart v y h cy).2 e⟩
  have l := sites_or (G:=G) A (gap A C)
  have g := size_gap s.toSep
  rw [s.sum] at g
  have := s.small
  omega

theorem cut_bound (c : Connected G) (tr : TransitiveAt G r) (s : Sep G A C) (v : V) :
    2 * width G v ≤ 3 * sites G (gap A C) := by
  obtain ⟨m,a,f,X,Y,t⟩ := choose s
  obtain ⟨U,W,p,h⟩ := through tr t v
  have b := twice c tr f t
  have k := shore_bound p h
  have g := size_gap s
  have e := f.upper s
  omega

/-- Connected vertex-transitive graphs with sufficiently large closed degree
remain connected after any deletion of fewer than k vertices. -/
theorem connected_of_width (c : Connected G) (tr : TransitiveAt G r)
    {k : Nat} (n : k + 1 ≤ G.order) (deg : 3*k ≤ 2*width G r + 2) : IsKConnected G k := by
  refine ⟨n,?_⟩
  intro S len u v hu hv
  apply Classical.byContradiction
  intro bad
  let P : V → Prop := fun x => WalkAvoid G S u x
  let Q : V → Prop := fun x => x ∉ S ∧ ¬ P x
  have s : Sep G P Q := by
    refine ⟨⟨u,.refl hu⟩,⟨v,hv,bad⟩,?_⟩
    intro x y hx hy
    exact ⟨fun e => hy.2 (e ▸ hx), fun e =>
      hy.2 (walkAvoid_symm (.step hy.1 (G.symm e) (walkAvoid_symm hx)))⟩
  have h : sites G (gap P Q) ≤ sites G (fun x => x ∈ S) := sites_mono fun x hx =>
    Classical.byContradiction fun j => hx.2 ⟨j,hx.1⟩
  have := sites_list (G:=G) S
  have := cut_bound c tr s r
  omega

end TenAtoms
#print axioms TenAtoms.cut_bound
#print axioms TenAtoms.connected_of_width
