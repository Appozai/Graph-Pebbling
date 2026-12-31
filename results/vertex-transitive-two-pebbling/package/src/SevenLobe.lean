import SevenCan

/-! # Three full groups: lobes
    A group is two pairs on `a b`, a hub `h` next to both, a door `d` next to `h` and to the root. All sites are odd except
    the root, the three doors and the sites of `S`, which are left alone. `Trio.behind`: two groups behind their own two
    doors give two wins. `Trio.lobe`: two wins, or a group sits in a lobe, a region with its own door and one more site `q` as
    the only ways out. `Trio.apart`: two wins, or the lobes of two groups are disjoint and neither `q` is in the other lobe. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven.Tri
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {S : V → Prop}
open Ports

structure Grp (V : Type) where
  a : V
  b : V
  h : V
  d : V

structure Grp.Ok (G : Graph V) (r : V) (S : V → Prop) (g : Grp V) : Prop where
  ah : G.adj g.a g.h
  bh : G.adj g.b g.h
  hd : G.adj g.h g.d
  dr : G.adj g.d r
  ar : g.a ≠ r
  br : g.b ≠ r
  hr : g.h ≠ r
  aS : ¬ S g.a
  bS : ¬ S g.b
  hS : ¬ S g.h
  dS : ¬ S g.d
  ad : g.a ≠ g.d
  bd : g.b ≠ g.d

/-- The door of `g'` is not a site of `g`. -/
structure Off (g g' : Grp V) : Prop where
  ad : g.a ≠ g'.d
  bd : g.b ≠ g'.d
  hd : g.h ≠ g'.d
  dd : g.d ≠ g'.d

structure Trio (G : Graph V) (r : V) (S : V → Prop) (g₁ g₂ g₃ : Grp V) : Prop where
  two : Cutless G r S
  sr : ¬ S r
  o₁ : g₁.Ok G r S
  o₂ : g₂.Ok G r S
  o₃ : g₃.Ok G r S
  p₁₂ : Off g₁ g₂
  p₂₁ : Off g₂ g₁
  p₁₃ : Off g₁ g₃
  p₃₁ : Off g₃ g₁
  p₂₃ : Off g₂ g₃
  p₃₂ : Off g₃ g₂

def pr (g : Grp V) : Board V := single g.a 2 ⊞ single g.b 2

/-- The odd sites. -/
def Od (r : V) (S : V → Prop) (g₁ g₂ g₃ : Grp V) (v : V) : Prop := ¬ S v ∧ v ≠ r ∧ v ≠ g₁.d ∧ v ≠ g₂.d ∧ v ≠ g₃.d

noncomputable def full (r : V) (S : V → Prop) (g₁ g₂ g₃ : Grp V) : Board V :=
  onSet (Od r S g₁ g₂ g₃) ⊞ (pr g₁ ⊞ pr g₂ ⊞ pr g₃)

def Win (G : Graph V) (r : V) (S : V → Prop) (g₁ g₂ g₃ : Grp V) : Prop := Can G (full r S g₁ g₂ g₃) (single r 2)

variable {g₁ g₂ g₃ : Grp V}

theorem Trio.flip (t : Trio G r S g₁ g₂ g₃) : Trio G r S g₂ g₁ g₃ :=
  ⟨t.two,t.sr,t.o₂,t.o₁,t.o₃,t.p₂₁,t.p₁₂,t.p₂₃,t.p₃₂,t.p₁₃,t.p₃₁⟩
theorem Trio.rot (t : Trio G r S g₁ g₂ g₃) : Trio G r S g₂ g₃ g₁ :=
  ⟨t.two,t.sr,t.o₂,t.o₃,t.o₁,t.p₂₃,t.p₃₂,t.p₂₁,t.p₁₂,t.p₃₁,t.p₁₃⟩

theorem Win.flip (w : Win G r S g₁ g₂ g₃) : Win G r S g₂ g₁ g₃ := w.more fun v => by
  have : Od r S g₁ g₂ g₃ = Od r S g₂ g₁ g₃ := by
    funext v; unfold Od; apply propext
    constructor <;> rintro ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,d,c,e⟩
  simp only [full,addBoard,this]; omega
theorem Win.rot (w : Win G r S g₂ g₃ g₁) : Win G r S g₁ g₂ g₃ := w.more fun v => by
  have : Od r S g₂ g₃ g₁ = Od r S g₁ g₂ g₃ := by
    funext v; unfold Od; apply propext
    constructor <;> rintro ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,by assumption,by assumption,by assumption⟩
  simp only [full,addBoard,this]; omega

theorem single_two (x v : V) : single x 2 v = 2 * single x 1 v := by simp only [single]; split <;> rfl
theorem single_three (x v : V) : single x 3 v = 3 * single x 1 v := by simp only [single]; split <;> rfl

theorem held_pr (U : V → Prop) (g : Grp V) : held U g.a g.b = onSet U ⊞ pr g := rfl

/-- A play that needs an odd site and gives it back can be made in the middle of a region. -/
theorem Can.within {U : V → Prop} {X Y : Board V} {h : V} (c : Can G (X ⊞ single h 1) (single h 1 ⊞ Y)) (hU : U h) :
    Can G (onSet U ⊞ X) (onSet U ⊞ Y) := by
  classical
  have e : ∀ v, onSet U v = onSet (fun v => U v ∧ v ≠ h) v + single h 1 v := fun v => by
    simp only [onSet,single]
    by_cases x : v = h
    · subst x; simp [hU]
    · simp [x]
  have := (Can.refl (G := G) (onSet fun v => U v ∧ v ≠ h)).add c
  refine (this.more fun v => ?_).less fun v => ?_
  · have := e v; simp only [addBoard] at *; omega
  · have := e v; simp only [addBoard] at *; omega

theorem Grp.Ok.neutral {g : Grp V} (o : g.Ok G r S) {U : V → Prop} (h : U g.h) :
    Can G (onSet U ⊞ pr g) (onSet U ⊞ single g.d 1) := Can.within (Seven.neutral o.ah o.bh o.hd) h

/-- Two pebbles on a neighbour of the root. -/
theorem Can.last {A : Board V} {d : V} (a : G.adj d r) (c : Can G A (single d 1 ⊞ single d 1)) : Can G A (single r 1) :=
  c.trans ((Can.move a).more fun v => by have := single_two d v; simp only [addBoard] at *; omega)

theorem Can.both {A B : Board V} (c : Can G A (single r 1)) (c' : Can G B (single r 1)) : Can G (A ⊞ B) (single r 2) :=
  (c.add c').less fun v => by have := single_two r v; simp only [addBoard] at *; omega

theorem Trio.odd_a (t : Trio G r S g₁ g₂ g₃) : Od r S g₁ g₂ g₃ g₁.a :=
  ⟨t.o₁.aS,t.o₁.ar,t.o₁.ad,t.p₁₂.ad,t.p₁₃.ad⟩
theorem Trio.odd_b (t : Trio G r S g₁ g₂ g₃) : Od r S g₁ g₂ g₃ g₁.b :=
  ⟨t.o₁.bS,t.o₁.br,t.o₁.bd,t.p₁₂.bd,t.p₁₃.bd⟩
theorem Trio.odd_h (t : Trio G r S g₁ g₂ g₃) : Od r S g₁ g₂ g₃ g₁.h :=
  ⟨t.o₁.hS,t.o₁.hr,fun e => G.irrefl _ (e ▸ t.o₁.hd),t.p₁₂.hd,t.p₁₃.hd⟩

/-- The board split along a region. -/
theorem full_split {U : V → Prop} (h : ∀ v, U v → Od r S g₁ g₂ g₃ v) :
    leBoard (onSet U ⊞ onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U v) ⊞ (pr g₁ ⊞ pr g₂ ⊞ pr g₃)) (full r S g₁ g₂ g₃) := fun v => by
  have := onSet_two (P := U) (Q := fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U v) (O := Od r S g₁ g₂ g₃)
    (fun v a b => b.2 a) h (fun v a => a.1) v
  simp only [full,addBoard] at *; omega

/-- Regions of the trio: no site of `S`, not the root, and no neighbour of the root unless the root is a way out. -/
theorem door_out {U : V → Prop} {q d x : V} (sr : ¬ S r) (nr : ¬ U r) (ex : Exits G S U q d) (qr : q ≠ r) (dr : d ≠ r)
    (a : G.adj x r) : ¬ U x := fun h => by
  rcases ex x r h a nr sr with e | e
  · exact qr e.symm
  · exact dr e.symm

theorem Trio.behind_one (t : Trio G r S g₁ g₂ g₃) {U : V → Prop} (a₁ : U g₁.a) (b₁ : U g₁.b) (a₂ : U g₂.a) (b₂ : U g₂.b)
    (nr : ¬ U r) (nS : ∀ v, U v → ¬ S v) (ex : Exits G S U g₁.d g₂.d)
    (c : Can G (onSet (fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U v) ⊞ single g₃.a 2) (single g₁.d 1)) : Win G r S g₁ g₂ g₃ := by
  have d₁r : g₁.d ≠ r := fun e => G.irrefl _ (e ▸ t.o₁.dr)
  have d₂r : g₂.d ≠ r := fun e => G.irrefl _ (e ▸ t.o₂.dr)
  have out : ∀ x, G.adj x r → ¬ U x := fun x => door_out t.sr nr ex d₁r d₂r
  have sub : ∀ v, U v → Od r S g₁ g₂ g₃ v := fun v h =>
    ⟨nS v h,fun e => nr (e ▸ h),fun e => out _ t.o₁.dr (e ▸ h),fun e => out _ t.o₂.dr (e ▸ h),fun e => out _ t.o₃.dr (e ▸ h)⟩
  have h₂ : U g₂.h := Classical.byContradiction fun n => by
    rcases ex _ _ a₂ t.o₂.ah n t.o₂.hS with e | e
    · exact t.p₂₁.hd e
    · exact G.irrefl _ (e ▸ t.o₂.hd)
  have f := fork_out t.two ex d₁r d₂r nr nS (out _ t.o₁.dr) (out _ t.o₂.dr) t.p₁₂.dd a₁ b₁
  have n := t.o₂.neutral (U := U) h₂
  have w₁ : Can G (single g₂.d 1 ⊞ single g₂.d 1) (single r 1) := Can.last t.o₂.dr (Can.refl _)
  have w₂ : Can G (single g₁.d 1 ⊞ single g₁.d 1) (single r 1) := Can.last t.o₁.dr (Can.refl _)
  refine Can.more ?_ (full_split sub)
  have s₁ := ((n.left (pr g₁)).trans (((held_pr U g₁ ▸ f).left (single g₂.d 1)).more (B := onSet U ⊞ single g₂.d 1 ⊞ pr g₁)
    fun v => by simp only [addBoard]; omega)).add c
  refine (s₁.more fun v => ?_).trans ((Can.both w₁ w₂).more fun v => ?_)
  · simp only [addBoard,pr]; omega
  · simp only [addBoard]; omega

/-- **Two groups behind their own two doors** give two wins. -/
theorem Trio.behind (t : Trio G r S g₁ g₂ g₃) {U : V → Prop} (a₁ : U g₁.a) (b₁ : U g₁.b) (a₂ : U g₂.a) (b₂ : U g₂.b)
    (nr : ¬ U r) (nS : ∀ v, U v → ¬ S v) (ex : Exits G S U g₁.d g₂.d) : Win G r S g₁ g₂ g₃ := by
  have d₁r : g₁.d ≠ r := fun e => G.irrefl _ (e ▸ t.o₁.dr)
  have d₂r : g₂.d ≠ r := fun e => G.irrefl _ (e ▸ t.o₂.dr)
  have d₃r : g₃.d ≠ r := fun e => G.irrefl _ (e ▸ t.o₃.dr)
  have out : ∀ x, G.adj x r → ¬ U x := fun x => door_out t.sr nr ex d₁r d₂r
  have sub : ∀ v, U v → Od r S g₁ g₂ g₃ v := fun v h =>
    ⟨nS v h,fun e => nr (e ▸ h),fun e => out _ t.o₁.dr (e ▸ h),fun e => out _ t.o₂.dr (e ▸ h),fun e => out _ t.o₃.dr (e ▸ h)⟩
  have h₃ : ¬ U g₃.h := fun h => by
    rcases ex _ _ h t.o₃.hd (out _ t.o₃.dr) t.o₃.dS with e | e
    · exact t.p₁₃.dd e.symm
    · exact t.p₂₃.dd e.symm
  have a₃ : ¬ U g₃.a := fun h => by
    rcases ex _ _ h t.o₃.ah h₃ t.o₃.hS with e | e
    · exact t.p₃₁.hd e
    · exact t.p₃₂.hd e
  let P : V → Prop := fun v => Od r S g₁ g₂ g₃ v ∧ ¬ U v
  have pa : P g₃.a := ⟨⟨t.o₃.aS,t.o₃.ar,t.p₃₁.ad,t.p₃₂.ad,t.o₃.ad⟩,a₃⟩
  obtain ⟨u,v,hu,hv,uv,vd,vS⟩ := t.two (Join G P g₃.a) g₃.d d₃r ⟨_,.refl pa⟩ (fun h => h.last.1.2.1 rfl) (fun x h => h.last.1.1)
  have nPv : ¬ P v := fun h => hv (hu.tail uv h)
  have c := (go hu uv nPv).more (B := onSet P ⊞ single g₃.a 2) fun x => by
    have := single_two g₃.a x; simp only [addBoard]; omega
  have cases : v = r ∨ v = g₁.d ∨ v = g₂.d := by
    refine Classical.byContradiction fun n => ?_
    obtain ⟨n₁,n₂⟩ := not_or.1 n
    obtain ⟨n₂,n₃⟩ := not_or.1 n₂
    by_cases k : U v
    · rcases ex v u k (G.symm uv) hu.last.2 hu.last.1.1 with e | e
      · exact hu.last.1.2.2.1 e
      · exact hu.last.1.2.2.2.1 e
    · exact nPv ⟨⟨vS,n₁,n₂,n₃,vd⟩,k⟩
  rcases cases with e | e | e
  · subst e
    -- the first group is neutral, a pair of the second one goes to the first door
    have h₁ : U g₁.h := Classical.byContradiction fun n => by
      rcases ex _ _ a₁ t.o₁.ah n t.o₁.hS with e | e
      · exact G.irrefl _ (e ▸ t.o₁.hd)
      · exact t.p₁₂.hd e
    obtain ⟨x,j,xd⟩ := reach_exit t.two ex.swap d₂r nr nS a₂
    have w := go j xd (out _ t.o₁.dr)
    have n := t.o₁.neutral (U := U) h₁
    have k : Can G (onSet U ⊞ pr g₁ ⊞ single g₂.a 1) (single v 1) := by
      refine Can.last t.o₁.dr ((n.left _).trans ((w.left (single g₁.d 1)).more fun y => ?_))
      simp only [addBoard]; omega
    refine Can.more ?_ (full_split sub)
    refine (Can.both k c).more fun y => ?_
    have := single_two g₂.a y
    simp only [addBoard,pr,P]; omega
  · exact t.behind_one a₁ b₁ a₂ b₂ nr nS ex (e ▸ c)
  · refine (t.flip.behind_one a₂ b₂ a₁ b₁ nr nS ex.swap ?_).flip
    have : (fun v => Od r S g₂ g₁ g₃ v ∧ ¬ U v) = P := by
      funext v; unfold P Od; apply propext
      constructor <;> rintro ⟨⟨a,b,c,d,e⟩,f⟩ <;> exact ⟨⟨a,b,d,c,e⟩,f⟩
    rw [this]; exact e ▸ c

/-- A region holding the group of `g` whose only ways out are the door of `g` and one more site `q`. -/
structure Lobe (G : Graph V) (r : V) (S U : V → Prop) (q : V) (g : Grp V) : Prop where
  ha : U g.a
  hb : U g.b
  nr : ¬ U r
  nS : ∀ v, U v → ¬ S v
  ex : Exits G S U q g.d
  qr : q ≠ r
  qS : ¬ S q
  qd : q ≠ g.d
  uq : ¬ U q
  ud : ¬ U g.d

/-- No larger lobe for the same group. -/
def Top (G : Graph V) (r : V) (S U : V → Prop) (g : Grp V) : Prop :=
  ∀ U' q', Lobe G r S U' q' g → (∀ v, U v → U' v) → ∀ v, U' v → U v

theorem Grp.Ok.door {g : Grp V} (o : g.Ok G r S) : g.d ≠ r := fun e => G.irrefl _ (e ▸ o.dr)

theorem Lobe.out {U : V → Prop} {q x : V} {g : Grp V} (l : Lobe G r S U q g) (o : g.Ok G r S) (sr : ¬ S r)
    (a : G.adj x r) : ¬ U x := door_out sr l.nr l.ex l.qr o.door a

/-- A lobe and more: a region with ways out `x` and the door is again a lobe. -/
theorem mk_lobe {W : V → Prop} {g : Grp V} {x : V} (two : Cutless G r S) (sr : ¬ S r) (o : g.Ok G r S) (ha : W g.a) (hb : W g.b)
    (nr : ¬ W r) (nS : ∀ v, W v → ¬ S v) (ex : Exits G S W x g.d) (xr : x ≠ r) : Lobe G r S W x g := by
  obtain ⟨u,v,hu,hv,uv,vd,vS⟩ := two W g.d o.door ⟨_,ha⟩ nr nS
  have e : v = x := (ex u v hu uv hv vS).resolve_right vd
  subst e
  exact ⟨ha,hb,nr,nS,ex,xr,vS,vd,hv,door_out sr nr ex xr o.door o.dr⟩

/-- **A largest lobe does not grow.** -/
theorem Lobe.stuck {U W : V → Prop} {q x : V} {g : Grp V} (l : Lobe G r S U q g) (top : Top G r S U g) (two : Cutless G r S)
    (sr : ¬ S r) (o : g.Ok G r S) (le : ∀ v, U v → W v) (nr : ¬ W r) (nS : ∀ v, W v → ¬ S v) (ex : Exits G S W x g.d)
    (xr : x ≠ r) (hq : W q) : False :=
  l.uq (top W x (mk_lobe two sr o (le _ l.ha) (le _ l.hb) nr nS ex xr) le q hq)

theorem exists_top {U : V → Prop} {q : V} {g : Grp V} (l : Lobe G r S U q g) : ∃ U' q', Lobe G r S U' q' g ∧ Top G r S U' g := by
  classical
  have all : ∀ n (U : V → Prop) q, G.verts.length - card G U ≤ n → Lobe G r S U q g →
      ∃ U' q', Lobe G r S U' q' g ∧ Top G r S U' g := by
    intro n
    induction n with
    | zero =>
      intro U q h l
      refine ⟨U,q,l,fun U' q' l' le v hv => Classical.byContradiction fun nv => ?_⟩
      have a := card_lt (G := G) le hv nv
      have b : card G U' ≤ G.verts.length := by
        have := total_le_total (xs := G.verts) (f := fun x => if U' x then 1 else 0) (g := fun _ => 1) (fun x _ => by split <;> omega)
        refine Nat.le_trans ?_ (Nat.le_trans this (Nat.le_of_eq ?_))
        · unfold card; exact Nat.le_of_eq (total_congr fun x _ => by split <;> rfl)
        · generalize G.verts = L
          induction L with
          | nil => rfl
          | cons a L ih => simp only [total,List.length_cons] at *; omega
      omega
    | succ n ih =>
      intro U q h l
      by_cases t : Top G r S U g
      · exact ⟨U,q,l,t⟩
      · unfold Top at t
        obtain ⟨U',t⟩ := Classical.not_forall.1 t
        obtain ⟨q',t⟩ := Classical.not_forall.1 t
        obtain ⟨l',t⟩ := Classical.not_forall.1 t
        obtain ⟨le,t⟩ := Classical.not_forall.1 t
        obtain ⟨v,t⟩ := Classical.not_forall.1 t
        obtain ⟨hv,nv⟩ := Classical.not_forall.1 t
        have a := card_lt (G := G) le hv nv
        exact ih U' q' (by omega) l'
  exact all _ U q (Nat.le_refl _) l

/-- **Lobes exist**: two wins, or the first group sits in a lobe. -/
theorem Trio.lobe (t : Trio G r S g₁ g₂ g₃) : Win G r S g₁ g₂ g₃ ∨ ∃ U q, Lobe G r S U q g₁ ∧ Top G r S U g₁ := by
  let P : V → Prop := fun v => ¬ S v ∧ v ≠ r ∧ v ≠ g₁.d
  have Pa : P g₁.a := ⟨t.o₁.aS,t.o₁.ar,t.o₁.ad⟩
  have Pb : P g₁.b := ⟨t.o₁.bS,t.o₁.br,t.o₁.bd⟩
  have off : held P g₁.a g₁.b r = 0 := by
    simp [held,addBoard,onSet,single,P,Ne.symm t.o₁.ar,Ne.symm t.o₁.br]
  have start : Can G (full r S g₁ g₂ g₃) (held P g₁.a g₁.b) := by
    have n₂ := t.o₂.neutral (U := Od r S g₁ g₂ g₃) (by have := t.flip.odd_h; exact ⟨this.1,this.2.1,this.2.2.2.1,this.2.2.1,this.2.2.2.2⟩)
    have n₃ := t.o₃.neutral (U := Od r S g₁ g₂ g₃)
      (by have := t.rot.rot.odd_h; exact ⟨this.1,this.2.1,this.2.2.2.1,this.2.2.2.2,this.2.2.1⟩)
    have := (n₂.left (pr g₁ ⊞ pr g₃)).trans (((n₃.left (single g₂.d 1 ⊞ pr g₁)).more fun v => by simp only [addBoard]; omega).less
      (U := held P g₁.a g₁.b) fun v => ?_)
    · exact this.more fun v => by simp only [full,addBoard]; omega
    · simp only [held_pr,addBoard]
      have : onSet P v ≤ onSet (Od r S g₁ g₂ g₃) v + single g₃.d 1 v + single g₂.d 1 v := by
        by_cases p : P v
        · by_cases e₂ : v = g₂.d
          · subst e₂; simp [onSet,single,p]
          · by_cases e₃ : v = g₃.d
            · subst e₃; simp [onSet,single,p]; omega
            · have : Od r S g₁ g₂ g₃ v := ⟨p.1,p.2.1,p.2.2,e₂,e₃⟩
              simp [onSet,p,this]; omega
        · simp [onSet,p]
      omega
  rcases send_or_cut (G := G) (held P g₁.a g₁.b) r 2 off with h | ⟨R,nR,far,few⟩
  · exact .inl (start.trans (Can.deliver.2 h))
  · right
    have in1 := (held_units (G := G) (U := P) (a := g₁.a) (b := g₁.b) (R := R) (n := 0) (by omega)).1
    let W : V → Prop := fun v => R v ∧ P v
    have some : ∃ x, W x := by rcases in1 with h | h; exact ⟨_,h,Pa⟩; exact ⟨_,h,Pb⟩
    have key : ∀ u v, W u → ¬ W v → G.adj u v → v ≠ g₁.d → ¬ S v → OddExit G (held P g₁.a g₁.b) R v := by
      intro u v hu hv uv vd vS
      have vr : v ≠ r := fun e => far u hu.1 (e ▸ uv)
      have Pv : P v := ⟨vS,vr,vd⟩
      exact ⟨fun h => hv ⟨h,Pv⟩,held_odd.2 Pv,u,hu.1,uv⟩
    obtain ⟨u,y,hu,hy,uy,yd,yS⟩ := t.two W g₁.d t.o₁.door some (fun h => nR h.1) (fun x h => h.2.1)
    have ey := key u y hu hy uy yd yS
    have c1 := card_one (G := G) ey
    have both := (held_units (G := G) (U := P) (a := g₁.a) (b := g₁.b) (R := R)
      (n := card G (OddExit G (held P g₁.a g₁.b) R)) (by omega)).2 c1
    have ex : Exits G S W y g₁.d := by
      intro u v hu uv hv vS
      by_cases vd : v = g₁.d
      · exact .inr vd
      · left
        refine Classical.byContradiction fun ne => ?_
        have := card_two (G := G) ne (key u v hu hv uv vd vS) ey
        omega
    exact exists_top (mk_lobe t.two t.sr t.o₁ ⟨both.1,Pa⟩ ⟨both.2,Pb⟩ (fun h => nR h.1) (fun x h => h.2.1) ex
      (fun e => far u hu.1 (e ▸ uy)))

/-- **Lobes are apart**, or two wins. -/
theorem Trio.apart (t : Trio G r S g₁ g₂ g₃) {U₁ U₂ : V → Prop} {q₁ q₂ : V} (l₁ : Lobe G r S U₁ q₁ g₁) (l₂ : Lobe G r S U₂ q₂ g₂) :
    Win G r S g₁ g₂ g₃ ∨ ((∀ v, U₁ v → ¬ U₂ v) ∧ ¬ U₂ q₁ ∧ ¬ U₁ q₂) := by
  have d₂₁ : ¬ U₁ g₂.d := l₁.out t.o₁ t.sr t.o₂.dr
  have d₁₂ : ¬ U₂ g₁.d := l₂.out t.o₂ t.sr t.o₁.dr
  have dd := t.p₁₂.dd
  -- the union closes behind the two doors
  have close : (∀ u v, (U₁ u ∨ U₂ u) → G.adj u v → ¬ (U₁ v ∨ U₂ v) → ¬ S v → v = g₁.d ∨ v = g₂.d) → Win G r S g₁ g₂ g₃ := fun ex =>
    t.behind (U := fun v => U₁ v ∨ U₂ v) (.inl l₁.ha) (.inl l₁.hb) (.inr l₂.ha) (.inr l₂.hb) (fun h => h.elim l₁.nr l₂.nr)
      (fun v h => h.elim (l₁.nS v) (l₂.nS v)) ex
  have sides : ∀ u v, (U₁ u ∨ U₂ u) → G.adj u v → ¬ (U₁ v ∨ U₂ v) → ¬ S v → v = g₁.d ∨ v = g₂.d ∨ v = q₁ ∨ v = q₂ := by
    intro u v hu uv hv vS
    rcases hu with h | h
    · rcases l₁.ex u v h uv (fun k => hv (.inl k)) vS with e | e <;> simp [e]
    · rcases l₂.ex u v h uv (fun k => hv (.inr k)) vS with e | e <;> simp [e]
  -- the ways out of the common part
  have meet : (∃ x, U₁ x ∧ U₂ x) → ∀ c, c ≠ r → ∃ v, v ≠ c ∧ ((U₁ v ∧ v = q₂) ∨ (U₂ v ∧ v = q₁) ∨
      ((v = q₁ ∨ v = g₁.d) ∧ (v = q₂ ∨ v = g₂.d))) := by
    intro some c cr
    obtain ⟨u,v,hu,hv,uv,vc,vS⟩ := t.two (fun x => U₁ x ∧ U₂ x) c cr some (fun h => l₁.nr h.1) (fun x h => l₁.nS x h.1)
    refine ⟨v,vc,?_⟩
    by_cases v₁ : U₁ v
    · have v₂ : ¬ U₂ v := fun h => hv ⟨v₁,h⟩
      rcases l₂.ex u v hu.2 uv v₂ vS with e | e
      · exact .inl ⟨v₁,e⟩
      · exact absurd (e ▸ v₁) d₂₁
    · by_cases v₂ : U₂ v
      · rcases l₁.ex u v hu.1 uv v₁ vS with e | e
        · exact .inr (.inl ⟨v₂,e⟩)
        · exact absurd (e ▸ v₂) d₁₂
      · exact .inr (.inr ⟨l₁.ex u v hu.1 uv v₁ vS,l₂.ex u v hu.2 uv v₂ vS⟩)
  have q₁r := l₁.qr; have q₂r := l₂.qr
  by_cases a : U₂ q₁ <;> by_cases b : U₁ q₂
  · left
    refine close fun u v hu uv hv vS => ?_
    rcases sides u v hu uv hv vS with e | e | e | e
    · exact .inl e
    · exact .inr e
    · exact absurd (.inr (e ▸ a)) hv
    · exact absurd (.inl (e ▸ b)) hv
  · left
    by_cases e₂ : q₂ = g₁.d
    · refine close fun u v hu uv hv vS => ?_
      rcases sides u v hu uv hv vS with e | e | e | e
      · exact .inl e
      · exact .inr e
      · exact absurd (.inr (e ▸ a)) hv
      · exact .inl (e.trans e₂)
    · exfalso
      have none : ¬ ∃ x, U₁ x ∧ U₂ x := fun h => by
        obtain ⟨v,vc,k⟩ := meet h q₁ q₁r
        rcases k with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
        · exact b (y ▸ x)
        · exact vc y
        · rcases x with x | x
          · exact vc x
          · rcases y with y | y
            · exact e₂ (y.symm.trans x)
            · exact dd (x.symm.trans y)
      obtain ⟨u,v,hu,hv,uv,vc,vS⟩ := t.two U₁ g₁.d t.o₁.door ⟨_,l₁.ha⟩ l₁.nr l₁.nS
      have e : v = q₁ := (l₁.ex u v hu uv hv vS).resolve_right vc
      rcases l₂.ex v u (e ▸ a) (G.symm uv) (fun h => none ⟨u,hu,h⟩) (l₁.nS u hu) with k | k
      · exact b (k ▸ hu)
      · exact d₂₁ (k ▸ hu)
  · left
    by_cases e₂ : q₁ = g₂.d
    · refine close fun u v hu uv hv vS => ?_
      rcases sides u v hu uv hv vS with e | e | e | e
      · exact .inl e
      · exact .inr e
      · exact .inr (e.trans e₂)
      · exact absurd (.inl (e ▸ b)) hv
    · exfalso
      have none : ¬ ∃ x, U₁ x ∧ U₂ x := fun h => by
        obtain ⟨v,vc,k⟩ := meet h q₂ q₂r
        rcases k with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
        · exact vc y
        · exact a (y ▸ x)
        · rcases y with y | y
          · exact vc y
          · rcases x with x | x
            · exact e₂ (x.symm.trans y)
            · exact dd (x.symm.trans y)
      obtain ⟨u,v,hu,hv,uv,vc,vS⟩ := t.two U₂ g₂.d t.o₂.door ⟨_,l₂.ha⟩ l₂.nr l₂.nS
      have e : v = q₂ := (l₂.ex u v hu uv hv vS).resolve_right vc
      rcases l₁.ex v u (e ▸ b) (G.symm uv) (fun h => none ⟨u,h,hu⟩) (l₂.nS u hu) with k | k
      · exact a (k ▸ hu)
      · exact d₁₂ (k ▸ hu)
  · by_cases some : ∃ x, U₁ x ∧ U₂ x
    · left
      obtain ⟨v,vc,k⟩ := meet some q₁ q₁r
      obtain ⟨w,wc,k'⟩ := meet some g₁.d t.o₁.door
      have e₂ : q₂ = g₁.d := by
        rcases k with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
        · exact absurd (y ▸ x) b
        · exact absurd (y ▸ x) a
        · rcases x with x | x
          · exact absurd x vc
          · rcases y with y | y
            · exact y.symm.trans x
            · exact absurd (x.symm.trans y) dd
      have e₁ : q₁ = g₂.d := by
        rcases k' with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
        · exact absurd (y ▸ x) b
        · exact absurd (y ▸ x) a
        · rcases x with x | x
          · rcases y with y | y
            · exact absurd (y.trans e₂) wc
            · exact x.symm.trans y
          · exact absurd x wc
      refine close fun u v hu uv hv vS => ?_
      rcases sides u v hu uv hv vS with e | e | e | e
      · exact .inl e
      · exact .inr e
      · exact .inr (e.trans e₁)
      · exact .inl (e.trans e₂)
    · exact .inr ⟨fun v h k => some ⟨v,h,k⟩,a,b⟩
end Seven.Tri
#print axioms Seven.Tri.Trio.behind
#print axioms Seven.Tri.Trio.lobe
#print axioms Seven.Tri.Trio.apart
