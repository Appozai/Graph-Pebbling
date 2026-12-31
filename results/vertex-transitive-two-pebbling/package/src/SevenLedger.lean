import SevenGives

/-! # Counting groups against sites
    Graph-free part. `R` is a set of groups, `S` a set of sites, `T i z` says that group `i` touches `z`, and
    `D i z` that `i` alone puts two pebbles on `z`. No three groups of `R` touch one site, and a site where a
    group is double is touched by no other group of `R`. A group that is not double touches at least `3 - s`
    sites, two such groups without a common site at least `6 - s` together, and `s ≤ 3`.
    `all_owned`: with `s` more groups than sites, `s = 0` and at every site some group is double.
    `one_less`: the residual configuration when there are `s - 1` more groups than sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V}

theorem sites_mono {p q : V → Prop} (h : ∀ v, p v → q v) : sites G p ≤ sites G q := by
  classical
  unfold sites
  refine total_le_total fun v _ => ?_
  by_cases a : p v
  · rw [if_pos a,if_pos (h v a)]; omega
  · rw [if_neg a]; omega

theorem sites_eq (a : V) : sites G (fun v => v = a) = 1 := by
  classical
  have := mass_single G a 1
  rw [← this]; unfold sites mass
  exact total_congr fun v _ => by simp [single]

theorem sites_or (p q : V → Prop) : sites G (fun v => p v ∨ q v) ≤ sites G p + sites G q := by
  classical
  unfold sites
  rw [← total_add]
  refine total_le_total fun v _ => ?_
  by_cases a : p v <;> by_cases b : q v <;> simp [a,b]

/-- Take one site out. -/
theorem sites_drop {p : V → Prop} {a : V} (h : p a) : sites G p = 1 + sites G (fun v => p v ∧ v ≠ a) := by
  classical
  rw [← sites_eq (G := G) a]
  unfold sites
  rw [← total_add]
  refine total_congr fun v _ => ?_
  by_cases e : v = a
  · subst e; simp [h]
  · by_cases b : p v <;> simp [b,e]

theorem sites_some {p : V → Prop} (h : 1 ≤ sites G p) : ∃ v, p v := by
  classical
  apply Classical.byContradiction
  intro no
  have : sites G p = 0 := total_zero_of_all_zero fun v _ => if_neg fun h => no ⟨v,h⟩
  omega

theorem sites_two {p : V → Prop} (h : 2 ≤ sites G p) (a : V) : ∃ v, p v ∧ v ≠ a := by
  by_cases pa : p a
  · have := sites_drop (G := G) pa
    exact sites_some (G := G) (by omega)
  · obtain ⟨v,pv⟩ := sites_some (G := G) (p := p) (by omega)
    exact ⟨v,pv,fun e => pa (e ▸ pv)⟩

/-- A subset of the same size is everything. -/
theorem sites_full {p q : V → Prop} (h : ∀ v, p v → q v) (le : sites G q ≤ sites G p) : ∀ v, q v → p v := by
  intro v qv
  apply Classical.byContradiction
  intro no
  have a := sites_drop (G := G) qv
  have b : sites G p ≤ sites G (fun x => q x ∧ x ≠ v) := sites_mono fun x px => ⟨h x px,fun e => no (e ▸ px)⟩
  omega

theorem sites_only {p : V → Prop} (one : sites G p ≤ 1) {a b : V} (ha : p a) (hb : p b) : b = a := by
  apply Classical.byContradiction
  intro ne
  have := sites_drop (G := G) ha
  have := sites_drop (G := G) (p := fun v => p v ∧ v ≠ a) (a := b) ⟨hb,ne⟩
  omega

theorem ledger_swap (l l' : List V) (f : V → V → Nat) :
    total l (fun a => total l' fun b => f a b) = total l' fun b => total l fun a => f a b := by
  induction l with
  | nil => simp only [total_nil]; exact (total_zero_of_all_zero fun _ _ => rfl).symm
  | cons x xs ih => simp only [total_cons,ih]; rw [← total_add]

open Classical in
/-- Weight of a group. -/
noncomputable def gweight (G : Graph V) (T D : V → V → Prop) (i : V) : Nat :=
  if ∃ z, D i z then 2 else sites G (T i)

open Classical in
/-- Total weight of the groups in `R`. -/
noncomputable def gload (G : Graph V) (R : V → Prop) (g : V → Nat) : Nat :=
  total G.verts fun i => if R i then g i else 0

theorem load_pull {R : V → Prop} {g : V → Nat} {u : V} (h : R u) :
    gload G R g = g u + gload G (fun i => R i ∧ i ≠ u) g := by
  classical
  have := mass_single G u (g u)
  rw [← this]; unfold gload mass
  rw [← total_add]
  refine total_congr fun v _ => ?_
  by_cases e : v = u
  · subst e; simp [h,single]
  · by_cases b : R v <;> simp [b,e,single]

theorem load_two {R : V → Prop} {g : V → Nat} (h : ∀ i, R i → 2 ≤ g i) : 2 * sites G R ≤ gload G R g := by
  classical
  unfold gload sites
  rw [← total_scale_left]
  refine total_le_total fun v _ => ?_
  by_cases a : R v
  · simp only [if_pos a]; have := h v a; omega
  · simp only [if_neg a]; omega

/-- The rules of the ledger. -/
structure Ledger (G : Graph V) (R S : V → Prop) (T D : V → V → Prop) (s : Nat) : Prop where
  small : s ≤ 3
  into : ∀ i, R i → ∀ z, T i z → S z
  touch : ∀ i z, D i z → T i z
  three : ∀ i j m z, R i → R j → R m → i ≠ j → i ≠ m → j ≠ m → T i z → T j z → T m z → False
  priv : ∀ i j z, R i → R j → i ≠ j → D i z → T j z → False
  one : ∀ i, R i → (¬ ∃ z, D i z) → 3 ≤ sites G (T i) + s
  two : ∀ i j, R i → R j → i ≠ j → (¬ ∃ z, D i z) → (¬ ∃ z, D j z) → (∀ z, T i z → T j z → False) →
    6 ≤ sites G (T i) + sites G (T j) + s

namespace Ledger
variable {R S : V → Prop} {T D : V → V → Prop} {s : Nat}

/-- Some group is double at `z`. -/
def Owned (R : V → Prop) (D : V → V → Prop) (z : V) : Prop := ∃ i, R i ∧ D i z

/-- Two groups that are not double touch `z`. -/
def Twice (R : V → Prop) (T D : V → V → Prop) (z : V) : Prop :=
  ∃ i j, R i ∧ R j ∧ i ≠ j ∧ (¬ ∃ z, D i z) ∧ (¬ ∃ z, D j z) ∧ T i z ∧ T j z

/-- The balance: weights and slacks. -/
theorem balance (L : Ledger G R S T D s) : ∃ sl : V → Nat,
    gload G R (gweight G T D) + gload G S sl = 2 * sites G S ∧
    (∀ z, S z → sl z = 0 → Owned R D z ∨ Twice R T D z) ∧
    ∀ z, S z → sl z ≤ 1 → Owned R D z ∨ ∃ i, R i ∧ (¬ ∃ z, D i z) ∧ T i z := by
  classical
  let own : V → V := fun i => if h : ∃ z, D i z then Classical.choose h else i
  have ow : ∀ i, (∃ z, D i z) → D i (own i) := fun i h => by
    simp only [own,dif_pos h]; exact Classical.choose_spec h
  let c : V → V → Nat := fun i z => if R i then
    (if ∃ z, D i z then (if z = own i then 2 else 0) else if T i z then 1 else 0) else 0
  let col : V → Nat := fun z => total G.verts fun i => c i z
  -- one column
  have column : ∀ z, col z ≤ 2 ∧ (col z = 2 → Owned R D z ∨ Twice R T D z) ∧
      (1 ≤ col z → Owned R D z ∨ ∃ i, R i ∧ (¬ ∃ z, D i z) ∧ T i z) := by
    intro z
    by_cases o : Owned R D z
    · refine ⟨?_,fun _ => .inl o,fun _ => .inl o⟩
      obtain ⟨i,ri,di⟩ := o
      have e : col z ≤ mass G (single i 2) := by
        refine total_le_total fun j _ => ?_
        by_cases ji : j = i
        · subst ji; simp only [c,single,if_true]; split <;> (try split) <;> (try split) <;> omega
        · have no : ¬ T j z ∨ ¬ R j := by
            by_cases rj : R j
            · exact .inl fun t => L.priv i j z ri rj (fun e => ji e.symm) di t
            · exact .inr rj
          have : c j z = 0 := by
            rcases no with t | t
            · simp only [c,if_neg t]
              by_cases dj : ∃ z, D j z
              · have : ¬ z = own j := fun e => t (e ▸ L.touch _ _ (ow j dj))
                simp only [if_pos dj,if_neg this]; split <;> rfl
              · simp only [if_neg dj]; split <;> rfl
            · simp only [c,if_neg t]
          rw [this]; omega
      rw [mass_single] at e; exact e
    · have e : col z = sites G fun i => R i ∧ (¬ ∃ z, D i z) ∧ T i z := by
        refine total_congr fun j _ => ?_
        by_cases rj : R j
        · by_cases dj : ∃ z, D j z
          · have : ¬ z = own j := fun e => o ⟨j,rj,e ▸ ow j dj⟩
            simp only [c,if_pos rj,if_pos dj,if_neg this]; rw [if_neg fun h => h.2.1 dj]
          · by_cases t : T j z
            · simp only [c,if_pos rj,if_neg dj,if_pos t]; rw [if_pos ⟨rj,dj,t⟩]
            · simp only [c,if_pos rj,if_neg dj,if_neg t]; rw [if_neg fun h => t h.2.2]
        · simp only [c,if_neg rj]; rw [if_neg fun h => rj h.1]
      refine ⟨?_,fun h => .inr ?_,fun h => .inr (sites_some (G := G) (by omega))⟩
      · apply Classical.byContradiction
        intro big
        obtain ⟨i,hi⟩ := sites_some (G := G) (p := fun i => R i ∧ (¬ ∃ z, D i z) ∧ T i z) (by omega)
        have a := sites_drop (G := G) (p := fun i => R i ∧ (¬ ∃ z, D i z) ∧ T i z) (a := i) hi
        obtain ⟨j,hj,ji⟩ := sites_some (G := G) (p := fun j => (R j ∧ (¬ ∃ z, D j z) ∧ T j z) ∧ j ≠ i) (by omega)
        have b := sites_drop (G := G) (p := fun j => (R j ∧ (¬ ∃ z, D j z) ∧ T j z) ∧ j ≠ i) ⟨hj,ji⟩
        obtain ⟨m,⟨hm,mi⟩,mj⟩ := sites_some (G := G)
          (p := fun m => ((R m ∧ (¬ ∃ z, D m z) ∧ T m z) ∧ m ≠ i) ∧ m ≠ j) (by omega)
        exact L.three i j m z hi.1 hj.1 hm.1 ji.symm mi.symm mj.symm hi.2.2 hj.2.2 hm.2.2
      · obtain ⟨i,hi⟩ := sites_some (G := G) (p := fun i => R i ∧ (¬ ∃ z, D i z) ∧ T i z) (by omega)
        obtain ⟨j,hj,ji⟩ := sites_two (G := G) (p := fun i => R i ∧ (¬ ∃ z, D i z) ∧ T i z) (by omega) i
        exact ⟨i,j,hi.1,hj.1,ji.symm,hi.2.1,hj.2.1,hi.2.2,hj.2.2⟩
  -- one row
  have row : ∀ i, total G.verts (fun z => c i z) = if R i then gweight G T D i else 0 := by
    intro i
    by_cases ri : R i
    · rw [if_pos ri]
      by_cases di : ∃ z, D i z
      · rw [gweight,if_pos di,← mass_single G (own i) 2]
        exact total_congr fun z _ => by simp only [c,if_pos ri,if_pos di,single]
      · rw [gweight,if_neg di]
        exact total_congr fun z _ => by simp only [c,if_pos ri,if_neg di]
    · rw [if_neg ri]; exact total_zero_of_all_zero fun z _ => by simp only [c,if_neg ri]
  have sum : gload G R (gweight G T D) = total G.verts fun z => if S z then col z else 0 := by
    have : gload G R (gweight G T D) = total G.verts fun i => total G.verts fun z => c i z :=
      total_congr fun i _ => (row i).symm
    rw [this,ledger_swap]
    refine total_congr fun z _ => ?_
    by_cases sz : S z
    · rw [if_pos sz]
    · rw [if_neg sz]
      refine total_zero_of_all_zero fun i _ => ?_
      by_cases ri : R i
      · have t : ¬ T i z := fun t => sz (L.into i ri z t)
        by_cases di : ∃ z, D i z
        · have : ¬ z = own i := fun e => t (e ▸ L.touch _ _ (ow i di))
          simp only [c,if_pos ri,if_pos di,if_neg this]
        · simp only [c,if_pos ri,if_neg di,if_neg t]
      · simp only [c,if_neg ri]
  refine ⟨fun z => 2 - col z,?_,fun z _ h => (column z).2.1 (by
      have := (column z).1; have h : 2 - col z = 0 := h; omega),
    fun z _ h => (column z).2.2 (by have h : 2 - col z ≤ 1 := h; omega)⟩
  rw [sum]; unfold gload sites
  rw [← total_add,← total_scale_left]
  refine total_congr fun z _ => ?_
  have := (column z).1
  by_cases sz : S z
  · simp only [if_pos sz]; omega
  · simp only [if_neg sz]

theorem slack_one {sl : V → Nat} {z : V} (h : S z) : sl z ≤ gload G S sl := by
  have := load_pull (G := G) (g := sl) h; omega

theorem weigh_eq {i : V} (h : ¬ ∃ z, D i z) : gweight G T D i = sites G (T i) := by simp only [gweight,if_neg h]

theorem weigh_two {i : V} (h : ∃ z, D i z) : gweight G T D i = 2 := by simp only [gweight,if_pos h]

/-- With `s ≤ 1` every weight is at least two, and more precisely `3 - s` for groups that are not double. -/
theorem heavy (L : Ledger G R S T D s) (h : s ≤ 1) (i : V) (ri : R i) : 2 ≤ gweight G T D i := by
  by_cases d : ∃ z, D i z
  · rw [weigh_two d]; omega
  · have := L.one i ri d; rw [weigh_eq d]; omega

/-- A light group and the only group that can share its site. -/
theorem light (L : Ledger G R S T D s) {u : V} (ru : R u) (wu : gweight G T D u ≤ 1) :
    (¬ ∃ z, D u z) ∧ ∀ i, R i → i ≠ u → (∃ z, D i z) ∨ (6 ≤ 1 + gweight G T D i + s) ∨ ∃ z, T u z ∧ T i z := by
  have nu : ¬ ∃ z, D u z := fun h => by have := weigh_two (G := G) (T := T) h; omega
  refine ⟨nu,fun i ri ne => ?_⟩
  by_cases d : ∃ z, D i z
  · exact .inl d
  · by_cases sh : ∃ z, T u z ∧ T i z
    · exact .inr (.inr sh)
    · have := L.two u i ru ri ne.symm nu d fun z a b => sh ⟨z,a,b⟩
      rw [weigh_eq nu] at wu; rw [weigh_eq d]; exact .inr (.inl (by omega))

theorem light_unique (L : Ledger G R S T D s) {u i j : V} (ru : R u) (wu : gweight G T D u ≤ 1) (ri : R i) (rj : R j)
    (iu : i ≠ u) (ju : j ≠ u) (hi : ∃ z, T u z ∧ T i z) (hj : ∃ z, T u z ∧ T j z) : i = j := by
  obtain ⟨nu,_⟩ := L.light ru wu
  rw [weigh_eq nu] at wu
  obtain ⟨z,a,b⟩ := hi
  obtain ⟨z',a',b'⟩ := hj
  have e := sites_only wu a a'
  subst e
  exact Classical.byContradiction fun ne => L.three u i j z' ru ri rj iu.symm ju.symm ne a' b b'

/-- The weights add up to at least twice the number of groups, less two. -/
theorem weight (L : Ledger G R S T D s) : 2 * sites G R ≤ gload G R (gweight G T D) + 2 := by
  by_cases all : ∀ i, R i → 2 ≤ gweight G T D i
  · have := load_two (G := G) all; omega
  · obtain ⟨u,hu⟩ := Classical.not_forall.1 all
    obtain ⟨ru,wu⟩ : R u ∧ gweight G T D u ≤ 1 := by
      by_cases ru : R u
      · exact ⟨ru,Nat.le_of_not_lt fun h => hu fun _ => h⟩
      · exact absurd (fun h => absurd h ru) hu
    obtain ⟨nu,oth⟩ := L.light ru wu
    have sm := L.small
    have a := load_pull (G := G) (g := gweight G T D) ru
    have b := sites_drop (G := G) ru
    by_cases sh : ∃ v, R v ∧ v ≠ u ∧ (¬ ∃ z, D v z) ∧ ∃ z, T u z ∧ T v z
    · obtain ⟨v,rv,vu,nv,z,tu,tv⟩ := sh
      have a' := load_pull (G := G) (g := gweight G T D) (R := fun i => R i ∧ i ≠ u) (u := v) ⟨rv,vu⟩
      have b' := sites_drop (G := G) (p := fun i => R i ∧ i ≠ u) (a := v) ⟨rv,vu⟩
      have c := load_two (G := G) (R := fun i => (R i ∧ i ≠ u) ∧ i ≠ v) (g := gweight G T D) fun i ⟨⟨ri,iu⟩,iv⟩ => by
        rcases oth i ri iu with d | h | h
        · rw [weigh_two d]; omega
        · omega
        · exact absurd (L.light_unique ru wu ri rv iu vu h ⟨z,tu,tv⟩) iv
      have pu : 1 ≤ gweight G T D u := by rw [weigh_eq nu,sites_drop (G := G) tu]; omega
      have pv : 1 ≤ gweight G T D v := by rw [weigh_eq nv,sites_drop (G := G) tv]; omega
      omega
    · have c := load_two (G := G) (R := fun i => R i ∧ i ≠ u) (g := gweight G T D) fun i ⟨ri,iu⟩ => by
        rcases oth i ri iu with d | h | h
        · rw [weigh_two d]; omega
        · omega
        · by_cases d : ∃ z, D i z
          · rw [weigh_two d]; omega
          · exact absurd ⟨i,ri,iu,d,h⟩ sh
      omega

/-- **`s` more groups than sites.** -/
theorem all_owned (L : Ledger G R S T D s) (many : sites G S + s ≤ sites G R) :
    s = 0 ∧ ∀ z, S z → Owned R D z := by
  obtain ⟨sl,bal,zero,_⟩ := L.balance
  have w := L.weight
  have sm := L.small
  have s1 : s ≤ 1 := by omega
  have two := load_two (G := G) (R := R) (g := gweight G T D) fun i ri => L.heavy s1 i ri
  refine ⟨by omega,fun z sz => ?_⟩
  have := slack_one (G := G) (sl := sl) sz
  rcases zero z sz (by omega) with h | ⟨i,_,ri,_,_,ni,_⟩
  · exact h
  · have a := load_pull (G := G) (g := gweight G T D) ri
    have b := sites_drop (G := G) ri
    have c := load_two (G := G) (R := fun j => R j ∧ j ≠ i) (g := gweight G T D) fun j h => L.heavy s1 j h.1
    have d := L.one i ri ni
    rw [weigh_eq ni] at a
    omega

/-- In that case every group is double at one site only. -/
theorem own_unique (L : Ledger G R S T D s) (many : sites G S + s ≤ sites G R) {d z z' : V} (rd : R d)
    (a : D d z) (b : D d z') : z = z' := by
  apply Classical.byContradiction
  intro ne
  have s0 := (L.all_owned many).1
  have sz := L.into d rd z (L.touch _ _ a)
  have sz' := L.into d rd z' (L.touch _ _ b)
  have L' : Ledger G (fun i => R i ∧ i ≠ d) (fun y => (S y ∧ y ≠ z) ∧ y ≠ z') T D s :=
    ⟨L.small,fun i ri y t => ⟨⟨L.into i ri.1 y t,fun e => L.priv d i z rd ri.1 ri.2.symm a (e ▸ t)⟩,
        fun e => L.priv d i z' rd ri.1 ri.2.symm b (e ▸ t)⟩,L.touch,
      fun i j m y a b c => L.three i j m y a.1 b.1 c.1,fun i j y a b => L.priv i j y a.1 b.1,
      fun i a => L.one i a.1,fun i j a b => L.two i j a.1 b.1⟩
  have x1 := sites_drop (G := G) rd
  have x2 := sites_drop (G := G) sz
  have x3 := sites_drop (G := G) (p := fun y => S y ∧ y ≠ z) (a := z') ⟨sz',Ne.symm ne⟩
  obtain ⟨sl,bal,_⟩ := L'.balance
  have := load_two (G := G) (R := fun i => R i ∧ i ≠ d) (g := gweight G T D) fun i ri =>
    L'.heavy (by omega) i ri
  omega

/-- **One group less.** -/
theorem one_less (L : Ledger G R S T D s) (many : sites G S + s ≤ sites G R + 1) :
    s ≤ 2 ∧ (s ≠ 0 → ∀ z, S z → Owned R D z ∨ Twice R T D z) ∧
    (s = 2 → ∃ u, R u ∧ (¬ ∃ z, D u z) ∧ sites G (T u) ≤ 1) ∧
    (s = 0 → ∀ z z', S z → S z' → z ≠ z' → (¬ (Owned R D z ∨ Twice R T D z)) →
      (¬ (Owned R D z' ∨ Twice R T D z')) → False) ∧
    ∀ u v z, R u → R v → u ≠ v → (¬ ∃ z, D u z) → (¬ ∃ z, D v z) → T u z → T v z →
      (∀ z, S z → Owned R D z ∨ Twice R T D z) ∧ sites G (T u) + s ≤ 3 ∧ sites G (T v) + s ≤ 3 := by
  obtain ⟨sl,bal,zero,once⟩ := L.balance
  have w := L.weight
  have sm := L.small
  have s2 : s ≤ 2 := by omega
  have tight : gload G S sl = 0 → ∀ z, S z → Owned R D z ∨ Twice R T D z := fun h z sz =>
    zero z sz (by have := slack_one (G := G) (sl := sl) sz; omega)
  -- a light group exists for `s = 2`
  have lt : s = 2 → ∃ u, R u ∧ gweight G T D u ≤ 1 := fun e => by
    apply Classical.byContradiction
    intro no
    have := load_two (G := G) (R := R) (g := gweight G T D) fun i ri =>
      Classical.byContradiction fun h => no ⟨i,ri,by omega⟩
    omega
  refine ⟨s2,fun n => tight ?_,fun e => ?_,fun e z z' sz sz' ne f f' => ?_,?_⟩
  · by_cases s1 : s ≤ 1
    · have := load_two (G := G) (R := R) (g := gweight G T D) fun i ri => L.heavy s1 i ri
      omega
    · omega
  · obtain ⟨u,ru,wu⟩ := lt e
    have nu := (L.light ru wu).1
    exact ⟨u,ru,nu,by rw [weigh_eq nu] at wu; exact wu⟩
  · have s1 : s ≤ 1 := by omega
    have two := load_two (G := G) (R := R) (g := gweight G T D) fun i ri => L.heavy s1 i ri
    have a := load_pull (G := G) (g := sl) sz
    have b := load_pull (G := G) (g := sl) (R := fun v => S v ∧ v ≠ z) (u := z') ⟨sz',ne.symm⟩
    have c : 1 ≤ sl z := by
      apply Classical.byContradiction; intro h; exact f (zero z sz (by omega))
    have c' : 1 ≤ sl z' := by
      apply Classical.byContradiction; intro h; exact f' (zero z' sz' (by omega))
    have o1 : sl z = 1 := by omega
    rcases once z sz (by omega) with h | ⟨i,ri,ni,_⟩
    · exact f (.inl h)
    · have a := load_pull (G := G) (g := gweight G T D) ri
      have b := sites_drop (G := G) ri
      have c := load_two (G := G) (R := fun j => R j ∧ j ≠ i) (g := gweight G T D) fun j h => L.heavy s1 j h.1
      have d := L.one i ri ni
      rw [weigh_eq ni] at a
      omega
  · intro u v z ru rv uv nu nv tu tv
    have a := load_pull (G := G) (g := gweight G T D) ru
    have b := sites_drop (G := G) ru
    have a' := load_pull (G := G) (g := gweight G T D) (R := fun i => R i ∧ i ≠ u) (u := v) ⟨rv,uv.symm⟩
    have b' := sites_drop (G := G) (p := fun i => R i ∧ i ≠ u) (a := v) ⟨rv,uv.symm⟩
    have du := L.one u ru nu
    have dv := L.one v rv nv
    rw [weigh_eq nu] at a; rw [weigh_eq nv] at a'
    have pu : 1 ≤ sites G (T u) := by rw [sites_drop (G := G) tu]; omega
    have pv : 1 ≤ sites G (T v) := by rw [sites_drop (G := G) tv]; omega
    have rest : 2 * sites G (fun i => (R i ∧ i ≠ u) ∧ i ≠ v) ≤
        gload G (fun i => (R i ∧ i ≠ u) ∧ i ≠ v) (gweight G T D) := by
      by_cases s1 : s ≤ 1
      · exact load_two fun i h => L.heavy s1 i h.1.1
      · obtain ⟨x,rx,wx⟩ := lt (by omega)
        obtain ⟨nx,oth⟩ := L.light rx wx
        -- the light group is one of the two
        have pair : ∀ {p q : V}, x = p → R q → q ≠ p → T p z → T q z → ∀ i, R i → i ≠ p → i ≠ q →
            2 ≤ gweight G T D i := by
          intro p q e rq qp tp tq i ri ip iq
          subst e
          rcases oth i ri ip with d | h | h
          · rw [weigh_two d]; omega
          · omega
          · exact absurd (L.light_unique rx wx ri rq ip qp h ⟨z,tp,tq⟩) iq
        by_cases xu : x = u
        · exact load_two fun i h => pair xu rv uv.symm tu tv i h.1.1 h.1.2 h.2
        · by_cases xv : x = v
          · exact load_two fun i h => pair xv ru uv tv tu i h.1.1 h.2 h.1.2
          · exfalso
            -- one of `u`, `v` shares no site with the light group and weighs three
            have key : ∀ {p : V}, R p → p ≠ x → (¬ ∃ z, D p z) → (¬ ∃ z, T x z ∧ T p z) → False := by
              intro p rp px np ns
              have wp : 3 ≤ gweight G T D p := by
                rcases oth p rp px with d | h | h
                · exact absurd d np
                · omega
                · exact absurd h ns
              have a := load_pull (G := G) (g := gweight G T D) rx
              have b := sites_drop (G := G) rx
              have a' := load_pull (G := G) (g := gweight G T D) (R := fun i => R i ∧ i ≠ x) (u := p) ⟨rp,px⟩
              have b' := sites_drop (G := G) (p := fun i => R i ∧ i ≠ x) (a := p) ⟨rp,px⟩
              have ox := L.one x rx nx
              rw [← weigh_eq (G := G) (T := T) nx] at ox
              by_cases sh : ∃ q, ((R q ∧ q ≠ x) ∧ q ≠ p) ∧ (¬ ∃ z, D q z) ∧ ∃ z, T x z ∧ T q z
              · obtain ⟨q,hq,nq,z1,txz,tqz⟩ := sh
                have a2 := load_pull (G := G) (g := gweight G T D) (R := fun i => (R i ∧ i ≠ x) ∧ i ≠ p) (u := q) hq
                have b2 := sites_drop (G := G) (p := fun i => (R i ∧ i ≠ x) ∧ i ≠ p) (a := q) hq
                have pq : 1 ≤ gweight G T D q := by rw [weigh_eq nq,sites_drop (G := G) tqz]; omega
                have c := load_two (G := G) (R := fun i => ((R i ∧ i ≠ x) ∧ i ≠ p) ∧ i ≠ q)
                  (g := gweight G T D) fun i h => by
                    rcases oth i h.1.1.1 h.1.1.2 with d | k | k
                    · rw [weigh_two d]; omega
                    · omega
                    · exact absurd (L.light_unique rx wx h.1.1.1 hq.1.1 h.1.1.2 hq.1.2 k ⟨z1,txz,tqz⟩) h.2
                omega
              · have c := load_two (G := G) (R := fun i => (R i ∧ i ≠ x) ∧ i ≠ p) (g := gweight G T D) fun i h => by
                  rcases oth i h.1.1 h.1.2 with d | k | k
                  · rw [weigh_two d]; omega
                  · omega
                  · by_cases d : ∃ z, D i z
                    · rw [weigh_two d]; omega
                    · exact absurd ⟨i,h,d,k⟩ sh
                omega
            by_cases su : ∃ z, T x z ∧ T u z
            · by_cases sv : ∃ z, T x z ∧ T v z
              · exact uv (L.light_unique rx wx ru rv (Ne.symm xu) (Ne.symm xv) su sv)
              · exact key rv (Ne.symm xv) nv sv
            · exact key ru (Ne.symm xu) nu su
    refine ⟨tight (by omega),by omega,by omega⟩
end Ledger
end Seven
#print axioms Seven.Ledger.all_owned
#print axioms Seven.Ledger.one_less
