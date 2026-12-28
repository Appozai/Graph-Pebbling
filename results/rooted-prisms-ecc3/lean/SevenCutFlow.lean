import SevenRest

/-! # Universal finite-graph max-flow / min-cut and unit-capacity pebbling routing

1. `delivers_of_flowK`: any flow delivering `k` pebbles to `r` yields `Delivers G C r k`.
2. `FinNet.maxFlow_minCut`: exact Ford-Fulkerson max-flow / min-cut theorem on any finite network.
3. `unit_pebbling_cutflow`: the unit-capacity pebbling network either delivers `k` pebbles to `r`
   or exposes a narrow set `R` (disjoint from `r` and its neighbours) with
   `(f - pairs(R)) + |∂R| + |even(N(R))| < e' + k`.
4. `vertex_menger_supply`: multi-source vertex-capacitated Menger with arbitrary supplies `sup`,
   pass-through predicate `Pass` (capacity 1), and sink set `Sink`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## Part 1: Multi-delivery from a flow -/

/-- A pebbling flow delivering `k` pebbles to `r`. -/
structure FlowK (G : Graph V) (r : V) (C : Board V) (k : Nat) (m : Arcs V) : Prop where
  adj : ∀ a b, 0 < m a b → G.adj a b
  stop : ∀ b, m r b = 0
  hit : k ≤ C r + into G m r
  bal : ∀ v, v ≠ r → 2 * outOf G m v ≤ C v + into G m v

theorem FlowK.shrink {C : Board V} {k : Nat} {m : Arcs V} (f : FlowK G r C k m) (bad : ¬ Sourced G m) :
    ∃ m', FlowK G r C k m' ∧ size G m' < size G m := by
  have : ∃ m' : Arcs V, (∀ a b, m' a b ≤ m a b) ∧ (∃ a b, 0 < m' a b) ∧
      ∀ a b, 0 < m' a b → 0 < into G m' a := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro m' le some
    apply Classical.byContradiction
    intro none
    exact no ⟨m',le,some,fun a b h => Nat.pos_of_ne_zero (fun z => none ⟨a,b,h,z⟩)⟩
  obtain ⟨c,le,⟨a0,b0,pos⟩,back⟩ := this
  have pred : ∀ v, ∃ u, 0 < outOf G c v → 0 < c u v := by
    intro v
    by_cases h : 0 < outOf G c v
    · obtain ⟨b,hb⟩ := of_out h
      obtain ⟨u,hu⟩ := of_into (back v b hb)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨v,fun q => absurd q h⟩
  let g : V → V := fun v => Classical.choose (pred v)
  have hg : ∀ v, 0 < outOf G c v → 0 < c (g v) v := fun v => Classical.choose_spec (pred v)
  let L := G.verts.filter (fun v => decide (0 < outOf G c v))
  have mem : ∀ v, v ∈ L ↔ 0 < outOf G c v := by
    intro v; simp [L,List.mem_filter,G.complete v]
  have start : a0 ∈ L := (mem _).mpr (Nat.lt_of_lt_of_le pos (le_out c a0 b0))
  obtain ⟨D,ne,closed,onto,sub⟩ := core g L.length L rfl (List.ne_nil_of_mem start) (fun v hv =>
    (mem _).mpr (Nat.lt_of_lt_of_le (hg v ((mem v).mp hv)) (le_out c _ _)))
  have arc : ∀ v ∈ D, 0 < m (g v) v := fun v hv =>
    Nat.lt_of_lt_of_le (hg v ((mem v).mp (sub v hv))) (le _ _)
  have rD : r ∉ D := by
    intro h
    obtain ⟨b,hb⟩ := of_out ((mem r).mp (sub r h))
    have := le r b; have := f.stop b; omega
  let n : Arcs V := fun a b => m a b - if b ∈ D ∧ a = g b then 1 else 0
  have nm : ∀ a b, n a b ≤ m a b := fun a b => Nat.sub_le _ _
  have hin : ∀ v, into G m v = into G n v + if v ∈ D then 1 else 0 := by
    intro v
    by_cases h : v ∈ D
    · have e : m = put (take m (g v) v) (g v) v := (put_take (arc v h)).symm
      have same : into G n v = into G (take m (g v) v) v := by
        unfold into; congr 1; funext u; simp [n,take,h]
      have := congrArg (fun q => into G q v) e
      simp only [into_put,if_true] at this
      rw [if_pos h,same]; exact this
    · rw [if_neg h]; unfold into; congr 1; funext u; simp [n,h]
  have hout : ∀ v, v ∈ D → outOf G n v < outOf G m v := by
    intro v h
    obtain ⟨u,hu,e⟩ := onto v h
    refine total_lt (fun b _ => nm v b) (G.complete u) ?_
    have := arc u hu
    rw [e] at this
    simp only [n,hu,e,true_and]; simp; omega
  have hle : ∀ v, outOf G n v ≤ outOf G m v := fun v => total_le_total (fun b _ => nm v b)
  refine ⟨n,⟨fun a b h => f.adj a b (Nat.lt_of_lt_of_le h (nm a b)),
    fun b => by have := f.stop b; have := nm r b; omega,?_,?_⟩,?_⟩
  · have := hin r; rw [if_neg rD] at this; have := f.hit; omega
  · intro v vr
    have a := f.bal v vr
    have b := hin v
    by_cases h : v ∈ D
    · rw [if_pos h] at b; have := hout v h; omega
    · rw [if_neg h] at b; have := hle v; omega
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil D ne
    exact total_lt (fun x _ => hle x) (G.complete v) (hout v hv)

theorem delivers_of_sourced_flowK {C : Board V} {k : Nat} {m : Arcs V}
    (f : FlowK G r C k m) (src : Sourced G m) : Delivers G C r k := by
  have all : ∀ (s : Nat) (C : Board V) (m : Arcs V), size G m = s → FlowK G r C k m →
      Sourced G m → Delivers G C r k := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro C m hs f src
      by_cases h0 : ∃ a b, 0 < m a b
      · obtain ⟨a,b,pos,in0⟩ := src m (fun _ _ => Nat.le_refl _) h0
        have adj := f.adj a b pos
        have ar : a ≠ r := fun e => by rw [e,f.stop b] at pos; omega
        have ab : a ≠ b := fun e => G.irrefl a (e ▸ adj)
        have oa : 1 ≤ outOf G m a := Nat.lt_of_lt_of_le pos (le_out m a b)
        have ca : 2 ≤ C a := by have := f.bal a ar; omega
        have st : Step G C (hop C a b) := hop_step adj ca
        let m' := take m a b
        have e : put m' a b = m := put_take pos
        have hsz : size G m = size G m' + 1 := by rw [← e,size_put]
        have hout : ∀ x, outOf G m x = outOf G m' x + if x = a then 1 else 0 := by
          intro x; rw [← e,out_put]
        have hin : ∀ x, into G m x = into G m' x + if x = b then 1 else 0 := by
          intro x; rw [← e,into_put]
        have le : ∀ u v, m' u v ≤ m u v := fun u v => Nat.sub_le _ _
        have f' : FlowK G r (hop C a b) k m' := by
          refine ⟨fun u v q => f.adj u v (Nat.lt_of_lt_of_le q (le u v)),
            fun v => by have := f.stop v; have := le r v; omega,?_,?_⟩
          · have hr := f.hit; have ir := hin r
            unfold hop
            by_cases br : r = b
            · subst br; simp only [if_neg ar.symm,if_true] at *; omega
            · simp only [if_neg ar.symm,if_neg br] at *; omega
          · intro v vr
            have bv := f.bal v vr; have ov := hout v; have iv := hin v
            unfold hop
            by_cases va : v = a
            · subst va; simp only [if_true,if_neg ab] at *; omega
            · by_cases vb : v = b
              · subst vb; simp only [if_neg va,if_true] at *; omega
              · simp only [if_neg va,if_neg vb] at *; omega
        have src' : Sourced G m' := fun n hle hex =>
          src n (fun u v => Nat.le_trans (hle u v) (le u v)) hex
        obtain ⟨E,w,g⟩ := ih _ (by omega) (hop C a b) m' rfl f' src'
        exact ⟨E,reach_trans (.tail (.refl _) st) w,g⟩
      · have zm : ∀ a b, m a b = 0 := fun a b =>
          Nat.eq_zero_of_not_pos fun q => h0 ⟨a,b,q⟩
        have zir : into G m r = 0 := total_zero_of_all_zero fun a _ => zm a r
        exact ⟨C,.refl _,by have := f.hit; omega⟩
  exact all _ C m rfl f src

/-- **Every flow of `k` arrivals gives a `k`-delivery.** -/
theorem delivers_of_flowK {C : Board V} {k : Nat} {m : Arcs V} (f : FlowK G r C k m) :
    Delivers G C r k := by
  have all : ∀ (s : Nat) (m : Arcs V), size G m = s → FlowK G r C k m → Delivers G C r k := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro m hs f
      by_cases src : Sourced G m
      · exact delivers_of_sourced_flowK f src
      · obtain ⟨m',f',lt⟩ := f.shrink src
        exact ih _ (hs ▸ lt) m' rfl f'
  exact all _ m rfl f

/-! ## Part 2: Universal finite-graph Max-Flow / Min-Cut -/

section Network
variable {α : Type} [DecidableEq α]

structure FinNet (α : Type) where
  nodes : List α
  nodup : nodes.Nodup
  complete : ∀ x : α, x ∈ nodes
  cap : α → α → Nat
  src : α
  snk : α
  ne : src ≠ snk

namespace FinNet
variable (N : FinNet α)

def nOut (f : α → α → Nat) (v : α) : Nat := total N.nodes (fun w => f v w)
def nIn (f : α → α → Nat) (v : α) : Nat := total N.nodes (fun u => f u v)
def nSum (f : α → α → Nat) : Nat := total N.nodes (N.nOut f)

structure Valid (f : α → α → Nat) : Prop where
  le : ∀ a b, f a b ≤ N.cap a b
  inSrc : ∀ u, f u N.src = 0
  outSnk : ∀ w, f N.snk w = 0
  cons : ∀ v, v ≠ N.src → v ≠ N.snk → N.nIn f v = N.nOut f v

def val (f : α → α → Nat) : Nat := N.nOut f N.src

open Classical in
noncomputable def cutCap (S : α → Prop) : Nat :=
  total N.nodes fun a => if S a then total N.nodes fun b => if ¬ S b then N.cap a b else 0 else 0

/-- Residual graph edge. -/
def Res (f : α → α → Nat) (a b : α) : Prop :=
  a ≠ b ∧ (f a b < N.cap a b ∨ 0 < f b a)

/-- Simple directed walk in `R` with no repeated vertices. -/
inductive DPath (R : α → α → Prop) : List α → α → α → Prop where
  | single (u : α) : DPath R [u] u u
  | cons {u v t : α} {l : List α} : R u v → u ∉ l → DPath R l v t → DPath R (u :: l) u t

theorem DPath.mem_head {R : α → α → Prop} {l : List α} {u t : α} (p : DPath R l u t) : u ∈ l := by
  cases p <;> exact List.mem_cons_self

theorem DPath.mem_last {R : α → α → Prop} {l : List α} {u t : α} (p : DPath R l u t) : t ∈ l := by
  induction p with
  | single => exact List.mem_cons_self
  | cons _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem DPath.mono {R Q : α → α → Prop} {l : List α} {u t : α} (p : DPath R l u t)
    (h : ∀ x y, x ∈ l → y ∈ l → R x y → Q x y) : DPath Q l u t := by
  induction p with
  | single u => exact .single u
  | @cons a b c l' r na p' ih =>
    exact .cons (h a b List.mem_cons_self (List.mem_cons_of_mem _ p'.mem_head) r) na
      (ih fun x y hx hy => h x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))

theorem DPath.prepend {R : α → α → Prop} {u v t : α} {l : List α}
    (h : R u v) (p : DPath R l v t) : ∃ l', DPath R l' u t := by
  by_cases hu : u ∈ l
  · clear h
    induction p with
    | single w =>
      have e : u = w := by simpa using hu
      subst e; exact ⟨[u],.single u⟩
    | @cons x y z l' r nx p' ih =>
      rcases List.mem_cons.1 hu with e | hu'
      · subst e; exact ⟨u :: l',.cons r nx p'⟩
      · exact ih hu'
  · exact ⟨u :: l,.cons h hu p⟩

/-- Reachability in `R`. -/
inductive DReach (R : α → α → Prop) (s : α) : α → Prop where
  | refl : DReach R s s
  | step {u v : α} : DReach R s u → R u v → DReach R s v

theorem DReach.toPath {R : α → α → Prop} {s t : α} (h : DReach R s t) :
    ∃ l, DPath R l s t := by
  have rev : ∀ {a b}, DReach R a b → ∀ {c l}, DPath R l b c → ∃ l', DPath R l' a c := by
    intro a b h
    induction h with
    | refl => intro c l p; exact ⟨l,p⟩
    | @step x y _ r ih =>
      intro c l p
      obtain ⟨l',p'⟩ := DPath.prepend r p
      exact ih p'
  exact rev h (.single t)

/-- Augment flow by 1 along a single residual edge `a → b`. -/
def pushEdge (f : α → α → Nat) (a b : α) : α → α → Nat :=
  if 0 < f b a then
    fun x y => f x y - if x = b ∧ y = a then 1 else 0
  else
    fun x y => f x y + if x = a ∧ y = b then 1 else 0

theorem pushEdge_spec {f : α → α → Nat} (hle : ∀ x y, f x y ≤ N.cap x y) {a b : α}
    (r : N.Res f a b) :
    (∀ x y, pushEdge f a b x y ≤ N.cap x y) ∧
    (∀ v, N.nOut (pushEdge f a b) v + (if v = b then 1 else 0) + N.nIn f v =
      N.nIn (pushEdge f a b) v + (if v = a then 1 else 0) + N.nOut f v) ∧
    (∀ u, f u N.src = 0 → b ≠ N.src → pushEdge f a b u N.src = 0) ∧
    (∀ w, f N.snk w = 0 → a ≠ N.snk → pushEdge f a b N.snk w = 0) ∧
    (∀ x y, x ≠ a → y ≠ a → pushEdge f a b x y = f x y) := by
  have ab : a ≠ b := r.1
  by_cases rev : 0 < f b a
  · have hdef : pushEdge f a b = fun x y => f x y - if x = b ∧ y = a then 1 else 0 := by
      unfold pushEdge; rw [if_pos rev]
    have hout : ∀ v, N.nOut (pushEdge f a b) v + (if v = b then 1 else 0) = N.nOut f v := by
      intro v; rw [hdef]; unfold nOut
      by_cases vb : v = b
      · subst vb
        have e : total N.nodes (fun w => f v w) =
            total N.nodes (fun w => (f v w - if v = v ∧ w = a then 1 else 0) + if w = a then 1 else 0) :=
          total_congr fun w _ => by
            by_cases wa : w = a
            · subst wa; simp; omega
            · simp [wa]
        rw [if_pos rfl,e,total_add,total_ite_eq N.nodup (N.complete a) 1]
      · rw [if_neg vb,Nat.add_zero]
        exact total_congr fun w _ => by simp [vb]
    have hin : ∀ v, N.nIn (pushEdge f a b) v + (if v = a then 1 else 0) = N.nIn f v := by
      intro v; rw [hdef]; unfold nIn
      by_cases va : v = a
      · subst va
        have e : total N.nodes (fun u => f u v) =
            total N.nodes (fun u => (f u v - if u = b ∧ v = v then 1 else 0) + if u = b then 1 else 0) :=
          total_congr fun u _ => by
            by_cases ub : u = b
            · subst ub; simp; omega
            · simp [ub]
        rw [if_pos rfl,e,total_add,total_ite_eq N.nodup (N.complete b) 1]
      · rw [if_neg va,Nat.add_zero]
        exact total_congr fun u _ => by simp [va]
    refine ⟨fun x y => by rw [hdef]; exact Nat.le_trans (Nat.sub_le _ _) (hle x y),
      fun v => by have := hout v; have := hin v; omega,
      fun u hu _ => by rw [hdef]; simp only [hu,Nat.zero_sub],
      fun w hw _ => by rw [hdef]; simp only [hw,Nat.zero_sub],
      fun x y _ ya => by rw [hdef]; simp [ya]⟩
  · have fwd : f a b < N.cap a b := r.2.resolve_right rev
    have hdef : pushEdge f a b = fun x y => f x y + if x = a ∧ y = b then 1 else 0 := by
      unfold pushEdge; rw [if_neg rev]
    have hout : ∀ v, N.nOut (pushEdge f a b) v = N.nOut f v + if v = a then 1 else 0 := by
      intro v; rw [hdef]; unfold nOut
      by_cases va : v = a
      · subst va
        have e : total N.nodes (fun w => f v w + if v = v ∧ w = b then 1 else 0) =
            total N.nodes (fun w => f v w) + total N.nodes (fun w => if w = b then 1 else 0) := by
          rw [← total_add]; exact total_congr fun w _ => by simp
        rw [if_pos rfl,e,total_ite_eq N.nodup (N.complete b) 1]
      · rw [if_neg va,Nat.add_zero]
        exact total_congr fun w _ => by simp [va]
    have hin : ∀ v, N.nIn (pushEdge f a b) v = N.nIn f v + if v = b then 1 else 0 := by
      intro v; rw [hdef]; unfold nIn
      by_cases vb : v = b
      · subst vb
        have e : total N.nodes (fun u => f u v + if u = a ∧ v = v then 1 else 0) =
            total N.nodes (fun u => f u v) + total N.nodes (fun u => if u = a then 1 else 0) := by
          rw [← total_add]; exact total_congr fun u _ => by simp
        rw [if_pos rfl,e,total_ite_eq N.nodup (N.complete a) 1]
      · rw [if_neg vb,Nat.add_zero]
        exact total_congr fun u _ => by simp [vb]
    refine ⟨fun x y => ?_,fun v => by have := hout v; have := hin v; omega,
      fun u hu hbn => ?_,fun w hw han => ?_,fun x y xa _ => by rw [hdef]; simp [xa]⟩
    · rw [hdef]; simp only
      by_cases k : x = a ∧ y = b
      · rw [if_pos k,k.1,k.2]; omega
      · rw [if_neg k]; have := hle x y; omega
    · rw [hdef]; simp [Ne.symm hbn,hu]
    · rw [hdef]; simp [Ne.symm han,hw]

/-- Push 1 unit along a simple residual path `p` from `u` to `t`. -/
theorem pushPath {l : List α} : ∀ {f : α → α → Nat} {u t : α}, DPath (N.Res f) l u t →
    (∀ x y, f x y ≤ N.cap x y) → (∀ x, f x N.src = 0) → (∀ w, f N.snk w = 0) →
    t = N.snk → (∀ x, x ∈ l → x = u ∨ x ≠ N.src) →
    ∃ g : α → α → Nat, (∀ x y, g x y ≤ N.cap x y) ∧ (∀ x, g x N.src = 0) ∧ (∀ w, g N.snk w = 0) ∧
      ∀ v, N.nOut g v + (if v = t then 1 else 0) + N.nIn f v =
        N.nIn g v + (if v = u then 1 else 0) + N.nOut f v := by
  induction l with
  | nil => intro f u t p; cases p
  | cons a l' ih =>
    intro f u t p hle hsrc hsnk ht hnS
    cases p with
    | single =>
      exact ⟨f,hle,hsrc,hsnk,fun v => by omega⟩
    | @cons _ b _ _ r na p' =>
      have bn : b ≠ N.src := by
        rcases hnS b (List.mem_cons_of_mem _ p'.mem_head) with e | e
        · exact absurd (e ▸ p'.mem_head) na
        · exact e
      have an : a ≠ N.snk := fun e => na (e ▸ ht ▸ p'.mem_last)
      obtain ⟨le1,bal1,src1,snk1,same1⟩ := N.pushEdge_spec hle r
      have p1 : DPath (N.Res (pushEdge f a b)) l' b t :=
        p'.mono fun x y hx hy hr => by
          have xa : x ≠ a := fun e => na (e ▸ hx)
          have ya : y ≠ a := fun e => na (e ▸ hy)
          refine ⟨hr.1,?_⟩
          rw [same1 x y xa ya,same1 y x ya xa]
          exact hr.2
      obtain ⟨g,leg,srcg,snkg,balg⟩ := ih p1 le1 (fun x => src1 x (hsrc x) bn)
        (fun w => snk1 w (hsnk w) an) ht (fun x hx => Or.inr (by
          rcases hnS x (List.mem_cons_of_mem _ hx) with e | e
          · exact absurd (e ▸ hx) na
          · exact e))
      refine ⟨g,leg,srcg,snkg,fun v => ?_⟩
      have h1 := bal1 v
      have h2 := balg v
      omega

/-- Augment a valid flow along a residual path from `src` to `snk`. -/
theorem augment {f : α → α → Nat} (vf : N.Valid f) (h : DReach (N.Res f) N.src N.snk) :
    ∃ g, N.Valid g ∧ N.val g = N.val f + 1 := by
  obtain ⟨l,p⟩ := h.toPath
  obtain ⟨g,leg,srcg,snkg,balg⟩ := N.pushPath p vf.le vf.inSrc vf.outSnk rfl (fun x _ => by
    by_cases e : x = N.src
    · exact Or.inl e
    · exact Or.inr e)
  refine ⟨g,⟨leg,srcg,snkg,fun v vs vt => ?_⟩,?_⟩
  · have hb := balg v
    have hc := vf.cons v vs vt
    rw [if_neg vt,if_neg vs] at hb
    omega
  · unfold val
    have := balg N.src
    have i1 : N.nIn f N.src = 0 := total_zero_of_all_zero fun u _ => vf.inSrc u
    have i2 : N.nIn g N.src = 0 := total_zero_of_all_zero fun u _ => srcg u
    rw [if_neg N.ne,if_pos rfl,i1,i2] at this
    omega

open Classical in
/-- Balance sum over any subset `S` containing `src` and avoiding `snk`: `val f = cutCap S` when
    no residual edge leaves `S`. -/
theorem cut_eq_val {f : α → α → Nat} (vf : N.Valid f) (no : ¬ DReach (N.Res f) N.src N.snk) :
    ∃ S : α → Prop, S N.src ∧ ¬ S N.snk ∧ N.cutCap S = N.val f := by
  let S : α → Prop := fun v => DReach (N.Res f) N.src v
  have hS0 : S N.src := .refl
  have hS1 : ¬ S N.snk := no
  have sat : ∀ a b, S a → ¬ S b → f a b = N.cap a b ∧ f b a = 0 := by
    intro a b ha hb
    have ab : a ≠ b := fun e => hb (e ▸ ha)
    refine ⟨?_,?_⟩
    · have le := vf.le a b
      apply Classical.byContradiction; intro ne
      exact hb (.step ha ⟨ab,Or.inl (by omega)⟩)
    · apply Nat.eq_zero_of_not_pos; intro pos
      exact hb (.step ha ⟨ab,Or.inr pos⟩)
  -- sum out - in over S
  have hbal : total N.nodes (fun a => if S a then N.nOut f a else 0) =
      N.val f + total N.nodes (fun a => if S a then N.nIn f a else 0) := by
    have one := total_ite_eq N.nodup (N.complete N.src) (N.val f)
    rw [← one,← total_add]
    refine total_congr fun a _ => ?_
    by_cases ha : S a
    · by_cases es : a = N.src
      · subst a
        have z : N.nIn f N.src = 0 := total_zero_of_all_zero fun u _ => vf.inSrc u
        simp [ha,val,z]
      · have et : a ≠ N.snk := fun e => hS1 (e ▸ ha)
        have c := vf.cons a es et
        simp [ha,es,c]
    · have es : a ≠ N.src := fun e => ha (e ▸ hS0)
      simp [ha,es]
  -- expand out over S into (S,S) + (S,¬S)
  have hout : total N.nodes (fun a => if S a then N.nOut f a else 0) =
      total N.nodes (fun a => if S a then total N.nodes fun b => if S b then f a b else 0 else 0) +
      N.cutCap S := by
    unfold cutCap
    rw [← total_add]
    refine total_congr fun a _ => ?_
    by_cases ha : S a
    · simp only [if_pos ha,nOut]
      rw [← total_add]
      refine total_congr fun b _ => ?_
      by_cases hb : S b
      · simp [hb]
      · simp [hb,(sat a b ha hb).1]
    · simp [ha]
  -- expand in over S into (S,S) + (¬S,S) = (S,S)
  have hin : total N.nodes (fun b => if S b then N.nIn f b else 0) =
      total N.nodes (fun a => if S a then total N.nodes fun b => if S b then f a b else 0 else 0) := by
    have e1 : total N.nodes (fun b => if S b then N.nIn f b else 0) =
        total N.nodes (fun b => total N.nodes fun a => if S a ∧ S b then f a b else 0) := by
      refine total_congr fun b _ => ?_
      by_cases hb : S b
      · simp only [if_pos hb,nIn]
        refine total_congr fun a _ => ?_
        by_cases ha : S a
        · simp [ha,hb]
        · simp [ha,(sat b a hb ha).2]
      · simp only [if_neg hb]
        exact (total_zero_of_all_zero fun a _ => by simp [hb]).symm
    rw [e1,swap_total]
    refine total_congr fun a _ => ?_
    by_cases ha : S a
    · simp only [if_pos ha]; exact total_congr fun b _ => by simp [ha]
    · simp only [if_neg ha]; exact total_zero_of_all_zero fun b _ => by simp [ha]
  exact ⟨S,hS0,hS1,by omega⟩

/-- **Exact finite-graph Max-Flow / Min-Cut.** -/
theorem maxFlow_minCut : ∀ k : Nat,
    (∃ f, N.Valid f ∧ N.val f = k) ∨ (∃ S : α → Prop, S N.src ∧ ¬ S N.snk ∧ N.cutCap S < k) := by
  intro k
  induction k with
  | zero =>
    left
    refine ⟨fun _ _ => 0,⟨fun _ _ => Nat.zero_le _,fun _ => rfl,fun _ => rfl,fun _ _ _ => ?_⟩,?_⟩
    · unfold nIn nOut
      rw [total_zero_of_all_zero (fun _ _ => rfl)]
    · unfold val nOut; exact total_zero_of_all_zero (fun _ _ => rfl)
  | succ k ih =>
    rcases ih with ⟨f,vf,hf⟩ | ⟨S,h0,h1,hlt⟩
    · by_cases reach : DReach (N.Res f) N.src N.snk
      · obtain ⟨g,vg,hg⟩ := N.augment vf reach
        exact Or.inl ⟨g,vg,by omega⟩
      · obtain ⟨S,h0,h1,heq⟩ := N.cut_eq_val vf reach
        exact Or.inr ⟨S,h0,h1,by omega⟩
    · exact Or.inr ⟨S,h0,h1,by omega⟩

/-- Every valid flow of value `k` has a minimum-arc-sum valid flow of the same value `k`. -/
theorem minSum_valid {k : Nat} (ex : ∃ f, N.Valid f ∧ N.val f = k) :
    ∃ f, N.Valid f ∧ N.val f = k ∧ ∀ g, N.Valid g → N.val g = k → N.nSum f ≤ N.nSum g := by
  have aux : ∀ m, (∃ f, N.Valid f ∧ N.val f = k ∧ N.nSum f = m) →
      ∃ f, N.Valid f ∧ N.val f = k ∧ ∀ g, N.Valid g → N.val g = k → N.nSum f ≤ N.nSum g := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rintro ⟨f,vf,hf,hm⟩
      by_cases best : ∀ g, N.Valid g → N.val g = k → m ≤ N.nSum g
      · exact ⟨f,vf,hf,fun g vg hg => hm ▸ best g vg hg⟩
      · have ex' : ∃ g, N.Valid g ∧ N.val g = k ∧ N.nSum g < m := by
          apply Classical.byContradiction; intro no
          exact best fun g vg hg => Nat.le_of_not_lt fun lt => no ⟨g,vg,hg,lt⟩
        obtain ⟨g,vg,hg,lt⟩ := ex'
        exact ih _ lt ⟨g,vg,hg,rfl⟩
  obtain ⟨f,vf,hf⟩ := ex
  exact aux _ ⟨f,vf,hf,rfl⟩

/-- Decrement flow by 1 along a simple path of positive-flow edges `DPath (fun x y => 0 < f x y)`. -/
theorem decPath {l : List α} : ∀ {f : α → α → Nat} {u t : α},
    DPath (fun x y => x ≠ y ∧ 0 < f x y) l u t →
    ∃ g : α → α → Nat, (∀ x y, g x y ≤ f x y) ∧
      (∀ v, N.nOut g v + (if v = u then 1 else 0) + N.nIn f v =
        N.nIn g v + (if v = t then 1 else 0) + N.nOut f v) ∧
      (u ≠ t → N.nSum g + 1 ≤ N.nSum f) ∧
      (∀ x, x ∉ l → ∀ y, g x y = f x y ∧ g y x = f y x) := by
  induction l with
  | nil => intro f u t p; cases p
  | cons a l' ih =>
    intro f u t p
    cases p with
    | single =>
      exact ⟨f,fun _ _ => Nat.le_refl _,fun _ => by omega,fun h => absurd rfl h,fun _ _ _ => ⟨rfl,rfl⟩⟩
    | @cons _ b _ _ r na p' =>
      let f1 : α → α → Nat := fun x y => f x y - if x = a ∧ y = b then 1 else 0
      have hle1 : ∀ x y, f1 x y ≤ f x y := fun x y => Nat.sub_le _ _
      have hout1 : ∀ v, N.nOut f1 v + (if v = a then 1 else 0) = N.nOut f v := by
        intro v; unfold nOut f1
        by_cases va : v = a
        · subst va
          have e : total N.nodes (fun w => f v w) =
              total N.nodes (fun w => (f v w - if v = v ∧ w = b then 1 else 0) + if w = b then 1 else 0) :=
            total_congr fun w _ => by
              by_cases wb : w = b
              · subst wb; simp; have := r.2; omega
              · simp [wb]
          rw [if_pos rfl,e,total_add,total_ite_eq N.nodup (N.complete b) 1]
        · rw [if_neg va,Nat.add_zero]; exact total_congr fun w _ => by simp [va]
      have hin1 : ∀ v, N.nIn f1 v + (if v = b then 1 else 0) = N.nIn f v := by
        intro v; unfold nIn f1
        by_cases vb : v = b
        · subst vb
          have e : total N.nodes (fun x => f x v) =
              total N.nodes (fun x => (f x v - if x = a ∧ v = v then 1 else 0) + if x = a then 1 else 0) :=
            total_congr fun x _ => by
              by_cases xa : x = a
              · subst xa; simp; have := r.2; omega
              · simp [xa]
          rw [if_pos rfl,e,total_add,total_ite_eq N.nodup (N.complete a) 1]
        · rw [if_neg vb,Nat.add_zero]; exact total_congr fun x _ => by simp [vb]
      have hsum1 : N.nSum f1 + 1 = N.nSum f := by
        unfold nSum
        have one := total_ite_eq N.nodup (N.complete a) 1
        rw [← one,← total_add]
        exact total_congr fun v _ => hout1 v
      have p1 : DPath (fun x y => x ≠ y ∧ 0 < f1 x y) l' b t :=
        p'.mono fun x y hx _ hr => ⟨hr.1,by
          have xa : x ≠ a := fun e => na (e ▸ hx)
          simp only [f1,xa,false_and,if_false]; exact hr.2⟩
      obtain ⟨g,leg,balg,_,offg⟩ := ih p1
      have sumle : N.nSum g ≤ N.nSum f1 :=
        total_le_total fun v _ => total_le_total fun w _ => leg v w
      refine ⟨g,fun x y => Nat.le_trans (leg x y) (hle1 x y),fun v => ?_,fun _ => by omega,
        fun x hx y => ?_⟩
      · have h1 := hout1 v; have h2 := hin1 v; have h3 := balg v; omega
      · have xa : x ≠ a := fun e => hx (e ▸ List.mem_cons_self)
        have xl : x ∉ l' := fun h => hx (List.mem_cons_of_mem _ h)
        obtain ⟨e1,e2⟩ := offg x xl y
        have xb : ¬ (x = a ∧ y = b) := fun h => xa h.1
        have ya : ¬ (y = a ∧ x = b) := fun h => by
          by_cases e : x = b
          · exact xl (e ▸ p'.mem_head)
          · exact e h.2
        simp only [e1,e2,f1,if_neg xb,if_neg ya,Nat.sub_zero,and_self]

/-- A minimum-sum valid flow has no positive-flow cycle. -/
theorem minSum_acyclic {k : Nat} {f : α → α → Nat} (vf : N.Valid f) (hf : N.val f = k)
    (min : ∀ g, N.Valid g → N.val g = k → N.nSum f ≤ N.nSum g) {a b : α}
    (ab : a ≠ b) (pos : 0 < f a b) : ¬ DReach (fun x y => x ≠ y ∧ 0 < f x y) b a := by
  intro reach
  obtain ⟨l,p⟩ := reach.toPath
  let f1 : α → α → Nat := fun x y => f x y - if x = a ∧ y = b then 1 else 0
  have hle1 : ∀ x y, f1 x y ≤ f x y := fun x y => Nat.sub_le _ _
  have hout1 : ∀ v, N.nOut f1 v + (if v = a then 1 else 0) = N.nOut f v := by
    intro v; unfold nOut f1
    by_cases va : v = a
    · subst va
      have e : total N.nodes (fun w => f v w) =
          total N.nodes (fun w => (f v w - if v = v ∧ w = b then 1 else 0) + if w = b then 1 else 0) :=
        total_congr fun w _ => by
          by_cases wb : w = b
          · subst wb; simp; omega
          · simp [wb]
      rw [if_pos rfl,e,total_add,total_ite_eq N.nodup (N.complete b) 1]
    · rw [if_neg va,Nat.add_zero]; exact total_congr fun w _ => by simp [va]
  have hin1 : ∀ v, N.nIn f1 v + (if v = b then 1 else 0) = N.nIn f v := by
    intro v; unfold nIn f1
    by_cases vb : v = b
    · subst vb
      have e : total N.nodes (fun x => f x v) =
          total N.nodes (fun x => (f x v - if x = a ∧ v = v then 1 else 0) + if x = a then 1 else 0) :=
        total_congr fun x _ => by
          by_cases xa : x = a
          · subst xa; simp; omega
          · simp [xa]
      rw [if_pos rfl,e,total_add,total_ite_eq N.nodup (N.complete a) 1]
    · rw [if_neg vb,Nat.add_zero]; exact total_congr fun x _ => by simp [vb]
  have hsum1 : N.nSum f1 + 1 = N.nSum f := by
    unfold nSum
    have one := total_ite_eq N.nodup (N.complete a) 1
    rw [← one,← total_add]
    exact total_congr fun v _ => hout1 v
  -- `a` is the last element of `l`, so no edge of `p` starts at `a`!
  have noStartA : ∀ {l' : List α} {x y : α}, DPath (fun u v => u ≠ v ∧ 0 < f u v) l' x y → y = a →
      DPath (fun u v => u ≠ v ∧ 0 < f1 u v) l' x y := by
    intro l' x y q
    induction q with
    | single _ => intro _; exact .single _
    | @cons u v z t r nu q' ih =>
      intro hy
      have ua : u ≠ a := fun e => nu (e ▸ hy ▸ q'.mem_last)
      exact .cons ⟨r.1,by simp only [f1,ua,false_and,if_false]; exact r.2⟩ nu (ih hy)
  obtain ⟨g,leg,balg,_,_⟩ := N.decPath (noStartA p rfl)
  have hle : ∀ x y, g x y ≤ f x y := fun x y => Nat.le_trans (leg x y) (hle1 x y)
  have hsumg : N.nSum g ≤ N.nSum f1 :=
    total_le_total fun v _ => total_le_total fun w _ => leg v w
  have vg : N.Valid g := by
    refine ⟨fun x y => Nat.le_trans (hle x y) (vf.le x y),
      fun u => by have := hle u N.src; have := vf.inSrc u; omega,
      fun w => by have := hle N.snk w; have := vf.outSnk w; omega,
      fun v vs vt => ?_⟩
    have h1 := hout1 v; have h2 := hin1 v; have h3 := balg v; have h4 := vf.cons v vs vt
    omega
  have valg : N.val g = k := by
    have h1 := hout1 N.src; have h2 := hin1 N.src; have h3 := balg N.src
    have z1 : N.nIn f N.src = 0 := total_zero_of_all_zero fun u _ => vf.inSrc u
    have z2 : N.nIn g N.src = 0 := total_zero_of_all_zero fun u _ => vg.inSrc u
    have z3 : N.nIn f1 N.src = 0 := total_zero_of_all_zero fun u _ => by
      have := hle1 u N.src; have := vf.inSrc u; omega
    have bs : b ≠ N.src := fun e => by rw [e] at pos; have := vf.inSrc a; omega
    have as : a ≠ N.src := fun e => by
      have hsrc_in : 0 < N.nIn f a := by
        have aux : ∀ {l' : List α} {x y : α}, DPath (fun u v => u ≠ v ∧ 0 < f u v) l' x y →
            x ≠ y → ∃ u, 0 < f u y := by
          intro l' x y q
          induction q with
          | single _ => intro ne; exact absurd rfl ne
          | @cons u v z t r' _ q' ih =>
            intro _
            by_cases vz : v = z
            · subst vz; exact ⟨u,r'.2⟩
            · exact ih vz
        obtain ⟨u,hu⟩ := aux p ab.symm
        exact Nat.lt_of_lt_of_le hu (le_total_of_mem (f := fun x => f x a) (N.complete u))
      rw [e] at hsrc_in; omega
    unfold val at hf ⊢
    rw [if_neg as.symm] at h1
    rw [if_neg bs.symm] at h2
    rw [if_neg bs.symm,if_neg as.symm] at h3
    omega
  have := min g vg valg
  omega

open Classical in
/-- In a minimum-sum valid flow, any positive edge `u → v` (`u ≠ v`, `v ≠ src`) leads to `snk`. -/
theorem minSum_reaches_snk {k : Nat} {f : α → α → Nat} (vf : N.Valid f) (hf : N.val f = k)
    (min : ∀ g, N.Valid g → N.val g = k → N.nSum f ≤ N.nSum g) {u v : α}
    (uv : u ≠ v) (pos : 0 < f u v) : DReach (fun x y => x ≠ y ∧ 0 < f x y) v N.snk := by
  apply Classical.byContradiction
  intro no
  let S : α → Prop := fun x => DReach (fun a b => a ≠ b ∧ 0 < f a b) v x
  have hv : S v := .refl
  have hsnk : ¬ S N.snk := no
  have hu : ¬ S u := fun h => N.minSum_acyclic vf hf min uv pos h
  have hsrc : ¬ S N.src := by
    intro h
    have : v = N.src := by
      cases h with
      | refl => rfl
      | @step w _ _ r => have := vf.inSrc w; have := r.2; omega
    rw [this] at pos; have := vf.inSrc u; omega
  -- sum nOut over S = sum nIn over S (since src, snk ∉ S)
  have hbal : total N.nodes (fun a => if S a then N.nOut f a else 0) =
      total N.nodes (fun a => if S a then N.nIn f a else 0) := by
    refine total_congr fun a _ => ?_
    by_cases ha : S a
    · have as : a ≠ N.src := fun e => hsrc (e ▸ ha)
      have at' : a ≠ N.snk := fun e => hsnk (e ▸ ha)
      simp [ha,vf.cons a as at']
    · simp [ha]
  -- no edge leaves S
  have hout : total N.nodes (fun a => if S a then N.nOut f a else 0) =
      total N.nodes (fun a => if S a then total N.nodes fun b => if S b then f a b else 0 else 0) := by
    refine total_congr fun a _ => ?_
    by_cases ha : S a
    · simp only [if_pos ha,nOut]
      refine total_congr fun b _ => ?_
      by_cases hb : S b
      · simp [hb]
      · simp only [if_neg hb]
        apply Nat.eq_zero_of_not_pos; intro q
        exact hb (.step ha ⟨fun e => hb (e ▸ ha),q⟩)
    · simp [ha]
  -- but u → v enters S strictly
  have hin : total N.nodes (fun a => if S a then total N.nodes fun b => if S b then f a b else 0 else 0) + 1 ≤
      total N.nodes (fun b => if S b then N.nIn f b else 0) := by
    have e1 : total N.nodes (fun a => if S a then total N.nodes fun b => if S b then f a b else 0 else 0) =
        total N.nodes (fun b => if S b then total N.nodes fun a => if S a then f a b else 0 else 0) := by
      have s1 : ∀ x y, (if S x then if S y then f x y else 0 else 0) =
          (if S y then if S x then f x y else 0 else 0) := by
        intro x y; by_cases hx : S x <;> by_cases hy : S y <;> simp [hx,hy]
      have l1 : total N.nodes (fun a => if S a then total N.nodes fun b => if S b then f a b else 0 else 0) =
          total N.nodes (fun a => total N.nodes fun b => if S a then if S b then f a b else 0 else 0) :=
        total_congr fun a _ => by
          by_cases ha : S a
          · simp [ha]
          · simp only [if_neg ha]; exact (total_zero_of_all_zero fun _ _ => rfl).symm
      have l2 : total N.nodes (fun b => if S b then total N.nodes fun a => if S a then f a b else 0 else 0) =
          total N.nodes (fun b => total N.nodes fun a => if S b then if S a then f a b else 0 else 0) :=
        total_congr fun b _ => by
          by_cases hb : S b
          · simp [hb]
          · simp only [if_neg hb]; exact (total_zero_of_all_zero fun _ _ => rfl).symm
      rw [l1,l2,swap_total]
      exact total_congr fun b _ => total_congr fun a _ => s1 a b
    rw [e1]
    have lt : total N.nodes (fun a => if S a then f a v else 0) < N.nIn f v := by
      unfold nIn
      exact total_lt (fun a _ => by split <;> omega) (N.complete u) (by simp [hu]; exact pos)
    have hlt := total_lt (xs := N.nodes) (f := fun b => if S b then total N.nodes fun a => if S a then f a b else 0 else 0)
      (g := fun b => if S b then N.nIn f b else 0)
      (fun b _ => by
        by_cases hb : S b
        · simp only [if_pos hb,nIn]; exact total_le_total fun a _ => by split <;> omega
        · simp [hb])
      (N.complete v) (by simp [hv]; exact lt)
    omega
  omega
end FinNet
end Network

/-! ## Part 3: Split-vertex node type for graph networks -/

inductive SplitNode (V : Type) where
  | src : SplitNode V
  | snk : SplitNode V
  | vin (v : V) : SplitNode V
  | vout (v : V) : SplitNode V
  deriving DecidableEq

def splitNodes (verts : List V) : List (SplitNode V) :=
  SplitNode.src :: SplitNode.snk :: (verts.map SplitNode.vin ++ verts.map SplitNode.vout)

theorem splitNodes_nodup {l : List V} (nd : l.Nodup) : (splitNodes l).Nodup := by
  have n1 : (l.map SplitNode.vin).Nodup :=
    List.Pairwise.map SplitNode.vin (fun _ _ h e => h (SplitNode.vin.inj e)) nd
  have n2 : (l.map SplitNode.vout).Nodup :=
    List.Pairwise.map SplitNode.vout (fun _ _ h e => h (SplitNode.vout.inj e)) nd
  have dis : ∀ x, x ∈ l.map SplitNode.vin → x ∉ l.map SplitNode.vout := by
    intro x h1 h2
    obtain ⟨a,_,ea⟩ := List.mem_map.1 h1
    obtain ⟨b,_,eb⟩ := List.mem_map.1 h2
    rw [← ea] at eb; cases eb
  have n12 : (l.map SplitNode.vin ++ l.map SplitNode.vout).Nodup :=
    List.nodup_append.2 ⟨n1,n2,fun x hx y hy e => dis x hx (e ▸ hy)⟩
  have hsnk : SplitNode.snk ∉ l.map SplitNode.vin ++ l.map SplitNode.vout := by
    simp
  have hsrc : SplitNode.src ∉ SplitNode.snk :: (l.map SplitNode.vin ++ l.map SplitNode.vout) := by
    simp
  exact List.nodup_cons.2 ⟨hsrc,List.nodup_cons.2 ⟨hsnk,n12⟩⟩

theorem splitNodes_complete (G : Graph V) (x : SplitNode V) : x ∈ splitNodes G.verts := by
  cases x with
  | src => simp [splitNodes]
  | snk => simp [splitNodes]
  | vin v => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨v,G.complete v,rfl⟩)))
  | vout v => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨v,G.complete v,rfl⟩)))

theorem total_splitNodes (G : Graph V) (f : SplitNode V → Nat) :
    total (splitNodes G.verts) f =
      f .src + f .snk + total G.verts (fun v => f (.vin v)) + total G.verts (fun v => f (.vout v)) := by
  have map_tot : ∀ (l : List V) (g : V → SplitNode V),
      total (l.map g) f = total l (fun v => f (g v)) := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih => simp [total,ih]
  have app_tot : ∀ (l1 l2 : List (SplitNode V)),
      total (l1 ++ l2) f = total l1 f + total l2 f := by
    intro l1 l2
    induction l1 with
    | nil => simp [total]
    | cons a l1 ih => simp [total,ih]; omega
  unfold splitNodes
  simp only [total_cons,app_tot,map_tot]
  omega

/-! ## Part 4: The unit-capacity pebbling max-flow / min-cut theorem (`cutflow`) -/

open Classical in
/-- **Unit-capacity pebbling max-flow / min-cut.**
    For any finite graph `G`, root `r`, board `C` with `C r = 0`, and target `k`:
    either `C` delivers `k` pebbles to `r`, or there exists a set `R ⊆ V \ {r}` with no neighbour
    equal to `r` such that
    `(pairSum C - pairsOn C R) + |∂R| + |even(N(R))| < (evenCount C - 1) + k`. -/
theorem unit_pebbling_cutflow (C : Board V) (r0 : C r = 0) (k : Nat) :
    Delivers G C r k ∨
      ∃ R : V → Prop, ¬ R r ∧ (∀ u, R u → ¬ G.adj u r) ∧
        total G.verts (fun v => if ¬ R v then C v / 2 else 0) +
        card G (fun w => ¬ R w ∧ ∃ u, R u ∧ G.adj u w) +
        card G (fun w => C w % 2 = 0 ∧ ∃ u, R u ∧ G.adj u w) + 1 < evenCount G C + k := by
  let F := evenCount G C - 1 + k
  have ev1 : 1 ≤ evenCount G C := by
    have := le_total_of_mem (f := fun v => if C v % 2 = 0 then 1 else 0) (G.complete r)
    unfold evenCount; simp [r0] at this; exact this
  by_cases hbig : pairSum G C < F
  · right
    refine ⟨fun _ => False,id,fun _ h => h.elim,?_⟩
    dsimp only
    simp only [card,not_false_eq_true,true_and,false_and,exists_false,and_false,ite_true,ite_false]
    have z : total G.verts (fun _ : V => (0 : Nat)) = 0 := total_zero_of_all_zero fun _ _ => rfl
    rw [z]; change pairSum G C + 0 + 0 + 1 < evenCount G C + k; omega
  let M := pairSum G C + 1
  let cap : SplitNode V → SplitNode V → Nat := fun a b =>
    match a, b with
    | .src, .vout v => if v ≠ r then C v / 2 else 0
    | .vin v, .vout w => if v = w ∧ v ≠ r then 1 else 0
    | .vin v, .snk => if v = r then M else if C v % 2 = 0 then 1 else 0
    | .vout u, .vin w => if u ≠ r ∧ G.adj u w then M else 0
    | _, _ => 0
  let N : FinNet (SplitNode V) :=
    ⟨splitNodes G.verts,splitNodes_nodup G.nodup,splitNodes_complete G,cap,.src,.snk,by intro h; cases h⟩
  rcases N.maxFlow_minCut F with ex | ⟨S,hS0,hS1,hcut⟩
  · left
    obtain ⟨f,vf,hf,min⟩ := N.minSum_valid ex
    -- Key absorbing property: if v ≠ r is even and f (vin v) (vout v) = 1, then f (vin v) snk = 1
    have absorb : ∀ v, v ≠ r → C v % 2 = 0 → 0 < f (.vin v) (.vout v) → f (.vin v) .snk = 1 := by
      intro v vr ev pos
      have le_s : f (.vin v) .snk ≤ 1 := by
        have := vf.le (.vin v) .snk; simp only [N,cap,if_neg vr,if_pos ev] at this; exact this
      apply Classical.byContradiction
      intro ne1
      have z0 : f (.vin v) .snk = 0 := by omega
      have ne_vv : SplitNode.vin v ≠ SplitNode.vout v := by intro h; cases h
      have reach := N.minSum_reaches_snk vf hf min ne_vv pos
      obtain ⟨l,p⟩ := reach.toPath
      -- vin v ∉ l (else cycle)
      have nvin : SplitNode.vin v ∉ l := by
        intro mem
        -- from vout v we can reach vin v along p
        have r2 : FinNet.DReach (fun x y => x ≠ y ∧ 0 < f x y) (.vout v) (.vin v) := by
          clear ne1 z0 le_s hbig ev1
          have aux : ∀ {l' : List (SplitNode V)} {x t : SplitNode V},
              FinNet.DPath (fun a b => a ≠ b ∧ 0 < f a b) l' x t → SplitNode.vin v ∈ l' →
              FinNet.DReach (fun a b => a ≠ b ∧ 0 < f a b) x (.vin v) := by
            intro l' x t q hm
            induction q with
            | single x => have : SplitNode.vin v = x := by simpa using hm
                          rw [this]; exact .refl
            | @cons a b _ _ r' _ q' ih =>
              rcases List.mem_cons.1 hm with e | hm'
              · rw [e]; exact .refl
              · have := ih hm'
                -- prepend a → b to reach from b to vin v
                clear hm hm'
                have prep : ∀ {z}, (a ≠ b ∧ 0 < f a b) →
                    FinNet.DReach (fun c d => c ≠ d ∧ 0 < f c d) b z →
                    FinNet.DReach (fun c d => c ≠ d ∧ 0 < f c d) a z := by
                  intro z hr hr2
                  induction hr2 with
                  | refl => exact .step .refl hr
                  | step _ r'' ih2 => exact .step ih2 r''
                exact prep r' this
          exact aux p mem
        exact N.minSum_acyclic vf hf min ne_vv pos r2
      -- decrement along (vin v → vout v) and along p, then add (vin v → snk)
      obtain ⟨g1,leg1,balg1,sumg1,offg1⟩ := N.decPath p
      have ne_os : SplitNode.vout v ≠ SplitNode.snk := by intro h; cases h
      have hsum1 : N.nSum g1 + 1 ≤ N.nSum f := sumg1 ne_os
      have e_edge : g1 (.vin v) (.vout v) = f (.vin v) (.vout v) := (offg1 (.vin v) nvin (.vout v)).1
      have e_snk : g1 (.vin v) .snk = 0 := by have := leg1 (.vin v) .snk; omega
      let g : SplitNode V → SplitNode V → Nat := fun a b =>
        (g1 a b - if a = .vin v ∧ b = .vout v then 1 else 0) +
        if a = .vin v ∧ b = .snk then 1 else 0
      have hout_g : ∀ x, N.nOut g x = N.nOut g1 x := by
        intro x; unfold FinNet.nOut g
        by_cases hx : x = .vin v
        · subst hx
          have h1 : total N.nodes (fun b => (g1 (.vin v) b - if b = .vout v then 1 else 0) +
              if b = .snk then 1 else 0) =
              total N.nodes (fun b => g1 (.vin v) b - if b = .vout v then 1 else 0) + 1 := by
            rw [total_add,total_ite_eq N.nodup (N.complete .snk) 1]
          have h2 : total N.nodes (fun b => g1 (.vin v) b) =
              total N.nodes (fun b => g1 (.vin v) b - if b = .vout v then 1 else 0) + 1 := by
            have := total_ite_eq N.nodup (N.complete (.vout v)) 1
            rw [← this,← total_add]
            refine total_congr fun b _ => ?_
            by_cases hb : b = .vout v
            · subst hb; simp; omega
            · simp [hb]
          have h0 : total N.nodes (fun b => (g1 (.vin v) b - if SplitNode.vin v = .vin v ∧ b = .vout v then 1 else 0) +
              if SplitNode.vin v = .vin v ∧ b = .snk then 1 else 0) =
              total N.nodes (fun b => (g1 (.vin v) b - if b = .vout v then 1 else 0) + if b = .snk then 1 else 0) :=
            total_congr fun b _ => by simp
          rw [h0,h1]; omega
        · exact total_congr fun b _ => by simp [hx]
      have hin_g : ∀ y, N.nIn g y + (if y = .vout v then 1 else 0) =
          N.nIn g1 y + (if y = .snk then 1 else 0) := by
        intro y; unfold FinNet.nIn g
        by_cases hy : y = .vout v
        · subst hy
          have h1 : total N.nodes (fun a => (g1 a (.vout v) - if a = .vin v ∧ SplitNode.vout v = .vout v then 1 else 0) +
              if a = .vin v ∧ SplitNode.vout v = .snk then 1 else 0) =
              total N.nodes (fun a => g1 a (.vout v) - if a = .vin v then 1 else 0) :=
            total_congr fun a _ => by simp
          have h2 : total N.nodes (fun a => g1 a (.vout v)) =
              total N.nodes (fun a => g1 a (.vout v) - if a = .vin v then 1 else 0) + 1 := by
            have := total_ite_eq N.nodup (N.complete (.vin v)) 1
            rw [← this,← total_add]
            refine total_congr fun a _ => ?_
            by_cases ha : a = .vin v
            · subst ha; simp; omega
            · simp [ha]
          rw [h1,if_pos rfl,if_neg ne_os]; omega
        · by_cases hs : y = .snk
          · subst hs
            have h1 : total N.nodes (fun a : SplitNode V => (g1 a .snk - if a = .vin v ∧ (SplitNode.snk : SplitNode V) = .vout v then 1 else 0) +
                if a = .vin v ∧ (SplitNode.snk : SplitNode V) = .snk then 1 else 0) =
                total N.nodes (fun a => g1 a .snk) + 1 := by
              have e : total N.nodes (fun a : SplitNode V => (g1 a .snk - if a = .vin v ∧ (SplitNode.snk : SplitNode V) = .vout v then 1 else 0) +
                  if a = .vin v ∧ (SplitNode.snk : SplitNode V) = .snk then 1 else 0) =
                  total N.nodes (fun a => g1 a .snk + if a = .vin v then 1 else 0) :=
                total_congr fun a _ => by simp
              rw [e,total_add,total_ite_eq N.nodup (N.complete (.vin v)) 1]
            rw [h1,if_neg hy,if_pos rfl]
          · rw [if_neg hy,if_neg hs,Nat.add_zero,Nat.add_zero]
            exact total_congr fun a _ => by simp [hy,hs]
      have vg : N.Valid g := by
        refine ⟨fun a b => ?_,fun u => ?_,fun w => ?_,fun x xs xt => ?_⟩
        · simp only [g]
          by_cases h1 : a = .vin v ∧ b = .snk
          · rw [if_pos h1,h1.1,h1.2]; simp only [N,cap,if_neg vr,if_pos ev]; omega
          · rw [if_neg h1,Nat.add_zero]
            exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (leg1 a b) (vf.le a b))
        · simp only [g]
          have h1 : ¬ (u = .vin v ∧ (SplitNode.src : SplitNode V) = .snk) := by intro h; exact absurd h.2 (by intro q; cases q)
          rw [if_neg h1,Nat.add_zero]
          have := leg1 u N.src; have := vf.inSrc u; omega
        · simp only [g]
          have h1 : ¬ ((SplitNode.snk : SplitNode V) = .vin v ∧ w = .snk) := by intro h; exact absurd h.1 (by intro q; cases q)
          rw [if_neg h1,Nat.add_zero]
          have := leg1 N.snk w; have := vf.outSnk w; omega
        · have ho := hout_g x; have hi := hin_g x; have hb := balg1 x; have hc := vf.cons x xs xt
          have xt' : x ≠ SplitNode.snk := xt
          rw [if_neg xt'] at hi
          rw [if_neg xt] at hb
          by_cases hv : x = .vout v
          · rw [if_pos hv] at hi hb; omega
          · rw [if_neg hv] at hi hb; omega
      have valg : N.val g = F := by
        unfold FinNet.val at hf ⊢
        change N.nOut g .src = F
        rw [hout_g .src]
        have hb := balg1 .src
        have z1 : N.nIn f .src = 0 := total_zero_of_all_zero fun u _ => vf.inSrc u
        have z2 : N.nIn g1 .src = 0 := total_zero_of_all_zero fun u _ => by
          have := leg1 u N.src; have := vf.inSrc u; change g1 u N.src = 0; omega
        have n1 : SplitNode.src ≠ SplitNode.vout v := by intro h; cases h
        have n2 : SplitNode.src ≠ N.snk := by intro h; cases h
        rw [if_neg n1,if_neg n2,z1,z2] at hb
        change N.nOut f .src = F at hf
        omega
      have hsumg : N.nSum g = N.nSum g1 := total_congr fun x _ => hout_g x
      have := min g vg valg
      omega
    -- Build the pebbling flow m on G from f
    let m : Arcs V := fun u w => f (.vout u) (.vin w)
    have hcons_in : ∀ v, into G m v = f (.vin v) (.vout v) + f (.vin v) .snk := by
      intro v
      have c := vf.cons (.vin v) (by intro h; cases h) (by intro h; cases h)
      have hi : N.nIn f (.vin v) = into G m v := by
        unfold FinNet.nIn N into m
        rw [total_splitNodes]
        have z1 : f .src (.vin v) = 0 := by have := vf.le .src (.vin v); simp [N,cap] at this; exact this
        have z2 : f .snk (.vin v) = 0 := vf.outSnk _
        have z3 : total G.verts (fun u => f (.vin u) (.vin v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vin u) (.vin v); simp [N,cap] at this; exact this
        omega
      have ho : N.nOut f (.vin v) = f (.vin v) (.vout v) + f (.vin v) .snk := by
        unfold FinNet.nOut N
        rw [total_splitNodes]
        have z1 : f (.vin v) .src = 0 := vf.inSrc _
        have z2 : total G.verts (fun w => f (.vin v) (.vin w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vin v) (.vin w); simp [N,cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vin v) (.vout w)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun w _ => ?_
          by_cases h : w = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin v) (.vout w); simp [N,cap,Ne.symm h] at this; exact this
        omega
      omega
    have hcons_out : ∀ v, outOf G m v = f .src (.vout v) + f (.vin v) (.vout v) := by
      intro v
      have c := vf.cons (.vout v) (by intro h; cases h) (by intro h; cases h)
      have ho : N.nOut f (.vout v) = outOf G m v := by
        unfold FinNet.nOut N outOf m
        rw [total_splitNodes]
        have z1 : f (.vout v) .src = 0 := vf.inSrc _
        have z2 : f (.vout v) .snk = 0 := by have := vf.le (.vout v) .snk; simp [N,cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vout v) (.vout w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vout v) (.vout w); simp [N,cap] at this; exact this
        omega
      have hi : N.nIn f (.vout v) = f .src (.vout v) + f (.vin v) (.vout v) := by
        unfold FinNet.nIn N
        rw [total_splitNodes]
        have z1 : f .snk (.vout v) = 0 := vf.outSnk _
        have z2 : total G.verts (fun u => f (.vout u) (.vout v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vout u) (.vout v); simp [N,cap] at this; exact this
        have z3 : total G.verts (fun u => f (.vin u) (.vout v)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun u _ => ?_
          by_cases h : u = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin u) (.vout v); simp [N,cap,h] at this; exact this
        omega
      omega
    -- Total flow into snk equals val f = F
    have hsnk_eq : N.nIn f .snk = F := by
      have s_all : total N.nodes (N.nOut f) = total N.nodes (N.nIn f) := by
        unfold FinNet.nOut FinNet.nIn; exact swap_total N.nodes N.nodes f
      have e_out : total N.nodes (N.nOut f) = N.val f +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.src) (N.val f)
        rw [← o1,← total_add]
        refine total_congr fun v _ => ?_
        by_cases h1 : v = N.src
        · subst h1; simp [FinNet.val]
        · by_cases h2 : v = N.snk
          · subst h2; have z : N.nOut f N.snk = 0 := total_zero_of_all_zero fun _ _ => vf.outSnk _
            simp [h1,z]
          · simp [h1,h2]
      have e_in : total N.nodes (N.nIn f) = N.nIn f N.snk +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.snk) (N.nIn f N.snk)
        rw [← o1,← total_add]
        refine total_congr fun v _ => ?_
        by_cases h2 : v = N.snk
        · subst h2; simp
        · by_cases h1 : v = N.src
          · subst h1; have z : N.nIn f N.src = 0 := total_zero_of_all_zero fun _ _ => vf.inSrc _
            simp [h2,z]
          · simp [h1,h2]
      have mid : total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) =
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) :=
        total_congr fun v _ => by
          by_cases h : v ≠ N.src ∧ v ≠ N.snk
          · simp [h,vf.cons v h.1 h.2]
          · simp [h]
      have : N.nIn f N.snk = N.val f := by omega
      exact this.trans hf
    have hsnk_sum : N.nIn f .snk = total G.verts (fun v => f (.vin v) .snk) := by
      unfold FinNet.nIn N
      rw [total_splitNodes]
      have z1 : f .src .snk = 0 := by have := vf.le .src .snk; simp [N,cap] at this; exact this
      have z2 : f .snk .snk = 0 := vf.outSnk _
      have z3 : total G.verts (fun v => f (.vout v) .snk) = 0 :=
        total_zero_of_all_zero fun v _ => by have := vf.le (.vout v) .snk; simp [N,cap] at this; exact this
      omega
    have hhit : k ≤ into G m r := by
      have zr : f (.vin r) (.vout r) = 0 := by
        have := vf.le (.vin r) (.vout r); simp [N,cap] at this; exact this
      have ir : into G m r = f (.vin r) .snk := by have := hcons_in r; omega
      have ub : total G.verts (fun v => f (.vin v) .snk) ≤
          f (.vin r) .snk + (evenCount G C - 1) := by
        have o1 := total_ite_eq G.nodup (G.complete r) (f (.vin r) .snk)
        have o2 := total_ite_eq G.nodup (G.complete r) 1
        have ev_eq : evenCount G C = (total G.verts fun v => if v ≠ r ∧ C v % 2 = 0 then 1 else 0) + 1 := by
          have h : evenCount G C =
              (total G.verts fun v => if v ≠ r ∧ C v % 2 = 0 then 1 else 0) +
              total G.verts (fun v => if v = r then 1 else 0) := by
            unfold evenCount; rw [← total_add]
            refine total_congr fun v _ => ?_
            by_cases hv : v = r
            · subst hv; simp [r0]
            · by_cases e : C v % 2 = 0 <;> simp [hv,e]
          rw [o2] at h; exact h
        have le_tot : total G.verts (fun v => f (.vin v) .snk) ≤
            total G.verts (fun v => (if v = r then f (.vin r) .snk else 0) +
              if v ≠ r ∧ C v % 2 = 0 then 1 else 0) := by
          refine total_le_total fun v _ => ?_
          by_cases vr : v = r
          · subst vr; simp
          · have lv := vf.le (.vin v) .snk
            simp only [N,cap,if_neg vr] at lv
            by_cases ev : C v % 2 = 0
            · simp [vr,ev] at lv ⊢; exact lv
            · simp [vr,ev] at lv ⊢; exact lv
        rw [total_add,o1] at le_tot
        omega
      omega
    refine delivers_of_flowK (m := m) ⟨fun a b pos => ?_,fun b => ?_,Nat.le_add_left_of_le hhit,fun v vr => ?_⟩
    · have := vf.le (.vout a) (.vin b); simp only [N,cap] at this
      change 0 < f (.vout a) (.vin b) at pos
      by_cases h : a ≠ r ∧ G.adj a b
      · exact h.2
      · rw [if_neg h] at this; omega
    · have := vf.le (.vout r) (.vin b); simp [N,cap] at this; exact this
    · have ci := hcons_in v; have co := hcons_out v
      have ls := vf.le .src (.vout v); simp only [N,cap,if_pos vr] at ls
      have lp := vf.le (.vin v) (.vout v); simp only [N,cap,vr,ne_eq,not_false_eq_true,and_self,if_true] at lp
      have ln := vf.le (.vin v) .snk; simp only [N,cap,if_neg vr] at ln
      by_cases ev : C v % 2 = 0
      · by_cases p0 : f (.vin v) (.vout v) = 0
        · omega
        · have ab := absorb v vr ev (by omega)
          omega
      · rw [if_neg ev] at ln; omega
  · right
    have hM : N.cutCap S < M := by omega
    obtain ⟨R,hR⟩ : ∃ R : V → Prop, ∀ v, R v ↔ v ≠ r ∧ S (.vout v) := ⟨_,fun _ => Iff.rfl⟩
    have hR0 : ¬ R r := fun h => ((hR r).1 h).1 rfl
    have noM : ∀ a b, S a → ¬ S b → N.cap a b < M := by
      intro a b ha hb
      have le1 : (if ¬ S b then N.cap a b else 0) ≤ total N.nodes (fun y => if ¬ S y then N.cap a y else 0) :=
        le_total_of_mem (f := fun y => if ¬ S y then N.cap a y else 0) (N.complete b)
      have le2 : (if S a then total N.nodes (fun y => if ¬ S y then N.cap a y else 0) else 0) ≤ N.cutCap S :=
        le_total_of_mem (f := fun x => if S x then total N.nodes (fun y => if ¬ S y then N.cap x y else 0) else 0)
          (N.complete a)
      rw [if_pos hb] at le1
      rw [if_pos ha] at le2
      exact Nat.lt_of_le_of_lt (Nat.le_trans le1 le2) hM
    have nSr : ¬ S (.vin r) := fun h => by
      have := noM (.vin r) .snk h hS1; simp [N,cap] at this
    have adjS : ∀ u w, R u → G.adj u w → S (.vin w) := by
      intro u w hu adj
      have hu' := (hR u).1 hu
      apply Classical.byContradiction; intro nw
      have := noM (.vout u) (.vin w) hu'.2 nw
      simp [N,cap,hu'.1,adj] at this
    have noAdjR : ∀ u, R u → ¬ G.adj u r := fun u hu adj => nSr (adjS u r hu adj)
    -- Lower bound cutCap S by the three disjoint families of arcs
    have lb : total G.verts (fun v => if ¬ R v then C v / 2 else 0) +
        card G (fun w => ¬ R w ∧ ∃ u, R u ∧ G.adj u w) +
        card G (fun w => C w % 2 = 0 ∧ ∃ u, R u ∧ G.adj u w) ≤ N.cutCap S := by
      unfold FinNet.cutCap N
      rw [total_splitNodes]; dsimp only
      have hsrc : total G.verts (fun v => if ¬ R v then C v / 2 else 0) ≤
          if S .src then total (splitNodes G.verts) (fun b => if ¬ S b then cap .src b else 0) else 0 := by
        rw [if_pos hS0,total_splitNodes]
        have le_v : total G.verts (fun v => if ¬ R v then C v / 2 else 0) ≤
            total G.verts (fun v => if ¬ S (.vout v) then cap .src (.vout v) else 0) := by
          refine total_le_total fun v _ => ?_
          by_cases vr : v = r
          · subst vr; simp [r0]
          · by_cases sv : S (.vout v)
            · have rv : R v := (hR v).2 ⟨vr,sv⟩; simp [rv]
            · have rv : ¬ R v := fun h => sv ((hR v).1 h).2; simp [rv,sv,cap,vr]
        omega
      have hvin : card G (fun w => ¬ R w ∧ ∃ u, R u ∧ G.adj u w) +
          card G (fun w => C w % 2 = 0 ∧ ∃ u, R u ∧ G.adj u w) ≤
          total G.verts (fun w => if S (.vin w) then
            total (splitNodes G.verts) (fun b => if ¬ S b then cap (.vin w) b else 0) else 0) := by
        unfold card
        rw [← total_add]
        refine total_le_total fun w _ => ?_
        by_cases ex : ∃ u, R u ∧ G.adj u w
        · obtain ⟨u,hu,adj⟩ := ex
          have sw : S (.vin w) := adjS u w hu adj
          have wr : w ≠ r := fun e => noAdjR u hu (e ▸ adj)
          rw [if_pos sw,total_splitNodes]; dsimp only
          have hS1' : ¬ S .snk := hS1
          rw [if_pos hS1']
          have lew := le_total_of_mem (f := fun x => if ¬ S (.vout x) then cap (.vin w) (.vout x) else 0)
            (G.complete w)
          by_cases rw' : R w
          · have hnr : ¬ (¬ R w ∧ ∃ u, R u ∧ G.adj u w) := fun h => h.1 rw'
            rw [if_neg hnr]
            by_cases ev : C w % 2 = 0
            · rw [if_pos ⟨ev,u,hu,adj⟩]
              have hc : cap (.vin w) .snk = 1 := by simp [cap,wr,ev]
              omega
            · rw [if_neg (fun h => ev h.1)]; omega
          · rw [if_pos ⟨rw',u,hu,adj⟩]
            have ns : ¬ S (.vout w) := fun s => rw' ((hR w).2 ⟨wr,s⟩)
            have h1 : (if ¬ S (.vout w) then cap (.vin w) (.vout w) else 0) = 1 := by
              simp [ns,cap,wr]
            rw [h1] at lew
            by_cases ev : C w % 2 = 0
            · rw [if_pos ⟨ev,u,hu,adj⟩]
              have hc : cap (.vin w) .snk = 1 := by simp [cap,wr,ev]
              omega
            · rw [if_neg (fun h => ev h.1)]; omega
        · simp [ex]
      omega
    have hlt := Nat.lt_of_le_of_lt lb hcut
    exact ⟨R,hR0,noAdjR,by dsimp only [F] at hlt; omega⟩

/-! ## Part 5: Multi-source vertex-capacitated Menger with supplies (`vertex_menger_supply`) -/

open Classical in
/-- **Multi-source vertex-capacitated Menger.**
    Given supplies `sup`, pass-through vertices `Pass` (capacity 1), and sinks `Sink`,
    either there is a flow `m` of value `k` into `Sink` with `out(v) ≤ sup(v) + in(v)` and
    `in(v) ≤ 1` on `Pass \ Sink`, `in(v) = 0` outside `Pass ∪ Sink`,
    or there is a cut `R` avoiding `Sink` and its neighbours with `sup(V \ R) + |∂R ∩ Pass| < k`. -/
theorem vertex_menger_supply (sup : V → Nat) (Pass Sink : V → Prop) (k : Nat)
    (sup0 : ∀ v, Sink v → sup v = 0) :
    (∃ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) ∧
      (∀ u, Sink u → ∀ w, m u w = 0) ∧
      total G.verts (fun v => if Sink v then into G m v else 0) = k ∧
      ∀ v, ¬ Sink v → outOf G m v ≤ sup v + into G m v ∧
        (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) ∨
    (∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧ (∀ u w, R u → G.adj u w → ¬ Sink w) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) < k) := by
  let totSup := total G.verts sup
  by_cases hbig : totSup < k
  · right
    refine ⟨fun _ => False,fun _ h => h.elim,fun _ _ h => h.elim,?_⟩
    dsimp only
    simp only [card,not_false_eq_true,true_and,false_and,exists_false,and_false,ite_true,ite_false]
    have z : total G.verts (fun _ : V => (0 : Nat)) = 0 := total_zero_of_all_zero fun _ _ => rfl
    rw [z]; change totSup + 0 < k; omega
  let M := totSup + 1
  let cap : SplitNode V → SplitNode V → Nat := fun a b =>
    match a, b with
    | .src, .vout v => if ¬ Sink v then sup v else 0
    | .vin v, .vout w => if v = w ∧ ¬ Sink v ∧ Pass v then 1 else 0
    | .vin v, .snk => if Sink v then M else 0
    | .vout u, .vin w => if ¬ Sink u ∧ G.adj u w then M else 0
    | _, _ => 0
  let N : FinNet (SplitNode V) :=
    ⟨splitNodes G.verts,splitNodes_nodup G.nodup,splitNodes_complete G,cap,.src,.snk,by intro h; cases h⟩
  rcases N.maxFlow_minCut k with ⟨f,vf,hf⟩ | ⟨S,hS0,hS1,hcut⟩
  · left
    let m : Arcs V := fun u w => f (.vout u) (.vin w)
    have hcons_in : ∀ v, into G m v = f (.vin v) (.vout v) + f (.vin v) .snk := by
      intro v
      have c := vf.cons (.vin v) (by intro h; cases h) (by intro h; cases h)
      have hi : N.nIn f (.vin v) = into G m v := by
        unfold FinNet.nIn N into m
        rw [total_splitNodes]
        have z1 : f .src (.vin v) = 0 := by have := vf.le .src (.vin v); simp [N,cap] at this; exact this
        have z2 : f .snk (.vin v) = 0 := vf.outSnk _
        have z3 : total G.verts (fun u => f (.vin u) (.vin v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vin u) (.vin v); simp [N,cap] at this; exact this
        omega
      have ho : N.nOut f (.vin v) = f (.vin v) (.vout v) + f (.vin v) .snk := by
        unfold FinNet.nOut N
        rw [total_splitNodes]
        have z1 : f (.vin v) .src = 0 := vf.inSrc _
        have z2 : total G.verts (fun w => f (.vin v) (.vin w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vin v) (.vin w); simp [N,cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vin v) (.vout w)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun w _ => ?_
          by_cases h : w = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin v) (.vout w); simp [N,cap,Ne.symm h] at this; exact this
        omega
      omega
    have hcons_out : ∀ v, outOf G m v = f .src (.vout v) + f (.vin v) (.vout v) := by
      intro v
      have c := vf.cons (.vout v) (by intro h; cases h) (by intro h; cases h)
      have ho : N.nOut f (.vout v) = outOf G m v := by
        unfold FinNet.nOut N outOf m
        rw [total_splitNodes]
        have z1 : f (.vout v) .src = 0 := vf.inSrc _
        have z2 : f (.vout v) .snk = 0 := by have := vf.le (.vout v) .snk; simp [N,cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vout v) (.vout w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vout v) (.vout w); simp [N,cap] at this; exact this
        omega
      have hi : N.nIn f (.vout v) = f .src (.vout v) + f (.vin v) (.vout v) := by
        unfold FinNet.nIn N
        rw [total_splitNodes]
        have z1 : f .snk (.vout v) = 0 := vf.outSnk _
        have z2 : total G.verts (fun u => f (.vout u) (.vout v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vout u) (.vout v); simp [N,cap] at this; exact this
        have z3 : total G.verts (fun u => f (.vin u) (.vout v)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun u _ => ?_
          by_cases h : u = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin u) (.vout v); simp [N,cap,h] at this; exact this
        omega
      omega
    have hsnk_eq : N.nIn f .snk = k := by
      have s_all : total N.nodes (N.nOut f) = total N.nodes (N.nIn f) := by
        unfold FinNet.nOut FinNet.nIn; exact swap_total N.nodes N.nodes f
      have e_out : total N.nodes (N.nOut f) = N.val f +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.src) (N.val f)
        rw [← o1,← total_add]
        refine total_congr fun v _ => ?_
        by_cases h1 : v = N.src
        · subst h1; simp [FinNet.val]
        · by_cases h2 : v = N.snk
          · subst h2; have z : N.nOut f N.snk = 0 := total_zero_of_all_zero fun _ _ => vf.outSnk _
            simp [h1,z]
          · simp [h1,h2]
      have e_in : total N.nodes (N.nIn f) = N.nIn f N.snk +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.snk) (N.nIn f N.snk)
        rw [← o1,← total_add]
        refine total_congr fun v _ => ?_
        by_cases h2 : v = N.snk
        · subst h2; simp
        · by_cases h1 : v = N.src
          · subst h1; have z : N.nIn f N.src = 0 := total_zero_of_all_zero fun _ _ => vf.inSrc _
            simp [h2,z]
          · simp [h1,h2]
      have mid : total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) =
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) :=
        total_congr fun v _ => by
          by_cases h : v ≠ N.src ∧ v ≠ N.snk
          · simp [h,vf.cons v h.1 h.2]
          · simp [h]
      have : N.nIn f N.snk = N.val f := by omega
      exact this.trans hf
    have hsnk_sum : N.nIn f .snk = total G.verts (fun v => if Sink v then into G m v else 0) := by
      unfold FinNet.nIn N
      rw [total_splitNodes]
      have z1 : f .src .snk = 0 := by have := vf.le .src .snk; simp [N,cap] at this; exact this
      have z2 : f .snk .snk = 0 := vf.outSnk _
      have z3 : total G.verts (fun v => f (.vout v) .snk) = 0 :=
        total_zero_of_all_zero fun v _ => by have := vf.le (.vout v) .snk; simp [N,cap] at this; exact this
      have z4 : total G.verts (fun v => f (.vin v) .snk) =
          total G.verts (fun v => if Sink v then into G m v else 0) := by
        refine total_congr fun v _ => ?_
        have ci := hcons_in v
        by_cases hs : Sink v
        · have zp : f (.vin v) (.vout v) = 0 := by
            have := vf.le (.vin v) (.vout v); simp [N,cap,hs] at this; exact this
          simp [hs]; omega
        · have zs : f (.vin v) .snk = 0 := by
            have := vf.le (.vin v) .snk; simp [N,cap,hs] at this; exact this
          simp [hs,zs]
      omega
    refine ⟨m,fun a b pos => ?_,fun u hu w => ?_,hsnk_sum.symm.trans hsnk_eq,fun v hv => ?_⟩
    · have := vf.le (.vout a) (.vin b); simp only [N,cap] at this
      change 0 < f (.vout a) (.vin b) at pos
      by_cases h : ¬ Sink a ∧ G.adj a b
      · exact h.2
      · rw [if_neg h] at this; omega
    · have := vf.le (.vout u) (.vin w); simp [N,cap,hu] at this; exact this
    · have ci := hcons_in v; have co := hcons_out v
      have zs : f (.vin v) .snk = 0 := by have := vf.le (.vin v) .snk; simp [N,cap,hv] at this; exact this
      have ls : f .src (.vout v) ≤ sup v := by have := vf.le .src (.vout v); simp [N,cap,hv] at this; exact this
      have lp := vf.le (.vin v) (.vout v); simp only [N,cap,hv,true_and,not_false_eq_true] at lp
      refine ⟨by omega,fun hp => by simp [hp] at lp; omega,fun hp => by simp [hp] at lp; omega⟩
  · right
    have hM : N.cutCap S < M := by omega
    obtain ⟨R,hR⟩ : ∃ R : V → Prop, ∀ v, R v ↔ ¬ Sink v ∧ S (.vout v) := ⟨_,fun _ => Iff.rfl⟩
    have hR0 : ∀ v, R v → ¬ Sink v := fun v h => ((hR v).1 h).1
    have noM : ∀ a b, S a → ¬ S b → N.cap a b < M := by
      intro a b ha hb
      have le1 : (if ¬ S b then N.cap a b else 0) ≤ total N.nodes (fun y => if ¬ S y then N.cap a y else 0) :=
        le_total_of_mem (f := fun y => if ¬ S y then N.cap a y else 0) (N.complete b)
      have le2 : (if S a then total N.nodes (fun y => if ¬ S y then N.cap a y else 0) else 0) ≤ N.cutCap S :=
        le_total_of_mem (f := fun x => if S x then total N.nodes (fun y => if ¬ S y then N.cap x y else 0) else 0)
          (N.complete a)
      rw [if_pos hb] at le1
      rw [if_pos ha] at le2
      exact Nat.lt_of_le_of_lt (Nat.le_trans le1 le2) hM
    have nSink : ∀ w, Sink w → ¬ S (.vin w) := fun w hw h => by
      have := noM (.vin w) .snk h hS1; simp [N,cap,hw] at this
    have adjS : ∀ u w, R u → G.adj u w → S (.vin w) := by
      intro u w hu adj
      have hu' := (hR u).1 hu
      apply Classical.byContradiction; intro nw
      have := noM (.vout u) (.vin w) hu'.2 nw
      simp [N,cap,hu'.1,adj] at this
    have noAdjS : ∀ u w, R u → G.adj u w → ¬ Sink w := fun u w hu adj hw => nSink w hw (adjS u w hu adj)
    have lb : total G.verts (fun v => if ¬ R v then sup v else 0) +
        card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) ≤ N.cutCap S := by
      unfold FinNet.cutCap N
      rw [total_splitNodes]; dsimp only
      have hsrc : total G.verts (fun v => if ¬ R v then sup v else 0) ≤
          if S .src then total (splitNodes G.verts) (fun b => if ¬ S b then cap .src b else 0) else 0 := by
        rw [if_pos hS0,total_splitNodes]
        have le_v : total G.verts (fun v => if ¬ R v then sup v else 0) ≤
            total G.verts (fun v => if ¬ S (.vout v) then cap .src (.vout v) else 0) := by
          refine total_le_total fun v _ => ?_
          by_cases hs : Sink v
          · simp [sup0 v hs]
          · by_cases sv : S (.vout v)
            · have rv : R v := (hR v).2 ⟨hs,sv⟩; simp [rv]
            · have rv : ¬ R v := fun h => sv ((hR v).1 h).2; simp [rv,sv,cap,hs]
        omega
      have hvin : card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) ≤
          total G.verts (fun w => if S (.vin w) then
            total (splitNodes G.verts) (fun b => if ¬ S b then cap (.vin w) b else 0) else 0) := by
        unfold card
        refine total_le_total fun w _ => ?_
        by_cases h : ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w
        · obtain ⟨nrw,hp,u,hu,adj⟩ := h
          have sw : S (.vin w) := adjS u w hu adj
          have nsw : ¬ Sink w := noAdjS u w hu adj
          have nsv : ¬ S (.vout w) := fun sv => nrw ((hR w).2 ⟨nsw,sv⟩)
          rw [if_pos ⟨nrw,hp,u,hu,adj⟩,if_pos sw,total_splitNodes]
          have lew := le_total_of_mem (f := fun x => if ¬ S (.vout x) then cap (.vin w) (.vout x) else 0)
            (G.complete w)
          have h1 : (if ¬ S (.vout w) then cap (.vin w) (.vout w) else 0) = 1 := by
            simp [nsv,cap,nsw,hp]
          rw [h1] at lew
          omega
        · rw [if_neg h]; omega
      omega
    exact ⟨R,hR0,noAdjS,Nat.lt_of_le_of_lt lb hcut⟩
end Seven
#print axioms Seven.delivers_of_flowK
#print axioms Seven.FinNet.maxFlow_minCut
#print axioms Seven.unit_pebbling_cutflow
#print axioms Seven.vertex_menger_supply
