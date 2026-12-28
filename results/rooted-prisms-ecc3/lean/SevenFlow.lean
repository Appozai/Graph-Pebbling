import SevenLock

/-! Wins as finite collections of arcs. A win with the fewest arcs has no circulation, so its
    arcs can be fired source by source. This is the order in which layers can be chosen. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `m a b` is the number of moves from `a` to `b`. -/
abbrev Arcs (V : Type) := V → V → Nat

def outOf (G : Graph V) (m : Arcs V) (v : V) : Nat := total G.verts (fun w => m v w)
def into (G : Graph V) (m : Arcs V) (v : V) : Nat := total G.verts (fun u => m u v)
def size (G : Graph V) (m : Arcs V) : Nat := total G.verts (outOf G m)

def put (m : Arcs V) (u w : V) : Arcs V := fun a b => m a b + if a = u ∧ b = w then 1 else 0
def take (m : Arcs V) (u w : V) : Arcs V := fun a b => m a b - if a = u ∧ b = w then 1 else 0

theorem put_take {m : Arcs V} {u w : V} (h : 0 < m u w) : put (take m u w) u w = m := by
  funext a b; unfold put take; split
  · next e => rw [e.1,e.2]; omega
  · omega

theorem out_put (m : Arcs V) (u w x : V) :
    outOf G (put m u w) x = outOf G m x + if x = u then 1 else 0 := by
  unfold outOf put
  rw [total_add]
  by_cases e : x = u
  · subst e; simp only [true_and,ite_true]
    rw [total_ite_eq G.nodup (G.complete w) 1]
  · simp only [e,false_and,ite_false]
    rw [total_zero_of_all_zero (fun _ _ => rfl)]

theorem into_put (m : Arcs V) (u w x : V) :
    into G (put m u w) x = into G m x + if x = w then 1 else 0 := by
  unfold into put
  rw [total_add]
  by_cases e : x = w
  · subst e; simp only [and_true,ite_true]
    rw [total_ite_eq G.nodup (G.complete u) 1]
  · simp only [e,and_false,ite_false]
    rw [total_zero_of_all_zero (fun _ _ => rfl)]

theorem size_put (m : Arcs V) (u w : V) : size G (put m u w) = size G m + 1 := by
  have e : outOf G (put m u w) = fun x => outOf G m x + if x = u then 1 else 0 := by
    funext x; exact out_put m u w x
  unfold size
  rw [e,total_add,total_ite_eq G.nodup (G.complete u) 1]

theorem le_out (m : Arcs V) (a b : V) : m a b ≤ outOf G m a :=
  le_total_of_mem (f := fun w => m a w) (G.complete b)
theorem le_into (m : Arcs V) (a b : V) : m a b ≤ into G m b :=
  le_total_of_mem (f := fun u => m u b) (G.complete a)

theorem of_out {m : Arcs V} {a : V} (h : 0 < outOf G m a) : ∃ b, 0 < m a b := by
  apply Classical.byContradiction
  intro no
  have : outOf G m a = 0 := total_zero_of_all_zero (fun b _ =>
    Nat.eq_zero_of_not_pos (fun q => no ⟨b,q⟩))
  omega
theorem of_into {m : Arcs V} {b : V} (h : 0 < into G m b) : ∃ a, 0 < m a b := by
  apply Classical.byContradiction
  intro no
  have : into G m b = 0 := total_zero_of_all_zero (fun a _ =>
    Nat.eq_zero_of_not_pos (fun q => no ⟨a,q⟩))
  omega

/-- Every nonempty part of the arcs has a vertex that sends and never receives. -/
def Sourced (G : Graph V) (m : Arcs V) : Prop :=
  ∀ m' : Arcs V, (∀ a b, m' a b ≤ m a b) → (∃ a b, 0 < m' a b) →
    ∃ a b, 0 < m' a b ∧ into G m' a = 0

/-- The arcs of a win of `C` at `r`, stopped at the first arrival. -/
structure Flow (G : Graph V) (r : V) (C : Board V) (m : Arcs V) : Prop where
  adj : ∀ a b, 0 < m a b → G.adj a b
  stop : ∀ b, m r b = 0
  hit : 1 ≤ C r + into G m r
  bal : ∀ v, v ≠ r → 2 * outOf G m v ≤ C v + into G m v

theorem flow_of_win {C : Board V} (h : Solves G C r) : ∃ m, Flow G r C m := by
  have zero : ∀ X : Board V, 1 ≤ X r → ∃ m, Flow G r X m := by
    intro X e
    refine ⟨fun _ _ => 0,fun _ _ q => absurd q (by omega),fun _ => rfl,by omega,fun v _ => ?_⟩
    have : outOf G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    omega
  refine play (G:=G) (r:=r) (P := fun X => ∃ m, Flow G r X m) zero ?_ h
  intro X Y s _ ih
  by_cases e : 1 ≤ X r
  · exact zero X e
  obtain ⟨u,w,a,g,hu,hw,o⟩ := s
  obtain ⟨m,f⟩ := ih
  have ur : u ≠ r := fun q => by subst q; omega
  have ne : u ≠ w := fun q => G.irrefl u (q ▸ a)
  refine ⟨put m u w,?_,?_,?_,?_⟩
  · intro x y h
    unfold put at h
    by_cases q : x = u ∧ y = w
    · rw [q.1,q.2]; exact a
    · rw [if_neg q] at h; exact f.adj x y (by omega)
  · intro y
    have := f.stop y
    simp [put,this,Ne.symm ur]
  · have := f.hit
    rw [into_put]
    by_cases q : r = w
    · rw [if_pos q]; omega
    · rw [if_neg q,← o r (Ne.symm ur) q]; omega
  · intro v vr
    have b := f.bal v vr
    rw [into_put,out_put]
    by_cases vu : v = u
    · subst vu; rw [if_pos rfl,if_neg ne]; omega
    by_cases vw : v = w
    · subst vw; rw [if_neg vu,if_pos rfl]; omega
    rw [if_neg vu,if_neg vw,← o v vu vw]; omega

/-- A set closed under a map contains one on which the map is onto. -/
theorem core (g : V → V) : ∀ (k : Nat) (L : List V), L.length = k → L ≠ [] → (∀ v ∈ L, g v ∈ L) →
    ∃ D : List V, D ≠ [] ∧ (∀ v ∈ D, g v ∈ D) ∧ (∀ v ∈ D, ∃ u ∈ D, g u = v) ∧ ∀ v ∈ D, v ∈ L := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L len ne closed
    by_cases onto : ∀ v ∈ L, ∃ u ∈ L, g u = v
    · exact ⟨L,ne,closed,onto,fun _ h => h⟩
    let D := L.filter (fun v => decide (∃ u ∈ L, g u = v))
    have mem : ∀ v, v ∈ D ↔ v ∈ L ∧ ∃ u ∈ L, g u = v := by
      intro v; simp [D,List.mem_filter]
    have small : D.length < k := by
      rw [← len]
      apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
      intro eq
      have all := List.length_filter_eq_length_iff.mp eq
      exact onto (fun v h => by simpa using all v h)
    have some : D ≠ [] := by
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil L ne
      have : g v ∈ D := (mem _).mpr ⟨closed v hv,v,hv,rfl⟩
      exact List.ne_nil_of_mem this
    obtain ⟨E,a,b,c,d⟩ := ih D.length small D rfl some (fun v hv =>
      (mem _).mpr ⟨closed v ((mem v).mp hv).1,v,((mem v).mp hv).1,rfl⟩)
    exact ⟨E,a,b,c,fun v hv => ((mem v).mp (d v hv)).1⟩

theorem total_lt {xs : List V} {f g : V → Nat} (le : ∀ x ∈ xs, f x ≤ g x) {a : V} (ha : a ∈ xs)
    (lt : f a < g a) : total xs f < total xs g := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    have tail : ∀ y ∈ rest, f y ≤ g y := fun y h => le y (List.mem_cons_of_mem _ h)
    have hx := le x List.mem_cons_self
    simp only [total_cons]
    rcases List.mem_cons.mp ha with e | h
    · subst e; have := total_le_total tail; omega
    · have := ih tail h; omega

/-- A flow with a circulation can be made smaller. -/
theorem Flow.shrink {C : Board V} {m : Arcs V} (f : Flow G r C m) (bad : ¬ Sourced G m) :
    ∃ m', Flow G r C m' ∧ size G m' < size G m := by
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

/-- Every win has a flow whose arcs can be fired source by source. -/
theorem sourced_flow {C : Board V} (h : Solves G C r) : ∃ m, Flow G r C m ∧ Sourced G m := by
  obtain ⟨m,f⟩ := flow_of_win h
  have all : ∀ (k : Nat) (m : Arcs V), size G m = k → Flow G r C m →
      ∃ m, Flow G r C m ∧ Sourced G m := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m e f
      by_cases s : Sourced G m
      · exact ⟨m,f,s⟩
      obtain ⟨m',f',lt⟩ := f.shrink s
      exact ih _ (e ▸ lt) m' rfl f'
  exact all _ m rfl f
end Seven
