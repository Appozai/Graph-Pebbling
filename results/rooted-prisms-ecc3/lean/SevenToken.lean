import SevenCoreShape1
import SevenTwoSink
import SevenGates

/-! # Flows to several targets, and flow or cut for a board
    `reach_of_flow`: arcs with `T v + 2 * out v ≤ C v + in v` at every site move the board `C` to one covering `T`.
    `send_or_cut`: for a board `B` and sinks `S`, either `k` pebbles of `B` reach the sinks, every other odd site being
    used at most once, or a set `R` off the sinks has fewer than `k` ways out: pairs outside `R` plus odd exits.
    Any graph; no price, cost or distance hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Arcs that leave `T` behind. -/
structure FlowT (G : Graph V) (C T : Board V) (m : Arcs V) : Prop where
  adj : ∀ a b, 0 < m a b → G.adj a b
  bal : ∀ v, T v + 2 * outOf G m v ≤ C v + into G m v

theorem FlowT.shrink {C T : Board V} {m : Arcs V} (f : FlowT G C T m) (bad : ¬ Sourced G m) :
    ∃ m', FlowT G C T m' ∧ size G m' < size G m := by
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
  refine ⟨n,⟨fun a b h => f.adj a b (Nat.lt_of_lt_of_le h (nm a b)),?_⟩,?_⟩
  · intro v
    have a := f.bal v
    have b := hin v
    by_cases h : v ∈ D
    · rw [if_pos h] at b; have := hout v h; omega
    · rw [if_neg h] at b; have := hle v; omega
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil D ne
    exact total_lt (fun x _ => hle x) (G.complete v) (hout v hv)

theorem reach_of_sourced {C T : Board V} {m : Arcs V} (f : FlowT G C T m) (src : Sourced G m) :
    ∃ E, Reach G C E ∧ leBoard T E := by
  have all : ∀ (s : Nat) (C : Board V) (m : Arcs V), size G m = s → FlowT G C T m →
      Sourced G m → ∃ E, Reach G C E ∧ leBoard T E := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro C m hs f src
      by_cases h0 : ∃ a b, 0 < m a b
      · obtain ⟨a,b,pos,in0⟩ := src m (fun _ _ => Nat.le_refl _) h0
        have adj := f.adj a b pos
        have ab : a ≠ b := fun e => G.irrefl a (e ▸ adj)
        have oa : 1 ≤ outOf G m a := Nat.lt_of_lt_of_le pos (le_out m a b)
        have ca : 2 ≤ C a := by have := f.bal a; omega
        have st : Step G C (hop C a b) := hop_step adj ca
        let m' := take m a b
        have e : put m' a b = m := put_take pos
        have hsz : size G m = size G m' + 1 := by rw [← e,size_put]
        have hout : ∀ x, outOf G m x = outOf G m' x + if x = a then 1 else 0 := by
          intro x; rw [← e,out_put]
        have hin : ∀ x, into G m x = into G m' x + if x = b then 1 else 0 := by
          intro x; rw [← e,into_put]
        have le : ∀ u v, m' u v ≤ m u v := fun u v => Nat.sub_le _ _
        have f' : FlowT G (hop C a b) T m' := by
          refine ⟨fun u v q => f.adj u v (Nat.lt_of_lt_of_le q (le u v)),?_⟩
          intro v
          have bv := f.bal v; have ov := hout v; have iv := hin v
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
        exact ⟨C,.refl _,fun v => by
          have := f.bal v
          have : into G m v = 0 := total_zero_of_all_zero fun a _ => zm a v
          omega⟩
  exact all _ C m rfl f src

/-- **Every balanced set of arcs is a play.** -/
theorem reach_of_flow {C T : Board V} {m : Arcs V} (f : FlowT G C T m) : ∃ E, Reach G C E ∧ leBoard T E := by
  have all : ∀ (s : Nat) (m : Arcs V), size G m = s → FlowT G C T m → ∃ E, Reach G C E ∧ leBoard T E := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro m hs f
      by_cases src : Sourced G m
      · exact reach_of_sourced f src
      · obtain ⟨m',f',lt⟩ := f.shrink src
        exact ih _ (hs ▸ lt) m' rfl f'
  exact all _ m rfl f

/-- An odd way out of `R`. -/
def OddExit (G : Graph V) (B : Board V) (R : V → Prop) (w : V) : Prop :=
  ¬ R w ∧ B w % 2 = 1 ∧ ∃ u, R u ∧ G.adj u w

open Classical in
/-- **Flow or cut, one sink.** -/
theorem send_or_cut (B : Board V) (t : V) (k : Nat) (t0 : B t = 0) :
    Delivers G B t k ∨ ∃ R : V → Prop, ¬ R t ∧ (∀ u, R u → ¬ G.adj u t) ∧
      total G.verts (fun v => if ¬ R v then B v / 2 else 0) + card G (OddExit G B R) < k := by
  rcases vertex_menger_supply (G := G) (fun v => B v / 2) (fun v => B v % 2 = 1) (fun v => v = t) k
      (fun v e => by subst e; simp [t0]) with ⟨m,adj,stop,hit,bal⟩ | ⟨R,no,far,few⟩
  · left
    refine delivers_of_flowK (m := m) ⟨adj,stop t rfl,?_,?_⟩
    · have : into G m t = k := by
        rw [← hit,← total_ite_eq G.nodup (G.complete t) (into G m t)]
        refine total_congr fun v _ => ?_
        by_cases e : v = t
        · subst e; simp
        · simp [e]
      omega
    · intro v vt
      obtain ⟨a,b,c⟩ := bal v vt
      by_cases o : B v % 2 = 1
      · have := b o; omega
      · have := c o; omega
  · right
    exact ⟨R,fun h => no t h rfl,fun u h a => far u t h a rfl,few⟩

open Classical in
/-- **Flow or cut, one pebble to each of two sites.** -/
theorem fork_or_cut_board (B : Board V) {s t : V} (ne : s ≠ t) (s0 : B s = 0) (t0 : B t = 0) :
    (∃ E, Reach G B E ∧ 1 ≤ E s ∧ 1 ≤ E t) ∨ ∃ R : V → Prop, ¬ R s ∧ ¬ R t ∧
      total G.verts (fun v => if ¬ R v then B v / 2 else 0) + card G (OddExit G B R) +
        (if ∃ u, R u ∧ G.adj u s then 1 else 0) + (if ∃ u, R u ∧ G.adj u t then 1 else 0) ≤ 1 := by
  rcases two_sink_flow (G := G) (fun v => B v / 2) (fun v => B v % 2 = 1) ne (by simp [s0]) (by simp [t0])
      (by simp [s0]) (by simp [t0]) with ⟨m,adj,o1,o2,i1,i2,bal⟩ | ⟨R,a,b,few⟩
  · left
    have oz : ∀ {x}, (∀ w, m x w = 0) → outOf G m x = 0 := fun h => total_zero_of_all_zero fun w _ => h w
    obtain ⟨E,w,le⟩ := reach_of_flow (G := G) (C := B) (T := fun v => if v = s ∨ v = t then 1 else 0) (m := m)
      ⟨adj,fun v => by
        by_cases vs : v = s
        · subst vs; have := oz o1; simp only [true_or,if_true]; omega
        by_cases vt : v = t
        · subst vt; have := oz o2; simp only [or_true,if_true]; omega
        obtain ⟨x,y,z⟩ := bal v vs vt
        simp only [vs,vt,or_self,if_false]
        by_cases o : B v % 2 = 1
        · have := y o; omega
        · have := z o; omega⟩
    exact ⟨E,w,by have := le s; simpa using this,by have := le t; simpa using this⟩
  · right
    exact ⟨R,a,b,few⟩
end Seven
#print axioms Seven.reach_of_flow
#print axioms Seven.send_or_cut
#print axioms Seven.fork_or_cut_board
