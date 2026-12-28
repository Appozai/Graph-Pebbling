import SevenNoTouch

/-! # Two first steps of the count of defects
    `zeros_win`: the price as a test. On a graph where every board of `p` pebbles wins, take three pebbles on every site of `T`, none on `Z`, and
    one on all others. This wins if `p + |Z| ≤ n + 2 |T|`. For `p = n`: at most twice as many empty sites as triples, the root counted.
    `pair_to_door`: in a loss, no pair reaches, through occupied donor sites, a solid site next to the door `g` of a centre `f` of weight four.
    The pair may be bare, and the way may pass holes. Proof: `pass_hole` puts a root-layer pebble on `g`, then `load_law` at `f`.
    `odd_walk`: a pair walks through odd donor sites, other pairs included, and none of them loses weight.
    `unit_to_door`: `pair_to_door` where the way may use all odd sites, the pairs of `f` included. This is the form the count needs.
    Any graph, any number of pairs; only `zeros_win` uses the price. Neither statement closes `LeastLeft`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- **The price as a test board.** -/
theorem zeros_win {p : Nat} (up : HasRootedUpper G r 1 p) {T Z : V → Prop} (apart : ∀ v, T v → ¬ Z v)
    (few : p + sites G Z ≤ G.order + 2 * sites G T) : Solves G (fun v => if T v then 3 else if Z v then 0 else 1) r := by
  refine up _ ?_
  have one : ∀ l : List V, total l (fun _ => 1) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [total,List.length_cons] at *; omega
  have a : mass G (fun v => if T v then 3 else if Z v then 0 else 1) + sites G Z = G.order + 2 * sites G T := by
    unfold mass sites
    rw [← total_scale_left,← total_add,show G.order = total G.verts (fun _ => 1) from (one _).symm,← total_add]
    refine total_congr fun v _ => ?_
    by_cases h : T v
    · simp [h,apart v h]
    · by_cases z : Z v <;> simp [h,z]
  omega

open Classical in
/-- **No pair reaches a solid site next to another centre's door.** -/
theorem pair_to_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {f g z x : V} {F S : V → Prop}
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r) (zg : G.adj z g) (hA : 1 ≤ A z) (hB : 1 ≤ B z) (xz : x ≠ z) (px : 2 ≤ B x)
    (hS : ∀ v, S v → 1 ≤ B v ∧ v ≠ z ∧ v ≠ f ∧ ¬ F v) (w : Way G S z x) (zf : z ≠ f) (xf : x ≠ f)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ x ∧ t ≠ z)
    (four : 4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + B t / 2 else 0)) : False := by
  obtain ⟨P,hP,nz,lost⟩ := pass_hole bad zg hA hB xz px (fun v h => ⟨(hS v h).1,(hS v h).2.1⟩) w
  have law := load_law lost (by simp [br]) fr fg gr
  have nf : ¬ (f = z ∨ P f) := fun h => h.elim (fun q => zf q.symm) fun h => (hP f h).elim (fun q => xf q.symm) fun s => (hS f s).2.2.1 rfl
  have fg' : f ≠ g := adj_ne fg
  have one : min 1 ((if g = z then 0 else A g) + if g = g then 1 else 0) = 1 := by rw [if_pos rfl]; omega
  rw [one] at law
  simp only [if_neg nf,if_neg (Ne.symm zf),if_neg fg',Nat.add_zero] at law
  have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G
      (fun v => (if v = z then 0 else A v) + if v = g then 1 else 0) (fun v => if v = z ∨ P v then 0 else B v) f g := total_le_total fun t _ => by
    by_cases h : F t
    · have y := hF t h
      have nt : ¬ (t = z ∨ P t) := fun q => q.elim y.2.2.2.2 fun q => (hP t q).elim y.2.2.2.1 fun s => (hS t s).2.2.2 h
      simp only [if_pos h,if_neg nt,if_neg y.2.2.2.2,if_neg y.2.2.1]
      rw [if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ g from ⟨y.1,y.2.1,y.2.2.1⟩)]; omega
    · rw [if_neg h]; exact Nat.zero_le _
  omega
open Classical in
/-- **A pair walks through odd sites and leaves their weight.** The sites of the way, pairs or not, lose one donor pebble each, so `B v / 2`
stays the same. The pair arrives at `q` as one donor pebble. The rest still loses. -/
theorem odd_walk (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {x q : V} (xq : x ≠ q) (px : 2 ≤ B x)
    (w : Way G (fun v => B v % 2 = 1) q x) : ∃ P : V → Prop, (∀ v, P v → B v % 2 = 1 ∧ v ≠ x ∧ v ≠ q) ∧
      ¬ Solves (Cart G K2Graph) (two A (fun v => if v = x then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v)) (r,0) := by
  obtain ⟨l,W⟩ := w.lane xq
  have xr : x ≠ r := fun h => by rw [h,br] at px; omega
  have ro : outOf G l r = 0 := Nat.eq_zero_of_not_pos fun h => (W.on r h).elim (fun k => xr k.symm) fun k => by simp only [br] at k; omega
  obtain ⟨P,hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ v ≠ x ∧ v ≠ q ∧ 0 < outOf G l v := ⟨_,fun _ => Iff.rfl⟩
  refine ⟨P,fun v h => ⟨(W.on v ((hP v).1 h).2.2).resolve_left ((hP v).1 h).1,((hP v).1 h).1,((hP v).1 h).2.1⟩,fun win => bad ?_⟩
  obtain ⟨m0,m1,F⟩ := biFlow_iff.1 win
  have key : ∀ v, (if v = x then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v)
      + 2 * outOf G l v ≤ B v + into G l v := fun v => by
    have b := W.bal v
    have o := W.one v
    by_cases vx : v = x
    · subst vx; rw [if_pos rfl,if_neg xq] at b; rw [if_pos rfl]; omega
    · by_cases vq : v = q
      · subst vq; have z := W.stop; rw [if_pos rfl,if_neg vx] at b; rw [if_neg vx,if_pos rfl]; omega
      · rw [if_neg vq,if_neg vx] at b
        by_cases h : 0 < outOf G l v
        · have odd : B v % 2 = 1 := (W.on v h).resolve_left vx
          rw [if_neg vx,if_neg vq,if_pos ((hP v).2 ⟨vx,vq,h⟩)]; omega
        · rw [if_neg vx,if_neg vq,if_neg (fun k => h ((hP v).1 k).2.2)]; omega
  refine biFlow_iff.2 ⟨m0,addArcs m1 l,F.adj0,fun a b h => ?_,F.stop0,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩
  · by_cases h1 : 0 < m1 a b
    · exact F.adj1 a b h1
    · exact W.adj a b (by simp only [addArcs] at h; omega)
  · have := F.stop1 b; have := le_out (G:=G) l r b; simp only [addArcs]; omega
  · have h := F.hit; have k := key r; rw [into_addArcs]; omega
  · have h := F.bal0 v vr; have k := key v; have o := W.one v; have b := W.bal v; rw [into_addArcs,outOf_addArcs]; omega
  · have h := F.bal1 v vr; have k := key v; rw [into_addArcs,outOf_addArcs]; omega

open Classical in
/-- **No pair of the odd component reaches a solid site next to a door.** As `pair_to_door`, but the way may use every odd site, the pairs `F` of
the centre included. -/
theorem unit_to_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {f g z x : V} {F : V → Prop}
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r) (ef : B f % 2 = 0) (zg : G.adj z g) (hA : 1 ≤ A z) (oz : B z % 2 = 1) (xz : x ≠ z)
    (px : 2 ≤ B x) (xf : x ≠ f) (w : Way G (fun v => B v % 2 = 1) z x) (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ x ∧ t ≠ z)
    (four : 4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + B t / 2 else 0)) : False := by
  obtain ⟨P,hP,lost⟩ := odd_walk bad br xz px w
  have zf : z ≠ f := fun q => by rw [q] at oz; omega
  have rz : r ≠ z := fun q => by rw [← q,br] at oz; omega
  have rx : r ≠ x := fun q => by rw [← q,br] at px; omega
  have c := cross_loss lost zg (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm xz),if_pos rfl]; omega)
  have law := load_law c (by simp [rz,rx,br]) fr fg gr
  have nf : ¬ P f := fun h => by have := (hP f h).1; omega
  have fg' : f ≠ g := adj_ne fg
  have one : ∀ a : Nat, min 1 (a + 1) = 1 := fun a => by omega
  simp only [or_false,if_true,one,if_neg nf,if_neg (Ne.symm zf),if_neg fg',if_neg (Ne.symm xf),Nat.add_zero] at law
  have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G
      (fun v => (if v = z then 0 else A v) + if v = g then 1 else 0)
      (fun v => if v = z then 0 else if v = x then B v - 2 else if v = z then B v + 1 else if P v then B v - 1 else B v) f g :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have y := hF t h
        simp only [if_pos h,if_neg y.2.2.2.2,if_neg y.2.2.2.1,if_neg y.2.2.1]
        by_cases p : P t
        · have := (hP t p).1
          simp only [if_pos p]
          rw [if_pos (show 2 ≤ B t - 1 ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩)]; omega
        · simp only [if_neg p]
          rw [if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ g from ⟨y.1,y.2.1,y.2.2.1⟩)]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  omega
end Seven
#print axioms Seven.zeros_win
#print axioms Seven.pair_to_door
#print axioms Seven.odd_walk
#print axioms Seven.unit_to_door
