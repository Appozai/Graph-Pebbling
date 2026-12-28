import SevenGateLaw
import SevenSidesEnd

/-! # Two near centres without a free hole
    A six-pair loss with two centres `e`, `f` and two different doors `w`, `w'`. Suppose every site with one donor pebble has a root-layer pebble (so the
    only holes are bare pairs), and some odd pair `x` can be left out so that both centres still weigh four. Then there is no loss (`near_shut`).
    Proof: no pair has an odd way to the root (`no_root`), no centre is next to a site with an odd way to the root (`centre_root`), and the odd
    component of `x` is next to no door (`unit_to_door`). So `e`, `f` and `w`, `w'` are two layers of gates around `x`. The price asks for six.
    `shared_door`: two centres of weight four never share a door. No price. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

theorem way_self {S : V → Prop} {a b : V} (w : Way G S b a) : Way G (fun v => S v ∧ Way G S b v) b a := by
  induction w with
  | edge h => exact .edge h
  | step h s w ih => exact .step h ⟨s,w⟩ ih

/-- A pebble on the root is a win. -/
theorem root_wins {A B : Board V} (h : 1 ≤ A r) : Solves (Cart G K2Graph) (two A B) (r,0) := ⟨_,.refl _,h⟩

/-- **No odd way from a pair to the root**, if all single donor pebbles stand above a root-layer pebble. -/
theorem no_root (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) (off : ∀ x, 2 ≤ B x → ¬ G.adj x r)
    (solid : ∀ v, B v = 1 → 1 ≤ A v) {t : V} (pt : 2 ≤ B t) : ¬ Way G (fun v => B v % 2 = 1) r t := fun w => by
  cases w.rev with
  | edge h => exact off t pt (G.symm h)
  | @step _ y h oy w' =>
    have b1 : B y = 1 := by
      have o : B y % 2 = 1 := oy
      have np : ¬ 2 ≤ B y := fun q => off y q (G.symm h)
      omega
    have ty : t ≠ y := fun q => by rw [q] at pt; omega
    obtain ⟨P,hP,lost⟩ := odd_walk bad br ty pt w'.rev
    have a := solid y b1
    refine cross_loss lost (G.symm h) (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm ty),if_pos rfl]; omega) (root_wins ?_)
    rw [if_pos rfl]; omega

open Classical in
/-- **A centre of weight four is not next to a site with an odd way to the root.** -/
theorem centre_root (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) (off : ∀ x, 2 ≤ B x → ¬ G.adj x r)
    (solid : ∀ v, B v = 1 → 1 ≤ A v) {e y : V} (ee : B e % 2 = 0)
    (four : 4 ≤ 2 * A e + B e + total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then A t + B t / 2 else 0))
    (ey : G.adj e y) (oy : B y % 2 = 1) : ¬ Way G (fun v => B v % 2 = 1) r y := fun w => by
  have one : ∀ v, B v % 2 = 1 → Way G (fun v => B v % 2 = 1) r v → B v = 1 := fun v o q =>
    Classical.byContradiction fun h => no_root bad br off solid (t:=v) (by omega) q
  have y1 := one y oy w
  have ay := solid y y1
  obtain ⟨T,hT⟩ : ∃ T : V → Prop, ∀ t, T t ↔ 2 ≤ B t ∧ G.adj t e := ⟨_,fun _ => Iff.rfl⟩
  have same : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then A t + B t / 2 else 0) = total G.verts (fun t => if T t then A t + B t / 2 else 0) :=
    total_congr fun t _ => by
      by_cases h : T t
      · rw [if_pos h,if_pos ((hT t).1 h)]
      · rw [if_neg h,if_neg fun q => h ((hT t).2 q)]
  rw [same] at four
  have c := cross_loss bad ey (T:=T) (fun t h => ⟨((hT t).1 h).1,((hT t).1 h).2,fun q => by have := ((hT t).1 h).1; rw [q] at this; omega⟩) four
  have yr : y ≠ r := fun q => by rw [q,br] at oy; omega
  have free : ∀ v, B v % 2 = 1 → B v = 1 → ¬ (v = e ∨ T v) := fun v o b h =>
    h.elim (fun q => by rw [q] at o; omega) fun q => by have := ((hT v).1 q).1; omega
  obtain ⟨P,hP,nP,lost⟩ := walk_loss c yr (by rw [if_neg (free y oy y1),if_pos rfl]; omega)
    (S:=fun v => B v % 2 = 1 ∧ Way G (fun v => B v % 2 = 1) r v)
    (fun v h => by have b := one v h.1 h.2; have := solid v b; rw [if_neg (free v h.1 b)]; omega) (way_self w)
  exact lost (root_wins (by rw [if_pos rfl]; omega))

open Classical in
/-- Weight of the centre `e` when the pair `x` is left out. -/
noncomputable def restWeight (G : Graph V) (A B : Board V) (e x : V) : Nat :=
  2 * A e + B e + total G.verts fun t => if 2 ≤ B t ∧ G.adj t e ∧ t ≠ x then A t + B t / 2 else 0

open Classical in
theorem restWeight_le (e x : V) : restWeight G A B e x ≤
    2 * A e + B e + total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then A t + B t / 2 else 0) := by
  unfold restWeight
  refine Nat.add_le_add_left (total_le_total fun t _ => ?_) _
  by_cases h : 2 ≤ B t ∧ G.adj t e ∧ t ≠ x
  · rw [if_pos h,if_pos ⟨h.1,h.2.1⟩]; exact Nat.le_refl _
  · rw [if_neg h]; exact Nat.zero_le _

open Classical in
/-- **Two near centres, two doors, no free hole: no loss.** -/
theorem near_shut {c : Connected G} (L : SixLoss G c r A B) {e f w w' x : V} (C : TwoCentres G r B e f) (he : Heavy G B e) (hf : Heavy G B f)
    (ew : G.adj e w) (wr : G.adj w r) (fw : G.adj f w') (wr' : G.adj w' r) (ne : w ≠ w') (solid : ∀ v, B v = 1 → 1 ≤ A v)
    (px : 2 ≤ B x) (ox : B x % 2 = 1) (re : 4 ≤ restWeight G A B e x) (rf : 4 ≤ restWeight G A B f x) : False := by
  have bad := L.s.bad
  have br := L.s.br
  have co := L.cost
  have ee := C.ee
  have ef := C.ef
  have er := co.heavy_near he
  have fr := co.heavy_near hf
  have bw := co.heavy_door he ew wr
  have bw' := co.heavy_door hf fw wr'
  have we : w ≠ e := fun q => er (q ▸ wr)
  have wf : w ≠ f := fun q => fr (q ▸ wr)
  have we' : w' ≠ e := fun q => er (q ▸ wr')
  have wf' : w' ≠ f := fun q => fr (q ▸ wr')
  have nr := fun {t : V} (pt : 2 ≤ B t) => no_root bad br L.off solid pt
  have ne' := fun {y : V} => centre_root bad br L.off solid ee (Nat.le_trans re (restWeight_le e x)) (y:=y)
  have nf' := fun {y : V} => centre_root bad br L.off solid ef (Nat.le_trans rf (restWeight_le f x)) (y:=y)
  -- the five even sites
  have two := L.two_more C
  have evens : ∀ v, B v % 2 = 0 → v = r ∨ v = e ∨ v = f ∨ v = w ∨ v = w' := fun v hv => by
    apply Classical.byContradiction; intro no
    have k1 := sites_drop (G:=G) (p:=fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) (a:=w) ⟨⟨⟨bw,adj_ne wr⟩,we⟩,wf⟩
    have k2 := sites_drop (G:=G) (p:=fun v => (((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) (a:=w') ⟨⟨⟨⟨bw',adj_ne wr'⟩,we'⟩,wf'⟩,ne.symm⟩
    have k3 := sites_drop (G:=G) (p:=fun v => ((((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) ∧ v ≠ w') (a:=v)
      ⟨⟨⟨⟨⟨hv,fun q => no (.inl q)⟩,fun q => no (.inr (.inl q))⟩,fun q => no (.inr (.inr (.inl q)))⟩,fun q => no (.inr (.inr (.inr (.inl q))))⟩,
        fun q => no (.inr (.inr (.inr (.inr q))))⟩
    omega
  -- the component of `x`
  let O : V → Prop := fun v => B v % 2 = 1
  let K : V → Prop := fun v => B v % 2 = 1 ∧ (v = x ∨ Way G O v x)
  have door : ∀ {g h y : V}, B g % 2 = 0 → g ≠ r → G.adj g h → G.adj h r → B h % 2 = 0 → h ≠ e → h ≠ f → 4 ≤ restWeight G A B g x →
      K y → G.adj y h → False := fun {g h y} bg gr gh hr bh he hf four ky yh => by
    have np : ¬ 2 ≤ B y := fun p => (C.only y h p yh bh).elim he hf
    have oy := ky.1
    have xy : x ≠ y := fun q => np (q ▸ px)
    have way := ky.2.resolve_left xy.symm
    obtain ⟨F,hF⟩ : ∃ F : V → Prop, ∀ t, F t ↔ 2 ≤ B t ∧ G.adj t g ∧ t ≠ x := ⟨_,fun _ => Iff.rfl⟩
    have same : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t g ∧ t ≠ x then A t + B t / 2 else 0) =
        total G.verts (fun t => if F t then A t + B t / 2 else 0) := total_congr fun t _ => by
      by_cases h : F t
      · rw [if_pos h,if_pos ((hF t).1 h)]
      · rw [if_neg h,if_neg fun q => h ((hF t).2 q)]
    unfold restWeight at four
    rw [same] at four
    exact unit_to_door bad br (F:=F) gr gh hr bg yh (solid y (by omega)) oy xy px
      (fun q => by rw [q] at ox; omega) way
      (fun t h' => by
        obtain ⟨a,b,c⟩ := (hF t).1 h'
        exact ⟨a,b,fun q => L.off t a (q ▸ hr),c,fun q => np (q ▸ a)⟩) four
  let k : V → Nat := fun v => if v = r then 0 else if v = e ∨ v = f then 2 else if v = w ∨ v = w' then 4 else if K v then 1 else
    if Way G O r v then 0 else 3
  have odd_ne : ∀ {v}, B v % 2 = 1 → ¬ v = r ∧ ¬ (v = e ∨ v = f) ∧ ¬ (v = w ∨ v = w') := fun {v} o =>
    ⟨fun q => by rw [q,br] at o; omega,fun q => q.elim (fun q => by rw [q] at o; omega) fun q => by rw [q] at o; omega,
      fun q => q.elim (fun q => by rw [q] at o; omega) fun q => by rw [q] at o; omega⟩
  have k1 : ∀ {v}, k v = 1 → K v := fun {v} h => by
    apply Classical.byContradiction; intro no
    simp only [k,if_neg no] at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega
  have kK : ∀ {v}, K v → k v = 1 := fun {v} h => by
    obtain ⟨a,b,c⟩ := odd_ne h.1
    simp only [k,if_neg a,if_neg b,if_neg c,if_pos h]
  have kC : ∀ {v}, v = e ∨ v = f → k v = 2 := fun {v} h => by
    have a : v ≠ r := h.elim (fun q => q ▸ C.er) fun q => q ▸ C.fr
    simp only [k,if_neg a,if_pos h]
  have k0 : ∀ {v}, k v = 0 → v = r ∨ (B v % 2 = 1 ∧ Way G O r v) := fun {v} h => by
    by_cases a : v = r
    · exact .inl a
    · refine .inr ?_
      by_cases b : v = e ∨ v = f
      · rw [kC b] at h; omega
      · by_cases c : v = w ∨ v = w'
        · simp only [k,if_neg a,if_neg b,if_pos c] at h; omega
        · have o : B v % 2 = 1 := Classical.byContradiction fun q => by
            rcases evens v (by omega) with q | q | q | q | q
            · exact a q
            · exact b (.inl q)
            · exact b (.inr q)
            · exact c (.inl q)
            · exact c (.inr q)
          refine ⟨o,Classical.byContradiction fun q => ?_⟩
          simp only [k,if_neg a,if_neg b,if_neg c,if_neg q] at h
          split at h <;> omega
  have k3 : ∀ {v}, k v = 3 → ¬ Way G O r v ∧ ¬ (v = e ∨ v = f) := fun {v} h => ⟨fun q => by
    simp only [k,if_pos q] at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega,fun q => by rw [kC q] at h; omega⟩
  have k2 : ∀ {v}, k v = 2 → v = e ∨ v = f := fun {v} h => by
    apply Classical.byContradiction; intro no
    simp only [k,if_neg no] at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega
  have cap : ∀ v, k v ≤ 4 := fun v => by
    simp only [k]; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  have xK : K x := ⟨ox,.inl rfl⟩
  have up : HasRootedUpper G r 1 G.order := L.price ▸ L.s.up
  have ev := evenCount_add_oddCount G B
  have five := L.five
  have six := L.six
  have gates := six_gates up (B:=B) (by omega) k (if_pos rfl) (kK xK) (fun u v uv h => by
    have ku := k1 h
    have out : ∀ {z}, G.adj u z → Way G O z x := fun {z} a => ku.2.elim (fun q => .edge (q ▸ a)) fun q => q.snoc ku.1 a
    by_cases o : B v % 2 = 1
    · exact .inl (kK ⟨o,.inr (out uv)⟩)
    · rcases evens v (by omega) with q | q | q | q | q
      · exact (nr px (q ▸ out uv)).elim
      · exact .inr (kC (.inl q))
      · exact .inr (kC (.inr q))
      · exact (door ee C.er ew wr bw we wf re ku (q ▸ uv)).elim
      · exact (door ef C.fr fw wr' bw' we' wf' rf ku (q ▸ uv)).elim) (fun u v uv h => by
    have n0 : k v ≠ 0 := fun z => by
      rcases k0 z with q | ⟨o,way⟩
      · rcases h with h | h
        · rcases k2 h with q' | q'
          · exact er (q' ▸ q ▸ uv)
          · exact fr (q' ▸ q ▸ uv)
        · exact (k3 h).1 (.edge (q ▸ uv))
      · rcases h with h | h
        · rcases k2 h with q' | q'
          · exact ne' (q' ▸ uv) o way
          · exact nf' (q' ▸ uv) o way
        · exact (k3 h).1 (.step uv o way)
    have := cap v
    omega) cap
  -- at most four gates
  have t5 : sites G (fun v => B v % 2 = 0) = 5 := (sites_evens (G:=G) B).trans L.five
  have t4 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by rw [br])
  have le : sites G (fun v => k v = 2 ∨ k v = 4) ≤ sites G (fun v => B v % 2 = 0 ∧ v ≠ r) := sites_mono fun v h => by
    have vr : v ≠ r := fun q => by
      have z : k v = 0 := if_pos q
      omega
    refine ⟨Classical.byContradiction fun o => ?_,vr⟩
    have o' : B v % 2 = 1 := by omega
    obtain ⟨a,b,c⟩ := odd_ne o'
    simp only [k,if_neg a,if_neg b,if_neg c] at h
    rcases h with h | h <;> (split at h <;> (try split at h) <;> omega)
  omega
open Classical in
/-- **Two centres of weight four do not share a door.** `T` and `F` are disjoint sets of pairs next to `e` and to `f`. -/
theorem shared_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {e f w : V} (ef : e ≠ f) (fr : f ≠ r)
    (ew : G.adj e w) (fw : G.adj f w) (wr : G.adj w r) {T F : V → Prop}
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ w ∧ t ≠ f ∧ ¬ F t) (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ w ∧ t ≠ e)
    (four : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (four' : 4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + B t / 2 else 0)) : False := by
  have c := cross_loss bad ew (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four
  have law := load_law c (by simp [br]) fr fw wr
  have nf : ¬ (f = e ∨ T f) := fun h => h.elim (fun q => ef q.symm) fun h => (hT f h).2.2.2.1 rfl
  have fw' : f ≠ w := adj_ne fw
  have one : ∀ a : Nat, min 1 (a + 1) = 1 := fun a => by omega
  simp only [if_true,one,if_neg nf,if_neg fw',Nat.add_zero] at law
  have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G
      (fun v => (if v = e ∨ T v then 0 else A v) + if v = w then 1 else 0) (fun v => if v = e ∨ T v then 0 else B v) f w :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have y := hF t h
        have nt : ¬ (t = e ∨ T t) := fun q => q.elim y.2.2.2 fun q => (hT t q).2.2.2.2 h
        simp only [if_pos h,if_neg nt,if_neg y.2.2.1]
        rw [if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ w from ⟨y.1,y.2.1,y.2.2.1⟩)]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  omega
end Seven
#print axioms Seven.no_root
#print axioms Seven.centre_root
#print axioms Seven.near_shut
#print axioms Seven.shared_door
