import SevenGap

/-! # Gathering pairs on one site

`gather`: in any graph let `x` be the only site of a board that can start a flow after two pebbles
move from `g` to `x`. If sites with an odd number of pebbles join `g` to `x`, the move cannot turn a
loss into a win. The pebble that walks from `g` replaces an arrival that came from `x`, and the
replaced chain gives `x` its two pebbles back. No distance, price or connectivity hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x g : V} {D : Board V} {m : Arcs V}

/-- Every flow wins: cycles can be removed. -/
theorem win_of_flow {C : Board V} (f : Flow G r C m) : Solves G C r := by
  have all : ∀ (k : Nat) (m : Arcs V), size G m = k → Flow G r C m → Solves G C r := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m e f
      by_cases s : Sourced G m
      · exact flow_solves f s
      obtain ⟨m',f',lt⟩ := f.shrink s
      exact ih _ (e ▸ lt) m' rfl f'
  exact all _ m rfl f

/-- Two pebbles moved from `g` to `x`. -/
def shift (D : Board V) (g x : V) : Board V :=
  fun v => if v = x then D x + 2 else if v = g then D g - 2 else D v

theorem shift_x : shift D g x x = D x + 2 := if_pos rfl
theorem shift_g (ne : g ≠ x) : shift D g x g = D g - 2 := by unfold shift; rw [if_neg ne,if_pos rfl]
theorem shift_o {v : V} (a : v ≠ x) (b : v ≠ g) : shift D g x v = D v := by
  unfold shift; rw [if_neg a,if_neg b]

/-- Removing a lane of a flow. -/
theorem minus_row {l : Arcs V} (stop : ∀ b, m r b = 0) : ∀ b, minus m l r b = 0 := by
  intro b; unfold minus; rw [stop b]; omega

/-- **Exchange with a common source.** A flow of the moved board uses `g`, or the walk from `g` meets
    the flow first at a site that the flow reaches from `x`, or the walk reaches `x` freely. Then the
    unmoved board wins. -/
theorem swap_win (f : Flow G r (shift D g x) m) (src : Sourced G m) (r0 : D r = 0) (xr : x ≠ r)
    (gr : g ≠ r) (gx : g ≠ x) (odd : D x % 2 = 1) (pair : 2 ≤ D g)
    (h : PathTo m x g ∨ (outOf G m g = 0 ∧
      ((into G m x = 0 ∧ Way G (fun c => D c % 2 = 1 ∧ ¬ 0 < outOf G m c) x g) ∨
        ∃ y, 0 < outOf G m y ∧ (y = x ∧ into G m x = 0 ∨ PathTo m x y) ∧
          Way G (fun c => D c % 2 = 1 ∧ ¬ 0 < outOf G m c) y g))) : Solves G D r := by
  have hit := f.hit
  rw [shift_o (Ne.symm xr) (Ne.symm gr),r0] at hit
  have base : ∀ m' : Arcs V, (∀ a b, 0 < m' a b → G.adj a b) → (∀ b, m' r b = 0) →
      1 ≤ into G m' r → (∀ v, v ≠ r → 2 * outOf G m' v ≤ D v + into G m' v) → Solves G D r := by
    intro m' a b c d; exact win_of_flow ⟨a,b,by omega,d⟩
  rcases h with p | ⟨g0,h⟩
  · -- the flow uses `g`
    obtain ⟨l,L,le⟩ := lane_of_path (G:=G) src f.adj p
    have e := L.ends (Ne.symm gx)
    have ls := L.start; have lt := L.stop
    refine base (minus m l) (fun a b q => f.adj a b (by unfold minus at q; omega))
      (minus_row f.stop) ?_ (fun v vr => ?_)
    · have i := into_minus (G:=G) le r
      have o := out_minus (G:=G) le r
      have b := L.bal r
      rw [if_neg (Ne.symm gr),if_neg (Ne.symm xr)] at b
      have : outOf G m r = 0 := no_out f.stop
      omega
    · have i := into_minus (G:=G) le v
      have o := out_minus (G:=G) le v
      have b := L.bal v
      have q := f.bal v vr
      by_cases vx : v = x
      · subst vx; rw [shift_x] at q; omega
      by_cases vg : v = g
      · subst vg; rw [shift_g gx] at q; omega
      rw [shift_o vx vg] at q; rw [if_neg vg,if_neg vx] at b; omega
  have noS : ∀ v, ¬ (D v % 2 = 1 ∧ ¬ 0 < outOf G m v) ∨ (D v % 2 = 1 ∧ outOf G m v = 0) := by
    intro v; by_cases q : D v % 2 = 1 ∧ ¬ 0 < outOf G m v
    · exact Or.inr ⟨q.1,by omega⟩
    · exact Or.inl q
  -- the walk ends at `x`, whose flow has no arrival
  have fin : ∀ (w : Way G (fun c => D c % 2 = 1 ∧ ¬ 0 < outOf G m c) x g), into G m x = 0 →
      Solves G D r := by
    intro w ix
    obtain ⟨l,L⟩ := w.lane gx
    have e := L.ends gx
    have ls := L.start; have lt := L.stop
    refine base (addArcs m l) (add_adj f.adj L.adj) (fun b => ?_) ?_ (fun v vr => ?_)
    · have := L.stop_row (r:=r) (Ne.symm gr) (fun q => by rw [r0] at q; omega) b
      unfold addArcs; rw [f.stop b,this]
    · rw [into_addArcs]; omega
    · rw [outOf_addArcs,into_addArcs]
      have q := f.bal v vr
      have b := L.bal v
      by_cases vx : v = x
      · subst vx; rw [shift_x] at q; omega
      by_cases vg : v = g
      · subst vg; rw [shift_g gx] at q; omega
      rw [shift_o vx vg] at q; rw [if_neg vg,if_neg vx] at b
      have one := L.one v
      rcases noS v with s | s
      · have := L.off vg vx s; omega
      · omega
  rcases h with ⟨ix,w⟩ | ⟨y,uy,py,w⟩
  · exact fin w ix
  rcases py with ⟨yx,ix⟩ | py
  · subst yx; exact fin w ix
  -- the walk meets the flow at `y`, reached from `x`
  have yx : y ≠ x := fun e => PathTo.irrefl src (by rw [e] at py; exact py)
  have yg : g ≠ y := fun e => by rw [← e] at uy; omega
  have yr : y ≠ r := fun e => by have : outOf G m r = 0 := no_out f.stop; rw [e] at uy; omega
  obtain ⟨l,L,le⟩ := lane_of_path (G:=G) src f.adj py
  obtain ⟨k,K⟩ := w.lane yg
  have e := L.ends (Ne.symm yx)
  have ls := L.start; have lt := L.stop
  have e' := K.ends yg
  have ks := K.start; have kt := K.stop
  have ux : 0 < outOf G m x := py.out_pos
  refine base (addArcs (minus m l) k)
    (add_adj (fun a b q => f.adj a b (by unfold minus at q; omega)) K.adj) (fun b => ?_) ?_
    (fun v vr => ?_)
  · have := K.stop_row (r:=r) (Ne.symm gr) (fun q => by rw [r0] at q; omega) b
    have := minus_row (l:=l) f.stop b
    unfold addArcs; omega
  · rw [into_addArcs]
    have i := into_minus (G:=G) le r
    have o := out_minus (G:=G) le r
    have b := L.bal r
    rw [if_neg (Ne.symm yr),if_neg (Ne.symm xr)] at b
    have : outOf G m r = 0 := no_out f.stop
    omega
  · rw [outOf_addArcs,into_addArcs]
    have i := into_minus (G:=G) le v
    have o := out_minus (G:=G) le v
    have b := L.bal v
    have b' := K.bal v
    have q := f.bal v vr
    by_cases vx : v = x
    · subst vx; rw [shift_x] at q
      have := K.off (Ne.symm gx) (Ne.symm yx) (fun s => s.2 ux)
      omega
    by_cases vg : v = g
    · subst vg; rw [shift_g gx] at q; rw [if_neg yg,if_neg vx] at b; omega
    rw [shift_o vx vg] at q; rw [if_neg vx] at b; rw [if_neg vg] at b'
    by_cases vy : v = y
    · subst vy; omega
    rw [if_neg vy] at b b'
    have one := K.one v
    rcases noS v with s | s
    · have := K.off vg vy s; omega
    · omega

/-- **Gathering.** If only `x` holds two or more pebbles after the move, `x` is odd and odd sites join
    `g` to `x`, then the move cannot turn a loss into a win. -/
theorem gather (r0 : D r = 0) (xr : x ≠ r) (gr : g ≠ r) (gx : g ≠ x) (odd : D x % 2 = 1)
    (pair : 2 ≤ D g) (top : D g ≤ 3) (low : ∀ v, v ≠ x → v ≠ g → D v ≤ 1)
    (way : Way G (fun c => D c % 2 = 1) x g) (win : Solves G (shift D g x) r) : Solves G D r := by
  obtain ⟨m,f,src⟩ := sourced_flow win
  have sole : ∀ v, 0 < into G m v → PathTo m x v := by
    intro v h
    obtain ⟨u,p,u0⟩ := source_of_into (G:=G) src h
    have : u = x := by
      apply Classical.byContradiction; intro ne
      have o : 0 < outOf G m u := p.out_pos
      have ur : u ≠ r := fun e => by have : outOf G m r = 0 := no_out f.stop; rw [e] at o; omega
      have b := f.bal u ur
      by_cases ug : u = g
      · rw [ug,shift_g gx] at b; rw [ug] at o u0; omega
      · rw [shift_o ne ug] at b; have := low u ne ug; omega
    rwa [this] at p
  have ix : into G m x = 0 := Nat.eq_zero_of_not_pos fun h => PathTo.irrefl src (sole x h)
  have used : ∀ v, v ≠ x → 0 < outOf G m v → PathTo m x v := by
    intro v vx o
    have vr : v ≠ r := fun e => by have : outOf G m r = 0 := no_out f.stop; rw [e] at o; omega
    refine sole v ?_
    have b := f.bal v vr
    by_cases vg : v = g
    · rw [vg,shift_g gx] at b; rw [vg] at o ⊢; omega
    · rw [shift_o vx vg] at b; have := low v vx vg; omega
  refine swap_win f src r0 xr gr gx odd pair ?_
  by_cases g0 : 0 < outOf G m g
  · exact Or.inl (used g gx g0)
  refine Or.inr ⟨by omega,?_⟩
  rcases way.meet (P := fun c => 0 < outOf G m c) with w | ⟨y,uy,w⟩
  · exact Or.inl ⟨ix,w⟩
  · refine Or.inr ⟨y,uy,?_,w⟩
    by_cases yx : y = x
    · exact Or.inl ⟨yx,ix⟩
    · exact Or.inr (used y yx uy)
end Seven
