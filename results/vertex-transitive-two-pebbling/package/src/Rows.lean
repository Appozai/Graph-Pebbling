import Hop
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Hop
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w q a b i j l : V} {B : Board V} {F : TokenFrame G r} {n : Nat}

/-- A site next to `y` where two arrivals finish the hot row `y`, and an occupied site from which the pile `z` reaches it. -/
def Link (F : TokenFrame G r) (B : Board V) (y z q : V) : Prop :=
  G.adj q y ∧ (Lost F B y q ∨ Leak F B q) ∧ ∃ u, G.adj z u ∧ G.adj u q ∧ 1 ≤ B u
def Four (F : TokenFrame G r) (B : Board V) (y : V) : Prop := ∃ l, Lost F B y l ∧ 4 ≤ B l
def Load (F : TokenFrame G r) (B : Board V) (y a q : V) : Prop := ∃ z, Lost F B a z ∧ 4 ≤ B z ∧ Link F B y z q

theorem lost_edge (t : Lost F B y l) : G.adj l y := t.1.edge
theorem not_next (h : AtGate.Expensive G r B) (p : Packed G B) (a : Hot F B y) (d : Donor F B y j z)
    (t : Lost F B y l) : ¬ G.adj z l :=
  fun e => AtGate.separated h p d a (.inr ⟨l, e, t.1.edge, t.2.1⟩)

/-- The link of a donor to a hot row. -/
theorem link (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (a : Hot F B y) (d : Donor F B y j z) : ∃ q, Link F B y z q := by
  obtain ⟨_, _, _, l, t, only⟩ := AtGate.shape h p diam sc a
  obtain ⟨q, qy, e, u, zu, uq, bu⟩ := AtGate.cover h p diam a only d (not_next h p a d t) (.inl rfl)
  refine ⟨q, qy, ?_, u, zu, uq, bu⟩
  rcases e with e | e
  · right
    have uy : u ≠ y := fun i => AtGate.separated h p d a (.inl (i ▸ zu))
    have ru : 1 ≤ rem F B y u := still a bu uy fun s => not_next h p a d s zu
    have rz : 3 ≤ rem F B y z := by rw [intact a.1 d.feed d.other]; exact d.large
    have qr : q ≠ r := fun i => a.1.2.1 (G.symm (i ▸ qy))
    have ng : ¬ G.adj q r := fun gr => by
      obtain ⟨m, s⟩ := AtGate.shot_win h p a
      have two : Delivers G (shot F B y) y 2 := by
        obtain ⟨E, t, k⟩ := s
        exact ⟨E, t, by omega⟩
      have le : leBoard (addBoard (shot F B y) (TenCross.toll z u)) B := by
        intro v
        have s := shot_le F B y v
        have zu' := diff zu
        by_cases i : v = z
        · subst i; unfold rem at rz; simp [TenCross.toll, addBoard, single, zu']; omega
        by_cases i2 : v = u
        · subst i2; unfold rem at ru; simp [TenCross.toll, addBoard, single, i]; omega
        simp [TenCross.toll, addBoard, single, i, i2]; exact s
      have k := h _ le (near_two gr (delivers_plus (i := 1) (j := 1) (move_one (k := 1) (G.symm qy) two) (relay zu uq)))
      rw [mass_add, TenCross.toll, mass_add, mass_single, mass_single] at k; omega
    by_cases o : Outer G r q
    · exact ⟨e, .inl o⟩
    have m : Mid G r q := Classical.byContradiction fun m => ng (near_of qr o m)
    refine ⟨e, .inr ⟨m, ?_⟩⟩
    apply Nat.le_of_not_lt; intro big
    obtain ⟨W, lw, mw, sw, dw⟩ := F.gather B m (k := 2) (by rw [F.rest_mid B m]; omega)
    refine AtGate.short_four h p a (W := W) (fun v => ?_) (by omega) (move_one (k := 1) qy dw)
    by_cases n0 : W v = 0
    · omega
    rcases sw v n0 with i | ⟨o, i⟩
    · subst i; have := lw v; omega
    · rw [intact (z := q) a.1 ⟨o, i⟩ (diff qy)]; exact lw v
  · left; exact e ▸ t

theorem hub_out (h : AtGate.Expensive G r B) (p : Packed G B) (a : Hot F B y) (d : Donor F B y j z)
    (k : Lost F B y q ∨ Leak F B q) : ¬ G.adj z q := fun e => by
  rcases k with k | k
  · exact not_next h p a d k e
  · have := p z d.large q e
    have := k.1; omega

theorem donor_of (hot : Hot F B a) (n : a ≠ y) (t : Lost F B a z) (four : 4 ≤ B z) : Donor F B y a z :=
  ⟨hot, n, t.1, by omega⟩

/-- A hot row without a four-pile: every donor sits next to a neighbour of its lost feeder. -/
theorem thin (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (a : Hot F B y) (no : ¬ Four F B y) (t : Lost F B y l) :
    ∃ x, Feed F y x ∧ 3 ≤ B x ∧ B x % 2 = 1 ∧ G.adj l x ∧ ∀ j z, Donor F B y j z → ∃ u, G.adj z u ∧ G.adj u l ∧ 1 ≤ B u := by
  obtain ⟨_, _, _, l0, t0, only⟩ := AtGate.shape h p diam sc a
  have e := only l t; subst e
  obtain ⟨x, f, bx⟩ := (AtGate.info h p a).2.2.1
  have small : ¬ 4 ≤ B l := fun k => no ⟨l, t, k⟩
  have odd : B x % 2 = 1 := by
    have : ¬ B x % 2 = 0 := fun k => by
      have i := only x ⟨f, by omega, k⟩
      subst i; omega
    omega
  have all : ∀ j z, Donor F B y j z → G.adj l x ∧ ∃ u, G.adj z u ∧ G.adj u l ∧ 1 ≤ B u := fun j z d => by
    obtain ⟨q, qx, e, u, zu, uq, bu⟩ := AtGate.cover h p diam a only d (not_next h p a d t)
      (.inr ⟨f.edge, by rw [spent a.1 f, odd]; decide⟩)
    have : q = l := e.resolve_left fun k => by have := p x bx q (G.symm qx); omega
    subst this
    exact ⟨qx, u, zu, uq, bu⟩
  obtain ⟨j, z, d⟩ := more_donors h p diam sc y F
  exact ⟨x, f, bx, odd, (all j z d).1, fun j z d => (all j z d).2⟩

/-- At most one hot row lacks a four-pile. -/
theorem one_thin (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (three : 3 ≤ sites G (Hot F B)) (hi : Hot F B i) (hj : Hot F B j)
    (ni : ¬ Four F B i) (nj : ¬ Four F B j) : i = j := by
  apply Classical.byContradiction; intro ne
  obtain ⟨_, _, _, li, ti, only⟩ := AtGate.shape h p diam sc hi
  obtain ⟨_, _, _, lj, tj, _⟩ := AtGate.shape h p diam sc hj
  obtain ⟨x, fx, bx, odd, _, alli⟩ := thin h p diam sc hi ni ti
  obtain ⟨_, _, _, _, _, allj⟩ := thin h p diam sc hj nj tj
  obtain ⟨u, xu, ul, bu⟩ := allj i x ⟨hi, ne, fx, bx⟩
  have ne' : j ≠ i := fun e => ne e.symm
  have rl : 2 ≤ rem F B i lj := by rw [intact hi.1 tj.1 ne']; have := tj.2; omega
  have rx : rem F B i x = 1 := by rw [spent hi.1 fx, odd]
  have ui : u ≠ i := fun e => first (AtGate.wall h p hi) (by decide) rl (G.symm (e ▸ ul))
  have xl : x ≠ lj := fun e => ne (fx.2.symm.trans (by rw [e]; exact tj.1.2))
  have xu' := diff xu
  have ul' := diff ul
  by_cases e : u = li
  · subst e
    obtain ⟨k, hk, kj⟩ := some_of (Nat.le_trans (by omega : 1 ≤ sites G (Hot F B) - 2)
      (by have := less_one (G := G) (Hot F B) i; have := less_one (G := G) (fun v => Hot F B v ∧ v ≠ i) j; omega) :
      1 ≤ sites G (fun v => (Hot F B v ∧ v ≠ i) ∧ v ≠ j))
    obtain ⟨s, fs, bs⟩ := (AtGate.info h p hk.1).2.2.1
    have di : Donor F B i k s := ⟨hk.1, hk.2, fs, bs⟩
    have dj : Donor F B j k s := ⟨hk.1, kj, fs, bs⟩
    obtain ⟨w, sw, wu, bw⟩ := alli k s di
    have rs : 3 ≤ rem F B i s := by rw [intact hi.1 fs hk.2]; exact bs
    have wi : w ≠ i := fun e => AtGate.separated h p di hi (.inl (e ▸ sw))
    have rw' : 1 ≤ rem F B i w := still hi bw wi fun t => not_next h p hi di t sw
    have wl : w ≠ lj := fun e => not_next h p hj dj tj (e ▸ sw)
    have sl : s ≠ lj := fun e => kj (fs.2.symm.trans (by rw [e]; exact tj.1.2))
    have sw' := diff sw
    refine AtGate.short_four h p hi (W := addBoard (single lj 2) (TenCross.toll s w)) (fun v => ?_)
      (by rw [mass_add, TenCross.toll, mass_add]; simp only [mass_single]; decide)
      (move_one (k := 1) ti.1.edge (delivers_plus (i := 1) (j := 1) (move_one (k := 1) (G.symm ul) (lone lj 2)) (relay sw wu)))
    by_cases i1 : v = lj
    · subst i1; simp [TenCross.toll, addBoard, single, Ne.symm sl, Ne.symm wl]; exact rl
    by_cases i2 : v = s
    · subst i2; simp [TenCross.toll, addBoard, single, i1, sw']; omega
    by_cases i3 : v = w
    · subst i3; simp [TenCross.toll, addBoard, single, i1, i2]; exact rw'
    simp [TenCross.toll, addBoard, single, i1, i2, i3]
  · have ru : 1 ≤ rem F B i u := still hi bu ui fun t => e (only u t)
    refine AtGate.short_four h p hi (W := addBoard (TenCross.toll lj u) (single x 1)) (fun v => ?_)
      (by rw [mass_add, TenCross.toll, mass_add]; simp only [mass_single]; decide)
      (move_one (k := 1) fx.edge (delivers_plus (i := 1) (j := 1) (relay (G.symm ul) (G.symm xu)) (lone x 1)))
    by_cases i1 : v = lj
    · subst i1; simp [TenCross.toll, addBoard, single, Ne.symm xl, Ne.symm ul']; exact rl
    by_cases i2 : v = u
    · subst i2; simp [TenCross.toll, addBoard, single, i1, Ne.symm xu']; exact ru
    by_cases i3 : v = x
    · subst i3; simp [TenCross.toll, addBoard, single, i1, i2, rx]
    simp [TenCross.toll, addBoard, single, i1, i2, i3]
end Hop
