import Rows
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Hop
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w q a b i j l : V} {B : Board V} {F : TokenFrame G r} {n k : Nat}

theorem two_of {P : V → Prop} (h : 2 ≤ sites G P) : ∃ a b, P a ∧ P b ∧ a ≠ b := by
  obtain ⟨a, pa⟩ := some_of (Nat.le_trans (by decide) h)
  obtain ⟨b, pb, ne⟩ := some_of (G := G) (P := fun v => P v ∧ v ≠ a) (by have := less_one (G := G) P a; omega)
  exact ⟨a, b, pa, pb, Ne.symm ne⟩

theorem gap (R : V → Prop) (y : V) : sites G R ≤ sites G (fun v => R v ∧ v ≠ y) + 1 := less_one R y

theorem load_of (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (hy : Hot F B y) (ha : Hot F B a) (ne : a ≠ y) (f : Four F B a) :
    ∃ q, Load F B y a q := by
  obtain ⟨z, t, four⟩ := f
  obtain ⟨q, k⟩ := link h p diam sc hy (donor_of ha ne t four)
  exact ⟨q, z, t, four, k⟩

/-- A row without a four-pile is loaded through its lost feeder by all others. -/
theorem thin_load (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (hy : Hot F B y) (no : ¬ Four F B y) :
    ∃ l, Lost F B y l ∧ ∀ a, Hot F B a → a ≠ y → Four F B a → Load F B y a l := by
  obtain ⟨_, _, _, l, t, _⟩ := AtGate.shape h p diam sc hy
  obtain ⟨_, _, _, _, _, all⟩ := thin h p diam sc hy no t
  exact ⟨l, t, fun a ha ne ⟨z, tz, four⟩ => ⟨z, tz, four, t.1.edge, .inl t, all a z (donor_of ha ne tz four)⟩⟩

/-- Two rows next to one leak load each other through it. -/
theorem leak_load (h : AtGate.Expensive G r B) (p : Packed G B) (ha : Hot F B a) (f : Four F B a)
    (t : Leak F B q) (qy : G.adj q y) (qa : G.adj q a) : Load F B y a q := by
  obtain ⟨z, tz, four⟩ := f
  exact ⟨z, tz, four, qy, .inr t, a, tz.1.edge, G.symm qa, (AtGate.info h p ha).1⟩

theorem four_all (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (three : 3 ≤ sites G (Hot F B)) (hy : Hot F B y) (no : ¬ Four F B y)
    (ha : Hot F B a) (ne : a ≠ y) : Four F B a :=
  Classical.byContradiction fun k => ne (one_thin h p diam sc three ha hy k no)

/-- **Pigeonhole.** More hot rows than leaks, by two, give a row and two others loading it at one site. -/
theorem triple (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (R : V → Prop) (sub : ∀ v, R v → Hot F B v)
    (size : sites G (Leak F B) + 2 ≤ sites G R) (three : 3 ≤ sites G R) :
    ∃ y a b q, (R y ∧ R a ∧ R b) ∧ (a ≠ y ∧ b ≠ y ∧ a ≠ b) ∧ Load F B y a q ∧ Load F B y b q := by
  have hot3 : 3 ≤ sites G (Hot F B) := Nat.le_trans three (sites_mono sub)
  by_cases t : ∃ y, R y ∧ ¬ Four F B y
  · obtain ⟨y, ry, no⟩ := t
    obtain ⟨l, _, all⟩ := thin_load h p diam sc (sub y ry) no
    obtain ⟨a, b, ⟨ra, ay⟩, ⟨rb, yb⟩, ab⟩ := two_of (G := G) (P := fun v => R v ∧ v ≠ y) (by have := gap (G := G) R y; omega)
    exact ⟨y, a, b, l, ⟨ry, ra, rb⟩, ⟨ay, yb, ab⟩,
      all a (sub a ra) ay (four_all h p diam sc hot3 (sub y ry) no (sub a ra) ay),
      all b (sub b rb) yb (four_all h p diam sc hot3 (sub y ry) no (sub b rb) yb)⟩
  have four : ∀ y, R y → Four F B y := fun y ry => Classical.byContradiction fun no => t ⟨y, ry, no⟩
  by_cases s : ∃ y, R y ∧ sites G (fun q => Leak F B q ∧ G.adj q y) + 3 ≤ sites G R
  · obtain ⟨y, ry, few⟩ := s
    apply Classical.byContradiction; intro none
    obtain ⟨_, _, _, l, _, only⟩ := AtGate.shape h p diam sc (sub y ry)
    have inj : sites G (fun v => R v ∧ v ≠ y) ≤ sites G (fun q => q = l ∨ (Leak F B q ∧ G.adj q y)) := by
      apply inject_sites (fun a q => Load F B y a q)
      · rintro a ⟨ra, ay⟩
        obtain ⟨q, k⟩ := load_of h p diam sc (sub y ry) (sub a ra) ay (four a ra)
        refine ⟨q, ?_, k⟩
        obtain ⟨_, _, _, qy, e, _⟩ := k
        exact e.elim (fun e => .inl (only q e)) fun e => .inr ⟨e, qy⟩
      · rintro a b q ⟨ra, ay⟩ ⟨rb, yb⟩ ka kb
        exact Classical.byContradiction fun ab => none ⟨y, a, b, q, ⟨ry, ra, rb⟩, ⟨ay, yb, ab⟩, ka, kb⟩
    have := sites_or (G := G) (fun q => q = l) (fun q => Leak F B q ∧ G.adj q y)
    rw [sites_eq] at this
    have := gap (G := G) R y
    omega
  have many : ∀ y, R y → sites G R ≤ sites G (fun q => Leak F B q ∧ G.adj q y) + 2 := fun y ry =>
    Nat.le_of_not_lt fun k => s ⟨y, ry, by omega⟩
  obtain ⟨y, ry⟩ := some_of (Nat.le_trans (by decide) three)
  obtain ⟨q, tq, _⟩ := some_of (G := G) (P := fun q => Leak F B q ∧ G.adj q y) (by have := many y ry; omega)
  have near : ∀ y, R y → G.adj q y := fun y ry => Classical.byContradiction fun no => by
    have a := many y ry
    have b := drop (G := G) (P := Leak F B) tq
    have c : sites G (fun q => Leak F B q ∧ G.adj q y) ≤ sites G (fun v => Leak F B v ∧ v ≠ q) :=
      sites_mono fun v k => ⟨k.1, fun e => no (e ▸ k.2)⟩
    omega
  obtain ⟨a, b, ⟨ra, ay⟩, ⟨rb, yb⟩, ab⟩ := two_of (G := G) (P := fun v => R v ∧ v ≠ y) (by have := gap (G := G) R y; omega)
  exact ⟨y, a, b, q, ⟨ry, ra, rb⟩, ⟨ay, yb, ab⟩, leak_load h p (sub a ra) (four a ra) tq (near y ry) (near a ra),
    leak_load h p (sub b rb) (four b rb) tq (near y ry) (near b rb)⟩

/-- Two loads finish the row. -/
theorem close_row (h : AtGate.Expensive G r B) (p : Packed G B) (hy : Hot F B y) (qy : G.adj q y) :
    Solves G (addBoard (shot F B y) (single q 2)) r := by
  obtain ⟨b, yb, br⟩ := hy.1.2.2
  exact near_two br (move_one (k := 2) yb (delivers_plus (i := 3) (j := 1) (AtGate.shot_win h p hy).2 (move_one (k := 1) qy (lone q 2))))

theorem shot_off (ny : v ≠ y) (nf : ¬ Feed F y v) : shot F B y v = 0 := by simp [shot, ny, nf]
theorem other_row (t : Feed F a z) (ne : a ≠ y) : ¬ Feed F y z := fun f => ne (t.2.symm.trans f.2)

/-- The board after two loads. -/
theorem loaded (h : AtGate.Expensive G r B) (p : Packed G B) (hy : Hot F B y) (ha : Hot F B a) (hb : Hot F B b)
    (ay : a ≠ y) (yb : b ≠ y) (ab : a ≠ b) (ka : Load F B y a q) (kb : Load F B y b q) :
    ∃ s t C, (Lost F B a s ∧ 4 ≤ B s) ∧ (Lost F B b t ∧ 4 ≤ B t) ∧ CoversDist G B C ∧
      ∀ v, v ≠ s → v ≠ t → B v + (if v = q then 2 else 0) ≤ C v := by
  obtain ⟨s, ls, fs, _, eq, u, su, uq, bu⟩ := ka
  obtain ⟨t, lt, ft, _, _, w, tw, wq, bw⟩ := kb
  have ds := donor_of (y := y) ha ay ls fs
  have dt := donor_of (y := y) hb yb lt ft
  have off : ∀ {c m}, Donor F B y c m → 4 ≤ B m → m ≠ q := fun {c m} d f e => by
    subst e
    rcases eq with e | e
    · exact d.other (d.feed.2.symm.trans e.1.2)
    · have := e.1; omega
  obtain ⟨C, cv, le⟩ := pair_hop (fun e => ab (ls.1.2.symm.trans (by rw [e]; exact lt.1.2))) (off ds fs) (off dt ft) fs ft su uq bu tw wq bw
    (fun e => hub_out h p hy ds eq (e ▸ wq))
  exact ⟨s, t, C, ⟨ls, fs⟩, ⟨lt, ft⟩, cv, le⟩

/-! ### The long route -/

def Pl (F : TokenFrame G r) (B : Board V) (x : V) : Prop := ∃ y, Hot F B y ∧ Feed F y x ∧ 2 ≤ B x
def Bad (F : TokenFrame G r) (B : Board V) (x : V) : Prop := Pl F B x ∨ ∃ p, Pl F B p ∧ G.adj p x

theorem near_board {B' : Board V} (le : ∀ v, 1 ≤ B v → 1 ≤ B' v) : ∀ {n : Nat} {v : V}, Sparse.Near G B r n v → Sparse.Near G B' r n v
  | 0, _, e => e
  | _ + 1, _, .inl e => .inl (near_board le e)
  | _ + 1, _, .inr ⟨b, a, va, e⟩ => .inr ⟨le _ b, a, va, near_board le e⟩

/-- With no more empty sites than the connectivity, some pile has a private occupied route to the root. -/
theorem route (conn : IsKConnected G k) (few : zeroCount G B ≤ k) (zero : B r = 0) (some : ∃ x, Pl F B x) :
    ∃ x u W, Pl F B x ∧ G.adj x u ∧ 1 ≤ B u ∧ ¬ Pl F B u ∧ Solves G W r ∧ W x ≤ 2 ∧ (∀ v, v ≠ x → W v ≤ 1) ∧
      ∀ v, v ≠ x → 1 ≤ W v → v = u ∨ (1 ≤ B v ∧ ¬ Bad F B v) := by
  classical
  obtain ⟨q, hq⟩ := some
  have q2 : 2 ≤ B q := hq.elim fun _ t => t.2.2
  have qr : q ≠ r := fun i => by subst i; omega
  let S : List V := (G.verts.filter fun v => decide (B v = 0)).erase r
  have len : S.length < k := by
    have m : r ∈ G.verts.filter fun v => decide (B v = 0) := List.mem_filter.mpr ⟨G.complete r, decide_eq_true zero⟩
    have e := List.length_erase_of_mem m
    have : zeroCount G B = (G.verts.filter fun v => decide (B v = 0)).length := rfl
    have : 0 < (G.verts.filter fun v => decide (B v = 0)).length := List.length_pos_of_mem m
    change ((G.verts.filter fun v => decide (B v = 0)).erase r).length < k
    omega
  have nd : (G.verts.filter fun v => decide (B v = 0)).Nodup := nodup_filter _ G.nodup
  have rS : r ∉ S := fun h => (nd.mem_erase_iff.mp h).1 rfl
  have qS : q ∉ S := fun h => by
    have := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase h)).2
    omega
  have occ : ∀ v, v ∉ S → v ≠ r → 1 ≤ B v := fun v a b => Nat.pos_of_ne_zero fun z =>
    a (nd.mem_erase_iff.mpr ⟨b, List.mem_filter.mpr ⟨G.complete v, decide_eq_true z⟩⟩)
  obtain ⟨n, near⟩ := Sparse.near_walk occ (conn.2 S len q r qS rS) rfl
  let H : Board V := fun v => if 1 ≤ B v ∧ ¬ Bad F B v then 1 else 0
  have Hpos : ∀ v, 1 ≤ H v → 1 ≤ B v ∧ ¬ Bad F B v := fun v t => by
    apply Classical.byContradiction; intro no
    have : H v = 0 := ite_eq_right no
    omega
  have front : ∀ v, Sparse.Near G H r 0 v ∨ True := fun _ => .inr trivial
  have cut : ∀ n v, Sparse.Near G B r n v → (∃ m, Sparse.Near G H r m v) ∨
      ∃ u w m, 1 ≤ B u ∧ Bad F B u ∧ G.adj u w ∧ Sparse.Near G H r m w := by
    intro n
    induction n with
    | zero => exact fun v e => .inl ⟨0, e⟩
    | succ n ih =>
      intro v e
      rcases e with e | ⟨bv, a, va, e⟩
      · exact ih v e
      rcases ih a e with ⟨m, e⟩ | e
      · by_cases bad : Bad F B v
        · exact .inr ⟨v, a, m, bv, bad, va, e⟩
        · exact .inl ⟨m+1, .inr ⟨by simp only [H]; rw [ite_eq_left ⟨bv, bad⟩]; decide, a, va, e⟩⟩
      · exact .inr e
  have good : ∀ m v, Sparse.Near G H r m v → v ≠ r → 1 ≤ H v := by
    intro m
    induction m with
    | zero => exact fun v e n => (n e).elim
    | succ m ih => exact fun v e n => e.elim (fun e => ih v e n) fun e => e.1
  rcases cut n q near with ⟨m, e⟩ | ⟨u, w, m, bu, bad, uw, e⟩
  · exact ((Hpos q (good m q e qr)).2 (.inl hq)).elim
  have nu : ¬ Pl F B u := fun pu => by
    have wr : w = r := Classical.byContradiction fun n => (Hpos w (good m w e n)).2 (.inr ⟨u, pu, uw⟩)
    obtain ⟨_, _, f, _⟩ := pu
    exact f.1.2.1 (wr ▸ uw)
  obtain ⟨x, px, xu⟩ := bad.resolve_left nu
  have x2 : 2 ≤ B x := px.elim fun _ t => t.2.2
  have xr : x ≠ r := fun i => by subst i; omega
  let K : Board V := fun v => if v = u ∨ v = x then 1 else H v
  have hk : ∀ v, 1 ≤ H v → 1 ≤ K v := fun v t => by simp only [K]; split <;> omega
  have e' : Sparse.Near G K r (m+2) x := .inr ⟨by simp [K], u, xu, .inr ⟨by simp [K], w, uw, near_board hk e⟩⟩
  obtain ⟨W, win, w2, w1, ws⟩ := Sparse.carry (m+2) x xr e'
  refine ⟨x, u, W, px, xu, bu, nu, win, w2, w1, fun v n t => ?_⟩
  have := (ws v n t).1
  by_cases i : v = u
  · exact .inl i
  · simp only [K, i, n, or_self, ite_false] at this
    exact .inr (Hpos v this)

/-- **Open case.** With no more empty sites than the connectivity, a failing packed board of price-one deliveries at least 11 has too few hot rows. -/
theorem open_case (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (conn : IsKConnected G k) (few : zeroCount G B ≤ k) (zero : B r = 0)
    (size : sites G (Leak F B) + 3 ≤ sites G (Hot F B)) (four : 4 ≤ sites G (Hot F B)) : Delivers G B r 2 := by
  classical
  obtain ⟨y0, h0⟩ := some_of (Nat.le_trans (by decide) four)
  obtain ⟨x0, f0, b0⟩ := (AtGate.info h p h0).2.2.1
  obtain ⟨x, u, W, ⟨j, hj, fj, bx⟩, xu, bu, nu, win, w2, w1, ws⟩ := route conn few zero ⟨x0, y0, h0, f0, by omega⟩
  obtain ⟨y, a, b, q, ⟨⟨hy, yj⟩, ⟨ha, aj⟩, ⟨hb, bj⟩⟩, ⟨ay, yb, ab⟩, ka, kb⟩ :=
    triple h p diam sc (fun v => Hot F B v ∧ v ≠ j) (fun v t => t.1)
      (by have := less_one (G := G) (Hot F B) j; omega) (by have := less_one (G := G) (Hot F B) j; omega)
  obtain ⟨s, t, C, ⟨ls, fs⟩, ⟨lt, ft⟩, cv, le⟩ := loaded h p hy ha hb ay yb ab ka kb
  obtain ⟨_, _, _, qy, eq, _⟩ := ka
  obtain ⟨_, _, _, l, tl, _⟩ := AtGate.shape h p diam sc hy
  have pl : Pl F B l := ⟨y, hy, tl.1, by have := tl.2; omega⟩
  have ps : Pl F B s := ⟨a, ha, ls.1, by omega⟩
  have pt : Pl F B t := ⟨b, hb, lt.1, by omega⟩
  -- the route misses piles, the row's middle and the loading site
  have miss : ∀ v, v ≠ x → Bad F B v → v ≠ u → W v = 0 := fun v n bad vu => Classical.byContradiction fun k =>
    ((ws v n (by omega)).resolve_left vu).2 bad
  have sx : s ≠ x := fun e => aj (ls.1.2.symm.trans (e ▸ fj.2))
  have tx : t ≠ x := fun e => bj (lt.1.2.symm.trans (e ▸ fj.2))
  have yx : y ≠ x := fun e => TokenFrame.not_outer_of_mid hy.1 (e ▸ fj.1)
  have yu : y ≠ u := fun e => first (AtGate.wall h p hy) (by decide)
    (by rw [intact hy.1 fj (Ne.symm yj)]; exact bx) (e ▸ xu)
  have Ws : W s = 0 := miss s sx (.inl ps) fun e => nu (e ▸ ps)
  have Wt : W t = 0 := miss t tx (.inl pt) fun e => nu (e ▸ pt)
  have Wy : W y = 0 := miss y yx (.inr ⟨l, pl, tl.1.edge⟩) yu
  have Wq : W q = 0 := by
    rcases eq with e | e
    · have pq : Pl F B q := ⟨y, hy, e.1, by have := e.2; omega⟩
      exact miss q (fun i => yj (e.1.2.symm.trans (i ▸ fj.2))) (.inl pq) fun e => nu (e ▸ pq)
    · apply Classical.byContradiction; intro k
      have := e.1
      rcases ws q (fun i => by subst i; omega) (by omega) with i | i
      · subst i; omega
      · omega
  refine win_of cv win (close_row h p hy qy) fun v => ?_
  by_cases vs : v = s
  · subst vs
    have : shot F B y v = 0 := shot_off (fun e => TokenFrame.not_outer_of_mid hy.1 (e ▸ ls.1.1)) (other_row ls.1 ay)
    have : v ≠ q := fun e => by
      rcases eq with k | k
      · exact ay (ls.1.2.symm.trans (e ▸ k.1.2))
      · have := k.1; rw [← e] at this; omega
    simp [addBoard, single, *]
  by_cases vt : v = t
  · subst vt
    have : shot F B y v = 0 := shot_off (fun e => TokenFrame.not_outer_of_mid hy.1 (e ▸ lt.1.1)) (other_row lt.1 yb)
    have : v ≠ q := fun e => by
      rcases eq with k | k
      · exact yb (lt.1.2.symm.trans (e ▸ k.1.2))
      · have := k.1; rw [← e] at this; omega
    simp [addBoard, single, *]
  refine Nat.le_trans ?_ (le v vs vt)
  have sl := shot_le F B y v
  by_cases vq : v = q
  · subst vq; simp [addBoard, single, Wq]; exact sl
  rw [ite_eq_right vq]
  simp only [addBoard, single, vq, ite_false, Nat.add_zero]
  by_cases vy : v = y
  · subst vy; omega
  by_cases f : Feed F y v
  · by_cases b2 : 2 ≤ B v
    · have pv : Pl F B v := ⟨y, hy, f, b2⟩
      have := miss v (fun i => yj (f.2.symm.trans (i ▸ fj.2))) (.inl pv) fun e => nu (e ▸ pv)
      omega
    · have : shot F B y v = 0 := by simp only [shot, vy, ite_false, ite_eq_left f]; omega
      have vx : v ≠ x := fun i => by subst i; omega
      have a := w1 v vx
      by_cases w0 : 1 ≤ W v
      · rcases ws v vx w0 with e | e
        · subst e; omega
        · omega
      · omega
  · have : shot F B y v = 0 := shot_off vy f
    by_cases vx : v = x
    · subst vx; omega
    have a := w1 v vx
    by_cases w0 : 1 ≤ W v
    · rcases ws v vx w0 with e | e
      · subst e; omega
      · omega
    · omega
end Hop
