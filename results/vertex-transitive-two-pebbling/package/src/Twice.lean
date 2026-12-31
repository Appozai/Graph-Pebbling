import Triple
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Hop
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w q a b c d i j l y' q' : V} {B : Board V} {F : TokenFrame G r} {n k : Nat}

/-- Two hot rows, each with two extra pebbles at its loading site, win twice. `S` holds the sites that paid. -/
theorem finish2 (h : AtGate.Expensive G r B) (p : Packed G B) (hy : Hot F B y) (hy' : Hot F B y') (ne : y ≠ y')
    (qy : G.adj q y) (qy' : G.adj q' y') {C : Board V} (cv : CoversDist G B C) (S : V → Prop)
    (out : ∀ v, S v → Outer G r v ∧ ¬ Feed F y v ∧ ¬ Feed F y' v ∧ v ≠ q ∧ v ≠ q')
    (le : ∀ v, ¬ S v → B v + (if v = q then 2 else 0) + (if v = q' then 2 else 0) ≤ C v) : Delivers G B r 2 := by
  refine win_of cv (close_row h p hy qy) (close_row h p hy' qy') fun v => ?_
  by_cases s : S v
  · obtain ⟨o, f, f', n, n'⟩ := out v s
    have e : v ≠ y := fun e => TokenFrame.not_outer_of_mid hy.1 (e ▸ o)
    have e' : v ≠ y' := fun e => TokenFrame.not_outer_of_mid hy'.1 (e ▸ o)
    simp [addBoard, single, shot, *]
  refine Nat.le_trans ?_ (le v s)
  have a := shot_le F B y v
  have b := shot_le F B y' v
  have t : shot F B y v = 0 ∨ shot F B y' v = 0 := by
    by_cases e : v = y
    · subst e
      exact .inr (shot_off ne fun f => TokenFrame.not_outer_of_mid hy.1 f.1)
    by_cases f : Feed F y v
    · exact .inr (shot_off (fun e => TokenFrame.not_outer_of_mid hy'.1 (e ▸ f.1)) (other_row f ne))
    · exact .inl (shot_off e f)
  simp only [addBoard, single]
  rcases t with t | t <;> rw [t] <;> omega

theorem load_ne (h : AtGate.Expensive G r B) (p : Packed G B) (e : Lost F B y q ∨ Leak F B q) (t : Lost F B a z) (four : 4 ≤ B z)
    (ne : a ≠ y) : z ≠ q := fun i => by
  subst i
  rcases e with e | e
  · exact ne (t.1.2.symm.trans e.1.2)
  · have := e.1; omega

/-- **Two disjoint triples.** -/
theorem two_rows (h : AtGate.Expensive G r B) (p : Packed G B) (hy : Hot F B y) (hy' : Hot F B y') (ne : y ≠ y')
    (ha : Hot F B a) (hb : Hot F B b) (hc : Hot F B c) (hd : Hot F B d)
    (ay : a ≠ y) (yb : b ≠ y) (cy : c ≠ y) (dy : d ≠ y) (ay' : a ≠ y') (yb' : b ≠ y') (cy' : c ≠ y') (dy' : d ≠ y')
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ka : Load F B y a q) (kb : Load F B y b q) (kc : Load F B y' c q') (kd : Load F B y' d q') : Delivers G B r 2 := by
  obtain ⟨s, t, C, ⟨ls, fs⟩, ⟨lt, ft⟩, cv, le⟩ := loaded h p hy ha hb ay yb ab ka kb
  obtain ⟨_, _, _, qy, eq, _⟩ := ka
  obtain ⟨s', ls', fs', qy', eq', u, su, uq, bu⟩ := kc
  obtain ⟨t', lt', ft', _, _, w, tw, wq, bw⟩ := kd
  have row : ∀ {i j m m' : V}, Lost F B i m → Lost F B j m' → i ≠ j → m ≠ m' := fun t t' n e =>
    n (t.1.2.symm.trans (by rw [e]; exact t'.1.2))
  have low : ∀ v, v ≠ s → v ≠ t → B v ≤ C v := fun v m n => Nat.le_trans (Nat.le_add_right _ _) (le v m n)
  have hub : ∀ v, G.adj v q' → 1 ≤ B v → 1 ≤ C v := fun v e o => Nat.le_trans o (low v
    (fun i => hub_out h p hy' (donor_of ha ay' ls fs) eq' (i ▸ e)) (fun i => hub_out h p hy' (donor_of hb yb' lt ft) eq' (i ▸ e)))
  obtain ⟨D, cv', le'⟩ := pair_hop (B := C) (row ls' lt' cd) (load_ne h p eq' ls' fs' cy') (load_ne h p eq' lt' ft' dy')
    (Nat.le_trans fs' (low s' (row ls' ls (Ne.symm ac)) (row ls' lt (Ne.symm bc))))
    (Nat.le_trans ft' (low t' (row lt' ls (Ne.symm ad)) (row lt' lt (Ne.symm bd))))
    su uq (hub u uq bu) tw wq (hub w wq bw) (fun e => hub_out h p hy' (donor_of hc cy' ls' fs') eq' (e ▸ wq))
  refine finish2 h p hy hy' ne qy qy' (Odd.covers_trans cv cv') (fun v => v = s ∨ v = t ∨ v = s' ∨ v = t') ?_ ?_
  · rintro v (e | e | e | e) <;> subst e
    · exact ⟨ls.1.1, other_row ls.1 ay, other_row ls.1 ay', load_ne h p eq ls fs ay, load_ne h p eq' ls fs ay'⟩
    · exact ⟨lt.1.1, other_row lt.1 yb, other_row lt.1 yb', load_ne h p eq lt ft yb, load_ne h p eq' lt ft yb'⟩
    · exact ⟨ls'.1.1, other_row ls'.1 cy, other_row ls'.1 cy', load_ne h p eq ls' fs' cy, load_ne h p eq' ls' fs' cy'⟩
    · exact ⟨lt'.1.1, other_row lt'.1 dy, other_row lt'.1 dy', load_ne h p eq lt' ft' dy, load_ne h p eq' lt' ft' dy'⟩
  · intro v nv
    exact Nat.le_trans (Nat.add_le_add_right (le v (fun e => nv (.inl e)) fun e => nv (.inr (.inl e))) _)
      (le' v (fun e => nv (.inr (.inr (.inl e)))) fun e => nv (.inr (.inr (.inr e))))

/-- Every other full row loads `y` at its lost feeder. -/
def Clean (F : TokenFrame G r) (B : Board V) (y : V) : Prop :=
  ∃ l, Lost F B y l ∧ ∀ a, Hot F B a → a ≠ y → Four F B a → Load F B y a l

theorem clean_or (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (hy : Hot F B y) : Clean F B y ∨ ∃ q, Leak F B q ∧ G.adj q y := by
  by_cases s : ∃ q, Leak F B q ∧ G.adj q y
  · exact .inr s
  obtain ⟨_, _, _, l, t, only⟩ := AtGate.shape h p diam sc hy
  refine .inl ⟨l, t, fun a ha ne f => ?_⟩
  obtain ⟨q, k⟩ := load_of h p diam sc hy ha ne f
  have k' := k
  obtain ⟨_, _, _, qy, e, _⟩ := k'
  exact only q (e.resolve_right fun e => s ⟨q, e, qy⟩) ▸ k

theorem same_leak (one : sites G (Leak F B) ≤ 1) (t : Leak F B q) (t' : Leak F B q') : q = q' :=
  Classical.byContradiction fun ne => by
    have a := drop (G := G) (P := Leak F B) t
    have b := drop (G := G) (P := fun v => Leak F B v ∧ v ≠ q) (a := q') ⟨t', Ne.symm ne⟩
    omega

/-- **Six rows.** Six hot rows and at most one leak win twice. -/
theorem six_rows (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (six : 6 ≤ sites G (Hot F B)) (one : sites G (Leak F B) ≤ 1) : Delivers G B r 2 := by
  have three : 3 ≤ sites G (Hot F B) := by omega
  by_cases first : ∃ y, Hot F B y ∧ Clean F B y ∧ ∀ a, Hot F B a → a ≠ y → Four F B a
  · obtain ⟨y, hy, ⟨l, _, all⟩, four⟩ := first
    by_cases second : ∃ y', (Hot F B y' ∧ y' ≠ y) ∧ Clean F B y'
    · obtain ⟨y', ⟨hy', ne⟩, l', _, all'⟩ := second
      have s1 := less_one (G := G) (Hot F B) y
      have s2 := less_one (G := G) (fun v => Hot F B v ∧ v ≠ y) y'
      obtain ⟨a, b, ⟨⟨ha, ay⟩, ay'⟩, ⟨⟨hb, yb⟩, yb'⟩, ab⟩ := two_of (G := G) (P := fun v => (Hot F B v ∧ v ≠ y) ∧ v ≠ y') (by omega)
      have s3 := less_one (G := G) (fun v => (Hot F B v ∧ v ≠ y) ∧ v ≠ y') a
      have s4 := less_one (G := G) (fun v => ((Hot F B v ∧ v ≠ y) ∧ v ≠ y') ∧ v ≠ a) b
      obtain ⟨c, d, ⟨⟨⟨⟨hc, cy⟩, cy'⟩, ca⟩, cb⟩, ⟨⟨⟨⟨hd, dy⟩, dy'⟩, da⟩, db⟩, cd⟩ :=
        two_of (G := G) (P := fun v => (((Hot F B v ∧ v ≠ y) ∧ v ≠ y') ∧ v ≠ a) ∧ v ≠ b) (by omega)
      exact two_rows h p hy hy' (Ne.symm ne) ha hb hc hd ay yb cy dy ay' yb' cy' dy' ab (Ne.symm ca) (Ne.symm da) (Ne.symm cb) (Ne.symm db) cd
        (all a ha ay (four a ha ay)) (all b hb yb (four b hb yb)) (all' c hc cy' (four c hc cy)) (all' d hd dy' (four d hd dy))
    have dirty : ∀ a, Hot F B a → a ≠ y → ∃ q, Leak F B q ∧ G.adj q a := fun a ha ne =>
      (clean_or h p diam sc ha).resolve_left fun k => second ⟨a, ⟨ha, ne⟩, k⟩
    have s1 := less_one (G := G) (Hot F B) y
    obtain ⟨y', hy', ne⟩ := some_of (G := G) (P := fun v => Hot F B v ∧ v ≠ y) (by omega)
    obtain ⟨q, tq, qy'⟩ := dirty y' hy' ne
    have near : ∀ a, Hot F B a → a ≠ y → G.adj q a := fun a ha n => by
      obtain ⟨q', t, e⟩ := dirty a ha n
      exact same_leak one tq t ▸ e
    have s2 := less_one (G := G) (fun v => Hot F B v ∧ v ≠ y) y'
    obtain ⟨a, b, ⟨⟨ha, ay⟩, ay'⟩, ⟨⟨hb, yb⟩, yb'⟩, ab⟩ := two_of (G := G) (P := fun v => (Hot F B v ∧ v ≠ y) ∧ v ≠ y') (by omega)
    have s3 := less_one (G := G) (fun v => (Hot F B v ∧ v ≠ y) ∧ v ≠ y') a
    have s4 := less_one (G := G) (fun v => ((Hot F B v ∧ v ≠ y) ∧ v ≠ y') ∧ v ≠ a) b
    obtain ⟨c, d, ⟨⟨⟨⟨hc, cy⟩, cy'⟩, ca⟩, cb⟩, ⟨⟨⟨⟨hd, dy⟩, dy'⟩, da⟩, db⟩, cd⟩ :=
      two_of (G := G) (P := fun v => (((Hot F B v ∧ v ≠ y) ∧ v ≠ y') ∧ v ≠ a) ∧ v ≠ b) (by omega)
    exact two_rows h p hy hy' (Ne.symm ne) ha hb hc hd ay yb cy dy ay' yb' cy' dy' ab (Ne.symm ca) (Ne.symm da) (Ne.symm cb) (Ne.symm db) cd
      (all a ha ay (four a ha ay)) (all b hb yb (four b hb yb)) (leak_load h p hc (four c hc cy) tq qy' (near c hc cy))
      (leak_load h p hd (four d hd dy) tq qy' (near d hd dy))
  have four : ∀ y, Hot F B y → Four F B y := fun y hy => Classical.byContradiction fun no => first ⟨y, hy, thin_load h p diam sc hy no,
    fun a ha ne => four_all h p diam sc three hy no ha ne⟩
  have dirty : ∀ a, Hot F B a → ∃ q, Leak F B q ∧ G.adj q a := fun a ha =>
    (clean_or h p diam sc ha).resolve_left fun k => first ⟨a, ha, k, fun b hb _ => four b hb⟩
  obtain ⟨y, y', hy, hy', ne⟩ := two_of (G := G) (P := Hot F B) (by omega)
  obtain ⟨q, tq, qy⟩ := dirty y hy
  have near : ∀ a, Hot F B a → G.adj q a := fun a ha => by
    obtain ⟨q', t, e⟩ := dirty a ha
    exact same_leak one tq t ▸ e
  have s1 := less_one (G := G) (Hot F B) y
  have s2 := less_one (G := G) (fun v => Hot F B v ∧ v ≠ y) y'
  obtain ⟨a, b, ⟨⟨ha, ay⟩, ay'⟩, ⟨⟨hb, yb⟩, yb'⟩, ab⟩ := two_of (G := G) (P := fun v => (Hot F B v ∧ v ≠ y) ∧ v ≠ y') (by omega)
  have s3 := less_one (G := G) (fun v => (Hot F B v ∧ v ≠ y) ∧ v ≠ y') a
  have s4 := less_one (G := G) (fun v => ((Hot F B v ∧ v ≠ y) ∧ v ≠ y') ∧ v ≠ a) b
  obtain ⟨c, d, ⟨⟨⟨⟨hc, cy⟩, cy'⟩, ca⟩, cb⟩, ⟨⟨⟨⟨hd, dy⟩, dy'⟩, da⟩, db⟩, cd⟩ :=
    two_of (G := G) (P := fun v => (((Hot F B v ∧ v ≠ y) ∧ v ≠ y') ∧ v ≠ a) ∧ v ≠ b) (by omega)
  exact two_rows h p hy hy' ne ha hb hc hd ay yb cy dy ay' yb' cy' dy' ab (Ne.symm ca) (Ne.symm da) (Ne.symm cb) (Ne.symm db) cd
    (leak_load h p ha (four a ha) tq qy (near a ha)) (leak_load h p hb (four b hb) tq qy (near b hb))
    (leak_load h p hc (four c hc) tq (near y' hy') (near c hc)) (leak_load h p hd (four d hd) tq (near y' hy') (near d hd))

/-- **Five rows and a spare pair.** No leaks, five hot rows, and an occupied pair `u` outside the hot rows next to a four-pile. -/
theorem five_rows (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (five : 5 ≤ sites G (Hot F B)) (none : sites G (Leak F B) = 0)
    (ha : Hot F B a) (ta : Lost F B a z) (fz : 4 ≤ B z) (zu : G.adj z u) (o : Outer G r u) (m0 : B (F.a u) = 0) (two : B u = 2) :
    Delivers G B r 2 := by
  have three : 3 ≤ sites G (Hot F B) := by omega
  have clean : ∀ y, Hot F B y → Clean F B y := fun y hy => (clean_or h p diam sc hy).resolve_right fun ⟨q, t, _⟩ => by
    have := drop (G := G) (P := Leak F B) t; omega
  have fa : Four F B a := ⟨z, ta, fz⟩
  have nf : ∀ y, Hot F B y → ¬ Feed F y u := fun y hy f => by
    have := (AtGate.info h p hy).1
    rw [← f.2] at this; omega
  have pickY : ∃ y, (Hot F B y ∧ y ≠ a) ∧ ∀ b, Hot F B b → b ≠ y → Four F B b := by
    by_cases t : ∃ y, Hot F B y ∧ ¬ Four F B y
    · obtain ⟨y, hy, no⟩ := t
      exact ⟨y, ⟨hy, fun e => no (e ▸ fa)⟩, fun b hb ne => four_all h p diam sc three hy no hb ne⟩
    · obtain ⟨y, hy⟩ := some_of (G := G) (P := fun v => Hot F B v ∧ v ≠ a) (by have := less_one (G := G) (Hot F B) a; omega)
      exact ⟨y, hy, fun b hb _ => Classical.byContradiction fun no => t ⟨b, hb, no⟩⟩
  obtain ⟨y, ⟨hy, ya⟩, four⟩ := pickY
  have s1 := less_one (G := G) (Hot F B) a
  have s2 := less_one (G := G) (fun v => Hot F B v ∧ v ≠ a) y
  obtain ⟨c, d, ⟨⟨hc, ca⟩, cy⟩, ⟨⟨hd, da⟩, dy⟩, cd⟩ := two_of (G := G) (P := fun v => (Hot F B v ∧ v ≠ a) ∧ v ≠ y) (by omega)
  have s3 := less_one (G := G) (fun v => (Hot F B v ∧ v ≠ a) ∧ v ≠ y) c
  have s4 := less_one (G := G) (fun v => ((Hot F B v ∧ v ≠ a) ∧ v ≠ y) ∧ v ≠ c) d
  obtain ⟨e, ⟨⟨⟨he, ea⟩, ey⟩, ec⟩, ed⟩ := some_of (G := G) (P := fun v => (((Hot F B v ∧ v ≠ a) ∧ v ≠ y) ∧ v ≠ c) ∧ v ≠ d) (by omega)
  obtain ⟨l, tl, ally⟩ := clean y hy
  obtain ⟨z', tz', alla⟩ := clean a ha
  obtain ⟨_, _, _, l0, _, only⟩ := AtGate.shape h p diam sc ha
  have zz : z' = z := (only z' tz').trans (only z ta).symm
  subst zz
  have kc := ally c hc cy (four c hc cy)
  obtain ⟨s, t, C, ⟨ls, fs⟩, ⟨lt, ft⟩, cv, le⟩ := loaded h p hy hc hd cy dy cd kc (ally d hd dy (four d hd dy))
  obtain ⟨m, tm, fm, _, eq, w, mw, wz, bw⟩ := alla e he ea (four e he ey)
  have row : ∀ {i j m m' : V}, Lost F B i m → Lost F B j m' → i ≠ j → m ≠ m' := fun t t' n e =>
    n (t.1.2.symm.trans (by rw [e]; exact t'.1.2))
  have low : ∀ v, v ≠ s → v ≠ t → B v ≤ C v := fun v m n => Nat.le_trans (Nat.le_add_right _ _) (le v m n)
  have mz : m ≠ z' := row tm ta ea
  have cv2 := hop4 (B := C) mw wz mz (Nat.le_trans fm (low m (row tm ls ec) (row tm lt ed)))
    (Nat.le_trans bw (low w (fun i => hub_out h p ha (donor_of hc ca ls fs) eq (i ▸ wz)) fun i => hub_out h p ha (donor_of hd da lt ft) eq (i ▸ wz)))
  have us : u ≠ s := fun i => by subst i; omega
  have ut : u ≠ t := fun i => by subst i; omega
  have um : u ≠ m := fun i => by subst i; omega
  have uz : u ≠ z' := fun i => by subst i; omega
  have cu := low u us ut
  obtain ⟨D, st, d1, d2, d3⟩ := EccTwo.push (B := fun v => if v = z' then C v + 1 else if v = m then C v - 4 else C v) (G.symm zu)
    (by simp only [uz, um, ite_false]; omega)
  simp only [uz, um, ite_false, ite_true] at d1 d2 d3
  refine finish2 h p ha hy (Ne.symm ya) ta.1.edge tl.1.edge
    (Odd.covers_trans cv (Odd.covers_trans cv2 ⟨D, reach_step st, fun _ => Nat.le_refl _⟩)) (fun v => v = s ∨ v = t ∨ v = m ∨ v = u) ?_ ?_
  · rintro v (e' | e' | e' | e') <;> subst e'
    · exact ⟨ls.1.1, other_row ls.1 ca, other_row ls.1 cy, row ls ta ca, row ls tl cy⟩
    · exact ⟨lt.1.1, other_row lt.1 da, other_row lt.1 dy, row lt ta da, row lt tl dy⟩
    · exact ⟨tm.1.1, other_row tm.1 ea, other_row tm.1 ey, mz, row tm tl ey⟩
    · exact ⟨o, nf a ha, nf y hy, uz, fun i => nf y hy (by rw [i]; exact tl.1)⟩
  · intro v nv
    have vs : v ≠ s := fun e => nv (.inl e)
    have vt : v ≠ t := fun e => nv (.inr (.inl e))
    have vm : v ≠ m := fun e => nv (.inr (.inr (.inl e)))
    have vu : v ≠ u := fun e => nv (.inr (.inr (.inr e)))
    have k := le v vs vt
    by_cases vz : v = z'
    · subst vz; simp only [ite_true]; omega
    · have := d3 v vu vz
      simp only [vz, vm, ite_false] at this ⊢; omega
end Hop
