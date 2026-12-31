import Twice
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Hop
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w q a b s t : V} {B : Board V} {F : TokenFrame G r} {n k : Nat}

theorem le_one {X : Board V} (e : n ≤ B v) : leBoard (single v n) B := fun w => by
  by_cases i : w = v
  · subst i; simp [single, e]
  · simp [single, i]
theorem le_add {X : Board V} (l : leBoard X B) (o : X v = 0) (e : n ≤ B v) : leBoard (addBoard X (single v n)) B := fun w => by
  by_cases i : w = v
  · subst i; simp [addBoard, single, o, e]
  · simp [addBoard, single, i]; exact l w

/-- **One hub.** When every empty gate is used and one delivery costs at least 12, two full rows share a neighbour only at a
pair feeding an empty middle that has exactly two arrivals. -/
theorem hub (h : High G r B) (p : Packed G B) (full : sites G (Cut.Gate G r B) ≤ sites G (F.Big B))
    (ha : Hot F B a) (hb : Hot F B b) (ab : a ≠ b) (ta : Lost F B a s) (fs : 4 ≤ B s) (tb : Lost F B b t) (ft : 4 ≤ B t)
    (su : G.adj s u) (tu : G.adj t u) (bu : 1 ≤ B u) :
    Outer G r u ∧ B (F.a u) = 0 ∧ B u = 2 ∧ F.Big B (F.a u) ∧ F.got B (F.a u) = 2 := by
  classical
  have ex := h.exp
  have r0 : B r = 0 := costly_root ex.co
  have ur : u ≠ r := fun e => by subst e; omega
  have ug : ¬ G.adj u r := fun e => ta.1.1.2.2 ⟨u, su, e⟩
  have um' : ¬ Mid G r u := fun m => one_middle ex p ⟨ha, ta.1, by omega⟩ (donor_of hb (Ne.symm ab) tb ft) su tu m
  have o : Outer G r u := Classical.byContradiction fun o => ug (near_of ur o um')
  obtain ⟨um, mm⟩ := F.outer u o
  obtain ⟨mg, gr⟩ := F.mid _ mm
  have ma : F.a u ≠ a := fun e => AtGate.separated ex p (donor_of hb (Ne.symm ab) tb ft) ha (.inr ⟨u, tu, e ▸ um, bu⟩)
  have mb : F.a u ≠ b := fun e => AtGate.separated ex p (donor_of ha ab ta fs) hb (.inr ⟨u, su, e ▸ um, bu⟩)
  have st : s ≠ t := fun e => ab (ta.1.2.symm.trans (by rw [e]; exact tb.1.2))
  have su' := diff su
  have tu' := diff tu
  have om : ∀ {c m : V}, Outer G r c → Mid G r m → c ≠ m := fun o m e => TokenFrame.not_outer_of_mid m (e ▸ o)
  have og : ∀ {c m : V}, Outer G r c → G.adj m r → c ≠ m := fun o m e => o.2.1 (e ▸ m)
  have mg' : ∀ {c m : V}, Mid G r c → G.adj m r → c ≠ m := fun o m e => o.2.1 (e ▸ m)
  let U := addBoard (addBoard (single s 4) (single t 2)) (single u 1)
  have lU : leBoard U B := le_add (le_add (le_one (X := B) fs) (by simp [single, Ne.symm st]) (by omega))
    (by simp [addBoard, single, Ne.symm su', Ne.symm tu']) bu
  have U0 : ∀ v, v ≠ s → v ≠ t → v ≠ u → U v = 0 := fun v i j k => by simp [U, addBoard, single, i, j, k]
  have cU : mass G U = 7 := by simp only [U, mass_add, mass_single]
  have dU : Delivers G U (F.a u) 2 := move_one (k := 2) um
    (delivers_plus (i := 3) (j := 1) (delivers_plus (i := 2) (j := 1) (move_one (k := 2) su (lone s 4)) (move_one (k := 1) tu (lone t 2))) (lone u 1))
  by_cases gp : 1 ≤ B (F.z (F.a u))
  · have k := h _ (le_add lU (U0 _ (Ne.symm (og ta.1.1 gr)) (Ne.symm (og tb.1.1 gr)) (Ne.symm (og o gr))) gp)
      (near_two gr (delivers_plus (i := 1) (j := 1) (move_one (k := 1) mg dU) (lone _ 1)))
    rw [mass_add, cU, mass_single] at k; omega
  have gate : Cut.Gate G r B (F.z (F.a u)) := ⟨gr, by omega⟩
  have hit : ∃ m, F.Big B m ∧ F.z m = F.z (F.a u) := by
    apply Classical.byContradiction; intro none
    have inj : sites G (F.Big B) ≤ sites G (fun v => Cut.Gate G r B v ∧ v ≠ F.z (F.a u)) := by
      apply inject_sites (fun x v => F.z x = v)
      · intro x b
        obtain ⟨e, n⟩ := F.mid _ b.1
        exact ⟨F.z x, ⟨⟨n, F.big_nbr ex.co b e n⟩, fun e => none ⟨x, b, e⟩⟩, rfl⟩
      · intro x y w a b e f
        exact F.z_inj ex.co a b (e.trans f.symm)
    have := drop (G := G) gate
    omega
  obtain ⟨m, big, mz⟩ := hit
  by_cases e : m = F.a u
  · subst e
    have rest := big.2
    rw [F.rest_mid B mm] at rest
    have four : ∀ {W}, Delivers G W (F.a u) 4 → Solves G W r := fun d => near_two gr (move_one (k := 2) mg d)
    have Um := U0 (F.a u) (Ne.symm (om ta.1.1 mm)) (Ne.symm (om tb.1.1 mm)) (Ne.symm (om o mm))
    have feedU : ∀ f, Feed F (F.a u) f → f ≠ s ∧ f ≠ t := fun f i =>
      ⟨fun e => ma (i.2.symm.trans (by rw [e]; exact ta.1.2)), fun e => mb (i.2.symm.trans (by rw [e]; exact tb.1.2))⟩
    by_cases two : 2 ≤ B (F.a u)
    · have k := h _ (le_add lU Um two) (four (delivers_plus (i := 2) (j := 2) dU (lone _ 2)))
      rw [mass_add, cU, mass_single] at k; omega
    by_cases one : B (F.a u) = 1
    · exfalso
      by_cases other : ∃ f, f ≠ u ∧ Feed F (F.a u) f ∧ 2 ≤ B f
      · obtain ⟨f, fu, ff, bf⟩ := other
        have k := h _ (le_add (le_add lU Um (Nat.le_of_eq one.symm)) (v := f) (n := 2)
          (by simp [addBoard, single, U0 f (feedU f ff).1 (feedU f ff).2 fu, om ff.1 mm]) bf)
          (four (delivers_plus (i := 3) (j := 1) (delivers_plus (i := 2) (j := 1) dU (lone _ 1)) (move_one (k := 1) ff.edge (lone f 2))))
        simp only [mass_add, cU, mass_single] at k; omega
      · have u2 : 2 ≤ B u := Nat.le_of_not_lt fun low => by
          have : F.got B (F.a u) = 0 := total_zero_of_all_zero fun f _ => by
            by_cases ff : Outer G r f ∧ F.a f = F.a u
            · rw [ite_eq_left ff]
              by_cases fu : f = u
              · subst fu; omega
              · have : ¬ 2 ≤ B f := fun k => other ⟨f, fu, ff, k⟩
                omega
            · exact ite_eq_right ff
          omega
        have k := h (addBoard (addBoard (addBoard (single s 4) (single t 4)) (single u 2)) (single (F.a u) 1))
          (le_add (le_add (le_add (le_one (X := B) fs) (by simp [single, Ne.symm st]) ft)
            (by simp [addBoard, single, Ne.symm su', Ne.symm tu']) u2)
            (by simp [addBoard, single, Ne.symm (om ta.1.1 mm), Ne.symm (om tb.1.1 mm), Ne.symm (om o mm)]) (Nat.le_of_eq one.symm))
          (four (delivers_plus (i := 3) (j := 1) (move_one (k := 3) um (delivers_plus (i := 4) (j := 2)
            (delivers_plus (i := 2) (j := 2) (move_one (k := 2) su (lone s 4)) (move_one (k := 2) tu (lone t 4))) (lone u 2))) (lone _ 1)))
        simp only [mass_add, mass_single] at k; omega
    have m0 : B (F.a u) = 0 := by omega
    have small : ∀ f, Feed F (F.a u) f → B f ≤ 2 := fun f ff => Nat.le_of_not_lt fun k => by
      have := p f k _ ff.edge; omega
    let T := fun f => Feed F (F.a u) f ∧ 2 ≤ B f
    have cnt : F.got B (F.a u) ≤ sites G T := total_le_total fun f _ => by
      by_cases ff : Outer G r f ∧ F.a f = F.a u
      · have := small f ff
        by_cases k : 2 ≤ B f
        · have tf : T f := ⟨ff, k⟩
          rw [ite_eq_left ff, ite_eq_left tf]; omega
        · rw [ite_eq_left ff]; omega
      · rw [ite_eq_right ff]; exact Nat.zero_le _
    have few : sites G (fun f => T f ∧ f ≠ u) ≤ 1 := Nat.le_of_not_lt fun k => by
      obtain ⟨f, f', ⟨⟨ff, bf⟩, fu⟩, ⟨⟨ff', bf'⟩, fu'⟩, ne⟩ := two_of (G := G) k
      have k := h _ (le_add (v := f') (n := 2) (le_add (v := f) (n := 2) lU (U0 f (feedU f ff).1 (feedU f ff).2 fu) bf)
          (by simp [addBoard, single, U0 f' (feedU f' ff').1 (feedU f' ff').2 fu', Ne.symm ne]) bf')
          (four (delivers_plus (i := 3) (j := 1) (delivers_plus (i := 2) (j := 1) dU (move_one (k := 1) ff.edge (lone f 2))) (move_one (k := 1) ff'.edge (lone f' 2))))
      simp only [mass_add, cU, mass_single] at k; omega
    have tu2 : T u := Classical.byContradiction fun no => by
      have : sites G T ≤ sites G (fun f => T f ∧ f ≠ u) := sites_mono fun v t => ⟨t, fun e => no (e ▸ t)⟩
      omega
    have := small u tu2.1
    have := tu2.2
    have := less_one (G := G) T u
    exact ⟨o, m0, by omega, big, by omega⟩
  exfalso
  -- the gate is used by another row, which adds its own pebble
  have own : ∀ {c c' i i' : V}, Hot F B c → Lost F B c i → 4 ≤ B i → Lost F B c' i' → 4 ≤ B i' → i ≠ i' → G.adj i u → G.adj i' u →
      F.z c = F.z (F.a u) → False := by
    intro c c' i i' hc ti fi ti' fi' ne iu iu' zc
    have cg : G.adj c (F.z (F.a u)) := zc ▸ (F.mid c hc.1).1
    have k := h (addBoard (addBoard (addBoard (single i' 4) (single i 4)) (single u 1)) (single c 1))
      (le_add (le_add (le_add (le_one (X := B) fi') (by simp [single, ne]) fi)
        (by simp [addBoard, single, Ne.symm (diff iu), Ne.symm (diff iu')]) bu)
        (by simp [addBoard, single, Ne.symm (om ti.1.1 hc.1), Ne.symm (om ti'.1.1 hc.1), Ne.symm (om o hc.1)]) (AtGate.info ex p hc).1)
      (near_two gr (delivers_mono G (A := addBoard (addBoard (addBoard (single i' 4) (single i 2)) (single u 1)) (addBoard (single i 2) (single c 1)))
        (fun v => by simp only [addBoard, single]; split <;> split <;> split <;> split <;> omega)
        (delivers_plus (i := 1) (j := 1)
          (move_one (k := 1) mg (move_one (k := 2) um (delivers_plus (i := 3) (j := 1) (delivers_plus (i := 2) (j := 1)
            (move_one (k := 2) iu' (lone i' 4)) (move_one (k := 1) iu (lone i 2))) (lone u 1))))
          (move_one (k := 1) cg (delivers_plus (i := 1) (j := 1) (move_one (k := 1) ti.1.edge (lone i 2)) (lone c 1))))))
    simp only [mass_add, mass_single] at k; omega
  by_cases ea : m = a
  · subst ea; exact own ha ta fs tb ft st su tu mz
  by_cases eb : m = b
  · subst eb; exact own hb tb ft ta fs (Ne.symm st) tu su mz
  obtain ⟨W, lw, mw, sw, dw⟩ := F.gather B big.1 (k := 2) big.2
  have mg2 : G.adj m (F.z (F.a u)) := mz ▸ (F.mid m big.1).1
  have k := h (addBoard U W) (fun v => by
      have a := lU v
      have c := lw v
      by_cases n0 : W v = 0
      · simp only [addBoard, n0]; exact a
      have : U v = 0 := by
        rcases sw v n0 with i | i
        · subst i; exact U0 v (Ne.symm (om ta.1.1 big.1)) (Ne.symm (om tb.1.1 big.1)) (Ne.symm (om o big.1))
        · exact U0 v (fun j => ea (i.2.symm.trans (by rw [j]; exact ta.1.2))) (fun j => eb (i.2.symm.trans (by rw [j]; exact tb.1.2)))
            fun j => e (i.2.symm.trans (by rw [j]))
      simp only [addBoard, this]; omega)
    (near_two gr (delivers_plus (i := 1) (j := 1) (move_one (k := 1) mg dU) (move_one (k := 1) mg2 dw)))
  rw [mass_add, cU] at k; omega

/-- Counts of empty sites and rows. -/
theorem counts (h : AtGate.Expensive G r B) (p : Packed G B) (F : TokenFrame G r) :
    sites G (Leak F B) ≤ sites G (Outside G r B) ∧
    sites G (Outside G r B) ≤ sites G (Leak F B) + sites G (fun v => F.Big B v ∧ B v = 0) ∧
    sites G (Hot F B) + sites G (fun v => F.Big B v ∧ B v = 0) ≤ sites G (F.Big B) ∧
    sites G (fun v => F.Big B v ∧ B v = 0) ≤ mass G (slk F B) := by
  classical
  refine ⟨sites_mono fun v t => ?_, Nat.le_trans (sites_mono fun v t => ?_) (sites_or _ _), ?_, total_le_total fun v _ => ?_⟩
  · rcases t.2 with o | o
    · exact ⟨o.1, o.2.1, t.1⟩
    · exact ⟨o.1.1, o.1.2.1, t.1⟩
  · by_cases o : Outer G r v
    · exact .inl ⟨t.2.2, .inl o⟩
    have m : Mid G r v := Classical.byContradiction fun m => t.2.1 (near_of t.1 o m)
    by_cases g : F.got B v ≤ 1
    · exact .inl ⟨t.2.2, .inr ⟨m, g⟩⟩
    · exact .inr ⟨⟨m, by rw [F.rest_mid B m]; omega⟩, t.2.2⟩
  · unfold sites
    rw [← total_add]
    refine total_le_total fun v _ => ?_
    by_cases hv : Hot F B v
    · have := (AtGate.info h p hv).1
      rw [ite_eq_left hv, ite_eq_left (big_of_hot h p hv), ite_eq_right (fun t : F.Big B v ∧ B v = 0 => by have := t.2; omega)]
      exact Nat.le_refl _
    · rw [ite_eq_right hv]
      by_cases b : F.Big B v ∧ B v = 0
      · rw [ite_eq_left b, ite_eq_left b.1]; exact Nat.le_refl _
      · rw [ite_eq_right b]; exact Nat.zero_le _
  · by_cases b : F.Big B v ∧ B v = 0
    · rw [ite_eq_left b]
      have low := light_sum p F b.2
      have t := F.rest_le h.co b.1.1
      rw [F.rest_mid B b.1.1] at t
      have : slk F B v = 4 - loadAt F B v := ite_eq_left b
      omega
    · rw [ite_eq_right b]; exact Nat.zero_le _

/-- **Closed case.** At most ten empty sites, one of them beyond the gates, and every delivery of one costing at least 12. -/
theorem closed_case (h : High G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (F : TokenFrame G r) (zero : B r = 0) (ten : zeroCount G B ≤ 10)
    (beyond : ∃ v, Outside G r B v) : Delivers G B r 2 := by
  have ex := h.exp
  obtain ⟨pr, pay⟩ := pressure ex p diam sc F
  obtain ⟨c1, c2, c3, c4⟩ := counts ex p F
  have split := Cut.holes_split (G := G) zero
  have one : 1 ≤ sites G (Outside G r B) := by
    obtain ⟨v, t⟩ := beyond
    have := drop (G := G) t; omega
  by_cases spare : sites G (F.Big B) < sites G (Cut.Gate G r B)
  · exact six_rows (F := F) ex p diam sc (by omega) (by omega)
  obtain ⟨y, a, b, q, ⟨hy, ha, hb⟩, ⟨ay, yb, ab⟩, ka, kb⟩ := triple ex p diam sc (Hot F B) (fun _ t => t) (by omega) (by omega)
  obtain ⟨s, ts, fs, qy, eq, u, su, uq, bu⟩ := ka
  obtain ⟨t, tt, ft, _, _, w, tw, wq, bw⟩ := kb
  by_cases uw : u = w
  · subst uw
    obtain ⟨o, m0, two, big, got⟩ := hub h p (by omega) ha hb ab ts fs tt ft su tw bu
    have s2 := (slk_pos ex p big m0).1
    have b1 := drop (G := G) (P := fun v => F.Big B v ∧ B v = 0) ⟨big, m0⟩
    by_cases l0 : sites G (Leak F B) = 0
    · exact five_rows (F := F) ex p diam sc (by omega) l0 ha ts fs su o m0 two
    · exact six_rows (F := F) ex p diam sc (by omega) (by omega)
  exfalso
  have ds := donor_of (y := y) ha ay ts fs
  have dt := donor_of (y := y) hb yb tt ft
  have st : s ≠ t := fun e => ab (ts.1.2.symm.trans (by rw [e]; exact tt.1.2))
  have sw : s ≠ w := fun e => hub_out ex p hy ds eq (e ▸ wq)
  have tu : t ≠ u := fun e => hub_out ex p hy dt eq (e ▸ uq)
  have rs : 3 ≤ rem F B y s := by rw [intact hy.1 ts.1 ay]; omega
  have rt : 3 ≤ rem F B y t := by rw [intact hy.1 tt.1 yb]; omega
  have ru : 1 ≤ rem F B y u := still hy bu (fun e => AtGate.separated ex p ds hy (.inl (e ▸ su))) fun k => not_next ex p hy ds k su
  have rw' : 1 ≤ rem F B y w := still hy bw (fun e => AtGate.separated ex p dt hy (.inl (e ▸ tw))) fun k => not_next ex p hy dt k tw
  refine drain h p hy (W := addBoard (TenCross.toll s u) (TenCross.toll t w)) (fun v => ?_)
    (by simp only [TenCross.toll, mass_add, mass_single]; decide)
    (move_one (k := 1) qy (delivers_plus (i := 1) (j := 1) (relay su uq) (relay tw wq)))
  have su' := diff su
  have tw' := diff tw
  by_cases i1 : v = s
  · subst i1; simp [TenCross.toll, addBoard, single, su', st, sw]; omega
  by_cases i2 : v = t
  · subst i2; simp [TenCross.toll, addBoard, single, i1, tu, tw']; omega
  by_cases i3 : v = u
  · subst i3; simp [TenCross.toll, addBoard, single, i1, i2, uw]; exact ru
  by_cases i4 : v = w
  · subst i4; simp [TenCross.toll, addBoard, single, i1, i2, i3]; exact rw'
  simp [TenCross.toll, addBoard, single, i1, i2, i3, i4]

/-- **Diameter three, connectivity plus excess at least nine.** Such a vertex-transitive graph has two-pebbling. -/
theorem nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r) (conn : IsKConnected G k)
    (high : 9 ≤ k + (piK G c 1 - G.order)) : HasGlobal2PP G c := by
  classical
  apply (one_root_iff c r tr).mpr
  intro B0 sc0
  apply Classical.byContradiction; intro bad0
  have diam := all_centers tr d
  obtain ⟨B, sc, bad, pk, _, _⟩ := small_loss c diam sc0 bad0
  obtain ⟨F⟩ := exists_frame d
  obtain ⟨_, eq, stock⟩ := TenBridge.at_nine c diam conn high sc bad pk
  have zero := root_empty c sc bad
  have a1 := piRooted_le_piK G c r 1
  have a2 := piRooted_ge_order G c r
  have a3 := support_zero_sum G B
  have low : 2*G.order+1 ≤ mass G B + supportSize G B := by omega
  rcases stock with m | m
  · have ex : AtGate.Expensive G r B := fun W l w => by have := cheap_forbidden c bad W l w; omega
    have few : zeroCount G B ≤ k := by omega
    obtain ⟨v, v1, v2, v3⟩ := missing_beyond c tr d conn few sc bad pk (by omega)
    obtain ⟨pr, _⟩ := pressure ex pk diam low F
    obtain ⟨_, c2, _, c4⟩ := counts ex pk F
    have := drop (G := G) (P := Outside G r B) (a := v) ⟨v1, v2, v3⟩
    exact bad (open_case ex pk diam low conn few zero (F := F) (by omega) (by omega))
  · have hh : High G r B := fun W l w => by have := cheap_forbidden c bad W l w; omega
    obtain ⟨v, v1, v2, v3⟩ := outside_empty c tr d sc bad pk (by omega)
    exact bad (closed_case hh pk diam low F zero (by omega) ⟨v, v1, v2, v3⟩)

/-- **Degree nine.** Every connected vertex-transitive graph of diameter at most three and degree at least nine has two-pebbling. -/
theorem degree_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r) (deg : 10 ≤ TenAtoms.width G r) : HasGlobal2PP G c := by
  apply Classical.byContradiction; intro no
  obtain ⟨_, conn, eq, _⟩ := TenBridge.degree_nine c tr d deg no
  exact no (nine c tr d conn (by omega))
end Hop
#print axioms Hop.nine
#print axioms Hop.degree_nine
