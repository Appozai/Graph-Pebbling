import Stage
/- Leaf B1 with a fixed growth constant. Tokens are merged at distances 1, 2, 4, ... until one pile is large enough. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow
namespace Pile
set_option autoImplicit false

/-! ### Numbers -/
theorem k1 {b q β z m m1 J1 J2 X : Nat} (hz : z ≤ J1 * m) (hX : X ≤ 3 * z) (half : m ≤ 2 * m1) (hq : 4 * q ≤ m)
    (m0 : 0 < m) (b0 : 0 < b) (j0 : 0 < J1 * J2) (hβ : 192 * (b * (J1 * J2)) ≤ β) :
    4 * (J2 * (b * X)) < β * (m1 - q) := by
  have a : m ≤ 4 * (m1 - q) := by omega
  have a1 : 4 * (J2 * (b * X)) ≤ 12 * (b * (J1 * J2) * m) := by
    refine Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left J2 (Nat.mul_le_mul_left b
      (Nat.le_trans hX (Nat.mul_le_mul_left 3 hz))))) (Nat.le_of_eq ?_)
    rw [show 4 * (J2 * (b * (3 * (J1 * m)))) = 4 * 3 * (b * (J1 * J2) * m) by ac_rfl]
  have a2 : 192 * (b * (J1 * J2) * m) ≤ β * m := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m hβ
  have a3 : β * m ≤ 4 * (β * (m1 - q)) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left β a
  have a4 : 0 < b * (J1 * J2) * m := Nat.mul_pos (Nat.mul_pos b0 j0) m0
  omega

theorem k2 {b K L D q : Nat} (hq : q = 2 * K * L) (hD : D + 1 = b) :
    q * (2 * D) ≤ 4 * (b * (K * L)) ∧ 8 * (b * (q * (2 * D))) ≤ 32 * (b * b * (K * L)) := by
  have a : q * (2 * D) = 4 * (D * (K * L)) := by rw [hq, show 2 * K * L * (2 * D) = 2 * 2 * (D * (K * L)) by ac_rfl]
  have d : D * (K * L) ≤ b * (K * L) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, ?_⟩
  rw [a, Nat.mul_left_comm b 4, Nat.mul_assoc b b]
  have := Nat.mul_le_mul_left b d
  omega

theorem k3 {b K z ζ w β : Nat} (b2 : 2 ≤ b) (K1 : 1 ≤ K) (z1 : 1 ≤ z) (hζ : ζ ≤ 2 * z) (hw : w ≤ 16 * (b * b * (K * K)))
    (hβ : 48 * (b * b * (K * K) * z) ≤ β) : ζ * (8 * b + w) < β := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = b * b * (K * K) := ⟨_, rfl⟩
  rw [← hQ] at hw hβ
  have q1 : 2 * b ≤ Q := by
    rw [hQ]; exact Nat.le_trans (Nat.mul_le_mul_right b b2) (Nat.le_mul_of_pos_right _ (Nat.mul_pos K1 K1))
  have a1 := Nat.mul_le_mul hζ (show 8 * b + w ≤ 20 * Q by omega)
  have a2 : 2 * z * (20 * Q) = 40 * (Q * z) := by rw [show 2 * z * (20 * Q) = 2 * 20 * (Q * z) by ac_rfl]
  have a3 : 0 < Q * z := Nat.mul_pos (by omega) z1
  omega

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat}

/-- **Compact growth wins.** If every ball of radius `j` with `1 ≤ j ≤ 2D` has at least `192 (D+1)^3 * (2^44)^j`
vertices, the graph has two-pebbling. -/
theorem compact (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (grow : ∀ j, 1 ≤ j → j ≤ 2 * D → 192 * ((D+1) * (D+1) * (D+1)) * 2 ^ (44 * j) ≤ ball c j r) : HasGlobal2PP G c := by
  classical
  refine (one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => ?_
  obtain ⟨b, hb⟩ : ∃ b, D + 1 = b := ⟨_, rfl⟩
  have b2 : 2 ≤ b := by omega
  obtain ⟨z, hz⟩ : ∃ z, z = zeroCount G B := ⟨_, rfl⟩
  have few := few_holes c tr le sc bad
  have above : z < pairSum G B := by
    have a := Middle.score_pairs (H := G) B
    have s := support_zero_sum G B
    have o := Chain.order_le G c r
    unfold score at a
    have : piRooted G c r 1 ≤ piK G c 1 := piRooted_le_piK G c r 1
    omega
  -- connectivity bounds the empty sites from below
  obtain ⟨d, hd⟩ : ∃ d, d = sites G (G.adj r) := ⟨_, rfl⟩
  have wid : d ≤ TenAtoms.width G r := by rw [hd]; exact sites_mono fun _ i => .inr i
  have wn := TenNext.width_le_order G r
  have g1 := grow 1 (Nat.le_refl _) (by omega)
  have b1 : ball c 1 r ≤ d + 1 := by rw [hd]; exact ball_one c r
  have big1 : 192 ≤ d + 1 := by
    refine Nat.le_trans ?_ (Nat.le_trans g1 b1)
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (Nat.pow_pos (by decide)))
  have zlow : d ≤ 2 * z := by
    have k := TenAtoms.connected_of_width c tr (k := (d+1)/2) (by omega) (by omega)
    have := (TenNext.ordinary_holes c k sc bad).1
    omega
  have z1 : 1 ≤ z := by omega
  -- the scale `k`
  have four : ∀ k : Nat, 4 ^ k = 2 ^ k * 2 ^ k := fun k => by rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]
  have bbb : 1 ≤ b * b := Nat.mul_pos (by omega) (by omega)
  have kD : 48 * (b * b * (2 ^ D * 2 ^ D) * z) ≤ ball c D r := by
    refine Nat.le_trans ?_ (grow D D1 (by omega))
    rw [hb]
    have a : z ≤ 2 * (2 ^ D * 2 ^ D) := by rw [← four]; omega
    refine Nat.le_trans (Nat.mul_le_mul_left 48 (Nat.mul_le_mul_left _ a)) ?_
    have e : 2 ^ (44 * D) = 2 ^ D * 2 ^ D * (2 ^ D * 2 ^ D) * 2 ^ (40 * D) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e]
    obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ D * 2 ^ D := ⟨_, rfl⟩
    rw [← hu]
    have f1 : b * b * u * (2 * u) = 2 * (b * b * (u * u)) := by ac_rfl
    have f2 : 192 * (b * b * b) * (u * u * 2 ^ (40 * D)) = 192 * (b * b * (u * u) * (b * 2 ^ (40 * D))) := by ac_rfl
    rw [f1, f2]
    have : b * b * (u * u) * 1 ≤ b * b * (u * u) * (b * 2 ^ (40 * D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
    omega
  obtain ⟨k, Pk, lowk⟩ := nat_least (fun k => 48 * (b * b * (2 ^ k * 2 ^ k) * z) ≤ ball c k r) ⟨D, kD⟩
  have kle : k ≤ D := Nat.le_of_not_lt fun a => lowk D a kD
  have bz : b * b * z ≥ z := Nat.le_mul_of_pos_left _ bbb
  have b00 : ball c 0 r = 1 := by
    have : ball c 0 r = sites G fun u => u = r := by
      unfold ball; congr 1; funext u; apply propext
      refine ⟨fun l => dst_zero c (Nat.le_zero.mp l), fun e => ?_⟩
      subst e; exact (Prepub.Demand.metric c u u).2 0 (.refl u)
    rw [this, sites_eq]
  have k2' : 2 ≤ k := by
    apply Nat.le_of_not_lt; intro l
    rcases (show k = 0 ∨ k = 1 by omega) with e | e
    · subst e; rw [b00] at Pk; simp only [Nat.pow_zero, Nat.mul_one] at Pk; omega
    · subst e
      have : b * b * (2 ^ 1 * 2 ^ 1) * z = 4 * (b * b * z) := by
        rw [show b * b * (2 ^ 1 * 2 ^ 1) * z = 2 ^ 1 * 2 ^ 1 * (b * b * z) by ac_rfl]
      rw [this] at Pk; omega
  -- so there are many empty sites
  have zbig : 4 * (b * 2 ^ (21 * k)) < z := by
    have a := Nat.lt_of_not_le (lowk (k-1) (by omega))
    have g := grow (k-1) (by omega) (by omega)
    rw [hb] at g
    have e : 2 ^ (44 * (k-1)) = 2 ^ (k-1) * 2 ^ (k-1) * 2 ^ (42 * (k-1)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ (k-1) * 2 ^ (k-1) := ⟨_, rfl⟩
    rw [e, ← hu] at g; rw [← hu] at a
    have f1 : 192 * (b * b * b) * (u * 2 ^ (42 * (k-1))) = 48 * 4 * (b * b * u * (b * 2 ^ (42 * (k-1)))) := by
      rw [show 192 = 48 * 4 from rfl]; ac_rfl
    rw [f1] at g
    have p := Nat.lt_of_le_of_lt g a
    have p1 : b * b * u * (4 * (b * 2 ^ (42 * (k-1)))) < b * b * u * z := by
      rw [Nat.mul_left_comm]; omega
    have p2 := Nat.lt_of_mul_lt_mul_left p1
    have p3 := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 21 * k ≤ 42 * (k-1) by omega))
    omega
  -- the landing radius `l`
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ k := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; exact Nat.pow_pos (by decide)
  rw [← hK] at Pk
  have Lk : 32 * (b * b * (K * 2 ^ k)) ≤ ball c k r := by
    rw [← hK]; refine Nat.le_trans ?_ Pk
    have := Nat.le_mul_of_pos_right (b * b * (K * K)) z1
    omega
  obtain ⟨l, Pl, lowl⟩ := nat_least (fun l => 32 * (b * b * (K * 2 ^ l)) ≤ ball c l r) ⟨k, Lk⟩
  have lk : l ≤ k := Nat.le_of_not_lt fun a => lowl k a Lk
  have LK : 2 ^ l ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by decide) lk
  have l1 : 1 ≤ l := by
    apply Nat.pos_of_ne_zero; intro e; subst e
    rw [b00] at Pl
    have : 1 ≤ b * b * (K * 2 ^ 0) := Nat.mul_pos bbb (Nat.mul_pos K1 (by decide))
    omega
  have lowb : low c l r ≤ 16 * (b * b * (K * K)) := by
    have a := Nat.lt_of_not_le (lowl (l-1) (by omega))
    have i : low c l r ≤ ball c (l-1) r := sites_mono fun u i => by omega
    have e : 2 ^ l = 2 * 2 ^ (l-1) := by
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l-1, by omega⟩
      rw [Nat.pow_succ, Nat.add_sub_cancel]; omega
    have f : b * b * (K * 2 ^ l) = 2 * (b * b * (K * 2 ^ (l-1))) := by rw [e]; ac_rfl
    have m := Nat.mul_le_mul_left (b * b) (Nat.mul_le_mul_left K LK)
    omega
  -- how many deliveries are needed
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * K * 2 ^ l := ⟨_, rfl⟩
  obtain ⟨q1, q2⟩ := k2 hq hb
  have KL : K * 2 ^ l ≤ K * K := Nat.mul_le_mul_left K LK
  have qK : q ≤ 2 * (K * K) := by rw [hq, Nat.mul_assoc]; omega
  have rooml : 8 * ((D+1) * (q * (2 * D))) ≤ ball c l r := by rw [hb]; omega
  have roomk : 8 * ((D+1) * (q * (2 * D))) ≤ ball c k r := by
    rw [hb]; rw [← hK] at Lk
    have := Nat.mul_le_mul_left (b * b) KL
    omega
  have E21 : K * K ≤ 2 ^ (21 * k) := by
    rw [hK, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have qz : q * (2 * D) ≤ z := by
    have := Nat.mul_le_mul_left b (Nat.le_trans KL E21)
    omega
  -- background and tokens
  obtain ⟨g0, g0l, g0m⟩ := trim (G := G) (fun v => B v / 2) z (Nat.le_of_lt above)
  let H0 : Board V := fun v => B v - g0 v * 2
  have z0 : sites G (fun v => B v = 0) = z := by rw [hz]; exact (Cut.zeros G B).symm
  have ζ2 : sites G (fun v => H0 v = 0) ≤ 2 * z := by
    have a : sites G (fun v => 1 ≤ g0 v) ≤ z := by
      rw [← g0m]; unfold sites mass
      refine total_le_total fun v _ => ?_
      split
      · assumption
      · exact Nat.zero_le _
    refine Nat.le_trans (Nat.le_trans (sites_mono (q := fun v => B v = 0 ∨ 1 ≤ g0 v) fun v e => ?_) (sites_or _ _)) (by omega)
    by_cases i : 1 ≤ g0 v
    · exact .inr i
    · left; have : B v - g0 v * 2 = 0 := e
      omega
  have cov0 : CoversDist G B (addBoard H0 (scale (2 ^ 1) g0)) := cle fun v => by
    show B v - g0 v * 2 + g0 v * 2 ≤ B v
    have : g0 v ≤ B v / 2 := g0l v
    omega
  -- symmetry and the target
  have rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d := fun v => ⟨_, le v r, (Prepub.Demand.metric c v r).1⟩
  obtain ⟨S, h, h0, aut, bal⟩ := balanced tr
  obtain ⟨p, rt⟩ := routes rad
  have Pk' : 48 * (b * b * (K * K) * z) ≤ ball c k r := Pk
  obtain ⟨t, tk, tg, ti⟩ := pick (p := p) (D := D) (l := l) (i := l) bal h0 c tr (fun v => H0 v = 0)
    (by rw [hb]; exact k3 b2 K1 z1 ζ2 lowb Pk') r
  have close : ∀ {j : Nat} {g : Board V}, CoversDist G B (addBoard H0 (scale (2 ^ j) g)) →
      ¬ ∀ (F : V → Prop) (g' : Board V), sites G F ≤ q * (2 * D) → (∀ w, g' w ≤ g w) → mass G g < mass G g' + q →
      ∃ w, 1 ≤ g' w ∧ 4 * blk c S r p D j (fun v => H0 v = 0 ∨ F v) w ≤ G.order * (h * ball c j r) := fun cv src =>
    bad (finish bal h0 aut rt c tr (k := k) (by rw [hq, hK]; exact Nat.le_refl _) cv tk tg ti rooml src)
  -- at every scale half of the tokens or more cannot be spread
  have pw : ∀ j, 16 ^ j * 64 ^ j = 2 ^ (10 * j) := fun j => by
    rw [← Nat.mul_pow, show 16 * 64 = 2 ^ 10 from rfl, ← Nat.pow_mul]
  have up : ∀ j, j ≤ 2 * k → 2 ^ (10 * j) * 2 ≤ 2 ^ (21 * k) := fun j l => by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have clump : ∀ {j : Nat} {g : Board V}, 1 ≤ j → j < 2 * k → z ≤ 16 ^ j * mass G g → ∀ g1 : Board V,
      mass G g ≤ 2 * mass G g1 → (∀ A : Board V, CoversDist G B (addBoard H0 (addBoard (scale (2 ^ j) g1) A)) →
      ∃ x, 64 ^ j ≤ total G.verts fun w => if dst c w x ≤ j then g1 w else 0) := by
    intro j g j1 jk zg g1 half A cv
    apply Classical.byContradiction; intro no
    refine close (g := g1) (j := j) (Odd.covers_trans cv (cle fun v => by unfold addBoard; omega))
      (spread bal h0 c (θ := 64 ^ j) (fun x => Nat.le_of_lt (Nat.lt_of_not_le fun a => no ⟨x, a⟩)) ?_)
    rw [hb]
    have j16 : 0 < 16 ^ j := Nat.pow_pos (by decide)
    refine k1 (z := z) (m := mass G g) (J1 := 16 ^ j) zg ?_ half ?_ ?_ (by omega)
      (Nat.mul_pos j16 (Nat.pow_pos (by decide))) ?_
    · have := ζ2; omega
    · have a : 16 ^ j * (4 * q) ≤ 16 ^ j * mass G g := by
        refine Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left _ (show 4 * q ≤ 8 * (K * K) by omega)) ?_) zg
        have e : 16 ^ j * (8 * (K * K)) ≤ 2 ^ (21 * k) := by
          rw [hK, show 16 = 2 ^ 4 from rfl, show 8 = 2 ^ 3 from rfl, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ (21 * k) ≤ b * 2 ^ (21 * k) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact Nat.le_of_mul_le_mul_left a j16
    · exact Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at zg; omega
    · refine Nat.le_trans ?_ (grow j j1 (by omega))
      rw [pw, hb, Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ bbb) (Nat.pow_le_pow_right (by decide) (by omega)))
  -- merging doubles the scale
  have stage : ∀ {j : Nat}, 1 ≤ j → j < 2 * k → (∃ g, z ≤ 16 ^ j * mass G g ∧ CoversDist G B (addBoard H0 (scale (2 ^ j) g))) →
      ∃ g, z ≤ 16 ^ (2 * j) * mass G g ∧ CoversDist G B (addBoard H0 (scale (2 ^ (2 * j)) g)) := by
    rintro j j1 jk ⟨g, zg, cv⟩
    obtain ⟨m, hm⟩ : ∃ m, m = mass G g := ⟨_, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, i = m / (2 * 64 ^ j) := ⟨_, rfl⟩
    have pos : 0 < 2 * 64 ^ j := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have il : i * (2 * 64 ^ j) ≤ m := by rw [hi]; exact Nat.div_mul_le_self _ _
    have iu : m < (i + 1) * (2 * 64 ^ j) := by rw [hi, Nat.mul_comm]; exact Nat.lt_mul_div_succ m pos
    have j16 : 0 < 16 ^ j := Nat.pow_pos (by decide)
    have enough : 2 * 64 ^ j ≤ m := by
      refine Nat.le_of_mul_le_mul_left (show 16 ^ j * (2 * 64 ^ j) ≤ 16 ^ j * m from ?_) j16
      rw [Nat.mul_left_comm, pw, hm]
      have := up j (by omega)
      have : 2 ^ (21 * k) ≤ b * 2 ^ (21 * k) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have i1 : 1 ≤ i := by rw [hi]; exact (Nat.one_le_div_iff pos).mpr enough
    obtain ⟨g', a, cv', am, _⟩ := clusters c cv (clump j1 jk zg) i (by rw [← hm, Nat.mul_left_comm]; exact il)
    refine ⟨scale (16 ^ j) a, ?_, Odd.covers_trans cv' (cle fun v => ?_)⟩
    · have e : mass G (scale (16 ^ j) a) = i * 16 ^ j := by unfold mass scale; rw [scale_right]; exact congrArg (· * _) am
      rw [e]
      have a1 : m ≤ 4 * (i * 64 ^ j) := by
        rw [Nat.add_mul] at iu
        have : 1 * 64 ^ j ≤ i * 64 ^ j := Nat.mul_le_mul_right _ i1
        have e2 : i * (2 * 64 ^ j) = 2 * (i * 64 ^ j) := Nat.mul_left_comm _ _ _
        omega
      have a2 : z ≤ 16 ^ j * (4 * (i * 64 ^ j)) := Nat.le_trans zg (Nat.mul_le_mul_left _ (by rw [← hm]; exact a1))
      refine Nat.le_trans a2 ?_
      have e3 : 4 ≤ 4 ^ j := Nat.pow_le_pow_right (show 0 < 4 by decide) j1
      have e4 : 16 ^ (2 * j) = 4 ^ j * 64 ^ j := by
        rw [← Nat.mul_pow, Nat.pow_mul]
      rw [e4, show 4 ^ j * 64 ^ j * (i * 16 ^ j) = 4 ^ j * (16 ^ j * (i * 64 ^ j)) by ac_rfl, Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ e3
    · show H0 v + a v * 16 ^ j * 2 ^ (2 * j) ≤ H0 v + (g' v * 2 ^ j + a v * 64 ^ j)
      rw [Nat.mul_assoc, show 16 ^ j * 2 ^ (2 * j) = 64 ^ j by rw [Nat.pow_mul, ← Nat.mul_pow]]
      omega
  have climb : ∀ s, 2 ^ s < 2 * k → ∃ g, z ≤ 16 ^ (2 ^ s) * mass G g ∧ CoversDist G B (addBoard H0 (scale (2 ^ (2 ^ s)) g)) := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨g0, by rw [g0m]; exact Nat.le_mul_of_pos_left _ (by decide), cov0⟩
    | succ s ih =>
      intro lt
      have e : 2 ^ (s+1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
      have o : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
      rw [e] at lt ⊢
      exact stage o (by omega) (ih (by omega))
  -- the last scale gives one large pile
  obtain ⟨s, sk, lows⟩ := nat_least (fun s => k ≤ 2 ^ s) ⟨k, Nat.le_of_lt Nat.lt_two_pow_self⟩
  have s2k : 2 ^ s < 2 * k := by
    rcases s with _ | s
    · show 1 < 2 * k; omega
    · have := lows s (by omega)
      rw [Nat.pow_succ]; omega
  obtain ⟨g, zg, cv⟩ := climb s s2k
  obtain ⟨x, hx⟩ := clump (Nat.pow_pos (by decide)) s2k zg g (by omega) (fun _ => 0)
    (Odd.covers_trans cv (cle fun v => Nat.le_refl _))
  obtain ⟨g', _, _, cm⟩ := merge c _ g hx
  obtain ⟨y, yk, yg, _⟩ := pick (p := p) (D := D) (k := k) (l := k) (i := 0) bal h0 c tr (fun v => H0 v = 0)
    (by rw [hb]
        have : low c 0 r = 0 := total_zero_of_all_zero fun v _ => by simp
        exact k3 b2 K1 z1 ζ2 (by rw [this]; exact Nat.zero_le _) Pk') x
  have pile : q * 2 ^ k * 2 ^ k ≤ 64 ^ 2 ^ s := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) sk)
    rw [← hK, Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ qK) ?_
    rw [hK, show 64 = 2 ^ 6 from rfl, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine close (g := single y q) (j := k) ?_ fun F g' sf gl gm => heap bal c roomk yg F g' sf gl gm
  refine Odd.covers_trans cv (Odd.covers_trans (coversDist_add G (cle (A := H0) fun _ => Nat.le_refl _) cm) ?_)
  refine Odd.covers_trans (cle (B := addBoard H0 (single x (q * 2 ^ k * 2 ^ k))) fun v => ?_)
    (Odd.covers_trans (coversDist_add G (cle (A := H0) fun _ => Nat.le_refl _) (hop c yk (q * 2 ^ k))) (cle fun v => ?_))
  · show H0 v + (if v = x then q * 2 ^ k * 2 ^ k else 0) ≤ H0 v + (scale (2 ^ 2 ^ s) g' v + if v = x then 64 ^ 2 ^ s else 0)
    refine Nat.add_le_add_left ?_ _
    split
    · exact Nat.le_trans pile (Nat.le_add_left _ _)
    · exact Nat.zero_le _
  · show H0 v + (if v = y then q else 0) * 2 ^ k ≤ H0 v + (if v = y then q * 2 ^ k else 0)
    split
    · exact Nat.le_refl _
    · rw [Nat.zero_mul]; exact Nat.le_refl _
end Pile
#print axioms Pile.compact
