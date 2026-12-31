import SevenQuintGate

/-! # Three arrivals at the gate give two pebbles at `r`

    `outlet_one`: the gate `w` with four pebbles and a unit in `C` bring two pebbles to `r`, or one site of `C` and one
    site beyond the gate close them in.
    `outlet`: three regions `C 0, C 1, C 2` hang at `w`, each with its own door. For one of them the first case holds:
    otherwise three pairs, one in each region, lose against `w`, the three doors and one more site. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

theorem total_three {f : V → Nat} {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : f a + f b + f c ≤ total G.verts f := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  rw [← t a (f a), ← t b (f b), ← t c (f c), ← total_add, ← total_add]
  refine total_le_total fun v _ => ?_
  by_cases x : v = a
  · subst x; simp [ab, ac]
  · by_cases y : v = b
    · subst y; simp [x, bc]
    · by_cases z : v = c
      · subst z; simp [x, y]
      · simp [x, y, z]

theorem total_pair {f : V → Nat} {a b : V} (ab : a ≠ b) : f a + f b ≤ total G.verts f := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  rw [← t a (f a), ← t b (f b), ← total_add]
  refine total_le_total fun v _ => ?_
  by_cases x : v = a
  · subst x; simp [ab]
  · by_cases y : v = b
    · subst y; simp [x]
    · simp [x, y]

open Classical in
theorem outlet_one {T C : V → Prop} {w d x : V} (dr : G.adj d r) (wr : w ≠ r) (wd : w ≠ d) (hx : C x)
    (nC : ∀ v, C v → v ≠ r ∧ v ≠ w ∧ v ≠ d ∧ ¬ T v) (nT : ∀ v, T v → v ≠ r ∧ v ≠ w ∧ v ≠ d)
    (lane : Way G T r w) (loop : Way G C d w) (own : Way G C d x) :
    Can G (onSet (fun v => T v ∨ C v) ⊞ single w 4 ⊞ single x 2) (single r 2) ∨
    ∃ (X : V → Prop) (s c : V), X w ∧ X x ∧ ¬ X r ∧ ¬ X d ∧ T s ∧ ¬ X s ∧ C c ∧ ¬ X c ∧
      ∀ a b, X a → G.adj a b → ¬ X b → (T b ∨ C b ∨ b = r ∨ b = d) → b = s ∨ b = c := by
  have d_r : d ≠ r := fun e => G.irrefl _ (e ▸ dr)
  have xw : x ≠ w := (nC x hx).2.1
  let sup : V → Nat := single w 2 ⊞ single x 1
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  obtain ⟨Pa, hPa⟩ : ∃ Pa : V → Prop, ∀ v, Pa v ↔ T v ∨ C v := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Sk, hSk⟩ : ∃ Sk : V → Prop, ∀ v, Sk v ↔ v = r ∨ v = d := ⟨_, fun _ => Iff.rfl⟩
  have Skr : Sk r := (hSk r).2 (.inl rfl)
  have Skd : Sk d := (hSk d).2 (.inr rfl)
  have sup0 : ∀ v, Sk v → sup v = 0 := by
    intro v h
    rcases (hSk v).1 h with e | e
    · rw [e]; simp [sup, addBoard, single, wr.symm, (nC x hx).1.symm]
    · rw [e]; simp [sup, addBoard, single, wd.symm, (nC x hx).2.2.1.symm]
  rcases menger_cap (G := G) sup (fun _ => 2) Pa Sk 3 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨X, no, few⟩
  · left
    have hB : ∀ v, ¬ Sk v → (if Pa v then 1 else 0) + 2 * sup v ≤ (onSet (fun v => T v ∨ C v) ⊞ single w 4 ⊞ single x 2) v := fun v _ => by
      have t1 : single w 4 v = 2 * single w 2 v := by simp only [single]; split <;> rfl
      have t2 : single x 2 v = 2 * single x 1 v := by simp only [single]; split <;> rfl
      simp only [sup, addBoard, onSet, t1, t2]
      by_cases o : T v ∨ C v
      · simp only [if_pos o, if_pos ((hPa v).2 o)]; omega
      · simp only [if_neg o, if_neg (fun h => o ((hPa v).1 h))]; omega
    have s : total G.verts (fun v => if Sk v then into G m v else 0) = into G m r + into G m d := by
      rw [← t r (into G m r), ← t d (into G m d), ← total_add]
      refine total_congr fun v _ => ?_
      by_cases a : v = r
      · rw [a, if_pos Skr, if_pos rfl, if_neg d_r.symm]; rfl
      · by_cases b : v = d
        · rw [b, if_pos Skd, if_neg d_r, if_pos rfl]; exact (Nat.zero_add _).symm
        · rw [if_neg (fun h => ((hSk v).1 h).elim a b), if_neg a, if_neg b]
    have hit' : into G m r + into G m d = 3 := by rw [← s]; exact hit
    have c1 := cap r Skr; have c2 := cap d Skd
    have cn := (can_of_menger_cap (Sink := Sk) adj stop bal hB).less (U := single r (into G m r) ⊞ single d (into G m d)) fun v => by
      by_cases a : v = r
      · rw [a]; simp only [if_pos Skr, addBoard, single, if_true, if_neg d_r.symm]; omega
      · by_cases b : v = d
        · rw [b]; simp only [if_pos Skd, addBoard, single, if_true, if_neg d_r]; omega
        · simp only [addBoard, single, if_neg a, if_neg b]; exact Nat.zero_le _
    have fin : ∀ p q, p + q = 3 → p ≤ 2 → q ≤ 2 → Can G (single r p ⊞ single d q) (single r 2) := fun p q e l1 l2 => by
      by_cases k : p = 2
      · subst k; exact (Can.refl (single r 2)).more fun v => by simp only [addBoard]; omega
      · have p1 : p = 1 := by omega
        have q2 : q = 2 := by omega
        subst p1; subst q2
        exact ((Can.refl (single r 1)).add (Can.move dr)).less fun v => by simp only [addBoard, single]; split <;> omega
    exact cn.trans (fin _ _ hit' c1 c2)
  · right
    let f : V → Nat := fun b => if ¬ X b ∧ ∃ u, X u ∧ G.adj u b then (if Sk b then 2 else if Pa b then 1 else 0) else 0
    have few' : total G.verts (fun v => if ¬ X v then sup v else 0) + total G.verts f < 3 := few
    have fs : ∀ b, ¬ X b → (∃ u, X u ∧ G.adj u b) → (b = r ∨ b = d) → f b = 2 := fun b h1 h2 h3 => by
      simp only [f]; rw [if_pos ⟨h1, h2⟩, if_pos ((hSk b).2 h3)]
    have fp : ∀ b, ¬ X b → (∃ u, X u ∧ G.adj u b) → (T b ∨ C b ∨ b = r ∨ b = d) → 1 ≤ f b := fun b h1 h2 h3 => by
      by_cases k : b = r ∨ b = d
      · rw [fs b h1 h2 k]; decide
      · have h4 : T b ∨ C b := by
          rcases h3 with h | h | h
          · exact .inl h
          · exact .inr h
          · exact absurd h k
        simp only [f]; rw [if_pos ⟨h1, h2⟩, if_neg (fun h => k ((hSk b).1 h)), if_pos ((hPa b).2 h4)]; exact Nat.le_refl _
    have su : (if X w then 0 else 2) + (if X x then 0 else 1) ≤ total G.verts (fun v => if ¬ X v then sup v else 0) := by
      have := total_pair (G := G) (f := fun v => if ¬ X v then sup v else 0) xw.symm
      refine Nat.le_trans ?_ this
      have e1 : sup w = 2 := by simp [sup, addBoard, single, xw.symm]
      have e2 : sup x = 1 := by simp [sup, addBoard, single, xw]
      by_cases a : X w <;> by_cases b : X x <;> simp [a, b, e1, e2]
    have nr : ¬ X r := fun h => no r h Skr
    have nd : ¬ X d := fun h => no d h Skd
    have xwX : X w := Classical.byContradiction fun h => by
      rw [if_neg h] at su
      by_cases k : X x
      · obtain ⟨z, hz, hz', u, hu, uz⟩ := way_exit nd k own
        have := fp z hz ⟨u, hu, uz⟩ (hz'.elim (fun e => .inr (.inr (.inr e))) fun e => .inr (.inl e))
        have := le_total_of_mem (f := f) (G.complete z); omega
      · rw [if_neg k] at su; omega
    obtain ⟨s, hs, hs', us, hus, us'⟩ := way_exit nr xwX lane
    obtain ⟨c, hc, hc', uc, huc, uc'⟩ := way_exit nd xwX loop
    have sc : s ≠ c := by
      rintro rfl
      rcases hs' with e | e <;> rcases hc' with e' | e'
      · exact d_r (e'.symm.trans e)
      · exact (nC _ e').1 e
      · exact (nT _ e).2.2 e'
      · exact (nC _ e').2.2.2 e
    have f1 := fp s hs ⟨us, hus, us'⟩ (hs'.elim (fun e => .inr (.inr (.inl e))) .inl)
    have f2 := fp c hc ⟨uc, huc, uc'⟩ (hc'.elim (fun e => .inr (.inr (.inr e))) fun e => .inr (.inl e))
    have f3 := total_pair (G := G) (f := f) sc
    have xxX : X x := Classical.byContradiction fun h => by rw [if_neg h] at su; omega
    have Ts : T s := hs'.resolve_left fun e => by have := fs s hs ⟨us, hus, us'⟩ (.inl e); omega
    have Cc : C c := hc'.resolve_left fun e => by have := fs c hc ⟨uc, huc, uc'⟩ (.inr e); omega
    refine ⟨X, s, c, xwX, xxX, nr, nd, Ts, hs, Cc, hc, fun a b ha ab nb hb => Classical.byContradiction fun k => ?_⟩
    have f4 := fp b nb ⟨a, ha, ab⟩ hb
    have := total_three (G := G) (f := f) sc (fun e => k (.inl e.symm)) (fun e => k (.inr e.symm))
    omega

theorem start_le4 {f : V → Nat} {a b c e : V} {n m l p N : Nat} (h : ∀ v, f v ≤ (if v = a then n else 0) + (if v = b then m else 0) +
    (if v = c then l else 0) + (if v = e then p else 0)) (k : n + m + l + p ≤ N) : total G.verts f ≤ N := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  refine Nat.le_trans (total_le_total fun v _ => h v) ?_
  rw [total_add, total_add, total_add, t, t, t, t]; exact k

/-- **Outlet.** -/
theorem outlet (up : UpN G r) {T : V → Prop} {C : Fin 3 → V → Prop} {d x : Fin 3 → V} {w : V} (dr : ∀ i, G.adj (d i) r)
    (hx : ∀ i, C i (x i)) (wr : w ≠ r) (wd : ∀ j, w ≠ d j) (dd : ∀ i j, d i = d j → i = j)
    (nC : ∀ i v, C i v → v ≠ r ∧ v ≠ w ∧ (∀ j, v ≠ d j) ∧ ¬ T v ∧ ∀ j, C j v → j = i)
    (nT : ∀ v, T v → v ≠ r ∧ v ≠ w ∧ ∀ j, v ≠ d j)
    (exC : ∀ i a b, C i a → G.adj a b → C i b ∨ b = w ∨ b = d i)
    (exT : ∀ a b, T a → G.adj a b → T b ∨ b = w ∨ b = r ∨ ∃ j, b = d j)
    (exw : ∀ b, G.adj w b → T b ∨ (∃ i, C i b) ∨ b = r ∨ ∃ j, b = d j)
    (lane : Way G T r w) (loop : ∀ i, Way G (C i) (d i) w) (own : ∀ i, Way G (C i) (d i) (x i)) :
    ∃ i, Can G (onSet (fun v => T v ∨ C i v) ⊞ single w 4 ⊞ single (x i) 2) (single r 2) := by
  classical
  refine Classical.byContradiction fun bad => ?_
  have neck : ∀ i, ∃ (X : V → Prop) (s c : V), X w ∧ X (x i) ∧ ¬ X r ∧ ¬ X (d i) ∧ T s ∧ ¬ X s ∧ C i c ∧ ¬ X c ∧
      ∀ a b, X a → G.adj a b → ¬ X b → (T b ∨ C i b ∨ b = r ∨ b = d i) → b = s ∨ b = c := fun i =>
    (outlet_one (dr i) wr (wd i) (hx i) (fun v h => ⟨(nC i v h).1, (nC i v h).2.1, (nC i v h).2.2.1 i, (nC i v h).2.2.2.1⟩)
      (fun v h => ⟨(nT v h).1, (nT v h).2.1, (nT v h).2.2 i⟩) lane (loop i) (own i)).resolve_left fun h => bad ⟨i, h⟩
  obtain ⟨X, h1⟩ := Classical.skolem.1 neck
  obtain ⟨s, h2⟩ := Classical.skolem.1 h1
  obtain ⟨c, h3⟩ := Classical.skolem.1 h2
  have Xw := fun i => (h3 i).1
  have Xx := fun i => (h3 i).2.1
  have Xr := fun i => (h3 i).2.2.1
  have Xd := fun i => (h3 i).2.2.2.1
  have Ts := fun i => (h3 i).2.2.2.2.1
  have Xs := fun i => (h3 i).2.2.2.2.2.1
  have Cc := fun i => (h3 i).2.2.2.2.2.2.1
  have Xc := fun i => (h3 i).2.2.2.2.2.2.2.1
  have eX := fun i => (h3 i).2.2.2.2.2.2.2.2
  -- an exit of `X i` in `T` is `s i`
  have eT : ∀ i a b, X i a → G.adj a b → T b → X i b ∨ b = s i := fun i a b ha ab tb => by
    by_cases xb : X i b
    · exact .inl xb
    · rcases eX i a b ha ab xb (.inl tb) with e | e
      · exact .inr e
      · exact absurd tb (nC i b (e ▸ Cc i)).2.2.2.1
  have eC : ∀ i a b, X i a → G.adj a b → C i b → X i b ∨ b = c i := fun i a b ha ab cb => by
    by_cases xb : X i b
    · exact .inl xb
    · rcases eX i a b ha ab xb (.inr (.inl cb)) with e | e
      · exact absurd (e ▸ Ts i) (nC i b cb).2.2.2.1
      · exact .inr e
  have eR : ∀ i a, X i a → ¬ G.adj a r := fun i a ha ab => by
    rcases eX i a r ha ab (Xr i) (.inr (.inr (.inl rfl))) with e | e
    · exact (nT _ (Ts i)).1 e.symm
    · exact (nC i _ (Cc i)).1 e.symm
  have eD : ∀ i a, X i a → ¬ G.adj a (d i) := fun i a ha ab => by
    rcases eX i a _ ha ab (Xd i) (.inr (.inr (.inr rfl))) with e | e
    · exact (nT _ (Ts i)).2.2 i e.symm
    · exact (nC i _ (Cc i)).2.2.1 i e.symm
  -- two different cut sites cannot lie behind each other
  have cross : ∀ i j, X i (s j) → X j (s i) → False := fun i j h h' => by
    obtain ⟨z, hz, hz', u, hu, uz⟩ := way_exit (R := fun v => X i v ∨ X j v) (fun h => h.elim (Xr i) (Xr j)) (.inl (Xw i)) lane
    have tz : T z := hz'.resolve_left fun e => by
      rcases hu with hu | hu
      · exact eR i u hu (e ▸ uz)
      · exact eR j u hu (e ▸ uz)
    rcases hu with hu | hu
    · rcases eT i u z hu uz tz with k | k
      · exact hz (.inl k)
      · exact hz (.inr (k ▸ h'))
    · rcases eT j u z hu uz tz with k | k
      · exact hz (.inr k)
      · exact hz (.inl (k ▸ h))
  obtain ⟨M, hM⟩ : ∃ M : V → Prop, ∀ v, M v ↔ ∃ z, G.adj w z ∧ Join G (fun v => T v ∧ ∀ i, v ≠ s i) z v := ⟨_, fun _ => Iff.rfl⟩
  have MT : ∀ v, M v → T v ∧ ∀ i, v ≠ s i := fun v h => by obtain ⟨z, _, j⟩ := (hM v).1 h; exact j.last
  have MX : ∀ i v, M v → X i v := fun i v h => by
    obtain ⟨z, wz, j⟩ := (hM v).1 h
    induction j with
    | refl p => exact (eT i w z (Xw i) wz p.1).resolve_right (p.2 i)
    | @tail a b ja ab p ih => exact (eT i a b (ih ((hM a).2 ⟨z, wz, ja⟩)) ab p.1).resolve_right (p.2 i)
  have baseX : ∀ i a, (a = w ∨ M a) → X i a := fun i a h => h.elim (fun e => e ▸ Xw i) (MX i a)
  have grow : ∀ a b, (a = w ∨ M a) → G.adj a b → T b → (∀ i, b ≠ s i) → M b := fun a b h ab tb nb => by
    rcases h with e | h
    · exact (hM b).2 ⟨b, e ▸ ab, .refl ⟨tb, nb⟩⟩
    · obtain ⟨z, wz, j⟩ := (hM a).1 h
      exact (hM b).2 ⟨z, wz, j.tail ab ⟨tb, nb⟩⟩
  have same : ∀ i j a b, (a = w ∨ M a) → G.adj a (s i) → (b = w ∨ M b) → G.adj b (s j) → s i = s j := fun i j a b ha ai hb bj => by
    rcases eT j a (s i) (baseX j a ha) ai (Ts i) with k | k
    · rcases eT i b (s j) (baseX i b hb) bj (Ts j) with l | l
      · exact (cross i j l k).elim
      · exact l.symm
    · exact k
  obtain ⟨s₀, Ts₀, Ms₀, only⟩ : ∃ s₀, T s₀ ∧ ¬ M s₀ ∧ ∀ i a, (a = w ∨ M a) → G.adj a (s i) → s i = s₀ := by
    by_cases h : ∃ i a, (a = w ∨ M a) ∧ G.adj a (s i)
    · obtain ⟨i, a, ha, ai⟩ := h
      exact ⟨s i, Ts i, fun h => (MT _ h).2 i rfl, fun j b hb bj => same j i b a hb bj ha ai⟩
    · exact ⟨s 0, Ts 0, fun h => (MT _ h).2 0 rfl, fun j b hb bj => absurd ⟨j, b, hb, bj⟩ h⟩
  have step : ∀ a b, (a = w ∨ M a) → G.adj a b → T b → M b ∨ b = s₀ := fun a b h ab tb => by
    by_cases k : ∃ i, b = s i
    · obtain ⟨i, e⟩ := k; subst e; exact .inr (only i a h ab)
    · exact .inl (grow a b h ab tb fun i e => k ⟨i, e⟩)
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have CM : ∀ i v, C i v → ¬ M v := fun i v h k => (nC i v h).2.2.2.1 (MT v k).1
  have Mw : ¬ M w := fun h => (nT _ (MT _ h).1).2.1 rfl
  have xx : ∀ i j, x i = x j → i = j := fun i j e => (nC j (x j) (hx j)).2.2.2.2 i (e ▸ hx i)
  -- the board
  let Z : V → Prop := fun v => v = w ∨ v = s₀ ∨ v = d 0 ∨ v = d 1 ∨ v = d 2
  have d_r : ∀ i, d i ≠ r := fun i e => G.irrefl _ (e ▸ dr i)
  have zr : ¬ Z r := by
    rintro (e | e | e | e | e)
    · exact wr e.symm
    · exact (nT _ Ts₀).1 e.symm
    · exact d_r _ e.symm
    · exact d_r _ e.symm
    · exact d_r _ e.symm
  have few : sites G Z ≤ 5 := Nat.le_trans (sites_mono fun v h => by simpa using h) (sites_list (G := G) [w, s₀, d 0, d 1, d 2])
  have Zd : ∀ i, Z (d i) := fun i => by
    rcases all i with e | e | e <;> subst e
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  let U : Board V := single (x 0) 1 ⊞ single (x 1) 1 ⊞ single (x 2) 1
  let L : Board V := fun v => (if v = r ∨ Z v then 0 else 1) + 2 * U v
  have win : Solves G L r := by
    have h0 := upN_barrier up U Z zr (by
      have : mass G U = 3 := by simp only [U, mass_add, mass_single]
      omega)
    refine Eq.mp (congrArg (fun B => Solves G B r) ?_) h0
    funext v; simp only [L]; by_cases h : v = r ∨ Z v <;> simp [h]
  have x01 : x 0 ≠ x 1 := fun e => absurd (xx _ _ e) (by decide)
  have x02 : x 0 ≠ x 2 := fun e => absurd (xx _ _ e) (by decide)
  have x12 : x 1 ≠ x 2 := fun e => absurd (xx _ _ e) (by decide)
  have Lx : ∀ i, L (x i) ≤ 3 := fun i => by
    have : U (x i) = 1 := by
      rcases all i with e | e | e <;> subst e <;> simp [U, addBoard, single, x01, x02, x12, x01.symm, x02.symm, x12.symm]
    simp only [L, this]; split <;> omega
  have L1 : ∀ v, (∀ i, v ≠ x i) → L v = if v = r ∨ Z v then 0 else 1 := fun v h => by
    have : U v = 0 := by simp [U, addBoard, single, h 0, h 1, h 2]
    simp only [L, this]; omega
  have L1' : ∀ v, (∀ i, v ≠ x i) → L v ≤ 1 := fun v h => by rw [L1 v h]; split <;> omega
  have L0 : ∀ v, (∀ i, v ≠ x i) → Z v → L v = 0 := fun v h z => by rw [L1 v h, if_pos (Or.inr z)]
  have wx : ∀ i, w ≠ x i := fun i e => (nC i _ (hx i)).2.1 e.symm
  have sx : ∀ i, s₀ ≠ x i := fun i e => (nC i _ (hx i)).2.2.2.1 (e ▸ Ts₀)
  have dx : ∀ j i, d j ≠ x i := fun j i e => (nC i _ (hx i)).2.2.1 j e.symm
  let ks : V → Nat := fun v => if v = s₀ then 4 else if v = w then 2 else if M v then 3 else if ∃ i, C i v then 1 else 0
  let kd : Fin 3 → V → Nat := fun i v => if v = d i then 6 else if v = w then 2 else if v = c i then 4 else
    if C i v then (if X i v then 3 else 5) else if M v ∨ ∃ j, C j v then 1 else 0
  have ksC : ∀ i v, C i v → ks v = 1 := fun i v h => by
    simp only [ks]
    rw [if_neg (show ¬ v = s₀ from fun e => (nC i v h).2.2.2.1 (e ▸ Ts₀)), if_neg (nC i v h).2.1, if_neg (CM i v h), if_pos ⟨i, h⟩]
  have ksw : ks w = 2 := by simp only [ks]; rw [if_neg (fun e => (nT _ Ts₀).2.1 e.symm), if_pos trivial]
  have ksM : ∀ v, M v → ks v = 3 := fun v h => by
    simp only [ks]; rw [if_neg (show ¬ v = s₀ from fun e => Ms₀ (e ▸ h)), if_neg (show ¬ v = w from fun e => Mw (e ▸ h)), if_pos h]
  have ksd : ∀ j, ks (d j) = 0 := fun j => by
    simp only [ks]
    rw [if_neg (fun e => (nT _ Ts₀).2.2 j e.symm), if_neg (wd j).symm, if_neg (fun h => (nT _ (MT _ h).1).2.2 j rfl),
      if_neg (fun ⟨i, h⟩ => (nC i _ h).2.2.1 j rfl)]
  have gs : ∀ v, gain (ks v) ≤ 2 := fun v => by simp only [ks]; split; decide; split; decide; split; decide; split <;> decide
  have kdw : ∀ i, kd i w = 2 := fun i => by simp only [kd]; rw [if_neg (wd i), if_pos trivial]
  have kdc : ∀ i, kd i (c i) = 4 := fun i => by
    simp only [kd]; rw [if_neg ((nC i _ (Cc i)).2.2.1 i), if_neg (nC i _ (Cc i)).2.1, if_pos trivial]
  have kdA : ∀ i v, C i v → X i v → kd i v = 3 := fun i v h k => by
    simp only [kd]; rw [if_neg ((nC i _ h).2.2.1 i), if_neg (nC i _ h).2.1, if_neg (show ¬ v = c i from fun e => Xc i (e ▸ k)), if_pos h, if_pos k]
  have kdB : ∀ i v, C i v → ¬ X i v → v ≠ c i → kd i v = 5 := fun i v h k n => by
    simp only [kd]; rw [if_neg ((nC i _ h).2.2.1 i), if_neg (nC i _ h).2.1, if_neg n, if_pos h, if_neg k]
  have kdj : ∀ i j v, C j v → j ≠ i → kd i v = 1 := fun i j v h k => by
    have nc : ¬ C i v := fun h' => k ((nC i v h').2.2.2.2 j h)
    simp only [kd]; rw [if_neg ((nC j _ h).2.2.1 i), if_neg (nC j _ h).2.1, if_neg (show ¬ v = c i from fun e => nc (e ▸ Cc i)), if_neg nc, if_pos (Or.inr ⟨j, h⟩)]
  have kdM : ∀ i v, M v → kd i v = 1 := fun i v h => by
    have tv := (MT v h).1
    have nc : ¬ C i v := fun h' => CM i v h' h
    simp only [kd]; rw [if_neg ((nT _ tv).2.2 i), if_neg (nT _ tv).2.1, if_neg (show ¬ v = c i from fun e => nc (e ▸ Cc i)), if_neg nc, if_pos (Or.inl h)]
  have kds : ∀ i, kd i s₀ = 0 := fun i => by
    have nc : ∀ j, ¬ C j s₀ := fun j h => (nC j _ h).2.2.2.1 Ts₀
    simp only [kd]; rw [if_neg ((nT _ Ts₀).2.2 i), if_neg (nT _ Ts₀).2.1, if_neg (show ¬ s₀ = c i from fun e => nc i (e ▸ Cc i)), if_neg (nc i), if_neg (fun h => h.elim Ms₀ fun ⟨j, h⟩ => nc j h)]
  have kdd : ∀ i j, j ≠ i → kd i (d j) = 0 := fun i j k => by
    have nc : ∀ l, ¬ C l (d j) := fun l h => (nC l _ h).2.2.1 j rfl
    simp only [kd]; rw [if_neg (fun e => k (dd _ _ e)), if_neg (wd j).symm, if_neg (show ¬ d j = c i from fun e => nc i (e ▸ Cc i)), if_neg (nc i),
      if_neg (fun h => h.elim (fun h => (nT _ (MT _ h).1).2.2 j rfl) fun ⟨l, h⟩ => nc l h)]
  have gd : ∀ i v, gain (kd i v) ≤ 4 := fun i v => by
    simp only [kd]; split; decide; split; decide; split; decide; split; (split <;> decide); split <;> decide
  let W : V → Prop := fun v => (∃ i, C i v) ∨ v = w ∨ M v
  -- neighbours of `w` and of `M`
  have next : ∀ a b, (a = w ∨ M a) → G.adj a b → M b ∨ b = s₀ ∨ b = w ∨ ∃ i, C i b := fun a b ha ab => by
    have nr : b ≠ r := fun e => eR 0 a (baseX 0 a ha) (e ▸ ab)
    have nd : ∀ j, b ≠ d j := fun j e => eD j a (baseX j a ha) (e ▸ ab)
    have tcase : T b → M b ∨ b = s₀ ∨ b = w ∨ ∃ i, C i b := fun tb => (step a b ha ab tb).imp id .inl
    rcases ha with e | h
    · rcases exw b (e ▸ ab) with k | k | k | ⟨j, k⟩
      · exact tcase k
      · exact .inr (.inr (.inr k))
      · exact absurd k nr
      · exact absurd k (nd j)
    · rcases exT a b (MT a h).1 ab with k | k | k | ⟨j, k⟩
      · exact tcase k
      · exact .inr (.inr (.inl k))
      · exact absurd k nr
      · exact absurd k (nd j)
  have MC : ∀ a b i, M a → G.adj a b → ¬ C i b := fun a b i ha ab hb => by
    rcases exC i b a hb (G.symm ab) with k | k | k
    · exact CM i a k ha
    · exact Mw (k ▸ ha)
    · exact (nT _ (MT _ ha).1).2.2 i k
  refine guard (ι := Option (Fin 3)) (W := W) (k := fun i => i.elim ks kd) (N := fun i => i.elim 3 fun _ => 6) (L := L) ?_ ?_ ?_ ?_ ?_ ?_ win
  · intro i a b wa ab
    cases i with
    | none =>
      show gain (ks b) ≤ loss (ks a)
      rcases wa with ⟨i, h⟩ | e | h
      · rw [ksC i a h]
        rcases exC i a b h ab with k | k | k
        · rw [ksC i b k]; decide
        · rw [k, ksw]; decide
        · rw [k, ksd]; decide
      · rw [e, ksw]; exact gs b
      · rw [ksM a h]; exact gs b
    | some i =>
      show gain (kd i b) ≤ loss (kd i a)
      rcases wa with ⟨j, h⟩ | ha
      · by_cases ji : j = i
        · subst ji
          by_cases xa : X j a
          · rw [kdA j a h xa]
            rcases exC j a b h ab with k | k | k
            · rcases eC j a b xa ab k with l | l
              · rw [kdA j b k l]; decide
              · rw [l, kdc]; decide
            · rw [k, kdw]; decide
            · exact absurd (k ▸ ab) (eD j a xa)
          · by_cases ac : a = c j
            · rw [ac, kdc]; exact gd j b
            · rw [kdB j a h xa ac]; exact gd j b
        · rw [kdj i j a h ji]
          rcases exC j a b h ab with k | k | k
          · rw [kdj i j b k ji]; decide
          · rw [k, kdw]; decide
          · rw [k, kdd i j ji]; decide
      · rcases next a b ha ab with k | k | k | ⟨l, k⟩
        · rw [kdM i b k]; rcases ha with e | h
          · rw [e, kdw]; decide
          · rw [kdM i a h]; decide
        · rw [k, kds]; exact Nat.zero_le _
        · rw [k, kdw]; rcases ha with e | h
          · rw [e, kdw]; decide
          · rw [kdM i a h]; decide
        · rcases ha with e | h
          · rw [e, kdw]
            by_cases li : l = i
            · subst li
              rcases eC l a b (e ▸ Xw l) ab k with m | m
              · rw [kdA l b k m]; decide
              · rw [m, kdc]; decide
            · rw [kdj i l b k li]; decide
          · exact absurd k (MC a b l h ab)
  · intro a b wa ab nb
    rcases wa with ⟨j, h⟩ | ha
    · rcases exC j a b h ab with k | k | k
      · exact absurd (.inl ⟨j, k⟩) nb
      · exact absurd (.inr (.inl k)) nb
      · refine ⟨fun e => d_r j (k.symm.trans e), some j, ?_⟩
        show 6 < wo (kd j b) 2
        have : kd j b = 6 := by simp only [kd]; rw [if_pos k]
        rw [this]; decide
    · rcases next a b ha ab with k | k | k | ⟨l, k⟩
      · exact absurd (.inr (.inr k)) nb
      · refine ⟨fun e => (nT _ Ts₀).1 (k.symm.trans e), none, ?_⟩
        show 3 < wo (ks b) 2
        have : ks b = 4 := by simp only [ks]; rw [if_pos k]
        rw [this]; decide
      · exact absurd (.inr (.inl k)) nb
      · exact absurd (.inl ⟨l, k⟩) nb
  · intro i
    cases i with
    | none =>
      show total G.verts (fun v => wo (ks v) (L v)) ≤ 3
      refine start_le (a := x 0) (b := x 1) (c := x 2) (n := 1) (m := 1) (l := 1) (fun v => ?_) (by omega)
      by_cases h : ∃ i, v = x i
      · obtain ⟨i, e⟩ := h
        have a1 := Lx i
        rw [e, ksC i _ (hx i)]
        have : wo 1 (L (x i)) ≤ 1 := by simp only [wo]; omega
        rcases all i with q | q | q <;> subst q <;> simp only [if_true] <;> omega
      · have nx : ∀ i, v ≠ x i := fun i e => h ⟨i, e⟩
        have a1 := L1' v nx
        have : wo (ks v) (L v) = 0 := by
          by_cases e : v = s₀
          · rw [L0 v nx (.inr (.inl e))]; simp only [wo]; split <;> omega
          · by_cases e' : v = w
            · rw [L0 v nx (.inl e')]; simp only [wo]; split <;> omega
            · simp only [ks]; rw [if_neg e, if_neg e']
              split
              · simp only [wo]; omega
              · split <;> simp only [wo] <;> omega
        rw [this]; exact Nat.zero_le _
    | some i =>
      show total G.verts (fun v => wo (kd i v) (L v)) ≤ 6
      refine start_le4 (a := x 0) (b := x 1) (c := x 2) (e := c i) (n := if i = 0 then 2 else 1) (m := if i = 1 then 2 else 1)
        (l := if i = 2 then 2 else 1) (p := 2) (fun v => ?_) (by rcases all i with q | q | q <;> subst q <;> decide)
      by_cases h : ∃ j, v = x j
      · obtain ⟨j, e⟩ := h
        have a1 := Lx j
        have a2 : wo (kd i (x j)) (L (x j)) ≤ if j = i then 2 else 1 := by
          by_cases q : j = i
          · subst q; rw [kdA j _ (hx j) (Xx j), if_pos rfl]; simp only [wo]; omega
          · rw [kdj i j _ (hx j) q, if_neg q]; simp only [wo]; omega
        rw [e]
        refine Nat.le_trans a2 ?_
        rcases all j with q | q | q <;> subst q <;> rcases all i with q | q | q <;> subst q <;>
          simp only [if_true, if_neg x01, if_neg x02, if_neg x12, if_neg x01.symm, if_neg x02.symm, if_neg x12.symm] <;> (try simp) <;> (try omega)
      · have nx : ∀ i, v ≠ x i := fun i e => h ⟨i, e⟩
        have a1 := L1' v nx
        by_cases ec : v = c i
        · have : wo (kd i v) (L v) ≤ 2 := by rw [ec, kdc]; rw [ec] at a1; simp only [wo]; omega
          rw [if_pos ec]; omega
        · have : wo (kd i v) (L v) = 0 := by
            by_cases e : v = d i
            · rw [L0 v nx (e ▸ Zd i)]; simp only [wo]; split <;> omega
            · by_cases e' : v = w
              · rw [L0 v nx (.inl e')]; simp only [wo]; split <;> omega
              · simp only [kd]; rw [if_neg e, if_neg e', if_neg ec]
                split
                · split <;> simp only [wo] <;> omega
                · split <;> simp only [wo] <;> omega
          rw [this]; exact Nat.zero_le _
  · intro v nv
    exact L1' v fun i e => nv (.inl ⟨i, e ▸ hx i⟩)
  · rintro (⟨i, h⟩ | e | h)
    · exact (nC i _ h).1 rfl
    · exact wr e.symm
    · exact (nT _ (MT _ h).1).1 rfl
  · rw [L1 r (fun i e => (nC i _ (hx i)).1 e.symm), if_pos (Or.inl rfl)]

end Seven
#print axioms Seven.outlet_one
#print axioms Seven.outlet
