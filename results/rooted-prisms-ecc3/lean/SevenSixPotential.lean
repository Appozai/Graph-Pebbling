import SevenSixBeta

/-! # Shape 6B, one part without an edge to the root: one weight for each door

    `price_play`  : the price in its general form. A property of boards that every move keeps cannot hold at a priced start.
    `Trio.phi`    : the weight for the door `l`. The start is two pairs of `i` and one pair of `j`, with the doors, `z` and `c j` empty.
    `Trio.phi_step`  : no move raises it, `Trio.phi_start` : it starts at 7 or less, so the door `l` never holds two pebbles. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

open Classical in
/-- **The price, for any kept property of boards.** -/
theorem price_play (up : UpN G r) (U : Board V) (Z : V → Prop) (zr : ¬ Z r) (few : sites G Z + 1 ≤ 2 * mass G U) (Ur : U r = 0)
    (P : Board V → Prop) (start : P (fun v => (if v = r ∨ Z v then 0 else 1) + 2 * U v))
    (step : ∀ (B : Board V) u v, P B → G.adj u v → u ≠ r → 2 ≤ B u → v ≠ r ∧ P (hop B u v)) : False := by
  obtain ⟨B, re, br⟩ := upN_barrier up U Z zr few
  have inv : ∀ B, Reach G (fun v => (if v = r ∨ Z v then 0 else 1) + 2 * U v) B → B r = 0 ∧ P B := by
    intro B re
    induction re with
    | refl => exact ⟨by simp [Ur], start⟩
    | @tail B₁ B₂ _ st ih =>
      obtain ⟨z, p⟩ := ih
      obtain ⟨u, v, uv, two, rfl⟩ := step_eq_hop_6b st
      have ur : u ≠ r := fun e => by rw [e, z] at two; omega
      obtain ⟨vr, p'⟩ := step B₁ u v p uv ur two
      exact ⟨by simp [hop, ur.symm, vr.symm, z], p'⟩
  have := (inv B re).1
  omega

/-- The sum of a weight over a board. -/
def tot (G : Graph V) (w : V → Nat → Nat) (B : Board V) : Nat := total G.verts fun v => w v (B v)
theorem tot_hop (w : V → Nat → Nat) (B : Board V) {u v : V} (uv : G.adj u v) :
    tot G w (hop B u v) + w u (B u) + w v (B v) = tot G w B + w u (B u - 2) + w v (B v + 1) := total_hop_6b B (fun e => by subst e; exact G.irrefl _ uv) w
theorem tot_le (w : V → Nat → Nat) (B : Board V) (v : V) : w v (B v) ≤ tot G w B := le_total_of_mem (f := fun v => w v (B v)) (G.complete v)

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k l m : Fin 3}

variable (Q)
/-- The sites of the part that reach the door `l` without the hub `l`. -/
def Hot (l : Fin 3) (v : V) : Prop := ∃ t, Join G (fun v => Q.K 0 v ∧ v ≠ Q.h l) v t ∧ G.adj t (Q.d l)
variable {Q}

/-- The arm `l` reaches its site without its hub. -/
def Trio.Free {c : Fin 3 → V} (_ : Q.Trio c) (l : Fin 3) : Prop := Q.h l ≠ c l ∧ ∃ s, Q.L l (c l) s ∧ G.adj s (c l)

namespace Trio
variable {c : Fin 3 → V}

open Classical in
noncomputable def phi (_ : Q.Trio c) (W : V → Prop) (j l : Fin 3) (v : V) (n : Nat) : Nat :=
  if v = Q.d l then 4 * n else if v = Q.z then n else if ∃ i, v = Q.d i then 0 else
  if ¬ Q.K 0 v then (if W v then 2 * (n / 2) else 8 * (n / 2)) else
  if v = Q.h l then 2 * n else if v = c j then n else if Q.Hot l v then 4 * (n / 2) else
  if Q.X j (c j) v then (if l = j then 2 * (n / 2) else n / 2) else (if l = j then n / 2 else 2 * (n / 2))

theorem Free.hub_arm {T : Q.Trio c} (F : T.Free l) : Q.X l (c l) (Q.h l) := (T.hub l).resolve_right F.1
theorem Free.c_ne {T : Q.Trio c} (F : T.Free l) (m : Fin 3) : c m ≠ Q.h l := fun e => by
  by_cases h : m = l
  · subst h; exact F.1 e.symm
  · exact T.apart1 h (by rw [e]; exact F.hub_arm)

/-- What is joined to the site of `l` beside the hub `l` is not hot. -/
theorem Free.cold {T : Q.Trio c} (F : T.Free l) {v : V} (j : Join G (fun v => Q.K 0 v ∧ v ≠ Q.h l) (c l) v) : ¬ Q.Hot l v := fun ⟨t, jt, e⟩ => by
  obtain ⟨s, hs, sc⟩ := F.2
  exact T.no_contact F.1 hs sc (j.trans jt) e
theorem Free.mid {T : Q.Trio c} (F : T.Free l) {v : V} (h : T.K0 v) : Join G (fun v => Q.K 0 v ∧ v ≠ Q.h l) (c l) v :=
  (T.mid_join (T.c_mid l) h).mono fun w k => ⟨k.1, fun e => k.2 l (e ▸ F.hub_arm)⟩
theorem Free.arm {T : Q.Trio c} (F : T.Free l) (ml : m ≠ l) {v : V} (h : Q.X m (c m) v) : Join G (fun v => Q.K 0 v ∧ v ≠ Q.h l) (c l) v := by
  have nl : ∀ {w}, Q.X m (c m) w → w ≠ Q.h l := fun k e => T.hubout ml.symm (e ▸ k)
  have go : ∀ {x}, Q.Own m x → Join G (fun v => Q.K 0 v ∧ v ≠ c m) x v → Join G (fun v => Q.K 0 v ∧ v ≠ Q.h l) (c l) v := fun {x} ox jx => by
    have hx := (T.sep m).own T.all ox
    obtain ⟨e, je, ec⟩ := way_to_join (way_mono (T := fun v => Q.K 0 v ∧ v ≠ Q.h l) (T.out ox) fun w k => ⟨k.K, nl k⟩) ⟨hx.K, nl hx⟩
    have a := ((F.mid (T.c_mid m)).tail (G.symm ec) je.last).trans je.symm
    exact a.trans ((Join.in_comp jx (.refl jx.first)).mono fun w k => ⟨k.last.1, nl (hx.join k)⟩)
  exact h.elim (go (Q.ownA m)) (go (Q.ownB m))
theorem Free.own {T : Q.Trio c} (F : T.Free l) {x : V} (o : Q.Own m x) : ¬ Q.Hot l x := by
  by_cases ml : m = l
  · subst ml
    obtain ⟨s, hs, sc⟩ := F.2
    rintro ⟨t, jt, e⟩
    have hL : Q.L m (c m) t ∨ Join G (fun v => Q.K 0 v ∧ v ≠ Q.h m) (c m) t :=
      jt.stay (X := fun v => Q.L m (c m) v ∨ Join G (fun v => Q.K 0 v ∧ v ≠ Q.h m) (c m) v) (.inl (T.ownL o)) fun a b ha ab hb => by
        rcases ha with ha | ha
        · by_cases bc : b = c m
          · subst bc; exact .inr (.refl ⟨(T.sep m).kc, F.1.symm⟩)
          · exact .inl (ha.step ab hb.1 bc hb.2)
        · exact .inr (ha.tail ab hb)
    exact hL.elim (fun h => T.no_door h e) fun h => T.no_contact F.1 hs sc h e
  · exact F.cold (F.arm ml ((T.sep m).own T.all o))


section weight
variable {T : Q.Trio c} {W : V → Prop} {v : V} (n : Nat)

theorem K_ne {v : V} (k : Q.K 0 v) : v ≠ Q.d l ∧ v ≠ Q.z ∧ ¬ ∃ i, v = Q.d i := ⟨k.odd.2.2 l, k.odd.2.1, fun ⟨i, e⟩ => k.odd.2.2 i e⟩
theorem phi_d : T.phi W j l (Q.d l) n = 4 * n := by simp only [phi, if_true]
theorem phi_z : T.phi W j l Q.z n = n := by simp only [phi, if_neg (Q.dz l).symm, if_true]
theorem phi_door (ml : m ≠ l) : T.phi W j l (Q.d m) n = 0 := by
  simp only [phi, if_neg (Q.dd m l ml), if_neg (Q.dz m), if_pos (show ∃ i, Q.d m = Q.d i from ⟨m, rfl⟩)]
theorem phi_W (o : Q.O v) (k : ¬ Q.K 0 v) (w : W v) : T.phi W j l v n = 2 * (n / 2) := by
  simp only [phi, if_neg (o.2.2 l), if_neg o.2.1, if_neg (show ¬ ∃ i, v = Q.d i from fun ⟨i, e⟩ => o.2.2 i e), if_pos k, if_pos w]
theorem phi_out (o : Q.O v) (k : ¬ Q.K 0 v) (w : ¬ W v) : T.phi W j l v n = 8 * (n / 2) := by
  simp only [phi, if_neg (o.2.2 l), if_neg o.2.1, if_neg (show ¬ ∃ i, v = Q.d i from fun ⟨i, e⟩ => o.2.2 i e), if_pos k, if_neg w]
theorem phi_h : T.phi W j l (Q.h l) n = 2 * n := by
  have k := K_ne (l := l) (T.all.hub l)
  simp only [phi, if_neg k.1, if_neg k.2.1, if_neg k.2.2, if_neg (fun h : ¬ Q.K 0 (Q.h l) => h (T.all.hub l)), if_true]
theorem phi_c (ne : c j ≠ Q.h l) : T.phi W j l (c j) n = n := by
  have k := K_ne (l := l) (T.sep j).kc
  simp only [phi, if_neg k.1, if_neg k.2.1, if_neg k.2.2, if_neg (fun h : ¬ Q.K 0 (c j) => h (T.sep j).kc), if_neg ne, if_true]
theorem phi_hot (kv : Q.K 0 v) (nh : v ≠ Q.h l) (nc : v ≠ c j) (hot : Q.Hot l v) : T.phi W j l v n = 4 * (n / 2) := by
  have k := K_ne (l := l) kv
  simp only [phi, if_neg k.1, if_neg k.2.1, if_neg k.2.2, if_neg (fun h : ¬ Q.K 0 v => h kv), if_neg nh, if_neg nc, if_pos hot]
theorem phi_arm (kv : Q.K 0 v) (nh : v ≠ Q.h l) (nc : v ≠ c j) (hot : ¬ Q.Hot l v) (x : Q.X j (c j) v) : T.phi W j l v n = if l = j then 2 * (n / 2) else n / 2 := by
  have k := K_ne (l := l) kv
  simp only [phi, if_neg k.1, if_neg k.2.1, if_neg k.2.2, if_neg (fun h : ¬ Q.K 0 v => h kv), if_neg nh, if_neg nc, if_neg hot, if_pos x]
theorem phi_rest (kv : Q.K 0 v) (nh : v ≠ Q.h l) (nc : v ≠ c j) (hot : ¬ Q.Hot l v) (x : ¬ Q.X j (c j) v) : T.phi W j l v n = if l = j then n / 2 else 2 * (n / 2) := by
  have k := K_ne (l := l) kv
  simp only [phi, if_neg k.1, if_neg k.2.1, if_neg k.2.2, if_neg (fun h : ¬ Q.K 0 v => h kv), if_neg nh, if_neg nc, if_neg hot, if_neg x]
end weight

theorem hot_step {u v : V} (e : G.adj u v) (ku : Q.K 0 u) (nu : u ≠ Q.h l) (h : Q.Hot l v ∨ v = Q.d l) : Q.Hot l u := by
  rcases h with ⟨t, jt, td⟩ | h
  · exact ⟨t, ((Join.refl ⟨ku, nu⟩).tail e jt.first).trans jt, td⟩
  · exact ⟨u, .refl ⟨ku, nu⟩, h ▸ e⟩

/-- **No move raises the weight for the door `l`.** -/
theorem phi_step {T : Q.Trio c} (F : T.Free l) {W : V → Prop} (WO : ∀ v, W v → Q.O v ∧ ¬ Q.K 0 v) {u v : V} (e : G.adj u v)
    (hu : Q.K 0 u ∨ (u = Q.z ∨ W u) ∧ v ≠ Q.d l ∧ ¬ Q.Hot l v ∧ (Q.O v → ¬ Q.K 0 v → W v)) (vr : v ≠ r) {n : Nat} (two : 2 ≤ n) (m' : Nat) :
    T.phi W j l u (n - 2) + T.phi W j l v (m' + 1) ≤ T.phi W j l u n + T.phi W j l v m' := by
  have cj := F.c_ne j
  have uv : u ≠ v := fun h => by subst h; exact G.irrefl _ e
  have coldc : ¬ Q.Hot l (c j) := F.cold (F.mid (T.c_mid j))
  have hX : l ≠ j → ¬ Q.X j (c j) (Q.h l) := T.hubout
  have hXj : l = j → Q.X j (c j) (Q.h l) := fun h => by subst h; exact F.hub_arm
  have kinds : ∀ v, v ≠ r → v = Q.d l ∨ v = Q.z ∨ (∃ m, m ≠ l ∧ v = Q.d m) ∨ (Q.O v ∧ ¬ Q.K 0 v) ∨ v = Q.h l ∨ v = c j ∨
      (Q.K 0 v ∧ v ≠ Q.h l ∧ v ≠ c j) := fun v vr => by
    by_cases o : Q.O v
    · by_cases k : Q.K 0 v
      · by_cases a : v = Q.h l
        · exact .inr (.inr (.inr (.inr (.inl a))))
        · by_cases b : v = c j
          · exact .inr (.inr (.inr (.inr (.inr (.inl b)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨k, a, b⟩)))))
      · exact .inr (.inr (.inr (.inl ⟨o, k⟩)))
    · rcases Q.nO o with h | h | ⟨p, h⟩
      · exact absurd h vr
      · exact .inr (.inl h)
      · by_cases pl : p = l
        · exact .inl (pl ▸ h)
        · exact .inr (.inr (.inl ⟨p, pl, h⟩))
  -- the gain at `v`, by the kind of `v`
  have gz : T.phi W j l Q.z (m' + 1) = T.phi W j l Q.z m' + 1 := by rw [phi_z, phi_z]
  have gd : T.phi W j l (Q.d l) (m' + 1) = T.phi W j l (Q.d l) m' + 4 := by rw [phi_d, phi_d]; omega
  have gm : ∀ {m}, m ≠ l → T.phi W j l (Q.d m) (m' + 1) = T.phi W j l (Q.d m) m' := fun h => by rw [phi_door _ h, phi_door _ h]
  have gW : ∀ {v}, W v → T.phi W j l v (m' + 1) ≤ T.phi W j l v m' + 2 := fun {v} h => by
    rw [phi_W _ (WO v h).1 (WO v h).2 h, phi_W _ (WO v h).1 (WO v h).2 h]; omega
  have gh : T.phi W j l (Q.h l) (m' + 1) = T.phi W j l (Q.h l) m' + 2 := by rw [phi_h, phi_h]; omega
  have gc : T.phi W j l (c j) (m' + 1) = T.phi W j l (c j) m' + 1 := by rw [phi_c _ cj, phi_c _ cj]
  have ghot : ∀ {v}, Q.K 0 v → v ≠ Q.h l → v ≠ c j → T.phi W j l v (m' + 1) ≤ T.phi W j l v m' + 4 := fun {v} k a b => by
    by_cases h : Q.Hot l v
    · rw [phi_hot _ k a b h, phi_hot _ k a b h]; omega
    · by_cases x : Q.X j (c j) v
      · rw [phi_arm _ k a b h x, phi_arm _ k a b h x]; split <;> omega
      · rw [phi_rest _ k a b h x, phi_rest _ k a b h x]; split <;> omega
  have gcold : ∀ {v}, Q.K 0 v → v ≠ Q.h l → v ≠ c j → ¬ Q.Hot l v → T.phi W j l v (m' + 1) ≤ T.phi W j l v m' + 2 := fun {v} k a b h => by
    by_cases x : Q.X j (c j) v
    · rw [phi_arm _ k a b h x, phi_arm _ k a b h x]; split <;> omega
    · rw [phi_rest _ k a b h x, phi_rest _ k a b h x]; split <;> omega
  rcases hu with ku | ⟨hu, nd, nh, wo⟩
  · have notout : ¬ (Q.O v ∧ ¬ Q.K 0 v) := fun h => h.2 (ku.step e h.1)
    by_cases uh : u = Q.h l
    · subst uh
      rw [phi_h, phi_h]
      rcases kinds v vr with h | h | ⟨m, ml, h⟩ | h | h | h | ⟨k, a, b⟩
      · subst h; omega
      · subst h; omega
      · subst h; rw [gm ml]; omega
      · exact (notout h).elim
      · exact absurd h.symm uv
      · subst h; omega
      · have := ghot k a b; omega
    · have cold : ¬ Q.Hot l u → v ≠ Q.d l ∧ ¬ Q.Hot l v := fun h => ⟨fun h' => h (hot_step e ku uh (.inr h')), fun h' => h (hot_step e ku uh (.inl h'))⟩
      by_cases uc : u = c j
      · subst uc
        obtain ⟨nd, nh⟩ := cold coldc
        rw [phi_c _ cj, phi_c _ cj]
        rcases kinds v vr with h | h | ⟨m, ml, h⟩ | h | h | h | ⟨k, a, b⟩
        · exact absurd h nd
        · subst h; omega
        · subst h; rw [gm ml]; omega
        · exact (notout h).elim
        · subst h; omega
        · exact absurd h.symm uv
        · have := gcold k a b nh; omega
      · by_cases hot : Q.Hot l u
        · rw [phi_hot _ ku uh uc hot, phi_hot _ ku uh uc hot]
          rcases kinds v vr with h | h | ⟨m, ml, h⟩ | h | h | h | ⟨k, a, b⟩
          · subst h; omega
          · subst h; omega
          · subst h; rw [gm ml]; omega
          · exact (notout h).elim
          · subst h; omega
          · subst h; omega
          · have := ghot k a b; omega
        · obtain ⟨nd, nh⟩ := cold hot
          by_cases x : Q.X j (c j) u
          · rw [phi_arm _ ku uh uc hot x, phi_arm _ ku uh uc hot x]
            rcases kinds v vr with h | h | ⟨m, ml, h⟩ | h | h | h | ⟨k, a, b⟩
            · exact absurd h nd
            · subst h; split <;> omega
            · subst h; rw [gm ml]; split <;> omega
            · exact (notout h).elim
            · subst h
              have lj : l = j := Classical.byContradiction fun ne => hX ne (x.step e (T.all.hub l) (Ne.symm cj))
              rw [if_pos lj, if_pos lj]; omega
            · subst h; split <;> omega
            · have xv := x.step e k b
              rw [phi_arm _ k a b nh xv, phi_arm _ k a b nh xv]; split <;> omega
          · rw [phi_rest _ ku uh uc hot x, phi_rest _ ku uh uc hot x]
            have back : ¬ Q.X j (c j) v := fun h => x (h.step (G.symm e) ku uc)
            rcases kinds v vr with h | h | ⟨m, ml, h⟩ | h | h | h | ⟨k, a, b⟩
            · exact absurd h nd
            · subst h; split <;> omega
            · subst h; rw [gm ml]; split <;> omega
            · exact (notout h).elim
            · subst h
              have lj : l ≠ j := fun h => back (hXj h)
              rw [if_neg lj, if_neg lj]; omega
            · subst h; split <;> omega
            · rw [phi_rest _ k a b nh back, phi_rest _ k a b nh back]; split <;> omega
  · have lose : T.phi W j l u (n - 2) + 2 = T.phi W j l u n := by
      rcases hu with h | h
      · subst h; rw [phi_z, phi_z]; omega
      · rw [phi_W _ (WO u h).1 (WO u h).2 h, phi_W _ (WO u h).1 (WO u h).2 h]; omega
    rcases kinds v vr with h | h | ⟨m, ml, h⟩ | h | h | h | ⟨k, a, b⟩
    · exact absurd h nd
    · subst h; omega
    · subst h; rw [gm ml]; omega
    · have := gW (wo h.1 h.2); omega
    · subst h; omega
    · subst h; omega
    · have := gcold k a b nh; omega

/-- The start: two pairs of `i`, one pair `x` of `j`; the doors, `z` and the site `c j` empty. -/
def Blank (_ : Q.Trio c) (j : Fin 3) (v : V) : Prop := (∃ m, v = Q.d m) ∨ v = Q.z ∨ v = c j
def Load (Q : Sext G r C) (i : Fin 3) (x : V) : Board V := single (Q.a i) 1 ⊞ single (Q.b i) 1 ⊞ single x 1

open Classical in
/-- **The weight for the door `l` starts at 7 or less.** -/
theorem phi_start {T : Q.Trio c} (F : T.Free l) (W : V → Prop) (ij : i ≠ j) {x : V} (ox : Q.Own j x) :
    tot G (T.phi W j l) (fun v => (if v = r ∨ T.Blank j v then 0 else 1) + 2 * Load Q i x v) ≤ 7 := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  have xX := (T.sep j).own T.all ox
  have ownX : ∀ {y}, Q.Own i y → Q.X i (c i) y := fun o => (T.sep i).own T.all o
  have yj : ∀ {y}, Q.Own i y → y ≠ c j ∧ ¬ Q.X j (c j) y := fun o => ⟨fun e => T.apart1 ij.symm (e ▸ ownX o), fun h => T.apart ij h (ownX o)⟩
  have xy : ∀ {y}, Q.Own i y → x ≠ y := fun o e => (yj o).2 (e ▸ xX)
  let α := if l = j then 1 else 2
  let β := if l = j then 2 else 1
  have key : ∀ v, T.phi W j l v ((if v = r ∨ T.Blank j v then 0 else 1) + 2 * Load Q i x v) ≤
      (((if v = Q.a i then α else 0) + (if v = Q.b i then α else 0)) + (if v = x then β else 0)) + (if v = Q.h l then 2 else 0) := by
    intro v
    by_cases vx : v = x
    · subst vx
      have a := xy (Q.ownA i); have b := xy (Q.ownB i)
      have nb : ¬ (v = r ∨ T.Blank j v) := fun h => by
        rcases h with h | ⟨m, h⟩ | h | h
        · exact ox.O.1 h
        · exact ox.O.2.2 m h
        · exact ox.O.2.1 h
        · exact xX.ne h
      rw [phi_arm _ xX.K (ox.ne_hub l) xX.ne (F.own ox) xX]
      simp only [Load, addBoard, single, if_neg nb, if_neg a, if_neg b, if_true, β]
      split <;> split <;> omega
    · by_cases own : Q.Own i v
      · have nb : ¬ (v = r ∨ T.Blank j v) := fun h => by
          rcases h with h | ⟨m, h⟩ | h | h
          · exact own.O.1 h
          · exact own.O.2.2 m h
          · exact own.O.2.1 h
          · exact (yj own).1 h
        rw [phi_rest _ (ownX own).K (own.ne_hub l) (yj own).1 (F.own own) (yj own).2]
        have o : v = Q.a i ∨ v = Q.b i := own
        by_cases a : v = Q.a i <;> by_cases b : v = Q.b i
        · simp only [Load, addBoard, single, if_neg nb, if_pos a, if_pos b, if_neg vx, α]; split <;> split <;> omega
        · simp only [Load, addBoard, single, if_neg nb, if_pos a, if_neg b, if_neg vx, α]; split <;> split <;> omega
        · simp only [Load, addBoard, single, if_neg nb, if_neg a, if_pos b, if_neg vx, α]; split <;> split <;> omega
        · exact (o.elim a b).elim
      · have a : v ≠ Q.a i := fun e => own (.inl e)
        have b : v ≠ Q.b i := fun e => own (.inr e)
        have l0 : Load Q i x v = 0 := by simp only [Load, addBoard, single, if_neg a, if_neg b, if_neg vx]
        rw [l0, if_neg a, if_neg b, if_neg vx]
        by_cases hl : v = Q.h l
        · subst hl; rw [phi_h, if_pos rfl]; split <;> omega
        · rw [if_neg hl]
          by_cases bl : v = r ∨ T.Blank j v
          · rw [if_pos bl]; simp only [phi]; repeat' split
            all_goals omega
          · rw [if_neg bl]
            have o : Q.O v := ⟨fun e => bl (.inl e), fun e => bl (.inr (.inr (.inl e))), fun m e => bl (.inr (.inl ⟨m, e⟩))⟩
            have vc : v ≠ c j := fun e => bl (.inr (.inr (.inr e)))
            simp only [phi, if_neg (o.2.2 l), if_neg o.2.1, if_neg (show ¬ ∃ i, v = Q.d i from fun ⟨i, e⟩ => o.2.2 i e), if_neg hl, if_neg vc]
            repeat' split
            all_goals omega
  refine Nat.le_trans (total_le_total fun v _ => key v) ?_
  rw [total_add, total_add, total_add, t, t, t, t]
  simp only [α, β]; split <;> omega

theorem blank_few (T : Q.Trio c) (j : Fin 3) : sites G (T.Blank j) ≤ 5 := by
  refine Nat.le_trans (sites_mono fun v h => ?_) (sites_list (G := G) [Q.d 0, Q.d 1, Q.d 2, Q.z, c j])
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h with ⟨m, h⟩ | h | h
  · rcases all m with e | e | e <;> subst e <;> simp [h]
  · simp [h]
  · simp [h]
theorem blank_root (T : Q.Trio c) (j : Fin 3) : ¬ T.Blank j r := fun h => by
  rcases h with ⟨m, h⟩ | h | h
  · exact Q.dne m h.symm
  · exact Q.zr h.symm
  · exact (T.sep j).kc.odd.1 h.symm
theorem load_mass (Q : Sext G r C) (i : Fin 3) (x : V) : mass G (Load Q i x) = 3 := by
  have : mass G (Load Q i x) = mass G (single (Q.a i) 1) + mass G (single (Q.b i) 1) + mass G (single x 1) := by
    unfold Load; exact (total_add _ _ _).trans (congrArg (· + _) (total_add _ _ _))
  rw [this, mass_single, mass_single, mass_single]
theorem load_root {x : V} (ox : Q.Own j x) : Load Q i x r = 0 := by
  simp only [Load, addBoard, single, if_neg (Q.ownA i).O.1.symm, if_neg (Q.ownB i).O.1.symm, if_neg ox.O.1.symm]

end Trio
end Sext
end Seven
#print axioms Seven.price_play
#print axioms Seven.Sext.Trio.Free.own
#print axioms Seven.Sext.Trio.phi_step
#print axioms Seven.Sext.Trio.phi_start
#print axioms Seven.Sext.Trio.load_mass
