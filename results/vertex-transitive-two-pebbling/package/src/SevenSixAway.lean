import SevenSixPotential

/-! # Shape 6B, one part without an edge to the root: two arms that do not touch `z`

    `Trio.two_alpha` : two arms `i`, `j`, neither next to `z`, contradict the price. It does not matter whether `z` is open.
    Start: two pairs of `i`, one pair of `j`; the doors, `z` and the site `c j` empty.
    Kept: `A + B + 2 * U ≤ 3`, or `= 4` with `A` odd, where `A`, `B` count the arms with their sites and `U` counts the rest. -/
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

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k l m : Fin 3}

theorem X_L {c v : V} (e : Q.h k = c) (h : Q.X k c v) : Q.L k c v := by
  have go : ∀ {x}, Q.Own k x → Q.X k c x → Join G (fun v => Q.K 0 v ∧ v ≠ c) x v → Join G (fun v => Q.X k c v ∧ v ≠ Q.h k) x v := fun {x} o hx j =>
    (Join.in_comp j (.refl j.first)).mono fun w hw => ⟨hx.join hw, fun e' => hw.last.2 (e'.trans e)⟩
  rcases h with h | h
  · exact .inl (go (Q.ownA k) (.inl (.refl h.first)) h)
  · exact .inr (go (Q.ownB k) (.inr (.refl h.first)) h)

namespace Trio
variable {c : Fin 3 → V}

open Classical in
noncomputable def w₁ (_ : Q.Trio c) (i : Fin 3) (v : V) (n : Nat) : Nat := if v = c i then n else if Q.X i (c i) v then n / 2 else 0
open Classical in
noncomputable def w₂ (_ : Q.Trio c) (i j : Fin 3) (v : V) (n : Nat) : Nat := if v = c i then 0 else if v = c j then n else if Q.X j (c j) v then n / 2 else 0
def In (_ : Q.Trio c) (i j : Fin 3) (v : V) : Prop := v = c i ∨ v = c j ∨ Q.X i (c i) v ∨ Q.X j (c j) v
def Paid (_ : Q.Trio c) (k : Fin 3) (v : V) : Prop := v = Q.z ∨ v = Q.d k ∨ ∃ l, v = Q.d l ∧ Q.h l = c l
open Classical in
noncomputable def w₃ (T : Q.Trio c) (i j k : Fin 3) (v : V) (n : Nat) : Nat :=
  if T.In i j v then 0 else if Q.K 0 v then n / 2 else if T.Paid k v then n else if Q.O v then 4 * (n / 2) else 0

/-- **Two arms away from `z` contradict the price.** -/
theorem two_alpha (T : Q.Trio c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (fi : Q.h i = c i ∨ T.Free i) (fj : Q.h j = c j ∨ T.Free j)
    (ai : ∀ u, Q.X i (c i) u → ¬ G.adj u Q.z) (aj : ∀ u, Q.X j (c j) u → ¬ G.adj u Q.z) : False := by
  classical
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  have ci := T.sep i
  have cj := T.sep j
  have sepX : ∀ {v}, Q.X i (c i) v → Q.X j (c j) v → False := fun a b => T.apart ij b a
  have cjXi : ¬ Q.X i (c i) (c j) := T.apart1 ij.symm
  have ciXj : ¬ Q.X j (c j) (c i) := T.apart1 ij
  -- values of the three weights
  have a₁ : ∀ n, T.w₁ i (c i) n = n := fun n => by simp only [w₁, if_true]
  have a₂ : ∀ {v} n, Q.X i (c i) v → T.w₁ i v n = n / 2 := fun {v} n h => by simp only [w₁, if_neg h.ne, if_pos h]
  have a₃ : ∀ {v} n, v ≠ c i → ¬ Q.X i (c i) v → T.w₁ i v n = 0 := fun {v} n h h' => by simp only [w₁, if_neg h, if_neg h']
  have b₁ : ∀ n, T.w₂ i j (c i) n = 0 := fun n => by simp only [w₂, if_true]
  have b₂ : ∀ {v} n, Q.X j (c j) v → T.w₂ i j v n = n / 2 := fun {v} n h => by simp only [w₂, if_neg (show v ≠ c i from fun e => ciXj (e ▸ h)), if_neg h.ne, if_pos h]
  have b₃ : ∀ n, c j ≠ c i → T.w₂ i j (c j) n = n := fun n h => by simp only [w₂, if_neg h, if_true]
  have b₄ : ∀ {v} n, v ≠ c j → ¬ Q.X j (c j) v → T.w₂ i j v n = 0 := fun {v} n h h' => by simp only [w₂, if_neg h, if_neg h']; split <;> rfl
  have d₁ : ∀ {v} n, T.In i j v → T.w₃ i j k v n = 0 := fun {v} n h => by simp only [w₃, if_pos h]
  have d₂ : ∀ {v} n, ¬ T.In i j v → Q.K 0 v → T.w₃ i j k v n = n / 2 := fun {v} n h k' => by simp only [w₃, if_neg h, if_pos k']
  have InK : ∀ {v}, T.In i j v → Q.K 0 v := fun h => by
    rcases h with h | h | h | h
    · exact h ▸ ci.kc
    · exact h ▸ cj.kc
    · exact h.K
    · exact h.K
  have d₃ : ∀ {v} n, ¬ Q.K 0 v → T.Paid k v → T.w₃ i j k v n = n := fun {v} n h p => by simp only [w₃, if_neg (fun h' => h (InK h')), if_neg h, if_pos p]
  have d₄ : ∀ {v} n, ¬ Q.K 0 v → ¬ T.Paid k v → Q.O v → T.w₃ i j k v n = 4 * (n / 2) := fun {v} n h p o => by
    simp only [w₃, if_neg (fun h' => h (InK h')), if_neg h, if_neg p, if_pos o]
  have d₅ : ∀ {v} n, ¬ Q.K 0 v → ¬ T.Paid k v → ¬ Q.O v → T.w₃ i j k v n = 0 := fun {v} n h p o => by
    simp only [w₃, if_neg (fun h' => h (InK h')), if_neg h, if_neg p, if_neg o]
  -- an arm has no paid exit
  have shut : ∀ {l}, (∀ u, Q.X l (c l) u → ¬ G.adj u Q.z) → l ≠ k → ∀ {u v}, Q.X l (c l) u → G.adj u v → ¬ T.Paid k v := by
    intro l al lk u v hu e pv
    rcases pv with h | h | ⟨p, h, hp⟩
    · exact al u hu (h ▸ e)
    · exact (T.sep l).off k lk.symm u hu (h ▸ e)
    · by_cases pl : p = l
      · subst pl; exact T.no_door (X_L hp hu) (h ▸ e)
      · exact (T.sep l).off p pl u hu (h ▸ e)
  -- one move from a site of the part
  have move : ∀ {u v}, G.adj u v → Q.K 0 u → v ≠ r → ∀ {n}, 2 ≤ n → ∀ m, ∃ x y z x' y' z' : Nat,
      T.w₁ i u n = T.w₁ i u (n - 2) + x ∧ T.w₂ i j u n = T.w₂ i j u (n - 2) + y ∧ T.w₃ i j k u n = T.w₃ i j k u (n - 2) + z ∧
      T.w₁ i v (m + 1) = T.w₁ i v m + x' ∧ T.w₂ i j v (m + 1) = T.w₂ i j v m + y' ∧ T.w₃ i j k v (m + 1) ≤ T.w₃ i j k v m + z' ∧
      ((x = 1 ∧ y = 0 ∧ z = 0 ∧ x' ≤ 1 ∧ y' = 0 ∧ z' = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 0 ∧ x' = 0 ∧ y' ≤ 1 ∧ z' = 0) ∨
       (x = 0 ∧ y = 1 ∧ z = 0 ∧ x' = 1 ∧ y' = 0 ∧ z' = 0 ∧ c i = c j) ∨
       (x = 2 ∧ y = 0 ∧ z = 0 ∧ (x' + y' ≤ 1 ∧ z' = 0 ∨ x' = 0 ∧ y' = 0 ∧ z' ≤ 1)) ∨
       (x = 0 ∧ y = 2 ∧ z = 0 ∧ (x' + y' ≤ 1 ∧ z' = 0 ∨ x' = 0 ∧ y' = 0 ∧ z' ≤ 1)) ∨
       (x = 0 ∧ y = 0 ∧ z = 1 ∧ (x' + y' ≤ 1 ∧ z' = 0 ∨ x' = 0 ∧ y' = 0 ∧ z' ≤ 1))) := by
    intro u v e ku vr n two m
    -- the gain at `v`
    have gain : ∃ x' y' z' : Nat, T.w₁ i v (m + 1) = T.w₁ i v m + x' ∧ T.w₂ i j v (m + 1) = T.w₂ i j v m + y' ∧ T.w₃ i j k v (m + 1) ≤ T.w₃ i j k v m + z' ∧
        ((Q.X i (c i) v ∧ x' ≤ 1 ∧ y' = 0 ∧ z' = 0) ∨ (v = c i ∧ x' = 1 ∧ y' = 0 ∧ z' = 0) ∨ (Q.X j (c j) v ∧ x' = 0 ∧ y' ≤ 1 ∧ z' = 0) ∨
         (v = c j ∧ c j ≠ c i ∧ x' = 0 ∧ y' = 1 ∧ z' = 0) ∨ (¬ T.In i j v ∧ x' = 0 ∧ y' = 0 ∧ z' ≤ 1 ∧ (z' = 0 ∨ Q.K 0 v ∨ T.Paid k v))) := by
      by_cases h : v = c i
      · subst h
        exact ⟨1, 0, 0, by rw [a₁, a₁], by rw [b₁, b₁], by rw [d₁ _ (.inl rfl), d₁ _ (.inl rfl)]; omega, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
      by_cases h₁ : Q.X i (c i) v
      · have nj : ¬ Q.X j (c j) v := sepX h₁
        have nc : v ≠ c j := fun e => cjXi (e ▸ h₁)
        refine ⟨(m + 1) / 2 - m / 2, 0, 0, by rw [a₂ _ h₁, a₂ _ h₁]; omega, by rw [b₄ _ nc nj, b₄ _ nc nj], by rw [d₁ _ (.inr (.inr (.inl h₁))), d₁ _ (.inr (.inr (.inl h₁)))]; omega, .inl ⟨h₁, by omega, rfl, rfl⟩⟩
      by_cases h₂ : v = c j
      · subst h₂
        exact ⟨0, 1, 0, by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₃ _ h, b₃ _ h], by rw [d₁ _ (.inr (.inl rfl)), d₁ _ (.inr (.inl rfl))]; omega, .inr (.inr (.inr (.inl ⟨rfl, h, rfl, rfl, rfl⟩)))⟩
      by_cases h₃ : Q.X j (c j) v
      · refine ⟨0, (m + 1) / 2 - m / 2, 0, by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₂ _ h₃, b₂ _ h₃]; omega, by rw [d₁ _ (.inr (.inr (.inr h₃))), d₁ _ (.inr (.inr (.inr h₃)))]; omega,
          .inr (.inr (.inl ⟨h₃, rfl, by omega, rfl⟩))⟩
      have nI : ¬ T.In i j v := fun k => k.elim h fun k => k.elim h₂ fun k => k.elim h₁ h₃
      by_cases kv : Q.K 0 v
      · exact ⟨0, 0, 1, by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₄ _ h₂ h₃, b₄ _ h₂ h₃], by rw [d₂ _ nI kv, d₂ _ nI kv]; omega, .inr (.inr (.inr (.inr ⟨nI, rfl, rfl, Nat.le_refl _, .inr (.inl kv)⟩)))⟩
      by_cases pv : T.Paid k v
      · exact ⟨0, 0, 1, by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₄ _ h₂ h₃, b₄ _ h₂ h₃], by rw [d₃ _ kv pv, d₃ _ kv pv]; omega, .inr (.inr (.inr (.inr ⟨nI, rfl, rfl, Nat.le_refl _, .inr (.inr pv)⟩)))⟩
      · have o : ¬ Q.O v := fun o => kv (ku.step e o)
        exact ⟨0, 0, 0, by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₄ _ h₂ h₃, b₄ _ h₂ h₃], by rw [d₅ _ kv pv o, d₅ _ kv pv o]; omega, .inr (.inr (.inr (.inr ⟨nI, rfl, rfl, Nat.zero_le _, .inl rfl⟩)))⟩
    obtain ⟨x', y', z', g₁, g₂, g₃, g⟩ := gain
    by_cases h : u = c i
    · subst h
      refine ⟨2, 0, 0, x', y', z', by rw [a₁, a₁]; omega, by rw [b₁, b₁], by rw [d₁ _ (.inl rfl), d₁ _ (.inl rfl)], g₁, g₂, g₃, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, ?_⟩)))⟩
      rcases g with g | g | g | g | g <;> omega
    by_cases h₁ : Q.X i (c i) u
    · have nj : ¬ Q.X j (c j) u := sepX h₁
      have nc : u ≠ c j := fun e => cjXi (e ▸ h₁)
      have inside : Q.K 0 v → v = c i ∨ Q.X i (c i) v := fun kv => by
        by_cases vc : v = c i
        · exact .inl vc
        · exact .inr (h₁.step e kv vc)
      refine ⟨1, 0, 0, x', y', z', by rw [a₂ _ h₁, a₂ _ h₁]; omega, by rw [b₄ _ nc nj, b₄ _ nc nj], by rw [d₁ _ (.inr (.inr (.inl h₁))), d₁ _ (.inr (.inr (.inl h₁)))], g₁, g₂, g₃, .inl ⟨rfl, rfl, rfl, ?_⟩⟩
      rcases g with g | g | g | g | g
      · exact g.2
      · omega
      · rcases inside g.1.K with h' | h'
        · exact (ciXj (h' ▸ g.1)).elim
        · exact (sepX h' g.1).elim
      · rcases inside (g.1 ▸ cj.kc) with h' | h'
        · exact (g.2.1 (g.1.symm.trans h')).elim
        · exact (cjXi (g.1 ▸ h')).elim
      · rcases g.2.2.2.2 with h' | h' | h'
        · omega
        · exact (g.1 ((inside h').elim .inl fun h => .inr (.inr (.inl h)))).elim
        · exact (shut ai ik h₁ e h').elim
    by_cases h₂ : u = c j
    · subst h₂
      refine ⟨0, 2, 0, x', y', z', by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₃ _ h, b₃ _ h]; omega, by rw [d₁ _ (.inr (.inl rfl)), d₁ _ (.inr (.inl rfl))], g₁, g₂, g₃,
        .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, ?_⟩))))⟩
      rcases g with g | g | g | g | g <;> omega
    by_cases h₃ : Q.X j (c j) u
    · have inside : Q.K 0 v → v = c j ∨ Q.X j (c j) v := fun kv => by
        by_cases vc : v = c j
        · exact .inl vc
        · exact .inr (h₃.step e kv vc)
      refine ⟨0, 1, 0, x', y', z', by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₂ _ h₃, b₂ _ h₃]; omega, by rw [d₁ _ (.inr (.inr (.inr h₃))), d₁ _ (.inr (.inr (.inr h₃)))], g₁, g₂, g₃, ?_⟩
      rcases g with g | g | g | g | g
      · rcases inside g.1.K with h' | h'
        · exact (cjXi (h' ▸ g.1)).elim
        · exact (sepX g.1 h').elim
      · rcases inside (g.1 ▸ ci.kc) with h' | h'
        · exact .inr (.inr (.inl ⟨rfl, rfl, rfl, g.2.1, g.2.2.1, g.2.2.2, g.1.symm.trans h'⟩))
        · exact (ciXj (g.1 ▸ h')).elim
      · exact .inr (.inl ⟨rfl, rfl, rfl, g.2⟩)
      · exact .inr (.inl ⟨rfl, rfl, rfl, by omega, by omega, by omega⟩)
      · rcases g.2.2.2.2 with h' | h' | h'
        · exact .inr (.inl ⟨rfl, rfl, rfl, by omega, by omega, by omega⟩)
        · exact (g.1 ((inside h').elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h)))).elim
        · exact (shut aj jk h₃ e h').elim
    have nI : ¬ T.In i j u := fun k => k.elim h fun k => k.elim h₂ fun k => k.elim h₁ h₃
    refine ⟨0, 0, 1, x', y', z', by rw [a₃ _ h h₁, a₃ _ h h₁], by rw [b₄ _ h₂ h₃, b₄ _ h₂ h₃], by rw [d₂ _ nI ku, d₂ _ nI ku]; omega, g₁, g₂, g₃,
      .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, ?_⟩))))⟩
    rcases g with g | g | g | g | g
    · exact (nI (Classical.byContradiction fun n => h₁ (g.1.step (G.symm e) ku h))).elim
    · omega
    · exact (nI (Classical.byContradiction fun n => h₃ (g.1.step (G.symm e) ku h₂))).elim
    · omega
    · omega
  -- the start
  have ox := Q.ownA j
  have xX := cj.own T.all ox
  have ownX : ∀ {y}, Q.Own i y → Q.X i (c i) y := fun o => ci.own T.all o
  have xy : ∀ {y}, Q.Own i y → Q.a j ≠ y := fun o e => sepX (ownX o) (e ▸ xX)
  obtain ⟨B₀, hB⟩ : ∃ B₀ : Board V, B₀ = fun v => (if v = r ∨ T.Blank j v then 0 else 1) + 2 * Load Q i (Q.a j) v := ⟨_, rfl⟩
  have load0 : ∀ {v}, ¬ Q.Own i v → v ≠ Q.a j → Load Q i (Q.a j) v = 0 := fun {v} h h' => by
    simp only [Load, addBoard, single, if_neg (fun e => h (.inl e) : v ≠ Q.a i), if_neg (fun e => h (.inr e) : v ≠ Q.b i), if_neg h']
  have small : ∀ {v}, ¬ Q.Own i v → v ≠ Q.a j → B₀ v ≤ 1 ∧ (T.Blank j v → B₀ v = 0) ∧ (v = r → B₀ v = 0) := fun {v} h h' => by
    simp only [hB, load0 h h']
    refine ⟨by split <;> omega, fun b => ?_, fun b => ?_⟩
    · rw [if_pos (.inr b)]
    · rw [if_pos (.inl b)]
  have own1 : ∀ {v}, Q.Own i v → B₀ v / 2 = (if v = Q.a i then 1 else 0) + (if v = Q.b i then 1 else 0) := fun {v} h => by
    simp only [hB, Load, addBoard, single, if_neg (fun e => xy h e.symm : v ≠ Q.a j)]
    split <;> omega
  have A₀ : tot G (T.w₁ i) B₀ = 2 + (if c i = c j then 0 else 1) := by
    have : tot G (T.w₁ i) B₀ = total G.verts (fun v => ((if v = Q.a i then 1 else 0) + (if v = Q.b i then 1 else 0)) + (if v = c i then (if c i = c j then 0 else 1) else 0)) := by
      refine total_congr fun v _ => ?_
      by_cases h : v = c i
      · subst h
        have no : ¬ Q.Own i (c i) := fun o => (ownX o).ne rfl
        rw [a₁, if_neg (fun e => no (.inl e) : c i ≠ Q.a i), if_neg (fun e => no (.inr e) : c i ≠ Q.b i), if_pos rfl]
        have s := small no fun e => ciXj (e ▸ xX)
        by_cases e : c i = c j
        · rw [if_pos e, s.2.1 (.inr (.inr e))]
        · rw [if_neg e]
          have nb : ¬ (c i = r ∨ T.Blank j (c i)) := fun h => by
            rcases h with h | ⟨m, h⟩ | h | h
            · exact ci.kc.odd.1 h
            · exact ci.kc.odd.2.2 m h
            · exact ci.kc.odd.2.1 h
            · exact e h
          simp only [hB, load0 no (fun e => ciXj (e ▸ xX)), if_neg nb]
      · rw [if_neg h]
        by_cases o : Q.Own i v
        · rw [a₂ _ (ownX o), own1 o]; exact (Nat.add_zero _).symm
        · rw [if_neg (fun e => o (.inl e) : v ≠ Q.a i), if_neg (fun e => o (.inr e) : v ≠ Q.b i)]
          by_cases hx : Q.X i (c i) v
          · have s := small o fun e => sepX (e ▸ hx) xX
            rw [a₂ _ hx]; omega
          · rw [a₃ _ h hx]
    rw [this, total_add, total_add, t, t, t]
  have E₀ : tot G (T.w₂ i j) B₀ ≤ 1 := by
    refine Nat.le_trans (total_le_total (g := fun v => if v = Q.a j then 1 else 0) fun v _ => ?_) (Nat.le_of_eq (t _ _))
    by_cases h : v = c i
    · subst h; rw [b₁]; exact Nat.zero_le _
    by_cases h₂ : v = c j
    · subst h₂
      have s := small (v := c j) (fun o => cjXi (ownX o)) fun e => xX.ne e.symm
      rw [b₃ _ h, s.2.1 (.inr (.inr rfl))]; exact Nat.zero_le _
    by_cases h₃ : Q.X j (c j) v
    · rw [b₂ _ h₃]
      have o : ¬ Q.Own i v := fun o => sepX (ownX o) h₃
      by_cases e : v = Q.a j
      · subst e
        rw [if_pos rfl]
        simp only [hB, Load, addBoard, single, if_neg (fun e => o (.inl e) : Q.a j ≠ Q.a i), if_neg (fun e => o (.inr e) : Q.a j ≠ Q.b i), if_true]
        split <;> omega
      · have s := small o e; omega
    · rw [b₄ _ h₂ h₃]; exact Nat.zero_le _
  have U₀ : tot G (T.w₃ i j k) B₀ = 0 := total_zero_of_all_zero fun v _ => by
    by_cases h : T.In i j v
    · exact d₁ _ h
    have s := small (v := v) (fun o => h (.inr (.inr (.inl (ownX o))))) fun e => h (.inr (.inr (.inr (e ▸ xX))))
    by_cases kv : Q.K 0 v
    · rw [d₂ _ h kv]; omega
    by_cases pv : T.Paid k v
    · rw [d₃ _ kv pv]
      refine s.2.1 ?_
      rcases pv with h | h | ⟨l, h, _⟩
      · exact .inr (.inl h)
      · exact .inl ⟨k, h⟩
      · exact .inl ⟨l, h⟩
    by_cases o : Q.O v
    · rw [d₄ _ kv pv o]; omega
    · exact d₅ _ kv pv o
  -- the kept property
  refine price_play Q.up (Load Q i (Q.a j)) (T.Blank j) (T.blank_root j) (by have := T.blank_few j; rw [load_mass]; omega) (load_root ox)
    (fun B => (tot G (T.w₁ i) B + tot G (T.w₂ i j) B + 2 * tot G (T.w₃ i j k) B ≤ 3 ∨
        tot G (T.w₁ i) B + tot G (T.w₂ i j) B + 2 * tot G (T.w₃ i j k) B = 4 ∧ tot G (T.w₁ i) B % 2 = 1 ∧ c i ≠ c j) ∧
      ∀ l, T.Free l → l ≠ k → tot G (T.phi (fun _ => False) j l) B ≤ 7) ?_ ?_
  · have hB' : (fun v => (if v = r ∨ T.Blank j v then 0 else 1) + 2 * Load Q i (Q.a j) v) = B₀ := hB.symm
    refine ⟨?_, fun l F _ => phi_start F _ ij ox⟩
    rw [hB', A₀, U₀]
    by_cases e : c i = c j
    · rw [if_pos e]; left; omega
    · rw [if_neg e]
      by_cases h : tot G (T.w₂ i j) B₀ = 0
      · left; omega
      · right; exact ⟨by omega, by omega, e⟩
  · rintro B u v ⟨main, ph⟩ e ur two
    have ku : Q.K 0 u := Classical.byContradiction fun nk => by
      have big : 2 ≤ tot G (T.w₃ i j k) B → False := fun h => by rcases main with m | m <;> omega
      have le := tot_le (G := G) (T.w₃ i j k) B u
      by_cases pu : T.Paid k u
      · rw [d₃ _ nk pu] at le; exact big (by omega)
      by_cases o : Q.O u
      · rw [d₄ _ nk pu o] at le; exact big (by omega)
      · rcases Q.nO o with h | h | ⟨l, h⟩
        · exact ur h
        · exact pu (.inl h)
        · have lk : l ≠ k := fun e => pu (.inr (.inl (e ▸ h)))
          have hl : Q.h l ≠ c l := fun e => pu (.inr (.inr ⟨l, h, e⟩))
          have F : T.Free l := by
            rcases three_idx ij ik jk l with e | e | e
            · subst e; exact fi.resolve_left hl
            · subst e; exact fj.resolve_left hl
            · exact absurd e lk
          have le := tot_le (G := G) (T.phi (fun _ => False) j l) B u
          have := ph l F lk
          subst h; rw [phi_d] at le; omega
    have vr : v ≠ r := fun h => T.all.nr u ku (h ▸ e)
    refine ⟨vr, ?_, fun l F lk => ?_⟩
    · obtain ⟨x, y, z, x', y', z', e₁, e₂, e₃, f₁, f₂, f₃, cases⟩ := move e ku vr two (B v)
      have h₁ := tot_hop (T.w₁ i) B e
      have h₂ := tot_hop (T.w₂ i j) B e
      have h₃ := tot_hop (T.w₃ i j k) B e
      have l₁ := tot_le (G := G) (T.w₁ i) B u
      have l₂ := tot_le (G := G) (T.w₂ i j) B u
      have l₃ := tot_le (G := G) (T.w₃ i j k) B u
      by_cases cc : c i = c j
      · have main' := main.resolve_right fun h => h.2.2 cc
        left; rcases cases with h | h | h | h | h | h <;> omega
      · rcases cases with h | h | h | h | h | h
        case inr.inr.inl => exact absurd h.2.2.2.2.2.2 cc
        all_goals
          rcases main with m | m
          · left; omega
          · by_cases s : tot G (T.w₁ i) (hop B u v) + tot G (T.w₂ i j) (hop B u v) + 2 * tot G (T.w₃ i j k) (hop B u v) ≤ 3
            · exact .inl s
            · right; exact ⟨by omega, by omega, cc⟩
    · have s := phi_step F (W := fun _ => False) (j := j) (fun v h => h.elim) e (.inl ku) vr two (B v)
      have h := tot_hop (T.phi (fun _ => False) j l) B e
      have := ph l F lk
      omega

end Trio
end Sext
end Seven
#print axioms Seven.Sext.Trio.two_alpha
