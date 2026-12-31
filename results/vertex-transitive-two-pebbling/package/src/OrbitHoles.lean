import TenFinite
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

set_option maxHeartbeats 2500000


-- The occupied routing argument of TenHoles only requires two pairs
-- once the root is empty. The next board need not meet the initial score.
theorem holes_of_two (conn : IsKConnected G k) (root : B r = 0)
    (hpairs2 : 2 ≤ pairSum G B) (bad : ¬ Delivers G B r 2) : k ≤ zeroCount G B := by
  apply Classical.byContradiction; intro hlt
  have hκ := conn
  let S : List V := (G.verts.filter (fun v => decide (B v = 0))).filter (fun v => decide (v ≠ r))
  have haS : r ∉ S := by intro h; simp [S] at h
  have hSlen : S.length + 1 = zeroCount G B := by
    unfold zeroCount S
    let Z := G.verts.filter (fun v => decide (B v = 0))
    have haZ : r ∈ Z := List.mem_filter.mpr ⟨G.complete r, decide_eq_true root⟩
    have hZnd : Z.Nodup := nodup_filter _ G.nodup
    let pne : V → Bool := fun v => decide (v ≠ r)
    have haux : ∀ l : List V, l.Nodup → r ∈ l → (l.filter pne).length + 1 = l.length := by
      intro l hnd hal; induction l with
      | nil => cases hal
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
        rcases List.mem_cons.mp hal with hxa | har
        · have hpa : pne x = false := by simp [pne, hxa]
          rw [hpa]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hself : rest.filter pne = rest :=
            List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hnd.1 (hxa ▸ h ▸ hy)))
          rw [hself]
        · have hpx : pne x = true := decide_eq_true (fun h => hnd.1 (h ▸ har))
          rw [hpx]; simp only [↓reduceIte, List.length_cons]
          have := ih hnd.2 har; omega
    exact haux Z hZnd haZ
  have hB_ge1 : ∀ v, v ∉ S → v ≠ r → 1 ≤ B v := fun v hvS hva => by
    by_cases h0 : B v = 0
    · exfalso; apply hvS
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨G.complete v, decide_eq_true h0⟩, decide_eq_true hva⟩
    · omega

  have hex_src : ∃ u₁ u₂ : V, u₁ ∉ S ∧ u₂ ∉ S ∧ u₁ ≠ r ∧ u₂ ≠ r ∧
      2 ≤ B u₁ ∧ 2 ≤ B u₂ ∧ (u₁ = u₂ → 4 ≤ B u₁) := by
    by_cases h4 : ∃ u : V, 4 ≤ B u
    · rcases h4 with ⟨u, hBu4⟩
      have hua : u ≠ r := fun h => by subst h; omega
      have huS : u ∉ S := by intro h; simp [S] at h; omega
      exact ⟨u, u, huS, huS, hua, hua, by omega, by omega, fun _ => hBu4⟩
    · have hle1 : ∀ v, B v / 2 ≤ 1 := fun v => by
        by_cases h : 4 ≤ B v; exact absurd ⟨v, h⟩ h4; omega
      have hex1 : ∃ u₁ : V, 2 ≤ B u₁ := by
        apply Classical.byContradiction; intro h
        have h0 : pairSum G B = 0 := total_zero_of_all_zero (fun v _ => by
          have hlt2 : B v < 2 := by apply Classical.byContradiction; intro hge; exact h ⟨v, by omega⟩
          omega)
        omega
      rcases hex1 with ⟨u₁, hBu1⟩
      have hex2 : ∃ u₂ : V, u₂ ≠ u₁ ∧ 2 ≤ B u₂ := by
        apply Classical.byContradiction; intro h
        have hle_sum : pairSum G B ≤ 1 := by
          have hc : pairSum G B ≤ total G.verts (fun v => if v = u₁ then 1 else 0) := by
            apply total_le_total; intro v _
            by_cases hv : v = u₁
            · subst hv; simp [hle1 v]
            · have hlt2 : B v < 2 := by apply Classical.byContradiction; intro hge; exact h ⟨v, hv, by omega⟩
              simp [hv]; omega
          rw [total_ite_eq G.nodup (G.complete u₁) 1] at hc; exact hc
        omega
      rcases hex2 with ⟨u₂, hne12, hBu2⟩
      have hu1a : u₁ ≠ r := fun h => by subst h; omega
      have hu2a : u₂ ≠ r := fun h => by subst h; omega
      have hu1S : u₁ ∉ S := by intro h; simp [S] at h; omega
      have hu2S : u₂ ∉ S := by intro h; simp [S] at h; omega
      exact ⟨u₁, u₂, hu1S, hu2S, hu1a, hu2a, hBu1, hBu2, fun h => absurd h.symm hne12⟩
  rcases hex_src with ⟨u₁, u₂, hu1S, hu2S, hu1a, hu2a, hBu1, hBu2, hBeq⟩
  have hw1 : WalkAvoid G (if u₁ = u₂ then S else u₂ :: S) u₁ r := by
    by_cases h12 : u₁ = u₂
    · simp only [h12, ↓reduceIte]; exact hκ.2 S (by omega) u₂ r hu2S haS
    · simp only [h12, ↓reduceIte]
      exact hκ.2 (u₂ :: S) (by simp; omega) u₁ r
        (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact h12 rfl; exact hu1S h')
        (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hu2a rfl; exact haS h')
  have h2c : ∀ z : V, z ≠ u₂ → z ≠ r → WalkAvoid G (z :: S) u₂ r := fun z hzu2 hza =>
    hκ.2 (z :: S) (by simp; omega) u₂ r
      (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hzu2 rfl; exact hu2S h')
      (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hza rfl; exact haS h')
  exact bad (exists_two_delivery_2conn G S r u₁ u₂ haS hu1S hu2S hu1a hu2a hw1 h2c B hB_ge1 hBu1 hBu2 hBeq)

theorem still_holes (c : Connected G) (conn : IsKConnected G k)
    (price : piRooted G c r 1 + 2 ≤ mass G B) (bad : ¬ Delivers G B r 2) :
    k ≤ zeroCount G B := by
  have root : B r = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have le : leBoard (single r 1) B := by
      intro x
      by_cases e : x = r <;> simp [single,e] <;> omega
    have t := cheap_forbidden c bad _ le (lone r 1)
    rw [mass_single] at t; omega
  have j := piRooted_ge_order G c r
  have h := mass_eq_two_pairSum_add_odd G B
  have z := support_zero_sum G B
  have o := odd_zero_evenPile_sum G B
  by_cases p : 2 ≤ pairSum G B
  · exact holes_of_two conn root p bad
  have lo : 1 ≤ zeroCount G B := by
    have a : 1 ≤ sites G (fun v => B v = 0) := by
      have := sites_drop (G:=G) (p:=fun v => B v = 0) root
      omega
    unfold zeroCount
    rw [filter_len_eq_total_prop]
    refine Nat.le_trans a ?_
    apply total_le_total
    intro v _
    by_cases i : B v = 0 <;> simp [i]
  have sc : 2*piRooted G c r 1 + 1 ≤ mass G B + supportSize G B := by omega
  exact False.elim (bad (root_routing c r B sc (.inr (by omega))))

def Stable (G : Graph V) (B : Board V) : Prop :=
  ∀ E, Reach G B E → mass G B ≤ mass G E + 6 → supportSize G E ≤ supportSize G B

theorem support_ceiling (c : Connected G) (conn : IsKConnected G k)
    (bad : ¬ Delivers G B r 2) (q : Reach G B R) (price : piRooted G c r 1 + 2 ≤ mass G R) :
    supportSize G R + k ≤ G.order := by
  have loss : ¬ Delivers G R r 2 := fun ⟨E,j,e⟩ => bad ⟨E,reach_trans q j,e⟩
  have := still_holes c conn price loss
  have := support_zero_sum G R
  omega

theorem stable_of_tight (c : Connected G) (conn : IsKConnected G k)
    (bad : ¬ Delivers G B r 2) (eq : zeroCount G B ≤ k)
    (spare : piRooted G c r 1 + 8 ≤ mass G B) : Stable G B := by
  intro E play money
  have := support_ceiling c conn bad play (by omega)
  have := support_zero_sum G B
  omega
end TenCross
#print axioms TenCross.support_ceiling
#print axioms TenCross.stable_of_tight
