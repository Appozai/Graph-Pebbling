import PaperD_LambdaFamily
import BlockCost
open GraphPebbling.Core GraphPebbling.PaperD
namespace BlockCost
set_option maxHeartbeats 6000000
set_option maxRecDepth 3500
private def restrictBoard {V : Type} [DecidableEq V] (S : List V) (B : Board V) : Board V :=
  fun v => if v ∈ S then B v else 0

private theorem restrictBoard_le {V : Type} [DecidableEq V] (S : List V) (B : Board V) :
    leBoard (restrictBoard S B) B := fun v => by
  unfold restrictBoard; split <;> omega

private theorem total_scale_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs with
  | nil => simp [total]
  | cons a t ih => simp only [total_cons, ih, Nat.add_mul]

private theorem total_le_on {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g :=
  total_le_total h

private theorem le_total_mem {α : Type} (xs : List α) (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ total xs f :=
  le_total_of_mem hx

private theorem total_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    total (l.map g) f = total l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, total_cons, ih]

private theorem nodup_singleton {α : Type} (a : α) : ([a] : List α).Nodup :=
  List.nodup_cons.mpr ⟨by simp, .nil⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hn : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hn.1 (hinj b a hfb ▸ hb)

private theorem nodup_append_disj {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hmem with ht | hl2
    · exact h1.1 ht
    · exact hdisj a (List.mem_cons_self ..) hl2

private theorem nodup_flatMap_disj {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    apply nodup_append_disj (hf a (List.mem_cons_self ..))
    · exact ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    · intro x hxa hxt
      rcases List.mem_flatMap.mp hxt with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab x hxa hxb

private theorem total_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    total (l.flatMap g) f = total l (fun a => total (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, total_append, total_cons, ih]

private theorem length_flatMap_eq_total {α β : Type} (l : List α) (g : α → List β) :
    (l.flatMap g).length = total l (fun a => (g a).length) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, total_cons, ih]

private theorem total_const_list {α : Type} (l : List α) (c : Nat) :
    total l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem exists_pair_booster {V : Type} [DecidableEq V]
    (L : List V) (hL : L.Nodup) (hne : L ≠ []) (B : Board V) (d : Nat) :
    ∃ A : Board V,
      (∀ v, 0 < A v → v ∈ L) ∧
      total L A = d + (d - total L (fun x => B x % 2)) ∧
      total L (fun x => B x / 2) + d ≤ total L (fun x => (B x + A x) / 2) := by
  have hpeel : ∀ (l : List V), l.Nodup → ∀ (q : Nat), q ≤ total l (fun x => B x % 2) →
      ∃ A₁ : Board V,
        (∀ v, 0 < A₁ v → v ∈ l) ∧
        total l A₁ = q ∧
        total l (fun x => B x / 2) + q ≤ total l (fun x => (B x + A₁ x) / 2) := by
    intro l; induction l with
    | nil =>
      intro _ q hq; simp [total] at hq; subst hq
      exact ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), rfl, by simp [total]⟩
    | cons x t ih =>
      intro hnd q hq
      rw [List.nodup_cons] at hnd
      rw [total_cons] at hq
      by_cases hodd : B x % 2 = 1 ∧ 1 ≤ q
      · rcases ih hnd.2 (q - 1) (by omega) with ⟨A₁, hsupp, htot, hpair⟩
        let A₂ : Board V := fun v => if v = x then 1 else A₁ v
        have hA₂t : ∀ y ∈ t, A₂ y = A₁ y := fun y hy => by
          dsimp only [A₂]; have hne' : y ≠ x := fun h => hnd.1 (h ▸ hy); simp [hne']
        refine ⟨A₂, ?_, ?_, ?_⟩
        · intro v hv; dsimp only [A₂] at hv
          by_cases h : v = x
          · exact h ▸ List.mem_cons_self ..
          · simp only [h, ↓reduceIte] at hv; exact List.mem_cons_of_mem x (hsupp v hv)
        · rw [total_cons, total_congr (fun y hy => hA₂t y hy)]
          dsimp only [A₂]; simp only [↓reduceIte]; omega
        · rw [total_cons, total_cons]
          have hcon : total t (fun y => (B y + A₂ y) / 2) = total t (fun y => (B y + A₁ y) / 2) :=
            total_congr (fun y hy => by rw [hA₂t y hy])
          rw [hcon]; dsimp only [A₂]; simp only [↓reduceIte]; omega
      · have hq' : q ≤ total t (fun y => B y % 2) := by
          by_cases h1 : B x % 2 = 1
          · have : q = 0 := by omega
            omega
          · omega
        rcases ih hnd.2 q hq' with ⟨A₁, hsupp, htot, hpair⟩
        have hA₁x : A₁ x = 0 := by
          by_cases h : 0 < A₁ x; exact absurd (hsupp x h) hnd.1; omega
        refine ⟨A₁, fun v hv => List.mem_cons_of_mem x (hsupp v hv), ?_, ?_⟩
        · rw [total_cons, hA₁x]; omega
        · rw [total_cons, total_cons, hA₁x]; omega
  cases L with
  | nil => exact absurd rfl hne
  | cons x₀ t =>
    let o := total (x₀ :: t) (fun x => B x % 2)
    let q := min d o
    rcases hpeel (x₀ :: t) hL q (Nat.min_le_right d o) with ⟨A₁, hsupp1, htot1, hpair1⟩
    let A : Board V := fun v => A₁ v + (if v = x₀ then 2 * (d - q) else 0)
    refine ⟨A, ?_, ?_, ?_⟩
    · intro v hv; dsimp only [A] at hv
      by_cases h : v = x₀
      · exact h ▸ List.mem_cons_self ..
      · simp only [h, ↓reduceIte, Nat.add_zero] at hv; exact hsupp1 v hv
    · dsimp only [A]
      rw [total_add, total_ite_eq hL (List.mem_cons_self ..) (2 * (d - q)), htot1]
      dsimp only [q, o]; omega
    · rw [List.nodup_cons] at hL
      rw [total_cons, total_cons] at hpair1 ⊢
      have hcon : total t (fun y => (B y + A y) / 2) = total t (fun y => (B y + A₁ y) / 2) := by
        apply total_congr; intro y hy
        dsimp only [A]; have hne' : y ≠ x₀ := fun h => hL.1 (h ▸ hy); simp [hne']
      rw [hcon]; dsimp only [A]; simp only [↓reduceIte]; omega

private theorem upperLayerVerts_nodup {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (t : Nat) (ht : t ≤ D - 3) : (upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) t ht).Nodup := by
  cases t with
  | zero => exact nodup_singleton _
  | succ k => exact nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)

private theorem mem_upperLayerVerts_layer {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {t : Nat} {ht : t ≤ D - 3} {v : LambdaVert D s r3 r1}
    (hv : v ∈ upperLayerVerts t ht) : lambdaLayer v = t := by
  cases t with
  | zero => simp [upperLayerVerts] at hv; subst hv; rfl
  | succ k =>
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl

private theorem mem_upperLayersUpTo_layer {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {v : LambdaVert D s r3 r1} :
    ∀ {t : Nat} {ht : t ≤ D - 3}, v ∈ upperLayersUpTo t ht → lambdaLayer v ≤ t := by
  intro t; induction t with
  | zero => intro _ hv; simp [upperLayersUpTo] at hv; subst hv; exact Nat.le_refl 0
  | succ k ih =>
    intro hk hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact Nat.le_trans (ih h1) (Nat.le_succ k)
    · rw [mem_upperLayerVerts_layer h2]; exact Nat.le_refl _

private theorem groupVerts_nodup {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) : (groupVerts (D := D) (s := s) (r3 := r3) (r1 := r1) i).Nodup := by
  unfold groupVerts; split
  · exact nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange 3)
  · exact nodup_singleton _

private theorem groupVerts_ne_nil {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) : groupVerts (D := D) (s := s) (r3 := r3) (r1 := r1) i ≠ [] := by
  unfold groupVerts; split
  · intro h; have := congrArg List.length h; simp at this
  · simp

private theorem groupVerts_adj_mid {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) {v : LambdaVert D s r3 r1} (hv : v ∈ groupVerts i) :
    (LambdaTTF D s r3 r1).adj v (.mid i) := by
  unfold groupVerts at hv; split at hv
  · rcases List.mem_map.mp hv with ⟨t, _, rfl⟩
    simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hv; subst hv
    simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega

private theorem groupVerts_adj_disj {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {i j : Fin (r3 + r1)} (hne : i ≠ j) {u v : LambdaVert D s r3 r1}
    (hu : u ∈ groupVerts i) (hv : v ∈ groupVerts j) :
    (LambdaTTF D s r3 r1).adj u v := by
  unfold groupVerts at hu hv
  split at hu <;> split at hv
  · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
    simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; exact hne (Fin.ext this)
  · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    simp only [List.mem_singleton] at hv; subst hv
    simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hu; subst hu
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
    simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hu hv; subst hu; subst hv
    simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; exact hne (Fin.ext (by omega))

private theorem groupVerts_disj {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {i j : Fin (r3 + r1)} (hne : i ≠ j) {v : LambdaVert D s r3 r1}
    (hi : v ∈ groupVerts i) (hj : v ∈ groupVerts j) : False :=
  (LambdaTTF D s r3 r1).irrefl v (groupVerts_adj_disj hne hi hj)

private theorem vx_adj_groupVerts {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) {v : LambdaVert D s r3 r1} (hv : v ∈ groupVerts i) :
    (LambdaTTF D s r3 r1).adj .vx v := by
  unfold groupVerts at hv; split at hv
  · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hv; subst hv; simp [LambdaTTF, lambdaAdjBool]

private theorem split_k_pairs_list {V : Type} [DecidableEq V]
    (L : List V) (hL : L.Nodup) (B : Board V) :
    ∀ k : Nat, k ≤ total L (fun x => B x / 2) →
      ∃ B1 B2 : Board V,
        (∀ x, B1 x + B2 x ≤ B x) ∧
        (∀ x, 0 < B1 x → x ∈ L) ∧ (∀ x, 0 < B2 x → x ∈ L) ∧
        total L (fun x => B1 x / 2) = k ∧
        total L (fun x => B2 x / 2) = total L (fun x => B x / 2) - k := by
  induction L with
  | nil =>
    intro k hk; simp [total] at hk; subst hk
    exact ⟨fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl⟩
  | cons a t ih =>
    intro k hk
    rw [List.nodup_cons] at hL; rw [total_cons] at hk
    let take := min k (B a / 2)
    rcases ih hL.2 (k - take) (by omega) with ⟨B1t, B2t, hle, hs1, hs2, ht1, ht2⟩
    let B1 : Board V := fun x => if x = a then 2 * take else B1t x
    let B2 : Board V := fun x => if x = a then B a - 2 * take else B2t x
    have hB1t : ∀ y ∈ t, B1 y = B1t y := fun y hy => by
      dsimp only [B1]; have hne : y ≠ a := fun h => hL.1 (h ▸ hy); simp [hne]
    have hB2t : ∀ y ∈ t, B2 y = B2t y := fun y hy => by
      dsimp only [B2]; have hne : y ≠ a := fun h => hL.1 (h ▸ hy); simp [hne]
    refine ⟨B1, B2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; dsimp only [B1, B2]; by_cases h : x = a
      · subst h; simp only [↓reduceIte]; dsimp only [take]; omega
      · simp only [h, ↓reduceIte]; exact hle x
    · intro x hx; dsimp only [B1] at hx; by_cases h : x = a
      · exact h ▸ List.mem_cons_self ..
      · simp only [h, ↓reduceIte] at hx; exact List.mem_cons_of_mem a (hs1 x hx)
    · intro x hx; dsimp only [B2] at hx; by_cases h : x = a
      · exact h ▸ List.mem_cons_self ..
      · simp only [h, ↓reduceIte] at hx; exact List.mem_cons_of_mem a (hs2 x hx)
    · rw [total_cons, total_congr (fun y hy => by rw [hB1t y hy]), ht1]
      dsimp only [B1, take]; simp only [↓reduceIte]; omega
    · rw [total_cons, total_cons, total_congr (fun y hy => by rw [hB2t y hy]), ht2]
      dsimp only [B2, take]; simp only [↓reduceIte]; omega

def reqTwo {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) : (t : Nat) → t ≤ D - 3 → Nat
  | 0, _ => 2 - B .v0
  | k + 1, hk =>
    let rPrev := reqTwo B k (by omega)
    let j : Fin (D - 3) := ⟨k, by omega⟩
    max (rPrev - upPairs B j) (2 * rPrev - upMass B j)

theorem delivery_two {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (_hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (B : Board (LambdaVert D s r3 r1)) (havoid : ¬ Delivers (LambdaTTF D s r3 r1) B .v0 2) :
    ∀ (t : Nat) (ht : t ≤ D - 3),
      1 ≤ reqTwo B t ht ∧ reqTwo B t ht ≤ 2 * 2 ^ t ∧
      (∀ (k : Nat) (hk : k < t), upPairs B ⟨k, by omega⟩ < reqTwo B k (by omega)) ∧
      ∃ A : Board (LambdaVert D s r3 r1),
        (∀ v, 0 < A v → v ∈ upperLayerVerts t ht) ∧
        total (upperLayerVerts t ht) A = reqTwo B t ht ∧
        Delivers (LambdaTTF D s r3 r1) (addBoard (restrictBoard (upperLayersUpTo t ht) B) A) .v0 2 := by
  have root : B .v0 < 2 := Nat.lt_of_not_ge fun ge => havoid ⟨B,.refl _,ge⟩
  intro t; induction t with
  | zero =>
    intro ht
    refine ⟨by simp [reqTwo]; omega, by simp [reqTwo], fun _ hk => absurd hk (Nat.not_lt_zero _),
      single .v0 (2 - B .v0), ?_, ?_, ?_⟩
    · intro v hv; unfold single at hv; split at hv
      · subst_vars; exact List.mem_cons_self ..
      · omega
    · simp [upperLayerVerts, total, single, reqTwo]
    · refine ⟨addBoard (restrictBoard (upperLayersUpTo 0 ht) B) (single .v0 (2 - B .v0)), .refl _, ?_⟩
      simp [addBoard, single, restrictBoard, upperLayersUpTo]; omega
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hRk_pos, hRk_pow, hprev_lt, Ak, hAk_supp, hAk_tot, hAk_del⟩
    let j : Fin (D - 3) := ⟨k, by omega⟩
    let S := upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) (k + 1) hk
    let T := upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) k (by omega)
    have hST_disj : ∀ u ∈ S, u ∉ T := fun u huS huT => by
      have h1 := mem_upperLayerVerts_layer huS
      have h2 := mem_upperLayerVerts_layer huT; omega
    have hST_cb : ∀ u ∈ S, ∀ v ∈ T, (LambdaTTF D s r3 r1).adj u v := by
      intro u huS v hvT
      rcases List.mem_map.mp huS with ⟨ku, _, rfl⟩
      cases k with
      | zero =>
        simp only [T, upperLayerVerts, List.mem_singleton] at hvT; subst hvT
        simp [LambdaTTF, lambdaAdjBool]
      | succ k' =>
        rcases List.mem_map.mp hvT with ⟨kv, _, rfl⟩
        simp [LambdaTTF, lambdaAdjBool]
    have hS_pairs : ∀ C : Board (LambdaVert D s r3 r1),
        total S (fun u => C u / 2) = upPairs C j := fun C => by
      simp only [S, upperLayerVerts, total_map, upPairs, j]
    have hS_odds : total S (fun u => B u % 2) = upOdds B j := by
      simp only [S, upperLayerVerts, total_map, upOdds, j]
    have hp_lt : upPairs B j < reqTwo B k (by omega) := by
      apply Classical.byContradiction; intro hge
      have hcap : total T Ak ≤ total S (fun u => B u / 2) := by rw [hAk_tot, hS_pairs]; omega
      rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) S T
        (upperLayerVerts_nodup (k + 1) hk) (upperLayerVerts_nodup k (by omega))
        hST_disj hST_cb B Ak hAk_supp hcap with ⟨E1, hr1, hAkE1⟩
      have hdisj_up : ∀ v ∈ upperLayersUpTo (D := D) (s := s) (r3 := r3) (r1 := r1) k (by omega), v ∉ S :=
        fun v hv1 hv2 => by
          have h1 := mem_upperLayersUpTo_layer hv1
          have h2 := mem_upperLayerVerts_layer hv2; omega
      have hle_B : leBoard (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) (restrictBoard S B)) B := fun v => by
        unfold addBoard restrictBoard
        by_cases h1 : v ∈ upperLayersUpTo k (by omega)
        · have h2 : v ∉ S := hdisj_up v h1; simp [h1, h2]
        · by_cases h2 : v ∈ S <;> simp [h1, h2]
      rcases reach_mono (LambdaTTF D s r3 r1) hle_B (reach_add_left _ _ hr1) with ⟨E2, hr2, hE2⟩
      have hle_Ak : leBoard (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) Ak) E2 := fun v => by
        have := hE2 v; have := hAkE1 v; unfold addBoard at *; omega
      rcases delivers_mono (LambdaTTF D s r3 r1) hle_Ak hAk_del with ⟨Ef, hrf, hEf⟩
      exact havoid ⟨Ef, reach_trans hr2 hrf, hEf⟩
    let d := reqTwo B k (by omega) - upPairs B j
    have hRsucc_eq : reqTwo B (k + 1) hk = d + (d - upOdds B j) := by
      change max (reqTwo B k (by omega) - upPairs B j) (2 * reqTwo B k (by omega) - upMass B j) = _
      have hm := upMass_eq B j; dsimp only [d]; rw [Nat.max_def]; split <;> omega
    have hS_ne : S ≠ [] := by
      have hlen : S.length = s j := by simp [S, upperLayerVerts, j]
      have hge := hs j; intro hnil; rw [hnil] at hlen; simp at hlen; omega
    rcases exists_pair_booster S (upperLayerVerts_nodup (k + 1) hk) hS_ne B d with
      ⟨A_new, hAn_supp, hAn_tot, hAn_pair⟩
    have hAn_tot' : total S A_new = reqTwo B (k + 1) hk := by
      rw [hAn_tot, hS_odds, hRsucc_eq]
    refine ⟨by omega, ?_, ?_, A_new, hAn_supp, hAn_tot', ?_⟩
    · rw [hRsucc_eq, Nat.pow_succ]; omega
    · intro k' hk'
      by_cases heq : k' = k
      · subst heq; exact hp_lt
      · exact hprev_lt k' (by omega)
    · -- Dispatch `R_k` pairs from `restrictBoard S (B + A_new)` onto `T` to form `Ak`!
      have hcap : total T Ak ≤ total S (fun u => (addBoard B A_new) u / 2) := by
        rw [hAk_tot]; dsimp only [addBoard]
        have := hAn_pair; rw [hS_pairs] at this; dsimp only [d] at this; omega
      rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) S T
        (upperLayerVerts_nodup (k + 1) hk) (upperLayerVerts_nodup k (by omega))
        hST_disj hST_cb (addBoard B A_new) Ak hAk_supp hcap with ⟨E1, hr1, hAkE1⟩
      have hdisj_up : ∀ v ∈ upperLayersUpTo (D := D) (s := s) (r3 := r3) (r1 := r1) k (by omega), v ∉ S :=
        fun v hv1 hv2 => by
          have h1 := mem_upperLayersUpTo_layer hv1
          have h2 := mem_upperLayerVerts_layer hv2; omega
      have hle_comb : leBoard
          (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) (restrictBoard S (addBoard B A_new)))
          (addBoard (restrictBoard (upperLayersUpTo (k + 1) hk) B) A_new) := fun v => by
        unfold addBoard restrictBoard
        change (if v ∈ upperLayersUpTo k (by omega) then B v else 0) +
               (if v ∈ upperLayerVerts (k + 1) hk then B v + A_new v else 0) ≤
               (if v ∈ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk then B v else 0) + A_new v
        by_cases h1 : v ∈ upperLayersUpTo k (by omega)
        · have h2 : v ∉ upperLayerVerts (k + 1) hk := hdisj_up v h1
          have hmem : v ∈ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk :=
            List.mem_append.mpr (Or.inl h1)
          simp only [h1, h2, hmem, ↓reduceIte, Nat.add_zero]; omega
        · by_cases h2 : v ∈ upperLayerVerts (k + 1) hk
          · have hmem : v ∈ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk :=
              List.mem_append.mpr (Or.inr h2)
            simp only [h1, h2, hmem, ↓reduceIte, Nat.zero_add]; omega
          · have hnm : v ∉ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk := fun h =>
              (List.mem_append.mp h).elim h1 h2
            simp only [h1, h2, hnm, ↓reduceIte, Nat.add_zero]; omega
      rcases reach_mono (LambdaTTF D s r3 r1) hle_comb (reach_add_left _ _ hr1) with ⟨E2, hr2, hE2⟩
      have hle_Ak : leBoard (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) Ak) E2 := fun v => by
        have := hE2 v; have := hAkE1 v; unfold addBoard at *; omega
      rcases delivers_mono (LambdaTTF D s r3 r1) hle_Ak hAk_del with ⟨Ef, hrf, hEf⟩
      exact ⟨Ef, reach_trans hr2 hrf, hEf⟩

theorem upper_ceiling {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hstar : StarWidthCond D s)
    (B : Board (LambdaVert D s r3 r1))
    (hp_lt : ∀ (k : Nat) (hk : k < D - 3), upPairs B ⟨k, hk⟩ < reqTwo B k (by omega)) :
    min 2 (B .v0) + total (List.finRange (D - 3)) (fun j => upPairs B j + upOdds B j) + reqTwo B (D - 3) (Nat.le_refl _) ≤
      2 + sumUp D s := by
  let isB : Fin (D - 3) → Bool := fun j =>
    decide (upOdds B j < reqTwo B j.val (by omega) - upPairs B j)
  have hprefix : ∀ (t : Nat) (ht : t ≤ D - 3),
      let pref := (List.finRange t).map (fun x : Fin t => (⟨x.val, by omega⟩ : Fin (D - 3)))
      let b := total pref (fun j => if isB j then 1 else 0)
      reqTwo B t ht ≤ 2 * 2 ^ b ∧
      min 2 (B .v0) + total pref (fun j => upPairs B j + upOdds B j) + reqTwo B t ht + total pref (fun j => if isB j then s j else 0) ≤
        2 + total pref s + (2 ^ (b + 1) - 2) := by
    intro t; induction t with
    | zero =>
      intro ht; simp [reqTwo]; omega
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨ihR, ihSum⟩
      let j : Fin (D - 3) := ⟨k, by omega⟩
      have hsplit_pref :
          (List.finRange (k + 1)).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin (D - 3))) =
          (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3))) ++ [j] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map]; rfl
      have htot_step : ∀ f : Fin (D - 3) → Nat,
          total ((List.finRange (k + 1)).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin (D - 3)))) f =
          total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) f + f j := fun f => by
        rw [hsplit_pref, total_append, total_cons, total_nil, Nat.add_zero]
      dsimp only at ihR ihSum ⊢
      rw [htot_step (fun j => if isB j then 1 else 0),
          htot_step (fun j => upPairs B j + upOdds B j), htot_step (fun j => if isB j then s j else 0), htot_step s]
      have hM := upMass_eq B j
      have ho := upOdds_le_s B j
      have hp := hp_lt k (by omega)
      have hRk_eq : reqTwo B (k + 1) hk = max (reqTwo B k (by omega) - upPairs B j) (2 * reqTwo B k (by omega) - upMass B j) := rfl
      by_cases hBj : isB j = true
      · have hgt : upOdds B j < reqTwo B k (by omega) - upPairs B j := by
          simpa [isB, j] using hBj
        simp only [hBj, ↓reduceIte]
        have hRval : reqTwo B (k + 1) hk = 2 * reqTwo B k (by omega) - upMass B j := by
          rw [hRk_eq]; omega
        have hpow1 : 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) =
            2 * 2 ^ total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) := by
          rw [Nat.pow_succ]; omega
        have hpow2 : 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1 + 1) =
            2 * 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) := by
          rw [Nat.pow_succ]; omega
        have hpow_ge : 2 ≤ 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) := by
          have : 1 ≤ 2 ^ total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) :=
            Nat.one_le_pow _ _ (by omega)
          omega
        constructor <;> omega
      · have hle : reqTwo B k (by omega) - upPairs B j ≤ upOdds B j := by
          have : ¬ (upOdds B j < reqTwo B k (by omega) - upPairs B j) := by simpa [isB, j] using hBj
          omega
        have hfalse : isB j = false := by cases hc : isB j; rfl; exact absurd hc hBj
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hp' : upPairs B j < reqTwo B k (by omega) := hp
        have hRval : reqTwo B (k + 1) hk = reqTwo B k (by omega) - upPairs B j := by
          change max (reqTwo B k (by omega) - upPairs B j) (2 * reqTwo B k (by omega) - upMass B j) = _
          rw [Nat.max_def]; split <;> omega
        rw [hRval]
        constructor <;> omega
  have hfull := (hprefix (D - 3) (Nat.le_refl _)).2
  have hmap_id : (List.finRange (D - 3)).map (fun x : Fin (D - 3) => (⟨x.val, x.isLt⟩ : Fin (D - 3))) =
      List.finRange (D - 3) := by
    have : (fun x : Fin (D - 3) => (⟨x.val, x.isLt⟩ : Fin (D - 3))) = id := by funext x; rfl
    rw [this, List.map_id]
  rw [hmap_id] at hfull
  unfold sumUp
  by_cases hb0 : total (List.finRange (D - 3)) (fun j => if isB j then 1 else 0) = 0
  · rw [hb0] at hfull; simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.add_zero] at hfull; omega
  · have hst := hstar isB (by omega); omega

theorem activate {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (mult : Fin (r3+r1) → Nat)
    (hcap : total (List.finRange (r3+r1)) (fun i =>
      let r := 2 * mult i - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) ≤ botPool B) :
    let botVerts := (List.finRange (r3 + r1)).map .mid
      ++ (List.finRange (r3 + r1)).flatMap groupVerts ++ [.vx]
    ∃ E : Board (LambdaVert D s r3 r1),
      Reach (LambdaTTF D s r3 r1) (restrictBoard botVerts B) E ∧
      midPairs B + total (List.finRange (r3+r1)) mult ≤ midPairs E := by
  intro botVerts
  let I := List.finRange (r3+r1)
  have hI : I.Nodup := List.nodup_finRange _
  let rOf : Fin (r3 + r1) → Nat := fun i => 2 * mult i - B (.mid i) % 2
  let Iminus := I.filter (fun i => decide (grpPairs B i < rOf i))
  let Iplus := I.filter (fun i => decide (rOf i ≤ grpPairs B i))
  let Iout := (List.finRange (r3 + r1)).filter (fun i => decide (i ∉ I))
  have hIm_nd : Iminus.Nodup := nodup_filter _ hI
  have hIp_nd : Iplus.Nodup := nodup_filter _ hI
  have hIo_nd : Iout.Nodup := nodup_filter _ (List.nodup_finRange _)
  have hboost_each : ∀ i : Fin (r3 + r1), ∃ Ai : Board (LambdaVert D s r3 r1),
      (∀ v, 0 < Ai v → v ∈ groupVerts i) ∧
      total (groupVerts i) Ai = (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i) ∧
      grpPairs B i + (rOf i - grpPairs B i) ≤ total (groupVerts i) (fun v => (B v + Ai v) / 2) :=
    fun i => exists_pair_booster (groupVerts i) (groupVerts_nodup i) (groupVerts_ne_nil i) B (rOf i - grpPairs B i)
  let A_grp : Fin (r3 + r1) → Board (LambdaVert D s r3 r1) := fun i => Classical.choose (hboost_each i)
  have hAg_supp : ∀ i v, 0 < A_grp i v → v ∈ groupVerts i := fun i => (Classical.choose_spec (hboost_each i)).1
  have hAg_tot : ∀ i, total (groupVerts i) (A_grp i) = (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i) :=
    fun i => (Classical.choose_spec (hboost_each i)).2.1
  have hAg_pair : ∀ i, grpPairs B i + (rOf i - grpPairs B i) ≤ total (groupVerts i) (fun v => (B v + A_grp i v) / 2) :=
    fun i => (Classical.choose_spec (hboost_each i)).2.2
  have hsplit_plus : ∀ i : Fin (r3 + r1),
      ∃ p : Board (LambdaVert D s r3 r1) × Board (LambdaVert D s r3 r1),
        (∀ x, p.1 x + p.2 x ≤ B x) ∧
        (∀ x, 0 < p.1 x → x ∈ groupVerts i) ∧ (∀ x, 0 < p.2 x → x ∈ groupVerts i) ∧
        total (groupVerts i) (fun x => p.1 x / 2) = min (rOf i) (grpPairs B i) ∧
        total (groupVerts i) (fun x => p.2 x / 2) = grpPairs B i - min (rOf i) (grpPairs B i) := fun i => by
    rcases split_k_pairs_list (groupVerts i) (groupVerts_nodup i) B
      (min (rOf i) (grpPairs B i)) (Nat.min_le_right _ _) with ⟨B1, B2, h1, h2, h3, h4, h5⟩
    exact ⟨⟨B1, B2⟩, h1, h2, h3, h4, h5⟩
  let Buse : Fin (r3 + r1) → Board (LambdaVert D s r3 r1) := fun i => (Classical.choose (hsplit_plus i)).1
  let Bsp : Fin (r3 + r1) → Board (LambdaVert D s r3 r1) := fun i => (Classical.choose (hsplit_plus i)).2
  have hBsp_le : ∀ i x, Buse i x + Bsp i x ≤ B x := fun i => (Classical.choose_spec (hsplit_plus i)).1
  have hBu_supp : ∀ i x, 0 < Buse i x → x ∈ groupVerts i := fun i => (Classical.choose_spec (hsplit_plus i)).2.1
  have hBs_supp : ∀ i x, 0 < Bsp i x → x ∈ groupVerts i := fun i => (Classical.choose_spec (hsplit_plus i)).2.2.1
  have hBu_pairs : ∀ i, total (groupVerts i) (fun x => Buse i x / 2) = min (rOf i) (grpPairs B i) :=
    fun i => (Classical.choose_spec (hsplit_plus i)).2.2.2.1
  have hBs_pairs : ∀ i, total (groupVerts i) (fun x => Bsp i x / 2) = grpPairs B i - min (rOf i) (grpPairs B i) :=
    fun i => (Classical.choose_spec (hsplit_plus i)).2.2.2.2
  let S_groups := Iout ++ Iplus
  have hSg_nd : S_groups.Nodup := nodup_append_disj hIo_nd hIp_nd (fun i hi1 hi2 => by
    have h1 : i ∉ I := by simpa [Iout] using hi1
    have h2 : i ∈ I := (List.mem_filter.mp hi2).1
    exact h1 h2)
  have hSg_disj_Im : ∀ i ∈ S_groups, i ∉ Iminus := fun i hi1 hi2 => by
    have hm := List.mem_filter.mp hi2
    rcases List.mem_append.mp hi1 with ho | hp
    · have h1 : i ∉ I := by simpa [Iout] using ho
      exact h1 hm.1
    · have h2 := List.mem_filter.mp hp
      simp only [decide_eq_true_eq] at hm h2; omega
  let S_sup : List (LambdaVert D s r3 r1) := .vx :: S_groups.flatMap groupVerts
  let T_dem : List (LambdaVert D s r3 r1) := Iminus.flatMap groupVerts
  have hSsup_nd : S_sup.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · intro hmem; rcases List.mem_flatMap.mp hmem with ⟨i, _, hv⟩
      unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
      · simp at hv
    · exact nodup_flatMap_disj hSg_nd (fun i _ => groupVerts_nodup i)
        (fun i _ j _ hne v hi hj => groupVerts_disj hne hi hj)
  have hTdem_nd : T_dem.Nodup := nodup_flatMap_disj hIm_nd (fun i _ => groupVerts_nodup i)
    (fun i _ j _ hne v hi hj => groupVerts_disj hne hi hj)
  have hST_disj : ∀ u ∈ S_sup, u ∉ T_dem := fun u huS huT => by
    rcases List.mem_flatMap.mp huT with ⟨j, hj, huj⟩
    rcases List.mem_cons.mp huS with rfl | huG
    · unfold groupVerts at huj; split at huj
      · rcases List.mem_map.mp huj with ⟨_, _, hc⟩; cases hc
      · simp at huj
    · rcases List.mem_flatMap.mp huG with ⟨i, hi, hui⟩
      have hne : i ≠ j := fun h => hSg_disj_Im i hi (h ▸ hj)
      exact groupVerts_disj hne hui huj
  have hST_cb : ∀ u ∈ S_sup, ∀ v ∈ T_dem, (LambdaTTF D s r3 r1).adj u v := fun u huS v hvT => by
    rcases List.mem_flatMap.mp hvT with ⟨j, hj, hvj⟩
    rcases List.mem_cons.mp huS with rfl | huG
    · exact vx_adj_groupVerts j hvj
    · rcases List.mem_flatMap.mp huG with ⟨i, hi, hui⟩
      have hne : i ≠ j := fun h => hSg_disj_Im i hi (h ▸ hj)
      exact groupVerts_adj_disj hne hui hvj
  let B_sup : Board (LambdaVert D s r3 r1) := fun v =>
    if v = .vx then B .vx
    else total Iout (fun i => if v ∈ groupVerts i then B v else 0) +
         total Iplus (fun i => Bsp i v)
  let A_dem : Board (LambdaVert D s r3 r1) := fun v =>
    total Iminus (fun i => A_grp i v)
  have hAdem_on : ∀ j ∈ Iminus, ∀ v ∈ groupVerts j, A_dem v = A_grp j v := fun j hj v hv => by
    dsimp only [A_dem]
    have hcongr : total Iminus (fun i => A_grp i v) = total Iminus (fun i => if i = j then A_grp j v else 0) := by
      apply total_congr; intro i _
      by_cases h : i = j
      · subst h; simp
      · simp only [h, ↓reduceIte]
        by_cases hpos : 0 < A_grp i v
        · exact absurd (hAg_supp i v hpos) (fun hi => groupVerts_disj h hi hv)
        · omega
    rw [hcongr, total_ite_eq hIm_nd hj]
  have hAdem_supp : ∀ v, 0 < A_dem v → v ∈ T_dem := fun v hv => by
    dsimp only [A_dem] at hv
    have hex : ∃ i ∈ Iminus, 0 < A_grp i v := by
      apply Classical.byContradiction; intro hno
      have hz : total Iminus (fun i => A_grp i v) = 0 :=
        total_zero_of_all_zero (fun i hi => by
          by_cases hp : 0 < A_grp i v; exact absurd ⟨i, hi, hp⟩ hno; omega)
      omega
    rcases hex with ⟨i, hi, hpos⟩
    exact List.mem_flatMap.mpr ⟨i, hi, hAg_supp i v hpos⟩
  have hAdem_tot : total T_dem A_dem =
      total Iminus (fun i => (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i)) := by
    simp only [T_dem, total_flatMap]
    apply total_congr; intro j hj
    rw [total_congr (fun v hv => hAdem_on j hj v hv), hAg_tot j]
  have hBsup_vx : B_sup .vx = B .vx := by simp [B_sup]
  have hBsup_out : ∀ j ∈ Iout, ∀ v ∈ groupVerts j, B_sup v = B v := fun j hj v hv => by
    have hvne : v ≠ .vx := by
      intro h; subst h; unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
      · simp at hv
    dsimp only [B_sup]; simp only [hvne, ↓reduceIte]
    have h1 : total Iout (fun i => if v ∈ groupVerts i then B v else 0) = B v := by
      have hc : total Iout (fun i => if v ∈ groupVerts i then B v else 0) =
          total Iout (fun i => if i = j then B v else 0) := by
        apply total_congr; intro i _
        by_cases h : i = j
        · subst h; simp [hv]
        · have hni : v ∉ groupVerts i := fun hi => groupVerts_disj h hi hv
          simp [h, hni]
      rw [hc, total_ite_eq hIo_nd hj]
    have h2 : total Iplus (fun i => Bsp i v) = 0 := total_zero_of_all_zero (fun i hi => by
      have hne : i ≠ j := fun h => by
        have h1' : j ∉ I := by simpa [Iout] using hj
        have h2' : i ∈ I := (List.mem_filter.mp hi).1
        exact h1' (h ▸ h2')
      by_cases hp : 0 < Bsp i v; exact absurd (hBs_supp i v hp) (fun hi' => groupVerts_disj hne hi' hv); omega)
    omega
  have hBsup_plus : ∀ j ∈ Iplus, ∀ v ∈ groupVerts j, B_sup v = Bsp j v := fun j hj v hv => by
    have hvne : v ≠ .vx := by
      intro h; subst h; unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
      · simp at hv
    dsimp only [B_sup]; simp only [hvne, ↓reduceIte]
    have h1 : total Iout (fun i => if v ∈ groupVerts i then B v else 0) = 0 :=
      total_zero_of_all_zero (fun i hi => by
        have hne : i ≠ j := fun h => by
          have h1' : i ∉ I := by simpa [Iout] using hi
          have h2' : j ∈ I := (List.mem_filter.mp hj).1
          exact h1' (h ▸ h2')
        have hni : v ∉ groupVerts i := fun hi' => groupVerts_disj hne hi' hv
        simp [hni])
    have h2 : total Iplus (fun i => Bsp i v) = Bsp j v := by
      have hc : total Iplus (fun i => Bsp i v) = total Iplus (fun i => if i = j then Bsp j v else 0) := by
        apply total_congr; intro i _
        by_cases h : i = j
        · subst h; simp
        · simp only [h, ↓reduceIte]
          by_cases hp : 0 < Bsp i v; exact absurd (hBs_supp i v hp) (fun hi' => groupVerts_disj h hi' hv); omega
      rw [hc, total_ite_eq hIp_nd hj]
    omega
  have hBsup_pairs : total S_sup (fun v => B_sup v / 2) =
      B .vx / 2 + total Iout (grpPairs B) + total Iplus (fun i => grpPairs B i - rOf i) := by
    simp only [S_sup, total_cons, hBsup_vx, S_groups, List.flatMap_append, total_append, total_flatMap]
    have h1 : total Iout (fun j => total (groupVerts j) (fun v => B_sup v / 2)) = total Iout (grpPairs B) :=
      total_congr (fun j hj => total_congr (fun v hv => by rw [hBsup_out j hj v hv]))
    have h2 : total Iplus (fun j => total (groupVerts j) (fun v => B_sup v / 2)) =
        total Iplus (fun i => grpPairs B i - rOf i) := by
      apply total_congr; intro j hj
      rw [total_congr (fun v hv => by rw [hBsup_plus j hj v hv]), hBs_pairs j]
      have hge : rOf j ≤ grpPairs B j := by
        have := (List.mem_filter.mp hj).2; simpa using this
      rw [Nat.min_eq_left hge]
    rw [h1, h2]; omega
  have hpartition_all : ∀ f : Fin (r3 + r1) → Nat,
      total (List.finRange (r3 + r1)) f = total Iout f + total Iminus f + total Iplus f := by
    intro f
    have h1 : total (List.finRange (r3 + r1)) f =
        total ((List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I))) f + total Iout f := by
      have haux : ∀ l : List (Fin (r3 + r1)),
          total l f = total (l.filter (fun i => decide (i ∈ I))) f + total (l.filter (fun i => decide (i ∉ I))) f := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          by_cases h : a ∈ I <;> simp [h, total_cons, ih] <;> omega
      exact haux (List.finRange (r3 + r1))
    have hperm : total ((List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I))) f = total I f := by
      have hnd1 : ((List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I))).Nodup :=
        nodup_filter _ (List.nodup_finRange _)
      have hmem_iff : ∀ x, x ∈ (List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I)) ↔ x ∈ I := fun x => by
        simp [List.mem_filter]
      exact total_nodup_perm_eq _ _ hnd1 hI hmem_iff f
    have hsplitI : total I f = total Iminus f + total Iplus f := by
      have haux : ∀ l : List (Fin (r3 + r1)),
          total l f = total (l.filter (fun i => decide (grpPairs B i < rOf i))) f +
                      total (l.filter (fun i => decide (rOf i ≤ grpPairs B i))) f := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          by_cases h : grpPairs B a < rOf a
          · have h2 : ¬ (rOf a ≤ grpPairs B a) := by omega
            simp [h, h2, total_cons]; omega
          · have h2 : rOf a ≤ grpPairs B a := by omega
            simp [h, h2, total_cons]; omega
      exact haux I
    omega
  have hcap_split : total T_dem A_dem ≤ total S_sup (fun v => B_sup v / 2) := by
    rw [hAdem_tot, hBsup_pairs]
    have hpool := hpartition_all (grpPairs B)
    have hI_split : total I (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) =
        total Iminus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) +
        total Iplus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) := by
      have haux : ∀ l : List (Fin (r3 + r1)),
          total l (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) =
          total (l.filter (fun i => decide (grpPairs B i < rOf i))) (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) +
          total (l.filter (fun i => decide (rOf i ≤ grpPairs B i))) (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          by_cases h : grpPairs B a < rOf a
          · have h2 : ¬ (rOf a ≤ grpPairs B a) := by omega
            simp [h, h2, total_cons]; omega
          · have h2 : rOf a ≤ grpPairs B a := by omega
            simp [h, h2, total_cons]; omega
      exact haux I
    have hIm_eq : total Iminus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) =
        total Iminus (grpPairs B) +
        total Iminus (fun i => (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i)) := by
      rw [← total_add]; apply total_congr; intro i hi
      have hlt : grpPairs B i < rOf i := by have := (List.mem_filter.mp hi).2; simpa using this
      omega
    have hIp_eq : total Iplus (grpPairs B) =
        total Iplus rOf + total Iplus (fun i => grpPairs B i - rOf i) := by
      rw [← total_add]; apply total_congr; intro i hi
      have hge : rOf i ≤ grpPairs B i := by have := (List.mem_filter.mp hi).2; simpa using this
      omega
    have hIp_le : total Iplus rOf ≤ total Iplus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) :=
      total_le_on Iplus _ _ (fun _ _ => by omega)
    unfold botPool at hcap; dsimp only [rOf,I] at *; omega
  rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) S_sup T_dem hSsup_nd hTdem_nd
    hST_disj hST_cb B_sup A_dem hAdem_supp hcap_split with ⟨E1, hr1, hAdemE1⟩
  let B_rest : Board (LambdaVert D s r3 r1) := fun v =>
    (if ∃ i : Fin (r3 + r1), v = .mid i then B v else 0) +
    total Iminus (fun i => if v ∈ groupVerts i then B v else 0) +
    total Iplus (fun i => Buse i v)
  have hsplit_init : leBoard (addBoard B_rest (restrictBoard S_sup B_sup)) (restrictBoard botVerts B) := fun v => by
    unfold addBoard restrictBoard
    by_cases hvB : v ∈ botVerts
    · simp only [hvB, ↓reduceIte]
      cases v with
      | v0 | up _ _ =>
        exfalso; unfold botVerts at hvB
        rcases List.mem_append.mp hvB with h1 | h2
        · rcases List.mem_append.mp h1 with hm | hg
          · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
          · rcases List.mem_flatMap.mp hg with ⟨i, _, hi⟩
            unfold groupVerts at hi; split at hi
            · rcases List.mem_map.mp hi with ⟨_, _, hc⟩; cases hc
            · simp at hi
        · simp at h2
      | vx =>
        have hvxS : LambdaVert.vx ∈ S_sup := List.mem_cons_self ..
        have h1 : ¬ ∃ i : Fin (r3 + r1), (LambdaVert.vx : LambdaVert D s r3 r1) = .mid i := by rintro ⟨_, hc⟩; cases hc
        have h2 : total Iminus (fun i => if (LambdaVert.vx : LambdaVert D s r3 r1) ∈ groupVerts i then B .vx else 0) = 0 :=
          total_zero_of_all_zero (fun i _ => by
            have hnv : (LambdaVert.vx : LambdaVert D s r3 r1) ∉ groupVerts i := by
              intro hm; unfold groupVerts at hm; split at hm
              · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
              · simp at hm
            simp [hnv])
        have h3 : total Iplus (fun i => Buse i .vx) = 0 := total_zero_of_all_zero (fun i _ => by
          by_cases hp : 0 < Buse i .vx
          · have hm := hBu_supp i .vx hp; unfold groupVerts at hm; split at hm
            · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
            · simp at hm
          · omega)
        dsimp only [B_rest]; simp only [h1, ↓reduceIte, h2, h3, hvxS, hBsup_vx]; omega
      | mid i =>
        have hmi : ∃ j : Fin (r3 + r1), (LambdaVert.mid i : LambdaVert D s r3 r1) = .mid j := ⟨i, rfl⟩
        have hnotS : (LambdaVert.mid i : LambdaVert D s r3 r1) ∉ S_sup := by
          intro hm; rcases List.mem_cons.mp hm with hc | hfl
          · cases hc
          · rcases List.mem_flatMap.mp hfl with ⟨j, _, hj⟩
            unfold groupVerts at hj; split at hj
            · rcases List.mem_map.mp hj with ⟨_, _, hc⟩; cases hc
            · simp at hj
        have h2 : total Iminus (fun j => if (LambdaVert.mid i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.mid i) else 0) = 0 :=
          total_zero_of_all_zero (fun j _ => by
            have hnv : (LambdaVert.mid i : LambdaVert D s r3 r1) ∉ groupVerts j := by
              intro hm; unfold groupVerts at hm; split at hm
              · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
              · simp at hm
            simp [hnv])
        have h3 : total Iplus (fun j => Buse j (.mid i)) = 0 := total_zero_of_all_zero (fun j _ => by
          by_cases hp : 0 < Buse j (.mid i)
          · have hm := hBu_supp j (.mid i) hp; unfold groupVerts at hm; split at hm
            · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
            · simp at hm
          · omega)
        dsimp only [B_rest]; simp only [hmi, ↓reduceIte, h2, h3, hnotS]; omega
      | bot3 i t =>
        let g : Fin (r3 + r1) := ⟨i.val, by omega⟩
        have hvg : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts g := by
          unfold groupVerts; simp only [g, i.isLt, ↓reduceDIte]
          exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
        have hnm : ¬ ∃ j : Fin (r3 + r1), (LambdaVert.bot3 i t : LambdaVert D s r3 r1) = .mid j := by rintro ⟨_, hc⟩; cases hc
        by_cases hgI : g ∈ I
        · by_cases hgM : grpPairs B g < rOf g
          · have hmemM : g ∈ Iminus := List.mem_filter.mpr ⟨hgI, by simpa using hgM⟩
            have hnotS : LambdaVert.bot3 i t ∉ S_sup := fun h => hST_disj _ h (List.mem_flatMap.mpr ⟨g, hmemM, hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) = B (.bot3 i t) := by
              have hc : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) =
                  total Iminus (fun j => if j = g then B (.bot3 i t) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp [hvg]
                · have hni : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj => groupVerts_disj h hj hvg
                  simp [h, hni]
              rw [hc, total_ite_eq hIm_nd hmemM]
            have h3 : total Iplus (fun j => Buse j (.bot3 i t)) = 0 := total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => by
                have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
              by_cases hp : 0 < Buse j (.bot3 i t); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hnotS]; omega
          · have hmemP : g ∈ Iplus := List.mem_filter.mpr ⟨hgI, by simp only [decide_eq_true_eq]; omega⟩
            have hinS : LambdaVert.bot3 i t ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inr hmemP), hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) = 0 :=
              total_zero_of_all_zero (fun j hj => by
                have hne : j ≠ g := fun h => by
                  have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
                have hni : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
                simp [hni])
            have h3 : total Iplus (fun j => Buse j (.bot3 i t)) = Buse g (.bot3 i t) := by
              have hc : total Iplus (fun j => Buse j (.bot3 i t)) = total Iplus (fun j => if j = g then Buse g (.bot3 i t) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp
                · simp only [h, ↓reduceIte]
                  by_cases hp : 0 < Buse j (.bot3 i t); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj h hj' hvg); omega
              rw [hc, total_ite_eq hIp_nd hmemP]
            have h4 := hBsup_plus g hmemP _ hvg
            have h5 := hBsp_le g (.bot3 i t)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
        · have hmemO : g ∈ Iout := List.mem_filter.mpr ⟨List.mem_finRange g, by simpa using hgI⟩
          have hinS : LambdaVert.bot3 i t ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inl hmemO), hvg⟩)
          have h2 : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) = 0 :=
            total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
              have hni : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
              simp [hni])
          have h3 : total Iplus (fun j => Buse j (.bot3 i t)) = 0 := total_zero_of_all_zero (fun j hj => by
            have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
            by_cases hp : 0 < Buse j (.bot3 i t); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
          have h4 := hBsup_out g hmemO _ hvg
          dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
      | bot1 i =>
        let g : Fin (r3 + r1) := ⟨r3 + i.val, by omega⟩
        have hvg : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts g := by
          unfold groupVerts
          have hge : ¬ (g.val < r3) := by dsimp only [g]; omega
          simp only [hge, ↓reduceDIte, List.mem_singleton]
          have hsub : g.val - r3 = i.val := by dsimp only [g]; omega
          simp [hsub]
        have hnm : ¬ ∃ j : Fin (r3 + r1), (LambdaVert.bot1 i : LambdaVert D s r3 r1) = .mid j := by rintro ⟨_, hc⟩; cases hc
        by_cases hgI : g ∈ I
        · by_cases hgM : grpPairs B g < rOf g
          · have hmemM : g ∈ Iminus := List.mem_filter.mpr ⟨hgI, by simpa using hgM⟩
            have hnotS : LambdaVert.bot1 i ∉ S_sup := fun h => hST_disj _ h (List.mem_flatMap.mpr ⟨g, hmemM, hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) = B (.bot1 i) := by
              have hc : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) =
                  total Iminus (fun j => if j = g then B (.bot1 i) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp [hvg]
                · have hni : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj => groupVerts_disj h hj hvg
                  simp [h, hni]
              rw [hc, total_ite_eq hIm_nd hmemM]
            have h3 : total Iplus (fun j => Buse j (.bot1 i)) = 0 := total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => by
                have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
              by_cases hp : 0 < Buse j (.bot1 i); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hnotS]; omega
          · have hmemP : g ∈ Iplus := List.mem_filter.mpr ⟨hgI, by simp only [decide_eq_true_eq]; omega⟩
            have hinS : LambdaVert.bot1 i ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inr hmemP), hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) = 0 :=
              total_zero_of_all_zero (fun j hj => by
                have hne : j ≠ g := fun h => by
                  have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
                have hni : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
                simp [hni])
            have h3 : total Iplus (fun j => Buse j (.bot1 i)) = Buse g (.bot1 i) := by
              have hc : total Iplus (fun j => Buse j (.bot1 i)) = total Iplus (fun j => if j = g then Buse g (.bot1 i) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp
                · simp only [h, ↓reduceIte]
                  by_cases hp : 0 < Buse j (.bot1 i); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj h hj' hvg); omega
              rw [hc, total_ite_eq hIp_nd hmemP]
            have h4 := hBsup_plus g hmemP _ hvg
            have h5 := hBsp_le g (.bot1 i)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
        · have hmemO : g ∈ Iout := List.mem_filter.mpr ⟨List.mem_finRange g, by simpa using hgI⟩
          have hinS : LambdaVert.bot1 i ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inl hmemO), hvg⟩)
          have h2 : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) = 0 :=
            total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
              have hni : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
              simp [hni])
          have h3 : total Iplus (fun j => Buse j (.bot1 i)) = 0 := total_zero_of_all_zero (fun j hj => by
            have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
            by_cases hp : 0 < Buse j (.bot1 i); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
          have h4 := hBsup_out g hmemO _ hvg
          dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
    · -- `v ∉ botVerts`: so `v` is `v0` or `up j k`, hence `B_rest v = 0` and `v ∉ S_sup`!
      simp only [hvB, ↓reduceIte]
      have hnotS : v ∉ S_sup := fun h => hvB (by
        unfold botVerts
        rcases List.mem_cons.mp h with rfl | hfl
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
        · rcases List.mem_flatMap.mp hfl with ⟨i, _, hi⟩
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hi⟩)))))
      have hnm : ¬ ∃ j : Fin (r3 + r1), v = .mid j := by
        rintro ⟨j, rfl⟩
        exact hvB (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))
      have hng : ∀ j : Fin (r3 + r1), v ∉ groupVerts j := fun j hj =>
        hvB (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hj⟩)))))
      have h2 : total Iminus (fun j => if v ∈ groupVerts j then B v else 0) = 0 :=
        total_zero_of_all_zero (fun j _ => by simp [hng j])
      have h3 : total Iplus (fun j => Buse j v) = 0 := total_zero_of_all_zero (fun j _ => by
        by_cases hp : 0 < Buse j v; exact absurd (hBu_supp j v hp) (hng j); omega)
      dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hnotS]; omega
  rcases reach_mono (LambdaTTF D s r3 r1) hsplit_init (reach_add_left _ B_rest hr1) with ⟨E2, hr2, hE2⟩
  have hfire_all : ∀ (J : List (Fin (r3 + r1))), J.Nodup → (∀ i ∈ J, i ∈ I) →
      ∀ (C : Board (LambdaVert D s r3 r1)),
        (∀ i : Fin (r3 + r1), B (.mid i) ≤ C (.mid i)) →
        (∀ i ∈ J, rOf i ≤ total (groupVerts i) (fun v => C v / 2)) →
        ∃ Ef : Board (LambdaVert D s r3 r1),
          Reach (LambdaTTF D s r3 r1) C Ef ∧
          (∀ i : Fin (r3 + r1), B (.mid i) + (if i ∈ J then rOf i else 0) ≤ Ef (.mid i)) := by
    intro J; induction J with
    | nil =>
      intro _ _ C hCmid _
      exact ⟨C, .refl _, fun i => by simpa using hCmid i⟩
    | cons a t ih =>
      intro hnd hsub C hCmid hCgrp
      rw [List.nodup_cons] at hnd
      have ha_cap : total [(LambdaVert.mid a : LambdaVert D s r3 r1)] (single (.mid a) (rOf a)) ≤
          total (groupVerts a) (fun v => C v / 2) := by
        simp only [total_cons, total_nil, Nat.add_zero, single, ↓reduceIte]
        exact hCgrp a (List.mem_cons_self ..)
      have ha_disj : ∀ u ∈ groupVerts a, u ∉ [(LambdaVert.mid a : LambdaVert D s r3 r1)] := fun u hu hm => by
        simp only [List.mem_singleton] at hm; subst hm
        unfold groupVerts at hu; split at hu
        · rcases List.mem_map.mp hu with ⟨_, _, hc⟩; cases hc
        · simp at hu
      have ha_cb : ∀ u ∈ groupVerts a, ∀ v ∈ [(LambdaVert.mid a : LambdaVert D s r3 r1)], (LambdaTTF D s r3 r1).adj u v := fun u hu v hv => by
        simp only [List.mem_singleton] at hv; subst hv; exact groupVerts_adj_mid a hu
      rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) (groupVerts a) [.mid a]
        (groupVerts_nodup a) (nodup_singleton _) ha_disj ha_cb C (single (.mid a) (rOf a))
        (fun v hv => by
          unfold single at hv
          by_cases h : v = .mid a
          · subst h; exact List.mem_cons_self ..
          · simp [h] at hv)
        ha_cap with ⟨Ea, hra, hEa⟩
      let C_keep : Board (LambdaVert D s r3 r1) := fun v => if v ∈ groupVerts a then 0 else C v
      have hsplit_C : leBoard (addBoard C_keep (restrictBoard (groupVerts a) C)) C := fun v => by
        unfold addBoard restrictBoard; dsimp only [C_keep]; by_cases h : v ∈ groupVerts a <;> simp [h]
      rcases reach_mono (LambdaTTF D s r3 r1) hsplit_C (reach_add_left _ C_keep hra) with ⟨C', hrC', hC'⟩
      have hC'_mid : ∀ i : Fin (r3 + r1), B (.mid i) ≤ C' (.mid i) := fun i => by
        have h1 := hC' (.mid i); unfold addBoard at h1; dsimp only [C_keep] at h1
        have hnm : (LambdaVert.mid i : LambdaVert D s r3 r1) ∉ groupVerts a := by
          intro hm; unfold groupVerts at hm; split at hm
          · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
          · simp at hm
        simp only [hnm, ↓reduceIte] at h1; have := hCmid i; omega
      have hC'_a : B (.mid a) + rOf a ≤ C' (.mid a) := by
        have h1 := hC' (.mid a); have h2 := hEa (.mid a)
        unfold addBoard at h1; unfold single at h2; dsimp only [C_keep] at h1
        have hnm : (LambdaVert.mid a : LambdaVert D s r3 r1) ∉ groupVerts a := ha_disj (.mid a) |> fun h hm => h hm (List.mem_cons_self ..)
        simp only [hnm, ↓reduceIte] at h1 h2; have := hCmid a; omega
      have hC'_grp : ∀ i ∈ t, rOf i ≤ total (groupVerts i) (fun v => C' v / 2) := fun i hi => by
        have hne : i ≠ a := fun h => hnd.1 (h ▸ hi)
        have hle : total (groupVerts i) (fun v => C v / 2) ≤ total (groupVerts i) (fun v => C' v / 2) := by
          apply total_le_total; intro v hv
          have h1 := hC' v; unfold addBoard at h1; dsimp only [C_keep] at h1
          have hna : v ∉ groupVerts a := fun ha => groupVerts_disj hne hv ha
          simp only [hna, ↓reduceIte] at h1; omega
        exact Nat.le_trans (hCgrp i (List.mem_cons_of_mem a hi)) hle
      let C_body : Board (LambdaVert D s r3 r1) := fun v => if v = .mid a then C' (.mid a) - rOf a else C' v
      have hsplit_a : leBoard (addBoard C_body (single (.mid a) (rOf a))) C' := fun v => by
        unfold addBoard single; dsimp only [C_body]
        by_cases h : v = .mid a
        · subst h; simp only [↓reduceIte]; omega
        · simp [h]
      have hCb_mid : ∀ i : Fin (r3 + r1), B (.mid i) ≤ C_body (.mid i) := fun i => by
        dsimp only [C_body]; by_cases h : i = a
        · subst h; simp only [↓reduceIte]; omega
        · have hne : (LambdaVert.mid i : LambdaVert D s r3 r1) ≠ LambdaVert.mid a := fun hc => h (by injection hc)
          simp only [hne, ↓reduceIte]; exact hC'_mid i
      have hCb_grp : ∀ i ∈ t, rOf i ≤ total (groupVerts i) (fun v => C_body v / 2) := fun i hi => by
        have heq : total (groupVerts i) (fun v => C_body v / 2) = total (groupVerts i) (fun v => C' v / 2) := by
          apply total_congr; intro v hv
          dsimp only [C_body]
          have hne : v ≠ .mid a := fun h => by
            subst h; unfold groupVerts at hv; split at hv
            · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
            · simp at hv
          simp [hne]
        rw [heq]; exact hC'_grp i hi
      rcases ih hnd.2 (fun i hi => hsub i (List.mem_cons_of_mem a hi)) C_body hCb_mid hCb_grp with ⟨Ef0, hr0, hEf0⟩
      rcases reach_mono (LambdaTTF D s r3 r1) hsplit_a (reach_add_right _ (single (.mid a) (rOf a)) hr0) with ⟨Ef, hrf, hEf⟩
      refine ⟨Ef, reach_trans hrC' hrf, fun i => ?_⟩
      have h1 := hEf (.mid i); have h2 := hEf0 i
      unfold addBoard single at h1
      by_cases h : i = a
      · subst h; simp only [List.mem_cons_self, ↓reduceIte, hnd.1] at h1 h2 ⊢; omega
      · have hne : (LambdaVert.mid i : LambdaVert D s r3 r1) ≠ LambdaVert.mid a := fun hc => h (by injection hc)
        simp only [List.mem_cons, h, false_or, hne, ↓reduceIte, Nat.add_zero] at h1 h2 ⊢; omega
  have hE2_mid : ∀ i : Fin (r3 + r1), B (.mid i) ≤ E2 (.mid i) := fun i => by
    have h1 := hE2 (.mid i); unfold addBoard at h1; dsimp only [B_rest] at h1
    have hmi : ∃ j : Fin (r3 + r1), (LambdaVert.mid i : LambdaVert D s r3 r1) = .mid j := ⟨i, rfl⟩
    have hite : (if ∃ j : Fin (r3 + r1), (LambdaVert.mid i : LambdaVert D s r3 r1) = .mid j then B (.mid i) else 0) = B (.mid i) := by
      simp
    rw [hite] at h1; omega
  have hE2_grp : ∀ i ∈ I, rOf i ≤ total (groupVerts i) (fun v => E2 v / 2) := fun i hi => by
    by_cases hM : grpPairs B i < rOf i
    · have hiM : i ∈ Iminus := List.mem_filter.mpr ⟨hi, by simpa using hM⟩
      have hle : total (groupVerts i) (fun v => (B v + A_grp i v) / 2) ≤ total (groupVerts i) (fun v => E2 v / 2) := by
        apply total_le_total; intro v hv
        have h1 := hE2 v; have h2 := hAdemE1 v; have h3 := hAdem_on i hiM v hv
        unfold addBoard at h1; dsimp only [B_rest] at h1
        have hBm : B v ≤ total Iminus (fun j => if v ∈ groupVerts j then B v else 0) := by
          have := le_total_mem Iminus (fun j => if v ∈ groupVerts j then B v else 0) hiM
          simp only [hv, ↓reduceIte] at this; exact this
        omega
      have hp := hAg_pair i; omega
    · have hiP : i ∈ Iplus := List.mem_filter.mpr ⟨hi, by simp only [decide_eq_true_eq]; omega⟩
      have hle : total (groupVerts i) (fun v => Buse i v / 2) ≤ total (groupVerts i) (fun v => E2 v / 2) := by
        apply total_le_total; intro v hv
        have h1 := hE2 v; unfold addBoard at h1; dsimp only [B_rest] at h1
        have hBu := le_total_mem Iplus (fun j => Buse j v) hiP
        omega
      have hp := hBu_pairs i; rw [Nat.min_eq_left (by omega)] at hp; omega
  rcases hfire_all I hI (fun _ h => h) E2 hE2_mid hE2_grp with ⟨Ef, hrf, hEf⟩
  refine ⟨Ef, reach_trans hr2 hrf, ?_⟩
  unfold midPairs
  have hstep : total (List.finRange (r3 + r1)) (fun i => B (.mid i) / 2 + (if i ∈ I then mult i else 0)) ≤
      total (List.finRange (r3 + r1)) (fun i => Ef (.mid i) / 2) := by
    apply total_le_total; intro i _
    have h1 := hEf i
    by_cases h : i ∈ I
    · simp only [h, ↓reduceIte] at h1 ⊢; dsimp only [rOf] at h1; omega
    · simp only [h, ↓reduceIte] at h1 ⊢; omega
  rw [total_add] at hstep
  simpa only [I,List.mem_finRange,↓reduceIte] using hstep

theorem insufficient {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (B : Board (LambdaVert D s r3 r1)) (havoid : ¬ Delivers (LambdaTTF D s r3 r1) B .v0 2)
    (mult : Fin (r3+r1) → Nat)
    (hIlen : reqTwo B (D - 3) (Nat.le_refl _) ≤ midPairs B + total (List.finRange (r3+r1)) mult) :
    botPool B < total (List.finRange (r3+r1)) (fun i =>
      let r := 2 * mult i - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) := by
  apply Classical.byContradiction; intro hge
  have hcap : total (List.finRange (r3+r1)) (fun i =>
      let r := 2 * mult i - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) ≤ botPool B := by omega
  rcases delivery_two hD hs B havoid (D - 3) (Nat.le_refl _) with ⟨_, _, _, A_top, hAt_supp, hAt_tot, hAt_del⟩
  rcases activate B mult hcap with ⟨E_bot, hr_bot, hEbot_pairs⟩
  let botVerts : List (LambdaVert D s r3 r1) :=
    (List.finRange (r3 + r1)).map .mid ++ (List.finRange (r3 + r1)).flatMap groupVerts ++ [.vx]
  let upVerts := upperLayersUpTo (D := D) (s := s) (r3 := r3) (r1 := r1) (D - 3) (Nat.le_refl _)
  have hdisj_ub : ∀ v ∈ upVerts, v ∉ botVerts := fun v hv1 hv2 => by
    have h1 := mem_upperLayersUpTo_layer hv1
    unfold botVerts at hv2
    rcases List.mem_append.mp hv2 with h2 | h3
    · rcases List.mem_append.mp h2 with hm | hg
      · rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp [lambdaLayer] at h1; omega
      · rcases List.mem_flatMap.mp hg with ⟨i, _, hi⟩
        unfold groupVerts at hi; split at hi
        · rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp [lambdaLayer] at h1; omega
        · simp only [List.mem_singleton] at hi; subst hi; simp [lambdaLayer] at h1; omega
    · simp only [List.mem_singleton] at h3; subst h3; simp [lambdaLayer] at h1; omega
  have hle_B : leBoard (addBoard (restrictBoard upVerts B) (restrictBoard botVerts B)) B := fun v => by
    unfold addBoard restrictBoard
    by_cases h1 : v ∈ upVerts
    · have h2 : v ∉ botVerts := hdisj_ub v h1; simp [h1, h2]
    · by_cases h2 : v ∈ botVerts <;> simp [h1, h2]
  let M_verts : List (LambdaVert D s r3 r1) := (List.finRange (r3 + r1)).map .mid
  let T_top := upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) (D - 3) (Nat.le_refl _)
  have hM_nd : M_verts.Nodup := nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)
  have hMT_disj : ∀ u ∈ M_verts, u ∉ T_top := fun u huM huT => by
    rcases List.mem_map.mp huM with ⟨_, _, rfl⟩
    have := mem_upperLayerVerts_layer huT; simp [lambdaLayer] at this; omega
  have hMT_cb : ∀ u ∈ M_verts, ∀ v ∈ T_top, (LambdaTTF D s r3 r1).adj u v := fun u huM v hvT => by
    rcases List.mem_map.mp huM with ⟨_, _, rfl⟩
    have hD3 : D - 3 = (D - 4) + 1 := by omega
    have hlay := mem_upperLayerVerts_layer hvT
    cases v with
    | up j k =>
      simp only [lambdaLayer] at hlay
      simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega
    | v0 | mid _ | bot3 _ _ | bot1 _ | vx => simp [lambdaLayer] at hlay; omega
  have hcap_top : total T_top A_top ≤ total M_verts (fun u => E_bot u / 2) := by
    rw [hAt_tot]; simp only [M_verts, total_map]
    exact Nat.le_trans hIlen hEbot_pairs
  rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) M_verts T_top hM_nd (upperLayerVerts_nodup (D - 3) (Nat.le_refl _))
    hMT_disj hMT_cb E_bot A_top hAt_supp hcap_top with ⟨E_top, hr_top, hAt_le⟩
  rcases reach_mono (LambdaTTF D s r3 r1) (restrictBoard_le M_verts E_bot) hr_top with ⟨E_mid, hr_mid0, hE_mid⟩
  have hr_mid := reach_trans hr_bot hr_mid0
  have hAt_E_mid : leBoard A_top E_mid := fun v => Nat.le_trans (hAt_le v) (hE_mid v)
  rcases reach_mono (LambdaTTF D s r3 r1) hle_B (reach_add_left _ (restrictBoard upVerts B) hr_mid) with ⟨E2, hr2, hE2⟩
  have hle_fin : leBoard (addBoard (restrictBoard upVerts B) A_top) E2 := fun v => by
    have := hE2 v; have := hAt_E_mid v; unfold addBoard at *; omega
  rcases delivers_mono (LambdaTTF D s r3 r1) hle_fin hAt_del with ⟨Ef, hrf, hEf⟩
  exact havoid ⟨Ef, reach_trans hr2 hrf, hEf⟩

theorem insufficient_one {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (B : Board (LambdaVert D s r3 r1)) (havoid : ¬ Delivers (LambdaTTF D s r3 r1) B .v0 1)
    (mult : Fin (r3+r1) → Nat)
    (hIlen : upperReq B (D - 3) (Nat.le_refl _) ≤ midPairs B + total (List.finRange (r3+r1)) mult) :
    botPool B < total (List.finRange (r3+r1)) (fun i =>
      let r := 2 * mult i - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) := by
  apply Classical.byContradiction; intro hge
  have hcap : total (List.finRange (r3+r1)) (fun i =>
      let r := 2 * mult i - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) ≤ botPool B := by omega
  rcases lemma_2_1_delivery hD hs B havoid (D - 3) (Nat.le_refl _) with ⟨_, _, _, A_top, hAt_supp, hAt_tot, hAt_del⟩
  rcases activate B mult hcap with ⟨E_bot, hr_bot, hEbot_pairs⟩
  let botVerts : List (LambdaVert D s r3 r1) :=
    (List.finRange (r3 + r1)).map .mid ++ (List.finRange (r3 + r1)).flatMap groupVerts ++ [.vx]
  let upVerts := upperLayersUpTo (D := D) (s := s) (r3 := r3) (r1 := r1) (D - 3) (Nat.le_refl _)
  have hdisj_ub : ∀ v ∈ upVerts, v ∉ botVerts := fun v hv1 hv2 => by
    have h1 := mem_upperLayersUpTo_layer hv1
    unfold botVerts at hv2
    rcases List.mem_append.mp hv2 with h2 | h3
    · rcases List.mem_append.mp h2 with hm | hg
      · rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp [lambdaLayer] at h1; omega
      · rcases List.mem_flatMap.mp hg with ⟨i, _, hi⟩
        unfold groupVerts at hi; split at hi
        · rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp [lambdaLayer] at h1; omega
        · simp only [List.mem_singleton] at hi; subst hi; simp [lambdaLayer] at h1; omega
    · simp only [List.mem_singleton] at h3; subst h3; simp [lambdaLayer] at h1; omega
  have hle_B : leBoard (addBoard (restrictBoard upVerts B) (restrictBoard botVerts B)) B := fun v => by
    unfold addBoard restrictBoard
    by_cases h1 : v ∈ upVerts
    · have h2 : v ∉ botVerts := hdisj_ub v h1; simp [h1, h2]
    · by_cases h2 : v ∈ botVerts <;> simp [h1, h2]
  let M_verts : List (LambdaVert D s r3 r1) := (List.finRange (r3 + r1)).map .mid
  let T_top := upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) (D - 3) (Nat.le_refl _)
  have hM_nd : M_verts.Nodup := nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)
  have hMT_disj : ∀ u ∈ M_verts, u ∉ T_top := fun u huM huT => by
    rcases List.mem_map.mp huM with ⟨_, _, rfl⟩
    have := mem_upperLayerVerts_layer huT; simp [lambdaLayer] at this; omega
  have hMT_cb : ∀ u ∈ M_verts, ∀ v ∈ T_top, (LambdaTTF D s r3 r1).adj u v := fun u huM v hvT => by
    rcases List.mem_map.mp huM with ⟨_, _, rfl⟩
    have hD3 : D - 3 = (D - 4) + 1 := by omega
    have hlay := mem_upperLayerVerts_layer hvT
    cases v with
    | up j k =>
      simp only [lambdaLayer] at hlay
      simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega
    | v0 | mid _ | bot3 _ _ | bot1 _ | vx => simp [lambdaLayer] at hlay; omega
  have hcap_top : total T_top A_top ≤ total M_verts (fun u => E_bot u / 2) := by
    rw [hAt_tot]; simp only [M_verts, total_map]
    exact Nat.le_trans hIlen hEbot_pairs
  rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) M_verts T_top hM_nd (upperLayerVerts_nodup (D - 3) (Nat.le_refl _))
    hMT_disj hMT_cb E_bot A_top hAt_supp hcap_top with ⟨E_top, hr_top, hAt_le⟩
  rcases reach_mono (LambdaTTF D s r3 r1) (restrictBoard_le M_verts E_bot) hr_top with ⟨E_mid, hr_mid0, hE_mid⟩
  have hr_mid := reach_trans hr_bot hr_mid0
  have hAt_E_mid : leBoard A_top E_mid := fun v => Nat.le_trans (hAt_le v) (hE_mid v)
  rcases reach_mono (LambdaTTF D s r3 r1) hle_B (reach_add_left _ (restrictBoard upVerts B) hr_mid) with ⟨E2, hr2, hE2⟩
  have hle_fin : leBoard (addBoard (restrictBoard upVerts B) A_top) E2 := fun v => by
    have := hE2 v; have := hAt_E_mid v; unfold addBoard at *; omega
  rcases delivers_mono (LambdaTTF D s r3 r1) hle_fin hAt_del with ⟨Ef, hrf, hEf⟩
  exact havoid ⟨Ef, reach_trans hr2 hrf, hEf⟩

end BlockCost
