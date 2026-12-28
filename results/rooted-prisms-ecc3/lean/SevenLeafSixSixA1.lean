import SevenLeafSixSixA0

/-! # Shape `6A` (`FFHH`) — Part 1: Induced `subGraph` Reduction, Menger Helpers, `case_c_eq_h3`, and `case_c_eq_h4`

    Contains:
    1. `FFHH.subGraph` on `S := K ∪ {r, w₁, w₂, w₃, w₄}` with `subGraph_upN : UpN D.subGraph ⟨r, _⟩`,
       `subGraph_delivers`, and `subGraph_mass` — eliminates pairless extra components `O \ K`
       once and for all for every potential engine!
    2. Reusable transport & Menger helpers: `can_hub4_r`, `send_one_from_comp`, `send_one_from_extra`,
       `pair_to_hub_extra`, `full_half_four`, `menger2_cut_or_flow`, `menger2_three_sinks`,
       `cut_M1_to_q_or_w1`, `cut_M1_half_to_q`.
    3. `R_no_w3_and_core`: when `K_out \ {h₃}` wins, `R'` misses `w₃` and `R_core \ {h₄}` misses `w₄`.
    4. `trio_h3_dispatch`: unified closure of all cut patterns `(q₁, q₂, h₃)` via `single_cut_trio_contradiction`,
       `two_cut_trio_contradiction`, and `c_eq_h3_three_cuts_contradiction` on `D.subGraph`.
    5. `FFHH.case_c_eq_h3` (no maximality of `R` needed!) and `FFHH.case_c_eq_h4`. -/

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

namespace FFHH
variable {C : Board V} (D : FFHH G r C)

/-! ## Section 1: Induced Subgraph `D.subGraph` on `K ∪ {r, w₁, w₂, w₃, w₄}` -/

abbrev S (D : FFHH G r C) (v : V) : Prop := D.K v ∨ v = r ∨ D.AllD v

theorem S_r : D.S r := .inr (.inl rfl)
theorem S_w1 : D.S D.w₁ := .inr (.inr (.inl rfl))
theorem S_w2 : D.S D.w₂ := .inr (.inr (.inr (.inl rfl)))
theorem S_w3 : D.S D.w₃ := .inr (.inr (.inr (.inr (.inl rfl))))
theorem S_w4 : D.S D.w₄ := .inr (.inr (.inr (.inr (.inr rfl))))

theorem sub_eq_K {x : {v // D.S v}}
    (hr : x ≠ ⟨r, D.S_r⟩) (hw1 : x ≠ ⟨D.w₁, D.S_w1⟩) (hw2 : x ≠ ⟨D.w₂, D.S_w2⟩)
    (hw3 : x ≠ ⟨D.w₃, D.S_w3⟩) (hw4 : x ≠ ⟨D.w₄, D.S_w4⟩) : D.K x.1 := by
  rcases x.2 with k | e | ha
  · exact k
  · exact absurd (Subtype.ext e) hr
  · rcases ha with e | e | e | e
    · exact absurd (Subtype.ext e) hw1
    · exact absurd (Subtype.ext e) hw2
    · exact absurd (Subtype.ext e) hw3
    · exact absurd (Subtype.ext e) hw4

private noncomputable def filterSub (P : V → Prop) : List V → List {v // P v}
  | [] => []
  | v :: xs => by classical exact if h : P v then ⟨v, h⟩ :: filterSub P xs else filterSub P xs

private theorem mem_filterSub {P : V → Prop} : ∀ (xs : List V) (x : {v // P v}),
    x ∈ filterSub P xs ↔ x.1 ∈ xs
  | [], x => by simp [filterSub]
  | v :: xs, x => by
    classical
    simp only [filterSub]
    by_cases h : P v
    · rw [dif_pos h, List.mem_cons, List.mem_cons, mem_filterSub xs x]
      exact ⟨fun hm => hm.elim (fun e => .inl (congrArg Subtype.val e)) .inr,
        fun hm => hm.elim (fun e => .inl (Subtype.ext e)) .inr⟩
    · rw [dif_neg h, List.mem_cons, mem_filterSub xs x]
      exact ⟨.inr, fun hm => hm.elim (fun e => absurd (e ▸ x.2) h) id⟩

private theorem nodup_filterSub {P : V → Prop} : ∀ (xs : List V), xs.Nodup → (filterSub P xs).Nodup
  | [], _ => List.nodup_nil
  | v :: xs, nd => by
    classical
    rw [List.nodup_cons] at nd
    simp only [filterSub]
    by_cases h : P v
    · rw [dif_pos h, List.nodup_cons]
      exact ⟨fun hm => nd.1 ((mem_filterSub xs ⟨v, h⟩).1 hm), nodup_filterSub xs nd.2⟩
    · rw [dif_neg h]; exact nodup_filterSub xs nd.2

private theorem total_filterSub_split {P : V → Prop} (f : V → Nat) :
    ∀ (xs : List V),
      total xs f = total (filterSub P xs) (fun x => f x.1) + total xs (fun v => @ite _ (P v) (Classical.propDecidable _) 0 (f v))
  | [] => by simp [filterSub, total]
  | v :: xs => by
    classical
    simp only [filterSub, total]
    have ih := total_filterSub_split (P := P) f xs
    by_cases h : P v
    · rw [dif_pos h, if_pos h]; simp only [total]; omega
    · rw [dif_neg h, if_neg h]; omega

private theorem length_filterSub_split {P : V → Prop} :
    ∀ (xs : List V),
      xs.length = (filterSub P xs).length + total xs (fun v => @ite _ (P v) (Classical.propDecidable _) 0 1)
  | [] => by simp [filterSub, total]
  | v :: xs => by
    classical
    simp only [filterSub, total, List.length_cons]
    have ih := length_filterSub_split (P := P) xs
    by_cases h : P v
    · rw [dif_pos h, if_pos h, List.length_cons]; omega
    · rw [dif_neg h, if_neg h]; omega

noncomputable def subGraph : Graph {v // D.S v} where
  verts := filterSub D.S G.verts
  nodup := nodup_filterSub G.verts G.nodup
  complete := fun x => (mem_filterSub G.verts x).2 (G.complete x.1)
  adj := fun u v => G.adj u.1 v.1
  irrefl := fun v => G.irrefl v.1
  symm := fun h => G.symm h

theorem subGraph_mass {f : V → Nat} (hf : ∀ v, ¬ D.S v → f v = 0) :
    mass D.subGraph (fun x => f x.1) = mass G f := by
  classical
  have h := total_filterSub_split (P := D.S) f G.verts
  have h0 : total G.verts (fun v => @ite _ (D.S v) (Classical.propDecidable _) 0 (f v)) = 0 := by
    have hc : total G.verts (fun v => @ite _ (D.S v) (Classical.propDecidable _) 0 (f v)) = total G.verts (fun _ => 0) :=
      total_congr fun v _ => by
        by_cases hv : D.S v
        · simp [hv]
        · simp [hv, hf v hv]
    refine hc.trans ?_
    induction G.verts with
    | nil => rfl
    | cons _ _ ih => simp [total, ih]
  change total (filterSub D.S G.verts) (fun x => f x.1) = total G.verts f; omega

/-- Every boundary vertex of `V \ S` (`O \ K`) is `r` or a door `wᵢ ~ r`, so `UpN G r → UpN D.subGraph ⟨r, _⟩`! -/
theorem subGraph_upN : UpN D.subGraph ⟨r, D.S_r⟩ := by
  classical
  intro BH hBH
  let BG : Board V := fun v => if h : D.S v then BH ⟨v, h⟩ else 1
  have hmass : G.order ≤ mass G BG := by
    have h1 := total_filterSub_split (P := D.S) BG G.verts
    have h2 := length_filterSub_split (P := D.S) G.verts
    have heq1 : total (filterSub D.S G.verts) (fun x => BG x.1) = mass D.subGraph BH :=
      total_congr fun x _ => by simp [BG, x.2]
    have heq2 : total G.verts (fun v => @ite _ (D.S v) (Classical.propDecidable _) 0 (BG v)) =
        total G.verts (fun v => @ite _ (D.S v) (Classical.propDecidable _) 0 1) :=
      total_congr fun v _ => by
        by_cases h : D.S v
        · simp [h]
        · simp [BG, h]
    change G.verts.length ≤ total G.verts BG
    have hBH' : (filterSub D.S G.verts).length ≤ mass D.subGraph BH := hBH
    omega
  obtain ⟨B', hreach, hbr⟩ := D.up BG hmass
  have hind : ∀ B, Reach G BG B →
      Solves D.subGraph BH ⟨r, D.S_r⟩ ∨
      (Reach D.subGraph BH (fun x => B x.1) ∧ ∀ v, ¬ D.S v → B v = 1) := by
    intro B hr
    induction hr with
    | refl =>
      right; refine ⟨?_, fun v nv => by simp [BG, nv]⟩
      have heq : (fun x : {v // D.S v} => BG x.1) = BH := funext fun x => by simp [BG, x.2]
      rw [heq]; exact Reach.refl BH
    | @tail B₁ B₂ hr₁ hst ih =>
      rcases ih with hsol | ⟨hrH, hout⟩
      · exact .inl hsol
      · obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
        have hSu : D.S u := Classical.byContradiction fun nu => by have := hout u nu; omega
        by_cases hSv : D.S v
        · right
          refine ⟨hrH.tail ⟨⟨u, hSu⟩, ⟨v, hSv⟩, huv, hu2, hbu, hbv, fun x xu xv =>
            hrest x.1 (fun e => xu (Subtype.ext e)) (fun e => xv (Subtype.ext e))⟩, fun x nx => ?_⟩
          have xu : x ≠ u := fun e => nx (e ▸ hSu)
          have xv : x ≠ v := fun e => nx (e ▸ hSv)
          rw [hrest x xu xv, hout x nx]
        · have nuK : ¬ D.K u := fun ku => by
            have ov : D.O v := Classical.byContradiction fun no => by
              rcases D.only_zero v ((D.not_O_iff_zero v).1 no) with rfl | rfl | rfl | rfl | rfl
              · exact hSv D.S_r
              · exact hSv D.S_w1
              · exact hSv D.S_w2
              · exact hSv D.S_w3
              · exact hSv D.S_w4
            exact hSv (.inl (ku.tail huv ov))
          have hSu' := hSu
          rcases hSu' with ku | ur | ud
          · exact absurd ku nuK
          · subst u; left; exact ⟨fun x => B₁ x.1, hrH, by dsimp; omega⟩
          · left
            have hur : D.subGraph.adj ⟨u, hSu⟩ ⟨r, D.S_r⟩ := D.allD_adj_r ud
            exact ⟨hop (fun x => B₁ x.1) ⟨u, hSu⟩ ⟨r, D.S_r⟩,
              hrH.tail (hop_step hur hu2), by
                have ne : (⟨r, D.S_r⟩ : {v // D.S v}) ≠ ⟨u, hSu⟩ := fun e => by
                  have hre : r = u := congrArg Subtype.val e
                  exact G.irrefl _ (hre ▸ D.allD_adj_r ud)
                simp [hop, ne]⟩
  rcases hind B' hreach with hsol | ⟨hrH, _⟩
  · exact hsol
  · exact ⟨fun x => B' x.1, hrH, hbr⟩

/-- Pebbling moves in `D.subGraph` lift identically to `G`! -/
theorem subGraph_delivers {BH : Board {v // D.S v}} {BG : Board V} {t : {v // D.S v}} {k : Nat}
    (hle : ∀ x : {v // D.S v}, BH x ≤ BG x.1) (hd : Delivers D.subGraph BH t k) :
    Delivers G BG t.1 k := by
  classical
  obtain ⟨B', hr, hbt⟩ := hd
  have hlift : ∀ B, Reach D.subGraph BH B → ∃ BG', Reach G BG BG' ∧ ∀ x : {v // D.S v}, B x ≤ BG' x.1 := by
    intro B hr'
    induction hr' with
    | refl => exact ⟨BG, Reach.refl BG, hle⟩
    | @tail B₁ B₂ _ hst ih =>
      obtain ⟨BG₁, hrG, hle₁⟩ := ih
      obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
      have huvG : G.adj u.1 v.1 := huv
      have huG : 2 ≤ BG₁ u.1 := Nat.le_trans hu2 (hle₁ u)
      refine ⟨hop BG₁ u.1 v.1, hrG.tail (hop_step huvG huG), fun x => ?_⟩
      by_cases xu : x = u
      · subst x; have := hle₁ u; simp [hop]; omega
      · by_cases xv : x = v
        · subst x; have ne : v.1 ≠ u.1 := fun e => G.irrefl _ (e ▸ huvG)
          have := hle₁ v; simp [hop, ne]; omega
        · have ne1 : x.1 ≠ u.1 := fun e => xu (Subtype.ext e)
          have ne2 : x.1 ≠ v.1 := fun e => xv (Subtype.ext e)
          rw [hrest x xu xv]; simp [hop, ne1, ne2]; exact hle₁ x
  obtain ⟨BG', hrG, hle'⟩ := hlift B' hr
  exact ⟨BG', hrG, Nat.le_trans hbt (hle' t)⟩

theorem single_sub_eq {a : {v // D.S v}} {k : Nat} (x : {v // D.S v}) :
    single a k x = single a.1 k x.1 := by
  by_cases e : x = a
  · subst e; simp [single]
  · have ne : x.1 ≠ a.1 := fun h => e (Subtype.ext h)
    simp [single, e, ne]

/-! ## Section 2: Reusable Transport & Menger Helpers -/

theorem can_hub4_r (_ : FFHH G r C) {h w : V} (hw : G.adj h w) (wr : G.adj w r) :
    Can G (single h 4) (single r 1) :=
  Can.deliver.2 (hub_four_delivers hw wr)

theorem send_one_from_comp (_ : FFHH G r C) {U : V → Prop} {a u z : V}
    (j : Join G U a u) (uz : G.adj u z) (nz : ¬ U z) :
    Can G (onSet U ⊞ single a 2) (single z 1) :=
  LeafFiveProof.FFFH.comp_send_rim (single a 2) (by simp [single]) j uz nz

theorem send_one_from_extra (_ : FFHH G r C) {U : V → Prop} {z u t : V}
    (j : Join G U z u) (ut : G.adj u t) (nt : ¬ U t) :
    Can G (onSet U ⊞ single z 1) (single t 1) := by
  classical
  have h1 : Can G (onSet (fun v => U v ∧ v ≠ z) ⊞ single z 2) (single t 1) :=
    (go j ut nt).more fun v => by
      by_cases e : v = z
      · subst v; simp [addBoard, onSet, single, j.first]
      · by_cases sv : U v <;> simp [addBoard, onSet, single, e, sv]
  exact h1.more fun v => by
    by_cases e : v = z
    · subst v; simp [addBoard, onSet, single, j.first]
    · by_cases sv : U v <;> simp [addBoard, onSet, single, e, sv]

theorem pair_to_hub_extra (_ : FFHH G r C) {a h : V} (ah : G.adj a h) :
    Can G (single a 2 ⊞ single h 1) (single h 2) :=
  ((Can.move ah).left (single h 1)).less fun v => by
    by_cases e : v = h <;> simp [addBoard, single, e]

theorem full_half_four (_ : FFHH G r C) {P : Board V} {h w : V} (f : FullAt G r C P h w) :
    mass G (fun v => P v / 2) = 2 := by
  have h2 : total G.verts (fun v => P v / 2 + P v / 2) = mass G P :=
    total_congr fun v _ => by have := f.even v; omega
  rw [total_add] at h2; have h4 := f.four; unfold mass at h2 h4 ⊢; omega

/-- Reusable `menger_cap (k = 2)` on a connected `U` holding a pair board `P` (`mass = 4`, even)
    targeting `{t₁ (1), t₂ (1)}` where `U` touches `t₁`. -/
theorem menger2_cut_or_flow (_ : FFHH G r C) {U : V → Prop} {P : Board V} {t₁ t₂ : V}
    (connU : ∀ a b, U a → U b → Join G U a b) (hit1 : ∃ z, U z ∧ G.adj z t₁)
    (hP_four : mass G P = 4) (hP_ev : ∀ v, P v % 2 = 0) (hP_supp : ∀ v, 1 ≤ P v → U v)
    (dt : t₁ ≠ t₂) (nt1 : ¬ U t₁) (nt2 : ¬ U t₂) :
    Can G (onSet U ⊞ P) (single t₁ 1 ⊞ single t₂ 1) ∨
    ∃ M : V → Prop, ∃ q : V,
      (∀ v, M v → U v) ∧ (∀ v, 1 ≤ P v → M v) ∧ (∀ a, M a → ¬ G.adj a t₂) ∧
      (q = t₁ ∨ (U q ∧ ¬ M q)) ∧
      (∀ a b, M a → G.adj a b → (U b ∨ b = t₁) → ¬ M b → b = q) ∧
      (∃ z, M z ∧ G.adj z q) := by
  classical
  let Sink : V → Prop := fun v => v = t₁ ∨ v = t₂
  let cs : V → Nat := fun _ => 1
  let sup : V → Nat := fun v => P v / 2
  have hsup2 : total G.verts sup = 2 := by
    have h2 : total G.verts (fun v => P v / 2 + P v / 2) = total G.verts P :=
      total_congr fun v _ => by have := hP_ev v; omega
    rw [total_add] at h2; unfold mass at hP_four; dsimp only [sup]; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have nu : ¬ U v := hs.elim (fun e => e ▸ nt1) (fun e => e ▸ nt2)
    have pz : P v = 0 := Classical.byContradiction fun h => nu (hP_supp v (by omega))
    simp [sup, pz]
  have hB : ∀ v, ¬ Sink v → (@ite _ (U v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤ (onSet U ⊞ P) v := fun v _ => by
    have ev := hP_ev v
    by_cases uv : U v <;> simp [addBoard, onSet, sup, uv] <;> omega
  rcases menger_cap (G := G) sup cs U Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨R, subR, small⟩
  · left
    have hcan := can_of_menger_cap (B := onSet U ⊞ P) adj stop bal hB
    have hsum : into G m t₁ + into G m t₂ = 2 := by
      have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => (if v = t₁ then into G m t₁ else 0) + (if v = t₂ then into G m t₂ else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = t₁
          · subst v; have hs : Sink t₁ := .inl rfl; simp only [if_pos hs, if_true, if_neg dt, Nat.add_zero]
          · by_cases e2 : v = t₂
            · subst v; have hs : Sink t₂ := .inr rfl; simp only [if_pos hs, if_neg e1, if_true, Nat.zero_add]
            · have ns : ¬ Sink v := fun h => h.elim e1 e2; simp only [if_neg ns, if_neg e1, if_neg e2, Nat.add_zero]
      have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
        (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
      rw [eq2, total_add, total_ite_eq G.nodup (G.complete t₁), total_ite_eq G.nodup (G.complete t₂)] at hit'
      exact hit'
    have c1 : into G m t₁ ≤ 1 := cap t₁ (.inl rfl)
    have c2 : into G m t₂ ≤ 1 := cap t₂ (.inr rfl)
    refine hcan.less fun v => ?_
    by_cases e1 : v = t₁
    · subst v; have hs : Sink t₁ := .inl rfl; simp only [if_pos hs, addBoard, single, if_true, if_neg dt]; omega
    · by_cases e2 : v = t₂
      · subst v; have hs : Sink t₂ := .inr rfl; simp only [if_pos hs, addBoard, single, if_neg e1, if_true]; omega
      · simp [addBoard, single, e1, e2]
  · right
    let M : V → Prop := fun v => R v ∧ U v
    have hcut : total G.verts (fun v => if ¬ M v then sup v else 0) +
        sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) +
        (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) +
        (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) ≤ 1 := by
      have hsup : total G.verts (fun v => if ¬ M v then sup v else 0) =
          total G.verts (fun v => if ¬ R v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases uv : U v; · by_cases rv : R v <;> simp [M, rv, uv]
          · have pz : P v = 0 := Classical.byContradiction fun h => uv (hP_supp v (by omega))
            simp [sup, pz]
      have eq_rhs : sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) +
          (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) =
          total G.verts (fun w =>
            (if ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = t₁ then (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) else 0) +
            (if w = t₂ then (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_ite_eq G.nodup (G.complete t₁), total_ite_eq G.nodup (G.complete t₂)]
        unfold sites; congr 2
        exact total_congr fun w _ => by by_cases h : ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w <;> simp [h]
      have le_cut : total G.verts (fun w =>
            (if ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = t₁ then (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) else 0) +
            (if w = t₂ then (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (U w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        by_cases wt1 : w = t₁
        · subst w; have nrt : ¬ R t₁ := fun hr => subR t₁ hr (.inl rfl)
          simp only [nt1, dt, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ a, M a ∧ G.adj a t₁
          · obtain ⟨a, ha, at1⟩ := ex
            have h1 : ∃ a, M a ∧ G.adj a t₁ := ⟨a, ha, at1⟩
            have h2 : ¬ R t₁ ∧ ∃ u, R u ∧ G.adj u t₁ := ⟨nrt, a, ha.1, at1⟩
            have hs : Sink t₁ := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs]; omega
          · simp only [if_neg ex]; omega
        · by_cases wt2 : w = t₂
          · subst w; have nrt : ¬ R t₂ := fun hr => subR t₂ hr (.inr rfl)
            simp only [nt2, wt1, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ a, M a ∧ G.adj a t₂
            · obtain ⟨a, ha, at2⟩ := ex
              have h1 : ∃ a, M a ∧ G.adj a t₂ := ⟨a, ha, at2⟩
              have h2 : ¬ R t₂ ∧ ∃ u, R u ∧ G.adj u t₂ := ⟨nrt, a, ha.1, at2⟩
              have hs : Sink t₂ := .inr rfl
              simp only [if_pos h1, if_pos h2, if_pos hs, cs]; omega
            · simp only [if_neg ex]; omega
          · simp only [wt1, wt2, if_false]
            by_cases hw : ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w
            · obtain ⟨nmw, uw, a, ha, aw⟩ := hw
              have h1 : ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w := ⟨nmw, uw, a, ha, aw⟩
              have nrw : ¬ R w := fun hr => nmw ⟨hr, uw⟩
              have h2 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w := ⟨nrw, a, ha.1, aw⟩
              have ns : ¬ Sink w := fun hs => hs.elim wt1 wt2
              simp only [if_pos h1, if_pos h2, if_neg ns, if_pos uw]; omega
            · simp only [if_neg hw]; omega
      omega
    have hM_ne : ∃ a₀, M a₀ := by
      apply Classical.byContradiction; intro no
      have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
        total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
      omega
    obtain ⟨a₀, ha₀⟩ := hM_ne
    obtain ⟨z₁, hz₁, z1t1⟩ := hit1
    have hex1 : 1 ≤ sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) +
        (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) := by
      by_cases zm : M z₁
      · have h1 : ∃ a, M a ∧ G.adj a t₁ := ⟨z₁, zm, z1t1⟩; rw [if_pos h1]; omega
      · obtain ⟨a, b, ma, ub, nmb, ab⟩ := exists_shell_of_conn connU ha₀.2 ha₀ hz₁ zm
        have := sites_drop (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ub, a, ma, ab⟩
        omega
    have hsup0 : total G.verts (fun v => if ¬ M v then sup v else 0) = 0 := by omega
    have hP_M : ∀ v, 1 ≤ P v → M v := fun v hv => by
      apply Classical.byContradiction; intro nm
      have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete v)
      have ev := hP_ev v
      have hp : 1 ≤ (if ¬ M v then sup v else 0) := by simp only [if_pos nm, sup]; omega
      omega
    have hno2 : ∀ a, M a → ¬ G.adj a t₂ := fun a ma at2 => by
      have h1 : ∃ a, M a ∧ G.adj a t₂ := ⟨a, ma, at2⟩; rw [if_pos h1] at hcut; omega
    by_cases ht1 : ∃ a, M a ∧ G.adj a t₁
    · have hsh0 : sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by rw [if_pos ht1] at hcut; omega
      refine ⟨M, t₁, fun _ h => h.2, hP_M, hno2, .inl rfl, fun a b ma ab hb nmb => ?_, ht1⟩
      rcases hb with ub | bt1
      · have := sites_drop (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ub, a, ma, ab⟩
        omega
      · exact bt1
    · have hsh1 : sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) = 1 := by rw [if_neg ht1] at hcut hex1; omega
      obtain ⟨q, nqm, uq, a_q, ma_q, aq⟩ := site_of (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (by omega)
      refine ⟨M, q, fun _ h => h.2, hP_M, hno2, .inr ⟨uq, nqm⟩, fun a b ma ab hb nmb => ?_, ⟨a_q, ma_q, aq⟩⟩
      rcases hb with ub | bt1
      · apply Classical.byContradiction; intro bq
        have d1 := sites_drop (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (a := q) ⟨nqm, uq, a_q, ma_q, aq⟩
        have d2 := sites_drop (G := G) (p := fun w => (¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) ∧ w ≠ q)
          (a := b) ⟨⟨nmb, ub, a, ma, ab⟩, bq⟩
        omega
      · exact absurd ⟨a, ma, bt1 ▸ ab⟩ ht1

/-- Reusable `menger_cap (k = 2)` on a connected `U` with `P` targeting THREE sinks `{t₁, t₂, t₃}`
    where `U` touches BOTH `t₁` and `t₂`. -/
theorem menger2_three_sinks (_ : FFHH G r C) {U : V → Prop} {P : Board V} {t₁ t₂ t₃ : V}
    (connU : ∀ a b, U a → U b → Join G U a b)
    (hit1 : ∃ z, U z ∧ G.adj z t₁) (hit2 : ∃ z, U z ∧ G.adj z t₂)
    (hP_four : mass G P = 4) (hP_ev : ∀ v, P v % 2 = 0) (hP_supp : ∀ v, 1 ≤ P v → U v)
    (d12 : t₁ ≠ t₂) (d13 : t₁ ≠ t₃) (d23 : t₂ ≠ t₃)
    (nt1 : ¬ U t₁) (nt2 : ¬ U t₂) (nt3 : ¬ U t₃) :
    Can G (onSet U ⊞ P) (single t₁ 1 ⊞ single t₂ 1) ∨
    Can G (onSet U ⊞ P) (single t₁ 1 ⊞ single t₃ 1) ∨
    Can G (onSet U ⊞ P) (single t₂ 1 ⊞ single t₃ 1) ∨
    ∃ M : V → Prop, ∃ q : V,
      (∀ v, M v → U v) ∧ (∀ v, 1 ≤ P v → M v) ∧
      (∀ a, M a → ¬ G.adj a t₁) ∧ (∀ a, M a → ¬ G.adj a t₂) ∧ (∀ a, M a → ¬ G.adj a t₃) ∧
      U q ∧ ¬ M q ∧ (∀ a b, M a → G.adj a b → U b → ¬ M b → b = q) := by
  classical
  let Sink : V → Prop := fun v => v = t₁ ∨ v = t₂ ∨ v = t₃
  let cs : V → Nat := fun _ => 1
  let sup : V → Nat := fun v => P v / 2
  have hsup2 : total G.verts sup = 2 := by
    have h2 : total G.verts (fun v => P v / 2 + P v / 2) = total G.verts P :=
      total_congr fun v _ => by have := hP_ev v; omega
    rw [total_add] at h2; unfold mass at hP_four; dsimp only [sup]; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have nu : ¬ U v := hs.elim (fun e => e ▸ nt1) (fun h => h.elim (fun e => e ▸ nt2) (fun e => e ▸ nt3))
    have pz : P v = 0 := Classical.byContradiction fun h => nu (hP_supp v (by omega))
    simp [sup, pz]
  have hB : ∀ v, ¬ Sink v → (@ite _ (U v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤ (onSet U ⊞ P) v := fun v _ => by
    have ev := hP_ev v
    by_cases uv : U v <;> simp [addBoard, onSet, sup, uv] <;> omega
  rcases menger_cap (G := G) sup cs U Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨R, subR, small⟩
  · have hcan := can_of_menger_cap (B := onSet U ⊞ P) adj stop bal hB
    have hsum : into G m t₁ + into G m t₂ + into G m t₃ = 2 := by
      have eq3 : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => (if v = t₁ then into G m t₁ else 0) +
            (if v = t₂ then into G m t₂ else 0) + (if v = t₃ then into G m t₃ else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = t₁
          · subst v; have hs : Sink t₁ := .inl rfl; simp only [if_pos hs, if_true, if_neg d12, if_neg d13, Nat.add_zero]
          · by_cases e2 : v = t₂
            · subst v; have hs : Sink t₂ := .inr (.inl rfl); simp only [if_pos hs, if_neg e1, if_true, if_neg d23, Nat.zero_add, Nat.add_zero]
            · by_cases e3 : v = t₃
              · subst v; have hs : Sink t₃ := .inr (.inr rfl); simp only [if_pos hs, if_neg e1, if_neg e2, if_true, Nat.zero_add]
              · have ns : ¬ Sink v := fun h => h.elim e1 (fun h => h.elim e2 e3); simp only [if_neg ns, if_neg e1, if_neg e2, if_neg e3, Nat.add_zero]
      have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
        (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
      rw [eq3, total_add, total_add, total_ite_eq G.nodup (G.complete t₁),
        total_ite_eq G.nodup (G.complete t₂), total_ite_eq G.nodup (G.complete t₃)] at hit'
      exact hit'
    have c1 : into G m t₁ ≤ 1 := cap t₁ (.inl rfl)
    have c2 : into G m t₂ ≤ 1 := cap t₂ (.inr (.inl rfl))
    have c3 : into G m t₃ ≤ 1 := cap t₃ (.inr (.inr rfl))
    by_cases h12 : into G m t₁ = 1 ∧ into G m t₂ = 1
    · left; refine hcan.less fun v => ?_
      by_cases e1 : v = t₁
      · subst v; have hs : Sink t₁ := .inl rfl; simp only [if_pos hs, addBoard, single, if_true, if_neg d12]; omega
      · by_cases e2 : v = t₂
        · subst v; have hs : Sink t₂ := .inr (.inl rfl); simp only [if_pos hs, addBoard, single, if_neg e1, if_true]; omega
        · simp [addBoard, single, e1, e2]
    · by_cases h13 : into G m t₁ = 1 ∧ into G m t₃ = 1
      · right; left; refine hcan.less fun v => ?_
        by_cases e1 : v = t₁
        · subst v; have hs : Sink t₁ := .inl rfl; simp only [if_pos hs, addBoard, single, if_true, if_neg d13]; omega
        · by_cases e3 : v = t₃
          · subst v; have hs : Sink t₃ := .inr (.inr rfl); simp only [if_pos hs, addBoard, single, if_neg e1, if_true]; omega
          · simp [addBoard, single, e1, e3]
      · right; right; left; refine hcan.less fun v => ?_
        by_cases e2 : v = t₂
        · subst v; have hs : Sink t₂ := .inr (.inl rfl); simp only [if_pos hs, addBoard, single, if_true, if_neg d23]; omega
        · by_cases e3 : v = t₃
          · subst v; have hs : Sink t₃ := .inr (.inr rfl); simp only [if_pos hs, addBoard, single, if_neg e2, if_true]; omega
          · simp [addBoard, single, e2, e3]
  · right; right; right
    let M : V → Prop := fun v => R v ∧ U v
    have hcut : total G.verts (fun v => if ¬ M v then sup v else 0) +
        sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) +
        (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) +
        (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) +
        (if ∃ a, M a ∧ G.adj a t₃ then 1 else 0) ≤ 1 := by
      have hsup : total G.verts (fun v => if ¬ M v then sup v else 0) =
          total G.verts (fun v => if ¬ R v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases uv : U v; · by_cases rv : R v <;> simp [M, rv, uv]
          · have pz : P v = 0 := Classical.byContradiction fun h => uv (hP_supp v (by omega))
            simp [sup, pz]
      have eq_rhs : sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) +
          (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) +
          (if ∃ a, M a ∧ G.adj a t₃ then 1 else 0) =
          total G.verts (fun w =>
            (if ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = t₁ then (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) else 0) +
            (if w = t₂ then (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) else 0) +
            (if w = t₃ then (if ∃ a, M a ∧ G.adj a t₃ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_add, total_ite_eq G.nodup (G.complete t₁),
          total_ite_eq G.nodup (G.complete t₂), total_ite_eq G.nodup (G.complete t₃)]
        unfold sites; congr 3
        exact total_congr fun w _ => by by_cases h : ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w <;> simp [h]
      have le_cut : total G.verts (fun w =>
            (if ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = t₁ then (if ∃ a, M a ∧ G.adj a t₁ then 1 else 0) else 0) +
            (if w = t₂ then (if ∃ a, M a ∧ G.adj a t₂ then 1 else 0) else 0) +
            (if w = t₃ then (if ∃ a, M a ∧ G.adj a t₃ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (U w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        by_cases wt1 : w = t₁
        · subst w; have nrt : ¬ R t₁ := fun hr => subR t₁ hr (.inl rfl)
          simp only [nt1, d12, d13, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ a, M a ∧ G.adj a t₁
          · obtain ⟨a, ha, at1⟩ := ex
            have h1 : ∃ a, M a ∧ G.adj a t₁ := ⟨a, ha, at1⟩
            have h2 : ¬ R t₁ ∧ ∃ u, R u ∧ G.adj u t₁ := ⟨nrt, a, ha.1, at1⟩
            have hs : Sink t₁ := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs]; omega
          · simp only [if_neg ex]; omega
        · by_cases wt2 : w = t₂
          · subst w; have nrt : ¬ R t₂ := fun hr => subR t₂ hr (.inr (.inl rfl))
            simp only [nt2, wt1, d23, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ a, M a ∧ G.adj a t₂
            · obtain ⟨a, ha, at2⟩ := ex
              have h1 : ∃ a, M a ∧ G.adj a t₂ := ⟨a, ha, at2⟩
              have h2 : ¬ R t₂ ∧ ∃ u, R u ∧ G.adj u t₂ := ⟨nrt, a, ha.1, at2⟩
              have hs : Sink t₂ := .inr (.inl rfl)
              simp only [if_pos h1, if_pos h2, if_pos hs, cs]; omega
            · simp only [if_neg ex]; omega
          · by_cases wt3 : w = t₃
            · subst w; have nrt : ¬ R t₃ := fun hr => subR t₃ hr (.inr (.inr rfl))
              simp only [nt3, wt1, wt2, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ a, M a ∧ G.adj a t₃
              · obtain ⟨a, ha, at3⟩ := ex
                have h1 : ∃ a, M a ∧ G.adj a t₃ := ⟨a, ha, at3⟩
                have h2 : ¬ R t₃ ∧ ∃ u, R u ∧ G.adj u t₃ := ⟨nrt, a, ha.1, at3⟩
                have hs : Sink t₃ := .inr (.inr rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs]; omega
              · simp only [if_neg ex]; omega
            · simp only [wt1, wt2, wt3, if_false]
              by_cases hw : ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w
              · obtain ⟨nmw, uw, a, ha, aw⟩ := hw
                have h1 : ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w := ⟨nmw, uw, a, ha, aw⟩
                have nrw : ¬ R w := fun hr => nmw ⟨hr, uw⟩
                have h2 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w := ⟨nrw, a, ha.1, aw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wt1 (fun hs => hs.elim wt2 wt3)
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos uw]; omega
              · simp only [if_neg hw]; omega
      omega
    have hM_ne : ∃ a₀, M a₀ := by
      apply Classical.byContradiction; intro no
      have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
        total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
      omega
    obtain ⟨a₀, ha₀⟩ := hM_ne
    obtain ⟨z₁, hz₁, z1t1⟩ := hit1
    obtain ⟨z₂, hz₂, z2t2⟩ := hit2
    have hsh1 : 1 ≤ sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) := by
      by_cases zm1 : M z₁
      · by_cases zm2 : M z₂
        · have e1 : ∃ a, M a ∧ G.adj a t₁ := ⟨z₁, zm1, z1t1⟩
          have e2 : ∃ a, M a ∧ G.adj a t₂ := ⟨z₂, zm2, z2t2⟩
          rw [if_pos e1, if_pos e2] at hcut; omega
        · obtain ⟨a, b, ma, ub, nmb, ab⟩ := exists_shell_of_conn connU ha₀.2 ha₀ hz₂ zm2
          have := sites_drop (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ub, a, ma, ab⟩
          omega
      · obtain ⟨a, b, ma, ub, nmb, ab⟩ := exists_shell_of_conn connU ha₀.2 ha₀ hz₁ zm1
        have := sites_drop (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ub, a, ma, ab⟩
        omega
    have hsup0 : total G.verts (fun v => if ¬ M v then sup v else 0) = 0 := by omega
    have hsh_eq1 : sites G (fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) = 1 := by omega
    have hP_M : ∀ v, 1 ≤ P v → M v := fun v hv => by
      apply Classical.byContradiction; intro nm
      have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete v)
      have ev := hP_ev v
      have hp : 1 ≤ (if ¬ M v then sup v else 0) := by simp only [if_pos nm, sup]; omega
      omega
    have hno1 : ∀ a, M a → ¬ G.adj a t₁ := fun a ma at1 => by
      have e : ∃ a, M a ∧ G.adj a t₁ := ⟨a, ma, at1⟩; rw [if_pos e] at hcut; omega
    have hno2 : ∀ a, M a → ¬ G.adj a t₂ := fun a ma at2 => by
      have e : ∃ a, M a ∧ G.adj a t₂ := ⟨a, ma, at2⟩; rw [if_pos e] at hcut; omega
    have hno3 : ∀ a, M a → ¬ G.adj a t₃ := fun a ma at3 => by
      have e : ∃ a, M a ∧ G.adj a t₃ := ⟨a, ma, at3⟩; rw [if_pos e] at hcut; omega
    obtain ⟨q, nqm, uq, a_q, ma_q, aq⟩ := site_of (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (by omega)
    refine ⟨M, q, fun _ h => h.2, hP_M, hno1, hno2, hno3, uq, nqm, fun a b ma ab ub nmb => ?_⟩
    apply Classical.byContradiction; intro bq
    have d1 := sites_drop (G := G) (p := fun w => ¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) (a := q) ⟨nqm, uq, a_q, ma_q, aq⟩
    have d2 := sites_drop (G := G) (p := fun w => (¬ M w ∧ U w ∧ ∃ a, M a ∧ G.adj a w) ∧ w ≠ q)
      (a := b) ⟨⟨nmb, ub, a, ma, ab⟩, bq⟩
    omega

theorem cut_M1_to_q_or_w1 {M : V → Prop} {P : Board V} {h w q : V}
    (f : FullAt G r C P h w) (subO : ∀ v, M v → D.O v) (sP : ∀ v, 1 ≤ P v → M v)
    (nqM : ¬ M q) (qr : q ≠ r) (qw : q ≠ w) (wr : w ≠ r)
    (exM : ∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = w) :
    Can G (onSet M ⊞ P) (single w 2) ∨ Can G (onSet M ⊞ P) (single q 2) := by
  classical
  let D2 : V → Prop := fun v => v = q ∨ v = w
  have nrM : ¬ M r := fun hm => (D.O_ne_r_w (subO r hm)).1 rfl
  have dr2 : ¬ D2 r := fun h => h.elim qr.symm wr.symm
  have disj : ∀ v, M v → ¬ D2 v := fun v mv hd => hd.elim (fun e => nqM (e ▸ mv))
    (fun e => by have ov := subO v mv; have := f.door.2; rw [e] at ov; unfold O at ov; omega)
  have few2 : sites G D2 ≤ 3 := by
    have h := sites_or (G := G) (fun v => v = q) (fun v => v = w)
    have := sites_eq_one_6a (G := G) q; have := sites_eq_one_6a (G := G) w
    dsimp only [D2]; omega
  obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrM dr2 disj
    (fun u v hu uv => by rcases exM u v hu uv with mv | e | e; exact .inl mv; exact .inr (.inl e); exact .inr (.inr e))
    (fun v hv => sP v (by omega)) (Nat.le_of_eq (D.full_half_four f).symm) few2
  have hcan : Can G (onSet M ⊞ P) (single d 2) := (Can.deliver.2 hdel).more fun v => by
    have := f.even v; simp only [addBoard]; omega
  rcases hd with rfl | rfl
  · exact .inr hcan
  · exact .inl hcan

theorem cut_M1_half_to_q {M : V → Prop} {P : Board V} {h w q a b : V}
    (f : FullAt G r C P h w) (hP_ab : ∀ v, single a 2 v + single b 2 v ≤ P v)
    (ha : G.adj a h) (hb : G.adj b h) (hhM : M h) (haM : M a) (nqM : ¬ M q) (qw : q ≠ w)
    (subO : ∀ v, M v → D.O v) (exM : ∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = w) :
    Can G (onSet M ⊞ P) (single w 2) ∨ Can G (onSet (fun v => M v ∧ v ≠ h) ⊞ single a 2) (single q 1) := by
  classical
  let M' : V → Prop := fun v => M v ∧ v ≠ h
  have ah : a ≠ h := fun e => G.irrefl _ (e ▸ ha)
  have nwM : ¬ M w := fun hm => by have ov := subO w hm; have := f.door.2; unfold O at ov; omega
  let A : V → Prop := Join G M' a
  have nrA : ¬ A r := fun j => (D.O_ne_r_w (subO r j.last.1)).1 rfl
  have hr : h ≠ r := (D.O_ne_r_w (subO h hhM)).1
  obtain ⟨u, z, hu, nz, uz, zh, _⟩ := cutless_of_two D.conn A h hr ⟨a, .refl ⟨haM, ah⟩⟩ nrA (fun _ _ => id)
  rcases exM u z hu.last.1 uz with mz | zq | zw
  · exact absurd (hu.tail uz ⟨mz, zh⟩) nz
  · right
    have hcan := D.send_one_from_comp (Join.in_comp hu (.refl ⟨haM, ah⟩)) (zq ▸ uz) (fun h => nqM h.last.1)
    exact hcan.more fun v => by
      have hon : onSet A v ≤ onSet M' v := by
        by_cases av : A v
        · have hmv : M' v := av.last
          simp only [onSet, if_pos av, if_pos hmv]; omega
        · simp only [onSet, if_neg av]; omega
      simp only [addBoard]; exact Nat.add_le_add_right hon _
  · left
    have s1 : Can G (onSet M' ⊞ single a 2) (single w 1) :=
      (D.send_one_from_comp (Join.in_comp hu (.refl ⟨haM, ah⟩)) (zw ▸ uz) (fun h => nwM h.last.1)).more fun v => by
        have hon : onSet A v ≤ onSet M' v := by
          by_cases av : A v
          · have hmv : M' v := av.last
            simp only [onSet, if_pos av, if_pos hmv]; omega
          · simp only [onSet, if_neg av]; omega
        simp only [addBoard]; exact Nat.add_le_add_right hon _
    have s2 : Can G (single b 2 ⊞ single h 1) (single w 1) := LeafFiveProof.can_half_door hb f.hw
    refine ((s1.add s2).less fun v => by by_cases e : v = w <;> simp [addBoard, single, e]).more fun v => ?_
    have hp := hP_ab v
    have hon : onSet M' v + single h 1 v ≤ onSet M v := by
      by_cases e : v = h; · subst v; simp [onSet, single, M', hhM]
      by_cases mv : M v <;> simp [onSet, single, M', e, mv]
    simp only [addBoard]; omega

/-! ## Section 3: `R_no_w3_and_core` -/

theorem R_no_w3_and_core {R' : V → Prop}
    (Gcut : D.GoodCut6A R' D.h₃)
    (hconnR : ∀ v, R' v → Join G R' D.x₃ v ∨ Join G R' D.x₄ v)
    (hh4R : R' D.h₄)
    (hrest : Can G (onSet (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) ⊞ D.P₁ ⊞ D.P₂) (single r 1)) :
    Delivers G C r 2 ∨
    (¬ Delivers G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) D.w₃ 2 ∧
     ¬ Delivers G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) D.w₄ 2 ∧
     (∀ u, R' u → ¬ G.adj u D.w₃) ∧
     (∀ u, (R' u ∧ (u = D.h₄ ∨ Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₃ u ∨
       Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₄ u)) → u ≠ D.h₄ → ¬ G.adj u D.w₄)) := by
  classical
  have hcov_split : ∀ v, onSet R' v + single D.h₃ 1 v + onSet (fun x => D.K x ∧ ¬ R' x ∧ x ≠ D.h₃) v ≤ onSet D.O v := fun v => by
    by_cases e : v = D.h₃; · subst v; simp [onSet, O, single, Gcut.nc, D.O_h₃]
    by_cases rv : R' v; · simp [onSet, O, single, e, rv, (Gcut.sub v rv).last]
    by_cases kv : D.K v; · simp [onSet, O, single, e, rv, kv, kv.last]
    simp [onSet, single, e, rv, kv]
  by_cases d3 : Delivers G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) D.w₃ 2
  · left
    have w1 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) (single r 1) :=
      (Can.deliver.2 d3).trans (Can.move D.door₃.1)
    exact D.deliver_of_can w1 hrest fun v => by
      have hc := D.cover v; have hs := hcov_split v; unfold FFHH.O at hs; simp only [addBoard]; omega
  by_cases d4 : Delivers G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) D.w₄ 2
  · left
    have w1 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) (single r 1) :=
      (Can.deliver.2 d4).trans (Can.move D.door₄.1)
    exact D.deliver_of_can w1 hrest fun v => by
      have hc := D.cover v; have hs := hcov_split v; unfold FFHH.O at hs; simp only [addBoard]; omega
  right
  have nw3R : ¬ R' D.w₃ := fun h => (D.O_ne_r_w (Gcut.sub _ h).last).2.2.2.1 rfl
  have nw4R : ¬ R' D.w₄ := fun h => (D.O_ne_r_w (Gcut.sub _ h).last).2.2.2.2 rfl
  have hno_w3 : ∀ u, R' u → ¬ G.adj u D.w₃ := fun u hu uw3 => by
    by_cases j4 : Join G R' D.x₄ u
    · have s1 : Can G (onSet R' ⊞ single D.x₄ 2) (single D.w₃ 1) := D.send_one_from_comp j4 uw3 nw3R
      have s2 : Can G (single D.x₃ 2 ⊞ single D.h₃ 1) (single D.w₃ 1) := LeafFiveProof.can_half_door D.x₃h₃ D.h₃w₃
      exact d3 (Can.deliver.1 (((s1.add s2).less fun v => by by_cases e : v = D.w₃ <;> simp [addBoard, single, e]).more fun v => by simp only [addBoard]; omega))
    · have j3 : Join G R' D.x₃ u := (hconnR u hu).resolve_right j4
      let R₃ : V → Prop := Join G R' D.x₃
      let R₄ : V → Prop := Join G R' D.x₄
      have disj34 : ∀ v, R₃ v → ¬ R₄ v := fun v a b => j4 (b.trans (a.symm.trans j3))
      obtain ⟨z, jz, zh3⟩ := reach_unique_shell D.K_conn (M := R₄) (fun v hv => Gcut.sub v hv.last) (Join.refl Gcut.x4) Gcut.cK
        (fun h => Gcut.nc h.last) fun a b ha ab kb n4b => by
          have nrb : ¬ R' b := fun rb => n4b (ha.tail ab rb)
          exact Gcut.exitK a b ha.last ab kb nrb
      have s1 : Can G (onSet R₃ ⊞ single D.x₃ 2) (single D.w₃ 1) :=
        D.send_one_from_comp (Join.in_comp j3 (.refl Gcut.x3)) uw3 (fun h => nw3R h.last)
      have s2 : Can G (onSet R₄ ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) (single D.w₃ 1) :=
        (((D.send_one_from_comp jz zh3 (fun h => Gcut.nc h.last)).left (single D.h₃ 1)).less fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (Can.move D.h₃w₃)
      refine d3 (Can.deliver.1 (((s1.add s2).less fun v => by by_cases e : v = D.w₃ <;> simp [addBoard, single, e]).more fun v => ?_))
      have hon : onSet R₃ v + onSet R₄ v ≤ onSet R' v := by
        by_cases a : R₃ v; · simp [onSet, a, disj34 v a, a.last]
        by_cases b : R₄ v; · simp [onSet, a, b, b.last]
        simp [onSet, a, b]
      simp only [addBoard]; omega
  have hno_w4 : ∀ u, (R' u ∧ (u = D.h₄ ∨ Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₃ u ∨
      Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₄ u)) → u ≠ D.h₄ → ¬ G.adj u D.w₄ := fun u ⟨hu, hrc⟩ uh4 uw4 => by
    let Rno4 : V → Prop := fun w => R' w ∧ w ≠ D.h₄
    have x4_nh4 : D.x₄ ≠ D.h₄ := fun e => G.irrefl _ (e ▸ D.x₄h₄)
    have hdis : Join G Rno4 D.x₃ u ∨ Join G Rno4 D.x₄ u := hrc.resolve_left uh4
    have hon_no4 : ∀ v, onSet Rno4 v + single D.h₄ 1 v ≤ onSet R' v := fun v => by
      by_cases e : v = D.h₄; · subst v; simp [onSet, single, Rno4, hh4R]
      by_cases rv : R' v <;> simp [onSet, single, Rno4, e, rv]
    by_cases j3 : Join G Rno4 D.x₃ u
    · have s1 : Can G (onSet Rno4 ⊞ single D.x₃ 2) (single D.w₄ 1) := D.send_one_from_comp j3 uw4 (fun h => nw4R h.1)
      have s2 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1) (single D.w₄ 1) := LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄
      exact d4 (Can.deliver.1 (((s1.add s2).less fun v => by by_cases e : v = D.w₄ <;> simp [addBoard, single, e]).more fun v => by
        have := hon_no4 v; simp only [addBoard]; omega))
    · have j4 : Join G Rno4 D.x₄ u := hdis.resolve_left j3
      let C₄ : V → Prop := Join G Rno4 D.x₄
      have x4C4 : C₄ D.x₄ := .refl ⟨Gcut.x4, x4_nh4⟩
      have uC4 : C₄ u := j4
      have nC4_h4 : ¬ C₄ D.h₄ := fun h => h.last.2 rfl
      have nC4_w4 : ¬ C₄ D.w₄ := fun h => nw4R h.last.1
      by_cases hitC4 : ∃ z, C₄ z ∧ G.adj z D.h₃
      · obtain ⟨z, hz, zh3⟩ := hitC4
        have hstep_z : Can G (single D.x₃ 2 ⊞ single D.h₃ 1) (single z 1) :=
          (D.pair_to_hub_extra D.x₃h₃).trans (Can.move (G.symm zh3))
        by_cases jzu : Join G (fun v => C₄ v ∧ v ≠ D.x₄) z u
        · have s1 : Can G (onSet (fun v => C₄ v ∧ v ≠ D.x₄) ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single D.w₄ 1) :=
            ((hstep_z.left (onSet (fun v => C₄ v ∧ v ≠ D.x₄))).more fun v => by simp only [addBoard]; omega).trans
              ((D.send_one_from_extra jzu uw4 (fun h => nC4_w4 h.1)).more fun v => by simp only [addBoard]; omega)
          have s2 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1) (single D.w₄ 1) := LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄
          refine d4 (Can.deliver.1 (((s1.add s2).less fun v => by by_cases e : v = D.w₄ <;> simp [addBoard, single, e]).more fun v => ?_))
          have hon : onSet (fun v => C₄ v ∧ v ≠ D.x₄) v + single D.h₄ 1 v ≤ onSet R' v := by
            by_cases e : v = D.h₄; · subst v; simp [onSet, single, nC4_h4, hh4R]
            by_cases c : C₄ v ∧ v ≠ D.x₄; · simp [onSet, single, e, c, c.1.last.1]
            simp [onSet, single, e, c]
          simp only [addBoard]; omega
        · have h_to_x4 : ∃ A : V → Prop, (∀ v, A v → C₄ v ∧ v ≠ D.x₄) ∧ (¬ A u) ∧
              (∀ v, A v → ¬ Join G (fun w => C₄ w ∧ w ≠ D.x₄) u v) ∧
              Can G (onSet A ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single D.x₄ 1) := by
            by_cases zx4 : z = D.x₄
            · subst z; exact ⟨fun _ => False, fun _ h => h.elim, id, fun _ h => h.elim,
                hstep_z.more fun v => by simp only [addBoard]; omega⟩
            · let A : V → Prop := Join G (fun v => C₄ v ∧ v ≠ D.x₄) z
              have hC4_conn : ∀ a b, C₄ a → C₄ b → Join G C₄ a b := fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha
              obtain ⟨p, jp, px4⟩ := (hC4_conn z D.x₄ hz x4C4).hit_first zx4
              have sA : Can G (onSet A ⊞ single z 1) (single D.x₄ 1) :=
                D.send_one_from_extra (Join.in_comp jp (.refl ⟨hz, zx4⟩)) px4 (fun h => h.last.2 rfl)
              refine ⟨A, fun _ h => h.last, fun huA => jzu huA, fun v hv juv => jzu (hv.trans juv.symm),
                ((hstep_z.left (onSet A)).more fun v => by simp only [addBoard]; omega).trans
                  (sA.more fun v => by simp only [addBoard]; omega)⟩
          obtain ⟨A, hAsub, nAu, disjA_u, s_to_x4⟩ := h_to_x4
          have s_x4_w4 : Can G (onSet (fun v => C₄ v ∧ v ≠ D.x₄ ∧ ¬ A v) ⊞ single D.x₄ 2) (single D.w₄ 1) := by
            by_cases ux4 : u = D.x₄
            · subst u; exact (Can.move uw4).more fun v => by simp only [addBoard]; omega
            · have jx4u : Join G C₄ D.x₄ u := Join.in_comp j4 x4C4
              obtain ⟨q, jq, qx4⟩ := jx4u.symm.hit_first ux4
              have hbuild : ∀ y, Join G (fun v => C₄ v ∧ v ≠ D.x₄) u y →
                  Join G (fun v => C₄ v ∧ v ≠ D.x₄ ∧ ¬ A v) u y := fun y jy => by
                induction jy with
                | refl => exact .refl ⟨uC4, ux4, nAu⟩
                | @tail a b jua ab hb ih =>
                  exact ih.tail ab ⟨hb.1, hb.2, fun abA => disjA_u b abA (jua.tail ab hb)⟩
              have jqu : Join G (fun v => C₄ v ∧ v ≠ D.x₄ ∧ ¬ A v) q u := (hbuild q jq).symm
              exact (((Can.move (G.symm qx4)).left (onSet (fun v => C₄ v ∧ v ≠ D.x₄ ∧ ¬ A v))).more fun v => by simp only [addBoard]; omega).trans
                ((D.send_one_from_extra jqu uw4 (fun h => nC4_w4 h.1)).more fun v => by simp only [addBoard]; omega)
          have s_h4_w4 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1) (single D.w₄ 1) := LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄
          have step1 : Can G (onSet A ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1) ⊞ (single D.x₄ 1 ⊞ single D.x₄ 2)) (single D.x₄ 4) :=
            ((s_to_x4.left (single D.x₄ 1 ⊞ single D.x₄ 2)).less fun v => by
              by_cases e : v = D.x₄ <;> simp [addBoard, single, e])
          have step2 : Can G (single D.x₄ 4 ⊞ onSet (fun v => C₄ v ∧ v ≠ D.x₄ ∧ ¬ A v) ⊞ single D.h₄ 1) (single D.w₄ 2) :=
            ((s_x4_w4.add s_h4_w4).less fun v => by by_cases e : v = D.w₄ <;> simp [addBoard, single, e]).more fun v => by
              by_cases e : v = D.x₄ <;> simp [addBoard, single, e] <;> omega
          refine d4 (Can.deliver.1 (((step1.left (onSet (fun v => C₄ v ∧ v ≠ D.x₄ ∧ ¬ A v) ⊞ single D.h₄ 1)).trans
            (step2.more fun v => by simp only [addBoard]; omega)).more fun v => ?_))
          have hon : onSet A v + single D.x₄ 1 v + onSet (fun v => C₄ v ∧ v ≠ D.x₄ ∧ ¬ A v) v + single D.h₄ 1 v ≤ onSet R' v := by
            by_cases e4 : v = D.h₄
            · subst v; have n1 : ¬ A D.h₄ := fun h => nC4_h4 (hAsub _ h).1
              simp [onSet, single, n1, x4_nh4.symm, nC4_h4, hh4R]
            · by_cases ex4 : v = D.x₄
              · subst v; have n1 : ¬ A D.x₄ := fun h => (hAsub _ h).2 rfl
                simp [onSet, single, n1, e4, Gcut.x4]
              · by_cases av : A v; · simp [onSet, single, e4, ex4, av, (hAsub v av).1.last.1]
                by_cases cv : C₄ v; · simp [onSet, single, e4, ex4, av, cv, cv.last.1]
                simp [onSet, single, e4, ex4, av, cv]
          simp only [addBoard]; omega
      · let R₄ : V → Prop := Join G R' D.x₄
        have hR4_conn : ∀ a b, R₄ a → R₄ b → Join G R₄ a b := fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha
        have h4R4 : R₄ D.h₄ := (Join.refl Gcut.x4).tail D.x₄h₄ hh4R
        obtain ⟨z₀, jz₀, z0h3⟩ := reach_unique_shell D.K_conn (M := R₄) (fun v hv => Gcut.sub v hv.last) (Join.refl Gcut.x4) Gcut.cK
          (fun h => Gcut.nc h.last) fun a b ha ab kb n4b => by
            have nrb : ¬ R' b := fun rb => n4b (ha.tail ab rb)
            exact Gcut.exitK a b ha.last ab kb nrb
        have nz0_C4 : ¬ C₄ z₀ := fun h => hitC4 ⟨z₀, h, z0h3⟩
        have hR4_noC4 : Join G (fun v => R₄ v ∧ ¬ C₄ v) z₀ D.h₄ := by
          refine comp_compl_of_shell_one hR4_conn (y := D.h₄) (fun a b ha ab r4b ncb => ?_) jz₀.last nz0_C4 h4R4 nC4_h4
          apply Classical.byContradiction; intro bh4
          exact ncb (ha.tail ab ⟨r4b.last, bh4⟩)
        have s1 : Can G (onSet (fun v => R₄ v ∧ ¬ C₄ v) ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single D.w₄ 1) :=
          ((((D.pair_to_hub_extra D.x₃h₃).trans (Can.move (G.symm z0h3))).left (onSet (fun v => R₄ v ∧ ¬ C₄ v))).more fun v => by
            simp only [addBoard]; omega).trans
            ((D.send_one_from_extra hR4_noC4 D.h₄w₄ (fun h => nw4R h.1.last)).more fun v => by simp only [addBoard]; omega)
        have s2 : Can G (onSet C₄ ⊞ single D.x₄ 2) (single D.w₄ 1) :=
          D.send_one_from_comp (Join.in_comp j4 x4C4) uw4 nC4_w4
        refine d4 (Can.deliver.1 (((s1.add s2).less fun v => by by_cases e : v = D.w₄ <;> simp [addBoard, single, e]).more fun v => ?_))
        have hon : onSet (fun v => R₄ v ∧ ¬ C₄ v) v + onSet C₄ v ≤ onSet R' v := by
          by_cases cv : C₄ v; · simp [onSet, cv, cv.last.1]
          by_cases r4v : R₄ v; · simp [onSet, cv, r4v, r4v.last]
          simp [onSet, cv, r4v]
        simp only [addBoard]; omega
  exact ⟨d3, d4, hno_w3, hno_w4⟩

/-! ## Section 4: Unified Trio Dispatcher for `c = h₃` (`trio_h3_eq_cuts`, `trio_h3_one_h3`, `trio_h3_dispatch`) -/

/-- Shared-cut closure (`q₁ = q₂ = q`, either `q = h₃` or `q ≠ h₃`) for `c = h₃`! -/
theorem trio_h3_eq_cuts (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R' M₁ M₂ : V → Prop} {q : V}
    (Gcut : D.GoodCut6A R' D.h₃) (hh4R : R' D.h₄)
    (hR_to_h3 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.h₃ 2))
    (hno4 : ¬ Delivers G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) D.w₄ 2)
    (hR_nw3 : ∀ u, R' u → ¬ G.adj u D.w₃)
    (sub1 : ∀ v, M₁ v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃)
    (sub2 : ∀ v, M₂ v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃)
    (disj12 : ∀ v, M₁ v → ¬ M₂ v)
    (hh1 : M₁ D.h₁) (hh2 : M₂ D.h₂)
    (sP1 : ∀ v, 1 ≤ D.P₁ v → M₁ v) (sP2 : ∀ v, 1 ≤ D.P₂ v → M₂ v)
    (hq : D.K q ∧ ¬ R' q ∧ ¬ M₁ q ∧ ¬ M₂ q)
    (ex1 : ∀ u v, M₁ u → G.adj u v → M₁ v ∨ v = q ∨ v = D.w₁)
    (ex2 : ∀ u v, M₂ u → G.adj u v → M₂ v ∨ v = q ∨ v = D.w₂)
    (connMid : ∀ a b, (D.K a ∧ ¬ R' a ∧ ¬ M₁ a ∧ ¬ M₂ a) → (D.K b ∧ ¬ R' b ∧ ¬ M₁ b ∧ ¬ M₂ b) →
      Join G (fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v) a b) : Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R' v
  let K_mid : V → Prop := fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v
  have h3Mid : K_mid D.h₃ := ⟨jh₃, Gcut.nc, fun h => (sub1 _ h).2.2 rfl, fun h => (sub2 _ h).2.2 rfl⟩
  have qMid : K_mid q := hq
  have wr := D.w_ne_r
  have hsubO1 : ∀ v, M₁ v → D.O v := fun v mv => (sub1 v mv).1.last
  have hsubO2 : ∀ v, M₂ v → D.O v := fun v mv => (sub2 v mv).1.last
  have hsubOR : ∀ v, R' v → D.O v := fun v rv => (Gcut.sub v rv).last
  have hcov_all : ∀ v, onSet M₁ v + onSet M₂ v + onSet R' v + onSet K_mid v ≤ onSet D.O v := fun v => by
    by_cases m1 : M₁ v
    · have nkm : ¬ K_mid v := fun h => h.2.2.1 m1
      simp [onSet, O, m1, disj12 v m1, (sub1 v m1).2.1, nkm, hsubO1 v m1]
    · by_cases m2 : M₂ v
      · have nkm : ¬ K_mid v := fun h => h.2.2.2 m2
        simp [onSet, O, m1, m2, (sub2 v m2).2.1, nkm, hsubO2 v m2]
      · by_cases rv : R' v
        · have nkm : ¬ K_mid v := fun h => h.2.1 rv
          simp [onSet, O, m1, m2, rv, nkm, hsubOR v rv]
        · by_cases km : K_mid v
          · simp [onSet, O, m1, m2, rv, km, km.1.last]
          · simp [onSet, m1, m2, rv, km]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have ha1M : M₁ a₁ := sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)
  have hb1M : M₁ b₁ := sP1 b₁ (by rw [hP₁ b₁]; simp [single])
  have ha2M : M₂ a₂ := sP2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2M : M₂ b₂ := sP2 b₂ (by rw [hP₂ b₂]; simp [single])
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hM1_hit : ∃ z, Join G M₁ D.h₁ z ∧ G.adj z q :=
    reach_unique_shell hKout_conn (fun v mv => ⟨(sub1 v mv).1, (sub1 v mv).2.1⟩) hh1 ⟨hq.1, hq.2.1⟩ hq.2.2.1
      fun a b ma ab kb nmb => by
        rcases ex1 a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D.O_ne_r_w kb.1.last).2.1
  have hM2_hit : ∃ z, Join G M₂ D.h₂ z ∧ G.adj z q :=
    reach_unique_shell hKout_conn (fun v mv => ⟨(sub2 v mv).1, (sub2 v mv).2.1⟩) hh2 ⟨hq.1, hq.2.1⟩ hq.2.2.2
      fun a b ma ab kb nmb => by
        rcases ex2 a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D.O_ne_r_w kb.1.last).2.2.1
  have w_R_M2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet K_mid ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) := by
    obtain ⟨z₂, jz₂, z2q⟩ := hM2_hit
    have j32 : Join G (fun v => K_mid v ∨ M₂ v) D.h₃ D.h₂ :=
      (((connMid D.h₃ q h3Mid qMid).mono fun _ h => .inl h).tail (G.symm z2q) (.inr jz₂.last)).trans (jz₂.symm.mono fun _ h => .inr h)
    exact ((hR_to_h3.left (onSet (fun v => K_mid v ∨ M₂ v) ⊞ D.P₂)).trans
      ((LeafFiveProof.full_win_with_extra D.f₂ j32).more fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by
        have hon : onSet (fun v => K_mid v ∨ M₂ v) v ≤ onSet K_mid v + onSet M₂ v := by
          by_cases a : K_mid v <;> by_cases b : M₂ v <;> simp [onSet, a, b]
        simp only [addBoard]; omega
  have w_R_M1 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet K_mid ⊞ onSet M₁ ⊞ D.P₁)) (single r 1) := by
    obtain ⟨z₁, jz₁, z1q⟩ := hM1_hit
    have j31 : Join G (fun v => K_mid v ∨ M₁ v) D.h₃ D.h₁ :=
      (((connMid D.h₃ q h3Mid qMid).mono fun _ h => .inl h).tail (G.symm z1q) (.inr jz₁.last)).trans (jz₁.symm.mono fun _ h => .inr h)
    exact ((hR_to_h3.left (onSet (fun v => K_mid v ∨ M₁ v) ⊞ D.P₁)).trans
      ((LeafFiveProof.full_win_with_extra D.f₁ j31).more fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by
        have hon : onSet (fun v => K_mid v ∨ M₁ v) v ≤ onSet K_mid v + onSet M₁ v := by
          by_cases a : K_mid v <;> by_cases b : M₁ v <;> simp [onSet, a, b]
        simp only [addBoard]; omega
  by_cases w1_alone : Delivers G (onSet M₁ ⊞ D.P₁) D.w₁ 2
  · exact D.deliver_of_can ((Can.deliver.2 w1_alone).trans (Can.move D.f₁.door.1)) w_R_M2 fun v => by
      have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases w2_alone : Delivers G (onSet M₂ ⊞ D.P₂) D.w₂ 2
  · exact D.deliver_of_can ((Can.deliver.2 w2_alone).trans (Can.move D.f₂.door.1)) w_R_M1 fun v => by
      have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  have hM1_q : Can G (onSet M₁ ⊞ D.P₁) (single q 2) :=
    (D.cut_M1_to_q_or_w1 D.f₁ hsubO1 sP1 hq.2.2.1 (D.O_ne_r_w hq.1.last).1 (D.O_ne_r_w hq.1.last).2.1 wr.1 ex1).resolve_left
      fun h => w1_alone (Can.deliver.1 h)
  have hM2_q : Can G (onSet M₂ ⊞ D.P₂) (single q 2) :=
    (D.cut_M1_to_q_or_w1 D.f₂ hsubO2 sP2 hq.2.2.2 (D.O_ne_r_w hq.1.last).1 (D.O_ne_r_w hq.1.last).2.2.1 wr.2.1 ex2).resolve_left
      fun h => w2_alone (Can.deliver.1 h)
  have hM1_half : Can G (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2) (single q 1) :=
    (D.cut_M1_half_to_q D.f₁ (fun v => by rw [hP₁ v]; exact Nat.le_refl _) ha₁ hb₁ hh1 ha1M hq.2.2.1
      (D.O_ne_r_w hq.1.last).2.1 hsubO1 ex1).resolve_left fun h => w1_alone (Can.deliver.1 h)
  have hM2_half : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) (single q 1) :=
    (D.cut_M1_half_to_q D.f₂ (fun v => by rw [hP₂ v]; exact Nat.le_refl _) ha₂ hb₂ hh2 ha2M hq.2.2.2
      (D.O_ne_r_w hq.1.last).2.2.1 hsubO2 ex2).resolve_left fun h => w2_alone (Can.deliver.1 h)
  have hno_R_add2 : ¬ Delivers G (onSet R' ⊞ single D.x₄ 2 ⊞ single D.h₃ 2) D.w₄ 2 := fun hd =>
    hno4 (Can.deliver.1 ((((D.pair_to_hub_extra D.x₃h₃).left (onSet R' ⊞ single D.x₄ 2)).more fun v => by
      simp only [addBoard]; omega).trans ((Can.deliver.2 hd).more fun v => by simp only [addBoard]; omega)))
  let rS : {v // D.S v} := ⟨r, D.S_r⟩
  let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
  let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
  let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
  let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
  let h3S : {v // D.S v} := ⟨D.h₃, .inl jh₃⟩
  let a1S : {v // D.S v} := ⟨a₁, .inl (sub1 a₁ ha1M).1⟩
  let a2S : {v // D.S v} := ⟨a₂, .inl (sub2 a₂ ha2M).1⟩
  let x4S : {v // D.S v} := ⟨D.x₄, .inl (Gcut.sub D.x₄ Gcut.x4)⟩
  have dne : ∀ {x y : {v // D.S v}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
  have mk_w1_from_add1 : Delivers G (onSet M₁ ⊞ single a₁ 2 ⊞ single q 2) D.w₁ 2 →
      Can G (onSet M₁ ⊞ D.P₁ ⊞ single q 1) (single r 1) := fun add1 => by
    obtain ⟨S₁, S₂, hS1, hS2, disjS, sS1, sS2⟩ := weak_pair_add_two D.conn D.f₁
      (fun v => by rw [hP₁ v]; exact Nat.le_refl _) ha₁ hb₁ hh1 ha1M hb1M hq.2.2.1 (D.O_ne_r_w hq.1.last).2.1
      (fun v mv => ⟨(D.O_ne_r_w (hsubO1 v mv)).1, (D.O_ne_r_w (hsubO1 v mv)).2.1⟩) ex1 w1_alone add1
    have p1 : Can G (onSet S₁ ⊞ single a₁ 2 ⊞ single q 1 ⊞ onSet S₂) (single D.w₁ 1) :=
      ((((sS1.left (single q 1)).less (U := single q 2) fun v => by by_cases e : v = q <;> simp [addBoard, single, e]).left (onSet S₂)).trans
        (sS2.more fun v => by simp only [addBoard]; omega))
    have p2 : Can G (single b₁ 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door hb₁ D.f₁.hw
    refine (LeafFiveProof.can_join_door D.f₁.door.1 p1 p2).more fun v => ?_
    have hp := hP₁ v
    have hon : onSet S₁ v + onSet S₂ v + single D.h₁ 1 v ≤ onSet M₁ v := by
      by_cases e : v = D.h₁
      · subst v
        have n1 : ¬ S₁ D.h₁ := fun h => (hS1 _ h).2 rfl
        have n2 : ¬ S₂ D.h₁ := fun h => (hS2 _ h).2 rfl
        simp [onSet, single, n1, n2, hh1]
      · by_cases s1 : S₁ v; · simp [onSet, single, e, s1, disjS v s1, (hS1 v s1).1]
        by_cases s2 : S₂ v; · simp [onSet, single, e, s1, s2, (hS2 v s2).1]
        simp [onSet, single, e, s1, s2]
    simp only [addBoard]; omega
  have mk_w2_from_add2 : Delivers G (onSet M₂ ⊞ single a₂ 2 ⊞ single q 2) D.w₂ 2 →
      Can G (onSet M₂ ⊞ D.P₂ ⊞ single q 1) (single r 1) := fun add2 => by
    obtain ⟨S₁, S₂, hS1, hS2, disjS, sS1, sS2⟩ := weak_pair_add_two D.conn D.f₂
      (fun v => by rw [hP₂ v]; exact Nat.le_refl _) ha₂ hb₂ hh2 ha2M hb2M hq.2.2.2 (D.O_ne_r_w hq.1.last).2.2.1
      (fun v mv => ⟨(D.O_ne_r_w (hsubO2 v mv)).1, (D.O_ne_r_w (hsubO2 v mv)).2.2.1⟩) ex2 w2_alone add2
    have p1 : Can G (onSet S₁ ⊞ single a₂ 2 ⊞ single q 1 ⊞ onSet S₂) (single D.w₂ 1) :=
      ((((sS1.left (single q 1)).less (U := single q 2) fun v => by by_cases e : v = q <;> simp [addBoard, single, e]).left (onSet S₂)).trans
        (sS2.more fun v => by simp only [addBoard]; omega))
    have p2 : Can G (single b₂ 2 ⊞ single D.h₂ 1) (single D.w₂ 1) := LeafFiveProof.can_half_door hb₂ D.f₂.hw
    refine (LeafFiveProof.can_join_door D.f₂.door.1 p1 p2).more fun v => ?_
    have hp := hP₂ v
    have hon : onSet S₁ v + onSet S₂ v + single D.h₂ 1 v ≤ onSet M₂ v := by
      by_cases e : v = D.h₂
      · subst v
        have n1 : ¬ S₁ D.h₂ := fun h => (hS1 _ h).2 rfl
        have n2 : ¬ S₂ D.h₂ := fun h => (hS2 _ h).2 rfl
        simp [onSet, single, n1, n2, hh2]
      · by_cases s1 : S₁ v; · simp [onSet, single, e, s1, disjS v s1, (hS1 v s1).1]
        by_cases s2 : S₂ v; · simp [onSet, single, e, s1, s2, (hS2 v s2).1]
        simp [onSet, single, e, s1, s2]
    simp only [addBoard]; omega
  by_cases hq3 : q = D.h₃
  · subst hq3
    by_cases mr : ∃ u, K_mid u ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := mr
      have nrM : ¬ K_mid r := fun h => (D.O_ne_r_w h.1.last).1 rfl
      have w1 : Can G (onSet K_mid ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        ((hR_to_h3.left (onSet K_mid)).trans
          ((D.send_one_from_comp (connMid D.h₃ u h3Mid hu) ur nrM).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
            simp only [addBoard]; omega
      have w2 : Can G (onSet M₁ ⊞ D.P₁ ⊞ (onSet M₂ ⊞ D.P₂)) (single r 1) :=
        ((hM1_q.add hM2_q).less fun v => by by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans
          (D.can_hub4_r D.h₃w₃ D.door₃.1)
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases mw1 : ∃ u, K_mid u ∧ G.adj u D.w₁
    · obtain ⟨u, hu, uw1⟩ := mw1
      have nw1M : ¬ K_mid D.w₁ := fun h => (D.O_ne_r_w h.1.last).2.1 rfl
      have uh3 : u ≠ D.h₃ := fun e => D.h₃_nw D.w₁ (.inl rfl) (e ▸ uw1)
      obtain ⟨p, jp, ph3⟩ := (connMid D.h₃ u h3Mid hu).symm.hit_first uh3
      have s1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.w₁ 1) :=
        (((hR_to_h3.trans (Can.move (G.symm ph3))).left (onSet (fun v => K_mid v ∧ v ≠ D.h₃))).trans
          ((D.send_one_from_extra jp.symm uw1 (fun h => nw1M h.1)).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
            simp only [addBoard]; omega
      have w1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞
          (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
      have w2 : Can G (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2 ⊞ single D.h₃ 1 ⊞ (onSet M₂ ⊞ D.P₂)) (single r 1) :=
        (((hM1_half.left (single D.h₃ 1)).add hM2_q).less fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v; have hp := hP₁ v
      have hon1 : onSet (fun v => K_mid v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      have hon2 : single D.h₁ 1 v + onSet (fun v => M₁ v ∧ v ≠ D.h₁) v ≤ onSet M₁ v := by
        by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1]
        by_cases m : M₁ v <;> simp [onSet, single, e, m]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases mw2 : ∃ u, K_mid u ∧ G.adj u D.w₂
    · obtain ⟨u, hu, uw2⟩ := mw2
      have nw2M : ¬ K_mid D.w₂ := fun h => (D.O_ne_r_w h.1.last).2.2.1 rfl
      have uh3 : u ≠ D.h₃ := fun e => D.h₃_nw D.w₂ (.inr (.inl rfl)) (e ▸ uw2)
      obtain ⟨p, jp, ph3⟩ := (connMid D.h₃ u h3Mid hu).symm.hit_first uh3
      have s1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.w₂ 1) :=
        (((hR_to_h3.trans (Can.move (G.symm ph3))).left (onSet (fun v => K_mid v ∧ v ≠ D.h₃))).trans
          ((D.send_one_from_extra jp.symm uw2 (fun h => nw2M h.1)).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
            simp only [addBoard]; omega
      have w1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞
          (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₂.door.1 s1 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
      have w2 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ single D.h₃ 1 ⊞ (onSet M₁ ⊞ D.P₁)) (single r 1) :=
        (((hM2_half.left (single D.h₃ 1)).add hM1_q).less fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v; have hp := hP₂ v
      have hon1 : onSet (fun v => K_mid v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      have hon2 : single D.h₂ 1 v + onSet (fun v => M₂ v ∧ v ≠ D.h₂) v ≤ onSet M₂ v := by
        by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2]
        by_cases m : M₂ v <;> simp [onSet, single, e, m]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases mw4 : ∃ u, K_mid u ∧ G.adj u D.w₄
    · obtain ⟨u, hu, uw4⟩ := mw4
      have nw4M : ¬ K_mid D.w₄ := fun h => (D.O_ne_r_w h.1.last).2.2.2.2 rfl
      have uh3 : u ≠ D.h₃ := fun e => D.h₃_nw D.w₄ (.inr (.inr rfl)) (e ▸ uw4)
      obtain ⟨p, jp, ph3⟩ := (connMid D.h₃ u h3Mid hu).symm.hit_first uh3
      have s1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet M₁ ⊞ D.P₁)) (single D.w₄ 1) :=
        (((hM1_q.trans (Can.move (G.symm ph3))).left (onSet (fun v => K_mid v ∧ v ≠ D.h₃))).trans
          ((D.send_one_from_extra jp.symm uw4 (fun h => nw4M h.1)).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
            simp only [addBoard]; omega
      have w1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet M₁ ⊞ D.P₁) ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 s1 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      have w2 : Can G (onSet M₂ ⊞ D.P₂ ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single r 1) :=
        ((hM2_q.add (D.pair_to_hub_extra D.x₃h₃)).less fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v
      have hon1 : onSet (fun v => K_mid v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      have hon2 : single D.h₄ 1 v ≤ onSet R' v := by
        by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
        simp [single, e]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases add1 : Delivers G (onSet M₁ ⊞ single a₁ 2 ⊞ single D.h₃ 2) D.w₁ 2
    · have w1 := mk_w1_from_add1 add1
      have w2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet M₂ ⊞ D.P₂)) (single r 1) :=
        ((hR_to_h3.add hM2_q).less fun v => by by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans
          (D.can_hub4_r D.h₃w₃ D.door₃.1)
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hcv := hcov_all v
        have h3 : single D.h₃ 1 v ≤ onSet K_mid v := by
          by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
          simp [single, e]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases add2 : Delivers G (onSet M₂ ⊞ single a₂ 2 ⊞ single D.h₃ 2) D.w₂ 2
    · have w1 := mk_w2_from_add2 add2
      have w2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet M₁ ⊞ D.P₁)) (single r 1) :=
        ((hR_to_h3.add hM1_q).less fun v => by by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans
          (D.can_hub4_r D.h₃w₃ D.door₃.1)
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hcv := hcov_all v
        have h3 : single D.h₃ 1 v ≤ onSet K_mid v := by
          by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
          simp [single, e]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
    exfalso
    refine single_cut_trio_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
      (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := h3S) (a₁ := a1S) (a₂ := a2S) (a₃ := x4S)
      (U₁ := fun x => M₁ x.1) (U₂ := fun x => M₂ x.1) (U₃ := fun x => R' x.1)
      (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
      (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
      (fun x hx => have h := D.O_ne_r_w (hsubO1 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (fun x hx => have h := D.O_ne_r_w (hsubO2 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (fun x hx => have h := D.O_ne_r_w (hsubOR x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (have h := D.O_ne_r_w D.O_h₃; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hq.2.2.1, hq.2.2.2, Gcut.nc⟩)
      (fun x => disj12 x.1) (fun x m1 rv => (sub1 x.1 m1).2.1 rv) (fun x m2 rv => (sub2 x.1 m2).2.1 rv)
      ha1M ha2M Gcut.x4
      (fun u v hu uv => by rcases ex1 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
      (fun u v hu uv => by rcases ex2 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
      (fun u v hu uv => by
        have huv : G.adj u.1 v.1 := uv
        rcases Gcut.ex_all D u.1 v.1 hu huv with h | h | h | h
        · exact .inl h
        · exact .inr (.inl (Subtype.ext h))
        · exact absurd (h ▸ huv) (hR_nw3 u.1 hu)
        · exact .inr (.inr (Subtype.ext h)))
      (fun u v unr unw1 unw2 unw3 unw4 nu1 nu2 nru uv => by
        have huv : G.adj u.1 v.1 := uv
        have ku : D.K u.1 := D.sub_eq_K unr unw1 unw2 unw3 unw4
        have kmu : K_mid u.1 := ⟨ku, nru, nu1, nu2⟩
        by_cases ov : D.O v.1
        · have h := D.O_ne_r_w ov; exact .inl ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩
        · have cz : C v.1 = 0 := (D.not_O_iff_zero v.1).1 ov
          rcases D.only_zero v.1 cz with e | e | e | e | e
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mr
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw1
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw2
          · exact .inr (Subtype.ext e)
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw4)
      (fun hd => add1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a1S, h3S]; omega) hd))
      (fun hd => add2 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a2S, h3S]; omega) hd))
      (fun hd => hno_R_add2 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, x4S, h3S]; omega) hd))
  · -- `q ≠ D.h₃` (`two_cut_trio_contradiction` on `D.subGraph`: `c := q, y₂ := h₃, U₁ := M₁, U₂ := R', U₃ := M₂`)
    have w12_noq : Can G (onSet M₁ ⊞ D.P₁ ⊞ (onSet M₂ ⊞ D.P₂)) (single r 1) := by
      obtain ⟨z₂, jz₂, z2q⟩ := hM2_hit
      exact (((hM1_q.trans (Can.move (G.symm z2q))).left (onSet M₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega)
    have w_qKmR : Can G (single q 2 ⊞ onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
      obtain ⟨p, jp, pq⟩ := (connMid D.h₃ q h3Mid qMid).hit_first (Ne.symm hq3)
      have s3 : Can G (single q 2 ⊞ onSet (fun v => K_mid v ∧ v ≠ q ∧ v ≠ D.h₃)) (single D.h₃ 1) := by
        by_cases ph3 : p = D.h₃
        · subst p; exact (Can.move (G.symm pq)).more fun v => by simp only [addBoard]; omega
        · obtain ⟨p', jp', p'h3⟩ := jp.symm.hit_first ph3
          have jp'' : Join G (fun v => K_mid v ∧ v ≠ q ∧ v ≠ D.h₃) p p' :=
            jp'.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
          exact (((Can.move (G.symm pq)).left (onSet (fun v => K_mid v ∧ v ≠ q ∧ v ≠ D.h₃))).more fun v => by
            simp only [addBoard]; omega).trans
            ((D.send_one_from_extra jp'' p'h3 (fun h => h.2.2 rfl)).more fun v => by simp only [addBoard]; omega)
      refine (((s3.left (single D.h₃ 1)).add hR_to_h3).less fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1) |>.more fun v => ?_
      have hon : onSet (fun v => K_mid v ∧ v ≠ q ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet (fun v => K_mid v ∧ v ≠ q) v := by
        by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid, Ne.symm hq3]
        by_cases k : K_mid v ∧ v ≠ q <;> simp [onSet, single, e, k]
      simp only [addBoard]; omega
    by_cases mr : ∃ u, K_mid u ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := mr
      have nrM : ¬ K_mid r := fun h => (D.O_ne_r_w h.1.last).1 rfl
      have w1 : Can G (onSet K_mid ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        ((hR_to_h3.left (onSet K_mid)).trans
          ((D.send_one_from_comp (connMid D.h₃ u h3Mid hu) ur nrM).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
            simp only [addBoard]; omega
      exact D.deliver_of_can w1 w12_noq fun v => by
        have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases mw4 : ∃ u, K_mid u ∧ G.adj u D.w₄
    · obtain ⟨u, hu, uw4⟩ := mw4
      have nw4M : ¬ K_mid D.w₄ := fun h => (D.O_ne_r_w h.1.last).2.2.2.2 rfl
      have s1' : Can G (onSet K_mid ⊞ single D.x₃ 2) (single D.w₄ 1) :=
        (((Can.move D.x₃h₃).left (onSet K_mid)).trans
          ((D.send_one_from_extra (connMid D.h₃ u h3Mid hu) uw4 nw4M).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
            simp only [addBoard]; omega
      have w1' : Can G (onSet K_mid ⊞ single D.x₃ 2 ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 s1' (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      refine D.deliver_of_can w1' w12_noq fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v
      have hh4 : single D.h₄ 1 v ≤ onSet R' v := by
        by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
        simp [single, e]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases mw1 : ∃ u, K_mid u ∧ G.adj u D.w₁
    · obtain ⟨u, hu, uw1⟩ := mw1
      have nw1M : ¬ K_mid D.w₁ := fun h => (D.O_ne_r_w h.1.last).2.1 rfl
      by_cases j3u : Join G (fun v => K_mid v ∧ v ≠ q) D.h₃ u
      · have s1 : Can G (onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.w₁ 1) :=
          ((hR_to_h3.left (onSet (fun v => K_mid v ∧ v ≠ q))).more fun v => by simp only [addBoard]; omega).trans
            ((D.send_one_from_comp j3u uw1 (fun h => nw1M h.1)).more fun v => by simp only [addBoard]; omega)
        have w1 : Can G (onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
        obtain ⟨z₂, jz₂, z2q⟩ := hM2_hit
        have w2 : Can G (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2 ⊞ single q 1 ⊞ (onSet M₂ ⊞ D.P₂)) (single r 1) :=
          ((((hM1_half.left (single q 1)).less fun v => by by_cases e : v = q <;> simp [addBoard, single, e]).trans
            (Can.move (G.symm z2q))).left (onSet M₂ ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega) |>.more fun v => by simp only [addBoard]; omega
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov_all v; have hp := hP₁ v
        have hon1 : onSet (fun v => K_mid v ∧ v ≠ q) v + single q 1 v ≤ onSet K_mid v := by
          by_cases e : v = q; · subst v; simp [onSet, single, qMid]
          by_cases k : K_mid v <;> simp [onSet, single, e, k]
        have hon2 : single D.h₁ 1 v + onSet (fun v => M₁ v ∧ v ≠ D.h₁) v ≤ onSet M₁ v := by
          by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1]
          by_cases m : M₁ v <;> simp [onSet, single, e, m]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
      · have s1 : Can G (onSet (fun v => K_mid v ∧ ¬ Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v) ⊞
            (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2)) (single D.w₁ 1) := by
          let C3 : V → Prop := Join G (fun w => K_mid w ∧ w ≠ q) D.h₃
          have nC3q : ¬ C3 q := fun j => j.last.2 rfl
          have jq_u : Join G (fun v => K_mid v ∧ ¬ C3 v) q u := by
            by_cases uq : u = q
            · subst u; exact .refl ⟨qMid, nC3q⟩
            · obtain ⟨p, jp, pq⟩ := (connMid q u qMid hu).symm.hit_first uq
              have hbuild : ∀ y, Join G (fun w => K_mid w ∧ w ≠ q) u y → Join G (fun v => K_mid v ∧ ¬ C3 v) u y := fun y jy => by
                induction jy with
                | refl => exact .refl ⟨hu, j3u⟩
                | @tail a b jua ab hb ih => exact ih.tail ab ⟨hb.1, fun h => j3u (h.trans (jua.tail ab hb).symm)⟩
              exact ((Join.refl ⟨qMid, nC3q⟩).tail (G.symm pq) (hbuild p jp).last).trans (hbuild p jp).symm
          exact ((hM1_half.left (onSet (fun v => K_mid v ∧ ¬ C3 v))).trans
            ((D.send_one_from_extra jq_u uw1 (fun h => nw1M h.1)).more fun v => by simp only [addBoard]; omega)).more fun v => by
              simp only [addBoard, C3]; omega
        have w1 : Can G (onSet (fun v => K_mid v ∧ ¬ Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v) ⊞
            (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2) ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
        have w2 : Can G (onSet M₂ ⊞ D.P₂ ⊞ onSet (Join G (fun w => K_mid w ∧ w ≠ q) D.h₃) ⊞
            (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
          let C3 : V → Prop := Join G (fun w => K_mid w ∧ w ≠ q) D.h₃
          obtain ⟨p, jp, pq⟩ := (connMid D.h₃ q h3Mid qMid).hit_first (Ne.symm hq3)
          have s3 : Can G (onSet M₂ ⊞ D.P₂ ⊞ onSet (fun v => C3 v ∧ v ≠ D.h₃)) (single D.h₃ 1) := by
            by_cases ph3 : p = D.h₃
            · subst p; exact (hM2_q.trans (Can.move (G.symm pq))).more fun v => by simp only [addBoard]; omega
            · obtain ⟨p', jp', p'h3⟩ := jp.symm.hit_first ph3
              have hC3p : Join G (fun v => C3 v ∧ v ≠ D.h₃) p p' := by
                have hmk : ∀ y, Join G (fun w => K_mid w ∧ w ≠ q ∧ w ≠ D.h₃) p y →
                    Join G (fun v => C3 v ∧ v ≠ D.h₃) p y := fun y jy => by
                  induction jy with
                  | refl => exact .refl ⟨jp, ph3⟩
                  | @tail a b _ ab hb ih => exact ih.tail ab ⟨ih.last.1.tail ab ⟨hb.1, hb.2.1⟩, hb.2.2⟩
                exact hmk p' (jp'.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
              exact (((hM2_q.trans (Can.move (G.symm pq))).left (onSet (fun v => C3 v ∧ v ≠ D.h₃))).more fun v => by
                simp only [addBoard]; omega).trans
                ((D.send_one_from_extra hC3p p'h3 (fun h => h.2 rfl)).more fun v => by simp only [addBoard]; omega)
          refine (((s3.left (single D.h₃ 1)).add hR_to_h3).less fun v => by
            by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1) |>.more fun v => ?_
          have hon : onSet (fun v => C3 v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet C3 v := by
            by_cases e : v = D.h₃
            · subst v
              have hc3 : C3 D.h₃ := Join.refl ⟨h3Mid, Ne.symm hq3⟩
              simp [onSet, single, hc3]
            · by_cases c : C3 v <;> simp [onSet, single, e, c]
          dsimp only [C3] at hon; simp only [addBoard, C3]; omega
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov_all v; have hp := hP₁ v
        have hon1 : onSet (fun v => K_mid v ∧ ¬ Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v) v +
            onSet (Join G (fun w => K_mid w ∧ w ≠ q) D.h₃) v ≤ onSet K_mid v := by
          by_cases c : Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v; · simp [onSet, c, c.last.1]
          by_cases k : K_mid v <;> simp [onSet, c, k]
        have hon2 : single D.h₁ 1 v + onSet (fun v => M₁ v ∧ v ≠ D.h₁) v ≤ onSet M₁ v := by
          by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1]
          by_cases m : M₁ v <;> simp [onSet, single, e, m]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases mw2 : ∃ u, K_mid u ∧ G.adj u D.w₂
    · obtain ⟨u, hu, uw2⟩ := mw2
      have nw2M : ¬ K_mid D.w₂ := fun h => (D.O_ne_r_w h.1.last).2.2.1 rfl
      by_cases j3u : Join G (fun v => K_mid v ∧ v ≠ q) D.h₃ u
      · have s1 : Can G (onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.w₂ 1) :=
          ((hR_to_h3.left (onSet (fun v => K_mid v ∧ v ≠ q))).more fun v => by simp only [addBoard]; omega).trans
            ((D.send_one_from_comp j3u uw2 (fun h => nw2M h.1)).more fun v => by simp only [addBoard]; omega)
        have w1 : Can G (onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₂.door.1 s1 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
        obtain ⟨z₁, jz₁, z1q⟩ := hM1_hit
        have w2 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ single q 1 ⊞ (onSet M₁ ⊞ D.P₁)) (single r 1) :=
          ((((hM2_half.left (single q 1)).less fun v => by by_cases e : v = q <;> simp [addBoard, single, e]).trans
            (Can.move (G.symm z1q))).left (onSet M₁ ⊞ D.P₁)).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega) |>.more fun v => by simp only [addBoard]; omega
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov_all v; have hp := hP₂ v
        have hon1 : onSet (fun v => K_mid v ∧ v ≠ q) v + single q 1 v ≤ onSet K_mid v := by
          by_cases e : v = q; · subst v; simp [onSet, single, qMid]
          by_cases k : K_mid v <;> simp [onSet, single, e, k]
        have hon2 : single D.h₂ 1 v + onSet (fun v => M₂ v ∧ v ≠ D.h₂) v ≤ onSet M₂ v := by
          by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2]
          by_cases m : M₂ v <;> simp [onSet, single, e, m]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
      · have s1 : Can G (onSet (fun v => K_mid v ∧ ¬ Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v) ⊞
            (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2)) (single D.w₂ 1) := by
          let C3 : V → Prop := Join G (fun w => K_mid w ∧ w ≠ q) D.h₃
          have nC3q : ¬ C3 q := fun j => j.last.2 rfl
          have jq_u : Join G (fun v => K_mid v ∧ ¬ C3 v) q u := by
            by_cases uq : u = q
            · subst u; exact .refl ⟨qMid, nC3q⟩
            · obtain ⟨p, jp, pq⟩ := (connMid q u qMid hu).symm.hit_first uq
              have hbuild : ∀ y, Join G (fun w => K_mid w ∧ w ≠ q) u y → Join G (fun v => K_mid v ∧ ¬ C3 v) u y := fun y jy => by
                induction jy with
                | refl => exact .refl ⟨hu, j3u⟩
                | @tail a b jua ab hb ih => exact ih.tail ab ⟨hb.1, fun h => j3u (h.trans (jua.tail ab hb).symm)⟩
              exact ((Join.refl ⟨qMid, nC3q⟩).tail (G.symm pq) (hbuild p jp).last).trans (hbuild p jp).symm
          exact ((hM2_half.left (onSet (fun v => K_mid v ∧ ¬ C3 v))).trans
            ((D.send_one_from_extra jq_u uw2 (fun h => nw2M h.1)).more fun v => by simp only [addBoard]; omega)).more fun v => by
              simp only [addBoard, C3]; omega
        have w1 : Can G (onSet (fun v => K_mid v ∧ ¬ Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v) ⊞
            (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₂.door.1 s1 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
        have w2 : Can G (onSet M₁ ⊞ D.P₁ ⊞ onSet (Join G (fun w => K_mid w ∧ w ≠ q) D.h₃) ⊞
            (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
          let C3 : V → Prop := Join G (fun w => K_mid w ∧ w ≠ q) D.h₃
          obtain ⟨p, jp, pq⟩ := (connMid D.h₃ q h3Mid qMid).hit_first (Ne.symm hq3)
          have s3 : Can G (onSet M₁ ⊞ D.P₁ ⊞ onSet (fun v => C3 v ∧ v ≠ D.h₃)) (single D.h₃ 1) := by
            by_cases ph3 : p = D.h₃
            · subst p; exact (hM1_q.trans (Can.move (G.symm pq))).more fun v => by simp only [addBoard]; omega
            · obtain ⟨p', jp', p'h3⟩ := jp.symm.hit_first ph3
              have hC3p : Join G (fun v => C3 v ∧ v ≠ D.h₃) p p' := by
                have hmk : ∀ y, Join G (fun w => K_mid w ∧ w ≠ q ∧ w ≠ D.h₃) p y →
                    Join G (fun v => C3 v ∧ v ≠ D.h₃) p y := fun y jy => by
                  induction jy with
                  | refl => exact .refl ⟨jp, ph3⟩
                  | @tail a b _ ab hb ih => exact ih.tail ab ⟨ih.last.1.tail ab ⟨hb.1, hb.2.1⟩, hb.2.2⟩
                exact hmk p' (jp'.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
              exact (((hM1_q.trans (Can.move (G.symm pq))).left (onSet (fun v => C3 v ∧ v ≠ D.h₃))).more fun v => by
                simp only [addBoard]; omega).trans
                ((D.send_one_from_extra hC3p p'h3 (fun h => h.2 rfl)).more fun v => by simp only [addBoard]; omega)
          refine (((s3.left (single D.h₃ 1)).add hR_to_h3).less fun v => by
            by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1) |>.more fun v => ?_
          have hon : onSet (fun v => C3 v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet C3 v := by
            by_cases e : v = D.h₃
            · subst v
              have hc3 : C3 D.h₃ := Join.refl ⟨h3Mid, Ne.symm hq3⟩
              simp [onSet, single, hc3]
            · by_cases c : C3 v <;> simp [onSet, single, e, c]
          dsimp only [C3] at hon; simp only [addBoard, C3]; omega
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov_all v; have hp := hP₂ v
        have hon1 : onSet (fun v => K_mid v ∧ ¬ Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v) v +
            onSet (Join G (fun w => K_mid w ∧ w ≠ q) D.h₃) v ≤ onSet K_mid v := by
          by_cases c : Join G (fun w => K_mid w ∧ w ≠ q) D.h₃ v; · simp [onSet, c, c.last.1]
          by_cases k : K_mid v <;> simp [onSet, c, k]
        have hon2 : single D.h₂ 1 v + onSet (fun v => M₂ v ∧ v ≠ D.h₂) v ≤ onSet M₂ v := by
          by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2]
          by_cases m : M₂ v <;> simp [onSet, single, e, m]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases add1 : Delivers G (onSet M₁ ⊞ single a₁ 2 ⊞ single q 2) D.w₁ 2
    · have w1 := mk_w1_from_add1 add1
      have w2 : Can G (onSet M₂ ⊞ D.P₂ ⊞ onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        ((hM2_q.left (onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans
          (w_qKmR.more fun v => by simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v
      have hon : single q 1 v + onSet (fun v => K_mid v ∧ v ≠ q) v ≤ onSet K_mid v := by
        by_cases e : v = q; · subst v; simp [onSet, single, qMid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases add2 : Delivers G (onSet M₂ ⊞ D.P₂ ⊞ single q 1) D.w₂ 2
    · have w1 : Can G (onSet M₂ ⊞ D.P₂ ⊞ single q 1) (single r 1) := (Can.deliver.2 add2).trans (Can.move D.f₂.door.1)
      have w2 : Can G (onSet M₁ ⊞ D.P₁ ⊞ onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        ((hM1_q.left (onSet (fun v => K_mid v ∧ v ≠ q) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans
          (w_qKmR.more fun v => by simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v
      have hon : single q 1 v + onSet (fun v => K_mid v ∧ v ≠ q) v ≤ onSet K_mid v := by
        by_cases e : v = q; · subst v; simp [onSet, single, qMid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    exfalso
    let qS : {v // D.S v} := ⟨q, .inl hq.1⟩
    let P2H : Board {v // D.S v} := fun x => D.P₂ x.1
    have hP2H_four : mass D.subGraph P2H = 4 :=
      (D.subGraph_mass fun v nv => Classical.byContradiction fun h => nv (.inl (D.sP₂_K j12 v (by omega)))).trans D.f₂.four
    refine two_cut_trio_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
      (w₁ := w1S) (w₂ := w4S) (w₃ := w3S) (w₄ := w2S) (c := qS) (y₂ := h3S) (a₁ := a1S) (a₂ := x4S)
      (U₁ := fun x => M₁ x.1) (U₂ := fun x => R' x.1) (U₃ := fun x => M₂ x.1) (P₃ := P2H)
      (dne D.dw₁₄) (dne D.dw₁₃) (dne D.dw₁₂) (dne D.dw₃₄.symm) (dne D.dw₂₄.symm) (dne D.dw₂₃.symm)
      (dne wr.1) (dne wr.2.2.2) (dne wr.2.2.1) (dne wr.2.1) (dne hq3)
      (fun x hx => have h := D.O_ne_r_w (hsubO1 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.2.2, dne h.2.2.2.1, dne h.2.2.1⟩)
      (fun x hx => have h := D.O_ne_r_w (hsubOR x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.2.2, dne h.2.2.2.1, dne h.2.2.1⟩)
      (fun x hx => have h := D.O_ne_r_w (hsubO2 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.2.2, dne h.2.2.2.1, dne h.2.2.1⟩)
      (have h := D.O_ne_r_w hq.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.2.2, dne h.2.2.2.1, dne h.2.2.1, hq.2.2.1, hq.2.1, hq.2.2.2⟩)
      (have h := D.O_ne_r_w D.O_h₃; ⟨dne h.1, dne h.2.1, dne h.2.2.2.2, dne h.2.2.2.1, dne h.2.2.1,
        fun m => (sub1 _ m).2.2 rfl, Gcut.nc, fun m => (sub2 _ m).2.2 rfl⟩)
      (fun x m1 rv => (sub1 x.1 m1).2.1 rv) (fun x => disj12 x.1) (fun x rv m2 => (sub2 x.1 m2).2.1 rv)
      ha1M Gcut.x4 (fun x hx => sP2 x.1 hx) hP2H_four (fun x => D.f₂.even x.1)
      (fun u v hu uv => by rcases ex1 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
      (fun u v hu uv => by
        have huv : G.adj u.1 v.1 := uv
        rcases Gcut.ex_all D u.1 v.1 hu huv with h | h | h | h
        · exact .inl h
        · exact .inr (.inl (Subtype.ext h))
        · exact absurd (h ▸ huv) (hR_nw3 u.1 hu)
        · exact .inr (.inr (Subtype.ext h)))
      (fun u v hu uv => by rcases ex2 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
      (fun u v unr unw1 unw4 unw3 unw2 nu1 nru nu2 uv => by
        have huv : G.adj u.1 v.1 := uv
        have ku : D.K u.1 := D.sub_eq_K unr unw1 unw2 unw3 unw4
        have kmu : K_mid u.1 := ⟨ku, nru, nu1, nu2⟩
        by_cases ov : D.O v.1
        · have h := D.O_ne_r_w ov; exact .inl ⟨dne h.1, dne h.2.1, dne h.2.2.2.2, dne h.2.2.2.1, dne h.2.2.1⟩
        · have cz : C v.1 = 0 := (D.not_O_iff_zero v.1).1 ov
          rcases D.only_zero v.1 cz with e | e | e | e | e
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mr
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw1
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw2
          · exact .inr (Subtype.ext e)
          · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw4)
      (fun hd => add1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a1S, qS]; omega) hd))
      (fun hd => hno_R_add2 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, x4S, h3S]; omega) hd))
      (fun hd => add2 (D.subGraph_delivers (fun x => by simp only [P2H, addBoard, onSet, D.single_sub_eq, qS]; omega) hd))

/-- One-cut-at-`h₃` closure (`q₁ = h₃ ≠ q₂`) for `c = h₃`! -/
theorem trio_h3_one_h3 (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R' M₁ M₂ : V → Prop} {q₂ : V}
    (Gcut : D.GoodCut6A R' D.h₃) (hh4R : R' D.h₄)
    (hR_to_h3 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.h₃ 2))
    (hno4 : ¬ Delivers G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) D.w₄ 2)
    (hR_nw3 : ∀ u, R' u → ¬ G.adj u D.w₃)
    (sub1 : ∀ v, M₁ v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃)
    (sub2 : ∀ v, M₂ v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃)
    (disj12 : ∀ v, M₁ v → ¬ M₂ v)
    (hh1 : M₁ D.h₁) (hh2 : M₂ D.h₂)
    (sP1 : ∀ v, 1 ≤ D.P₁ v → M₁ v) (sP2 : ∀ v, 1 ≤ D.P₂ v → M₂ v)
    (hq2 : D.K q₂ ∧ ¬ R' q₂ ∧ ¬ M₁ q₂ ∧ ¬ M₂ q₂) (h23 : q₂ ≠ D.h₃)
    (ex1 : ∀ u v, M₁ u → G.adj u v → M₁ v ∨ v = D.h₃ ∨ v = D.w₁)
    (ex2 : ∀ u v, M₂ u → G.adj u v → M₂ v ∨ v = q₂ ∨ v = D.w₂)
    (connMid : ∀ a b, (D.K a ∧ ¬ R' a ∧ ¬ M₁ a ∧ ¬ M₂ a) → (D.K b ∧ ¬ R' b ∧ ¬ M₁ b ∧ ¬ M₂ b) →
      Join G (fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v) a b) : Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R' v
  let K_mid : V → Prop := fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v
  have h3Mid : K_mid D.h₃ := ⟨jh₃, Gcut.nc, fun h => (sub1 _ h).2.2 rfl, fun h => (sub2 _ h).2.2 rfl⟩
  have q2Mid : K_mid q₂ := hq2
  have wr := D.w_ne_r
  have hsubO1 : ∀ v, M₁ v → D.O v := fun v mv => (sub1 v mv).1.last
  have hsubO2 : ∀ v, M₂ v → D.O v := fun v mv => (sub2 v mv).1.last
  have hsubOR : ∀ v, R' v → D.O v := fun v rv => (Gcut.sub v rv).last
  have hcov_all : ∀ v, onSet M₁ v + onSet M₂ v + onSet R' v + onSet K_mid v ≤ onSet D.O v := fun v => by
    by_cases m1 : M₁ v
    · have nkm : ¬ K_mid v := fun h => h.2.2.1 m1
      simp [onSet, O, m1, disj12 v m1, (sub1 v m1).2.1, nkm, hsubO1 v m1]
    · by_cases m2 : M₂ v
      · have nkm : ¬ K_mid v := fun h => h.2.2.2 m2
        simp [onSet, O, m1, m2, (sub2 v m2).2.1, nkm, hsubO2 v m2]
      · by_cases rv : R' v
        · have nkm : ¬ K_mid v := fun h => h.2.1 rv
          simp [onSet, O, m1, m2, rv, nkm, hsubOR v rv]
        · by_cases km : K_mid v
          · simp [onSet, O, m1, m2, rv, km, km.1.last]
          · simp [onSet, m1, m2, rv, km]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have ha1M : M₁ a₁ := sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)
  have hb1M : M₁ b₁ := sP1 b₁ (by rw [hP₁ b₁]; simp [single])
  have ha2M : M₂ a₂ := sP2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2M : M₂ b₂ := sP2 b₂ (by rw [hP₂ b₂]; simp [single])
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hM1_hit : ∃ z, Join G M₁ D.h₁ z ∧ G.adj z D.h₃ :=
    reach_unique_shell hKout_conn (fun v mv => ⟨(sub1 v mv).1, (sub1 v mv).2.1⟩) hh1 ⟨jh₃, Gcut.nc⟩ (fun h => (sub1 _ h).2.2 rfl)
      fun a b ma ab kb nmb => by
        rcases ex1 a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D.O_ne_r_w kb.1.last).2.1
  have hM2_hit : ∃ z, Join G M₂ D.h₂ z ∧ G.adj z q₂ :=
    reach_unique_shell hKout_conn (fun v mv => ⟨(sub2 v mv).1, (sub2 v mv).2.1⟩) hh2 ⟨hq2.1, hq2.2.1⟩ hq2.2.2.2
      fun a b ma ab kb nmb => by
        rcases ex2 a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D.O_ne_r_w kb.1.last).2.2.1
  have w_R_M2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet K_mid ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) := by
    obtain ⟨z₂, jz₂, z2q⟩ := hM2_hit
    have j32 : Join G (fun v => K_mid v ∨ M₂ v) D.h₃ D.h₂ :=
      (((connMid D.h₃ q₂ h3Mid q2Mid).mono fun _ h => .inl h).tail (G.symm z2q) (.inr jz₂.last)).trans (jz₂.symm.mono fun _ h => .inr h)
    exact ((hR_to_h3.left (onSet (fun v => K_mid v ∨ M₂ v) ⊞ D.P₂)).trans
      ((LeafFiveProof.full_win_with_extra D.f₂ j32).more fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by
        have hon : onSet (fun v => K_mid v ∨ M₂ v) v ≤ onSet K_mid v + onSet M₂ v := by
          by_cases a : K_mid v <;> by_cases b : M₂ v <;> simp [onSet, a, b]
        simp only [addBoard]; omega
  have w_R_M1 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet K_mid ⊞ onSet M₁ ⊞ D.P₁)) (single r 1) := by
    obtain ⟨z₁, jz₁, z1h3⟩ := hM1_hit
    have j31 : Join G (fun v => K_mid v ∨ M₁ v) D.h₃ D.h₁ :=
      ((Join.refl (.inl h3Mid)).tail (G.symm z1h3) (.inr jz₁.last)).trans (jz₁.symm.mono fun _ h => .inr h)
    exact ((hR_to_h3.left (onSet (fun v => K_mid v ∨ M₁ v) ⊞ D.P₁)).trans
      ((LeafFiveProof.full_win_with_extra D.f₁ j31).more fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by
        have hon : onSet (fun v => K_mid v ∨ M₁ v) v ≤ onSet K_mid v + onSet M₁ v := by
          by_cases a : K_mid v <;> by_cases b : M₁ v <;> simp [onSet, a, b]
        simp only [addBoard]; omega
  by_cases w1_alone : Delivers G (onSet M₁ ⊞ D.P₁) D.w₁ 2
  · exact D.deliver_of_can ((Can.deliver.2 w1_alone).trans (Can.move D.f₁.door.1)) w_R_M2 fun v => by
      have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases w2_alone : Delivers G (onSet M₂ ⊞ D.P₂) D.w₂ 2
  · exact D.deliver_of_can ((Can.deliver.2 w2_alone).trans (Can.move D.f₂.door.1)) w_R_M1 fun v => by
      have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  have hM1_q1 : Can G (onSet M₁ ⊞ D.P₁) (single D.h₃ 2) :=
    (D.cut_M1_to_q_or_w1 D.f₁ hsubO1 sP1 (fun h => (sub1 _ h).2.2 rfl) (D.O_ne_r_w D.O_h₃).1 (D.O_ne_r_w D.O_h₃).2.1 wr.1 ex1).resolve_left
      fun h => w1_alone (Can.deliver.1 h)
  have hM2_q2 : Can G (onSet M₂ ⊞ D.P₂) (single q₂ 2) :=
    (D.cut_M1_to_q_or_w1 D.f₂ hsubO2 sP2 hq2.2.2.2 (D.O_ne_r_w hq2.1.last).1 (D.O_ne_r_w hq2.1.last).2.2.1 wr.2.1 ex2).resolve_left
      fun h => w2_alone (Can.deliver.1 h)
  have hM1_half : Can G (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2) (single D.h₃ 1) :=
    (D.cut_M1_half_to_q D.f₁ (fun v => by rw [hP₁ v]; exact Nat.le_refl _) ha₁ hb₁ hh1 ha1M (fun h => (sub1 _ h).2.2 rfl)
      (D.O_ne_r_w D.O_h₃).2.1 hsubO1 ex1).resolve_left fun h => w1_alone (Can.deliver.1 h)
  have hM2_half : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) (single q₂ 1) :=
    (D.cut_M1_half_to_q D.f₂ (fun v => by rw [hP₂ v]; exact Nat.le_refl _) ha₂ hb₂ hh2 ha2M hq2.2.2.2
      (D.O_ne_r_w hq2.1.last).2.2.1 hsubO2 ex2).resolve_left fun h => w2_alone (Can.deliver.1 h)
  let rS : {v // D.S v} := ⟨r, D.S_r⟩
  let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
  let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
  let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
  let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
  let h3S : {v // D.S v} := ⟨D.h₃, .inl jh₃⟩
  let a1S : {v // D.S v} := ⟨a₁, .inl (sub1 a₁ ha1M).1⟩
  let a2S : {v // D.S v} := ⟨a₂, .inl (sub2 a₂ ha2M).1⟩
  let x3S : {v // D.S v} := ⟨D.x₃, .inl (Gcut.sub D.x₃ Gcut.x3)⟩
  let x4S : {v // D.S v} := ⟨D.x₄, .inl (Gcut.sub D.x₄ Gcut.x4)⟩
  have dne : ∀ {x y : {v // D.S v}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
  have mk_w1_from_add1 : Delivers G (onSet M₁ ⊞ single a₁ 2 ⊞ single D.h₃ 2) D.w₁ 2 →
      Can G (onSet M₁ ⊞ D.P₁ ⊞ single D.h₃ 1) (single r 1) := fun add1 => by
    obtain ⟨S₁, S₂, hS1, hS2, disjS, sS1, sS2⟩ := weak_pair_add_two D.conn D.f₁
      (fun v => by rw [hP₁ v]; exact Nat.le_refl _) ha₁ hb₁ hh1 ha1M hb1M (fun h => (sub1 _ h).2.2 rfl) (D.O_ne_r_w D.O_h₃).2.1
      (fun v mv => ⟨(D.O_ne_r_w (hsubO1 v mv)).1, (D.O_ne_r_w (hsubO1 v mv)).2.1⟩) ex1 w1_alone add1
    have p1 : Can G (onSet S₁ ⊞ single a₁ 2 ⊞ single D.h₃ 1 ⊞ onSet S₂) (single D.w₁ 1) :=
      ((((sS1.left (single D.h₃ 1)).less (U := single D.h₃ 2) fun v => by by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).left (onSet S₂)).trans
        (sS2.more fun v => by simp only [addBoard]; omega))
    have p2 : Can G (single b₁ 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door hb₁ D.f₁.hw
    refine (LeafFiveProof.can_join_door D.f₁.door.1 p1 p2).more fun v => ?_
    have hp := hP₁ v
    have hon : onSet S₁ v + onSet S₂ v + single D.h₁ 1 v ≤ onSet M₁ v := by
      by_cases e : v = D.h₁
      · subst v
        have n1 : ¬ S₁ D.h₁ := fun h => (hS1 _ h).2 rfl
        have n2 : ¬ S₂ D.h₁ := fun h => (hS2 _ h).2 rfl
        simp [onSet, single, n1, n2, hh1]
      · by_cases s1 : S₁ v; · simp [onSet, single, e, s1, disjS v s1, (hS1 v s1).1]
        by_cases s2 : S₂ v; · simp [onSet, single, e, s1, s2, (hS2 v s2).1]
        simp [onSet, single, e, s1, s2]
    simp only [addBoard]; omega
  have mk_w2_from_add2 : Delivers G (onSet M₂ ⊞ single a₂ 2 ⊞ single q₂ 2) D.w₂ 2 →
      Can G (onSet M₂ ⊞ D.P₂ ⊞ single q₂ 1) (single r 1) := fun add2 => by
    obtain ⟨S₁, S₂, hS1, hS2, disjS, sS1, sS2⟩ := weak_pair_add_two D.conn D.f₂
      (fun v => by rw [hP₂ v]; exact Nat.le_refl _) ha₂ hb₂ hh2 ha2M hb2M hq2.2.2.2 (D.O_ne_r_w hq2.1.last).2.2.1
      (fun v mv => ⟨(D.O_ne_r_w (hsubO2 v mv)).1, (D.O_ne_r_w (hsubO2 v mv)).2.2.1⟩) ex2 w2_alone add2
    have p1 : Can G (onSet S₁ ⊞ single a₂ 2 ⊞ single q₂ 1 ⊞ onSet S₂) (single D.w₂ 1) :=
      ((((sS1.left (single q₂ 1)).less (U := single q₂ 2) fun v => by by_cases e : v = q₂ <;> simp [addBoard, single, e]).left (onSet S₂)).trans
        (sS2.more fun v => by simp only [addBoard]; omega))
    have p2 : Can G (single b₂ 2 ⊞ single D.h₂ 1) (single D.w₂ 1) := LeafFiveProof.can_half_door hb₂ D.f₂.hw
    refine (LeafFiveProof.can_join_door D.f₂.door.1 p1 p2).more fun v => ?_
    have hp := hP₂ v
    have hon : onSet S₁ v + onSet S₂ v + single D.h₂ 1 v ≤ onSet M₂ v := by
      by_cases e : v = D.h₂
      · subst v
        have n1 : ¬ S₁ D.h₂ := fun h => (hS1 _ h).2 rfl
        have n2 : ¬ S₂ D.h₂ := fun h => (hS2 _ h).2 rfl
        simp [onSet, single, n1, n2, hh2]
      · by_cases s1 : S₁ v; · simp [onSet, single, e, s1, disjS v s1, (hS1 v s1).1]
        by_cases s2 : S₂ v; · simp [onSet, single, e, s1, s2, (hS2 v s2).1]
        simp [onSet, single, e, s1, s2]
    simp only [addBoard]; omega
  have hM1_R_win : Can G (onSet M₁ ⊞ D.P₁ ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
    ((hM1_q1.add hR_to_h3).less fun v => by by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans
      (D.can_hub4_r D.h₃w₃ D.door₃.1)
  by_cases mr : ∃ u, K_mid u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := mr
    have nrM : ¬ K_mid r := fun h => (D.O_ne_r_w h.1.last).1 rfl
    have w1 : Can G (onSet K_mid ⊞ (onSet M₂ ⊞ D.P₂)) (single r 1) :=
      ((hM2_q2.left (onSet K_mid)).trans
        ((D.send_one_from_comp (connMid q₂ u q2Mid hu) ur nrM).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
          simp only [addBoard]; omega
    exact D.deliver_of_can w1 hM1_R_win fun v => by
      have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases mw2 : ∃ u, K_mid u ∧ G.adj u D.w₂
  · obtain ⟨u, hu, uw2⟩ := mw2
    have nw2M : ¬ K_mid D.w₂ := fun h => (D.O_ne_r_w h.1.last).2.2.1 rfl
    have s1 : Can G (onSet K_mid ⊞ (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2)) (single D.w₂ 1) :=
      ((hM2_half.left (onSet K_mid)).trans
        ((D.send_one_from_extra (connMid q₂ u q2Mid hu) uw2 nw2M).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
          simp only [addBoard]; omega
    have w1 : Can G (onSet K_mid ⊞ (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 s1 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
    refine D.deliver_of_can w1 hM1_R_win fun v => ?_
    have hc := D.cover v; have hcv := hcov_all v; have hp := hP₂ v
    have hon : onSet (fun v => M₂ v ∧ v ≠ D.h₂) v + single D.h₂ 1 v ≤ onSet M₂ v := by
      by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2]
      by_cases m : M₂ v <;> simp [onSet, single, e, m]
    unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases mw4 : ∃ u, K_mid u ∧ G.adj u D.w₄
  · obtain ⟨u, hu, uw4⟩ := mw4
    have nw4M : ¬ K_mid D.w₄ := fun h => (D.O_ne_r_w h.1.last).2.2.2.2 rfl
    have uh3 : u ≠ D.h₃ := fun e => D.h₃_nw D.w₄ (.inr (.inr rfl)) (e ▸ uw4)
    by_cases j2u : Join G (fun v => K_mid v ∧ v ≠ D.h₃) q₂ u
    · have s1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet M₂ ⊞ D.P₂)) (single D.w₄ 1) :=
        ((hM2_q2.left (onSet (fun v => K_mid v ∧ v ≠ D.h₃))).more fun v => by simp only [addBoard]; omega).trans
          ((D.send_one_from_comp j2u uw4 (fun h => nw4M h.1)).more fun v => by simp only [addBoard]; omega)
      have w1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet M₂ ⊞ D.P₂) ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 s1 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      have w2 : Can G (onSet M₁ ⊞ D.P₁ ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single r 1) :=
        ((hM1_q1.add (D.pair_to_hub_extra D.x₃h₃)).less fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v
      have hon1 : onSet (fun v => K_mid v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      have hon2 : single D.h₄ 1 v ≤ onSet R' v := by
        by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
        simp [single, e]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    · let C_u : V → Prop := Join G (fun v => K_mid v ∧ v ≠ D.h₃) u
      let C_2 : V → Prop := Join G (fun v => K_mid v ∧ v ≠ D.h₃) q₂
      have disj_u2 : ∀ v, C_u v → ¬ C_2 v := fun v a b => j2u (b.trans a.symm)
      obtain ⟨p_u, jp_u, pu_h3⟩ := (connMid D.h₃ u h3Mid hu).symm.hit_first uh3
      obtain ⟨p_2, jp_2, p2_h3⟩ := (connMid D.h₃ q₂ h3Mid q2Mid).symm.hit_first h23
      have s1' : Can G (onSet C_u ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1)) (single D.w₄ 1) :=
        ((((D.pair_to_hub_extra D.x₃h₃).trans (Can.move (G.symm pu_h3))).left (onSet C_u)).trans
          ((D.send_one_from_extra (Join.in_comp jp_u.symm jp_u) uw4 (fun h => nw4M h.last.1)).more fun v => by
            simp only [addBoard, C_u, K_mid]; omega)).more fun v => by simp only [addBoard]; omega
      have w1' : Can G (onSet C_u ⊞ (single D.x₃ 2 ⊞ single D.h₃ 1) ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 s1' (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      obtain ⟨z₂, jz₂, z2q2⟩ := hM2_hit
      have j_p2_h2 : Join G (fun v => C_2 v ∨ M₂ v) p_2 D.h₂ :=
        (((Join.in_comp jp_2.symm jp_2).mono fun _ h => .inl h).tail (G.symm z2q2) (.inr jz₂.last)).trans
          (jz₂.symm.mono fun _ h => .inr h)
      have w2' : Can G (onSet M₁ ⊞ D.P₁ ⊞ (onSet C_2 ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) :=
        (((hM1_q1.trans (Can.move (G.symm p2_h3))).left (onSet (fun v => C_2 v ∨ M₂ v) ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ j_p2_h2).more fun v => by simp only [addBoard]; omega)).more fun v => by
            have hon : onSet (fun v => C_2 v ∨ M₂ v) v ≤ onSet C_2 v + onSet M₂ v := by
              by_cases a : C_2 v <;> by_cases b : M₂ v <;> simp [onSet, a, b]
            simp only [addBoard]; omega
      refine D.deliver_of_can w1' w2' fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v
      have hon1 : onSet C_u v + onSet C_2 v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃
        · subst v
          have n1 : ¬ C_u D.h₃ := fun h => h.last.2 rfl
          have n2 : ¬ C_2 D.h₃ := fun h => h.last.2 rfl
          simp [onSet, single, n1, n2, h3Mid]
        · by_cases a : C_u v; · simp [onSet, single, e, a, disj_u2 v a, a.last.1]
          by_cases b : C_2 v; · simp [onSet, single, e, a, b, b.last.1]
          simp [onSet, single, e, a, b]
      have hon2 : single D.h₄ 1 v ≤ onSet R' v := by
        by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
        simp [single, e]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases mw1 : ∃ u, K_mid u ∧ G.adj u D.w₁
  · obtain ⟨u, hu, uw1⟩ := mw1
    have nw1M : ¬ K_mid D.w₁ := fun h => (D.O_ne_r_w h.1.last).2.1 rfl
    have uh3 : u ≠ D.h₃ := fun e => D.h₃_nw D.w₁ (.inl rfl) (e ▸ uw1)
    by_cases j2u : Join G (fun v => K_mid v ∧ v ≠ D.h₃) q₂ u
    · have s1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet M₂ ⊞ D.P₂)) (single D.w₁ 1) :=
        ((hM2_q2.left (onSet (fun v => K_mid v ∧ v ≠ D.h₃))).more fun v => by simp only [addBoard]; omega).trans
          ((D.send_one_from_comp j2u uw1 (fun h => nw1M h.1)).more fun v => by simp only [addBoard]; omega)
      have w1 : Can G (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ (onSet M₂ ⊞ D.P₂) ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
      have w2 : Can G (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2 ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        (((hM1_half.left (single D.h₃ 1)).add hR_to_h3).less fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v; have hp := hP₁ v
      have hon1 : onSet (fun v => K_mid v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      have hon2 : single D.h₁ 1 v + onSet (fun v => M₁ v ∧ v ≠ D.h₁) v ≤ onSet M₁ v := by
        by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1]
        by_cases m : M₁ v <;> simp [onSet, single, e, m]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    · let C_u : V → Prop := Join G (fun v => K_mid v ∧ v ≠ D.h₃) u
      let C_2 : V → Prop := Join G (fun v => K_mid v ∧ v ≠ D.h₃) q₂
      have disj_u2 : ∀ v, C_u v → ¬ C_2 v := fun v a b => j2u (b.trans a.symm)
      obtain ⟨p_u, jp_u, pu_h3⟩ := (connMid D.h₃ u h3Mid hu).symm.hit_first uh3
      obtain ⟨p_2, jp_2, p2_h3⟩ := (connMid D.h₃ q₂ h3Mid q2Mid).symm.hit_first h23
      have s1 : Can G (onSet C_u ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.w₁ 1) :=
        (((hR_to_h3.trans (Can.move (G.symm pu_h3))).left (onSet C_u)).trans
          ((D.send_one_from_extra (Join.in_comp jp_u.symm jp_u) uw1 (fun h => nw1M h.last.1)).more fun v => by
            simp only [addBoard, C_u, K_mid]; omega)).more fun v => by simp only [addBoard]; omega
      have w1 : Can G (onSet C_u ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
      obtain ⟨z₂, jz₂, z2q2⟩ := hM2_hit
      have j_p2_h2 : Join G (fun v => C_2 v ∨ M₂ v) p_2 D.h₂ :=
        (((Join.in_comp jp_2.symm jp_2).mono fun _ h => .inl h).tail (G.symm z2q2) (.inr jz₂.last)).trans
          (jz₂.symm.mono fun _ h => .inr h)
      have w2 : Can G (onSet (fun v => M₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2 ⊞ single D.h₃ 1 ⊞ (onSet C_2 ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) :=
        ((((hM1_half.left (single D.h₃ 1)).less fun v => by by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans
          (Can.move (G.symm p2_h3))).left (onSet (fun v => C_2 v ∨ M₂ v) ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ j_p2_h2).more fun v => by simp only [addBoard]; omega) |>.more fun v => by
            have hon : onSet (fun v => C_2 v ∨ M₂ v) v ≤ onSet C_2 v + onSet M₂ v := by
              by_cases a : C_2 v <;> by_cases b : M₂ v <;> simp [onSet, a, b]
            simp only [addBoard]; omega
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov_all v; have hp := hP₁ v
      have hon1 : onSet C_u v + onSet C_2 v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃
        · subst v
          have n1 : ¬ C_u D.h₃ := fun h => h.last.2 rfl
          have n2 : ¬ C_2 D.h₃ := fun h => h.last.2 rfl
          simp [onSet, single, n1, n2, h3Mid]
        · by_cases a : C_u v; · simp [onSet, single, e, a, disj_u2 v a, a.last.1]
          by_cases b : C_2 v; · simp [onSet, single, e, a, b, b.last.1]
          simp [onSet, single, e, a, b]
      have hon2 : single D.h₁ 1 v + onSet (fun v => M₁ v ∧ v ≠ D.h₁) v ≤ onSet M₁ v := by
        by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1]
        by_cases m : M₁ v <;> simp [onSet, single, e, m]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases add1 : Delivers G (onSet M₁ ⊞ single a₁ 2 ⊞ single D.h₃ 2) D.w₁ 2
  · have w1 := mk_w1_from_add1 add1
    obtain ⟨p_2, jp_2, p2_h3⟩ := (connMid D.h₃ q₂ h3Mid q2Mid).symm.hit_first h23
    obtain ⟨z₂, jz₂, z2q2⟩ := hM2_hit
    have j_p2_h2 : Join G (fun v => (K_mid v ∧ v ≠ D.h₃) ∨ M₂ v) p_2 D.h₂ :=
      ((jp_2.symm.mono fun _ h => .inl h).tail (G.symm z2q2) (.inr jz₂.last)).trans (jz₂.symm.mono fun _ h => .inr h)
    have w2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_mid v ∧ v ≠ D.h₃) ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) :=
      ((hR_to_h3.trans (Can.move (G.symm p2_h3))).left (onSet (fun v => (K_mid v ∧ v ≠ D.h₃) ∨ M₂ v) ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ j_p2_h2).more fun v => by simp only [addBoard]; omega) |>.more fun v => by
          have hon : onSet (fun v => (K_mid v ∧ v ≠ D.h₃) ∨ M₂ v) v ≤ onSet (fun v => K_mid v ∧ v ≠ D.h₃) v + onSet M₂ v := by
            by_cases a : K_mid v ∧ v ≠ D.h₃ <;> by_cases b : M₂ v <;> simp [onSet, a, b]
          simp only [addBoard]; omega
    refine D.deliver_of_can w1 w2 fun v => ?_
    have hc := D.cover v; have hcv := hcov_all v
    have hon : single D.h₃ 1 v + onSet (fun v => K_mid v ∧ v ≠ D.h₃) v ≤ onSet K_mid v := by
      by_cases e : v = D.h₃; · subst v; simp [onSet, single, h3Mid]
      by_cases k : K_mid v <;> simp [onSet, single, e, k]
    unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases add2 : Delivers G (onSet M₂ ⊞ single a₂ 2 ⊞ single q₂ 2) D.w₂ 2
  · have w1 := mk_w2_from_add2 add2
    exact D.deliver_of_can w1 hM1_R_win fun v => by
      have hc := D.cover v; have hcv := hcov_all v
      have hq : single q₂ 1 v ≤ onSet K_mid v := by
        by_cases e : v = q₂; · subst v; simp [onSet, single, q2Mid]
        simp [single, e]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
  exfalso
  let q2S : {v // D.S v} := ⟨q₂, .inl hq2.1⟩
  let P3H : Board {v // D.S v} := single x3S 2 ⊞ single x4S 2
  have hP3H_four : mass D.subGraph P3H = 4 := by
    show mass D.subGraph (single x3S 2 ⊞ single x4S 2) = 4
    simp only [mass_add, mass_single]
  refine two_cut_trio_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
    (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := h3S) (y₂ := q2S) (a₁ := a1S) (a₂ := a2S)
    (U₁ := fun x => M₁ x.1) (U₂ := fun x => M₂ x.1) (U₃ := fun x => R' x.1) (P₃ := P3H)
    (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
    (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne (Ne.symm h23))
    (fun x hx => have h := D.O_ne_r_w (hsubO1 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (hsubO2 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (hsubOR x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (have h := D.O_ne_r_w D.O_h₃; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2,
      fun m => (sub1 _ m).2.2 rfl, fun m => (sub2 _ m).2.2 rfl, Gcut.nc⟩)
    (have h := D.O_ne_r_w hq2.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hq2.2.2.1, hq2.2.2.2, hq2.2.1⟩)
    (fun x => disj12 x.1) (fun x m1 rv => (sub1 x.1 m1).2.1 rv) (fun x m2 rv => (sub2 x.1 m2).2.1 rv)
    ha1M ha2M
    (fun x hx => by
      by_cases e1 : x = x3S; · exact e1 ▸ Gcut.x3
      by_cases e2 : x = x4S; · exact e2 ▸ Gcut.x4
      simp [P3H, addBoard, single, e1, e2] at hx)
    hP3H_four (fun x => by simp only [P3H, addBoard, single]; split <;> split <;> omega)
    (fun u v hu uv => by rcases ex1 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
    (fun u v hu uv => by rcases ex2 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
    (fun u v hu uv => by
      have huv : G.adj u.1 v.1 := uv
      rcases Gcut.ex_all D u.1 v.1 hu huv with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (Subtype.ext h))
      · exact absurd (h ▸ huv) (hR_nw3 u.1 hu)
      · exact .inr (.inr (Subtype.ext h)))
    (fun u v unr unw1 unw2 unw3 unw4 nu1 nu2 nru uv => by
      have huv : G.adj u.1 v.1 := uv
      have ku : D.K u.1 := D.sub_eq_K unr unw1 unw2 unw3 unw4
      have kmu : K_mid u.1 := ⟨ku, nru, nu1, nu2⟩
      by_cases ov : D.O v.1
      · have h := D.O_ne_r_w ov; exact .inl ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩
      · have cz : C v.1 = 0 := (D.not_O_iff_zero v.1).1 ov
        rcases D.only_zero v.1 cz with e | e | e | e | e
        · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mr
        · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw1
        · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw2
        · exact .inr (Subtype.ext e)
        · rw [e] at huv; exact absurd ⟨u.1, kmu, huv⟩ mw4)
    (fun hd => add1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a1S, h3S]; omega) hd))
    (fun hd => add2 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a2S, q2S]; omega) hd))
    (fun hd => hno4 (D.subGraph_delivers (fun x => by simp only [P3H, addBoard, onSet, D.single_sub_eq, x3S, x4S, h3S]; omega) hd))

/-- Unified closure of ALL cut configurations `(M₁, q₁), (M₂, q₂)` for `c = h₃`! -/
theorem trio_h3_dispatch (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R' M₁ M₂ : V → Prop} {q₁ q₂ : V}
    (Gcut : D.GoodCut6A R' D.h₃) (hh4R : R' D.h₄)
    (hR_to_h3 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.h₃ 2))
    (hno4 : ¬ Delivers G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.h₃ 1) D.w₄ 2)
    (hR_nw3 : ∀ u, R' u → ¬ G.adj u D.w₃)
    (hRcore_nw4 : ∀ u, (R' u ∧ (u = D.h₄ ∨ Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₃ u ∨
      Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₄ u)) → u ≠ D.h₄ → ¬ G.adj u D.w₄)
    (sub1 : ∀ v, M₁ v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃)
    (sub2 : ∀ v, M₂ v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃)
    (disj12 : ∀ v, M₁ v → ¬ M₂ v)
    (hh1 : M₁ D.h₁) (hh2 : M₂ D.h₂)
    (sP1 : ∀ v, 1 ≤ D.P₁ v → M₁ v) (sP2 : ∀ v, 1 ≤ D.P₂ v → M₂ v)
    (hq1 : D.K q₁ ∧ ¬ R' q₁ ∧ ¬ M₁ q₁ ∧ ¬ M₂ q₁)
    (hq2 : D.K q₂ ∧ ¬ R' q₂ ∧ ¬ M₁ q₂ ∧ ¬ M₂ q₂)
    (ex1 : ∀ u v, M₁ u → G.adj u v → M₁ v ∨ v = q₁ ∨ v = D.w₁)
    (ex2 : ∀ u v, M₂ u → G.adj u v → M₂ v ∨ v = q₂ ∨ v = D.w₂)
    (connMid : ∀ a b, (D.K a ∧ ¬ R' a ∧ ¬ M₁ a ∧ ¬ M₂ a) → (D.K b ∧ ¬ R' b ∧ ¬ M₁ b ∧ ¬ M₂ b) →
      Join G (fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v) a b) : Delivers G C r 2 := by
  classical
  by_cases h12 : q₁ = q₂
  · subst h12
    exact D.trio_h3_eq_cuts j12 jh₃ jh₄ Gcut hh4R hR_to_h3 hno4 hR_nw3 sub1 sub2 disj12 hh1 hh2 sP1 sP2 hq1 ex1 ex2 connMid
  by_cases h13 : q₁ = D.h₃
  · subst h13
    exact D.trio_h3_one_h3 j12 jh₃ jh₄ Gcut hh4R hR_to_h3 hno4 hR_nw3 sub1 sub2 disj12 hh1 hh2 sP1 sP2 hq2 (Ne.symm h12) ex1 ex2 connMid
  by_cases h23 : q₂ = D.h₃
  · subst h23
    have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
    have Gcut' : D.swap12.GoodCut6A R' D.h₃ :=
      ⟨fun v rv => (hKeq v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq D.h₃).2 jh₃, Gcut.nc,
       fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
    exact D.swap12.trio_h3_one_h3 ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄)
      Gcut' hh4R hR_to_h3 hno4 hR_nw3
      (fun v mv => ⟨(hKeq v).2 (sub2 v mv).1, (sub2 v mv).2⟩)
      (fun v mv => ⟨(hKeq v).2 (sub1 v mv).1, (sub1 v mv).2⟩)
      (fun v m2 m1 => disj12 v m1 m2) hh2 hh1 sP2 sP1
      ⟨(hKeq q₁).2 hq1.1, hq1.2.1, hq1.2.2.2, hq1.2.2.1⟩ h12 ex2 ex1
      (fun a b ha hb => (connMid a b ⟨(hKeq a).1 ha.1, ha.2.1, ha.2.2.2, ha.2.2.1⟩
        ⟨(hKeq b).1 hb.1, hb.2.1, hb.2.2.2, hb.2.2.1⟩).mono fun _ h => ⟨(hKeq _).2 h.1, h.2.1, h.2.2.2, h.2.2.1⟩)
  -- **CASE 5: `q₁, q₂, h₃` ALL DISTINCT (`c_eq_h3_three_cuts_contradiction` on `D.subGraph`!)**
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R' v
  let K_mid : V → Prop := fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v
  have h3Mid : K_mid D.h₃ := ⟨jh₃, Gcut.nc, fun h => (sub1 _ h).2.2 rfl, fun h => (sub2 _ h).2.2 rfl⟩
  have q1Mid : K_mid q₁ := hq1
  have q2Mid : K_mid q₂ := hq2
  have wr := D.w_ne_r
  have hsubO1 : ∀ v, M₁ v → D.O v := fun v mv => (sub1 v mv).1.last
  have hsubO2 : ∀ v, M₂ v → D.O v := fun v mv => (sub2 v mv).1.last
  have hsubOR : ∀ v, R' v → D.O v := fun v rv => (Gcut.sub v rv).last
  have hcov_all : ∀ v, onSet M₁ v + onSet M₂ v + onSet R' v + onSet K_mid v ≤ onSet D.O v := fun v => by
    by_cases m1 : M₁ v
    · have nkm : ¬ K_mid v := fun h => h.2.2.1 m1
      simp [onSet, O, m1, disj12 v m1, (sub1 v m1).2.1, nkm, hsubO1 v m1]
    · by_cases m2 : M₂ v
      · have nkm : ¬ K_mid v := fun h => h.2.2.2 m2
        simp [onSet, O, m1, m2, (sub2 v m2).2.1, nkm, hsubO2 v m2]
      · by_cases rv : R' v
        · have nkm : ¬ K_mid v := fun h => h.2.1 rv
          simp [onSet, O, m1, m2, rv, nkm, hsubOR v rv]
        · by_cases km : K_mid v
          · simp [onSet, O, m1, m2, rv, km, km.1.last]
          · simp [onSet, m1, m2, rv, km]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have ha1M : M₁ a₁ := sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)
  have ha2M : M₂ a₂ := sP2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have w_R_M2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet K_mid ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) := by
    have hKM2 : Join G (fun v => K_out v ∧ ¬ M₁ v) D.h₃ D.h₂ :=
      comp_compl_of_shell_one hKout_conn (y := q₁) (fun x y hx xy ky n1y => by
        rcases ex1 x y hx xy with m1 | rfl | rfl; exact absurd m1 n1y; rfl; exact absurd rfl (D.O_ne_r_w ky.1.last).2.1)
        ⟨jh₃, Gcut.nc⟩ (fun h => (sub1 _ h).2.2 rfl) ⟨j12, Gcut.nh2⟩ (fun h => disj12 D.h₂ h hh2)
    have hK_M2_conn : Join G (fun v => K_mid v ∨ M₂ v) D.h₃ D.h₂ :=
      hKM2.mono fun v ⟨kv, nm1⟩ => by by_cases m2 : M₂ v; exact .inr m2; exact .inl ⟨kv.1, kv.2, nm1, m2⟩
    refine ((hR_to_h3.left (onSet (fun v => K_mid v ∨ M₂ v) ⊞ D.P₂)).trans
      ((LeafFiveProof.full_win_with_extra D.f₂ hK_M2_conn).more fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => ?_
    have hon : onSet (fun v => K_mid v ∨ M₂ v) v ≤ onSet K_mid v + onSet M₂ v := by
      by_cases a : K_mid v <;> by_cases b : M₂ v <;> simp [onSet, a, b]
    simp only [addBoard]; omega
  have w_R_M1 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet K_mid ⊞ onSet M₁ ⊞ D.P₁)) (single r 1) := by
    have hKM1 : Join G (fun v => K_out v ∧ ¬ M₂ v) D.h₃ D.h₁ :=
      comp_compl_of_shell_one hKout_conn (y := q₂) (fun x y hx xy ky n2y => by
        rcases ex2 x y hx xy with m2 | rfl | rfl; exact absurd m2 n2y; rfl; exact absurd rfl (D.O_ne_r_w ky.1.last).2.2.1)
        ⟨jh₃, Gcut.nc⟩ (fun h => (sub2 _ h).2.2 rfl) ⟨D.K_h₁, Gcut.nh1⟩ (fun h => disj12 D.h₁ hh1 h)
    have hK_M1_conn : Join G (fun v => K_mid v ∨ M₁ v) D.h₃ D.h₁ :=
      hKM1.mono fun v ⟨kv, nm2⟩ => by by_cases m1 : M₁ v; exact .inr m1; exact .inl ⟨kv.1, kv.2, m1, nm2⟩
    refine ((hR_to_h3.left (onSet (fun v => K_mid v ∨ M₁ v) ⊞ D.P₁)).trans
      ((LeafFiveProof.full_win_with_extra D.f₁ hK_M1_conn).more fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => ?_
    have hon : onSet (fun v => K_mid v ∨ M₁ v) v ≤ onSet K_mid v + onSet M₁ v := by
      by_cases a : K_mid v <;> by_cases b : M₁ v <;> simp [onSet, a, b]
    simp only [addBoard]; omega
  by_cases w1_alone : Delivers G (onSet M₁ ⊞ D.P₁) D.w₁ 2
  · exact D.deliver_of_can ((Can.deliver.2 w1_alone).trans (Can.move D.f₁.door.1)) w_R_M2 fun v => by
      have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  by_cases w2_alone : Delivers G (onSet M₂ ⊞ D.P₂) D.w₂ 2
  · exact D.deliver_of_can ((Can.deliver.2 w2_alone).trans (Can.move D.f₂.door.1)) w_R_M1 fun v => by
      have hc := D.cover v; have hcv := hcov_all v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  have hM1_q1 : Can G (onSet M₁ ⊞ D.P₁) (single q₁ 2) :=
    (D.cut_M1_to_q_or_w1 D.f₁ hsubO1 sP1 hq1.2.2.1 (D.O_ne_r_w hq1.1.last).1 (D.O_ne_r_w hq1.1.last).2.1 wr.1 ex1).resolve_left
      fun h => w1_alone (Can.deliver.1 h)
  have hM2_q2 : Can G (onSet M₂ ⊞ D.P₂) (single q₂ 2) :=
    (D.cut_M1_to_q_or_w1 D.f₂ hsubO2 sP2 hq2.2.2.2 (D.O_ne_r_w hq2.1.last).1 (D.O_ne_r_w hq2.1.last).2.2.1 wr.2.1 ex2).resolve_left
      fun h => w2_alone (Can.deliver.1 h)
  -- Step 5a: Clear `K_mid ~ r` via `menger_cap (k = 2)` on `K_mid \ {h₃}` (`sup = single q₁ 1 ⊞ single q₂ 1`, `Sink = {h₃ (1), r (1)}`)!
  by_cases mr : ∃ u, K_mid u ∧ G.adj u r
  · let Pq : Board V := single q₁ 2 ⊞ single q₂ 2
    have hPq4 : mass G Pq = 4 := by show mass G (single q₁ 2 ⊞ single q₂ 2) = 4; simp only [mass_add, mass_single]
    have hPq_ev : ∀ v, Pq v % 2 = 0 := fun v => by simp only [Pq, addBoard, single]; split <;> split <;> omega
    have hPq_supp : ∀ v, 1 ≤ Pq v → K_mid v ∧ v ≠ D.h₃ := fun v hv => by
      by_cases e1 : v = q₁; · subst v; exact ⟨q1Mid, h13⟩
      by_cases e2 : v = q₂; · subst v; exact ⟨q2Mid, h23⟩
      simp [Pq, addBoard, single, e1, e2] at hv
    -- Check `K_mid \ {h₃}` connected vs disconnected!
    -- Even simpler: run `menger_cap (k = 2)` directly on `Pass := fun v => K_mid v ∧ v ≠ D.h₃`, `Sink := fun v => v = D.h₃ ∨ v = r`!
    let Pass : V → Prop := fun v => K_mid v ∧ v ≠ D.h₃
    let Sink : V → Prop := fun v => v = D.h₃ ∨ v = r
    let sup : V → Nat := single q₁ 1 ⊞ single q₂ 1
    have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
      rcases hs with rfl | rfl
      · simp [sup, addBoard, single, Ne.symm h13, Ne.symm h23]
      · simp [sup, addBoard, single, (D.O_ne_r_w hq1.1.last).1.symm, (D.O_ne_r_w hq2.1.last).1.symm]
    have hB : ∀ v, ¬ Sink v → (@ite _ (Pass v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤ (onSet Pass ⊞ Pq) v := fun v _ => by
      by_cases pv : Pass v
      · simp only [Pq, sup, addBoard, onSet, if_pos pv, Nat.mul_add, two_mul_single_6a]; omega
      · simp only [Pq, sup, addBoard, onSet, if_neg pv, Nat.mul_add, two_mul_single_6a]; omega
    rcases menger_cap (G := G) sup (fun _ => 1) Pass Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
    · have hcan := can_of_menger_cap (B := onSet Pass ⊞ Pq) adj stop bal hB
      have dh3r : D.h₃ ≠ r := (D.O_ne_r_w D.O_h₃).1
      have hsum : into G m D.h₃ + into G m r = 2 := by
        have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
            total G.verts (fun v => (if v = D.h₃ then into G m D.h₃ else 0) + (if v = r then into G m r else 0)) :=
          total_congr fun v _ => by
            by_cases e1 : v = D.h₃; · subst v; simp [Sink, dh3r]
            by_cases e2 : v = r; · subst v; simp [Sink, e1]
            simp [Sink, e1, e2]
        have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
          (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
        rw [eq2, total_add, total_ite_eq G.nodup (G.complete D.h₃), total_ite_eq G.nodup (G.complete r)] at hit'
        exact hit'
      have c1 : into G m D.h₃ ≤ 1 := cap D.h₃ (.inl rfl)
      have c2 : into G m r ≤ 1 := cap r (.inr rfl)
      have h11 : Can G (onSet Pass ⊞ Pq) (single D.h₃ 1 ⊞ single r 1) := hcan.less fun v => by
        by_cases e1 : v = D.h₃; · subst v; simp [Sink, addBoard, single, dh3r]; omega
        by_cases e2 : v = r; · subst v; simp [Sink, addBoard, single, e1]; omega
        simp [addBoard, single, e1, e2]
      have w_all : Can G (onSet Pass ⊞ (onSet M₁ ⊞ D.P₁ ⊞ (onSet M₂ ⊞ D.P₂)) ⊞
          (single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))) (single r 2) := by
        have st1 : Can G (onSet Pass ⊞ (onSet M₁ ⊞ D.P₁ ⊞ (onSet M₂ ⊞ D.P₂))) (single D.h₃ 1 ⊞ single r 1) :=
          (((hM1_q1.add hM2_q2).left (onSet Pass)).trans
            (h11.more fun v => by simp only [Pq, addBoard]; omega)).more fun v => by simp only [addBoard]; omega
        have st2 : Can G ((single D.h₃ 1 ⊞ single r 1) ⊞ (single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))) (single r 2) :=
          (((((hR_to_h3.left (single D.h₃ 1 ⊞ single D.h₃ 1)).less (U := single D.h₃ 4) fun v => by
            by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)).left (single r 1)).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by simp only [addBoard]; omega
        exact (st1.left _).trans (st2.more fun v => by simp only [addBoard]; omega)
      refine Can.deliver.1 (w_all.more fun v => ?_)
      have hc := D.cover v; have hcv := hcov_all v
      have hon : onSet Pass v + single D.h₃ 1 v ≤ onSet K_mid v := by
        by_cases e : v = D.h₃; · subst v; simp [onSet, single, Pass, h3Mid]
        by_cases k : K_mid v <;> simp [onSet, single, Pass, e, k]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    · -- Cut `S := S₀ ∩ Pass`: `sup_out + Shell(Pass, S) + (S ~ h₃) + (S ~ r) ≤ 1`!
      let S : V → Prop := fun v => S₀ v ∧ Pass v
      have hcut : total G.verts (fun v => if ¬ S v then sup v else 0) +
          sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) +
          (if ∃ a, S a ∧ G.adj a D.h₃ then 1 else 0) +
          (if ∃ a, S a ∧ G.adj a r then 1 else 0) ≤ 1 := by
        have hsup : total G.verts (fun v => if ¬ S v then sup v else 0) =
            total G.verts (fun v => if ¬ S₀ v then sup v else 0) :=
          total_congr fun v _ => by
            by_cases pv : Pass v; · by_cases sv : S₀ v <;> simp [S, sv, pv]
            · have n1 : v ≠ q₁ := fun e => pv (e ▸ ⟨q1Mid, h13⟩)
              have n2 : v ≠ q₂ := fun e => pv (e ▸ ⟨q2Mid, h23⟩)
              simp [sup, addBoard, single, n1, n2]
        have dh3r : D.h₃ ≠ r := (D.O_ne_r_w D.O_h₃).1
        have eq_rhs : sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) +
            (if ∃ a, S a ∧ G.adj a D.h₃ then 1 else 0) + (if ∃ a, S a ∧ G.adj a r then 1 else 0) =
            total G.verts (fun w => (if ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w then 1 else 0) +
              (if w = D.h₃ then (if ∃ a, S a ∧ G.adj a D.h₃ then 1 else 0) else 0) +
              (if w = r then (if ∃ a, S a ∧ G.adj a r then 1 else 0) else 0)) := by
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete D.h₃), total_ite_eq G.nodup (G.complete r)]
          unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w <;> simp [h]
        have le_cut : total G.verts (fun w => (if ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w then 1 else 0) +
              (if w = D.h₃ then (if ∃ a, S a ∧ G.adj a D.h₃ then 1 else 0) else 0) +
              (if w = r then (if ∃ a, S a ∧ G.adj a r then 1 else 0) else 0)) ≤
            total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
              (@ite _ (Sink w) (Classical.propDecidable _) 1 (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
          refine total_le_total fun w _ => ?_
          by_cases wh3 : w = D.h₃
          · subst w; have nrs : ¬ S₀ D.h₃ := fun h => subS D.h₃ h (.inl rfl)
            simp only [Pass, ne_eq, not_true_eq_false, false_and, and_false, dh3r, if_false, ite_true]
            by_cases ex : ∃ a, S a ∧ G.adj a D.h₃
            · obtain ⟨a, ha, ah⟩ := ex
              have ex' : ∃ a, S a ∧ G.adj a D.h₃ := ⟨a, ha, ah⟩
              have h2 : ¬ S₀ D.h₃ ∧ ∃ u, S₀ u ∧ G.adj u D.h₃ := ⟨nrs, a, ha.1, ah⟩
              have hs : Sink D.h₃ := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
            · simp only [if_neg ex]; omega
          · by_cases wr' : w = r
            · subst w; have nrs : ¬ S₀ r := fun h => subS r h (.inr rfl)
              have np : ¬ Pass r := fun h => (D.O_ne_r_w h.1.1.last).1 rfl
              simp only [np, wh3, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ a, S a ∧ G.adj a r
              · obtain ⟨a, ha, ar⟩ := ex
                have ex' : ∃ a, S a ∧ G.adj a r := ⟨a, ha, ar⟩
                have h2 : ¬ S₀ r ∧ ∃ u, S₀ u ∧ G.adj u r := ⟨nrs, a, ha.1, ar⟩
                have hs : Sink r := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
              · simp only [if_neg ex]; omega
            · simp only [wh3, wr', if_false]
              by_cases hw : ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w
              · obtain ⟨nsw, pw, a, ha, aw⟩ := hw
                have hw' : ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w := ⟨nsw, pw, a, ha, aw⟩
                have nrs : ¬ S₀ w := fun h => nsw ⟨h, pw⟩
                have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, a, ha.1, aw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wh3 wr'
                simp only [if_pos hw', if_pos h2, if_neg ns, if_pos pw]; omega
              · simp only [if_neg hw]; omega
        omega
      have hS_ne : ∃ a₀, S a₀ := by
        apply Classical.byContradiction; intro no
        have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ S v then sup v else 0) :=
          total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
        have ms : total G.verts sup = 2 := by show mass G (single q₁ 1 ⊞ single q₂ 1) = 2; simp only [mass_add, mass_single]
        omega
      obtain ⟨a₀, ha₀⟩ := hS_ne
      -- `S` exits `K_mid \ S` (since `h₃ ∈ K_mid \ S` and `K_mid` is connected!)
      have hex1 : 1 ≤ sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) +
          (if ∃ a, S a ∧ G.adj a D.h₃ then 1 else 0) := by
        obtain ⟨a, b, sa, kb, nsb, ab⟩ := exists_shell_of_conn connMid ha₀.2.1 ha₀ h3Mid (fun h => h.2.2 rfl)
        by_cases bh3 : b = D.h₃
        · have e : ∃ a, S a ∧ G.adj a D.h₃ := ⟨a, sa, bh3 ▸ ab⟩; rw [if_pos e]; omega
        · have := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (a := b) ⟨nsb, ⟨kb, bh3⟩, a, sa, ab⟩
          omega
      have hsup0 : total G.verts (fun v => if ¬ S v then sup v else 0) = 0 := by omega
      have hq1S : S q₁ := by
        apply Classical.byContradiction; intro ns
        have hle := le_total_of_mem (f := fun v => if ¬ S v then sup v else 0) (G.complete q₁)
        have hp : 1 ≤ (if ¬ S q₁ then sup q₁ else 0) := by simp [ns, sup, addBoard, single]
        omega
      have hq2S : S q₂ := by
        apply Classical.byContradiction; intro ns
        have hle := le_total_of_mem (f := fun v => if ¬ S v then sup v else 0) (G.complete q₂)
        have hp : 1 ≤ (if ¬ S q₂ then sup q₂ else 0) := by simp [ns, sup, addBoard, single]
        omega
      have hS_nr : ∀ a, S a → ¬ G.adj a r := fun a sa ar => by
        have e : ∃ a, S a ∧ G.adj a r := ⟨a, sa, ar⟩; rw [if_pos e] at hcut; omega
      -- `S` has a SINGLE exit `q'` in `K_mid` (`q' = h₃` if `Shell = 0`, else unique `q' ∈ Pass \ S`)!
      have hex_uniq : ∃ q', K_mid q' ∧ ¬ S q' ∧ ∀ a b, S a → G.adj a b → K_mid b → ¬ S b → b = q' := by
        by_cases hh : ∃ a, S a ∧ G.adj a D.h₃
        · have hsh0 : sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) = 0 := by rw [if_pos hh] at hcut; omega
          refine ⟨D.h₃, h3Mid, fun h => h.2.2 rfl, fun a b sa ab kb nsb => ?_⟩
          apply Classical.byContradiction; intro bh3
          have := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (a := b) ⟨nsb, ⟨kb, bh3⟩, a, sa, ab⟩
          omega
        · have hsh1 : sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) = 1 := by rw [if_neg hh] at hcut hex1; omega
          obtain ⟨q', nsq, pq', a', sa', aq'⟩ := site_of (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (by omega)
          refine ⟨q', pq'.1, nsq, fun a b sa ab kb nsb => ?_⟩
          have bh3 : b ≠ D.h₃ := fun e => hh ⟨a, sa, e ▸ ab⟩
          apply Classical.byContradiction; intro bq
          have d1 := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (a := q') ⟨nsq, pq', a', sa', aq'⟩
          have d2 := sites_drop (G := G) (p := fun w => (¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) ∧ w ≠ q')
            (a := b) ⟨⟨nsb, ⟨kb, bh3⟩, a, sa, ab⟩, bq⟩
          omega
      obtain ⟨q', kq', nSq', hshS⟩ := hex_uniq
      obtain ⟨u, hu, ur⟩ := mr
      have nSu : ¬ S u := fun su => hS_nr u su ur
      have hK_noS : Join G (fun v => K_mid v ∧ ¬ S v) D.h₃ u :=
        comp_compl_of_shell_one connMid hshS h3Mid (fun h => h.2.2 rfl) hu nSu
      have w1 : Can G (onSet (fun v => K_mid v ∧ ¬ S v) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        ((hR_to_h3.left (onSet (fun v => K_mid v ∧ ¬ S v))).trans
          ((D.send_one_from_comp hK_noS ur (fun h => (D.O_ne_r_w h.1.1.last).1 rfl)).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
            simp only [addBoard]; omega
      by_cases j12S : Join G S q₁ q₂
      · -- `M₁ ∪ S ∪ M₂` is connected ⇒ second delivery via `full_win_with_extra D.f₂`!
        have hM2_hit : ∃ z, Join G M₂ D.h₂ z ∧ G.adj z q₂ :=
          reach_unique_shell hKout_conn (fun v mv => ⟨(sub2 v mv).1, (sub2 v mv).2.1⟩) hh2 ⟨hq2.1, hq2.2.1⟩ hq2.2.2.2
            fun a b ma ab kb nmb => by
              rcases ex2 a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D.O_ne_r_w kb.1.last).2.2.1
        obtain ⟨z₂, jz₂, z2q2⟩ := hM2_hit
        have jq1_h2 : Join G (fun v => S v ∨ M₂ v) q₁ D.h₂ :=
          ((j12S.mono fun _ h => .inl h).tail (G.symm z2q2) (.inr jz₂.last)).trans (jz₂.symm.mono fun _ h => .inr h)
        have w2 : Can G (onSet M₁ ⊞ D.P₁ ⊞ (onSet S ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) :=
          ((hM1_q1.left (onSet (fun v => S v ∨ M₂ v) ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ jq1_h2).more fun v => by
              by_cases e : v = q₁ <;> simp [addBoard, single, e] <;> omega)).more fun v => by
              have hon : onSet (fun v => S v ∨ M₂ v) v ≤ onSet S v + onSet M₂ v := by
                by_cases a : S v <;> by_cases b : M₂ v <;> simp [onSet, a, b]
              simp only [addBoard]; omega
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov_all v
        have hon : onSet (fun v => K_mid v ∧ ¬ S v) v + onSet S v ≤ onSet K_mid v := by
          by_cases sv : S v; · simp [onSet, sv, sv.2.1]
          by_cases kv : K_mid v <;> simp [onSet, sv, kv]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
      · -- `S` splits into disjoint `S₁ (q₁)` and `S₂ (q₂)`, BOTH exiting `K_mid` ONLY at `q'`!
        -- `M₁ ∪ S₁` and `M₂ ∪ S₂` share exit `q'`! Check `q' = h₃` or `q' ≠ h₃`!
        let S₁ : V → Prop := Join G S q₁
        let S₂ : V → Prop := Join G S q₂
        have disjS12 : ∀ v, S₁ v → ¬ S₂ v := fun v a b => j12S (a.trans b.symm)
        let M₁' : V → Prop := fun v => M₁ v ∨ S₁ v
        let M₂' : V → Prop := fun v => M₂ v ∨ S₂ v
        have sub1' : ∀ v, M₁' v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃ := fun v h => h.elim (sub1 v) fun j => ⟨j.last.2.1.1, j.last.2.1.2.1, j.last.2.2⟩
        have sub2' : ∀ v, M₂' v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₃ := fun v h => h.elim (sub2 v) fun j => ⟨j.last.2.1.1, j.last.2.1.2.1, j.last.2.2⟩
        have d12' : ∀ v, M₁' v → ¬ M₂' v := fun v a b => by
          rcases a with m1 | s1 <;> rcases b with m2 | s2
          · exact disj12 v m1 m2
          · exact s2.last.2.1.2.2.1 m1
          · exact s1.last.2.1.2.2.2 m2
          · exact disjS12 v s1 s2
        -- And `S₁` touches `q'` (`reach_unique_shell`), `S₂` touches `q'` (`reach_unique_shell`)!
        -- Thus `S₁ ∪ {q'} ∪ S₂` is connected and holds `q₁, q₂`.
        -- Split `S` into components `S₁` (containing `q₁`) and `S₂` (containing `q₂`), and build
        -- `w1_x3` using `onSet (K_mid \ S) ⊞ single x₃ 2` so that `x₄, h₄` remain available for the second delivery.
        have w1_x3 : Can G (onSet (fun v => K_mid v ∧ ¬ S v) ⊞ single D.x₃ 2) (single r 1) :=
          (((Can.move D.x₃h₃).left (onSet (fun v => K_mid v ∧ ¬ S v))).trans
            ((D.send_one_from_extra hK_noS ur (fun h => (D.O_ne_r_w h.1.1.last).1 rfl)).more fun v => by simp only [addBoard, K_mid]; omega)).more fun v => by
              simp only [addBoard]; omega
        by_cases s1w4 : ∃ v, S₁ v ∧ G.adj v D.w₄
        · obtain ⟨v, hv, vw4⟩ := s1w4
          have nw4S : ¬ S₁ D.w₄ := fun h => (D.O_ne_r_w h.last.2.1.1.last).2.2.2.2 rfl
          have sw4 : Can G (onSet S₁ ⊞ (onSet M₁ ⊞ D.P₁)) (single D.w₄ 1) :=
            ((hM1_q1.left (onSet S₁)).trans
              ((D.send_one_from_comp (Join.in_comp hv (.refl hq1S)) vw4 nw4S).more fun v => by simp only [addBoard, S₁]; omega)).more fun v => by
                simp only [addBoard]; omega
          have w2 : Can G (onSet S₁ ⊞ (onSet M₁ ⊞ D.P₁) ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₄.1 sw4 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
          refine D.deliver_of_can w1_x3 w2 fun v => ?_
          have hc := D.cover v; have hcv := hcov_all v
          have hon1 : onSet (fun v => K_mid v ∧ ¬ S v) v + onSet S₁ v ≤ onSet K_mid v := by
            by_cases sv : S₁ v; · simp [onSet, sv, sv.last, sv.last.2.1]
            by_cases kv : K_mid v ∧ ¬ S v; · simp [onSet, sv, kv, kv.1]
            simp [onSet, sv, kv]
          have hon2 : single D.h₄ 1 v ≤ onSet R' v := by
            by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
            simp [single, e]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        by_cases s1w2 : ∃ v, S₁ v ∧ G.adj v D.w₂
        · obtain ⟨v, hv, vw2⟩ := s1w2
          have nw2S : ¬ S₁ D.w₂ := fun h => (D.O_ne_r_w h.last.2.1.1.last).2.2.1 rfl
          have sw2 : Can G (onSet S₁ ⊞ (onSet M₁ ⊞ D.P₁)) (single D.w₂ 1) :=
            ((hM1_q1.left (onSet S₁)).trans
              ((D.send_one_from_comp (Join.in_comp hv (.refl hq1S)) vw2 nw2S).more fun v => by simp only [addBoard, S₁]; omega)).more fun v => by
                simp only [addBoard]; omega
          have w2 : Can G (onSet S₁ ⊞ (onSet M₁ ⊞ D.P₁) ⊞ (D.P₂ ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 sw2
              ((LeafFiveProof.full_neutral D.f₂).less fun x => by
                by_cases e : x = D.w₂; · subst x; simp [addBoard, single, (D.O_ne_r_w D.O_h₂).2.2.1.symm]
                simp [single, e])
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := D.cover v; have hcv := hcov_all v
          have hon1 : onSet (fun v => K_mid v ∧ ¬ S v) v + onSet S₁ v ≤ onSet K_mid v := by
            by_cases sv : S₁ v; · simp [onSet, sv, sv.last, sv.last.2.1]
            by_cases kv : K_mid v ∧ ¬ S v; · simp [onSet, sv, kv, kv.1]
            simp [onSet, sv, kv]
          have hon2 : single D.h₂ 1 v ≤ onSet M₂ v := by
            by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2]
            simp [single, e]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        -- Now `M₁' = M₁ ∪ S₁` misses `r, w₂, w₄` ⇒ `N(M₁') ⊆ {q', w₁, w₃}` (`≤ 3` exits!) ⇒ `L1` gives `w₁/w₃ (2)` OR `q' (2)`!
        let D3 : V → Prop := fun v => v = q' ∨ v = D.w₁ ∨ v = D.w₃
        have nrM1' : ¬ M₁' r := fun h => (D.O_ne_r_w (sub1' r h).1.last).1 rfl
        have dr3 : ¬ D3 r := fun h => h.elim (D.O_ne_r_w kq'.1.last).1.symm (fun h => h.elim wr.1.symm wr.2.2.1.symm)
        have disjD3 : ∀ v, M₁' v → ¬ D3 v := fun v hv hd => by
          have ov := (sub1' v hv).1.last
          rcases hd with rfl | rfl | rfl
          · exact hv.elim (fun m1 => kq'.2.2.1 m1) (fun s1 => nSq' s1.last)
          · exact (D.O_ne_r_w ov).2.1 rfl
          · exact (D.O_ne_r_w ov).2.2.2.1 rfl
        have few3 : sites G D3 ≤ 3 := by
          have h1 := sites_or (G := G) (fun v => v = q') (fun v => v = D.w₁ ∨ v = D.w₃)
          have h2 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₃)
          have := sites_eq_one_6a (G := G) q'; have := sites_eq_one_6a (G := G) D.w₁; have := sites_eq_one_6a (G := G) D.w₃
          dsimp only [D3]; omega
        have exM1' : ∀ a b, M₁' a → G.adj a b → M₁' b ∨ D3 b := fun a b ha ab => by
          rcases ha with m1 | s1
          · rcases ex1 a b m1 ab with mb | rfl | rfl
            · exact .inl (.inl mb)
            · exact .inl (.inr (.refl hq1S))
            · exact .inr (.inr (.inl rfl))
          · by_cases ov : D.O b
            · have kb : D.K b := (sub1' a (.inr s1)).1.tail ab ov
              by_cases rb : R' b
              · exact absurd (Gcut.exitK b a rb (G.symm ab) (sub1' a (.inr s1)).1 (sub1' a (.inr s1)).2.1) (sub1' a (.inr s1)).2.2
              by_cases m1b : M₁ b; · exact .inl (.inl m1b)
              by_cases m2b : M₂ b
              · rcases ex2 b a m2b (G.symm ab) with m2a | aq2 | aw2
                · exact absurd m2a s1.last.2.1.2.2.2
                · exact absurd (aq2 ▸ s1) (disjS12 q₂ · (.refl hq2S))
                · exact absurd aw2 (D.O_ne_r_w (sub1' a (.inr s1)).1.last).2.2.1
              have kmb : K_mid b := ⟨kb, rb, m1b, m2b⟩
              by_cases sb : S b; · exact .inl (.inr (s1.tail ab sb))
              · exact .inr (.inl (hshS a b s1.last ab kmb sb))
            · have cz : C b = 0 := (D.not_O_iff_zero b).1 ov
              rcases D.only_zero b cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd ab (hS_nr a s1.last)
              · exact .inr (.inr (.inl rfl))
              · exact absurd ⟨a, s1, ab⟩ s1w2
              · exact .inr (.inr (.inr rfl))
              · exact absurd ⟨a, s1, ab⟩ s1w4
        obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrM1' dr3 disjD3 exM1'
          (fun v hv => .inl (sP1 v (by omega))) (Nat.le_of_eq (D.full_half_four D.f₁).symm) few3
        have hcan : Can G (onSet M₁' ⊞ D.P₁) (single d 2) := (Can.deliver.2 hdel).more fun v => by
          have := D.f₁.even v; simp only [addBoard]; omega
        rcases hd with rfl | rfl | rfl
        · obtain ⟨z_s, jz_s, zsq'⟩ := reach_unique_shell connMid (M := S₂) (fun v j => j.last.2.1) (Join.refl hq2S) kq'
            (fun j => nSq' j.last) fun a b ha ab kb nsb => by
              have ns : ¬ S b := fun sb => nsb (ha.tail ab sb)
              exact hshS a b ha.last ab kb ns
          have hM2_hit : ∃ z, Join G M₂ D.h₂ z ∧ G.adj z q₂ :=
            reach_unique_shell hKout_conn (fun v mv => ⟨(sub2 v mv).1, (sub2 v mv).2.1⟩) hh2 ⟨hq2.1, hq2.2.1⟩ hq2.2.2.2
              fun a b ma ab kb nmb => by
                rcases ex2 a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D.O_ne_r_w kb.1.last).2.2.1
          obtain ⟨z₂, jz₂, z2q2⟩ := hM2_hit
          have j_zs_h2 : Join G (fun v => S₂ v ∨ M₂ v) z_s D.h₂ :=
            ((jz_s.symm.mono fun _ h => .inl h).tail (G.symm z2q2) (.inr jz₂.last)).trans (jz₂.symm.mono fun _ h => .inr h)
          have w2 : Can G (onSet M₁' ⊞ D.P₁ ⊞ (onSet S₂ ⊞ onSet M₂ ⊞ D.P₂)) (single r 1) :=
            (((hcan.trans (Can.move (G.symm zsq'))).left (onSet (fun v => S₂ v ∨ M₂ v) ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ j_zs_h2).more fun v => by simp only [addBoard]; omega)).more fun v => by
                have hon : onSet (fun v => S₂ v ∨ M₂ v) v ≤ onSet S₂ v + onSet M₂ v := by
                  by_cases a : S₂ v <;> by_cases b : M₂ v <;> simp [onSet, a, b]
                simp only [addBoard]; omega
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := D.cover v; have hcv := hcov_all v
          have hon : onSet (fun v => K_mid v ∧ ¬ S v) v + onSet M₁' v + onSet S₂ v ≤ onSet M₁ v + onSet K_mid v := by
            by_cases m1 : M₁ v
            · have ns1 : ¬ S₁ v := fun j => j.last.2.1.2.2.1 m1
              have ns2 : ¬ S₂ v := fun j => j.last.2.1.2.2.1 m1
              have nkm : ¬ K_mid v := fun h => h.2.2.1 m1
              simp [onSet, M₁', m1, ns1, ns2, nkm]
            · by_cases s1 : S₁ v
              · simp [onSet, M₁', m1, s1, disjS12 v s1, s1.last, s1.last.2.1]
              · by_cases s2 : S₂ v
                · simp [onSet, M₁', m1, s1, s2, s2.last, s2.last.2.1]
                · by_cases km : K_mid v ∧ ¬ S v
                  · simp [onSet, M₁', m1, s1, s2, km, km.1]
                  · simp [onSet, M₁', m1, s1, s2, km]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        · exact D.deliver_of_can w1 (hcan.trans (Can.move D.f₁.door.1)) fun v => by
            have hc := D.cover v; have hcv := hcov_all v
            have hon : onSet (fun v => K_mid v ∧ ¬ S v) v + onSet M₁' v ≤ onSet M₁ v + onSet K_mid v := by
              by_cases m1 : M₁ v
              · have nkm : ¬ K_mid v := fun h => h.2.2.1 m1; simp [onSet, M₁', m1, nkm]
              · by_cases s1 : S₁ v; · simp [onSet, M₁', m1, s1, s1.last, s1.last.2.1]
                by_cases km : K_mid v ∧ ¬ S v; · simp [onSet, M₁', m1, s1, km, km.1]
                simp [onSet, M₁', m1, s1, km]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
        · exact D.deliver_of_can w1 (hcan.trans (Can.move D.door₃.1)) fun v => by
            have hc := D.cover v; have hcv := hcov_all v
            have hon : onSet (fun v => K_mid v ∧ ¬ S v) v + onSet M₁' v ≤ onSet M₁ v + onSet K_mid v := by
              by_cases m1 : M₁ v
              · have nkm : ¬ K_mid v := fun h => h.2.2.1 m1; simp [onSet, M₁', m1, nkm]
              · by_cases s1 : S₁ v; · simp [onSet, M₁', m1, s1, s1.last, s1.last.2.1]
                by_cases km : K_mid v ∧ ¬ S v; · simp [onSet, M₁', m1, s1, km, km.1]
                simp [onSet, M₁', m1, s1, km]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
  -- Step 5b: Clear `K_mid \ {q₁} ~ w₁` (and symmetrically `K_mid \ {q₂} ~ w₂`)!
  -- Helper: given `u ∈ K_mid \ {q₁, h₃}, u ~ w₁`, either win OR shrink to shared cut `q'` (`close_shared_q` / `Case 1`)!
  have clear_mid_w1 : ∀ (D' : FFHH G r C) (j12' : D'.K D'.h₂) (jh3' : D'.K D'.h₃) (jh4' : D'.K D'.h₄)
      (R'' M1' M2' : V → Prop) (q1' q2' : V),
      D'.GoodCut6A R'' D'.h₃ → R'' D'.h₄ →
      Can G (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2) (single D'.h₃ 2) →
      ¬ Delivers G (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ single D'.h₃ 1) D'.w₄ 2 →
      (∀ u, R'' u → ¬ G.adj u D'.w₃) →
      (∀ u, (R'' u ∧ (u = D'.h₄ ∨ Join G (fun w => R'' w ∧ w ≠ D'.h₄) D'.x₃ u ∨
        Join G (fun w => R'' w ∧ w ≠ D'.h₄) D'.x₄ u)) → u ≠ D'.h₄ → ¬ G.adj u D'.w₄) →
      (∀ v, M1' v → D'.K v ∧ ¬ R'' v ∧ v ≠ D'.h₃) → (∀ v, M2' v → D'.K v ∧ ¬ R'' v ∧ v ≠ D'.h₃) →
      (∀ v, M1' v → ¬ M2' v) → M1' D'.h₁ → M2' D'.h₂ →
      (∀ v, 1 ≤ D'.P₁ v → M1' v) → (∀ v, 1 ≤ D'.P₂ v → M2' v) →
      (D'.K q1' ∧ ¬ R'' q1' ∧ ¬ M1' q1' ∧ ¬ M2' q1') → (D'.K q2' ∧ ¬ R'' q2' ∧ ¬ M1' q2' ∧ ¬ M2' q2') →
      q1' ≠ D'.h₃ → q2' ≠ D'.h₃ → q1' ≠ q2' →
      (∀ u v, M1' u → G.adj u v → M1' v ∨ v = q1' ∨ v = D'.w₁) →
      (∀ u v, M2' u → G.adj u v → M2' v ∨ v = q2' ∨ v = D'.w₂) →
      (∀ a b, (D'.K a ∧ ¬ R'' a ∧ ¬ M1' a ∧ ¬ M2' a) → (D'.K b ∧ ¬ R'' b ∧ ¬ M1' b ∧ ¬ M2' b) →
        Join G (fun v => D'.K v ∧ ¬ R'' v ∧ ¬ M1' v ∧ ¬ M2' v) a b) →
      (∀ u, (D'.K u ∧ ¬ R'' u ∧ ¬ M1' u ∧ ¬ M2' u) → ¬ G.adj u r) →
      (∃ u, (D'.K u ∧ ¬ R'' u ∧ ¬ M1' u ∧ ¬ M2' u) ∧ u ≠ q1' ∧ G.adj u D'.w₁) → Delivers G C r 2 := by
    intro D' j12' jh3' jh4' R'' M1' M2' q1' q2' Gc' hh4' hRh3' hno4' hRnw3' hRcnw4' s1' s2' d12' h1' h2' p1' p2' hq1' hq2' dq13' dq23' dq12' e1' e2' cM' noR' ⟨u0, ku0, u0nq1, u0w1⟩
    let Km' : V → Prop := fun v => D'.K v ∧ ¬ R'' v ∧ ¬ M1' v ∧ ¬ M2' v
    have h3m' : Km' D'.h₃ := ⟨jh3', Gc'.nc, fun h => (s1' _ h).2.2 rfl, fun h => (s2' _ h).2.2 rfl⟩
    have ho1' : ∀ v, M1' v → D'.O v := fun v h => (s1' v h).1.last
    have ho2' : ∀ v, M2' v → D'.O v := fun v h => (s2' v h).1.last
    have hoR' : ∀ v, R'' v → D'.O v := fun v h => (Gc'.sub v h).last
    have hcov' : ∀ v, onSet M1' v + onSet M2' v + onSet R'' v + onSet Km' v ≤ onSet D'.O v := fun v => by
      by_cases m1 : M1' v
      · have nk : ¬ Km' v := fun h => h.2.2.1 m1
        simp [onSet, O, m1, d12' v m1, (s1' v m1).2.1, nk, ho1' v m1]
      · by_cases m2 : M2' v
        · have nk : ¬ Km' v := fun h => h.2.2.2 m2
          simp [onSet, O, m1, m2, (s2' v m2).2.1, nk, ho2' v m2]
        · by_cases rv : R'' v
          · have nk : ¬ Km' v := fun h => h.2.1 rv
            simp [onSet, O, m1, m2, rv, nk, hoR' v rv]
          · by_cases kv : Km' v; · simp [onSet, O, m1, m2, rv, kv, kv.1.last]
            simp [onSet, m1, m2, rv, kv]
    obtain ⟨a1', b1', ha1', hb1', hP1'⟩ := D'.full_two_pairs D'.f₁
    have ha1M' : M1' a1' := p1' a1' (by rw [hP1' a1']; simp [single]; omega)
    have hKo_conn' : ∀ a b, (D'.K a ∧ ¬ R'' a) → (D'.K b ∧ ¬ R'' b) → Join G (fun v => D'.K v ∧ ¬ R'' v) a b :=
      fun a b ha hb => comp_compl_of_shell_one D'.K_conn Gc'.exitK ha.1 ha.2 hb.1 hb.2
    have hM2_hit' : ∃ z, Join G M2' D'.h₂ z ∧ G.adj z q2' :=
      reach_unique_shell hKo_conn' (fun v mv => ⟨(s2' v mv).1, (s2' v mv).2.1⟩) h2' ⟨hq2'.1, hq2'.2.1⟩ hq2'.2.2.2
        fun a b ma ab kb nmb => by
          rcases e2' a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D'.O_ne_r_w kb.1.last).2.2.1
    have hM1_hit' : ∃ z, Join G M1' D'.h₁ z ∧ G.adj z q1' :=
      reach_unique_shell hKo_conn' (fun v mv => ⟨(s1' v mv).1, (s1' v mv).2.1⟩) h1' ⟨hq1'.1, hq1'.2.1⟩ hq1'.2.2.1
        fun a b ma ab kb nmb => by
          rcases e1' a b ma ab with mb | rfl | rfl; exact absurd mb nmb; rfl; exact absurd rfl (D'.O_ne_r_w kb.1.last).2.1
    by_cases w1a' : Delivers G (onSet M1' ⊞ D'.P₁) D'.w₁ 2
    · obtain ⟨z2, jz2, z2q2⟩ := hM2_hit'
      have j32 : Join G (fun v => Km' v ∨ M2' v) D'.h₃ D'.h₂ :=
        (((cM' D'.h₃ q2' h3m' hq2').mono fun _ h => .inl h).tail (G.symm z2q2) (.inr jz2.last)).trans (jz2.symm.mono fun _ h => .inr h)
      have w2 : Can G (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ (onSet Km' ⊞ onSet M2' ⊞ D'.P₂)) (single r 1) :=
        ((hRh3'.left (onSet (fun v => Km' v ∨ M2' v) ⊞ D'.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D'.f₂ j32).more fun v => by
            by_cases e : v = D'.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by
            have hon : onSet (fun v => Km' v ∨ M2' v) v ≤ onSet Km' v + onSet M2' v := by
              by_cases a : Km' v <;> by_cases b : M2' v <;> simp [onSet, a, b]
            simp only [addBoard]; omega
      exact D'.deliver_of_can ((Can.deliver.2 w1a').trans (Can.move D'.f₁.door.1)) w2 fun v => by
        have hc := D'.cover v; have hcv := hcov' v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases w2a' : Delivers G (onSet M2' ⊞ D'.P₂) D'.w₂ 2
    · obtain ⟨z1, jz1, z1q1⟩ := hM1_hit'
      have j31 : Join G (fun v => Km' v ∨ M1' v) D'.h₃ D'.h₁ :=
        (((cM' D'.h₃ q1' h3m' hq1').mono fun _ h => .inl h).tail (G.symm z1q1) (.inr jz1.last)).trans (jz1.symm.mono fun _ h => .inr h)
      have w1 : Can G (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ (onSet Km' ⊞ onSet M1' ⊞ D'.P₁)) (single r 1) :=
        ((hRh3'.left (onSet (fun v => Km' v ∨ M1' v) ⊞ D'.P₁)).trans
          ((LeafFiveProof.full_win_with_extra D'.f₁ j31).more fun v => by
            by_cases e : v = D'.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by
            have hon : onSet (fun v => Km' v ∨ M1' v) v ≤ onSet Km' v + onSet M1' v := by
              by_cases a : Km' v <;> by_cases b : M1' v <;> simp [onSet, a, b]
            simp only [addBoard]; omega
      exact D'.deliver_of_can ((Can.deliver.2 w2a').trans (Can.move D'.f₂.door.1)) w1 fun v => by
        have hc := D'.cover v; have hcv := hcov' v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    have hM1h' : Can G (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2) (single q1' 1) :=
      (D'.cut_M1_half_to_q D'.f₁ (fun v => by rw [hP1' v]; exact Nat.le_refl _) ha1' hb1' h1' ha1M' hq1'.2.2.1
        (D'.O_ne_r_w hq1'.1.last).2.1 ho1' e1').resolve_left fun h => w1a' (Can.deliver.1 h)
    have hM2q' : Can G (onSet M2' ⊞ D'.P₂) (single q2' 2) :=
      (D'.cut_M1_to_q_or_w1 D'.f₂ ho2' p2' hq2'.2.2.2 (D'.O_ne_r_w hq2'.1.last).1 (D'.O_ne_r_w hq2'.1.last).2.2.1 D'.w_ne_r.2.1 e2').resolve_left
        fun h => w2a' (Can.deliver.1 h)
    -- Run `menger_cap (k = 2)` on `Pass := Km' \ {q1', h₃}` (`sup = single q1' 1 ⊞ single q2' 1`, `Sink = {h₃ (1), w₁ (1)}`)!
    -- Check `B v` at `q1'`: `onSet (Km' \ {h₃}) q1' + single q1' 1 q1' = 2 = 0 + 2 * sup q1'`!
    -- Check `B v` at `q2'`: `onSet (Km' \ {h₃}) q2' + single q2' 2 q2' = 3 ≥ 1 + 2 * sup q2'`!
    let Pass : V → Prop := fun v => Km' v ∧ v ≠ D'.h₃ ∧ v ≠ q1'
    let Sink : V → Prop := fun v => v = D'.h₃ ∨ v = D'.w₁
    let sup : V → Nat := single q1' 1 ⊞ single q2' 1
    let Bflow : Board V := onSet (fun v => Km' v ∧ v ≠ D'.h₃) ⊞ single q1' 1 ⊞ single q2' 2
    have dh3w1 : D'.h₃ ≠ D'.w₁ := (D'.O_ne_r_w D'.O_h₃).2.1
    have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
      rcases hs with rfl | rfl
      · simp [sup, addBoard, single, Ne.symm dq13', Ne.symm dq23']
      · simp [sup, addBoard, single, (D'.O_ne_r_w hq1'.1.last).2.1.symm, (D'.O_ne_r_w hq2'.1.last).2.1.symm]
    have hB : ∀ v, ¬ Sink v → (@ite _ (Pass v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤ Bflow v := fun v _ => by
      by_cases e1 : v = q1'
      · subst v; simp [Pass, Bflow, sup, addBoard, onSet, single, Km', hq1', dq13', dq12']
      · by_cases e2 : v = q2'
        · subst v; simp [Pass, Bflow, sup, addBoard, onSet, single, Km', hq2', dq23', e1]
        · by_cases pv : Pass v
          · simp [Pass, Bflow, sup, addBoard, onSet, single, e1, e2, pv, pv.1, pv.2.1]
          · simp [Pass, Bflow, sup, addBoard, onSet, single, e1, e2, pv]
    rcases menger_cap (G := G) sup (fun _ => 1) Pass Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
    · have hcan := can_of_menger_cap (B := Bflow) adj stop bal hB
      have hsum : into G m D'.h₃ + into G m D'.w₁ = 2 := by
        have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
            total G.verts (fun v => (if v = D'.h₃ then into G m D'.h₃ else 0) + (if v = D'.w₁ then into G m D'.w₁ else 0)) :=
          total_congr fun v _ => by
            by_cases e1 : v = D'.h₃; · subst v; simp [Sink, dh3w1]
            by_cases e2 : v = D'.w₁; · subst v; simp [Sink, e1]
            simp [Sink, e1, e2]
        have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
          (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
        rw [eq2, total_add, total_ite_eq G.nodup (G.complete D'.h₃), total_ite_eq G.nodup (G.complete D'.w₁)] at hit'
        exact hit'
      have c1 : into G m D'.h₃ ≤ 1 := cap D'.h₃ (.inl rfl)
      have c2 : into G m D'.w₁ ≤ 1 := cap D'.w₁ (.inr rfl)
      have h11 : Can G Bflow (single D'.h₃ 1 ⊞ single D'.w₁ 1) := hcan.less fun v => by
        by_cases e1 : v = D'.h₃; · subst v; simp [Sink, addBoard, single, dh3w1]; omega
        by_cases e2 : v = D'.w₁; · subst v; simp [Sink, addBoard, single, e1]; omega
        simp [addBoard, single, e1, e2]
      have st1 : Can G (onSet (fun v => Km' v ∧ v ≠ D'.h₃) ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2) ⊞
          (onSet M2' ⊞ D'.P₂)) (single D'.h₃ 1 ⊞ single D'.w₁ 1) :=
        (((hM1h'.add hM2q').left (onSet (fun v => Km' v ∧ v ≠ D'.h₃))).trans
          (h11.more fun v => by simp only [Bflow, addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      have st2 : Can G ((single D'.h₃ 1 ⊞ single D'.w₁ 1) ⊞ (single b1' 2 ⊞ single D'.h₁ 1) ⊞
          (single D'.h₃ 1 ⊞ (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2))) (single r 2) := by
        have p1 : Can G (single D'.w₁ 1 ⊞ (single b1' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (LeafFiveProof.can_half_door hb1' D'.f₁.hw)
        have p2 : Can G (single D'.h₃ 1 ⊞ single D'.h₃ 1 ⊞ (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) (single r 1) :=
          (((hRh3'.left (single D'.h₃ 1 ⊞ single D'.h₃ 1)).less (U := single D'.h₃ 4) fun v => by
            by_cases e : v = D'.h₃ <;> simp [addBoard, single, e]).trans (D'.can_hub4_r D'.h₃w₃ D'.door₃.1)).more fun v => by
              simp only [addBoard]; omega
        exact ((p1.add p2).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
          simp only [addBoard]; omega
      refine Can.deliver.1 (((st1.left ((single b1' 2 ⊞ single D'.h₁ 1) ⊞
          (single D'.h₃ 1 ⊞ (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)))).trans
          (st2.more fun v => by simp only [addBoard]; omega)).more fun v => ?_)
      have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
      have hon1 : onSet (fun v => Km' v ∧ v ≠ D'.h₃) v + single D'.h₃ 1 v ≤ onSet Km' v := by
        by_cases e : v = D'.h₃; · subst v; simp [onSet, single, h3m']
        by_cases k : Km' v <;> simp [onSet, single, e, k]
      have hon2 : onSet (fun v => M1' v ∧ v ≠ D'.h₁) v + single D'.h₁ 1 v ≤ onSet M1' v := by
        by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
        by_cases m : M1' v <;> simp [onSet, single, e, m]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    · -- Cut `S := S₀ ∩ (Km' \ {h₃})`: note `q1' ∉ Pass`, so if `q1' ∉ S`, `q1'` costs `1` in `sup_out` (and `0` in `Shell`)!
      let S : V → Prop := fun v => S₀ v ∧ Km' v ∧ v ≠ D'.h₃
      have hcut : total G.verts (fun v => if ¬ S v then sup v else 0) +
          sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) +
          (if ∃ a, S a ∧ G.adj a D'.h₃ then 1 else 0) +
          (if ∃ a, S a ∧ G.adj a D'.w₁ then 1 else 0) ≤ 1 := by
        have hsup : total G.verts (fun v => if ¬ S v then sup v else 0) =
            total G.verts (fun v => if ¬ S₀ v then sup v else 0) :=
          total_congr fun v _ => by
            by_cases km : Km' v ∧ v ≠ D'.h₃; · by_cases sv : S₀ v <;> simp [S, sv, km]
            · have n1 : v ≠ q1' := fun e => km (e ▸ ⟨hq1', dq13'⟩)
              have n2 : v ≠ q2' := fun e => km (e ▸ ⟨hq2', dq23'⟩)
              simp [sup, addBoard, single, n1, n2]
        have eq_rhs : sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) +
            (if ∃ a, S a ∧ G.adj a D'.h₃ then 1 else 0) + (if ∃ a, S a ∧ G.adj a D'.w₁ then 1 else 0) =
            total G.verts (fun w => (if ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w then 1 else 0) +
              (if w = D'.h₃ then (if ∃ a, S a ∧ G.adj a D'.h₃ then 1 else 0) else 0) +
              (if w = D'.w₁ then (if ∃ a, S a ∧ G.adj a D'.w₁ then 1 else 0) else 0)) := by
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete D'.h₃), total_ite_eq G.nodup (G.complete D'.w₁)]
          unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w <;> simp [h]
        have le_cut : total G.verts (fun w => (if ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w then 1 else 0) +
              (if w = D'.h₃ then (if ∃ a, S a ∧ G.adj a D'.h₃ then 1 else 0) else 0) +
              (if w = D'.w₁ then (if ∃ a, S a ∧ G.adj a D'.w₁ then 1 else 0) else 0)) ≤
            total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
              (@ite _ (Sink w) (Classical.propDecidable _) 1 (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
          refine total_le_total fun w _ => ?_
          by_cases wh3 : w = D'.h₃
          · subst w; have nrs : ¬ S₀ D'.h₃ := fun h => subS D'.h₃ h (.inl rfl)
            simp only [Pass, ne_eq, not_true_eq_false, false_and, and_false, dh3w1, if_false, ite_true]
            by_cases ex : ∃ a, S a ∧ G.adj a D'.h₃
            · obtain ⟨a, ha, ah⟩ := ex
              have ex' : ∃ a, S a ∧ G.adj a D'.h₃ := ⟨a, ha, ah⟩
              have h2 : ¬ S₀ D'.h₃ ∧ ∃ u, S₀ u ∧ G.adj u D'.h₃ := ⟨nrs, a, ha.1, ah⟩
              have hs : Sink D'.h₃ := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww1 : w = D'.w₁
            · subst w; have nrs : ¬ S₀ D'.w₁ := fun h => subS D'.w₁ h (.inr rfl)
              have np : ¬ Pass D'.w₁ := fun h => (D'.O_ne_r_w h.1.1.last).2.1 rfl
              simp only [np, wh3, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ a, S a ∧ G.adj a D'.w₁
              · obtain ⟨a, ha, aw⟩ := ex
                have ex' : ∃ a, S a ∧ G.adj a D'.w₁ := ⟨a, ha, aw⟩
                have h2 : ¬ S₀ D'.w₁ ∧ ∃ u, S₀ u ∧ G.adj u D'.w₁ := ⟨nrs, a, ha.1, aw⟩
                have hs : Sink D'.w₁ := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs]; omega
              · simp only [if_neg ex]; omega
            · simp only [wh3, ww1, if_false]
              by_cases hw : ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w
              · obtain ⟨nsw, pw, a, ha, aw⟩ := hw
                have hw' : ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w := ⟨nsw, pw, a, ha, aw⟩
                have nrs : ¬ S₀ w := fun h => nsw ⟨h, pw.1, pw.2.1⟩
                have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, a, ha.1, aw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wh3 ww1
                simp only [if_pos hw', if_pos h2, if_neg ns, if_pos pw]; omega
              · simp only [if_neg hw]; omega
        omega
      -- Look at `q2' ∈ S` vs `q1' ∈ S`!
      have hS_ne : ∃ a₀, S a₀ := by
        apply Classical.byContradiction; intro no
        have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ S v then sup v else 0) :=
          total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
        have ms : total G.verts sup = 2 := by show mass G (single q1' 1 ⊞ single q2' 1) = 2; simp only [mass_add, mass_single]
        omega
      by_cases hq1S : S q1'
      · -- `q1' ∈ S`! If `q2' ∉ S`, `sup_out ≥ 1`, so `Shell = 0, S ≁ h₃, S ≁ w₁` — impossible since `K_mid` is connected (`q1' ∈ S, h₃ ∉ S`)!
        have hex1 : 1 ≤ sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) +
            (if ∃ a, S a ∧ G.adj a D'.h₃ then 1 else 0) := by
          obtain ⟨a, b, sa, kb, nsb, ab⟩ := exists_shell_of_conn cM' hq1' hq1S h3m' (fun h => h.2.2 rfl)
          by_cases bh3 : b = D'.h₃
          · have e : ∃ a, S a ∧ G.adj a D'.h₃ := ⟨a, sa, bh3 ▸ ab⟩; rw [if_pos e]; omega
          · have bq1 : b ≠ q1' := fun e => nsb (e ▸ hq1S)
            have := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (a := b) ⟨nsb, ⟨kb, bh3, bq1⟩, a, sa, ab⟩
            omega
        have hsup0 : total G.verts (fun v => if ¬ S v then sup v else 0) = 0 := by omega
        have hq2S : S q2' := by
          apply Classical.byContradiction; intro ns
          have hle := le_total_of_mem (f := fun v => if ¬ S v then sup v else 0) (G.complete q2')
          have hp : 1 ≤ (if ¬ S q2' then sup q2' else 0) := by simp [ns, sup, addBoard, single]
          omega
        have hS_nw1 : ∀ a, S a → ¬ G.adj a D'.w₁ := fun a sa aw => by
          have e : ∃ a, S a ∧ G.adj a D'.w₁ := ⟨a, sa, aw⟩; rw [if_pos e] at hcut; omega
        have hex_uniq : ∃ q', Km' q' ∧ ¬ S q' ∧ ∀ a b, S a → G.adj a b → Km' b → ¬ S b → b = q' := by
          by_cases hh : ∃ a, S a ∧ G.adj a D'.h₃
          · have hsh0 : sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) = 0 := by rw [if_pos hh] at hcut; omega
            refine ⟨D'.h₃, h3m', fun h => h.2.2 rfl, fun a b sa ab kb nsb => ?_⟩
            apply Classical.byContradiction; intro bh3
            have bq1 : b ≠ q1' := fun e => nsb (e ▸ hq1S)
            have := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (a := b) ⟨nsb, ⟨kb, bh3, bq1⟩, a, sa, ab⟩
            omega
          · have hsh1 : sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) = 1 := by rw [if_neg hh] at hcut hex1; omega
            obtain ⟨q', nsq, pq', a', sa', aq'⟩ := site_of (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (by omega)
            refine ⟨q', pq'.1, nsq, fun a b sa ab kb nsb => ?_⟩
            have bh3 : b ≠ D'.h₃ := fun e => hh ⟨a, sa, e ▸ ab⟩
            have bq1 : b ≠ q1' := fun e => nsb (e ▸ hq1S)
            apply Classical.byContradiction; intro bq
            have d1 := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (a := q') ⟨nsq, pq', a', sa', aq'⟩
            have d2 := sites_drop (G := G) (p := fun w => (¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) ∧ w ≠ q')
              (a := b) ⟨⟨nsb, ⟨kb, bh3, bq1⟩, a, sa, ab⟩, bq⟩
            omega
        obtain ⟨q', kq', nSq', hshS⟩ := hex_uniq
        have nSu0 : ¬ S u0 := fun su => hS_nw1 u0 su u0w1
        have hK_noS : Join G (fun v => Km' v ∧ ¬ S v) D'.h₃ u0 :=
          comp_compl_of_shell_one cM' hshS h3m' (fun h => h.2.2 rfl) ku0 nSu0
        have nw1K : ¬ Km' D'.w₁ := fun h => (D'.O_ne_r_w h.1.last).2.1 rfl
        have s_w1 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) (single D'.w₁ 1) :=
          ((hRh3'.left (onSet (fun v => Km' v ∧ ¬ S v))).more fun v => by simp only [addBoard]; omega).trans
            ((D'.send_one_from_comp hK_noS u0w1 (fun h => nw1K h.1)).more fun v => by simp only [addBoard]; omega)
        have w1_u0 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2) ⊞
            (single b1' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D'.f₁.door.1 s_w1 (LeafFiveProof.can_half_door hb1' D'.f₁.hw)
        by_cases j12S : Join G S q1' q2'
        · -- `M1' \ {h₁} ⊞ a1' → q1' (1) + onSet S → M2' ⊞ P₂` (second delivery) + `w1_u0` (first delivery)!
          obtain ⟨z2, jz2, z2q2⟩ := hM2_hit'
          have jq1_h2 : Join G (fun v => S v ∨ M2' v) q1' D'.h₂ :=
            ((j12S.mono fun _ h => .inl h).tail (G.symm z2q2) (.inr jz2.last)).trans (jz2.symm.mono fun _ h => .inr h)
          have w2 : Can G (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2 ⊞ (onSet S ⊞ onSet M2' ⊞ D'.P₂)) (single r 1) :=
            ((hM1h'.left (onSet (fun v => S v ∨ M2' v) ⊞ D'.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D'.f₂ jq1_h2).more fun v => by simp only [addBoard]; omega)).more fun v => by
                have hon : onSet (fun v => S v ∨ M2' v) v ≤ onSet S v + onSet M2' v := by
                  by_cases a : S v <;> by_cases b : M2' v <;> simp [onSet, a, b]
                simp only [addBoard]; omega
          refine D'.deliver_of_can w1_u0 w2 fun v => ?_
          have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
          have hon1 : onSet (fun v => Km' v ∧ ¬ S v) v + onSet S v ≤ onSet Km' v := by
            by_cases sv : S v; · simp [onSet, sv, sv.2.1]
            by_cases kv : Km' v <;> simp [onSet, sv, kv]
          have hon2 : single D'.h₁ 1 v + onSet (fun v => M1' v ∧ v ≠ D'.h₁) v ≤ onSet M1' v := by
            by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
            by_cases m : M1' v <;> simp [onSet, single, e, m]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        · -- `S` splits into disjoint components `S₁` (containing `q1'`) and `S₂` (containing `q2'`), both exiting `Km'` only at `q'`.
          -- Dispatch by which doors `{w₂, w₃, w₄}` touch `S₁` or `S₂` (both already miss `r` and `w₁`).
          let S₁ : V → Prop := Join G S q1'
          let S₂ : V → Prop := Join G S q2'
          have disjS12 : ∀ v, S₁ v → ¬ S₂ v := fun v a b => j12S (a.trans b.symm)
          -- Note `w1_x3_u0` (`onSet (Km' \ S) ⊞ single x₃ 2 ⊞ (single b1' 2 ⊞ single h1' 1) → r (1)`) leaves `x₄, h₄` FREE!
          have s_x3_w1 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ single D'.x₃ 2) (single D'.w₁ 1) :=
            (((Can.move D'.x₃h₃).left (onSet (fun v => Km' v ∧ ¬ S v))).trans
              ((D'.send_one_from_extra hK_noS u0w1 (fun h => nw1K h.1)).more fun v => by simp only [addBoard, Km']; omega)).more fun v => by
                simp only [addBoard]; omega
          have w1_x3_u0 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ single D'.x₃ 2 ⊞ (single b1' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D'.f₁.door.1 s_x3_w1 (LeafFiveProof.can_half_door hb1' D'.f₁.hw)
          by_cases s2w4 : ∃ v, S₂ v ∧ G.adj v D'.w₄
          · obtain ⟨v, hv, vw4⟩ := s2w4
            have nw4S : ¬ S₂ D'.w₄ := fun h => (D'.O_ne_r_w h.last.2.1.1.last).2.2.2.2 rfl
            have sw4 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂)) (single D'.w₄ 1) :=
              ((hM2q'.left (onSet S₂)).trans
                ((D'.send_one_from_comp (Join.in_comp hv (.refl hq2S)) vw4 nw4S).more fun v => by simp only [addBoard, S₂]; omega)).more fun v => by
                  simp only [addBoard]; omega
            have w2 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂) ⊞ (single D'.x₄ 2 ⊞ single D'.h₄ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D'.door₄.1 sw4 (LeafFiveProof.can_half_door D'.x₄h₄ D'.h₄w₄)
            refine D'.deliver_of_can w1_x3_u0 w2 fun v => ?_
            have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
            have hon1 : onSet (fun v => Km' v ∧ ¬ S v) v + onSet S₂ v ≤ onSet Km' v := by
              by_cases sv : S₂ v; · simp [onSet, sv, sv.last, sv.last.2.1]
              by_cases kv : Km' v ∧ ¬ S v; · simp [onSet, sv, kv, kv.1]
              simp [onSet, sv, kv]
            have hon2 : single D'.h₁ 1 v ≤ onSet M1' v := by
              by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
              simp [single, e]
            have hon3 : single D'.h₄ 1 v ≤ onSet R'' v := by
              by_cases e : v = D'.h₄; · subst v; simp [onSet, single, hh4']
              simp [single, e]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
          by_cases s1w4 : ∃ v, S₁ v ∧ G.adj v D'.w₄
          · obtain ⟨v, hv, vw4⟩ := s1w4
            have nw4S : ¬ S₁ D'.w₄ := fun h => (D'.O_ne_r_w h.last.2.1.1.last).2.2.2.2 rfl
            have sw4 : Can G (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2)) (single D'.w₄ 1) :=
              ((hM1h'.left (onSet S₁)).trans
                ((D'.send_one_from_extra (Join.in_comp hv (.refl hq1S)) vw4 nw4S).more fun v => by simp only [addBoard, S₁]; omega)).more fun v => by
                  simp only [addBoard]; omega
            have w2 : Can G (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2) ⊞ (single D'.x₄ 2 ⊞ single D'.h₄ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D'.door₄.1 sw4 (LeafFiveProof.can_half_door D'.x₄h₄ D'.h₄w₄)
            refine D'.deliver_of_can w1_x3_u0 w2 fun v => ?_
            have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
            have hon1 : onSet (fun v => Km' v ∧ ¬ S v) v + onSet S₁ v ≤ onSet Km' v := by
              by_cases sv : S₁ v; · simp [onSet, sv, sv.last, sv.last.2.1]
              by_cases kv : Km' v ∧ ¬ S v; · simp [onSet, sv, kv, kv.1]
              simp [onSet, sv, kv]
            have hon2 : single D'.h₁ 1 v + onSet (fun v => M1' v ∧ v ≠ D'.h₁) v ≤ onSet M1' v := by
              by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
              by_cases m : M1' v <;> simp [onSet, single, e, m]
            have hon3 : single D'.h₄ 1 v ≤ onSet R'' v := by
              by_cases e : v = D'.h₄; · subst v; simp [onSet, single, hh4']
              simp [single, e]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
          by_cases s1w2 : ∃ v, S₁ v ∧ G.adj v D'.w₂
          · obtain ⟨v, hv, vw2⟩ := s1w2
            have nw2S : ¬ S₁ D'.w₂ := fun h => (D'.O_ne_r_w h.last.2.1.1.last).2.2.1 rfl
            have sw2 : Can G (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2)) (single D'.w₂ 1) :=
              ((hM1h'.left (onSet S₁)).trans
                ((D'.send_one_from_extra (Join.in_comp hv (.refl hq1S)) vw2 nw2S).more fun v => by simp only [addBoard, S₁]; omega)).more fun v => by
                  simp only [addBoard]; omega
            have w2 : Can G (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2) ⊞ (D'.P₂ ⊞ single D'.h₂ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D'.f₂.door.1 sw2
                ((LeafFiveProof.full_neutral D'.f₂).less fun x => by
                  by_cases e : x = D'.w₂; · subst x; simp [addBoard, single, (D'.O_ne_r_w D'.O_h₂).2.2.1.symm]
                  simp [single, e])
            refine D'.deliver_of_can w1_u0 w2 fun v => ?_
            have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
            have hon1 : onSet (fun v => Km' v ∧ ¬ S v) v + onSet S₁ v ≤ onSet Km' v := by
              by_cases sv : S₁ v; · simp [onSet, sv, sv.last, sv.last.2.1]
              by_cases kv : Km' v ∧ ¬ S v; · simp [onSet, sv, kv, kv.1]
              simp [onSet, sv, kv]
            have hon2 : single D'.h₁ 1 v + onSet (fun v => M1' v ∧ v ≠ D'.h₁) v ≤ onSet M1' v := by
              by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
              by_cases m : M1' v <;> simp [onSet, single, e, m]
            have hon3 : single D'.h₂ 1 v ≤ onSet M2' v := by
              by_cases e : v = D'.h₂; · subst v; simp [onSet, single, h2']
              simp [single, e]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
          -- Remaining door checks: `S₂ ~ w₃`, then `S₁ ~ w₃`, then `trio_h3_dispatch` when both miss `w₃`.
          -- When `S₂ ~ w₃`, `M1' \ {h₁} ⊞ a1' → q1' (1) + S₁ → q' (1)` combines with `onSet (Km' \ S)` to reach `w₁` in both `q' = h₃` and `q' ≠ h₃`.
          by_cases s2w3 : ∃ v, S₂ v ∧ G.adj v D'.w₃
          · obtain ⟨v, hv, vw3⟩ := s2w3
            have nw3S : ¬ S₂ D'.w₃ := fun h => (D'.O_ne_r_w h.last.2.1.1.last).2.2.2.1 rfl
            have sw3 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂)) (single D'.w₃ 1) :=
              ((hM2q'.left (onSet S₂)).trans
                ((D'.send_one_from_comp (Join.in_comp hv (.refl hq2S)) vw3 nw3S).more fun v => by simp only [addBoard, S₂]; omega)).more fun v => by
                  simp only [addBoard]; omega
            have w1 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂) ⊞ (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) (single r 1) :=
              LeafFiveProof.can_join_door D'.door₃.1 sw3 (hRh3'.trans (Can.move D'.h₃w₃))
            obtain ⟨z1, jz1, z1q'⟩ := reach_unique_shell cM' (M := S₁) (fun v j => j.last.2.1) (Join.refl hq1S) kq'
              (fun j => nSq' j.last) fun a b ha ab kb nsb => hshS a b ha.last ab kb (fun sb => nsb (ha.tail ab sb))
            have hK_q'u0 : Join G (fun v => Km' v ∧ ¬ S v) q' u0 :=
              comp_compl_of_shell_one cM' hshS kq' nSq' ku0 nSu0
            have sq1 : Can G (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2)) (single q' 1) :=
              ((hM1h'.left (onSet S₁)).trans
                ((D'.send_one_from_extra jz1 z1q' (fun h => nSq' h.last)).more fun v => by simp only [addBoard, S₁]; omega)).more fun v => by
                  simp only [addBoard]; omega
            have sw1 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2))) (single D'.w₁ 1) :=
              ((sq1.left (onSet (fun v => Km' v ∧ ¬ S v))).trans
                ((D'.send_one_from_extra hK_q'u0 u0w1 (fun h => nw1K h.1)).more fun v => by simp only [addBoard, Km']; omega)).more fun v => by
                  simp only [addBoard]; omega
            have w2 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2)) ⊞
                (single b1' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D'.f₁.door.1 sw1 (LeafFiveProof.can_half_door hb1' D'.f₁.hw)
            refine D'.deliver_of_can w1 w2 fun v => ?_
            have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
            have hon1 : onSet S₂ v + onSet (fun v => Km' v ∧ ¬ S v) v + onSet S₁ v ≤ onSet Km' v := by
              by_cases a : S₁ v; · simp [onSet, a, disjS12 v a, a.last, a.last.2.1]
              by_cases b : S₂ v; · simp [onSet, a, b, b.last, b.last.2.1]
              by_cases k : Km' v ∧ ¬ S v; · simp [onSet, a, b, k, k.1]
              simp [onSet, a, b, k]
            have hon2 : onSet (fun v => M1' v ∧ v ≠ D'.h₁) v + single D'.h₁ 1 v ≤ onSet M1' v := by
              by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
              by_cases m : M1' v <;> simp [onSet, single, e, m]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
          by_cases s1w3 : ∃ v, S₁ v ∧ G.adj v D'.w₃
          · obtain ⟨v, hv, vw3⟩ := s1w3
            have nw3S : ¬ S₁ D'.w₃ := fun h => (D'.O_ne_r_w h.last.2.1.1.last).2.2.2.1 rfl
            have sw3 : Can G (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2)) (single D'.w₃ 1) :=
              ((hM1h'.left (onSet S₁)).trans
                ((D'.send_one_from_extra (Join.in_comp hv (.refl hq1S)) vw3 nw3S).more fun v => by simp only [addBoard, S₁]; omega)).more fun v => by
                  simp only [addBoard]; omega
            have w1 : Can G (onSet S₁ ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2) ⊞
                (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) (single r 1) :=
              LeafFiveProof.can_join_door D'.door₃.1 sw3 (hRh3'.trans (Can.move D'.h₃w₃))
            -- `M2' ∪ S₂` misses `r, w₁, w₃, w₄` ⇒ exits ONLY `{q', w₂}` ⇒ `L1` gives `w₂ (2)` OR `q' (2)`!
            let M2'' : V → Prop := fun v => M2' v ∨ S₂ v
            have ho2'' : ∀ v, M2'' v → D'.O v := fun v h => h.elim (ho2' v) (fun j => j.last.2.1.1.last)
            have nq'M2'' : ¬ M2'' q' := fun h => h.elim (fun m => kq'.2.2.2 m) (fun j => nSq' j.last)
            have exM2'' : ∀ a b, M2'' a → G.adj a b → M2'' b ∨ b = q' ∨ b = D'.w₂ := fun a b ha ab => by
              rcases ha with m2 | s2
              · rcases e2' a b m2 ab with mb | rfl | rfl
                · exact .inl (.inl mb)
                · exact .inl (.inr (.refl hq2S))
                · exact .inr (.inr rfl)
              · by_cases ov : D'.O b
                · have kb : D'.K b := s2.last.2.1.1.tail ab ov
                  by_cases rb : R'' b
                  · exact absurd (Gc'.exitK b a rb (G.symm ab) s2.last.2.1.1 s2.last.2.1.2.1) s2.last.2.2
                  by_cases m2b : M2' b; · exact .inl (.inl m2b)
                  by_cases m1b : M1' b
                  · rcases e1' b a m1b (G.symm ab) with m1a | aq1 | aw1
                    · exact absurd m1a s2.last.2.1.2.2.1
                    · exact absurd (aq1 ▸ s2) (disjS12 q1' (.refl hq1S))
                    · exact absurd aw1 (D'.O_ne_r_w s2.last.2.1.1.last).2.1
                  have kmb : Km' b := ⟨kb, rb, m1b, m2b⟩
                  by_cases sb : S b; · exact .inl (.inr (s2.tail ab sb))
                  · exact .inr (.inl (hshS a b s2.last ab kmb sb))
                · have cz : C b = 0 := (D'.not_O_iff_zero b).1 ov
                  rcases D'.only_zero b cz with rfl | rfl | rfl | rfl | rfl
                  · exact absurd ab (noR' a s2.last.2.1)
                  · exact absurd ab (hS_nw1 a s2.last)
                  · exact .inr (.inr rfl)
                  · exact absurd ⟨a, s2, ab⟩ s2w3
                  · exact absurd ⟨a, s2, ab⟩ s2w4
            rcases D'.cut_M1_to_q_or_w1 D'.f₂ ho2'' (fun v hv => .inl (p2' v hv)) nq'M2''
                (D'.O_ne_r_w kq'.1.last).1 (D'.O_ne_r_w kq'.1.last).2.2.1 D'.w_ne_r.2.1 exM2'' with hw2 | hq2''
            · refine D'.deliver_of_can w1 (hw2.trans (Can.move D'.f₂.door.1)) fun v => ?_
              have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
              have hon1 : onSet S₁ v + onSet M2'' v ≤ onSet M2' v + onSet Km' v := by
                by_cases m2 : M2' v
                · have ns1 : ¬ S₁ v := fun j => j.last.2.1.2.2.2 m2; simp [onSet, M2'', m2, ns1]
                · by_cases s1 : S₁ v; · simp [onSet, M2'', m2, s1, disjS12 v s1, s1.last.2.1]
                  by_cases s2 : S₂ v; · simp [onSet, M2'', m2, s1, s2, s2.last.2.1]
                  simp [onSet, M2'', m2, s1, s2]
              have hon2 : onSet (fun v => M1' v ∧ v ≠ D'.h₁) v ≤ onSet M1' v := by
                by_cases m : M1' v ∧ v ≠ D'.h₁
                · simp [onSet, m, m.1]
                · simp [onSet, m]
              unfold FFHH.O at hcv; simp only [addBoard]; omega
            · have hK_q'u0 : Join G (fun v => Km' v ∧ ¬ S v) q' u0 :=
                comp_compl_of_shell_one cM' hshS kq' nSq' ku0 nSu0
              have sw1 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ (onSet M2'' ⊞ D'.P₂)) (single D'.w₁ 1) :=
                ((hq2''.left (onSet (fun v => Km' v ∧ ¬ S v))).trans
                  ((D'.send_one_from_comp hK_q'u0 u0w1 (fun h => nw1K h.1)).more fun v => by simp only [addBoard, Km']; omega)).more fun v => by
                    simp only [addBoard]; omega
              have w2 : Can G (onSet (fun v => Km' v ∧ ¬ S v) ⊞ (onSet M2'' ⊞ D'.P₂) ⊞ (single b1' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
                LeafFiveProof.can_join_door D'.f₁.door.1 sw1 (LeafFiveProof.can_half_door hb1' D'.f₁.hw)
              refine D'.deliver_of_can w1 w2 fun v => ?_
              have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
              have hon1 : onSet S₁ v + onSet (fun v => Km' v ∧ ¬ S v) v + onSet M2'' v ≤ onSet M2' v + onSet Km' v := by
                by_cases m2 : M2' v
                · have ns1 : ¬ S₁ v := fun j => j.last.2.1.2.2.2 m2
                  have nk : ¬ Km' v := fun h => h.2.2.2 m2
                  simp [onSet, M2'', m2, ns1, nk]
                by_cases s1 : S₁ v; · simp [onSet, M2'', m2, s1, disjS12 v s1, s1.last, s1.last.2.1]
                by_cases s2 : S₂ v; · simp [onSet, M2'', m2, s1, s2, s2.last, s2.last.2.1]
                by_cases k : Km' v ∧ ¬ S v; · simp [onSet, M2'', m2, s1, s2, k, k.1]
                simp [onSet, M2'', m2, s1, s2, k]
              have hon2 : onSet (fun v => M1' v ∧ v ≠ D'.h₁) v + single D'.h₁ 1 v ≤ onSet M1' v := by
                by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
                by_cases m : M1' v <;> simp [onSet, single, e, m]
              unfold FFHH.O at hcv; simp only [addBoard]; omega
          -- NOW `M1'' := M1' ∪ S₁` exits `{q', w₁}` and `M2'' := M2' ∪ S₂` exits `{q', w₂}` — BOTH share cut `q'`.
          let M1'' : V → Prop := fun v => M1' v ∨ S₁ v
          let M2'' : V → Prop := fun v => M2' v ∨ S₂ v
          have sub1'' : ∀ v, M1'' v → D'.K v ∧ ¬ R'' v ∧ v ≠ D'.h₃ := fun v h => h.elim (s1' v) fun j => ⟨j.last.2.1.1, j.last.2.1.2.1, j.last.2.2⟩
          have sub2'' : ∀ v, M2'' v → D'.K v ∧ ¬ R'' v ∧ v ≠ D'.h₃ := fun v h => h.elim (s2' v) fun j => ⟨j.last.2.1.1, j.last.2.1.2.1, j.last.2.2⟩
          have d12'' : ∀ v, M1'' v → ¬ M2'' v := fun v a b => by
            rcases a with m1 | s1 <;> rcases b with m2 | s2
            · exact d12' v m1 m2
            · exact s2.last.2.1.2.2.1 m1
            · exact s1.last.2.1.2.2.2 m2
            · exact disjS12 v s1 s2
          have hq'in : D'.K q' ∧ ¬ R'' q' ∧ ¬ M1'' q' ∧ ¬ M2'' q' :=
            ⟨kq'.1, kq'.2.1, fun h => h.elim (fun m => kq'.2.2.1 m) (fun j => nSq' j.last),
             fun h => h.elim (fun m => kq'.2.2.2 m) (fun j => nSq' j.last)⟩
          have ex1'' : ∀ a b, M1'' a → G.adj a b → M1'' b ∨ b = q' ∨ b = D'.w₁ := fun a b ha ab => by
            rcases ha with m1 | s1
            · rcases e1' a b m1 ab with mb | rfl | rfl; exact .inl (.inl mb); exact .inl (.inr (.refl hq1S)); exact .inr (.inr rfl)
            · by_cases ov : D'.O b
              · have kb : D'.K b := s1.last.2.1.1.tail ab ov
                by_cases rb : R'' b; · exact absurd (Gc'.exitK b a rb (G.symm ab) s1.last.2.1.1 s1.last.2.1.2.1) s1.last.2.2
                by_cases m1b : M1' b; · exact .inl (.inl m1b)
                by_cases m2b : M2' b
                · rcases e2' b a m2b (G.symm ab) with m2a | aq2 | aw2
                  · exact absurd m2a s1.last.2.1.2.2.2
                  · exact absurd (aq2 ▸ s1) (disjS12 q2' · (.refl hq2S))
                  · exact absurd aw2 (D'.O_ne_r_w s1.last.2.1.1.last).2.2.1
                have kmb : Km' b := ⟨kb, rb, m1b, m2b⟩
                by_cases sb : S b; · exact .inl (.inr (s1.tail ab sb))
                · exact .inr (.inl (hshS a b s1.last ab kmb sb))
              · have cz : C b = 0 := (D'.not_O_iff_zero b).1 ov
                rcases D'.only_zero b cz with rfl | rfl | rfl | rfl | rfl
                · exact absurd ab (noR' a s1.last.2.1)
                · exact .inr (.inr rfl)
                · exact absurd ⟨a, s1, ab⟩ s1w2
                · exact absurd ⟨a, s1, ab⟩ s1w3
                · exact absurd ⟨a, s1, ab⟩ s1w4
          have ex2'' : ∀ a b, M2'' a → G.adj a b → M2'' b ∨ b = q' ∨ b = D'.w₂ := fun a b ha ab => by
            rcases ha with m2 | s2
            · rcases e2' a b m2 ab with mb | rfl | rfl; exact .inl (.inl mb); exact .inl (.inr (.refl hq2S)); exact .inr (.inr rfl)
            · by_cases ov : D'.O b
              · have kb : D'.K b := s2.last.2.1.1.tail ab ov
                by_cases rb : R'' b; · exact absurd (Gc'.exitK b a rb (G.symm ab) s2.last.2.1.1 s2.last.2.1.2.1) s2.last.2.2
                by_cases m2b : M2' b; · exact .inl (.inl m2b)
                by_cases m1b : M1' b
                · rcases e1' b a m1b (G.symm ab) with m1a | aq1 | aw1
                  · exact absurd m1a s2.last.2.1.2.2.1
                  · exact absurd (aq1 ▸ s2) (disjS12 q1' (.refl hq1S))
                  · exact absurd aw1 (D'.O_ne_r_w s2.last.2.1.1.last).2.1
                have kmb : Km' b := ⟨kb, rb, m1b, m2b⟩
                by_cases sb : S b; · exact .inl (.inr (s2.tail ab sb))
                · exact .inr (.inl (hshS a b s2.last ab kmb sb))
              · have cz : C b = 0 := (D'.not_O_iff_zero b).1 ov
                rcases D'.only_zero b cz with rfl | rfl | rfl | rfl | rfl
                · exact absurd ab (noR' a s2.last.2.1)
                · exact absurd ab (hS_nw1 a s2.last)
                · exact .inr (.inr rfl)
                · exact absurd ⟨a, s2, ab⟩ s2w3
                · exact absurd ⟨a, s2, ab⟩ s2w4
          have hconnMid'' : ∀ a b, (D'.K a ∧ ¬ R'' a ∧ ¬ M1'' a ∧ ¬ M2'' a) → (D'.K b ∧ ¬ R'' b ∧ ¬ M1'' b ∧ ¬ M2'' b) →
              Join G (fun v => D'.K v ∧ ¬ R'' v ∧ ¬ M1'' v ∧ ¬ M2'' v) a b := fun a b ha hb => by
            have h1 : ∀ u v, (S₁ u ∨ S₂ u) → G.adj u v → Km' v → ¬ (S₁ v ∨ S₂ v) → v = q' := fun u v hu uv kv nv => by
              have nsv : ¬ S v := fun sv => nv (hu.elim (fun s1 => .inl (s1.tail uv sv)) (fun s2 => .inr (s2.tail uv sv)))
              exact hshS u v (hu.elim (fun j => j.last) (fun j => j.last)) uv kv nsv
            have j := comp_compl_of_shell_one cM' h1 ⟨ha.1, ha.2.1, fun m => ha.2.2.1 (.inl m), fun m => ha.2.2.2 (.inl m)⟩
              (fun h => h.elim (fun s => ha.2.2.1 (.inr s)) (fun s => ha.2.2.2 (.inr s)))
              ⟨hb.1, hb.2.1, fun m => hb.2.2.1 (.inl m), fun m => hb.2.2.2 (.inl m)⟩
              (fun h => h.elim (fun s => hb.2.2.1 (.inr s)) (fun s => hb.2.2.2 (.inr s)))
            exact j.mono fun v ⟨kv, n12⟩ => ⟨kv.1, kv.2.1, fun h => h.elim kv.2.2.1 (fun s => n12 (.inl s)),
              fun h => h.elim kv.2.2.2 (fun s => n12 (.inr s))⟩
          -- Both `M1''` and `M2''` share cut `q'` ⇒ call `D'.trio_h3_eq_cuts`!
          exact D'.trio_h3_eq_cuts j12' jh3' jh4' Gc' hh4' hRh3' hno4' hRnw3'
            sub1'' sub2'' d12'' (.inl h1') (.inl h2') (fun v hv => .inl (p1' v hv)) (fun v hv => .inl (p2' v hv))
            hq'in ex1'' ex2'' hconnMid''
      · -- `q1' ∉ S`! `sup_out ≥ 1` ⇒ `S q2'`, `Shell(Pass, S) = 0`, `S ≁ h₃`, `S ≁ w₁`!
        have hsup_ge1 : 1 ≤ total G.verts (fun v => if ¬ S v then sup v else 0) := by
          have hle := le_total_of_mem (f := fun v => if ¬ S v then sup v else 0) (G.complete q1')
          have hp : 1 ≤ (if ¬ S q1' then sup q1' else 0) := by simp [hq1S, sup, addBoard, single]
          omega
        have hsh0 : sites G (fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) = 0 := by omega
        have hS_nh3 : ∀ a, S a → ¬ G.adj a D'.h₃ := fun a sa ah => by
          have e : ∃ a, S a ∧ G.adj a D'.h₃ := ⟨a, sa, ah⟩; rw [if_pos e] at hcut; omega
        have hS_nw1 : ∀ a, S a → ¬ G.adj a D'.w₁ := fun a sa aw => by
          have e : ∃ a, S a ∧ G.adj a D'.w₁ := ⟨a, sa, aw⟩; rw [if_pos e] at hcut; omega
        have hq2S : S q2' := by
          apply Classical.byContradiction; intro ns2
          have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ S v then sup v else 0) :=
            total_le_total fun v _ => by
              by_cases e1 : v = q1'; · subst v; simp [hq1S]
              by_cases e2 : v = q2'; · subst v; simp [ns2]
              simp [sup, addBoard, single, e1, e2]
          have ms : total G.verts sup = 2 := by show mass G (single q1' 1 ⊞ single q2' 1) = 2; simp only [mass_add, mass_single]
          omega
        let S₂ : V → Prop := Join G S q2'
        have hS2_exK : ∀ a b, S₂ a → G.adj a b → Km' b → ¬ S₂ b → b = q1' := fun a b sa ab kb nsb => by
          have nsbS : ¬ S b := fun sb => nsb (sa.tail ab sb)
          have bh3 : b ≠ D'.h₃ := fun e => hS_nh3 a sa.last (e ▸ ab)
          apply Classical.byContradiction; intro bq1
          have := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass w ∧ ∃ a, S a ∧ G.adj a w) (a := b)
            ⟨nsbS, ⟨kb, bh3, bq1⟩, a, sa.last, ab⟩
          omega
        have nS2_u0 : ¬ S₂ u0 := fun s => hS_nw1 u0 s.last u0w1
        have nS2_h3 : ¬ S₂ D'.h₃ := fun s => s.last.2.2 rfl
        have nS2_q1 : ¬ S₂ q1' := fun s => hq1S s.last
        have nw1K : ¬ Km' D'.w₁ := fun h => (D'.O_ne_r_w h.1.last).2.1 rfl
        have hK_noS2_h3u0 : Join G (fun v => Km' v ∧ ¬ S₂ v) D'.h₃ u0 :=
          comp_compl_of_shell_one cM' hS2_exK h3m' nS2_h3 ku0 nS2_u0
        have hK_noS2_q1u0 : Join G (fun v => Km' v ∧ ¬ S₂ v) q1' u0 :=
          comp_compl_of_shell_one cM' hS2_exK hq1' nS2_q1 ku0 nS2_u0
        by_cases s2w4 : ∃ v, S₂ v ∧ G.adj v D'.w₄
        · obtain ⟨v, hv, vw4⟩ := s2w4
          have nw4S : ¬ S₂ D'.w₄ := fun h => (D'.O_ne_r_w h.last.2.1.1.last).2.2.2.2 rfl
          have sw4 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂)) (single D'.w₄ 1) :=
            ((hM2q'.left (onSet S₂)).trans
              ((D'.send_one_from_comp (Join.in_comp hv (.refl hq2S)) vw4 nw4S).more fun v => by simp only [addBoard, S₂]; omega)).more fun v => by
                simp only [addBoard]; omega
          have w1 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂) ⊞ (single D'.x₄ 2 ⊞ single D'.h₄ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D'.door₄.1 sw4 (LeafFiveProof.can_half_door D'.x₄h₄ D'.h₄w₄)
          have sw1 : Can G (onSet (fun v => Km' v ∧ ¬ S₂ v) ⊞ single D'.x₃ 2) (single D'.w₁ 1) :=
            (((Can.move D'.x₃h₃).left (onSet (fun v => Km' v ∧ ¬ S₂ v))).trans
              ((D'.send_one_from_extra hK_noS2_h3u0 u0w1 (fun h => nw1K h.1)).more fun v => by simp only [addBoard, Km']; omega)).more fun v => by
                simp only [addBoard]; omega
          have w2 : Can G (onSet (fun v => Km' v ∧ ¬ S₂ v) ⊞ single D'.x₃ 2 ⊞ (single b1' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D'.f₁.door.1 sw1 (LeafFiveProof.can_half_door hb1' D'.f₁.hw)
          refine D'.deliver_of_can w1 w2 fun v => ?_
          have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
          have hon1 : onSet S₂ v + onSet (fun v => Km' v ∧ ¬ S₂ v) v ≤ onSet Km' v := by
            by_cases sv : S₂ v; · simp [onSet, sv, sv.last.2.1]
            by_cases kv : Km' v <;> simp [onSet, sv, kv]
          have hon2 : single D'.h₁ 1 v ≤ onSet M1' v := by
            by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
            simp [single, e]
          have hon3 : single D'.h₄ 1 v ≤ onSet R'' v := by
            by_cases e : v = D'.h₄; · subst v; simp [onSet, single, hh4']
            simp [single, e]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        by_cases s2w3 : ∃ v, S₂ v ∧ G.adj v D'.w₃
        · obtain ⟨v, hv, vw3⟩ := s2w3
          have nw3S : ¬ S₂ D'.w₃ := fun h => (D'.O_ne_r_w h.last.2.1.1.last).2.2.2.1 rfl
          have sw3 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂)) (single D'.w₃ 1) :=
            ((hM2q'.left (onSet S₂)).trans
              ((D'.send_one_from_comp (Join.in_comp hv (.refl hq2S)) vw3 nw3S).more fun v => by simp only [addBoard, S₂]; omega)).more fun v => by
                simp only [addBoard]; omega
          have w1 : Can G (onSet S₂ ⊞ (onSet M2' ⊞ D'.P₂) ⊞ (onSet R'' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) (single r 1) :=
            LeafFiveProof.can_join_door D'.door₃.1 sw3 (hRh3'.trans (Can.move D'.h₃w₃))
          have sw1 : Can G (onSet (fun v => Km' v ∧ ¬ S₂ v) ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2)) (single D'.w₁ 1) :=
            ((hM1h'.left (onSet (fun v => Km' v ∧ ¬ S₂ v))).trans
              ((D'.send_one_from_extra hK_noS2_q1u0 u0w1 (fun h => nw1K h.1)).more fun v => by simp only [addBoard, Km']; omega)).more fun v => by
                simp only [addBoard]; omega
          have w2 : Can G (onSet (fun v => Km' v ∧ ¬ S₂ v) ⊞ (onSet (fun v => M1' v ∧ v ≠ D'.h₁) ⊞ single a1' 2) ⊞
              (single b1' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D'.f₁.door.1 sw1 (LeafFiveProof.can_half_door hb1' D'.f₁.hw)
          refine D'.deliver_of_can w1 w2 fun v => ?_
          have hc := D'.cover v; have hcv := hcov' v; have hp := hP1' v
          have hon1 : onSet S₂ v + onSet (fun v => Km' v ∧ ¬ S₂ v) v ≤ onSet Km' v := by
            by_cases sv : S₂ v; · simp [onSet, sv, sv.last.2.1]
            by_cases kv : Km' v <;> simp [onSet, sv, kv]
          have hon2 : onSet (fun v => M1' v ∧ v ≠ D'.h₁) v + single D'.h₁ 1 v ≤ onSet M1' v := by
            by_cases e : v = D'.h₁; · subst v; simp [onSet, single, h1']
            by_cases m : M1' v <;> simp [onSet, single, e, m]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        -- `M2'' := M2' ∪ S₂` exits ONLY `{q1', w₂}` ⇒ shared cut `q1'` with `M1'` ⇒ `D'.trio_h3_eq_cuts`!
        let M2'' : V → Prop := fun v => M2' v ∨ S₂ v
        have sub2'' : ∀ v, M2'' v → D'.K v ∧ ¬ R'' v ∧ v ≠ D'.h₃ := fun v h =>
          h.elim (s2' v) fun j => ⟨j.last.2.1.1, j.last.2.1.2.1, j.last.2.2⟩
        have d12'' : ∀ v, M1' v → ¬ M2'' v := fun v m1 h =>
          h.elim (d12' v m1) fun s2 => s2.last.2.1.2.2.1 m1
        have hq1in'' : D'.K q1' ∧ ¬ R'' q1' ∧ ¬ M1' q1' ∧ ¬ M2'' q1' :=
          ⟨hq1'.1, hq1'.2.1, hq1'.2.2.1, fun h => h.elim hq1'.2.2.2 nS2_q1⟩
        have ex2'' : ∀ a b, M2'' a → G.adj a b → M2'' b ∨ b = q1' ∨ b = D'.w₂ := fun a b ha ab => by
          rcases ha with m2 | s2
          · rcases e2' a b m2 ab with mb | rfl | rfl
            · exact .inl (.inl mb)
            · exact .inl (.inr (.refl hq2S))
            · exact .inr (.inr rfl)
          · by_cases ov : D'.O b
            · have kb : D'.K b := s2.last.2.1.1.tail ab ov
              by_cases rb : R'' b; · exact absurd (Gc'.exitK b a rb (G.symm ab) s2.last.2.1.1 s2.last.2.1.2.1) s2.last.2.2
              by_cases m2b : M2' b; · exact .inl (.inl m2b)
              by_cases m1b : M1' b
              · rcases e1' b a m1b (G.symm ab) with m1a | aq1 | aw1
                · exact absurd m1a s2.last.2.1.2.2.1
                · exact absurd (aq1 ▸ s2) nS2_q1
                · exact absurd aw1 (D'.O_ne_r_w s2.last.2.1.1.last).2.1
              have kmb : Km' b := ⟨kb, rb, m1b, m2b⟩
              by_cases sb : S₂ b; · exact .inl (.inr sb)
              · exact .inr (.inl (hS2_exK a b s2 ab kmb sb))
            · have cz : C b = 0 := (D'.not_O_iff_zero b).1 ov
              rcases D'.only_zero b cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd ab (noR' a s2.last.2.1)
              · exact absurd ab (hS_nw1 a s2.last)
              · exact .inr (.inr rfl)
              · exact absurd ⟨a, s2, ab⟩ s2w3
              · exact absurd ⟨a, s2, ab⟩ s2w4
        have hconnMid'' : ∀ a b, (D'.K a ∧ ¬ R'' a ∧ ¬ M1' a ∧ ¬ M2'' a) → (D'.K b ∧ ¬ R'' b ∧ ¬ M1' b ∧ ¬ M2'' b) →
            Join G (fun v => D'.K v ∧ ¬ R'' v ∧ ¬ M1' v ∧ ¬ M2'' v) a b := fun a b ha hb => by
          have j := comp_compl_of_shell_one cM' hS2_exK
            ⟨ha.1, ha.2.1, ha.2.2.1, fun m => ha.2.2.2 (.inl m)⟩ (fun s => ha.2.2.2 (.inr s))
            ⟨hb.1, hb.2.1, hb.2.2.1, fun m => hb.2.2.2 (.inl m)⟩ (fun s => hb.2.2.2 (.inr s))
          exact j.mono fun v ⟨kv, ns⟩ => ⟨kv.1, kv.2.1, kv.2.2.1, fun h => h.elim kv.2.2.2 ns⟩
        exact D'.trio_h3_eq_cuts j12' jh3' jh4' Gc' hh4' hRh3' hno4' hRnw3'
          s1' sub2'' d12'' h1' (.inl h2') p1' (fun v hv => .inl (p2' v hv)) hq1in'' e1' ex2'' hconnMid''
  have hnoR_mid : ∀ u, K_mid u → ¬ G.adj u r := fun u hu ur => mr ⟨u, hu, ur⟩
  by_cases mw1 : ∃ u, K_mid u ∧ u ≠ q₁ ∧ G.adj u D.w₁
  · exact clear_mid_w1 D j12 jh₃ jh₄ R' M₁ M₂ q₁ q₂ Gcut hh4R hR_to_h3 hno4 hR_nw3 hRcore_nw4
      sub1 sub2 disj12 hh1 hh2 sP1 sP2 hq1 hq2 h13 h23 h12 ex1 ex2 connMid hnoR_mid mw1
  by_cases mw2 : ∃ u, K_mid u ∧ u ≠ q₂ ∧ G.adj u D.w₂
  · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
    have Gcut' : D.swap12.GoodCut6A R' D.h₃ :=
      ⟨fun v rv => (hKeq v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq D.h₃).2 jh₃, Gcut.nc,
       fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
    exact clear_mid_w1 D.swap12 ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄)
      R' M₂ M₁ q₂ q₁ Gcut' hh4R hR_to_h3 hno4 hR_nw3 hRcore_nw4
      (fun v mv => ⟨(hKeq v).2 (sub2 v mv).1, (sub2 v mv).2⟩)
      (fun v mv => ⟨(hKeq v).2 (sub1 v mv).1, (sub1 v mv).2⟩)
      (fun v m2 m1 => disj12 v m1 m2) hh2 hh1 sP2 sP1
      ⟨(hKeq q₂).2 hq2.1, hq2.2.1, hq2.2.2.2, hq2.2.2.1⟩
      ⟨(hKeq q₁).2 hq1.1, hq1.2.1, hq1.2.2.2, hq1.2.2.1⟩ h23 h13 (Ne.symm h12) ex2 ex1
      (fun a b ha hb => (connMid a b ⟨(hKeq a).1 ha.1, ha.2.1, ha.2.2.2, ha.2.2.1⟩
        ⟨(hKeq b).1 hb.1, hb.2.1, hb.2.2.2, hb.2.2.1⟩).mono fun _ h => ⟨(hKeq _).2 h.1, h.2.1, h.2.2.2, h.2.2.1⟩)
      (fun u hu => hnoR_mid u ⟨(hKeq u).1 hu.1, hu.2.1, hu.2.2.2, hu.2.2.1⟩)
      (by obtain ⟨u, hu, uq, uw⟩ := mw2; exact ⟨u, ⟨(hKeq u).2 hu.1, hu.2.1, hu.2.2.2, hu.2.2.1⟩, uq, uw⟩)
  -- Call `c_eq_h3_three_cuts_contradiction` on `D.subGraph` using `R_core`!
  exfalso
  let R_core : V → Prop := fun u => R' u ∧ (u = D.h₄ ∨ Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₃ u ∨
    Join G (fun w => R' w ∧ w ≠ D.h₄) D.x₄ u)
  have hx3_nh4 : D.x₃ ≠ D.h₄ := fun e => by
    have hc := D.cover D.h₄; rw [e] at hc; simp [single] at hc; have := D.ch₄; omega
  have hx4_nh4 : D.x₄ ≠ D.h₄ := fun e => G.irrefl _ (e ▸ D.x₄h₄)
  let rS : {v // D.S v} := ⟨r, D.S_r⟩
  let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
  let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
  let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
  let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
  let q1S : {v // D.S v} := ⟨q₁, .inl hq1.1⟩
  let q2S : {v // D.S v} := ⟨q₂, .inl hq2.1⟩
  let h3S : {v // D.S v} := ⟨D.h₃, .inl jh₃⟩
  let h4S : {v // D.S v} := ⟨D.h₄, .inl jh₄⟩
  let a1S : {v // D.S v} := ⟨a₁, .inl (sub1 a₁ ha1M).1⟩
  let a2S : {v // D.S v} := ⟨a₂, .inl (sub2 a₂ ha2M).1⟩
  let x3S : {v // D.S v} := ⟨D.x₃, .inl (Gcut.sub D.x₃ Gcut.x3)⟩
  let x4S : {v // D.S v} := ⟨D.x₄, .inl (Gcut.sub D.x₄ Gcut.x4)⟩
  have dne : ∀ {x y : {v // D.S v}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
  refine c_eq_h3_three_cuts_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
    (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (q₁ := q1S) (q₂ := q2S)
    (h₃ := h3S) (h₄ := h4S) (a₁ := a1S) (a₂ := a2S) (x₃ := x3S) (x₄ := x4S)
    (U₁ := fun x => M₁ x.1) (U₂ := fun x => M₂ x.1) (R := fun x => R_core x.1)
    (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
    (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
    (dne h12) (dne h13) (dne h23)
    (fun x hx => have h := D.O_ne_r_w (hsubO1 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (hsubO2 x.1 hx); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (hsubOR x.1 hx.1); ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (have h := D.O_ne_r_w hq1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hq1.2.2.1, hq1.2.2.2, fun rc => hq1.2.1 rc.1⟩)
    (have h := D.O_ne_r_w hq2.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hq2.2.2.1, hq2.2.2.2, fun rc => hq2.2.1 rc.1⟩)
    (have h := D.O_ne_r_w D.O_h₃; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2,
      fun m => (sub1 _ m).2.2 rfl, fun m => (sub2 _ m).2.2 rfl, fun rc => Gcut.nc rc.1⟩)
    (fun x => disj12 x.1) (fun x m1 rc => (sub1 x.1 m1).2.1 rc.1) (fun x m2 rc => (sub2 x.1 m2).2.1 rc.1)
    ha1M ha2M ⟨hh4R, .inl rfl⟩ ⟨⟨Gcut.x3, .inr (.inl (.refl ⟨Gcut.x3, hx3_nh4⟩))⟩, dne hx3_nh4⟩
    ⟨⟨Gcut.x4, .inr (.inr (.refl ⟨Gcut.x4, hx4_nh4⟩))⟩, dne hx4_nh4⟩ (dne D.dx₃₄)
    (fun u v hu uv => by rcases ex1 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
    (fun u v hu uv => by rcases ex2 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
    (fun u v hu uh4 uv => by
      have huv : G.adj u.1 v.1 := uv
      have uh4' : u.1 ≠ D.h₄ := fun e => uh4 (Subtype.ext e)
      rcases Gcut.ex_all D u.1 v.1 hu.1 huv with rv | vh3 | vw3 | vw4
      · left
        by_cases vh4 : v.1 = D.h₄
        · exact ⟨rv, .inl vh4⟩
        · exact ⟨rv, hu.2.elim (fun e => absurd e uh4') (fun h => h.elim (fun j => .inr (.inl (j.tail huv ⟨rv, vh4⟩)))
            (fun j => .inr (.inr (j.tail huv ⟨rv, vh4⟩))))⟩
      · exact .inr (Subtype.ext vh3)
      · rw [vw3] at huv; exact absurd huv (hR_nw3 u.1 hu.1)
      · rw [vw4] at huv; exact absurd huv (hRcore_nw4 u.1 hu uh4'))
    (fun v hv => by
      have hvG : G.adj D.h₄ v.1 := hv
      refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at hvG; exact D.h₄_nr hvG,
        fun e => by have h := congrArg Subtype.val e; dsimp only [w1S] at h; rw [h] at hvG; exact D.h₄_nw D.w₁ (.inl rfl) hvG,
        fun e => by have h := congrArg Subtype.val e; dsimp only [w2S] at h; rw [h] at hvG; exact D.h₄_nw D.w₂ (.inr (.inl rfl)) hvG,
        fun e => by have h := congrArg Subtype.val e; dsimp only [q1S] at h; rw [h] at hvG; exact h13 (Gcut.exitK D.h₄ q₁ hh4R hvG hq1.1 hq1.2.1),
        fun e => by have h := congrArg Subtype.val e; dsimp only [q2S] at h; rw [h] at hvG; exact h23 (Gcut.exitK D.h₄ q₂ hh4R hvG hq2.1 hq2.2.1)⟩)
    (fun v hv => by
      have hvG : G.adj q₁ v.1 := hv
      refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at hvG; exact hnoR_mid q₁ q1Mid hvG,
        fun e => by have h := congrArg Subtype.val e; dsimp only [w2S] at h; rw [h] at hvG; exact mw2 ⟨q₁, q1Mid, h12, hvG⟩⟩)
    (fun v hv => by
      have hvG : G.adj q₂ v.1 := hv
      refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at hvG; exact hnoR_mid q₂ q2Mid hvG,
        fun e => by have h := congrArg Subtype.val e; dsimp only [w1S] at h; rw [h] at hvG; exact mw1 ⟨q₂, q2Mid, Ne.symm h12, hvG⟩⟩)
    (fun u v unr unw1 unw2 unw3 unw4 nu1 nu2 nrc uq1 uq2 uv => by
      have huv : G.adj u.1 v.1 := uv
      have ku : D.K u.1 := D.sub_eq_K unr unw1 unw2 unw3 unw4
      by_cases ru : R' u.1
      · refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at huv; exact Gcut.noR u.1 ru huv,
          fun e => by have h := congrArg Subtype.val e; dsimp only [w1S] at h; rw [h] at huv; exact Gcut.no1 u.1 ru huv,
          fun e => by have h := congrArg Subtype.val e; dsimp only [w2S] at h; rw [h] at huv; exact Gcut.no2 u.1 ru huv⟩
      · have kmu : K_mid u.1 := ⟨ku, ru, nu1, nu2⟩
        refine ⟨fun e => by have h := congrArg Subtype.val e; dsimp only [rS] at h; rw [h] at huv; exact hnoR_mid u.1 kmu huv,
          fun e => by have h := congrArg Subtype.val e; dsimp only [w1S] at h; rw [h] at huv; exact mw1 ⟨u.1, kmu, fun eq => uq1 (Subtype.ext eq), huv⟩,
          fun e => by have h := congrArg Subtype.val e; dsimp only [w2S] at h; rw [h] at huv; exact mw2 ⟨u.1, kmu, fun eq => uq2 (Subtype.ext eq), huv⟩⟩)

/-! ## Section 5: `FFHH.case_c_eq_h3` and `FFHH.case_c_eq_h4` -/

/-- Subcase 3B cut extractor: given connected `K_out = K \ R'` with `Join (K_out \ {h₃}) h₁ h₂` and
    `R' ⊞ P₃₄ → h₃ (2)`, either win immediately or extract a connected `M₁ ⊆ K_out \ {h₂, h₃}`
    holding `h₁` and `supp P₁` that exits ONLY `{q₁, w₁}` (`q₁ ∈ K_out \ M₁`). -/
private theorem extract_M1_3B (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R R' : V → Prop} (Gcut0 : D.GoodCut6A R D.h₃)
    (hmax : ∀ R_new c', D.GoodCut6A R_new c' → sites G R_new ≤ sites G R)
    (Gcut : D.GoodCut6A R' D.h₃) (hsubRR : ∀ v, R' v → R v) (hh4R : R' D.h₄)
    (hR_to_h3 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.h₃ 2))
    (j12_out : Join G (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₁ D.h₂) :
    Delivers G C r 2 ∨
    ∃ M : V → Prop, ∃ q : V,
      (∀ v, M v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) ∧
      (∀ a b, M a → M b → Join G M a b) ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
      (D.K q ∧ ¬ R' q ∧ ¬ M q) ∧
      (∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = D.w₁) := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R' v
  let K_out' : V → Prop := fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R' v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R' v
    · have nk : ¬ K_out v := fun h => h.2 rv
      simp [onSet, O, rv, nk, (Gcut.sub v rv).last]
    · by_cases kv : K_out v
      · simp [onSet, O, rv, kv, kv.1.last]
      · simp [onSet, rv, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hP1_sub : ∀ v, 1 ≤ D.P₁ v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃ := fun v hv => by
    have kv : D.K v := D.sP₁_K v hv
    have nrv : ¬ R' v := fun rv => by
      have vh1 : G.adj v D.h₁ := by
        by_cases e1 : v = a₁; · exact e1 ▸ ha₁
        by_cases e2 : v = b₁; · exact e2 ▸ hb₁
        rw [hP₁ v] at hv; simp [single, e1, e2] at hv
      exact D.dh₁₃ (Gcut.exitK v D.h₁ rv vh1 D.K_h₁ Gcut.nh1)
    have nh2 : v ≠ D.h₂ := fun e => by have hc := D.cover D.h₂; rw [e] at hv; simp [onSet, D.f₂.hub] at hc; omega
    have nh3 : v ≠ D.h₃ := fun e => by have hc := D.cover D.h₃; rw [e] at hv; simp [onSet, D.ch₃] at hc; omega
    exact ⟨⟨kv, nrv⟩, nh2, nh3⟩
  have hP2_sub : ∀ v, 1 ≤ D.P₂ v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃ := fun v hv => by
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R' v := fun rv => by
      have vh2 : G.adj v D.h₂ := by
        by_cases e1 : v = a₂; · exact e1 ▸ ha₂
        by_cases e2 : v = b₂; · exact e2 ▸ hb₂
        rw [hP₂ v] at hv; simp [single, e1, e2] at hv
      exact D.dh₂₃ (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2)
    have nh2 : v ≠ D.h₂ := fun e => by have hc := D.cover D.h₂; rw [e] at hv; simp [onSet, D.f₂.hub] at hc; omega
    have nh3 : v ≠ D.h₃ := fun e => by have hc := D.cover D.h₃; rw [e] at hv; simp [onSet, D.ch₃] at hc; omega
    exact ⟨⟨kv, nrv⟩, nh2, nh3⟩
  have ha1K : K_out a₁ ∧ a₁ ≠ D.h₂ ∧ a₁ ≠ D.h₃ := hP1_sub a₁ (by rw [hP₁ a₁]; simp [single]; omega)
  have hb1K : K_out b₁ ∧ b₁ ≠ D.h₂ ∧ b₁ ≠ D.h₃ := hP1_sub b₁ (by rw [hP₁ b₁]; simp [single])
  have ha2K : K_out a₂ ∧ a₂ ≠ D.h₂ ∧ a₂ ≠ D.h₃ := hP2_sub a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2K : K_out b₂ ∧ b₂ ≠ D.h₂ ∧ b₂ ≠ D.h₃ := hP2_sub b₂ (by rw [hP₂ b₂]; simp [single])
  -- Helper: given ANY connected `U ⊆ K_out \ {h₂, h₃}` holding `h₁` and `supp P₁`, with unique `K_out`-exit `q`,
  -- clear `U ~ r, w₄, w₂, w₃` (shrinking if needed) to obtain `M` exiting ONLY `{q', w₁}`!
  have shrink_clear : ∀ (U : V → Prop) (q : V),
      (∀ v, U v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) → (∀ a b, U a → U b → Join G U a b) →
      U D.h₁ → (∀ v, 1 ≤ D.P₁ v → U v) → (∀ v, 1 ≤ D.P₂ v → ¬ U v) →
      K_out q → ¬ U q → (∀ a b, U a → G.adj a b → K_out b → ¬ U b → b = q) →
      Delivers G C r 2 ∨
      ∃ M : V → Prop, ∃ q' : V,
        (∀ v, M v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) ∧
        (∀ a b, M a → M b → Join G M a b) ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
        (D.K q' ∧ ¬ R' q' ∧ ¬ M q') ∧ (∀ u v, M u → G.adj u v → M v ∨ v = q' ∨ v = D.w₁) := by
    intro U q hUsub hUconn hh1U sP1U nP2U hqK nqU hexU
    have hKnoU_conn : ∀ a b, (K_out a ∧ ¬ U a) → (K_out b ∧ ¬ U b) → Join G (fun v => K_out v ∧ ¬ U v) a b :=
      fun a b ha hb => comp_compl_of_shell_one hKout_conn hexU ha.1 ha.2 hb.1 hb.2
    have hh2_noU : K_out D.h₂ ∧ ¬ U D.h₂ := ⟨⟨j12, Gcut.nh2⟩, fun h => (hUsub _ h).2.1 rfl⟩
    have hh3_noU : K_out D.h₃ ∧ ¬ U D.h₃ := ⟨⟨jh₃, Gcut.nc⟩, fun h => (hUsub _ h).2.2 rfl⟩
    have hq_noU : K_out q ∧ ¬ U q := ⟨hqK, nqU⟩
    have w_R_noU : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U v) ⊞ D.P₂)) (single r 1) :=
      ((hR_to_h3.left (onSet (fun v => K_out v ∧ ¬ U v) ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoU_conn D.h₃ D.h₂ hh3_noU hh2_noU)).more fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
    have hcov_U : ∀ v, onSet U v + onSet (fun v => K_out v ∧ ¬ U v) v + onSet R' v ≤ onSet D.O v := fun v => by
      have hkr := hcov_KR v
      have hon : onSet U v + onSet (fun v => K_out v ∧ ¬ U v) v ≤ onSet K_out v := by
        by_cases uv : U v; · simp [onSet, uv, (hUsub v uv).1]
        by_cases kv : K_out v <;> simp [onSet, uv, kv]
      omega
    have ha1U : U a₁ := sP1U a₁ (by rw [hP₁ a₁]; simp [single]; omega)
    have hb1U : U b₁ := sP1U b₁ (by rw [hP₁ b₁]; simp [single])
    -- Step A: Clear `U ~ r` and `U ~ w₄`!
    by_cases ur : ∃ u, U u ∧ G.adj u r
    · obtain ⟨u, hu, u_r⟩ := ur
      have nrU : ¬ U r := fun h => (D.O_ne_r_w (hUsub r h).1.1.last).1 rfl
      have w1 : Can G (onSet U ⊞ D.P₁) (single r 1) :=
        (D.send_one_from_comp (hUconn a₁ u ha1U hu) u_r nrU).more fun v => by
          have hp := hP₁ v; simp only [addBoard]; omega
      exact .inl (D.deliver_of_can w1 w_R_noU fun v => by
        have hc := D.cover v; have hcv := hcov_U v; unfold FFHH.O at hcv; simp only [addBoard]; omega)
    by_cases uw4 : ∃ u, U u ∧ G.adj u D.w₄
    · obtain ⟨u, hu, u_w4⟩ := uw4
      have nw4U : ¬ U D.w₄ := fun h => (D.O_ne_r_w (hUsub _ h).1.1.last).2.2.2.2 rfl
      have s1 : Can G (onSet U ⊞ D.P₁) (single D.w₄ 1) :=
        (D.send_one_from_comp (hUconn a₁ u ha1U hu) u_w4 nw4U).more fun v => by
          have hp := hP₁ v; simp only [addBoard]; omega
      have w1 : Can G (onSet U ⊞ D.P₁ ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 s1 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      have w2 : Can G (single D.x₃ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U v) ⊞ D.P₂)) (single r 1) :=
        (((Can.move D.x₃h₃).left (onSet (fun v => K_out v ∧ ¬ U v) ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoU_conn D.h₃ D.h₂ hh3_noU hh2_noU)).more fun v => by
            simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      refine .inl (D.deliver_of_can w1 w2 fun v => ?_)
      have hc := D.cover v; have hcv := hcov_U v
      have hh4 : single D.h₄ 1 v ≤ onSet R' v := by
        by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
        simp [single, e]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    -- Step B: Clear `U ~ w₂` via `menger2_cut_or_flow` on `U` to `{q, w₂}`!
    have hU_hit_q : ∃ z, U z ∧ G.adj z q := by
      obtain ⟨z, jz, zq⟩ := reach_unique_shell hKout_conn (fun v uv => (hUsub v uv).1) hh1U hqK nqU hexU
      exact ⟨z, jz.last, zq⟩
    have hstepB : Delivers G C r 2 ∨
        ∃ U₁ : V → Prop, ∃ q₁ : V,
          (∀ v, U₁ v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) ∧ (∀ a b, U₁ a → U₁ b → Join G U₁ a b) ∧
          U₁ D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → U₁ v) ∧ (∀ v, 1 ≤ D.P₂ v → ¬ U₁ v) ∧
          (∀ u, U₁ u → ¬ G.adj u r) ∧ (∀ u, U₁ u → ¬ G.adj u D.w₄) ∧ (∀ u, U₁ u → ¬ G.adj u D.w₂) ∧
          K_out q₁ ∧ ¬ U₁ q₁ ∧ (∀ a b, U₁ a → G.adj a b → K_out b → ¬ U₁ b → b = q₁) := by
      rcases D.menger2_cut_or_flow hUconn hU_hit_q D.f₁.four D.f₁.even sP1U (D.O_ne_r_w hqK.1.last).2.2.1 nqU
          (fun h => (D.O_ne_r_w (hUsub _ h).1.1.last).2.2.1 rfl) with hflow | ⟨M₁, q₁, subM, sPM, noW2, hq1_c, hexM, hitM⟩
      · left
        -- Flow `(q (1), w₂ (1))`!
        have s_h2_to_h3 : ∀ (A : V → Prop), (∀ v, A v → K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) →
            (∀ a b, (A a ∨ a = D.h₂ ∨ a = D.h₃) → (A b ∨ b = D.h₂ ∨ b = D.h₃) →
              Join G (fun v => A v ∨ v = D.h₂ ∨ v = D.h₃) a b) →
            Can G (single D.h₂ 2 ⊞ onSet A ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
          intro A hAsub hAconn
          obtain ⟨p, jp, ph2⟩ := (hAconn D.h₃ D.h₂ (.inr (.inr rfl)) (.inr (.inl rfl))).hit_first D.dh₂₃.symm
          have s3 : Can G (single D.h₂ 2 ⊞ onSet A) (single D.h₃ 1) := by
            by_cases ph3 : p = D.h₃
            · subst p; exact (Can.move (G.symm ph2)).more fun v => by simp only [addBoard]; omega
            · obtain ⟨p', jp', p'h3⟩ := jp.symm.hit_first ph3
              have jp'' : Join G A p p' := jp'.mono fun x ⟨hx, xh3⟩ => hx.1.elim id (fun h => h.elim (fun e => absurd e hx.2) (fun e => absurd e xh3))
              exact (((Can.move (G.symm ph2)).left (onSet A)).trans
                ((D.send_one_from_extra jp'' p'h3 (fun h => (hAsub _ h).2.2.2 rfl)).more fun v => by simp only [addBoard]; omega)).more fun v => by
                  simp only [addBoard]; omega
          exact ((((s3.left (single D.h₃ 1)).add hR_to_h3).less (U := single D.h₃ 4) fun v => by
            by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)).more fun v => by
              simp only [addBoard]; omega
        -- Send `q (1)` + `a₂ (2)` + `onSet (K_out \ U \ {h₂})` + `R'` → `r (1)`, leaving `w₂ (1) + b₂, h₂` for first delivery!
        have hwin_all : Can G (onSet U ⊞ D.P₁ ⊞ (single b₂ 2 ⊞ single D.h₂ 1) ⊞
            (single a₂ 2 ⊞ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))) (single r 2) := by
          have w1_step : Can G (single D.w₂ 1 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 (Can.refl _) (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          have w2_step : Can G (single q 1 ⊞ single a₂ 2 ⊞ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) ⊞
              (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
            by_cases qh2 : q = D.h₂
            · subst q
              have hcon : ∀ a b, ((K_out a ∧ ¬ U a ∧ a ≠ D.h₂ ∧ a ≠ D.h₃) ∨ a = D.h₂ ∨ a = D.h₃) →
                  ((K_out b ∧ ¬ U b ∧ b ≠ D.h₂ ∧ b ≠ D.h₃) ∨ b = D.h₂ ∨ b = D.h₃) →
                  Join G (fun v => (K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) ∨ v = D.h₂ ∨ v = D.h₃) a b := fun a b ha hb =>
                (hKnoU_conn a b (ha.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => h.elim (fun e => e ▸ hh2_noU) (fun e => e ▸ hh3_noU)))
                  (hb.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => h.elim (fun e => e ▸ hh2_noU) (fun e => e ▸ hh3_noU)))).mono fun v hv => by
                    by_cases e2 : v = D.h₂; exact .inr (.inl e2)
                    by_cases e3 : v = D.h₃; exact .inr (.inr e3)
                    exact .inl ⟨hv.1, hv.2, e2, e3⟩
              have hstep := s_h2_to_h3 (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) (fun _ h => h) hcon
              have h2make : Can G (single D.h₂ 1 ⊞ single a₂ 2) (single D.h₂ 2) :=
                (((Can.move ha₂).left (single D.h₂ 1)).less fun v => by by_cases e : v = D.h₂ <;> simp [addBoard, single, e]).more fun v => by
                  simp only [addBoard]; omega
              refine (((h2make.left (onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) ⊞ single D.h₃ 1 ⊞
                (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans (hstep.more fun v => by simp only [addBoard]; omega)).more fun v => ?_)
              have hon : onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤
                  onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v := by
                by_cases e : v = D.h₃; · subst v; simp [onSet, single, hh3_noU, D.dh₂₃.symm]
                by_cases k : K_out v ∧ ¬ U v ∧ v ≠ D.h₂ <;> simp [onSet, single, e, k]
              simp only [addBoard]; omega
            · by_cases jqh3 : Join G (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) q D.h₃
              · have sq_h3 : Can G (single q 1 ⊞ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) ⊞ single D.h₃ 1) (single D.h₃ 2) := by
                  by_cases qh3 : q = D.h₃
                  · subst q; exact (Can.refl _).less fun v => by by_cases e : v = D.h₃ <;> simp [addBoard, single, e]
                  · obtain ⟨p, jp, ph3⟩ := jqh3.hit_first qh3
                    have jp' : Join G (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) q p :=
                      jp.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
                    exact (((D.send_one_from_extra jp' ph3 (fun h => h.2.2.2 rfl)).left (single D.h₃ 1)).less fun v => by
                      by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).more fun v => by simp only [addBoard]; omega
                refine (((sq_h3.add hR_to_h3).less (U := single D.h₃ 4) fun v => by
                  by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)).more fun v => ?_
                have hon : onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤
                    onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v := by
                  by_cases e : v = D.h₃; · subst v; simp [onSet, single, hh3_noU, D.dh₂₃.symm]
                  by_cases k : K_out v ∧ ¬ U v ∧ v ≠ D.h₂ <;> simp [onSet, single, e, k]
                simp only [addBoard]; omega
              · -- `h₂` separates `q` from `h₃` in `K_out \ U`!
                let Cq : V → Prop := Join G (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) q
                let A : V → Prop := fun v => K_out v ∧ ¬ U v ∧ ¬ Cq v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃
                have nCqh2 : ¬ Cq D.h₂ := fun j => j.last.2.2 rfl
                have nCqh3 : ¬ Cq D.h₃ := jqh3
                have hexCq : ∀ a b, Cq a → G.adj a b → (K_out b ∧ ¬ U b) → ¬ Cq b → b = D.h₂ := fun a b ha ab kb ncb =>
                  Classical.byContradiction fun bh2 => ncb (ha.tail ab ⟨kb.1, kb.2, bh2⟩)
                obtain ⟨z, jz, zh2⟩ := reach_unique_shell hKnoU_conn (M := Cq) (fun _ h => ⟨h.last.1, h.last.2.1⟩)
                  (Join.refl ⟨hqK, nqU, qh2⟩) hh2_noU nCqh2 hexCq
                have sq_h2 : Can G (onSet Cq ⊞ single q 1) (single D.h₂ 1) := D.send_one_from_extra jz zh2 nCqh2
                have h2make : Can G (onSet Cq ⊞ single q 1 ⊞ single a₂ 2) (single D.h₂ 2) :=
                  (sq_h2.add (Can.move ha₂)).less fun v => by by_cases e : v = D.h₂ <;> simp [addBoard, single, e]
                have hAconn : ∀ a b, (A a ∨ a = D.h₂ ∨ a = D.h₃) → (A b ∨ b = D.h₂ ∨ b = D.h₃) →
                    Join G (fun v => A v ∨ v = D.h₂ ∨ v = D.h₃) a b := fun a b ha hb => by
                  have h1 : K_out a ∧ ¬ U a ∧ ¬ Cq a := ha.elim (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
                    (fun h => h.elim (fun e => e ▸ ⟨hh2_noU.1, hh2_noU.2, nCqh2⟩) (fun e => e ▸ ⟨hh3_noU.1, hh3_noU.2, nCqh3⟩))
                  have h2 : K_out b ∧ ¬ U b ∧ ¬ Cq b := hb.elim (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
                    (fun h => h.elim (fun e => e ▸ ⟨hh2_noU.1, hh2_noU.2, nCqh2⟩) (fun e => e ▸ ⟨hh3_noU.1, hh3_noU.2, nCqh3⟩))
                  exact (comp_compl_of_shell_one hKnoU_conn hexCq ⟨h1.1, h1.2.1⟩ h1.2.2 ⟨h2.1, h2.2.1⟩ h2.2.2).mono fun v ⟨kv, ncq⟩ => by
                    by_cases e2 : v = D.h₂; exact .inr (.inl e2)
                    by_cases e3 : v = D.h₃; exact .inr (.inr e3)
                    exact .inl ⟨kv.1, kv.2, ncq, e2, e3⟩
                have hstep := s_h2_to_h3 A (fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩) hAconn
                refine ((h2make.left (onSet A ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans
                  (hstep.more fun v => by simp only [addBoard]; omega)).more fun v => ?_
                have hon : onSet Cq v + onSet A v + single D.h₃ 1 v ≤ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v := by
                  by_cases e : v = D.h₃
                  · subst v; simp [onSet, single, A, nCqh3, hh3_noU, D.dh₂₃.symm]
                  · by_cases cq : Cq v; · simp [onSet, single, A, e, cq, cq.last]
                    by_cases av : A v; · simp [onSet, single, e, cq, av, av.1, av.2.1, av.2.2.2.1]
                    simp [onSet, single, e, cq, av]
                simp only [addBoard]; omega
          exact (((hflow.left ((single b₂ 2 ⊞ single D.h₂ 1) ⊞
            (single a₂ 2 ⊞ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)))).trans
            (((w1_step.add w2_step).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by simp only [addBoard]; omega)).more fun v => by
              simp only [addBoard]; omega)
        refine Can.deliver.1 (hwin_all.more fun v => ?_)
        have hc := D.cover v; have hcv := hcov_U v; have hp := hP₂ v
        have hon : single D.h₂ 1 v + onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v ≤ onSet (fun v => K_out v ∧ ¬ U v) v := by
          by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2_noU]
          by_cases k : K_out v ∧ ¬ U v <;> simp [onSet, single, e, k]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
      · -- Cut `(M₁, q₁)` inside `U`: check `M₁ D.h₁`, then shrink to `Comp(M₁, h₁)`!
        by_cases hh1M : M₁ D.h₁
        · right
          let U₁ : V → Prop := Join G M₁ D.h₁
          have hU1sub : ∀ v, U₁ v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃ := fun v j => hUsub v (subM v j.last)
          have hq1K : K_out q₁ := hq1_c.elim (fun e => e ▸ hqK) (fun h => (hUsub _ h.1).1)
          have nq1M : ¬ M₁ q₁ := hq1_c.elim (fun e => fun hm => nqU (e ▸ subM _ hm)) (fun h => h.2)
          have hexU1 : ∀ a b, U₁ a → G.adj a b → K_out b → ¬ U₁ b → b = q₁ := fun a b ha ab kb nb => by
            have nmb : ¬ M₁ b := fun mb => nb (ha.tail ab mb)
            by_cases ub : U b
            · exact hexM a b ha.last ab (.inl ub) nmb
            · have bq : b = q := hexU a b (subM a ha.last) ab kb ub
              exact hexM a b ha.last ab (.inr bq) nmb
          refine ⟨U₁, q₁, hU1sub, fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha, .refl hh1M,
            fun v hv => by
              have vh1 : G.adj v D.h₁ := by
                by_cases e1 : v = a₁; · exact e1 ▸ ha₁
                by_cases e2 : v = b₁; · exact e2 ▸ hb₁
                rw [hP₁ v] at hv; simp [single, e1, e2] at hv
              exact (Join.refl hh1M).tail (G.symm vh1) (sPM v hv),
            fun v hv hu => nP2U v hv (subM v hu.last),
            fun u hu => fun h => ur ⟨u, subM u hu.last, h⟩,
            fun u hu => fun h => uw4 ⟨u, subM u hu.last, h⟩,
            fun u hu => noW2 u hu.last, hq1K, fun j => nq1M j.last, hexU1⟩
        · -- `h₁ ∉ M₁` ⇒ `q₁ = h₁` ⇒ `A₁ := Join G M₁ a₁` hits `w₁` (`cutless_of_two`) ⇒ `M₁ ⊞ P₁ ⊞ E h₁ → w₁ (2)` + `w_R_noU`!
          left
          have hq1_eq : q₁ = D.h₁ := (hexM a₁ D.h₁ (sPM a₁ (by rw [hP₁ a₁]; simp [single]; omega)) ha₁ (.inl hh1U) hh1M).symm
          let A₁ : V → Prop := Join G M₁ a₁
          have ha1M : M₁ a₁ := sPM a₁ (by rw [hP₁ a₁]; simp [single]; omega)
          have nrA : ¬ A₁ r := fun j => (D.O_ne_r_w (hUsub r (subM r j.last)).1.1.last).1 rfl
          have h1r : D.h₁ ≠ r := (D.O_ne_r_w D.O_h₁).1
          obtain ⟨u, z, hu, nz, uz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ h1r ⟨a₁, .refl ha1M⟩ nrA (fun _ _ => id)
          have hzw13 : z = D.w₁ ∨ z = D.w₃ := by
            by_cases oz : D.O z
            · have kz : D.K z := (hUsub u (subM u hu.last)).1.1.tail uz oz
              by_cases rz : R' z
              · exact absurd (Gcut.exitK z u rz (G.symm uz) (hUsub u (subM u hu.last)).1.1 (hUsub u (subM u hu.last)).1.2)
                  (hUsub u (subM u hu.last)).2.2
              have nzm : ¬ M₁ z := fun mz => nz (hu.tail uz mz)
              by_cases uz' : U z
              · exact absurd (hq1_eq ▸ hexM u z hu.last uz (.inl uz') nzm) zh1
              · have zq : z = q := hexU u z (subM u hu.last) uz ⟨kz, rz⟩ uz'
                exact absurd (hq1_eq ▸ hexM u z hu.last uz (.inr zq) nzm) zh1
            · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
              rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd ⟨u, subM u hu.last, uz⟩ ur
              · exact .inl rfl
              · exact absurd uz (noW2 u hu.last)
              · exact .inr rfl
              · exact absurd ⟨u, subM u hu.last, uz⟩ uw4
          rcases hzw13 with rfl | rfl
          · have nw1A : ¬ A₁ D.w₁ := fun j => (D.O_ne_r_w (hUsub _ (subM _ j.last)).1.1.last).2.1 rfl
            have s1 : Can G (onSet A₁ ⊞ single a₁ 2) (single D.w₁ 1) :=
              D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) uz nw1A
            have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
            refine D.deliver_of_can w1 w_R_noU fun v => ?_
            have hc := D.cover v; have hcv := hcov_U v; have hp := hP₁ v
            have hon : onSet A₁ v + single D.h₁ 1 v ≤ onSet U v := by
              by_cases e : v = D.h₁
              · subst v; have na : ¬ A₁ D.h₁ := fun j => hh1M j.last
                simp [onSet, single, na, hh1U]
              · by_cases av : A₁ v; · simp [onSet, single, e, av, subM v av.last]
                simp [onSet, single, e, av]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
          · have nw3A : ¬ A₁ D.w₃ := fun j => (D.O_ne_r_w (hUsub _ (subM _ j.last)).1.1.last).2.2.2.1 rfl
            have s1 : Can G (onSet A₁ ⊞ single a₁ 2) (single D.w₃ 1) :=
              D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) uz nw3A
            have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
              LeafFiveProof.can_join_door D.door₃.1 s1 (hR_to_h3.trans (Can.move D.h₃w₃))
            have hexM1K : ∀ a b, M₁ a → G.adj a b → K_out b → ¬ M₁ b → b = D.h₁ := fun a b ma ab kb nmb => by
              by_cases ub : U b
              · exact hq1_eq ▸ hexM a b ma ab (.inl ub) nmb
              · exact hq1_eq ▸ hexM a b ma ab (.inr (hexU a b (subM a ma) ab kb ub)) nmb
            have j12_noM : Join G (fun v => K_out v ∧ ¬ M₁ v) D.h₁ D.h₂ :=
              comp_compl_of_shell_one hKout_conn hexM1K ⟨D.K_h₁, Gcut.nh1⟩ hh1M ⟨j12, Gcut.nh2⟩ (fun h => (hUsub _ (subM _ h)).2.1 rfl)
            have w2 : Can G (single b₁ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ M₁ v) ⊞ D.P₂)) (single r 1) :=
              (((Can.move hb₁).left (onSet (fun v => K_out v ∧ ¬ M₁ v) ⊞ D.P₂)).trans
                ((LeafFiveProof.full_win_with_extra D.f₂ j12_noM).more fun v => by simp only [addBoard]; omega)).more fun v => by
                  simp only [addBoard]; omega
            refine D.deliver_of_can w1 w2 fun v => ?_
            have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₁ v
            have hon : onSet A₁ v + onSet (fun v => K_out v ∧ ¬ M₁ v) v ≤ onSet K_out v := by
              by_cases av : A₁ v
              · have mv : M₁ v := av.last; simp [onSet, av, mv, (hUsub v (subM v mv)).1]
              · by_cases kv : K_out v ∧ ¬ M₁ v; · simp [onSet, av, kv, kv.1]
                simp [onSet, av, kv]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
    -- Step C: Clear `U₁ ~ w₃` via `menger2_cut_or_flow` on `U₁` to `{q₁, w₃}`!
    rcases hstepB with hwin | ⟨U₁, q₁, hU1sub, hU1conn, hh1U1, sP1U1, nP2U1, noR1, noW41, noW21, hq1K, nq1U1, hexU1⟩
    · exact .inl hwin
    have hKnoU1_conn : ∀ a b, (K_out a ∧ ¬ U₁ a) → (K_out b ∧ ¬ U₁ b) → Join G (fun v => K_out v ∧ ¬ U₁ v) a b :=
      fun a b ha hb => comp_compl_of_shell_one hKout_conn hexU1 ha.1 ha.2 hb.1 hb.2
    have hh2_noU1 : K_out D.h₂ ∧ ¬ U₁ D.h₂ := ⟨⟨j12, Gcut.nh2⟩, fun h => (hU1sub _ h).2.1 rfl⟩
    have hh3_noU1 : K_out D.h₃ ∧ ¬ U₁ D.h₃ := ⟨⟨jh₃, Gcut.nc⟩, fun h => (hU1sub _ h).2.2 rfl⟩
    have hq1_noU1 : K_out q₁ ∧ ¬ U₁ q₁ := ⟨hq1K, nq1U1⟩
    have hcov_U1 : ∀ v, onSet U₁ v + onSet (fun v => K_out v ∧ ¬ U₁ v) v + onSet R' v ≤ onSet D.O v := fun v => by
      have hkr := hcov_KR v
      have hon : onSet U₁ v + onSet (fun v => K_out v ∧ ¬ U₁ v) v ≤ onSet K_out v := by
        by_cases uv : U₁ v; · simp [onSet, uv, (hU1sub v uv).1]
        by_cases kv : K_out v <;> simp [onSet, uv, kv]
      omega
    have hU1_hit_q1 : ∃ z, U₁ z ∧ G.adj z q₁ := by
      obtain ⟨z, jz, zq⟩ := reach_unique_shell hKout_conn (fun v uv => (hU1sub v uv).1) hh1U1 hq1K nq1U1 hexU1
      exact ⟨z, jz.last, zq⟩
    rcases D.menger2_cut_or_flow hU1conn hU1_hit_q1 D.f₁.four D.f₁.even sP1U1 (D.O_ne_r_w hq1K.1.last).2.2.2.1 nq1U1
        (fun h => (D.O_ne_r_w (hU1sub _ h).1.1.last).2.2.2.1 rfl) with hflow | ⟨M₂, q₂, subM, sPM, noW3, hq2_c, hexM, hitM⟩
    · left
      have w1_step : Can G (single D.w₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) (hR_to_h3.trans (Can.move D.h₃w₃))
      have w2_step : Can G (single q₁ 1 ⊞ (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D.f₂ (hKnoU1_conn q₁ D.h₂ hq1_noU1 hh2_noU1)).more fun v => by
          simp only [addBoard]; omega
      refine Can.deliver.1 ((((hflow.left ((onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞
          (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂))).trans
          (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega))).more fun v => ?_)
      have hc := D.cover v; have hcv := hcov_U1 v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    · by_cases hh1M : M₂ D.h₁
      · right
        let M : V → Prop := Join G M₂ D.h₁
        have hMsub : ∀ v, M v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃ := fun v j =>
          have h := hU1sub v (subM v j.last); ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
        have hq2K : K_out q₂ := hq2_c.elim (fun e => e ▸ hq1K) (fun h => (hU1sub _ h.1).1)
        have nq2M : ¬ M₂ q₂ := hq2_c.elim (fun e => fun hm => nq1U1 (e ▸ subM _ hm)) (fun h => h.2)
        have exM_all : ∀ u v, M u → G.adj u v → M v ∨ v = q₂ ∨ v = D.w₁ := fun u v hu uv => by
          by_cases ov : D.O v
          · have kv : D.K v := (hMsub u hu).1.tail uv ov
            by_cases rv : R' v
            · exact absurd (Gcut.exitK v u rv (G.symm uv) (hMsub u hu).1 (hMsub u hu).2.1) (hMsub u hu).2.2.2
            by_cases mv : M₂ v; · exact .inl (hu.tail uv mv)
            by_cases u1v : U₁ v; · exact .inr (.inl (hexM u v hu.last uv (.inl u1v) mv))
            have vq1 : v = q₁ := hexU1 u v (subM u hu.last) uv ⟨kv, rv⟩ u1v
            exact .inr (.inl (hexM u v hu.last uv (.inr vq1) mv))
          · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
            rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
            · exact absurd uv (noR1 u (subM u hu.last))
            · exact .inr (.inr rfl)
            · exact absurd uv (noW21 u (subM u hu.last))
            · exact absurd uv (noW3 u hu.last)
            · exact absurd uv (noW41 u (subM u hu.last))
        exact ⟨M, q₂, hMsub, fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha, .refl hh1M,
          fun v hv => by
            have vh1 : G.adj v D.h₁ := by
              by_cases e1 : v = a₁; · exact e1 ▸ ha₁
              by_cases e2 : v = b₁; · exact e2 ▸ hb₁
              rw [hP₁ v] at hv; simp [single, e1, e2] at hv
            exact (Join.refl hh1M).tail (G.symm vh1) (sPM v hv),
          ⟨hq2K.1, hq2K.2, fun j => nq2M j.last⟩, exM_all⟩
      · -- `h₁ ∉ M₂` ⇒ `q₂ = h₁` ⇒ `A₁ := Join G M₂ a₁` misses `r, w₂, w₃, w₄` ⇒ MUST hit `w₁` (`cutless_of_two`)!
        left
        have hq2_eq : q₂ = D.h₁ := (hexM a₁ D.h₁ (sPM a₁ (by rw [hP₁ a₁]; simp [single]; omega)) ha₁ (.inl hh1U1) hh1M).symm
        let A₁ : V → Prop := Join G M₂ a₁
        have ha1M : M₂ a₁ := sPM a₁ (by rw [hP₁ a₁]; simp [single]; omega)
        have nrA : ¬ A₁ r := fun j => (D.O_ne_r_w (hU1sub r (subM r j.last)).1.1.last).1 rfl
        have h1r : D.h₁ ≠ r := (D.O_ne_r_w D.O_h₁).1
        obtain ⟨u, z, hu, nz, uz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ h1r ⟨a₁, .refl ha1M⟩ nrA (fun _ _ => id)
        have hzw1 : z = D.w₁ := by
          by_cases oz : D.O z
          · have kz : D.K z := (hU1sub u (subM u hu.last)).1.1.tail uz oz
            by_cases rz : R' z
            · exact absurd (Gcut.exitK z u rz (G.symm uz) (hU1sub u (subM u hu.last)).1.1 (hU1sub u (subM u hu.last)).1.2)
                (hU1sub u (subM u hu.last)).2.2
            have nzm : ¬ M₂ z := fun mz => nz (hu.tail uz mz)
            by_cases u1z : U₁ z
            · exact absurd (hq2_eq ▸ hexM u z hu.last uz (.inl u1z) nzm) zh1
            · have zq : z = q₁ := hexU1 u z (subM u hu.last) uz ⟨kz, rz⟩ u1z
              exact absurd (hq2_eq ▸ hexM u z hu.last uz (.inr zq) nzm) zh1
          · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
            rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
            · exact absurd uz (noR1 u (subM u hu.last))
            · rfl
            · exact absurd uz (noW21 u (subM u hu.last))
            · exact absurd uz (noW3 u hu.last)
            · exact absurd uz (noW41 u (subM u hu.last))
        have nw1A : ¬ A₁ D.w₁ := fun j => (D.O_ne_r_w (hU1sub _ (subM _ j.last)).1.1.last).2.1 rfl
        have s1 : Can G (onSet A₁ ⊞ single a₁ 2) (single D.w₁ 1) :=
          D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) (hzw1 ▸ uz) nw1A
        have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
        have w2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)) (single r 1) :=
          ((hR_to_h3.left (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoU1_conn D.h₃ D.h₂ hh3_noU1 hh2_noU1)).more fun v => by
              by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov_U1 v; have hp := hP₁ v
        have hon : onSet A₁ v + single D.h₁ 1 v ≤ onSet U₁ v := by
          by_cases e : v = D.h₁
          · subst v; have na : ¬ A₁ D.h₁ := fun j => hh1M j.last
            simp [onSet, single, na, hh1U1]
          · by_cases av : A₁ v; · simp [onSet, single, e, av, subM v av.last]
            simp [onSet, single, e, av]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
  -- Now run `menger_cap (k = 4)` on `K_out`: `Pass := K_out \ {h₂, h₃}`, `Sink := {h₂ (3), h₃ (1)}`!
  let Pass : V → Prop := fun v => K_out v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃
  let Sink : V → Prop := fun v => v = D.h₂ ∨ v = D.h₃
  let cs : V → Nat := fun v => if v = D.h₂ then 3 else 1
  let sup : V → Nat := fun v => D.P₁ v / 2 + D.P₂ v / 2
  have hsup4 : total G.verts sup = 4 := by
    have h1 := D.full_half_four D.f₁; have h2 := D.full_half_four D.f₂
    unfold mass at h1 h2; dsimp only [sup]; rw [total_add]; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have p1z : D.P₁ v = 0 := Classical.byContradiction fun h =>
      have hp := hP1_sub v (by omega); hs.elim hp.2.1 hp.2.2
    have p2z : D.P₂ v = 0 := Classical.byContradiction fun h =>
      have hp := hP2_sub v (by omega); hs.elim hp.2.1 hp.2.2
    simp [sup, p1z, p2z]
  have hB : ∀ v, ¬ Sink v → (@ite _ (Pass v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤ (onSet Pass ⊞ D.P₁ ⊞ D.P₂) v := fun v _ => by
    have e1 := D.f₁.even v; have e2 := D.f₂.even v
    by_cases pv : Pass v <;> simp [addBoard, onSet, sup, pv] <;> omega
  rcases menger_cap (G := G) sup cs Pass Sink 4 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
  · left
    have hcan := can_of_menger_cap (B := onSet Pass ⊞ D.P₁ ⊞ D.P₂) adj stop bal hB
    have hsum : into G m D.h₂ + into G m D.h₃ = 4 := by
      have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => (if v = D.h₂ then into G m D.h₂ else 0) + (if v = D.h₃ then into G m D.h₃ else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = D.h₂; · subst v; simp [Sink, D.dh₂₃]
          by_cases e2 : v = D.h₃; · subst v; simp [Sink, e1]
          simp [Sink, e1, e2]
      have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 4 :=
        (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
      rw [eq2, total_add, total_ite_eq G.nodup (G.complete D.h₂), total_ite_eq G.nodup (G.complete D.h₃)] at hit'
      exact hit'
    have c1 : into G m D.h₂ ≤ 3 := by simpa [cs] using cap D.h₂ (.inl rfl)
    have c2 : into G m D.h₃ ≤ 1 := by simpa [cs, D.dh₂₃.symm] using cap D.h₃ (.inr rfl)
    have h31 : Can G (onSet Pass ⊞ D.P₁ ⊞ D.P₂) (single D.h₂ 3 ⊞ single D.h₃ 1) := hcan.less fun v => by
      by_cases e1 : v = D.h₂; · subst v; simp [Sink, addBoard, single, D.dh₂₃]; omega
      by_cases e2 : v = D.h₃; · subst v; simp [Sink, addBoard, single, e1]; omega
      simp [addBoard, single, e1, e2]
    have w12 : Can G ((single D.h₂ 3 ⊞ single D.h₃ 1) ⊞ (single D.h₂ 1 ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))) (single r 2) := by
      have p1 : Can G (single D.h₂ 3 ⊞ single D.h₂ 1) (single r 1) :=
        ((Can.refl _).less fun v => by by_cases e : v = D.h₂ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₂.hw D.f₂.door.1)
      have p2 : Can G (single D.h₃ 1 ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        (((hR_to_h3.left (single D.h₃ 1 ⊞ single D.h₃ 1)).less (U := single D.h₃ 4) fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)).more fun v => by
            simp only [addBoard]; omega
      exact ((p1.add p2).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
        simp only [addBoard]; omega
    refine Can.deliver.1 (((h31.left (single D.h₂ 1 ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans
      (w12.more fun v => by simp only [addBoard]; omega)).more fun v => ?_)
    have hc := D.cover v; have hkr := hcov_KR v
    have hon : onSet Pass v + single D.h₂ 1 v + single D.h₃ 1 v ≤ onSet K_out v := by
      by_cases e2 : v = D.h₂; · subst v; simp [onSet, single, K_out, Pass, j12, Gcut.nh2, D.dh₂₃]
      by_cases e3 : v = D.h₃; · subst v; simp [onSet, single, K_out, Pass, jh₃, Gcut.nc, e2]
      by_cases kv : K_out v <;> simp [onSet, single, Pass, e2, e3, kv]
    unfold FFHH.O at hkr; simp only [addBoard]; omega
  · -- Cut `M := S₀ ∩ Pass`: `sup_out + Shell(Pass, M) + 3*(M ~ h₂) + (M ~ h₃) ≤ 3`!
    let M : V → Prop := fun v => S₀ v ∧ Pass v
    have hcut : total G.verts (fun v => if ¬ M v then sup v else 0) +
        sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
        (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) +
        (if ∃ a, M a ∧ G.adj a D.h₃ then 1 else 0) ≤ 3 := by
      have hsup : total G.verts (fun v => if ¬ M v then sup v else 0) =
          total G.verts (fun v => if ¬ S₀ v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases pv : Pass v; · by_cases sv : S₀ v <;> simp [M, sv, pv]
          · have p1z : D.P₁ v = 0 := Classical.byContradiction fun h => pv (hP1_sub v (by omega))
            have p2z : D.P₂ v = 0 := Classical.byContradiction fun h => pv (hP2_sub v (by omega))
            simp [sup, p1z, p2z]
      have eq_rhs : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) + (if ∃ a, M a ∧ G.adj a D.h₃ then 1 else 0) =
          total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = D.h₂ then (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) else 0) +
            (if w = D.h₃ then (if ∃ a, M a ∧ G.adj a D.h₃ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_ite_eq G.nodup (G.complete D.h₂), total_ite_eq G.nodup (G.complete D.h₃)]
        unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w <;> simp [h]
      have le_cut : total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = D.h₂ then (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) else 0) +
            (if w = D.h₃ then (if ∃ a, M a ∧ G.adj a D.h₃ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        by_cases wh2 : w = D.h₂
        · subst w; have nrs : ¬ S₀ D.h₂ := fun h => subS D.h₂ h (.inl rfl)
          simp only [Pass, ne_eq, not_true_eq_false, false_and, and_false, D.dh₂₃, if_false, ite_true]
          by_cases ex : ∃ a, M a ∧ G.adj a D.h₂
          · obtain ⟨a, ha, ah⟩ := ex
            have ex' : ∃ a, M a ∧ G.adj a D.h₂ := ⟨a, ha, ah⟩
            have h2 : ¬ S₀ D.h₂ ∧ ∃ u, S₀ u ∧ G.adj u D.h₂ := ⟨nrs, a, ha.1, ah⟩
            have hs : Sink D.h₂ := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs, ite_true]; omega
          · simp only [if_neg ex]; omega
        · by_cases wh3 : w = D.h₃
          · subst w; have nrs : ¬ S₀ D.h₃ := fun h => subS D.h₃ h (.inr rfl)
            simp only [Pass, ne_eq, not_true_eq_false, false_and, and_false, wh2, if_false, ite_true]
            by_cases ex : ∃ a, M a ∧ G.adj a D.h₃
            · obtain ⟨a, ha, ah⟩ := ex
              have ex' : ∃ a, M a ∧ G.adj a D.h₃ := ⟨a, ha, ah⟩
              have h2 : ¬ S₀ D.h₃ ∧ ∃ u, S₀ u ∧ G.adj u D.h₃ := ⟨nrs, a, ha.1, ah⟩
              have hs : Sink D.h₃ := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs, if_neg wh2]; omega
            · simp only [if_neg ex]; omega
          · simp only [wh2, wh3, if_false]
            by_cases hw : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w
            · obtain ⟨nmw, pw, a, ha, aw⟩ := hw
              have hw' : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w := ⟨nmw, pw, a, ha, aw⟩
              have nrs : ¬ S₀ w := fun h => nmw ⟨h, pw⟩
              have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, a, ha.1, aw⟩
              have ns : ¬ Sink w := fun hs => hs.elim wh2 wh3
              simp only [if_pos hw', if_pos h2, if_neg ns, if_pos pw]; omega
            · simp only [if_neg hw]; omega
      omega
    have hM_ne : ∃ a₀, M a₀ := by
      apply Classical.byContradiction; intro no
      have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
        total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
      omega
    by_cases hit2 : ∃ a, M a ∧ G.adj a D.h₂
    · -- `M ~ h₂`: `sup_out = 0`, `Shell = 0`, `M ≁ h₃`! So `a₁, b₁, a₂, b₂, h₁ ∈ M` and `M` exits `K_out` ONLY at `h₂`!
      rw [if_pos hit2] at hcut
      have hsup0 : total G.verts (fun v => if ¬ M v then sup v else 0) = 0 := by omega
      have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by omega
      have hM_nh3 : ∀ a, M a → ¬ G.adj a D.h₃ := fun a ma ah => by
        have e : ∃ a, M a ∧ G.adj a D.h₃ := ⟨a, ma, ah⟩; rw [if_pos e] at hcut; omega
      have hP1M : ∀ v, 1 ≤ D.P₁ v → M v := fun v hv => by
        apply Classical.byContradiction; intro nm
        have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete v)
        have ev := D.f₁.even v
        have hp : 1 ≤ (if ¬ M v then sup v else 0) := by simp [nm, sup]; omega
        omega
      have hP2M : ∀ v, 1 ≤ D.P₂ v → M v := fun v hv => by
        apply Classical.byContradiction; intro nm
        have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete v)
        have ev := D.f₂.even v
        have hp : 1 ≤ (if ¬ M v then sup v else 0) := by simp [nm, sup]; omega
        omega
      have ha1M : M a₁ := hP1M a₁ (by rw [hP₁ a₁]; simp [single]; omega)
      have ha2M : M a₂ := hP2M a₂ (by rw [hP₂ a₂]; simp [single]; omega)
      have hb2M : M b₂ := hP2M b₂ (by rw [hP₂ b₂]; simp [single])
      have hexM : ∀ a b, M a → G.adj a b → K_out b → ¬ M b → b = D.h₂ := fun a b ma ab kb nmb => by
        have bh3 : b ≠ D.h₃ := fun e => hM_nh3 a ma (e ▸ ab)
        apply Classical.byContradiction; intro bh2
        have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b)
          ⟨nmb, ⟨kb, bh2, bh3⟩, a, ma, ab⟩
        omega
      have hh1M : M D.h₁ := Classical.byContradiction fun nh1 =>
        D.dh₁₂ (hexM a₁ D.h₁ ha1M ha₁ ⟨D.K_h₁, Gcut.nh1⟩ nh1)
      have hKnoM_conn : Join G (fun v => K_out v ∧ ¬ M v) D.h₂ D.h₃ :=
        comp_compl_of_shell_one hKout_conn hexM ⟨j12, Gcut.nh2⟩ (fun h => h.2.2.1 rfl) ⟨jh₃, Gcut.nc⟩ (fun h => h.2.2.2 rfl)
      have w_b2_h2_R : ∀ (b' : V), G.adj b' D.h₂ →
          Can G (single b' 2 ⊞ onSet (fun v => K_out v ∧ ¬ M v) ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
        intro b' hb'
        obtain ⟨p, jp, ph2⟩ := hKnoM_conn.symm.hit_first D.dh₂₃.symm
        have s3 : Can G (single b' 2 ⊞ onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₃)) (single D.h₃ 1) := by
          by_cases ph3 : p = D.h₃
          · subst p
            exact ((D.pair_to_hub_extra hb').trans (Can.move (G.symm ph2))).more fun v => by
              by_cases e : v = D.h₂
              · subst v; have nm2 : ¬ M D.h₂ := fun h => h.2.2.1 rfl
                simp [addBoard, onSet, single, K_out, j12, Gcut.nh2, nm2, D.dh₂₃]
              simp [addBoard, single, e]
          · obtain ⟨p', jp', p'h3⟩ := jp.symm.hit_first ph3
            have jp'' : Join G (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) p p' :=
              jp'.mono fun _ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
            have st := (((D.pair_to_hub_extra hb').trans (Can.move (G.symm ph2))).left
              (onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃))).trans
              ((D.send_one_from_extra jp'' p'h3 (fun h => h.2.2.2 rfl)).more fun v => by simp only [addBoard]; omega)
            refine st.more fun v => ?_
            have hon : single D.h₂ 1 v + onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) v ≤
                onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₃) v := by
              by_cases e : v = D.h₂
              · subst v; have nm2 : ¬ M D.h₂ := fun h => h.2.2.1 rfl
                simp [onSet, single, K_out, j12, Gcut.nh2, nm2, D.dh₂₃]
              · by_cases k : K_out v ∧ ¬ M v ∧ v ≠ D.h₃ <;> simp [onSet, single, e, k]
            simp only [addBoard]; omega
        refine (((s3.left (single D.h₃ 1)).add hR_to_h3).less (U := single D.h₃ 4) fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1) |>.more fun v => ?_
        have hon : onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet (fun v => K_out v ∧ ¬ M v) v := by
          by_cases e : v = D.h₃
          · subst v; have nm3 : ¬ M D.h₃ := fun h => h.2.2.2 rfl
            simp [onSet, single, K_out, jh₃, Gcut.nc, nm3]
          · by_cases k : K_out v ∧ ¬ M v <;> simp [onSet, single, e, k]
        simp only [addBoard]; omega
      by_cases ja2 : Join G M D.h₁ a₂
      · left
        have w1 : Can G (onSet M ⊞ D.P₁ ⊞ single a₂ 2) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₁ ja2.symm).more fun v => by
            by_cases e : v = a₂ <;> simp [addBoard, single, e] <;> omega
        refine D.deliver_of_can w1 (w_b2_h2_R b₂ hb₂) fun v => ?_
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₂ v
        have hon : onSet M v + onSet (fun v => K_out v ∧ ¬ M v) v ≤ onSet K_out v := by
          by_cases mv : M v; · simp [onSet, mv, mv.2.1]
          by_cases kv : K_out v <;> simp [onSet, mv, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      by_cases jb2 : Join G M D.h₁ b₂
      · left
        have w1 : Can G (onSet M ⊞ D.P₁ ⊞ single b₂ 2) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₁ jb2.symm).more fun v => by
            by_cases e : v = b₂ <;> simp [addBoard, single, e] <;> omega
        refine D.deliver_of_can w1 (w_b2_h2_R a₂ ha₂) fun v => ?_
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₂ v
        have hon : onSet M v + onSet (fun v => K_out v ∧ ¬ M v) v ≤ onSet K_out v := by
          by_cases mv : M v; · simp [onSet, mv, mv.2.1]
          by_cases kv : K_out v <;> simp [onSet, mv, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      -- Neither `a₂` nor `b₂` is in `Join G M h₁` ⇒ `U := Join G M h₁` exits `K_out` ONLY at `h₂`! Call `shrink_clear`!
      let U : V → Prop := Join G M D.h₁
      exact shrink_clear U D.h₂ (fun v j => j.last.2) (fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha)
        (.refl hh1M) (fun v hv => by
          have vh1 : G.adj v D.h₁ := by
            by_cases e1 : v = a₁; · exact e1 ▸ ha₁
            by_cases e2 : v = b₁; · exact e2 ▸ hb₁
            rw [hP₁ v] at hv; simp [single, e1, e2] at hv
          exact (Join.refl hh1M).tail (G.symm vh1) (hP1M v hv))
        (fun v hv ju => by
          by_cases e1 : v = a₂; · exact ja2 (e1 ▸ ju)
          by_cases e2 : v = b₂; · exact jb2 (e2 ▸ ju)
          rw [hP₂ v] at hv; simp [single, e1, e2] at hv)
        ⟨j12, Gcut.nh2⟩ (fun j => j.last.2.2.1 rfl)
        (fun a b ha ab kb nub => hexM a b ha.last ab kb (fun mb => nub (ha.tail ab mb)))
    · -- `M ≁ h₂`: `a₂, b₂ ∉ M` ⇒ `sup_out ≥ 2` ⇒ `Shell(Pass, M) + (M ~ h₃) ≤ 1` and `supp P₁ ⊆ M`!
      rw [if_neg hit2] at hcut
      have hP2_out : ∀ v, 1 ≤ D.P₂ v → ¬ M v := fun v hv mv => by
        have vh2 : G.adj v D.h₂ := by
          by_cases e1 : v = a₂; · exact e1 ▸ ha₂
          by_cases e2 : v = b₂; · exact e2 ▸ hb₂
          rw [hP₂ v] at hv; simp [single, e1, e2] at hv
        exact hit2 ⟨v, mv, vh2⟩
      have hsup_ge2 : 2 ≤ total G.verts (fun v => if ¬ M v then sup v else 0) := by
        have h2 := D.full_half_four D.f₂; unfold mass at h2
        have hle : total G.verts (fun v => D.P₂ v / 2) ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
          total_le_total fun v _ => by
            by_cases hv : 1 ≤ D.P₂ v; · rw [if_pos (hP2_out v hv)]; dsimp only [sup]; omega
            · have pz : D.P₂ v = 0 := by omega
              simp [pz]
        omega
      obtain ⟨a₀, ha₀⟩ := hM_ne
      have hex1 : 1 ≤ sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a D.h₃ then 1 else 0) := by
        obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn hKout_conn ha₀.2.1 ha₀ ⟨jh₃, Gcut.nc⟩ (fun h => h.2.2.2 rfl)
        have bh2 : b ≠ D.h₂ := fun e => hit2 ⟨a, ma, e ▸ ab⟩
        by_cases bh3 : b = D.h₃
        · have e : ∃ a, M a ∧ G.adj a D.h₃ := ⟨a, ma, bh3 ▸ ab⟩; rw [if_pos e]; omega
        · have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ⟨kb, bh2, bh3⟩, a, ma, ab⟩
          omega
      have hsup_eq2 : total G.verts (fun v => if ¬ M v then sup v else 0) = 2 := by omega
      have hP1M : ∀ v, 1 ≤ D.P₁ v → M v := fun v hv => by
        apply Classical.byContradiction; intro nm
        have h2 := D.full_half_four D.f₂; unfold mass at h2
        have hle : total G.verts (fun x => D.P₂ x / 2 + if x = v then D.P₁ v / 2 else 0) ≤
            total G.verts (fun x => if ¬ M x then sup x else 0) :=
          total_le_total fun x _ => by
            by_cases xv : x = v
            · subst x; rw [if_pos nm]; dsimp only [sup]; simp; omega
            · by_cases hx : 1 ≤ D.P₂ x; · rw [if_pos (hP2_out x hx)]; dsimp only [sup]; simp [xv]
              have pz : D.P₂ x = 0 := by omega
              simp [pz, xv]
        rw [total_add, total_ite_eq G.nodup (G.complete v)] at hle
        have ev := D.f₁.even v; omega
      have ha1M : M a₁ := hP1M a₁ (by rw [hP₁ a₁]; simp [single]; omega)
      have hex_uniq : ∃ q, K_out q ∧ ¬ M q ∧ ∀ a b, M a → G.adj a b → K_out b → ¬ M b → b = q := by
        by_cases hh : ∃ a, M a ∧ G.adj a D.h₃
        · have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by rw [if_pos hh] at hcut; omega
          refine ⟨D.h₃, ⟨jh₃, Gcut.nc⟩, fun h => h.2.2.2 rfl, fun a b ma ab kb nmb => ?_⟩
          have bh2 : b ≠ D.h₂ := fun e => hit2 ⟨a, ma, e ▸ ab⟩
          apply Classical.byContradiction; intro bh3
          have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ⟨kb, bh2, bh3⟩, a, ma, ab⟩
          omega
        · have hsh1 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 1 := by rw [if_neg hh] at hcut hex1; omega
          obtain ⟨q, nmq, pq, a', ma', aq⟩ := site_of (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (by omega)
          refine ⟨q, pq.1, nmq, fun a b ma ab kb nmb => ?_⟩
          have bh2 : b ≠ D.h₂ := fun e => hit2 ⟨a, ma, e ▸ ab⟩
          have bh3 : b ≠ D.h₃ := fun e => hh ⟨a, ma, e ▸ ab⟩
          apply Classical.byContradiction; intro bq
          have d1 := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := q) ⟨nmq, pq, a', ma', aq⟩
          have d2 := sites_drop (G := G) (p := fun w => (¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) ∧ w ≠ q)
            (a := b) ⟨⟨nmb, ⟨kb, bh2, bh3⟩, a, ma, ab⟩, bq⟩
          omega
      obtain ⟨q, hqK, nqM, hexM⟩ := hex_uniq
      by_cases hh1M : M D.h₁
      · let U : V → Prop := Join G M D.h₁
        exact shrink_clear U q (fun v j => j.last.2) (fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha)
          (.refl hh1M) (fun v hv => by
            have vh1 : G.adj v D.h₁ := by
              by_cases e1 : v = a₁; · exact e1 ▸ ha₁
              by_cases e2 : v = b₁; · exact e2 ▸ hb₁
              rw [hP₁ v] at hv; simp [single, e1, e2] at hv
            exact (Join.refl hh1M).tail (G.symm vh1) (hP1M v hv))
          (fun v hv ju => hP2_out v hv ju.last) hqK (fun j => nqM j.last)
          (fun a b ha ab kb nub => hexM a b ha.last ab kb (fun mb => nub (ha.tail ab mb)))
      ·
        -- By `cutless_of_two` on `A₁ := Join G M a₁` avoiding `h₁`: `A₁` hits `{r, w₁, w₂, w₃, w₄}` — ALL 5 win in 5 lines each.
        left
        have hq_eq : q = D.h₁ := (hexM a₁ D.h₁ ha1M ha₁ ⟨D.K_h₁, Gcut.nh1⟩ hh1M).symm
        let A₁ : V → Prop := Join G M a₁
        have nrA : ¬ A₁ r := fun j => (D.O_ne_r_w j.last.2.1.1.last).1 rfl
        have h1r : D.h₁ ≠ r := (D.O_ne_r_w D.O_h₁).1
        obtain ⟨u, z, hu, nz, uz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ h1r ⟨a₁, .refl ha1M⟩ nrA (fun _ _ => id)
        have hKnoM_conn : ∀ a b, (K_out a ∧ ¬ M a) → (K_out b ∧ ¬ M b) → Join G (fun v => K_out v ∧ ¬ M v) a b :=
          fun a b ha hb => comp_compl_of_shell_one hKout_conn hexM ha.1 ha.2 hb.1 hb.2
        have hh1_noM : K_out D.h₁ ∧ ¬ M D.h₁ := ⟨⟨D.K_h₁, Gcut.nh1⟩, hh1M⟩
        have hh2_noM : K_out D.h₂ ∧ ¬ M D.h₂ := ⟨⟨j12, Gcut.nh2⟩, fun h => h.2.2.1 rfl⟩
        have hh3_noM : K_out D.h₃ ∧ ¬ M D.h₃ := ⟨⟨jh₃, Gcut.nc⟩, fun h => h.2.2.2 rfl⟩
        have hcov_M : ∀ v, onSet M v + onSet (fun v => K_out v ∧ ¬ M v) v + onSet R' v ≤ onSet D.O v := fun v => by
          have hkr := hcov_KR v
          have hon : onSet M v + onSet (fun v => K_out v ∧ ¬ M v) v ≤ onSet K_out v := by
            by_cases mv : M v; · simp [onSet, mv, mv.2.1]
            by_cases kv : K_out v <;> simp [onSet, mv, kv]
          omega
        have w_R_noM : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₂)) (single r 1) :=
          ((hR_to_h3.left (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoM_conn D.h₃ D.h₂ hh3_noM hh2_noM)).more fun v => by
              by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
        have hcz : C z = 0 := (D.not_O_iff_zero z).1 fun oz => by
          have kz : D.K z := hu.last.2.1.1.tail uz oz
          by_cases rz : R' z
          · exact hu.last.2.2.2 (Gcut.exitK z u rz (G.symm uz) hu.last.2.1.1 hu.last.2.1.2)
          have nzm : ¬ M z := fun mz => nz (hu.tail uz mz)
          exact zh1 (hq_eq ▸ hexM u z hu.last uz ⟨kz, rz⟩ nzm)
        have sA : ∀ d, ¬ A₁ d → G.adj u d → Can G (onSet A₁ ⊞ single a₁ 2) (single d 1) := fun d nd ud =>
          D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) ud nd
        have honA : ∀ v, onSet A₁ v ≤ onSet M v := fun v => by
          by_cases av : A₁ v; · simp [onSet, av, av.last]
          simp [onSet, av]
        rcases D.only_zero z hcz with hz | rfl | rfl | rfl | rfl
        · subst z
          exact D.deliver_of_can ((sA r nrA uz).more (B := onSet A₁ ⊞ D.P₁) fun v => by have := hP₁ v; simp only [addBoard]; omega) w_R_noM fun v => by
            have hc := D.cover v; have hcv := hcov_M v; have ha := honA v
            unfold FFHH.O at hcv; simp only [addBoard]; omega
        · have nw1A : ¬ A₁ D.w₁ := fun j => (D.O_ne_r_w j.last.2.1.1.last).2.1 rfl
          have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₁.door.1 (sA D.w₁ nw1A uz) (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
          by_cases j32 : Join G (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₁) D.h₃ D.h₂
          · have w2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₁) ⊞ D.P₂)) (single r 1) :=
              ((hR_to_h3.left (onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₁) ⊞ D.P₂)).trans
                ((LeafFiveProof.full_win_with_extra D.f₂ j32).more fun v => by
                  by_cases e : v = D.h₃ <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
            refine D.deliver_of_can w1 w2 fun v => ?_
            have hc := D.cover v; have hcv := hcov_M v; have hp := hP₁ v; have hon1 := honA v
            have hon2 : single D.h₁ 1 v + onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₁) v ≤ onSet (fun v => K_out v ∧ ¬ M v) v := by
              by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1_noM]
              by_cases k : K_out v ∧ ¬ M v <;> simp [onSet, single, e, k]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
          · -- `h₁` separates `h₃` from `h₂` in `K_out \ M` ⇒ by maximality of `R`, `C₃_full := Comp(K \ (R ∪ {h₁}), h₃)` touches `r, w₁, w₂`!
            let C₃ : V → Prop := Join G (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₁) D.h₃
            let C₃f : V → Prop := Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁) D.h₃
            have hC3f_sub' : ∀ v, C₃f v → C₃ v := fun v j => by
              induction j with
              | refl => exact .refl ⟨⟨jh₃, Gcut.nc⟩, fun h => h.2.2.2 rfl, D.dh₁₃.symm⟩
              | @tail a b _ ab hb ih =>
                have nmb : ¬ M b := fun mb => ih.last.2.2 (hq_eq ▸ hexM b a mb (G.symm ab) ih.last.1 ih.last.2.1)
                exact ih.tail ab ⟨⟨hb.1, fun rb => hb.2.1 (hsubRR b rb)⟩, nmb, hb.2.2⟩
            have hC3_hit : (∃ v, C₃ v ∧ G.adj v r) ∨ (∃ v, C₃ v ∧ G.adj v D.w₁) ∨ (∃ v, C₃ v ∧ G.adj v D.w₂) := by
              apply Classical.byContradiction; intro no
              have nR : ∀ v, C₃f v → ¬ G.adj v r := fun v hv vr => no (.inl ⟨v, hC3f_sub' v hv, vr⟩)
              have n1 : ∀ v, C₃f v → ¬ G.adj v D.w₁ := fun v hv vw => no (.inr (.inl ⟨v, hC3f_sub' v hv, vw⟩))
              have n2 : ∀ v, C₃f v → ¬ G.adj v D.w₂ := fun v hv vw => no (.inr (.inr ⟨v, hC3f_sub' v hv, vw⟩))
              let R_new : V → Prop := fun v => R v ∨ C₃f v
              have Gnew : D.GoodCut6A R_new D.h₁ :=
                ⟨fun v hv => hv.elim (Gcut0.sub v) (fun j => j.last.1), .inl Gcut0.x3, .inl Gcut0.x4, D.K_h₁,
                 fun h => h.elim Gcut0.nh1 (fun j => j.last.2.2 rfl),
                 fun u v hu uv kv nrv => by
                   rcases hu with ru | cu
                   · have nrvR : ¬ R v := fun rv => nrv (.inl rv)
                     have vh3 : v = D.h₃ := Gcut0.exitK u v ru uv kv nrvR
                     exact absurd (.inr (vh3 ▸ Join.refl ⟨jh₃, Gcut0.nc, D.dh₁₃.symm⟩)) nrv
                   · apply Classical.byContradiction; intro vh1
                     exact nrv (.inr (cu.tail uv ⟨kv, fun rv => nrv (.inl rv), vh1⟩)),
                 fun u hu => hu.elim (Gcut0.noR u) (nR u),
                 fun u hu => hu.elim (Gcut0.no1 u) (n1 u),
                 fun u hu => hu.elim (Gcut0.no2 u) (n2 u)⟩
              have hle := hmax R_new D.h₁ Gnew
              have hdrop := sites_drop (G := G) (p := R_new) (a := D.h₃) (.inr (.refl ⟨jh₃, Gcut0.nc, D.dh₁₃.symm⟩))
              have hleR : sites G R ≤ sites G (fun v => R_new v ∧ v ≠ D.h₃) :=
                sites_mono fun v rv => ⟨.inl rv, fun e => Gcut0.nc (e ▸ rv)⟩
              omega
            have hC3_nh2 : ¬ C₃ D.h₂ := j32
            rcases hC3_hit with ⟨v, hv, vr⟩ | ⟨v, hv, vw1⟩ | ⟨v, hv, vw2⟩
            · have nrC : ¬ C₃ r := fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl
              have w2 : Can G (onSet C₃ ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
                ((hR_to_h3.left (onSet C₃)).trans
                  ((D.send_one_from_comp (Join.in_comp hv (.refl ⟨hh3_noM.1, hh3_noM.2, D.dh₁₃.symm⟩)) vr nrC).more fun x => by
                    simp only [addBoard, C₃]; omega)).more fun x => by simp only [addBoard]; omega
              refine D.deliver_of_can w1 w2 fun x => ?_
              have hc := D.cover x; have hcv := hcov_M x; have hp := hP₁ x
              have hon1 : onSet A₁ x ≤ onSet M x := honA x
              have hon2 : single D.h₁ 1 x + onSet C₃ x ≤ onSet (fun v => K_out v ∧ ¬ M v) x := by
                by_cases e : x = D.h₁
                · subst x; have nc : ¬ C₃ D.h₁ := fun j => j.last.2.2 rfl
                  simp [onSet, single, nc, hh1_noM]
                · by_cases cv : C₃ x; · simp [onSet, single, e, cv, cv.last.1, cv.last.2.1]
                  simp [onSet, single, e, cv]
              unfold FFHH.O at hcv; simp only [addBoard]; omega
            · have nw1C : ¬ C₃ D.w₁ := fun j => (D.O_ne_r_w j.last.1.1.last).2.1 rfl
              have sw1 : Can G (onSet C₃ ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.w₁ 1) :=
                ((hR_to_h3.left (onSet C₃)).trans
                  ((D.send_one_from_comp (Join.in_comp hv (.refl ⟨hh3_noM.1, hh3_noM.2, D.dh₁₃.symm⟩)) vw1 nw1C).more fun x => by
                    simp only [addBoard, C₃]; omega)).more fun x => by simp only [addBoard]; omega
              have w1' : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (onSet C₃ ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))) (single r 1) :=
                LeafFiveProof.can_join_door D.f₁.door.1 (sA D.w₁ nw1A uz) sw1
              have hexC3 : ∀ a b, C₃ a → G.adj a b → (K_out b ∧ ¬ M b) → ¬ C₃ b → b = D.h₁ := fun a b ha ab kb ncb =>
                Classical.byContradiction fun bh1 => ncb (ha.tail ab ⟨kb.1, kb.2, bh1⟩)
              have j12_noC3 : Join G (fun v => K_out v ∧ ¬ M v ∧ ¬ C₃ v) D.h₁ D.h₂ :=
                (comp_compl_of_shell_one hKnoM_conn hexC3 hh1_noM (fun j => j.last.2.2 rfl) hh2_noM hC3_nh2).mono fun _ h =>
                  ⟨h.1.1, h.1.2, h.2⟩
              have w2' : Can G (single b₁ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ M v ∧ ¬ C₃ v) ⊞ D.P₂)) (single r 1) :=
                (((Can.move hb₁).left (onSet (fun v => K_out v ∧ ¬ M v ∧ ¬ C₃ v) ⊞ D.P₂)).trans
                  ((LeafFiveProof.full_win_with_extra D.f₂ j12_noC3).more fun x => by simp only [addBoard]; omega)).more fun x => by
                    simp only [addBoard]; omega
              refine D.deliver_of_can w1' w2' fun x => ?_
              have hc := D.cover x; have hcv := hcov_M x; have hp := hP₁ x
              have hon1 : onSet A₁ x ≤ onSet M x := honA x
              have hon2 : onSet C₃ x + onSet (fun v => K_out v ∧ ¬ M v ∧ ¬ C₃ v) x ≤ onSet (fun v => K_out v ∧ ¬ M v) x := by
                by_cases cv : C₃ x; · simp [onSet, cv, cv.last.1, cv.last.2.1]
                by_cases kv : K_out x ∧ ¬ M x <;> simp [onSet, cv, kv]
              unfold FFHH.O at hcv; simp only [addBoard]; omega
            · have nw2C : ¬ C₃ D.w₂ := fun j => (D.O_ne_r_w j.last.1.1.last).2.2.1 rfl
              have sw2 : Can G (onSet C₃ ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.w₂ 1) :=
                ((hR_to_h3.left (onSet C₃)).trans
                  ((D.send_one_from_comp (Join.in_comp hv (.refl ⟨hh3_noM.1, hh3_noM.2, D.dh₁₃.symm⟩)) vw2 nw2C).more fun x => by
                    simp only [addBoard, C₃]; omega)).more fun x => by simp only [addBoard]; omega
              have w2' : Can G (onSet C₃ ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (D.P₂ ⊞ single D.h₂ 1)) (single r 1) :=
                LeafFiveProof.can_join_door D.f₂.door.1 sw2
                  ((LeafFiveProof.full_neutral D.f₂).less fun x => by
                    by_cases e : x = D.w₂; · subst x; simp [addBoard, single, (D.O_ne_r_w D.O_h₂).2.2.1.symm]
                    simp [single, e])
              refine D.deliver_of_can w1 w2' fun x => ?_
              have hc := D.cover x; have hcv := hcov_M x; have hp := hP₁ x
              have hon1 : onSet A₁ x ≤ onSet M x := honA x
              have hon2 : single D.h₁ 1 x + onSet C₃ x + single D.h₂ 1 x ≤ onSet (fun v => K_out v ∧ ¬ M v) x := by
                by_cases e1 : x = D.h₁
                · subst x; have nc : ¬ C₃ D.h₁ := fun j => j.last.2.2 rfl
                  simp [onSet, single, nc, D.dh₁₂, hh1_noM]
                · by_cases e2 : x = D.h₂
                  · subst x; simp [onSet, single, e1, hC3_nh2, hh2_noM]
                  · by_cases cv : C₃ x; · simp [onSet, single, e1, e2, cv, cv.last.1, cv.last.2.1]
                    simp [onSet, single, e1, e2, cv]
              unfold FFHH.O at hcv; simp only [addBoard]; omega
        · -- `z = w₂`: `(A₁ ⊞ a₁ → w₂ (1)) + (b₂, h₂ → w₂ (1))` + `(b₁, h₁ → h₁ (2) → ... → h₃ (1) + E h₃ + R' → h₃ (2) = h₃ (4))`!
          have nw2A : ¬ A₁ D.w₂ := fun j => (D.O_ne_r_w j.last.2.1.1.last).2.2.1 rfl
          have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 (sA D.w₂ nw2A uz) (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          have w2 : Can G (single b₁ 2 ⊞ single a₂ 2 ⊞ onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂) ⊞
              (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
            by_cases j13 : Join G (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂) D.h₁ D.h₃
            · obtain ⟨p, jp, ph3⟩ := j13.hit_first D.dh₁₃
              have jp' : Join G (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) D.h₁ p :=
                jp.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
              have s3 : Can G (single b₁ 2 ⊞ onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃)) (single D.h₃ 1) :=
                (((Can.move hb₁).left (onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃))).trans
                  ((D.send_one_from_extra jp' ph3 (fun h => h.2.2.2 rfl)).more fun x => by simp only [addBoard]; omega)).more fun x => by
                    simp only [addBoard]; omega
              refine (((s3.left (single D.h₃ 1)).add hR_to_h3).less (U := single D.h₃ 4) fun x => by
                by_cases e : x = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1) |>.more fun x => ?_
              have hon : onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃) x + single D.h₃ 1 x ≤
                  onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂) x := by
                by_cases e : x = D.h₃; · subst x; simp [onSet, single, hh3_noM, D.dh₂₃.symm]
                by_cases k : K_out x ∧ ¬ M x ∧ x ≠ D.h₂ <;> simp [onSet, single, e, k]
              simp only [addBoard]; omega
            · let C₁ : V → Prop := Join G (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂) D.h₁
              let A : V → Prop := fun v => K_out v ∧ ¬ M v ∧ ¬ C₁ v ∧ v ≠ D.h₂ ∧ v ≠ D.h₃
              have nC1h2 : ¬ C₁ D.h₂ := fun j => j.last.2.2 rfl
              have nC1h3 : ¬ C₁ D.h₃ := j13
              have hexC1 : ∀ a b, C₁ a → G.adj a b → (K_out b ∧ ¬ M b) → ¬ C₁ b → b = D.h₂ := fun a b ha ab kb ncb =>
                Classical.byContradiction fun bh2 => ncb (ha.tail ab ⟨kb.1, kb.2, bh2⟩)
              obtain ⟨z₁, jz₁, z1h2⟩ := reach_unique_shell hKnoM_conn (M := C₁) (fun _ h => ⟨h.last.1, h.last.2.1⟩)
                (Join.refl ⟨hh1_noM.1, hh1_noM.2, D.dh₁₂⟩) hh2_noM nC1h2 hexC1
              have s1_h2 : Can G (onSet C₁ ⊞ single b₁ 2) (single D.h₂ 1) :=
                (((Can.move hb₁).left (onSet C₁)).trans
                  ((D.send_one_from_extra jz₁ z1h2 nC1h2).more fun x => by simp only [addBoard]; omega)).more fun x => by
                    simp only [addBoard]; omega
              have h2make : Can G (onSet C₁ ⊞ single b₁ 2 ⊞ single a₂ 2) (single D.h₂ 2) :=
                (s1_h2.add (Can.move ha₂)).less fun x => by by_cases e : x = D.h₂ <;> simp [addBoard, single, e]
              have j23 : Join G (fun v => A v ∨ v = D.h₂ ∨ v = D.h₃) D.h₃ D.h₂ :=
                (comp_compl_of_shell_one hKnoM_conn hexC1 hh3_noM nC1h3 hh2_noM nC1h2).mono fun v ⟨kv, nc1⟩ => by
                  by_cases e2 : v = D.h₂; exact .inr (.inl e2)
                  by_cases e3 : v = D.h₃; exact .inr (.inr e3)
                  exact .inl ⟨kv.1, kv.2, nc1, e2, e3⟩
              obtain ⟨p, jp, ph2⟩ := j23.hit_first D.dh₂₃.symm
              have s3 : Can G (single D.h₂ 2 ⊞ onSet A) (single D.h₃ 1) := by
                by_cases ph3 : p = D.h₃
                · subst p; exact (Can.move (G.symm ph2)).more fun x => by simp only [addBoard]; omega
                · obtain ⟨p', jp', p'h3⟩ := jp.symm.hit_first ph3
                  have jp'' : Join G A p p' := jp'.mono fun x ⟨hx, xh3⟩ => hx.1.elim id (fun h => h.elim (fun e => absurd e hx.2) (fun e => absurd e xh3))
                  exact (((Can.move (G.symm ph2)).left (onSet A)).trans
                    ((D.send_one_from_extra jp'' p'h3 (fun h => h.2.2.2.2 rfl)).more fun x => by simp only [addBoard]; omega)).more fun x => by
                      simp only [addBoard]; omega
              have st_all : Can G (single D.h₂ 2 ⊞ onSet A ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
                ((((s3.left (single D.h₃ 1)).add hR_to_h3).less (U := single D.h₃ 4) fun x => by
                  by_cases e : x = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)).more fun x => by
                    simp only [addBoard]; omega
              refine ((h2make.left (onSet A ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans
                (st_all.more fun x => by simp only [addBoard]; omega)).more fun x => ?_
              have hon : onSet C₁ x + onSet A x + single D.h₃ 1 x ≤ onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂) x := by
                by_cases e : x = D.h₃
                · subst x; simp [onSet, single, A, nC1h3, hh3_noM, D.dh₂₃.symm]
                · by_cases c1 : C₁ x; · simp [onSet, single, A, e, c1, c1.last]
                  by_cases av : A x; · simp [onSet, single, e, c1, av, av.1, av.2.1, av.2.2.2.1]
                  simp [onSet, single, e, c1, av]
              simp only [addBoard]; omega
          refine D.deliver_of_can w1 w2 fun x => ?_
          have hc := D.cover x; have hcv := hcov_M x; have hp1 := hP₁ x; have hp2 := hP₂ x
          have hon1 : onSet A₁ x ≤ onSet M x := honA x
          have hon2 : single D.h₂ 1 x + onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂) x ≤ onSet (fun v => K_out v ∧ ¬ M v) x := by
            by_cases e : x = D.h₂; · subst x; simp [onSet, single, hh2_noM]
            by_cases k : K_out x ∧ ¬ M x <;> simp [onSet, single, e, k]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        · -- `z = w₃`: `(A₁ ⊞ a₁ → w₃ (1)) + (R' → h₃ (2) → w₃ (1))` + `(b₁ → h₁ (1) + (K_out \ M) ⊞ P₂ → r (1))`!
          have nw3A : ¬ A₁ D.w₃ := fun j => (D.O_ne_r_w j.last.2.1.1.last).2.2.2.1 rfl
          have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₃.1 (sA D.w₃ nw3A uz) (hR_to_h3.trans (Can.move D.h₃w₃))
          have w2 : Can G (single b₁ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₂)) (single r 1) :=
            (((Can.move hb₁).left (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoM_conn D.h₁ D.h₂ hh1_noM hh2_noM)).more fun x => by
                simp only [addBoard]; omega)).more fun x => by simp only [addBoard]; omega
          refine D.deliver_of_can w1 w2 fun x => ?_
          have hc := D.cover x; have hcv := hcov_M x; have hp := hP₁ x
          have hon : onSet A₁ x ≤ onSet M x := honA x
          unfold FFHH.O at hcv; simp only [addBoard]; omega
        · -- `z = w₄`: `(A₁ ⊞ a₁ → w₄ (1)) + (x₄, h₄ → w₄ (1))` + `(x₃ → h₃ (1) + (K_out \ M) ⊞ P₂ → r (1))`!
          have nw4A : ¬ A₁ D.w₄ := fun j => (D.O_ne_r_w j.last.2.1.1.last).2.2.2.2 rfl
          have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.door₄.1 (sA D.w₄ nw4A uz) (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
          have w2 : Can G (single D.x₃ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₂)) (single r 1) :=
            (((Can.move D.x₃h₃).left (onSet (fun v => K_out v ∧ ¬ M v) ⊞ D.P₂)).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoM_conn D.h₃ D.h₂ hh3_noM hh2_noM)).more fun x => by
                simp only [addBoard]; omega)).more fun x => by simp only [addBoard]; omega
          refine D.deliver_of_can w1 w2 fun x => ?_
          have hc := D.cover x; have hcv := hcov_M x; have hp := hP₁ x
          have hon1 : onSet A₁ x ≤ onSet M x := honA x
          have hon2 : single D.h₄ 1 x ≤ onSet R' x := by
            by_cases e : x = D.h₄; · subst x; simp [onSet, single, hh4R]
            simp [single, e]
          unfold FFHH.O at hcv; simp only [addBoard]; omega

/-- Subcase 3A helper (`¬ Join (K_out \ {h₃}) h₁ h₂`): clears `U₁ ~ w₂` in 25 lines via `cutless_of_two`! -/
private theorem clear_U1_w2_3A (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R' : V → Prop} (Gcut : D.GoodCut6A R' D.h₃) (hh4R : R' D.h₄)
    (hR_to_h3 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.h₃ 2))
    (hnd12 : ¬ Join G (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₁ D.h₂)
    (hU1_nr : ∀ u, Join G (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₁ u → ¬ G.adj u r)
    (hU2_nr : ∀ u, Join G (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₂ u → ¬ G.adj u r)
    (hU1_nw4 : ∀ u, Join G (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₁ u → ¬ G.adj u D.w₄)
    (hU2_nw4 : ∀ u, Join G (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₂ u → ¬ G.adj u D.w₄)
    (hu1w2 : ∃ u, Join G (fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₁ u ∧ G.adj u D.w₂) :
    Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R' v
  let K_out' : V → Prop := fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃
  let U₁ : V → Prop := Join G K_out' D.h₁
  let U₂ : V → Prop := Join G K_out' D.h₂
  have hdisj12 : ∀ v, U₁ v → ¬ U₂ v := fun v a b => hnd12 (a.trans b.symm)
  have hcov : ∀ v, onSet U₁ v + onSet U₂ v + onSet R' v + single D.h₃ 1 v ≤ onSet D.O v := fun v => by
    by_cases e : v = D.h₃
    · subst v
      have n1 : ¬ U₁ D.h₃ := fun j => j.last.2.2 rfl
      have n2 : ¬ U₂ D.h₃ := fun j => j.last.2.2 rfl
      simp [onSet, O, single, n1, n2, Gcut.nc, D.O_h₃]
    · by_cases u1 : U₁ v; · simp [onSet, O, single, e, u1, hdisj12 v u1, u1.last.2.1, u1.last.1.last]
      by_cases u2 : U₂ v; · simp [onSet, O, single, e, u1, u2, u2.last.2.1, u2.last.1.last]
      by_cases rv : R' v; · simp [onSet, O, single, e, u1, u2, rv, (Gcut.sub v rv).last]
      simp [onSet, single, e, u1, u2, rv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hh1K : K_out' D.h₁ := ⟨D.K_h₁, Gcut.nh1, D.dh₁₃⟩
  have hh2K : K_out' D.h₂ := ⟨j12, Gcut.nh2, D.dh₂₃⟩
  have hP1U1 : ∀ v, 1 ≤ D.P₁ v → U₁ v := fun v hv => by
    have vh1 : G.adj v D.h₁ := by
      by_cases e1 : v = a₁; · exact e1 ▸ ha₁
      by_cases e2 : v = b₁; · exact e2 ▸ hb₁
      rw [hP₁ v] at hv; simp [single, e1, e2] at hv
    have kv : D.K v := D.sP₁_K v hv
    have nrv : ¬ R' v := fun rv => D.dh₁₃ (Gcut.exitK v D.h₁ rv vh1 D.K_h₁ Gcut.nh1)
    have nh3 : v ≠ D.h₃ := fun e => by have hc := D.cover D.h₃; rw [e] at hv; simp [onSet, D.ch₃] at hc; omega
    exact (Join.refl hh1K).tail (G.symm vh1) ⟨kv, nrv, nh3⟩
  have hP2U2 : ∀ v, 1 ≤ D.P₂ v → U₂ v := fun v hv => by
    have vh2 : G.adj v D.h₂ := by
      by_cases e1 : v = a₂; · exact e1 ▸ ha₂
      by_cases e2 : v = b₂; · exact e2 ▸ hb₂
      rw [hP₂ v] at hv; simp [single, e1, e2] at hv
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R' v := fun rv => D.dh₂₃ (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2)
    have nh3 : v ≠ D.h₃ := fun e => by have hc := D.cover D.h₃; rw [e] at hv; simp [onSet, D.ch₃] at hc; omega
    exact (Join.refl hh2K).tail (G.symm vh2) ⟨kv, nrv, nh3⟩
  have ha1U : U₁ a₁ := hP1U1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)
  have ha2U : U₂ a₂ := hP2U2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hU1_conn : ∀ a b, U₁ a → U₁ b → Join G U₁ a b := fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha
  have hU2_conn : ∀ a b, U₂ a → U₂ b → Join G U₂ a b := fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha
  obtain ⟨u₁, hu₁, u1w2⟩ := hu1w2
  have nw2U1 : ¬ U₁ D.w₂ := fun j => (D.O_ne_r_w j.last.1.last).2.2.1 rfl
  have sU1_w2 : Can G (onSet U₁ ⊞ D.P₁) (single D.w₂ 1) :=
    (D.send_one_from_comp (hU1_conn a₁ u₁ ha1U hu₁) u1w2 nw2U1).more fun v => by have := hP₁ v; simp only [addBoard]; omega
  have w_U1_b2 : Can G (onSet U₁ ⊞ D.P₁ ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
    LeafFiveProof.can_join_door D.f₂.door.1 sU1_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
  -- `U₂' := Join G (U₂ \ {h₂}) a₂` exits to `{w₂, w₃, h₃, w₁}` (`cutless_of_two` avoiding `h₂`)!
  let U₂' : V → Prop := Join G (fun v => U₂ v ∧ v ≠ D.h₂) a₂
  have ha2_nh2 : a₂ ≠ D.h₂ := fun e => G.irrefl _ (e ▸ ha₂)
  have nrU2' : ¬ U₂' r := fun j => (D.O_ne_r_w j.last.1.last.1.last).1 rfl
  obtain ⟨u, z, hu, nz, uz, zh2, _⟩ := cutless_of_two D.conn U₂' D.h₂ (D.O_ne_r_w D.O_h₂).1 ⟨a₂, .refl ⟨ha2U, ha2_nh2⟩⟩ nrU2' (fun _ _ => id)
  have honU2' : ∀ v, onSet U₂' v + single D.h₂ 1 v ≤ onSet U₂ v := fun v => by
    by_cases e : v = D.h₂
    · subst v; have n2 : ¬ U₂' D.h₂ := fun j => j.last.2 rfl
      simp [onSet, single, n2, U₂, Join.refl hh2K]
    · by_cases av : U₂' v; · simp [onSet, single, e, av, av.last.1]
      simp [onSet, single, e, av]
  have hU2_ex : z = D.h₃ ∨ z = D.w₁ ∨ z = D.w₂ ∨ z = D.w₃ := by
    by_cases oz : D.O z
    · have kz : D.K z := hu.last.1.last.1.tail uz oz
      by_cases rz : R' z
      · exact absurd (Gcut.exitK z u rz (G.symm uz) hu.last.1.last.1 hu.last.1.last.2.1) hu.last.1.last.2.2
      by_cases zh3 : z = D.h₃; · exact .inl zh3
      exact absurd (hu.tail uz ⟨hu.last.1.tail uz ⟨kz, rz, zh3⟩, zh2⟩) nz
    · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
      rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
      · exact absurd uz (hU2_nr u hu.last.1)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
      · exact absurd uz (hU2_nw4 u hu.last.1)
  have sU2' : ∀ d, ¬ U₂' d → G.adj u d → Can G (onSet U₂' ⊞ single a₂ 2) (single d 1) := fun d nd ud =>
    D.send_one_from_comp (Join.in_comp hu (.refl ⟨ha2U, ha2_nh2⟩)) ud nd
  rcases hU2_ex with rfl | rfl | rfl | rfl
  · -- `U₂' ~ h₃`: `(U₂' ⊞ a₂ → h₃ (1)) + E h₃ + (R' → h₃ (2)) = h₃ (4)` (first delivery) + `w_U1_b2` (second delivery)!
    have nh3' : ¬ U₂' D.h₃ := fun j => j.last.1.last.2.2 rfl
    have w1 : Can G (onSet U₂' ⊞ single a₂ 2 ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
      ((((sU2' D.h₃ nh3' uz).left (single D.h₃ 1)).add hR_to_h3).less (U := single D.h₃ 4) fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)
    exact D.deliver_of_can w1 w_U1_b2 fun v => by
      have hc := D.cover v; have hcv := hcov v; have hp := hP₂ v; have hu2 := honU2' v
      unfold FFHH.O at hcv; simp only [addBoard]; omega
  · -- `U₂' ~ w₁`: now run `cutless_of_two` on `U₁' := Join G (U₁ \ {h₁}) a₁` avoiding `h₁`!
    have nw1' : ¬ U₂' D.w₁ := fun j => (D.O_ne_r_w j.last.1.last.1.last).2.1 rfl
    have w_U2_b1 : Can G (onSet U₂' ⊞ single a₂ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₁.door.1 (sU2' D.w₁ nw1' uz) (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
    let U₁' : V → Prop := Join G (fun v => U₁ v ∧ v ≠ D.h₁) a₁
    have ha1_nh1 : a₁ ≠ D.h₁ := fun e => G.irrefl _ (e ▸ ha₁)
    have nrU1' : ¬ U₁' r := fun j => (D.O_ne_r_w j.last.1.last.1.last).1 rfl
    obtain ⟨u', z', hu', nz', uz', zh1', _⟩ := cutless_of_two D.conn U₁' D.h₁ (D.O_ne_r_w D.O_h₁).1 ⟨a₁, .refl ⟨ha1U, ha1_nh1⟩⟩ nrU1' (fun _ _ => id)
    have honU1' : ∀ v, onSet U₁' v + single D.h₁ 1 v ≤ onSet U₁ v := fun v => by
      by_cases e : v = D.h₁
      · subst v; have n1 : ¬ U₁' D.h₁ := fun j => j.last.2 rfl
        simp [onSet, single, n1, U₁, Join.refl hh1K]
      · by_cases av : U₁' v; · simp [onSet, single, e, av, av.last.1]
        simp [onSet, single, e, av]
    have hU1_ex : z' = D.h₃ ∨ z' = D.w₁ ∨ z' = D.w₂ ∨ z' = D.w₃ := by
      by_cases oz : D.O z'
      · have kz : D.K z' := hu'.last.1.last.1.tail uz' oz
        by_cases rz : R' z'
        · exact absurd (Gcut.exitK z' u' rz (G.symm uz') hu'.last.1.last.1 hu'.last.1.last.2.1) hu'.last.1.last.2.2
        by_cases zh3 : z' = D.h₃; · exact .inl zh3
        exact absurd (hu'.tail uz' ⟨hu'.last.1.tail uz' ⟨kz, rz, zh3⟩, zh1'⟩) nz'
      · have cz : C z' = 0 := (D.not_O_iff_zero z').1 oz
        rcases D.only_zero z' cz with rfl | rfl | rfl | rfl | rfl
        · exact absurd uz' (hU1_nr u' hu'.last.1)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
        · exact absurd uz' (hU1_nw4 u' hu'.last.1)
    have sU1' : ∀ d, ¬ U₁' d → G.adj u' d → Can G (onSet U₁' ⊞ single a₁ 2) (single d 1) := fun d nd ud =>
      D.send_one_from_comp (Join.in_comp hu' (.refl ⟨ha1U, ha1_nh1⟩)) ud nd
    rcases hU1_ex with rfl | rfl | rfl | rfl
    · have nh3' : ¬ U₁' D.h₃ := fun j => j.last.1.last.2.2 rfl
      have w1 : Can G (onSet U₁' ⊞ single a₁ 2 ⊞ single D.h₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        ((((sU1' D.h₃ nh3' uz').left (single D.h₃ 1)).add hR_to_h3).less (U := single D.h₃ 4) fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)
      exact D.deliver_of_can w1 w_U2_b1 fun v => by
        have hc := D.cover v; have hcv := hcov v; have hp1 := hP₁ v; have hp2 := hP₂ v
        have h1 := honU1' v; have h2 := honU2' v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    · have nw1'' : ¬ U₁' D.w₁ := fun j => (D.O_ne_r_w j.last.1.last.1.last).2.1 rfl
      have w1 : Can G (onSet U₁' ⊞ single a₁ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 (sU1' D.w₁ nw1'' uz') (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
      -- second delivery: `R' ⊞ P₃₄ → h₃ (2) → U₂ ⊞ P₂ → r (1)` (`h₃` touches `U₂` in connected `K_out`)!
      have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
        comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
      obtain ⟨z₂, jz₂, z2h3⟩ := reach_unique_shell hKout_conn (M := U₂) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
        (Join.refl hh2K) ⟨jh₃, Gcut.nc⟩ (fun j => j.last.2.2 rfl) fun a b ha ab kb nb =>
          Classical.byContradiction fun bh3 => nb (ha.tail ab ⟨kb.1, kb.2, bh3⟩)
      have w2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet U₂ ⊞ D.P₂)) (single r 1) :=
        (((hR_to_h3.trans (Can.move (G.symm z2h3))).left (onSet U₂ ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
            simp only [addBoard]; omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hcv := hcov v; have hp1 := hP₁ v; have h1 := honU1' v
        unfold FFHH.O at hcv; simp only [addBoard]; omega
    · have nw2'' : ¬ U₁' D.w₂ := fun j => (D.O_ne_r_w j.last.1.last.1.last).2.2.1 rfl
      have w1 : Can G (onSet U₁' ⊞ single a₁ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₂.door.1 (sU1' D.w₂ nw2'' uz') (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
      exact D.deliver_of_can w1 w_U2_b1 fun v => by
        have hc := D.cover v; have hcv := hcov v; have hp1 := hP₁ v; have hp2 := hP₂ v
        have h1 := honU1' v; have h2 := honU2' v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    · have nw3'' : ¬ U₁' D.w₃ := fun j => (D.O_ne_r_w j.last.1.last.1.last).2.2.2.1 rfl
      have w1 : Can G (onSet U₁' ⊞ single a₁ 2 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₃.1 (sU1' D.w₃ nw3'' uz') (hR_to_h3.trans (Can.move D.h₃w₃))
      exact D.deliver_of_can w1 w_U2_b1 fun v => by
        have hc := D.cover v; have hcv := hcov v; have hp1 := hP₁ v; have hp2 := hP₂ v
        have h1 := honU1' v; have h2 := honU2' v; unfold FFHH.O at hcv; simp only [addBoard]; omega
  · -- `U₂' ~ w₂`: `(U₂' ⊞ a₂ → w₂ (1)) + (b₂, h₂ → w₂ (1))` (first delivery) + `(R' → h₃ (2) → U₁ ⊞ P₁ → r (1))` (second delivery)!
    have nw2' : ¬ U₂' D.w₂ := fun j => (D.O_ne_r_w j.last.1.last.1.last).2.2.1 rfl
    have w1 : Can G (onSet U₂' ⊞ single a₂ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 (sU2' D.w₂ nw2' uz) (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
    have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
      comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
    obtain ⟨z₁, jz₁, z1h3⟩ := reach_unique_shell hKout_conn (M := U₁) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
      (Join.refl hh1K) ⟨jh₃, Gcut.nc⟩ (fun j => j.last.2.2 rfl) fun a b ha ab kb nb =>
        Classical.byContradiction fun bh3 => nb (ha.tail ab ⟨kb.1, kb.2, bh3⟩)
    have w2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet U₁ ⊞ D.P₁)) (single r 1) :=
      (((hR_to_h3.trans (Can.move (G.symm z1h3))).left (onSet U₁ ⊞ D.P₁)).trans
        ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
          simp only [addBoard]; omega
    exact D.deliver_of_can w1 w2 fun v => by
      have hc := D.cover v; have hcv := hcov v; have hp := hP₂ v; have hu2 := honU2' v
      unfold FFHH.O at hcv; simp only [addBoard]; omega
  · -- `U₂' ~ w₃`: `(U₂' ⊞ a₂ → w₃ (1)) + (R' → h₃ (2) → w₃ (1))` (first delivery) + `w_U1_b2` (second delivery)!
    have nw3' : ¬ U₂' D.w₃ := fun j => (D.O_ne_r_w j.last.1.last.1.last).2.2.2.1 rfl
    have w1 : Can G (onSet U₂' ⊞ single a₂ 2 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
      LeafFiveProof.can_join_door D.door₃.1 (sU2' D.w₃ nw3' uz) (hR_to_h3.trans (Can.move D.h₃w₃))
    exact D.deliver_of_can w1 w_U1_b2 fun v => by
      have hc := D.cover v; have hcv := hcov v; have hp := hP₂ v; have hu2 := honU2' v
      unfold FFHH.O at hcv; simp only [addBoard]; omega

/-- Closure of the `c = h₃` branch of `6A` (`FFHH`), given a maximal `GoodCut6A R h₃`! -/
theorem case_c_eq_h3 (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} (Gcut0 : D.GoodCut6A R D.h₃)
    (hmax : ∀ R_new c', D.GoodCut6A R_new c' → sites G R_new ≤ sites G R) :
    Delivers G C r 2 := by
  classical
  obtain ⟨R', Gcut, hsubRR, hconnR⟩ := Gcut0.shrink
  have hh4R : R' D.h₄ := Classical.byContradiction fun nh4 =>
    D.dh₃₄.symm (Gcut.exitK D.x₄ D.h₄ Gcut.x4 D.x₄h₄ jh₄ nh4)
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R' v
  let K_out' : V → Prop := fun v => D.K v ∧ ¬ R' v ∧ v ≠ D.h₃
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have wr := D.w_ne_r
  -- Step 1: `R' ⊞ P₃₄` delivers EITHER `w₃/w₄ (2)` (so `r (1)`) OR `h₃ (2)` (`upN_region_two_pairs`)!
  have hR_dich : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single r 1) ∨
      Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single D.h₃ 2) := by
    let D3 : V → Prop := fun v => v = D.h₃ ∨ v = D.w₃ ∨ v = D.w₄
    have nrR : ¬ R' r := fun h => (D.O_ne_r_w (Gcut.sub r h).last).1 rfl
    have dr3 : ¬ D3 r := fun h => h.elim (D.O_ne_r_w D.O_h₃).1.symm (fun h => h.elim wr.2.2.1.symm wr.2.2.2.symm)
    have disj3 : ∀ v, R' v → ¬ D3 v := fun v rv hd => by
      have ov := (Gcut.sub v rv).last
      rcases hd with rfl | rfl | rfl
      · exact Gcut.nc rv
      · exact (D.O_ne_r_w ov).2.2.2.1 rfl
      · exact (D.O_ne_r_w ov).2.2.2.2 rfl
    have few3 : sites G D3 ≤ 3 := by
      have h1 := sites_or (G := G) (fun v => v = D.h₃) (fun v => v = D.w₃ ∨ v = D.w₄)
      have h2 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄)
      have := sites_eq_one_6a (G := G) D.h₃; have := sites_eq_one_6a (G := G) D.w₃; have := sites_eq_one_6a (G := G) D.w₄
      dsimp only [D3]; omega
    let U34 : Board V := single D.x₃ 1 ⊞ single D.x₄ 1
    have mU34 : mass G U34 = 2 := by show mass G (single D.x₃ 1 ⊞ single D.x₄ 1) = 2; simp only [mass_add, mass_single]
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (U := U34) nrR dr3 disj3
      (fun u v hu uv => by rcases Gcut.ex_all D u v hu uv with h | h | h | h; exact .inl h; exact .inr (.inl h); exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h)))
      (fun v hv => by
        by_cases e3 : v = D.x₃; · exact e3 ▸ Gcut.x3
        by_cases e4 : v = D.x₄; · exact e4 ▸ Gcut.x4
        simp [U34, addBoard, single, e3, e4] at hv) (by omega) few3
    have hcan : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single d 2) :=
      (Can.deliver.2 hdel).more fun v => by simp only [U34, addBoard, Nat.mul_add, two_mul_single_6a]; omega
    rcases hd with rfl | rfl | rfl
    · exact .inr hcan
    · exact .inl (hcan.trans (Can.move D.door₃.1))
    · exact .inl (hcan.trans (Can.move D.door₄.1))
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hh1K : K_out' D.h₁ := ⟨D.K_h₁, Gcut.nh1, D.dh₁₃⟩
  have hh2K : K_out' D.h₂ := ⟨j12, Gcut.nh2, D.dh₂₃⟩
  -- Split into **Subcase 3B (`Join G K_out' h₁ h₂`)** vs **Subcase 3A (`¬ Join G K_out' h₁ h₂`)**!
  have hKeq12 : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
  by_cases j12_out : Join G K_out' D.h₁ D.h₂
  · -- **SUBCASE 3B: `Join G K_out' D.h₁ D.h₂`!**
    have ha1K' : K_out' a₁ := ⟨D.sP₁_K a₁ (by rw [hP₁ a₁]; simp [single]; omega),
      fun rv => D.dh₁₃ (Gcut.exitK a₁ D.h₁ rv ha₁ D.K_h₁ Gcut.nh1),
      fun e => by have hc := D.cover D.h₃; have := hP₁ a₁; rw [e] at this; simp [onSet, D.ch₃] at hc; simp [single] at this; omega⟩
    have hrest : Can G (onSet K_out' ⊞ D.P₁ ⊞ D.P₂) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D.f₂ (((Join.refl ha1K').tail ha₁ hh1K).trans j12_out)).more fun v => by
        have hp := hP₁ v
        by_cases e : v = a₁; · subst v; simp [addBoard, single, hp]; omega
        simp [addBoard, single, e]
    rcases hR_dich with hRwin | hR_to_h3
    · exact D.deliver_of_can hRwin hrest fun v => by
        have hc := D.cover v
        have hon : onSet R' v + onSet K_out' v ≤ onSet D.O v := by
          by_cases rv : R' v; · have nk : ¬ K_out' v := fun h => h.2.1 rv; simp [onSet, O, rv, nk, (Gcut.sub v rv).last]
          by_cases kv : K_out' v; · simp [onSet, O, rv, kv, kv.1.last]
          simp [onSet, rv, kv]
        unfold FFHH.O at hon; simp only [addBoard]; omega
    rcases D.R_no_w3_and_core Gcut hconnR hh4R hrest with hwin | ⟨_, hno4, hR_nw3, hRcore_nw4⟩
    · exact hwin
    rcases D.extract_M1_3B j12 jh₃ jh₄ Gcut0 hmax Gcut hsubRR hh4R hR_to_h3 j12_out with
      hwin | ⟨M₁, q₁, sub1, conn1, hh1, sP1, hq1, ex1⟩
    · exact hwin
    have Gcut0_12 : D.swap12.GoodCut6A R D.h₃ :=
      ⟨fun v rv => (hKeq12 v).2 (Gcut0.sub v rv), Gcut0.x3, Gcut0.x4, (hKeq12 D.h₃).2 jh₃, Gcut0.nc,
       fun u v hu uv kv nrv => Gcut0.exitK u v hu uv ((hKeq12 v).1 kv) nrv, Gcut0.noR, Gcut0.no2, Gcut0.no1⟩
    have Gcut_12 : D.swap12.GoodCut6A R' D.h₃ :=
      ⟨fun v rv => (hKeq12 v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq12 D.h₃).2 jh₃, Gcut.nc,
       fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq12 v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
    have hmax12 : ∀ R_new c', D.swap12.GoodCut6A R_new c' → sites G R_new ≤ sites G R := fun R_new c' Gnew =>
      hmax R_new c' ⟨fun v rv => (hKeq12 v).1 (Gnew.sub v rv), Gnew.x3, Gnew.x4, (hKeq12 c').1 Gnew.cK, Gnew.nc,
        fun u v hu uv kv nrv => Gnew.exitK u v hu uv ((hKeq12 v).2 kv) nrv, Gnew.noR, Gnew.no2, Gnew.no1⟩
    have j21_out : Join G (fun v => D.swap12.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₂ D.h₁ :=
      j12_out.symm.mono fun v hv => ⟨(hKeq12 v).2 hv.1, hv.2⟩
    rcases D.swap12.extract_M1_3B ((hKeq12 D.h₁).2 D.K_h₁) ((hKeq12 D.h₃).2 jh₃) ((hKeq12 D.h₄).2 jh₄)
      Gcut0_12 hmax12 Gcut_12 hsubRR hh4R hR_to_h3 j21_out with
      hwin | ⟨M₂, q₂, sub2', conn2, hh2, sP2, hq2', ex2⟩
    · exact hwin
    have sub2 : ∀ v, M₂ v → D.K v ∧ ¬ R' v ∧ v ≠ D.h₁ ∧ v ≠ D.h₃ := fun v mv =>
      have h := sub2' v mv; ⟨(hKeq12 v).1 h.1, h.2⟩
    have hq2 : D.K q₂ ∧ ¬ R' q₂ ∧ ¬ M₂ q₂ := ⟨(hKeq12 q₂).1 hq2'.1, hq2'.2⟩
    -- Key 8-line observation: `M₁ q₂ ∧ M₂ q₁` is impossible because `M₁ ∪ M₂` would have NO `K_out`-exit!
    have no_cross : ¬ (M₁ q₂ ∧ M₂ q₁) := fun ⟨mq2, mq1⟩ => by
      let U : V → Prop := fun v => M₁ v ∨ M₂ v
      have nh3U : ¬ U D.h₃ := fun h => h.elim (fun m => (sub1 _ m).2.2.2 rfl) (fun m => (sub2 _ m).2.2.2 rfl)
      obtain ⟨a, b, ua, kb, nub, ab⟩ := exists_shell_of_conn hKout_conn ⟨D.K_h₁, Gcut.nh1⟩ (.inl hh1) ⟨jh₃, Gcut.nc⟩ nh3U
      rcases ua with m1a | m2a
      · rcases ex1 a b m1a ab with m1b | rfl | rfl
        · exact nub (.inl m1b)
        · exact nub (.inr mq1)
        · exact (D.O_ne_r_w kb.1.last).2.1 rfl
      · rcases ex2 a b m2a ab with m2b | rfl | rfl
        · exact nub (.inr m2b)
        · exact nub (.inl mq2)
        · exact (D.O_ne_r_w kb.1.last).2.2.1 rfl
    have disj12 : ∀ v, M₁ v → ¬ M₂ v := fun v m1v m2v => by
      have nh1_2 : ¬ M₂ D.h₁ := fun h => (sub2 _ h).2.2.1 rfl
      have nh2_1 : ¬ M₁ D.h₂ := fun h => (sub1 _ h).2.2.1 rfl
      obtain ⟨a, b, m2a, m1b, nm2b, ab⟩ := exists_shell_of_conn conn1 m1v m2v hh1 nh1_2
      have bq2 : b = q₂ := by
        rcases ex2 a b m2a ab with h | h | h
        · exact absurd h nm2b
        · exact h
        · exact absurd rfl (h ▸ (D.O_ne_r_w (sub1 b m1b).1.last).2.2.1)
      obtain ⟨c, d, m1c, m2d, nm1d, cd⟩ := exists_shell_of_conn conn2 m2v m1v hh2 nh2_1
      have dq1 : d = q₁ := by
        rcases ex1 c d m1c cd with h | h | h
        · exact absurd h nm1d
        · exact h
        · exact absurd rfl (h ▸ (D.O_ne_r_w (sub2 d m2d).1.last).2.1)
      exact no_cross ⟨bq2 ▸ m1b, dq1 ▸ m2d⟩
    have ex1K : ∀ a b, M₁ a → G.adj a b → K_out b → ¬ M₁ b → b = q₁ := fun a b ma ab kb nmb => by
      rcases ex1 a b ma ab with h | h | h
      · exact absurd h nmb
      · exact h
      · exact absurd rfl (h ▸ (D.O_ne_r_w kb.1.last).2.1)
    have ex2K : ∀ a b, M₂ a → G.adj a b → K_out b → ¬ M₂ b → b = q₂ := fun a b ma ab kb nmb => by
      rcases ex2 a b ma ab with h | h | h
      · exact absurd h nmb
      · exact h
      · exact absurd rfl (h ▸ (D.O_ne_r_w kb.1.last).2.2.1)
    have nq1M2 : ¬ M₂ q₁ := fun mq1 => by
      obtain ⟨z₁, jz₁, zq⟩ := reach_unique_shell hKout_conn (M := M₁) (fun _ m => ⟨(sub1 _ m).1, (sub1 _ m).2.1⟩)
        hh1 ⟨hq1.1, hq1.2.1⟩ hq1.2.2 ex1K
      rcases ex2 q₁ z₁ mq1 (G.symm zq) with m2z | zq2 | zw2
      · exact disj12 z₁ jz₁.last m2z
      · exact no_cross ⟨zq2 ▸ jz₁.last, mq1⟩
      · exact (D.O_ne_r_w (sub1 z₁ jz₁.last).1.last).2.2.1 zw2
    have nq2M1 : ¬ M₁ q₂ := fun mq2 => by
      obtain ⟨z₂, jz₂, zq⟩ := reach_unique_shell hKout_conn (M := M₂) (fun _ m => ⟨(sub2 _ m).1, (sub2 _ m).2.1⟩)
        hh2 ⟨hq2.1, hq2.2.1⟩ hq2.2.2 ex2K
      rcases ex1 q₂ z₂ mq2 (G.symm zq) with m1z | zq1 | zw1
      · exact disj12 z₂ m1z jz₂.last
      · exact no_cross ⟨mq2, zq1 ▸ jz₂.last⟩
      · exact (D.O_ne_r_w (sub2 z₂ jz₂.last).1.last).2.1 zw1
    have hKno1 : ∀ a b, (K_out a ∧ ¬ M₁ a) → (K_out b ∧ ¬ M₁ b) → Join G (fun v => K_out v ∧ ¬ M₁ v) a b :=
      fun a b ha hb => comp_compl_of_shell_one hKout_conn ex1K ha.1 ha.2 hb.1 hb.2
    have connMid : ∀ a b, (D.K a ∧ ¬ R' a ∧ ¬ M₁ a ∧ ¬ M₂ a) → (D.K b ∧ ¬ R' b ∧ ¬ M₁ b ∧ ¬ M₂ b) →
        Join G (fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v) a b := fun a b ha hb =>
      (comp_compl_of_shell_one hKno1 (fun u v hu uv kv nmu => ex2K u v hu uv kv.1 nmu)
        ⟨⟨ha.1, ha.2.1⟩, ha.2.2.1⟩ ha.2.2.2 ⟨⟨hb.1, hb.2.1⟩, hb.2.2.1⟩ hb.2.2.2).mono fun _ h =>
        ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    exact D.trio_h3_dispatch j12 jh₃ jh₄ Gcut hh4R hR_to_h3 hno4 hR_nw3 hRcore_nw4
      (fun v m => ⟨(sub1 v m).1, (sub1 v m).2.1, (sub1 v m).2.2.2⟩)
      (fun v m => ⟨(sub2 v m).1, (sub2 v m).2.1, (sub2 v m).2.2.2⟩)
      disj12 hh1 hh2 sP1 sP2 ⟨hq1.1, hq1.2.1, hq1.2.2, nq1M2⟩ ⟨hq2.1, hq2.2.1, nq2M1, hq2.2.2⟩
      ex1 ex2 connMid
  · -- **SUBCASE 3A: `¬ Join G K_out' D.h₁ D.h₂`!**
    let U₁ : V → Prop := Join G K_out' D.h₁
    let U₂ : V → Prop := Join G K_out' D.h₂
    have hdisj12 : ∀ v, U₁ v → ¬ U₂ v := fun v a b => j12_out (a.trans b.symm)
    have hP1U1 : ∀ v, 1 ≤ D.P₁ v → U₁ v := fun v hv => by
      have vh1 : G.adj v D.h₁ := by
        by_cases e1 : v = a₁; · exact e1 ▸ ha₁
        by_cases e2 : v = b₁; · exact e2 ▸ hb₁
        rw [hP₁ v] at hv; simp [single, e1, e2] at hv
      have kv : D.K v := D.sP₁_K v hv
      have nrv : ¬ R' v := fun rv => D.dh₁₃ (Gcut.exitK v D.h₁ rv vh1 D.K_h₁ Gcut.nh1)
      have nh3 : v ≠ D.h₃ := fun e => by have hc := D.cover D.h₃; rw [e] at hv; simp [onSet, D.ch₃] at hc; omega
      exact (Join.refl hh1K).tail (G.symm vh1) ⟨kv, nrv, nh3⟩
    have hP2U2 : ∀ v, 1 ≤ D.P₂ v → U₂ v := fun v hv => by
      have vh2 : G.adj v D.h₂ := by
        by_cases e1 : v = a₂; · exact e1 ▸ ha₂
        by_cases e2 : v = b₂; · exact e2 ▸ hb₂
        rw [hP₂ v] at hv; simp [single, e1, e2] at hv
      have kv : D.K v := D.sP₂_K j12 v hv
      have nrv : ¬ R' v := fun rv => D.dh₂₃ (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2)
      have nh3 : v ≠ D.h₃ := fun e => by have hc := D.cover D.h₃; rw [e] at hv; simp [onSet, D.ch₃] at hc; omega
      exact (Join.refl hh2K).tail (G.symm vh2) ⟨kv, nrv, nh3⟩
    have hcov_U : ∀ v, onSet U₁ v + onSet U₂ v + onSet R' v + single D.h₃ 1 v ≤ onSet D.O v := fun v => by
      by_cases e : v = D.h₃
      · subst v
        have n1 : ¬ U₁ D.h₃ := fun j => j.last.2.2 rfl
        have n2 : ¬ U₂ D.h₃ := fun j => j.last.2.2 rfl
        simp [onSet, O, single, n1, n2, Gcut.nc, D.O_h₃]
      · by_cases u1 : U₁ v; · simp [onSet, O, single, e, u1, hdisj12 v u1, u1.last.2.1, u1.last.1.last]
        by_cases u2 : U₂ v; · simp [onSet, O, single, e, u1, u2, u2.last.2.1, u2.last.1.last]
        by_cases rv : R' v; · simp [onSet, O, single, e, u1, u2, rv, (Gcut.sub v rv).last]
        simp [onSet, single, e, u1, u2, rv]
    have hU1_exK : ∀ a b, U₁ a → G.adj a b → K_out b → ¬ U₁ b → b = D.h₃ := fun a b ha ab kb nb =>
      Classical.byContradiction fun bh3 => nb (ha.tail ab ⟨kb.1, kb.2, bh3⟩)
    have hU2_exK : ∀ a b, U₂ a → G.adj a b → K_out b → ¬ U₂ b → b = D.h₃ := fun a b ha ab kb nb =>
      Classical.byContradiction fun bh3 => nb (ha.tail ab ⟨kb.1, kb.2, bh3⟩)
    obtain ⟨z₁, jz₁, z1h3⟩ := reach_unique_shell hKout_conn (M := U₁) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
      (Join.refl hh1K) ⟨jh₃, Gcut.nc⟩ (fun j => j.last.2.2 rfl) hU1_exK
    obtain ⟨z₂, jz₂, z2h3⟩ := reach_unique_shell hKout_conn (M := U₂) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
      (Join.refl hh2K) ⟨jh₃, Gcut.nc⟩ (fun j => j.last.2.2 rfl) hU2_exK
    have w_R_U2 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet U₂ ⊞ D.P₂)) (single r 1) := by
      rcases hR_dich with hRwin | hR_to_h3
      · exact hRwin.more fun v => by simp only [addBoard]; omega
      · exact (((hR_to_h3.trans (Can.move (G.symm z2h3))).left (onSet U₂ ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
            simp only [addBoard]; omega
    have w_R_U1 : Can G (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet U₁ ⊞ D.P₁)) (single r 1) := by
      rcases hR_dich with hRwin | hR_to_h3
      · exact hRwin.more fun v => by simp only [addBoard]; omega
      · exact (((hR_to_h3.trans (Can.move (G.symm z1h3))).left (onSet U₁ ⊞ D.P₁)).trans
          ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega)).more fun v => by
            simp only [addBoard]; omega
    -- Clear `U₁ ~ r`, `U₂ ~ r`, `U₁ ~ w₄`, `U₂ ~ w₄`!
    have send_U1 : ∀ {u d : V}, U₁ u → G.adj u d → ¬ U₁ d → Can G (onSet U₁ ⊞ D.P₁) (single d 1) := fun {u d} hu ud nd =>
      ((((Can.move ha₁).add (Can.move hb₁)).less (U := single D.h₁ 2) fun x => by
          by_cases e : x = D.h₁ <;> simp [addBoard, single, e]).left (onSet U₁))
        |>.trans ((D.send_one_from_comp (Join.in_comp hu (.refl hh1K)) ud nd).more fun x => by simp only [addBoard, U₁]; omega)
        |>.more fun x => by have := hP₁ x; simp only [addBoard]; omega
    have send_U2 : ∀ {u d : V}, U₂ u → G.adj u d → ¬ U₂ d → Can G (onSet U₂ ⊞ D.P₂) (single d 1) := fun {u d} hu ud nd =>
      ((((Can.move ha₂).add (Can.move hb₂)).less (U := single D.h₂ 2) fun x => by
          by_cases e : x = D.h₂ <;> simp [addBoard, single, e]).left (onSet U₂))
        |>.trans ((D.send_one_from_comp (Join.in_comp hu (.refl hh2K)) ud nd).more fun x => by simp only [addBoard, U₂]; omega)
        |>.more fun x => by have := hP₂ x; simp only [addBoard]; omega
    by_cases u1r' : ∃ u, U₁ u ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := u1r'
      exact D.deliver_of_can (send_U1 hu ur (fun j => (D.O_ne_r_w j.last.1.last).1 rfl)) w_R_U2 fun v => by
        have hc := D.cover v; have hcv := hcov_U v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases u2r : ∃ u, U₂ u ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := u2r
      exact D.deliver_of_can (send_U2 hu ur (fun j => (D.O_ne_r_w j.last.1.last).1 rfl)) w_R_U1 fun v => by
        have hc := D.cover v; have hcv := hcov_U v; unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases u1w4 : ∃ u, U₁ u ∧ G.adj u D.w₄
    · obtain ⟨u, hu, uw⟩ := u1w4
      have w1 : Can G (onSet U₁ ⊞ D.P₁ ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 (send_U1 hu uw (fun j => (D.O_ne_r_w j.last.1.last).2.2.2.2 rfl))
          (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      have w2 : Can G (single D.x₃ 2 ⊞ single D.h₃ 1 ⊞ (onSet U₂ ⊞ D.P₂)) (single r 1) :=
        (((((D.pair_to_hub_extra D.x₃h₃).trans (Can.move (G.symm z2h3))).left (onSet U₂ ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega))).more fun v => by
            simp only [addBoard]; omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hcv := hcov_U v
        have hh4 : single D.h₄ 1 v ≤ onSet R' v := by
          by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
          simp [single, e]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
    by_cases u2w4 : ∃ u, U₂ u ∧ G.adj u D.w₄
    · obtain ⟨u, hu, uw⟩ := u2w4
      have w1 : Can G (onSet U₂ ⊞ D.P₂ ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 (send_U2 hu uw (fun j => (D.O_ne_r_w j.last.1.last).2.2.2.2 rfl))
          (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      have w2 : Can G (single D.x₃ 2 ⊞ single D.h₃ 1 ⊞ (onSet U₁ ⊞ D.P₁)) (single r 1) :=
        (((((D.pair_to_hub_extra D.x₃h₃).trans (Can.move (G.symm z1h3))).left (onSet U₁ ⊞ D.P₁)).trans
          ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega))).more fun v => by
            simp only [addBoard]; omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hcv := hcov_U v
        have hh4 : single D.h₄ 1 v ≤ onSet R' v := by
          by_cases e : v = D.h₄; · subst v; simp [onSet, single, hh4R]
          simp [single, e]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
    have hU1_nr : ∀ u, U₁ u → ¬ G.adj u r := fun u hu ur => u1r' ⟨u, hu, ur⟩
    have hU2_nr : ∀ u, U₂ u → ¬ G.adj u r := fun u hu ur => u2r ⟨u, hu, ur⟩
    have hU1_nw4 : ∀ u, U₁ u → ¬ G.adj u D.w₄ := fun u hu uw => u1w4 ⟨u, hu, uw⟩
    have hU2_nw4 : ∀ u, U₂ u → ¬ G.adj u D.w₄ := fun u hu uw => u2w4 ⟨u, hu, uw⟩
    -- Clear `U₁ ~ w₂` and `U₂ ~ w₁`!
    by_cases u1w2 : ∃ u, U₁ u ∧ G.adj u D.w₂
    · rcases hR_dich with hRwin | hR_to_h3
      · obtain ⟨u, hu, uw⟩ := u1w2
        have w1 : Can G (onSet U₁ ⊞ D.P₁ ⊞ (D.P₂ ⊞ single D.h₂ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₂.door.1 (send_U1 hu uw (fun j => (D.O_ne_r_w j.last.1.last).2.2.1 rfl))
            ((LeafFiveProof.full_neutral D.f₂).less fun x => by
              by_cases e : x = D.w₂; · subst x; simp [addBoard, single, (D.O_ne_r_w D.O_h₂).2.2.1.symm]
              simp [single, e])
        exact D.deliver_of_can w1 hRwin fun v => by
          have hc := D.cover v; have hcv := hcov_U v
          have hh2 : single D.h₂ 1 v ≤ onSet U₂ v := by
            by_cases e : v = D.h₂; · subst v; simp [onSet, single, U₂, Join.refl hh2K]
            simp [single, e]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
      · exact D.clear_U1_w2_3A j12 jh₃ jh₄ Gcut hh4R hR_to_h3 j12_out hU1_nr hU2_nr hU1_nw4 hU2_nw4 u1w2
    by_cases u2w1 : ∃ u, U₂ u ∧ G.adj u D.w₁
    · rcases hR_dich with hRwin | hR_to_h3
      · obtain ⟨u, hu, uw⟩ := u2w1
        have w1 : Can G (onSet U₂ ⊞ D.P₂ ⊞ (D.P₁ ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 (send_U2 hu uw (fun j => (D.O_ne_r_w j.last.1.last).2.1 rfl))
            ((LeafFiveProof.full_neutral D.f₁).less fun x => by
              by_cases e : x = D.w₁; · subst x; simp [addBoard, single, (D.O_ne_r_w D.O_h₁).2.1.symm]
              simp [single, e])
        exact D.deliver_of_can w1 hRwin fun v => by
          have hc := D.cover v; have hcv := hcov_U v
          have hh1 : single D.h₁ 1 v ≤ onSet U₁ v := by
            by_cases e : v = D.h₁; · subst v; simp [onSet, single, U₁, Join.refl hh1K]
            simp [single, e]
          unfold FFHH.O at hcv; simp only [addBoard]; omega
      · have Gcut_12 : D.swap12.GoodCut6A R' D.h₃ :=
          ⟨fun v rv => (hKeq12 v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq12 D.h₃).2 jh₃, Gcut.nc,
           fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq12 v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
        have hnd21 : ¬ Join G (fun v => D.swap12.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₂ D.h₁ := fun j =>
          j12_out (j.symm.mono fun v hv => ⟨(hKeq12 v).1 hv.1, hv.2⟩)
        have h12_to_U2 : ∀ u, Join G (fun v => D.swap12.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₂ u → U₂ u := fun u j =>
          j.mono fun v hv => ⟨(hKeq12 v).1 hv.1, hv.2⟩
        have h12_to_U1 : ∀ u, Join G (fun v => D.swap12.K v ∧ ¬ R' v ∧ v ≠ D.h₃) D.h₁ u → U₁ u := fun u j =>
          j.mono fun v hv => ⟨(hKeq12 v).1 hv.1, hv.2⟩
        obtain ⟨u, hu, uw⟩ := u2w1
        exact D.swap12.clear_U1_w2_3A ((hKeq12 D.h₁).2 D.K_h₁) ((hKeq12 D.h₃).2 jh₃) ((hKeq12 D.h₄).2 jh₄)
          Gcut_12 hh4R hR_to_h3 hnd21
          (fun v hv => hU2_nr v (h12_to_U2 v hv)) (fun v hv => hU1_nr v (h12_to_U1 v hv))
          (fun v hv => hU2_nw4 v (h12_to_U2 v hv)) (fun v hv => hU1_nw4 v (h12_to_U1 v hv))
          ⟨u, hu.mono fun v hv => ⟨(hKeq12 v).2 hv.1, hv.2⟩, uw⟩
    have hU1_nw2 : ∀ u, U₁ u → ¬ G.adj u D.w₂ := fun u hu uw => u1w2 ⟨u, hu, uw⟩
    have hU2_nw1 : ∀ u, U₂ u → ¬ G.adj u D.w₁ := fun u hu uw => u2w1 ⟨u, hu, uw⟩
    -- Now `N(U₁) ⊆ {h₃, w₁, w₃}` and `N(U₂) ⊆ {h₃, w₂, w₃}` (`≤ 3` each!) ⇒ build `hrest` via `upN_region_two_pairs`!
    have hU1_L1 : Can G (onSet U₁ ⊞ D.P₁) (single r 1) ∨ Can G (onSet U₁ ⊞ D.P₁) (single D.h₃ 2) := by
      let D3 : V → Prop := fun v => v = D.h₃ ∨ v = D.w₁ ∨ v = D.w₃
      have nrU : ¬ U₁ r := fun j => (D.O_ne_r_w j.last.1.last).1 rfl
      have dr3 : ¬ D3 r := fun h => h.elim (D.O_ne_r_w D.O_h₃).1.symm (fun h => h.elim wr.1.symm wr.2.2.1.symm)
      have disj3 : ∀ v, U₁ v → ¬ D3 v := fun v uv hd => by
        rcases hd with rfl | rfl | rfl
        · exact uv.last.2.2 rfl
        · exact (D.O_ne_r_w uv.last.1.last).2.1 rfl
        · exact (D.O_ne_r_w uv.last.1.last).2.2.2.1 rfl
      have few3 : sites G D3 ≤ 3 := by
        have h1 := sites_or (G := G) (fun v => v = D.h₃) (fun v => v = D.w₁ ∨ v = D.w₃)
        have h2 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₃)
        have := sites_eq_one_6a (G := G) D.h₃; have := sites_eq_one_6a (G := G) D.w₁; have := sites_eq_one_6a (G := G) D.w₃
        dsimp only [D3]; omega
      have exU : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ D3 v := fun u v hu uv => by
        by_cases ov : D.O v
        · have kv : D.K v := hu.last.1.tail uv ov
          by_cases rv : R' v
          · exact absurd (Gcut.exitK v u rv (G.symm uv) hu.last.1 hu.last.2.1) hu.last.2.2
          by_cases vh3 : v = D.h₃; · exact .inr (.inl vh3)
          exact .inl (hu.tail uv ⟨kv, rv, vh3⟩)
        · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
          · exact absurd uv (hU1_nr u hu)
          · exact .inr (.inr (.inl rfl))
          · exact absurd uv (hU1_nw2 u hu)
          · exact .inr (.inr (.inr rfl))
          · exact absurd uv (hU1_nw4 u hu)
      have mU : mass G (fun v => D.P₁ v / 2) = 2 := D.full_half_four D.f₁
      obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (U := fun v => D.P₁ v / 2) nrU dr3 disj3 exU
        (fun v hv => hP1U1 v (by omega)) (by omega) few3
      have hcan : Can G (onSet U₁ ⊞ D.P₁) (single d 2) := (Can.deliver.2 hdel).more fun v => by
        have ev := D.f₁.even v; simp only [addBoard]; omega
      rcases hd with rfl | rfl | rfl
      · exact .inr hcan
      · exact .inl (hcan.trans (Can.move D.f₁.door.1))
      · exact .inl (hcan.trans (Can.move D.door₃.1))
    have hU2_L1 : Can G (onSet U₂ ⊞ D.P₂) (single r 1) ∨ Can G (onSet U₂ ⊞ D.P₂) (single D.h₃ 2) := by
      let D3 : V → Prop := fun v => v = D.h₃ ∨ v = D.w₂ ∨ v = D.w₃
      have nrU : ¬ U₂ r := fun j => (D.O_ne_r_w j.last.1.last).1 rfl
      have dr3 : ¬ D3 r := fun h => h.elim (D.O_ne_r_w D.O_h₃).1.symm (fun h => h.elim wr.2.1.symm wr.2.2.1.symm)
      have disj3 : ∀ v, U₂ v → ¬ D3 v := fun v uv hd => by
        rcases hd with rfl | rfl | rfl
        · exact uv.last.2.2 rfl
        · exact (D.O_ne_r_w uv.last.1.last).2.2.1 rfl
        · exact (D.O_ne_r_w uv.last.1.last).2.2.2.1 rfl
      have few3 : sites G D3 ≤ 3 := by
        have h1 := sites_or (G := G) (fun v => v = D.h₃) (fun v => v = D.w₂ ∨ v = D.w₃)
        have h2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃)
        have := sites_eq_one_6a (G := G) D.h₃; have := sites_eq_one_6a (G := G) D.w₂; have := sites_eq_one_6a (G := G) D.w₃
        dsimp only [D3]; omega
      have exU : ∀ u v, U₂ u → G.adj u v → U₂ v ∨ D3 v := fun u v hu uv => by
        by_cases ov : D.O v
        · have kv : D.K v := hu.last.1.tail uv ov
          by_cases rv : R' v
          · exact absurd (Gcut.exitK v u rv (G.symm uv) hu.last.1 hu.last.2.1) hu.last.2.2
          by_cases vh3 : v = D.h₃; · exact .inr (.inl vh3)
          exact .inl (hu.tail uv ⟨kv, rv, vh3⟩)
        · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
          · exact absurd uv (hU2_nr u hu)
          · exact absurd uv (hU2_nw1 u hu)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr rfl))
          · exact absurd uv (hU2_nw4 u hu)
      have mU : mass G (fun v => D.P₂ v / 2) = 2 := D.full_half_four D.f₂
      obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (U := fun v => D.P₂ v / 2) nrU dr3 disj3 exU
        (fun v hv => hP2U2 v (by omega)) (by omega) few3
      have hcan : Can G (onSet U₂ ⊞ D.P₂) (single d 2) := (Can.deliver.2 hdel).more fun v => by
        have ev := D.f₂.even v; simp only [addBoard]; omega
      rcases hd with rfl | rfl | rfl
      · exact .inr hcan
      · exact .inl (hcan.trans (Can.move D.f₂.door.1))
      · exact .inl (hcan.trans (Can.move D.door₃.1))
    have hrest : Can G (onSet K_out' ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
      have hon : ∀ v, onSet U₁ v + onSet U₂ v ≤ onSet K_out' v := fun v => by
        by_cases u1 : U₁ v; · simp [onSet, u1, hdisj12 v u1, u1.last]
        by_cases u2 : U₂ v; · simp [onSet, u1, u2, u2.last]
        by_cases k : K_out' v <;> simp [onSet, u1, u2, k]
      rcases hU1_L1 with h1 | h1
      · exact h1.more fun v => by have := hon v; simp only [addBoard]; omega
      rcases hU2_L1 with h2 | h2
      · exact h2.more fun v => by have := hon v; simp only [addBoard]; omega
      exact (((h1.add h2).less (U := single D.h₃ 4) fun v => by
        by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.h₃w₃ D.door₃.1)).more fun v => by
          have := hon v; simp only [addBoard]; omega
    rcases hR_dich with hRwin | hR_to_h3
    · exact D.deliver_of_can hRwin hrest fun v => by
        have hc := D.cover v
        have hon : onSet R' v + onSet K_out' v ≤ onSet D.O v := by
          by_cases rv : R' v; · have nk : ¬ K_out' v := fun h => h.2.1 rv; simp [onSet, O, rv, nk, (Gcut.sub v rv).last]
          by_cases kv : K_out' v; · simp [onSet, O, rv, kv, kv.1.last]
          simp [onSet, rv, kv]
        unfold FFHH.O at hon; simp only [addBoard]; omega
    rcases D.R_no_w3_and_core Gcut hconnR hh4R hrest with hwin | ⟨_, hno4, hR_nw3, hRcore_nw4⟩
    · exact hwin
    -- Extract `(M₁, q₁)` inside `U₁` and `(M₂, q₂)` inside `U₂` via `menger2_cut_or_flow`!
    have cut_in_U1 : Delivers G C r 2 ∨ ∃ M : V → Prop, ∃ q : V,
        (∀ v, M v → U₁ v) ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
        ((U₁ q ∨ q = D.h₃) ∧ ¬ M q) ∧ (∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = D.w₁) := by
      rcases D.menger2_cut_or_flow (fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha) ⟨z₁, jz₁.last, z1h3⟩
          D.f₁.four D.f₁.even hP1U1 (D.O_ne_r_w D.O_h₃).2.2.2.1 (fun j => j.last.2.2 rfl)
          (fun j => (D.O_ne_r_w j.last.1.last).2.2.2.1 rfl) with
        hflow | ⟨M₀, q, subM, sPM, noW3, hq_c, hexM, _⟩
      · left
        have w1_step : Can G (single D.w₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
          LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) (hR_to_h3.trans (Can.move D.h₃w₃))
        have w2_step : Can G (single D.h₃ 1 ⊞ (single D.h₃ 1 ⊞ (onSet U₂ ⊞ D.P₂))) (single r 1) :=
          ((((Can.refl (single D.h₃ 1 ⊞ single D.h₃ 1)).less (U := single D.h₃ 2) fun v => by
              by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (Can.move (G.symm z2h3))).left (onSet U₂ ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ jz₂.symm).more fun v => by simp only [addBoard]; omega)
            |>.more fun v => by simp only [addBoard]; omega
        refine Can.deliver.1 ((hflow.left ((onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (single D.h₃ 1 ⊞ (onSet U₂ ⊞ D.P₂)))).trans
          (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hcv := hcov_U v; dsimp only [U₁] at hcv; unfold FFHH.O at hcv; simp only [addBoard]; omega
      · by_cases hh1M : M₀ D.h₁
        · right
          let M : V → Prop := Join G M₀ D.h₁
          have hqU : (U₁ q ∨ q = D.h₃) ∧ ¬ M q :=
            hq_c.elim (fun e => ⟨.inr e, fun j => (subM _ j.last).last.2.2 e⟩)
              (fun h => ⟨.inl h.1, fun j => h.2 j.last⟩)
          refine ⟨M, q, fun v j => subM v j.last, .refl hh1M, fun v hv => ?_, hqU, fun u v hu uv => ?_⟩
          · have vh1 : G.adj v D.h₁ := by
              by_cases e1 : v = a₁; · exact e1 ▸ ha₁
              by_cases e2 : v = b₁; · exact e2 ▸ hb₁
              rw [hP₁ v] at hv; simp [single, e1, e2] at hv
            exact (Join.refl hh1M).tail (G.symm vh1) (sPM v hv)
          · by_cases ov : D.O v
            · have kv : D.K v := (subM u hu.last).last.1.tail uv ov
              by_cases rv : R' v
              · exact absurd (Gcut.exitK v u rv (G.symm uv) (subM u hu.last).last.1 (subM u hu.last).last.2.1) (subM u hu.last).last.2.2
              by_cases mv : M₀ v; · exact .inl (hu.tail uv mv)
              by_cases u1v : U₁ v; · exact .inr (.inl (hexM u v hu.last uv (.inl u1v) mv))
              have vh3 : v = D.h₃ := hU1_exK u v (subM u hu.last) uv ⟨kv, rv⟩ u1v
              exact .inr (.inl (hexM u v hu.last uv (.inr vh3) mv))
            · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
              rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd uv (hU1_nr u (subM u hu.last))
              · exact .inr (.inr rfl)
              · exact absurd uv (hU1_nw2 u (subM u hu.last))
              · exact absurd uv (noW3 u hu.last)
              · exact absurd uv (hU1_nw4 u (subM u hu.last))
        · left
          have ha1M : M₀ a₁ := sPM a₁ (by rw [hP₁ a₁]; simp [single]; omega)
          have hq_eq : q = D.h₁ := (hexM a₁ D.h₁ ha1M ha₁ (.inl (.refl hh1K)) hh1M).symm
          let A₁ : V → Prop := Join G M₀ a₁
          have nrA : ¬ A₁ r := fun j => (D.O_ne_r_w (subM r j.last).last.1.last).1 rfl
          obtain ⟨u, z, hu, nz, uz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ (D.O_ne_r_w D.O_h₁).1 ⟨a₁, .refl ha1M⟩ nrA (fun _ _ => id)
          have hzw1 : z = D.w₁ := by
            by_cases oz : D.O z
            · have kz : D.K z := (subM u hu.last).last.1.tail uz oz
              by_cases rz : R' z
              · exact absurd (Gcut.exitK z u rz (G.symm uz) (subM u hu.last).last.1 (subM u hu.last).last.2.1) (subM u hu.last).last.2.2
              have nzm : ¬ M₀ z := fun mz => nz (hu.tail uz mz)
              by_cases u1z : U₁ z; · exact absurd (hq_eq ▸ hexM u z hu.last uz (.inl u1z) nzm) zh1
              have zh3 : z = D.h₃ := hU1_exK u z (subM u hu.last) uz ⟨kz, rz⟩ u1z
              exact absurd (hq_eq ▸ hexM u z hu.last uz (.inr zh3) nzm) zh1
            · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
              rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd uz (hU1_nr u (subM u hu.last))
              · rfl
              · exact absurd uz (hU1_nw2 u (subM u hu.last))
              · exact absurd uz (noW3 u hu.last)
              · exact absurd uz (hU1_nw4 u (subM u hu.last))
          have nw1A : ¬ A₁ D.w₁ := fun j => (D.O_ne_r_w (subM _ j.last).last.1.last).2.1 rfl
          have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₁.door.1 (D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) (hzw1 ▸ uz) nw1A)
              (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
          exact D.deliver_of_can w1 w_R_U2 fun v => by
            have hc := D.cover v; have hcv := hcov_U v; have hp := hP₁ v
            have hon : onSet A₁ v + single D.h₁ 1 v ≤ onSet U₁ v := by
              by_cases e : v = D.h₁
              · subst v; have na : ¬ A₁ D.h₁ := fun j => hh1M j.last
                simp [onSet, single, na, U₁, Join.refl hh1K]
              · by_cases av : A₁ v; · simp [onSet, single, U₁, e, av, subM v av.last]
                simp [onSet, single, e, av]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
    rcases cut_in_U1 with hwin | ⟨M₁, q₁, sub1U, hh1, sP1, hq1U, ex1⟩
    · exact hwin
    have cut_in_U2 : Delivers G C r 2 ∨ ∃ M : V → Prop, ∃ q : V,
        (∀ v, M v → U₂ v) ∧ M D.h₂ ∧ (∀ v, 1 ≤ D.P₂ v → M v) ∧
        ((U₂ q ∨ q = D.h₃) ∧ ¬ M q) ∧ (∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = D.w₂) := by
      rcases D.menger2_cut_or_flow (fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha) ⟨z₂, jz₂.last, z2h3⟩
          D.f₂.four D.f₂.even hP2U2 (D.O_ne_r_w D.O_h₃).2.2.2.1 (fun j => j.last.2.2 rfl)
          (fun j => (D.O_ne_r_w j.last.1.last).2.2.2.1 rfl) with
        hflow | ⟨M₀, q, subM, sPM, noW3, hq_c, hexM, _⟩
      · left
        have w1_step : Can G (single D.w₃ 1 ⊞ (onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
          LeafFiveProof.can_join_door D.door₃.1 (Can.refl _) (hR_to_h3.trans (Can.move D.h₃w₃))
        have w2_step : Can G (single D.h₃ 1 ⊞ (single D.h₃ 1 ⊞ (onSet U₁ ⊞ D.P₁))) (single r 1) :=
          ((((Can.refl (single D.h₃ 1 ⊞ single D.h₃ 1)).less (U := single D.h₃ 2) fun v => by
              by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans (Can.move (G.symm z1h3))).left (onSet U₁ ⊞ D.P₁)).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ jz₁.symm).more fun v => by simp only [addBoard]; omega)
            |>.more fun v => by simp only [addBoard]; omega
        refine Can.deliver.1 ((hflow.left ((onSet R' ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞ (single D.h₃ 1 ⊞ (onSet U₁ ⊞ D.P₁)))).trans
          (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => ?_)
        have hc := D.cover v; have hcv := hcov_U v; dsimp only [U₂] at hcv; unfold FFHH.O at hcv; simp only [addBoard]; omega
      · by_cases hh2M : M₀ D.h₂
        · right
          let M : V → Prop := Join G M₀ D.h₂
          have hqU : (U₂ q ∨ q = D.h₃) ∧ ¬ M q :=
            hq_c.elim (fun e => ⟨.inr e, fun j => (subM _ j.last).last.2.2 e⟩)
              (fun h => ⟨.inl h.1, fun j => h.2 j.last⟩)
          refine ⟨M, q, fun v j => subM v j.last, .refl hh2M, fun v hv => ?_, hqU, fun u v hu uv => ?_⟩
          · have vh2 : G.adj v D.h₂ := by
              by_cases e1 : v = a₂; · exact e1 ▸ ha₂
              by_cases e2 : v = b₂; · exact e2 ▸ hb₂
              rw [hP₂ v] at hv; simp [single, e1, e2] at hv
            exact (Join.refl hh2M).tail (G.symm vh2) (sPM v hv)
          · by_cases ov : D.O v
            · have kv : D.K v := (subM u hu.last).last.1.tail uv ov
              by_cases rv : R' v
              · exact absurd (Gcut.exitK v u rv (G.symm uv) (subM u hu.last).last.1 (subM u hu.last).last.2.1) (subM u hu.last).last.2.2
              by_cases mv : M₀ v; · exact .inl (hu.tail uv mv)
              by_cases u2v : U₂ v; · exact .inr (.inl (hexM u v hu.last uv (.inl u2v) mv))
              have vh3 : v = D.h₃ := hU2_exK u v (subM u hu.last) uv ⟨kv, rv⟩ u2v
              exact .inr (.inl (hexM u v hu.last uv (.inr vh3) mv))
            · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
              rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd uv (hU2_nr u (subM u hu.last))
              · exact absurd uv (hU2_nw1 u (subM u hu.last))
              · exact .inr (.inr rfl)
              · exact absurd uv (noW3 u hu.last)
              · exact absurd uv (hU2_nw4 u (subM u hu.last))
        · left
          have ha2M : M₀ a₂ := sPM a₂ (by rw [hP₂ a₂]; simp [single]; omega)
          have hq_eq : q = D.h₂ := (hexM a₂ D.h₂ ha2M ha₂ (.inl (.refl hh2K)) hh2M).symm
          let A₂ : V → Prop := Join G M₀ a₂
          have nrA : ¬ A₂ r := fun j => (D.O_ne_r_w (subM r j.last).last.1.last).1 rfl
          obtain ⟨u, z, hu, nz, uz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1 ⟨a₂, .refl ha2M⟩ nrA (fun _ _ => id)
          have hzw2 : z = D.w₂ := by
            by_cases oz : D.O z
            · have kz : D.K z := (subM u hu.last).last.1.tail uz oz
              by_cases rz : R' z
              · exact absurd (Gcut.exitK z u rz (G.symm uz) (subM u hu.last).last.1 (subM u hu.last).last.2.1) (subM u hu.last).last.2.2
              have nzm : ¬ M₀ z := fun mz => nz (hu.tail uz mz)
              by_cases u2z : U₂ z; · exact absurd (hq_eq ▸ hexM u z hu.last uz (.inl u2z) nzm) zh2
              have zh3 : z = D.h₃ := hU2_exK u z (subM u hu.last) uz ⟨kz, rz⟩ u2z
              exact absurd (hq_eq ▸ hexM u z hu.last uz (.inr zh3) nzm) zh2
            · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
              rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd uz (hU2_nr u (subM u hu.last))
              · exact absurd uz (hU2_nw1 u (subM u hu.last))
              · rfl
              · exact absurd uz (noW3 u hu.last)
              · exact absurd uz (hU2_nw4 u (subM u hu.last))
          have nw2A : ¬ A₂ D.w₂ := fun j => (D.O_ne_r_w (subM _ j.last).last.1.last).2.2.1 rfl
          have w1 : Can G (onSet A₂ ⊞ single a₂ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 (D.send_one_from_comp (Join.in_comp hu (.refl ha2M)) (hzw2 ▸ uz) nw2A)
              (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          exact D.deliver_of_can w1 w_R_U1 fun v => by
            have hc := D.cover v; have hcv := hcov_U v; have hp := hP₂ v
            have hon : onSet A₂ v + single D.h₂ 1 v ≤ onSet U₂ v := by
              by_cases e : v = D.h₂
              · subst v; have na : ¬ A₂ D.h₂ := fun j => hh2M j.last
                simp [onSet, single, na, U₂, Join.refl hh2K]
              · by_cases av : A₂ v; · simp [onSet, single, U₂, e, av, subM v av.last]
                simp [onSet, single, e, av]
            unfold FFHH.O at hcv; simp only [addBoard]; omega
    rcases cut_in_U2 with hwin | ⟨M₂, q₂, sub2U, hh2, sP2, hq2U, ex2⟩
    · exact hwin
    have disj12 : ∀ v, M₁ v → ¬ M₂ v := fun v m1 m2 => hdisj12 v (sub1U v m1) (sub2U v m2)
    have hq1 : D.K q₁ ∧ ¬ R' q₁ ∧ ¬ M₁ q₁ ∧ ¬ M₂ q₁ :=
      hq1U.1.elim
        (fun u1 => ⟨u1.last.1, u1.last.2.1, hq1U.2, fun m2 => hdisj12 q₁ u1 (sub2U q₁ m2)⟩)
        (fun e => ⟨e ▸ jh₃, e ▸ Gcut.nc, hq1U.2, fun m2 => (sub2U q₁ m2).last.2.2 e⟩)
    have hq2 : D.K q₂ ∧ ¬ R' q₂ ∧ ¬ M₁ q₂ ∧ ¬ M₂ q₂ :=
      hq2U.1.elim
        (fun u2 => ⟨u2.last.1, u2.last.2.1, fun m1 => hdisj12 q₂ (sub1U q₂ m1) u2, hq2U.2⟩)
        (fun e => ⟨e ▸ jh₃, e ▸ Gcut.nc, fun m1 => (sub1U q₂ m1).last.2.2 e, hq2U.2⟩)
    have ex1K : ∀ a b, M₁ a → G.adj a b → K_out b → ¬ M₁ b → b = q₁ := fun a b ma ab kb nmb => by
      rcases ex1 a b ma ab with h | h | h
      · exact absurd h nmb
      · exact h
      · exact absurd rfl (h ▸ (D.O_ne_r_w kb.1.last).2.1)
    have ex2K : ∀ a b, M₂ a → G.adj a b → K_out b → ¬ M₂ b → b = q₂ := fun a b ma ab kb nmb => by
      rcases ex2 a b ma ab with h | h | h
      · exact absurd h nmb
      · exact h
      · exact absurd rfl (h ▸ (D.O_ne_r_w kb.1.last).2.2.1)
    have hKno1 : ∀ a b, (K_out a ∧ ¬ M₁ a) → (K_out b ∧ ¬ M₁ b) → Join G (fun v => K_out v ∧ ¬ M₁ v) a b :=
      fun a b ha hb => comp_compl_of_shell_one hKout_conn ex1K ha.1 ha.2 hb.1 hb.2
    have connMid : ∀ a b, (D.K a ∧ ¬ R' a ∧ ¬ M₁ a ∧ ¬ M₂ a) → (D.K b ∧ ¬ R' b ∧ ¬ M₁ b ∧ ¬ M₂ b) →
        Join G (fun v => D.K v ∧ ¬ R' v ∧ ¬ M₁ v ∧ ¬ M₂ v) a b := fun a b ha hb =>
      (comp_compl_of_shell_one hKno1 (fun u v hu uv kv nmu => ex2K u v hu uv kv.1 nmu)
        ⟨⟨ha.1, ha.2.1⟩, ha.2.2.1⟩ ha.2.2.2 ⟨⟨hb.1, hb.2.1⟩, hb.2.2.1⟩ hb.2.2.2).mono fun _ h =>
        ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    exact D.trio_h3_dispatch j12 jh₃ jh₄ Gcut hh4R hR_to_h3 hno4 hR_nw3 hRcore_nw4
      (fun v m => (sub1U v m).last) (fun v m => (sub2U v m).last)
      disj12 hh1 hh2 sP1 sP2 hq1 hq2 ex1 ex2 connMid

/-- Closure of the `c = h₄` branch of `6A` (`FFHH`), by `swap34` symmetry! -/
theorem case_c_eq_h4 (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} (Gcut0 : D.GoodCut6A R D.h₄)
    (hmax : ∀ R_new c', D.GoodCut6A R_new c' → sites G R_new ≤ sites G R) :
    Delivers G C r 2 := by
  have Gcut0' : D.swap34.GoodCut6A R D.h₄ :=
    ⟨Gcut0.sub, Gcut0.x4, Gcut0.x3, Gcut0.cK, Gcut0.nc, Gcut0.exitK, Gcut0.noR, Gcut0.no1, Gcut0.no2⟩
  have hmax' : ∀ R_new c', D.swap34.GoodCut6A R_new c' → sites G R_new ≤ sites G R := fun R_new c' Gnew =>
    hmax R_new c' ⟨Gnew.sub, Gnew.x4, Gnew.x3, Gnew.cK, Gnew.nc, Gnew.exitK, Gnew.noR, Gnew.no1, Gnew.no2⟩
  exact D.swap34.case_c_eq_h3 j12 jh₄ jh₃ Gcut0' hmax'

end FFHH
end Seven
#print axioms Seven.FFHH.trio_h3_dispatch
#print axioms Seven.FFHH.case_c_eq_h3
#print axioms Seven.FFHH.case_c_eq_h4
