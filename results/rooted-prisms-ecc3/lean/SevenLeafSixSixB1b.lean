import SevenLeafSixSixB1

/-! # Shape `6B` (`FFFs`), Part 1b: Lobe/Menger Helpers and Complete Closure of `FFFs.case_111`

    Proves:
    1. Lobe (`R₁'`) and behind-hub (`B₁`, `B₁f`, `B₁n`) fork / `L1` / `z(2)` helpers.
    2. Menger wrappers (`cut_K_no_own_door`, `menger_K1_two`, `menger_K1_three`, `menger_Oz_doors`).
    3. Subgraph wrappers for Engines 2, 3, 4 (`sub_cut_and_z_comp`, `sub_z_three_comps`, `sub_z_cut_qz`).
    4. Complete closure of **`FFFs.case_111`** (`¬ D.K₁ D.h₂ ∧ ¬ D.K₁ D.h₃ ∧ ¬ D.K₂ D.h₃`). -/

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

namespace FFFs
variable {C : Board V} (D : FFFs G r C)

/-! ## Section 1: Exact Pair Splitting, `L1` Exits, and Lobe / Behind-Hub Helpers -/

theorem full_two_pairs_eq (D : FFFs G r C) {P : Board V} {h w : V} (f : FullAt G r C P h w) :
    ∃ a b : V, G.adj a h ∧ G.adj b h ∧ ∀ v, P v = single a 2 v + single b 2 v := by
  obtain ⟨a, b, hle, ah, bh⟩ := full_two_pairs D f
  refine ⟨a, b, ah, bh, fun v => ?_⟩
  apply Classical.byContradiction; intro hne
  have hlt : single a 2 v + single b 2 v < P v := by have := hle v; omega
  have hbig : total G.verts (fun x => single a 2 x + single b 2 x + if x = v then 1 else 0) ≤ total G.verts P :=
    total_le_total fun x _ => by
      by_cases e : x = v
      · subst x; simp; omega
      · simp [e]; exact hle x
  rw [total_add, total_add, total_ite_eq G.nodup (G.complete v) 1] at hbig
  have m1 : total G.verts (single a 2) = 2 := mass_single (G := G) a 2
  have m2 : total G.verts (single b 2) = 2 := mass_single (G := G) b 2
  have m4 : total G.verts P = 4 := f.four
  omega

theorem K₁_no_r (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1)) :
    ∀ u, D.K₁ u → ¬ G.adj u r := fun u hu ur => by
  obtain ⟨a, pa, ah⟩ := LeafFiveProof.full_some_pair D.f₁
  have aK : D.K₁ a := D.sP₁_K₁ a (by omega)
  have nr : ¬ D.K₁ r := fun h => (D.O_ne_zeros h.last).1 rfl
  exact hno ((D.send_one_from_comp (D.K₁_conn a u aK hu) ur nr).more fun v => by
    by_cases e : v = a
    · subst v; simp [addBoard, single]; omega
    · simp [addBoard, single, e])

theorem K₁_no_door2 (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    {w : V} (wr : G.adj w r) : ¬ Delivers G (onSet D.K₁ ⊞ D.P₁) w 2 := fun hd =>
  hno ((Can.deliver.2 hd).trans (Can.move wr))

theorem K₁_L1_two_exits {t₁ t₂ : V} (t1r : t₁ ≠ r) (t2r : t₂ ≠ r) (nt1 : ¬ D.K₁ t₁) (nt2 : ¬ D.K₁ t₂)
    (ex : ∀ u v, D.K₁ u → G.adj u v → D.K₁ v ∨ v = t₁ ∨ v = t₂) :
    Delivers G (onSet D.K₁ ⊞ D.P₁) t₁ 2 ∨ Delivers G (onSet D.K₁ ⊞ D.P₁) t₂ 2 := by
  classical
  let Dex : V → Prop := fun v => v = t₁ ∨ v = t₂
  have nr : ¬ D.K₁ r := fun h => (D.O_ne_zeros h.last).1 rfl
  have dr : ¬ Dex r := fun h => h.elim t1r.symm t2r.symm
  have disj : ∀ v, D.K₁ v → ¬ Dex v := fun v kv h => h.elim (fun e => nt1 (e ▸ kv)) (fun e => nt2 (e ▸ kv))
  have few : sites G Dex ≤ 3 := by
    have h1 := sites_or (G := G) (fun v => v = t₁) (fun v => v = t₂)
    have s1 := sites_eq_one_6a (G := G) t₁; have s2 := sites_eq_one_6a (G := G) t₂
    unfold Dex; omega
  have hU : 2 ≤ mass G (fun v => D.P₁ v / 2) := by
    have h2 : total G.verts (fun v => D.P₁ v / 2 + D.P₁ v / 2) = mass G D.P₁ :=
      total_congr fun v _ => by have := D.f₁.even v; omega
    rw [total_add] at h2; have := D.f₁.four; unfold mass at *; omega
  obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nr dr disj ex
    (fun v hv => D.sP₁_K₁ v (by omega)) hU few
  have hdel' : Delivers G (onSet D.K₁ ⊞ D.P₁) d 2 :=
    delivers_mono (G := G) (fun v => by have := D.f₁.even v; simp only [addBoard]; omega) hdel
  exact hd.elim (fun e => .inl (e ▸ hdel')) (fun e => .inr (e ▸ hdel'))

theorem K₁_to_z2 (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    (ex : ∀ u v, D.K₁ u → G.adj u v → D.K₁ v ∨ v = D.w₁ ∨ v = D.z) :
    Delivers G (onSet D.K₁ ⊞ D.P₁) D.z 2 := by
  have nw1 : ¬ D.K₁ D.w₁ := fun h => (D.O_ne_zeros h.last).2.1 rfl
  have nz : ¬ D.K₁ D.z := fun h => (D.O_ne_zeros h.last).2.2.2.2 rfl
  rcases D.K₁_L1_two_exits D.w_ne_r.1 D.zr nw1 nz ex with hw1 | hz
  · exact absurd hw1 (D.K₁_no_door2 hno D.f₁.door.1)
  · exact hz

theorem win_with_z2_into_K₁ (hz : ∃ u, D.K₁ u ∧ G.adj u D.z) :
    Can G (onSet D.K₁ ⊞ D.P₁ ⊞ single D.z 2) (single r 1) := by
  obtain ⟨u, hu, uz⟩ := hz
  exact (((Can.move (G.symm uz)).left (onSet D.K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
    ((LeafFiveProof.full_win_with_extra D.f₁ (D.K₁_conn u D.h₁ hu D.K₁_h₁)).more fun v => by simp only [addBoard]; omega)

abbrev K₁' (D : FFFs G r C) (v : V) : Prop := D.K₁ v ∧ v ≠ D.h₁
abbrev R₁' (D : FFFs G r C) (v : V) : Prop := ∃ a, 1 ≤ D.P₁ a ∧ Join G D.K₁' a v
abbrev B₁ (D : FFFs G r C) (v : V) : Prop := D.K₁ v ∧ v ≠ D.h₁ ∧ ¬ D.R₁' v
abbrev B₁f (D : FFFs G r C) (v : V) : Prop := D.B₁ v ∧ Join G (fun x => x = D.z ∨ D.B₁ x) D.z v
abbrev B₁n (D : FFFs G r C) (v : V) : Prop := D.B₁ v ∧ ¬ D.B₁f v

theorem R₁'_sub {v : V} (hv : D.R₁' v) : D.K₁' v := by obtain ⟨_, _, j⟩ := hv; exact j.last
theorem R₁'_closed {u v : V} (hu : D.R₁' u) (uv : G.adj u v) (kv : D.K₁' v) : D.R₁' v := by
  obtain ⟨a, ha, j⟩ := hu; exact ⟨a, ha, j.tail uv kv⟩
theorem R₁'_supp {v : V} (hv : 1 ≤ D.P₁ v) : D.R₁' v :=
  ⟨v, hv, .refl ⟨D.sP₁_K₁ v hv, fun e => G.irrefl _ (e ▸ D.f₁.near v hv)⟩⟩
theorem R₁'_nh1 : ¬ D.R₁' D.h₁ := fun h => (D.R₁'_sub h).2 rfl

theorem join_K1'_in_R1' {a u : V} (ha : 1 ≤ D.P₁ a) (j : Join G D.K₁' a u) : Join G D.R₁' a u := by
  induction j with
  | refl h => exact .refl ⟨a, ha, .refl h⟩
  | @tail x y j' xy hy ih => exact ih.tail xy ⟨a, ha, j'.tail xy hy⟩

theorem B₁_closed {u v : V} (hu : D.B₁ u) (uv : G.adj u v) (kv : D.K₁' v) : D.B₁ v :=
  ⟨kv.1, kv.2, fun rv => hu.2.2 (D.R₁'_closed rv (G.symm uv) ⟨hu.1, hu.2.1⟩)⟩

theorem B₁_join_from_h1 {u : V} (hu : D.B₁ u) : ∃ y, G.adj D.h₁ y ∧ Join G D.B₁ y u := by
  obtain ⟨y, hy, jy⟩ := (D.K₁_conn D.h₁ u D.K₁_h₁ hu.1).leave_last hu.2.1.symm
  have hrev : ∀ {b}, Join G D.K₁' u b → Join G D.B₁ u b := by
    intro b j
    induction j with
    | refl _ => exact .refl hu
    | @tail p q _ pq hq ih => exact ih.tail pq (D.B₁_closed ih.last pq hq)
  exact ⟨y, hy, (hrev jy.symm).symm⟩

theorem lobe_fork {u t : V} (hu : D.R₁' u) (ut : G.adj u t) (nt : ¬ D.K₁ t) :
    Can G (onSet (fun v => D.R₁' v ∨ v = D.h₁) ⊞ D.P₁) (single D.w₁ 1 ⊞ single t 1) := by
  obtain ⟨a, b, ah, bh, hP⟩ := D.full_two_pairs_eq D.f₁
  obtain ⟨x, hx, jxu⟩ := hu
  have xab : x = a ∨ x = b := by
    have := hP x
    by_cases ea : x = a; · exact .inl ea
    by_cases eb : x = b; · exact .inr eb
    simp [single, ea, eb] at this; omega
  have go_ab : ∀ {p q : V}, G.adj q D.h₁ → (∀ v, D.P₁ v = single p 2 v + single q 2 v) →
      1 ≤ D.P₁ p → Join G D.K₁' p u →
      Can G (onSet (fun v => D.R₁' v ∨ v = D.h₁) ⊞ D.P₁) (single D.w₁ 1 ⊞ single t 1) := by
    intro p q qh hPq hp jpu
    have jR : Join G D.R₁' p u := D.join_K1'_in_R1' hp jpu
    have ntR : ¬ D.R₁' t := fun h => nt (D.R₁'_sub h).1
    have c1 : Can G (onSet D.R₁' ⊞ single p 2) (single t 1) := D.send_one_from_comp jR ut ntR
    have c2 : Can G (single q 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door qh D.f₁.hw
    exact (c2.add c1).more fun v => by
      have hpv := hPq v; simp only [single] at hpv
      by_cases e : v = D.h₁
      · subst v; simp [addBoard, onSet, single, D.R₁'_nh1]; omega
      · by_cases rv : D.R₁' v <;> simp [addBoard, onSet, single, e, rv] <;> omega
  rcases xab with rfl | rfl
  · exact go_ab bh hP hx jxu
  · exact go_ab ah (fun v => by rw [hP v]; omega) hx jxu

theorem lobe_no_r_w1 (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1)) :
    ∀ u, D.R₁' u → ¬ G.adj u r ∧ ¬ G.adj u D.w₁ := fun u hu => by
  refine ⟨fun ur => D.K₁_no_r hno u (D.R₁'_sub hu).1 ur, fun uw => hno ?_⟩
  have nw1 : ¬ D.K₁ D.w₁ := fun h => (D.O_ne_zeros h.last).2.1 rfl
  have c : Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₁ 1 ⊞ single D.w₁ 1) := (D.lobe_fork hu uw nw1).more fun v => by
    by_cases hv : D.R₁' v ∨ v = D.h₁
    · have kv : D.K₁ v := hv.elim (fun h => (D.R₁'_sub h).1) (fun e => e ▸ D.K₁_h₁)
      simp [addBoard, onSet, hv, kv]
    · simp [addBoard, onSet, hv]
  exact (c.less fun v => by by_cases e : v = D.w₁ <;> simp [addBoard, single, e]).trans (Can.move D.f₁.door.1)

theorem lobe_exits_some (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1)) :
    ∃ u t, D.R₁' u ∧ G.adj u t ∧ (t = D.w₂ ∨ t = D.w₃ ∨ t = D.z) := by
  obtain ⟨a, pa, _⟩ := LeafFiveProof.full_some_pair D.f₁
  have h1r : D.h₁ ≠ r := (D.O_ne_zeros D.O_h₁).1
  have nrR : ¬ D.R₁' r := fun h => (D.O_ne_zeros (D.R₁'_sub h).1.last).1 rfl
  obtain ⟨u, t, hu, nt, ut, th1, _⟩ := cutless_of_two D.conn D.R₁' D.h₁ h1r ⟨a, D.R₁'_supp (by omega)⟩ nrR (fun _ _ => id)
  have ntK : ¬ D.K₁ t := fun kt => nt (D.R₁'_closed hu ut ⟨kt, th1⟩)
  rcases D.ex_K₁ (D.R₁'_sub hu).1 ut with kt | rfl | rfl | rfl | rfl | rfl
  · exact absurd kt ntK
  · exact absurd ut (D.lobe_no_r_w1 hno u hu).1
  · exact absurd ut (D.lobe_no_r_w1 hno u hu).2
  · exact ⟨u, D.w₂, hu, ut, .inl rfl⟩
  · exact ⟨u, D.w₃, hu, ut, .inr (.inl rfl)⟩
  · exact ⟨u, D.z, hu, ut, .inr (.inr rfl)⟩

theorem behind_fork {u₁ u₂ t₁ t₂ : V} (hu₁ : D.R₁' u₁) (ut₁ : G.adj u₁ t₁) (nt₁ : ¬ D.K₁ t₁)
    (hu₂ : D.B₁ u₂) (ut₂ : G.adj u₂ t₂) (nt₂ : ¬ D.K₁ t₂) :
    Can G (onSet D.K₁ ⊞ D.P₁) (single t₁ 1 ⊞ single t₂ 1) := by
  obtain ⟨a, b, ah, bh, hP⟩ := D.full_two_pairs_eq D.f₁
  obtain ⟨x, hx, jxu⟩ := hu₁
  have xab : x = a ∨ x = b := by
    have := hP x
    by_cases ea : x = a; · exact .inl ea
    by_cases eb : x = b; · exact .inr eb
    simp [single, ea, eb] at this; omega
  obtain ⟨y, h1y, jy⟩ := D.B₁_join_from_h1 hu₂
  have ntB : ¬ D.B₁ t₂ := fun h => nt₂ h.1
  have cB : Can G (single D.h₁ 2 ⊞ onSet D.B₁) (single t₂ 1) :=
    (((Can.move h1y).left (onSet D.B₁)).more fun v => by simp only [addBoard]; omega).trans
      ((D.send_one_from_extra jy ut₂ ntB).more fun v => by simp only [addBoard]; omega)
  have go_ab : ∀ {p q : V}, G.adj q D.h₁ → (∀ v, D.P₁ v = single p 2 v + single q 2 v) →
      1 ≤ D.P₁ p → Join G D.K₁' p u₁ → Can G (onSet D.K₁ ⊞ D.P₁) (single t₁ 1 ⊞ single t₂ 1) := by
    intro p q qh hPq hp jpu
    have ntR : ¬ D.R₁' t₁ := fun h => nt₁ (D.R₁'_sub h).1
    have c1 : Can G (onSet D.R₁' ⊞ single p 2) (single t₁ 1) := D.send_one_from_comp (D.join_K1'_in_R1' hp jpu) ut₁ ntR
    have c2 : Can G (single q 2 ⊞ single D.h₁ 1 ⊞ onSet D.B₁) (single t₂ 1) :=
      ((((Can.move qh).add (Can.refl (G := G) (single D.h₁ 1))).less fun v => by
        by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).left (onSet D.B₁)).trans cB
    exact (c1.add c2).more fun v => by
      have hpv := hPq v; simp only [single] at hpv
      dsimp only [addBoard, onSet, single]
      by_cases rv : D.R₁' v
      · have vh : v ≠ D.h₁ := (D.R₁'_sub rv).2
        have nb : ¬ D.B₁ v := fun b => b.2.2 rv
        rw [if_pos rv, if_neg vh, if_neg nb, if_pos (D.R₁'_sub rv).1]; omega
      · by_cases eh : v = D.h₁
        · subst v; have nb : ¬ D.B₁ D.h₁ := fun b => b.2.1 rfl
          rw [if_neg rv, if_pos rfl, if_neg nb, if_pos D.K₁_h₁]; omega
        · by_cases bv : D.B₁ v
          · rw [if_neg rv, if_neg eh, if_pos bv, if_pos bv.1]; omega
          · rw [if_neg rv, if_neg eh, if_neg bv]; omega
  rcases xab with rfl | rfl
  · exact go_ab bh hP hx jxu
  · exact go_ab ah (fun v => by rw [hP v]; omega) hx jxu

theorem z2_into_lobe_fork_behind {u₁ u₂ t₂ : V} (hu₁ : D.R₁' u₁) (u1z : G.adj u₁ D.z)
    (hu₂ : D.B₁ u₂) (ut₂ : G.adj u₂ t₂) (nt₂ : ¬ D.K₁ t₂) :
    Can G (onSet D.K₁ ⊞ D.P₁ ⊞ single D.z 2) (single D.w₁ 1 ⊞ single t₂ 1) := by
  obtain ⟨a, ha, jau⟩ := hu₁
  have jua : Join G D.R₁' u₁ a := (D.join_K1'_in_R1' ha jau).symm
  have c_to_h1 : Can G (onSet D.R₁' ⊞ single D.z 2) (single D.h₁ 1) :=
    (((Can.move (G.symm u1z)).left (onSet D.R₁')).more fun v => by simp only [addBoard]; omega).trans
      ((D.send_one_from_extra jua (D.f₁.near a ha) D.R₁'_nh1).more fun v => by simp only [addBoard]; omega)
  have c_h4 : Can G (onSet D.R₁' ⊞ single D.z 2 ⊞ D.P₁ ⊞ single D.h₁ 1) (single D.h₁ 2 ⊞ single D.h₁ 2) :=
    ((c_to_h1.add (Can.deliver.2 D.f₁.two)).add (Can.refl (G := G) (single D.h₁ 1))).less fun v => by
      by_cases e : v = D.h₁ <;> simp [addBoard, single, e]
  obtain ⟨y, h1y, jy⟩ := D.B₁_join_from_h1 hu₂
  have ntB : ¬ D.B₁ t₂ := fun h => nt₂ h.1
  have cB : Can G (single D.h₁ 2 ⊞ onSet D.B₁) (single t₂ 1) :=
    (((Can.move h1y).left (onSet D.B₁)).more fun v => by simp only [addBoard]; omega).trans
      ((D.send_one_from_extra jy ut₂ ntB).more fun v => by simp only [addBoard]; omega)
  have c_out : Can G (single D.h₁ 2 ⊞ single D.h₁ 2 ⊞ onSet D.B₁) (single D.w₁ 1 ⊞ single t₂ 1) :=
    ((Can.move D.f₁.hw).add cB).more fun v => by simp only [addBoard]; omega
  exact ((c_h4.left (onSet D.B₁)).trans c_out).more fun v => by
    dsimp only [addBoard, onSet, single]
    by_cases rv : D.R₁' v
    · have vh : v ≠ D.h₁ := (D.R₁'_sub rv).2
      have nb : ¬ D.B₁ v := fun b => b.2.2 rv
      rw [if_pos rv, if_neg vh, if_neg nb, if_pos (D.R₁'_sub rv).1]; omega
    · by_cases eh : v = D.h₁
      · subst v; have nb : ¬ D.B₁ D.h₁ := fun b => b.2.1 rfl
        rw [if_neg rv, if_pos rfl, if_neg nb, if_pos D.K₁_h₁]; omega
      · by_cases bv : D.B₁ v
        · rw [if_neg rv, if_neg eh, if_pos bv, if_pos bv.1]; omega
        · rw [if_neg rv, if_neg eh, if_neg bv]; omega

theorem B₁f_send {u t : V} (hu : D.B₁f u) (ut : G.adj u t) (nt : ¬ D.B₁f t) :
    Can G (onSet D.B₁f ⊞ single D.z 2) (single t 1) := by
  have uz : u ≠ D.z := (D.O_ne_zeros hu.1.1.last).2.2.2.2
  obtain ⟨y, zy, jy⟩ := hu.2.leave_last uz.symm
  have hstep : ∀ {b}, Join G (fun x => (x = D.z ∨ D.B₁ x) ∧ x ≠ D.z) y b → Join G D.B₁f y b ∧ D.B₁f b := by
    intro b j
    induction j with
    | refl h =>
      have hy : D.B₁f y := ⟨h.1.resolve_left h.2, (Join.refl (.inl rfl)).tail zy (.inr (h.1.resolve_left h.2))⟩
      exact ⟨.refl hy, hy⟩
    | @tail c d _ hcd hd ih =>
      have hd' : D.B₁f d := ⟨hd.1.resolve_left hd.2, ih.2.2.tail hcd (.inr (hd.1.resolve_left hd.2))⟩
      exact ⟨ih.1.tail hcd hd', hd'⟩
  exact (((Can.move zy).left (onSet D.B₁f)).more fun v => by simp only [addBoard]; omega).trans
    ((D.send_one_from_extra (hstep jy).1 ut nt).more fun v => by simp only [addBoard]; omega)

/-! ## Section 2: Menger Cut Helpers (`cut_K_no_own_door`, `menger_K1_two`, `menger_K1_three`, `menger_Oz_doors`) -/

theorem cut_K_no_own_door (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    {M : V → Prop} {q : V}
    (sub : ∀ v, M v → D.K₁ v) (qK : D.K₁ q) (nq : ¬ M q) (mh1 : M D.h₁)
    (hasP : ∀ v, 1 ≤ D.P₁ v → M v)
    (exitK : ∀ u v, M u → G.adj u v → D.K₁ v → ¬ M v → v = q)
    (no_other : ∀ u, M u → ¬ G.adj u r ∧ ¬ G.adj u D.w₂ ∧ ¬ G.adj u D.w₃ ∧ ¬ G.adj u D.z) :
    ∃ M' : V → Prop, (∀ v, M' v → D.K₁ v) ∧ ¬ M' q ∧ M' D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M' v) ∧
      (∀ u v, M' u → G.adj u v → D.K₁ v → ¬ M' v → v = q) ∧
      (∀ u, M' u → ¬ G.adj u r ∧ ¬ G.adj u D.w₂ ∧ ¬ G.adj u D.w₃ ∧ ¬ G.adj u D.z) ∧
      (∀ u, D.K₁ u → ¬ M' u → ¬ G.adj u D.w₁) := by
  classical
  let M' : V → Prop := Join G M D.h₁
  have subM : ∀ v, M' v → M v := fun _ j => j.last
  have subK : ∀ v, M' v → D.K₁ v := fun v j => sub v (subM v j)
  have nq' : ¬ M' q := fun j => nq (subM q j)
  have mh1' : M' D.h₁ := .refl mh1
  have hasP' : ∀ v, 1 ≤ D.P₁ v → M' v := fun v hv => mh1'.tail (G.symm (D.f₁.near v hv)) (hasP v hv)
  have exitK' : ∀ u v, M' u → G.adj u v → D.K₁ v → ¬ M' v → v = q := fun u v hu uv kv nv => by
    have nmv : ¬ M v := fun mv => nv (hu.tail uv mv)
    exact exitK u v (subM u hu) uv kv nmv
  have no_other' : ∀ u, M' u → ¬ G.adj u r ∧ ¬ G.adj u D.w₂ ∧ ¬ G.adj u D.w₃ ∧ ¬ G.adj u D.z :=
    fun u hu => no_other u (subM u hu)
  refine ⟨M', subK, nq', mh1', hasP', exitK', no_other', fun u ku nmu uw1 => hno ?_⟩
  obtain ⟨a, b, ah, bh, hP⟩ := D.full_two_pairs_eq D.f₁
  have pa : 1 ≤ D.P₁ a := by rw [hP a]; simp [single]; omega
  have ma' : M' a := hasP' a pa
  have ah1 : a ≠ D.h₁ := fun e => G.irrefl _ (e ▸ ah)
  let Ra : V → Prop := Join G (fun x => M' x ∧ x ≠ D.h₁) a
  have hRa_q : ∃ x, Ra x ∧ G.adj x q := by
    have h1r : D.h₁ ≠ r := (D.O_ne_zeros D.O_h₁).1
    have nrRa : ¬ Ra r := fun j => (D.O_ne_zeros (subK r j.last.1).last).1 rfl
    obtain ⟨x, y, hx, ny, xy, yh1, _⟩ := cutless_of_two D.conn Ra D.h₁ h1r ⟨a, .refl ⟨ma', ah1⟩⟩ nrRa (fun _ _ => id)
    have nMy : ¬ M' y := fun my => ny (hx.tail xy ⟨my, yh1⟩)
    by_cases ky : D.K₁ y
    · exact ⟨x, hx, (exitK' x y hx.last.1 xy ky nMy) ▸ xy⟩
    · rcases D.ex_K₁ (subK x hx.last.1) xy with ky' | rfl | rfl | rfl | rfl | rfl
      · exact absurd ky' ky
      · exact absurd xy (no_other' x hx.last.1).1
      · exfalso
        have jR : Join G D.K₁' a x := hx.mono fun v hv => ⟨subK v hv.1, hv.2⟩
        exact (D.lobe_no_r_w1 hno x ⟨a, pa, jR⟩).2 xy
      · exact absurd xy (no_other' x hx.last.1).2.1
      · exact absurd xy (no_other' x hx.last.1).2.2.1
      · exact absurd xy (no_other' x hx.last.1).2.2.2
  obtain ⟨x, hx, xq⟩ := hRa_q
  have jq_u : Join G (fun v => D.K₁ v ∧ ¬ M' v) q u :=
    comp_compl_of_shell_one D.K₁_conn exitK' qK nq' ku nmu
  have nRa_q : ¬ Ra q := fun j => nq' j.last.1
  have c_q : Can G (onSet Ra ⊞ single a 2) (single q 1) :=
    D.send_one_from_comp (Join.in_comp hx (.refl ⟨ma', ah1⟩)) xq nRa_q
  have nw1_out : ¬ (D.K₁ D.w₁ ∧ ¬ M' D.w₁) := fun h => (D.O_ne_zeros h.1.last).2.1 rfl
  have c_w1_a : Can G (onSet Ra ⊞ single a 2 ⊞ onSet (fun v => D.K₁ v ∧ ¬ M' v)) (single D.w₁ 1) :=
    (c_q.left (onSet (fun v => D.K₁ v ∧ ¬ M' v))).trans
      ((D.send_one_from_extra jq_u uw1 nw1_out).more fun v => by simp only [addBoard]; omega)
  have c_w1_b : Can G (single b 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door bh D.f₁.hw
  exact (LeafFiveProof.can_join_door D.f₁.door.1 c_w1_a c_w1_b).more fun v => by
    have hpv := hP v; simp only [single] at hpv
    dsimp only [addBoard, onSet, single]
    by_cases rv : Ra v
    · have mv := rv.last.1; have vh := rv.last.2
      have nko : ¬ (D.K₁ v ∧ ¬ M' v) := fun h => h.2 mv
      rw [if_pos rv, if_neg vh, if_neg nko, if_pos (subK v mv)]; omega
    · by_cases eh : v = D.h₁
      · subst v; have nko : ¬ (D.K₁ D.h₁ ∧ ¬ M' D.h₁) := fun h => h.2 mh1'
        rw [if_neg rv, if_pos rfl, if_neg nko, if_pos D.K₁_h₁]; omega
      · by_cases ko : D.K₁ v ∧ ¬ M' v
        · rw [if_neg rv, if_neg eh, if_pos ko, if_pos ko.1]; omega
        · rw [if_neg rv, if_neg eh, if_neg ko]; omega

open Classical in
private theorem menger_K1_aux (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    {Sink : V → Prop} {t₀ : V} (ht0 : Sink t₀) (hR_hit : ∃ u, D.R₁' u ∧ G.adj u t₀)
    (hSink_disj : ∀ v, Sink v → ¬ D.K₁ v)
    (hSink_sub : ∀ v, Sink v → v = D.w₂ ∨ v = D.w₃ ∨ v = D.z)
    (hK_only : ∀ u v, D.K₁ u → G.adj u v → D.K₁ v ∨ v = D.w₁ ∨ Sink v)
    (hno_all_same : ∀ u, D.K₁ u → ∀ v, G.adj u v → D.K₁ v ∨ v = D.w₁ ∨ v = t₀ → False → False) :
    (∃ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) ∧ (∀ u, Sink u → ∀ w, m u w = 0) ∧
      total G.verts (fun v => if Sink v then into G m v else 0) = 2 ∧
      (∀ v, Sink v → into G m v ≤ 1) ∧
      Can G (onSet D.K₁ ⊞ D.P₁) (fun v => if Sink v then into G m v else 0)) ∨
    (∃ (M : V → Prop) (q : V), (∀ v, M v → D.K₁ v) ∧ D.K₁ q ∧ ¬ M q ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
      (∀ u v, M u → G.adj u v → D.K₁ v → ¬ M v → v = q) ∧
      (∀ u, M u → ¬ G.adj u r ∧ ∀ s, Sink s → ¬ G.adj u s)) ∨
    (∀ u v, D.K₁ u → G.adj u v → D.K₁ v ∨ v = D.w₁ ∨ v = t₀) := by
  let sup : V → Nat := fun v => D.P₁ v / 2
  let cs : V → Nat := fun _ => 1
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have nk := hSink_disj v hs
    have p0 : D.P₁ v = 0 := Classical.byContradiction fun h => nk (D.sP₁_K₁ v (by omega))
    simp [sup, p0]
  rcases menger_cap (G := G) sup cs D.K₁ Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨Rm, hR0, hcut⟩
  · left
    have hB : ∀ v, ¬ Sink v → (if D.K₁ v then 1 else 0) + 2 * sup v ≤ (onSet D.K₁ ⊞ D.P₁) v := fun v _ => by
      have ev := D.f₁.even v; simp only [addBoard, onSet, sup]; split <;> omega
    have hcan : Can G (onSet D.K₁ ⊞ D.P₁) (fun v => if Sink v then into G m v else 0) :=
      (can_of_menger_cap adj stop bal hB).less fun v => by
        by_cases hs : Sink v
        · simp [hs]
        · simp [hs]
    exact ⟨m, adj, stop, hit, cap, hcan⟩
  · right
    let U : V → Prop := fun v => Rm v ∧ D.K₁ v
    have sup_K : ∀ v, 1 ≤ sup v → D.K₁ v := fun v hv => D.sP₁_K₁ v (by simp only [sup] at hv; omega)
    have s1 : total G.verts (fun v => if ¬ U v then sup v else 0) =
        total G.verts (fun v => if ¬ Rm v then sup v else 0) :=
      total_congr fun v _ => by
        by_cases hv : 1 ≤ sup v
        · have kv := sup_K v hv; by_cases rv : Rm v <;> simp [U, rv, kv]
        · have z : sup v = 0 := by omega
          simp [z]
    have s2 : sites G (fun w => ¬ U w ∧ D.K₁ w ∧ ∃ u, U u ∧ G.adj u w) +
        sites G (fun w => Sink w ∧ ∃ u, U u ∧ G.adj u w) ≤
        total G.verts (fun w => if ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w then
          (if Sink w then cs w else if D.K₁ w then 1 else 0) else 0) := by
      unfold sites; rw [← total_add]
      refine total_le_total fun w _ => ?_
      by_cases hs : Sink w
      · have nk : ¬ D.K₁ w := hSink_disj w hs
        have nrm : ¬ Rm w := fun hr => hR0 w hr hs
        simp only [nk, hs, false_and, and_false, if_false, if_true, true_and, Nat.zero_add]
        by_cases ex : ∃ u, U u ∧ G.adj u w
        · obtain ⟨u, hu, uw⟩ := ex
          have h2 : ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w := ⟨nrm, u, hu.1, uw⟩
          simp only [if_pos (show ∃ u, U u ∧ G.adj u w from ⟨u, hu, uw⟩), if_pos h2, if_pos hs, cs]; omega
        · simp only [if_neg ex]; omega
      · simp only [hs, false_and, if_false, Nat.add_zero]
        by_cases hw : ¬ U w ∧ D.K₁ w ∧ ∃ u, U u ∧ G.adj u w
        · obtain ⟨nuw, kw, u, hu, uw⟩ := hw
          have nrm : ¬ Rm w := fun hr => nuw ⟨hr, kw⟩
          have h2 : ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w := ⟨nrm, u, hu.1, uw⟩
          simp only [if_pos (show ¬ U w ∧ D.K₁ w ∧ ∃ u, U u ∧ G.adj u w from ⟨nuw, kw, u, hu, uw⟩),
            if_pos h2, if_neg hs, if_pos kw]; omega
        · simp only [if_neg hw]; omega
    have cutU : total G.verts (fun v => if ¬ U v then sup v else 0) +
        sites G (fun w => ¬ U w ∧ D.K₁ w ∧ ∃ u, U u ∧ G.adj u w) +
        sites G (fun w => Sink w ∧ ∃ u, U u ∧ G.adj u w) ≤ 1 := by omega
    have tot_sup : total G.verts sup = 2 := by
      have h2 : total G.verts (fun v => D.P₁ v / 2 + D.P₁ v / 2) = mass G D.P₁ :=
        total_congr fun v _ => by have := D.f₁.even v; omega
      rw [total_add] at h2; have := D.f₁.four; unfold mass at *; dsimp only [sup]; omega
    have u_some : ∃ x, U x := by
      apply Classical.byContradiction; intro no
      have e : total G.verts (fun v => if ¬ U v then sup v else 0) = total G.verts sup :=
        total_congr fun v _ => by simp [show ¬ U v from fun h => no ⟨v, h⟩]
      omega
    by_cases hfull : ∀ x, D.K₁ x → U x
    · right
      intro u v ku uv
      rcases hK_only u v ku uv with kv | vw1 | hs
      · exact .inl kv
      · exact .inr (.inl vw1)
      · by_cases vt : v = t₀
        · exact .inr (.inr vt)
        · exfalso
          obtain ⟨u₀, hu₀, u0t⟩ := hR_hit
          have h1 : Sink t₀ ∧ ∃ u, U u ∧ G.adj u t₀ := ⟨ht0, u₀, hfull u₀ (D.R₁'_sub hu₀).1, u0t⟩
          have h2 : (Sink v ∧ ∃ u, U u ∧ G.adj u v) ∧ v ≠ t₀ := ⟨⟨hs, u, hfull u ku, uv⟩, vt⟩
          have d1 := sites_drop (G := G) (p := fun w => Sink w ∧ ∃ u, U u ∧ G.adj u w) h1
          have d2 := sites_drop (G := G) (p := fun w => (Sink w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ t₀) h2
          omega
    · left
      have ex_out : ∃ y, D.K₁ y ∧ ¬ U y := by
        apply Classical.byContradiction; intro no
        exact hfull fun x kx => Classical.byContradiction fun nu => no ⟨x, kx, nu⟩
      obtain ⟨x₀, hx₀⟩ := u_some; obtain ⟨y, hyK, nyU⟩ := ex_out
      obtain ⟨u₀, q, _, u0U, qK, nqU, u0q⟩ := (D.K₁_conn x₀ y hx₀.2 hyK).cross hx₀ nyU
      have hq_bd : ¬ U q ∧ D.K₁ q ∧ ∃ u, U u ∧ G.adj u q := ⟨nqU, qK, u₀, u0U, u0q⟩
      have bd_ge1 := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K₁ w ∧ ∃ u, U u ∧ G.adj u w) hq_bd
      have hasP : ∀ v, 1 ≤ D.P₁ v → U v := fun v hv => by
        apply Classical.byContradiction; intro nv
        have hs := le_total_of_mem (f := fun v => if ¬ U v then sup v else 0) (G.complete v)
        have hpos : (if ¬ U v then sup v else 0) = sup v := if_pos nv
        have ev := D.f₁.even v; have hge : 1 ≤ sup v := by simp only [sup]; omega
        omega
      have exitU : ∀ u v, U u → G.adj u v → D.K₁ v → ¬ U v → v = q := fun u v hu uv kv nv => by
        apply Classical.byContradiction; intro vq
        have d2 := sites_drop (G := G)
          (p := fun w => (¬ U w ∧ D.K₁ w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ q) ⟨⟨nv, kv, u, hu, uv⟩, vq⟩
        omega
      have noS : ∀ u, U u → ∀ s, Sink s → ¬ G.adj u s := fun u hu s hs us => by
        have d := sites_drop (G := G) (p := fun w => Sink w ∧ ∃ u, U u ∧ G.adj u w) ⟨hs, u, hu, us⟩
        omega
      have Uh1 : U D.h₁ := by
        apply Classical.byContradiction; intro nh1
        obtain ⟨a, pa, ah⟩ := LeafFiveProof.full_some_pair D.f₁
        have qh1 : q = D.h₁ := (exitU a D.h₁ (hasP a (by omega)) ah D.K₁_h₁ nh1).symm
        obtain ⟨u₁, hu₁, u1t⟩ := hR_hit
        have u1U : U u₁ := by
          obtain ⟨p, hp, jpu⟩ := hu₁
          exact jpu.stay (hasP p hp) fun x y hx xy ky =>
            Classical.byContradiction fun ny => ky.2 (qh1 ▸ exitU x y hx xy ky.1 ny)
        exact noS u₁ u1U t₀ ht0 u1t
      exact ⟨U, q, fun v hv => hv.2, qK, nqU, Uh1, hasP, exitU, fun u hu => ⟨D.K₁_no_r hno u hu.2, noS u hu⟩⟩

theorem menger_K1_two (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    (hR3 : ∃ u, D.R₁' u ∧ G.adj u D.w₃) (hnw2 : ∀ u, D.K₁ u → ¬ G.adj u D.w₂) :
    Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₃ 1 ⊞ single D.z 1) ∨
    ∃ (M : V → Prop) (q : V), (∀ v, M v → D.K₁ v) ∧ D.K₁ q ∧ ¬ M q ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
      (∀ u v, M u → G.adj u v → D.K₁ v → ¬ M v → v = q) ∧
      (∀ u, M u → ¬ G.adj u r ∧ ¬ G.adj u D.w₂ ∧ ¬ G.adj u D.w₃ ∧ ¬ G.adj u D.z) ∧
      (∀ u, D.K₁ u → ¬ M u → ¬ G.adj u D.w₁) := by
  classical
  let Sink : V → Prop := fun v => v = D.w₃ ∨ v = D.z
  rcases D.menger_K1_aux hno (Sink := Sink) (t₀ := D.w₃) (.inl rfl) hR3
    (fun v hs kv => hs.elim (fun e => (D.O_ne_zeros kv.last).2.2.2.1 e) (fun e => (D.O_ne_zeros kv.last).2.2.2.2 e))
    (fun v hs => hs.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr e)))
    (fun u v ku uv => by
      rcases D.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
      · exact .inl kv
      · exact absurd uv (D.K₁_no_r hno u ku)
      · exact .inr (.inl rfl)
      · exact absurd uv (hnw2 u ku)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl)))
    (fun _ _ _ _ _ h => h) with ⟨m, _, _, hit, cap, hcan⟩ | ⟨M, q, sub, qK, nq, mh1, hasP, exK, noS⟩ | hall
  · left
    have hsum : into G m D.w₃ + into G m D.z = 2 := by
      have hc : total G.verts (fun v => @ite _ (Sink v) (Classical.propDecidable _) (into G m v) 0) =
          total G.verts (fun v => (if v = D.w₃ then into G m D.w₃ else 0) + (if v = D.z then into G m D.z else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = D.w₃; · subst v; simp [Sink, D.dz₃.symm]
          by_cases e2 : v = D.z; · subst v; simp [Sink, e1]
          simp [Sink, e1, e2]
      rw [hc, total_add, total_ite_eq G.nodup (G.complete D.w₃), total_ite_eq G.nodup (G.complete D.z)] at hit
      exact hit
    have c1 := cap D.w₃ (.inl rfl); have c2 := cap D.z (.inr rfl)
    exact hcan.less fun v => by
      by_cases e1 : v = D.w₃; · subst v; simp [Sink, addBoard, single, D.dz₃.symm]; omega
      by_cases e2 : v = D.z; · subst v; simp [Sink, addBoard, single, e1]; omega
      simp [Sink, addBoard, single, e1, e2]
  · right
    obtain ⟨M', h1, h2, h3, h4, h5, h6, h7⟩ := D.cut_K_no_own_door hno sub qK nq mh1 hasP exK
      (fun u hu => ⟨(noS u hu).1, hnw2 u (sub u hu), (noS u hu).2 D.w₃ (.inl rfl), (noS u hu).2 D.z (.inr rfl)⟩)
    exact ⟨M', q, h1, qK, h2, h3, h4, h5, h6, h7⟩
  · exfalso
    have nw1 : ¬ D.K₁ D.w₁ := fun h => (D.O_ne_zeros h.last).2.1 rfl
    have nw3 : ¬ D.K₁ D.w₃ := fun h => (D.O_ne_zeros h.last).2.2.2.1 rfl
    rcases D.K₁_L1_two_exits D.w_ne_r.1 D.w_ne_r.2.2 nw1 nw3 hall with h1 | h3
    · exact D.K₁_no_door2 hno D.f₁.door.1 h1
    · exact D.K₁_no_door2 hno D.f₃.door.1 h3

theorem menger_K1_three (hno : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    (hR2 : ∃ u, D.R₁' u ∧ G.adj u D.w₂) :
    Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₂ 1 ⊞ single D.w₃ 1) ∨
    Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₂ 1 ⊞ single D.z 1) ∨
    Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₃ 1 ⊞ single D.z 1) ∨
    ∃ (M : V → Prop) (q : V), (∀ v, M v → D.K₁ v) ∧ D.K₁ q ∧ ¬ M q ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
      (∀ u v, M u → G.adj u v → D.K₁ v → ¬ M v → v = q) ∧
      (∀ u, M u → ¬ G.adj u r ∧ ¬ G.adj u D.w₂ ∧ ¬ G.adj u D.w₃ ∧ ¬ G.adj u D.z) ∧
      (∀ u, D.K₁ u → ¬ M u → ¬ G.adj u D.w₁) := by
  classical
  let Sink : V → Prop := fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.z
  rcases D.menger_K1_aux hno (Sink := Sink) (t₀ := D.w₂) (.inl rfl) hR2
    (fun v hs kv => hs.elim (fun e => (D.O_ne_zeros kv.last).2.2.1 e)
      (fun hs => hs.elim (fun e => (D.O_ne_zeros kv.last).2.2.2.1 e) (fun e => (D.O_ne_zeros kv.last).2.2.2.2 e)))
    (fun _ hs => hs)
    (fun u v ku uv => by
      rcases D.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
      · exact .inl kv
      · exact absurd uv (D.K₁_no_r hno u ku)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr rfl))))
    (fun _ _ _ _ _ h => h) with ⟨m, _, _, hit, cap, hcan⟩ | ⟨M, q, sub, qK, nq, mh1, hasP, exK, noS⟩ | hall
  · have hsum : into G m D.w₂ + into G m D.w₃ + into G m D.z = 2 := by
      have hc : total G.verts (fun v => @ite _ (Sink v) (Classical.propDecidable _) (into G m v) 0) =
          total G.verts (fun v => (if v = D.w₂ then into G m D.w₂ else 0) +
            (if v = D.w₃ then into G m D.w₃ else 0) + (if v = D.z then into G m D.z else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = D.w₂; · subst v; simp [Sink, D.dw₂₃, D.dz₂.symm]
          by_cases e2 : v = D.w₃; · subst v; simp [Sink, e1, D.dz₃.symm]
          by_cases e3 : v = D.z; · subst v; simp [Sink, e1, e2]
          simp [Sink, e1, e2, e3]
      rw [hc, total_add, total_add, total_ite_eq G.nodup (G.complete D.w₂),
        total_ite_eq G.nodup (G.complete D.w₃), total_ite_eq G.nodup (G.complete D.z)] at hit
      exact hit
    have c1 := cap D.w₂ (.inl rfl); have c2 := cap D.w₃ (.inr (.inl rfl)); have c3 := cap D.z (.inr (.inr rfl))
    by_cases m1 : into G m D.w₂ = 1
    · by_cases m2 : into G m D.w₃ = 1
      · left; exact hcan.less fun v => by
          by_cases e1 : v = D.w₂; · subst v; simp [Sink, addBoard, single, D.dw₂₃, m1]
          by_cases e2 : v = D.w₃; · subst v; simp [Sink, addBoard, single, e1, m2]
          by_cases e3 : v = D.z; · subst v; simp [Sink, addBoard, single, e1, e2]
          simp [Sink, addBoard, single, e1, e2, e3]
      · right; left; exact hcan.less fun v => by
          by_cases e1 : v = D.w₂; · subst v; simp [Sink, addBoard, single, D.dz₂.symm, m1]
          by_cases e3 : v = D.z; · subst v; simp [Sink, addBoard, single, e1]; omega
          simp [Sink, addBoard, single, e1, e3]
    · right; right; left; exact hcan.less fun v => by
        by_cases e2 : v = D.w₃; · subst v; simp [Sink, addBoard, single, D.dz₃.symm]; omega
        by_cases e3 : v = D.z; · subst v; simp [Sink, addBoard, single, e2]; omega
        simp [Sink, addBoard, single, e2, e3]
  · right; right; right
    obtain ⟨M', h1, h2, h3, h4, h5, h6, h7⟩ := D.cut_K_no_own_door hno sub qK nq mh1 hasP exK
      (fun u hu => ⟨(noS u hu).1, (noS u hu).2 D.w₂ (.inl rfl), (noS u hu).2 D.w₃ (.inr (.inl rfl)),
        (noS u hu).2 D.z (.inr (.inr rfl))⟩)
    exact ⟨M', q, h1, qK, h2, h3, h4, h5, h6, h7⟩
  · exfalso
    have nw1 : ¬ D.K₁ D.w₁ := fun h => (D.O_ne_zeros h.last).2.1 rfl
    have nw2 : ¬ D.K₁ D.w₂ := fun h => (D.O_ne_zeros h.last).2.2.1 rfl
    rcases D.K₁_L1_two_exits D.w_ne_r.1 D.w_ne_r.2.1 nw1 nw2 hall with h1 | h2
    · exact D.K₁_no_door2 hno D.f₁.door.1 h1
    · exact D.K₁_no_door2 hno D.f₂.door.1 h2

open Classical in
theorem menger_Oz_doors (hz1 : D.Z_reaches D.w₁) (hz2 : D.Z_reaches D.w₂) (hz3 : D.Z_reaches D.w₃) :
    Can G (onSet D.O_z ⊞ single D.z 4) (single D.w₁ 1 ⊞ single D.w₂ 1) ∨
    Can G (onSet D.O_z ⊞ single D.z 4) (single D.w₁ 1 ⊞ single D.w₃ 1) ∨
    Can G (onSet D.O_z ⊞ single D.z 4) (single D.w₂ 1 ⊞ single D.w₃ 1) ∨
    ∃ (N' : V → Prop) (qz : V), (∀ v, N' v → D.O_z v) ∧ D.O_z qz ∧ ¬ N' qz ∧
      (∀ u v, (u = D.z ∨ N' u) → G.adj u v → D.O_z v → ¬ N' v → v = qz) ∧
      (∀ u, (u = D.z ∨ N' u) → ¬ G.adj u D.w₁ ∧ ¬ G.adj u D.w₂ ∧ ¬ G.adj u D.w₃) := by
  let Sink : V → Prop := fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃
  let sup : V → Nat := single D.z 2
  let cs : V → Nat := fun _ => 1
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have vz : v ≠ D.z := by rcases hs with rfl | rfl | rfl; exact D.dz₁.symm; exact D.dz₂.symm; exact D.dz₃.symm
    simp [sup, single, vz]
  have nOz_Sink : ∀ v, Sink v → ¬ D.O_z v := fun v hs oz => by
    have ne := D.O_ne_zeros oz.1.1
    rcases hs with rfl | rfl | rfl; exact ne.2.1 rfl; exact ne.2.2.1 rfl; exact ne.2.2.2.1 rfl
  rcases menger_cap (G := G) sup cs D.O_z Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨Rm, hR0, hcut⟩
  · have hB : ∀ v, ¬ Sink v → @ite _ (D.O_z v) (Classical.propDecidable _) 1 0 + 2 * sup v ≤ (onSet D.O_z ⊞ single D.z 4) v := fun v _ => by
      by_cases ez : v = D.z
      · subst v; have nOz : ¬ D.O_z D.z := fun h => (D.O_ne_zeros h.1.1).2.2.2.2 rfl
        simp [addBoard, onSet, sup, single, nOz]
      · dsimp only [addBoard, onSet, sup, single]; rw [if_neg ez, if_neg ez]; omega
    have hcan : Can G (onSet D.O_z ⊞ single D.z 4) (fun v => if Sink v then into G m v else 0) :=
      (can_of_menger_cap adj stop bal hB).less fun v => by by_cases hs : Sink v <;> simp [hs]
    have hsum : into G m D.w₁ + into G m D.w₂ + into G m D.w₃ = 2 := by
      have hc : total G.verts (fun v => @ite _ (Sink v) (Classical.propDecidable _) (into G m v) 0) =
          total G.verts (fun v => (if v = D.w₁ then into G m D.w₁ else 0) +
            (if v = D.w₂ then into G m D.w₂ else 0) + (if v = D.w₃ then into G m D.w₃ else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = D.w₁; · subst v; simp [Sink, D.dw₁₂, D.dw₁₃]
          by_cases e2 : v = D.w₂; · subst v; simp [Sink, e1, D.dw₂₃]
          by_cases e3 : v = D.w₃; · subst v; simp [Sink, e1, e2]
          simp [Sink, e1, e2, e3]
      rw [hc, total_add, total_add, total_ite_eq G.nodup (G.complete D.w₁),
        total_ite_eq G.nodup (G.complete D.w₂), total_ite_eq G.nodup (G.complete D.w₃)] at hit
      exact hit
    have c1 : into G m D.w₁ ≤ 1 := cap D.w₁ (.inl rfl)
    have c2 : into G m D.w₂ ≤ 1 := cap D.w₂ (.inr (.inl rfl))
    have c3 : into G m D.w₃ ≤ 1 := cap D.w₃ (.inr (.inr rfl))
    by_cases m1 : into G m D.w₁ = 1
    · by_cases m2 : into G m D.w₂ = 1
      · left; exact hcan.less fun v => by
          by_cases e1 : v = D.w₁; · subst v; simp [Sink, addBoard, single, D.dw₁₂, m1]
          by_cases e2 : v = D.w₂; · subst v; simp [Sink, addBoard, single, e1, m2]
          simp [Sink, addBoard, single, e1, e2]
      · right; left; exact hcan.less fun v => by
          by_cases e1 : v = D.w₁; · subst v; simp [Sink, addBoard, single, D.dw₁₃, m1]
          by_cases e3 : v = D.w₃; · subst v; simp [Sink, addBoard, single, e1]; omega
          simp [Sink, addBoard, single, e1, e3]
    · right; right; left; exact hcan.less fun v => by
        by_cases e2 : v = D.w₂; · subst v; simp [Sink, addBoard, single, D.dw₂₃]; omega
        by_cases e3 : v = D.w₃; · subst v; simp [Sink, addBoard, single, e2]; omega
        simp [Sink, addBoard, single, e2, e3]
  · right; right; right
    have hRmz : Rm D.z := Classical.byContradiction fun nz => by
      have h := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete D.z)
      have hp : (if ¬ Rm D.z then sup D.z else 0) = 2 := by rw [if_pos nz]; simp [sup, single]
      omega
    let N' : V → Prop := fun v => Rm v ∧ D.O_z v
    let ZN : V → Prop := fun v => v = D.z ∨ N' v
    have hZN_Rm : ∀ u, ZN u → Rm u := fun u hu => hu.elim (fun e => e ▸ hRmz) (fun h => h.1)
    have hcut_ZN : sites G (fun w => ¬ N' w ∧ D.O_z w ∧ ∃ u, ZN u ∧ G.adj u w) +
        sites G (fun w => Sink w ∧ ∃ u, ZN u ∧ G.adj u w) ≤ 1 := by
      have hle : sites G (fun w => ¬ N' w ∧ D.O_z w ∧ ∃ u, ZN u ∧ G.adj u w) +
          sites G (fun w => Sink w ∧ ∃ u, ZN u ∧ G.adj u w) ≤
          total G.verts (fun w => if ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w then
            @ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (D.O_z w) (Classical.propDecidable _) 1 0) else 0) := by
        unfold sites; rw [← total_add]
        refine total_le_total fun w _ => ?_
        by_cases hs : Sink w
        · have nOz := nOz_Sink w hs
          have nrm : ¬ Rm w := fun hr => hR0 w hr hs
          have h1n : ¬ (¬ N' w ∧ D.O_z w ∧ ∃ u, ZN u ∧ G.adj u w) := fun h => nOz h.2.1
          rw [if_neg h1n, Nat.zero_add]
          by_cases ex : ∃ u, ZN u ∧ G.adj u w
          · obtain ⟨u, hu, uw⟩ := ex
            have h2 : ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w := ⟨nrm, u, hZN_Rm u hu, uw⟩
            rw [if_pos ⟨hs, u, hu, uw⟩, if_pos h2, if_pos hs]; simp [cs]
          · rw [if_neg (fun h => ex h.2)]; omega
        · have h2n : ¬ (Sink w ∧ ∃ u, ZN u ∧ G.adj u w) := fun h => hs h.1
          by_cases hw : ¬ N' w ∧ D.O_z w ∧ ∃ u, ZN u ∧ G.adj u w
          · obtain ⟨nnw, ozw, u, hu, uw⟩ := hw
            have nrm : ¬ Rm w := fun hr => nnw ⟨hr, ozw⟩
            have h2 : ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w := ⟨nrm, u, hZN_Rm u hu, uw⟩
            rw [if_pos ⟨nnw, ozw, u, hu, uw⟩, if_neg h2n, if_pos h2, if_neg hs, if_pos ozw]; omega
          · rw [if_neg hw, if_neg h2n]; omega
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.le_add_left _ _)) hcut)
    have ex_out : ∃ y, D.O_z y ∧ ¬ N' y := by
      apply Classical.byContradiction; intro no
      have allN : ∀ v, D.O_z v → N' v := fun v hv => Classical.byContradiction fun nn => no ⟨v, hv, nn⟩
      have hit_w : ∀ w, D.Z_reaches w → ∃ u, ZN u ∧ G.adj u w := fun w hw =>
        hw.elim (fun zw => ⟨D.z, .inl rfl, zw⟩) (fun ⟨u, hu, uw⟩ => ⟨u, .inr (allN u hu), uw⟩)
      have d1 := sites_drop (G := G) (p := fun w => Sink w ∧ ∃ u, ZN u ∧ G.adj u w) ⟨.inl rfl, hit_w D.w₁ hz1⟩
      have d2 := sites_drop (G := G) (p := fun w => (Sink w ∧ ∃ u, ZN u ∧ G.adj u w) ∧ w ≠ D.w₁)
        ⟨⟨.inr (.inl rfl), hit_w D.w₂ hz2⟩, D.dw₁₂.symm⟩
      omega
    obtain ⟨y, hyOz, nyN⟩ := ex_out
    have hZN_z : ZN D.z := .inl rfl
    have hnyZN : ¬ ZN y := fun h => h.elim (fun e => (D.O_ne_zeros hyOz.1.1).2.2.2.2 e) nyN
    -- Walk `hyOz.2 : Join G (z ∨ O_rest) z y` stays in `z ∨ O_z`, so crosses from `ZN` to `O_z \ N'`!
    have hj_Oz : Join G (fun x => x = D.z ∨ D.O_z x) D.z y := by
      have aux : ∀ {b}, Join G (fun x => x = D.z ∨ D.O_rest x) D.z b → Join G (fun x => x = D.z ∨ D.O_z x) D.z b := by
        intro b j
        induction j with
        | refl h => exact .refl (.inl rfl)
        | @tail p q j' pq hq ih =>
          rcases hq with rfl | hrest
          · exact ih.tail pq (.inl rfl)
          · exact ih.tail pq (.inr ⟨hrest, j'.tail pq (.inr hrest)⟩)
      exact aux hyOz.2
    obtain ⟨u₀, qz, _, hu0, hqz_in, hnqz_ZN, hu0qz⟩ := hj_Oz.cross hZN_z hnyZN
    have hqz_Oz : D.O_z qz := hqz_in.resolve_left fun e => hnqz_ZN (.inl e)
    have hnqz_N : ¬ N' qz := fun h => hnqz_ZN (.inr h)
    have hbd1 := sites_drop (G := G) (p := fun w => ¬ N' w ∧ D.O_z w ∧ ∃ u, ZN u ∧ G.adj u w) ⟨hnqz_N, hqz_Oz, u₀, hu0, hu0qz⟩
    refine ⟨N', qz, fun _ h => h.2, hqz_Oz, hnqz_N, fun u v hu uv ozv nnv => ?_, fun u hu => ?_⟩
    · apply Classical.byContradiction; intro vq
      have d2 := sites_drop (G := G)
        (p := fun w => (¬ N' w ∧ D.O_z w ∧ ∃ u, ZN u ∧ G.adj u w) ∧ w ≠ qz) ⟨⟨nnv, ozv, u, hu, uv⟩, vq⟩
      omega
    · refine ⟨fun uw => ?_, fun uw => ?_, fun uw => ?_⟩
      · have d := sites_drop (G := G) (p := fun w => Sink w ∧ ∃ u, ZN u ∧ G.adj u w) ⟨.inl rfl, u, hu, uw⟩; omega
      · have d := sites_drop (G := G) (p := fun w => Sink w ∧ ∃ u, ZN u ∧ G.adj u w) ⟨.inr (.inl rfl), u, hu, uw⟩; omega
      · have d := sites_drop (G := G) (p := fun w => Sink w ∧ ∃ u, ZN u ∧ G.adj u w) ⟨.inr (.inr rfl), u, hu, uw⟩; omega

/-! ## Section 3: Subgraph Lift Wrappers for Engines 2, 3, 4 -/

theorem sub_cut_and_z_comp {M K : V → Prop} {P : Board V} {q a : V}
    (hsubM_S : ∀ v, M v → D.S v) (hsubK_S : ∀ v, K v → D.S v) (hq_S : D.S q)
    (hsubM : ∀ v, M v → v ≠ r ∧ v ≠ D.w₁ ∧ v ≠ D.w₂ ∧ v ≠ D.w₃ ∧ v ≠ D.z ∧ v ≠ q)
    (hsubK : ∀ v, K v → v ≠ r ∧ v ≠ D.w₁ ∧ v ≠ D.w₂ ∧ v ≠ D.w₃ ∧ v ≠ D.z ∧ v ≠ q ∧ ¬ M v)
    (hq_ne : q ≠ r ∧ q ≠ D.w₁ ∧ q ≠ D.w₂ ∧ q ≠ D.w₃ ∧ q ≠ D.z)
    (ha : M a)
    (exM : ∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = D.w₃)
    (exK : ∀ u v, K u → G.adj u v → K v ∨ v = D.w₁ ∨ v = D.w₂ ∨ v = D.z)
    (hOut_nr : ∀ u, D.S u → ¬ M u → ¬ K u → u ≠ r → u ≠ D.w₁ → u ≠ D.w₂ → u ≠ D.w₃ → ¬ G.adj u r)
    (hOut_nw3 : ∀ u, D.S u → ¬ M u → ¬ K u → u ≠ r → u ≠ D.w₁ → u ≠ D.w₂ → u ≠ D.w₃ → ¬ G.adj u D.w₃)
    (hP_supp : ∀ v, 1 ≤ P v → K v) (hP_four : mass G P = 4) (hP_ev : ∀ v, P v % 2 = 0)
    (hno1 : ¬ Delivers G (onSet K ⊞ P) D.w₁ 2)
    (hno2 : ¬ Delivers G (onSet K ⊞ P) D.w₂ 2) : False := by
  have neS : ∀ {x y : V} {hx : D.S x} {hy : D.S y}, x ≠ y → (⟨x, hx⟩ : {v // D.S v}) ≠ ⟨y, hy⟩ :=
    fun h e => h (congrArg Subtype.val e)
  refine cut_and_z_comp_contradiction (G := D.subGraph) (r := ⟨r, D.S_r⟩) D.subGraph_upN
    (w₁ := ⟨D.w₁, D.S_w1⟩) (w₂ := ⟨D.w₂, D.S_w2⟩) (w₃ := ⟨D.w₃, D.S_w3⟩)
    (z := ⟨D.z, D.S_z⟩) (q := ⟨q, hq_S⟩) (a := ⟨a, hsubM_S a ha⟩)
    (M := fun x => M x.1) (K := fun x => K x.1) (P := fun x => P x.1)
    (neS D.w_ne_r.1) (neS D.w_ne_r.2.1) (neS D.w_ne_r.2.2) (neS D.zr) (neS hq_ne.1)
    (neS D.dw₁₂) (neS D.dw₁₃) (neS D.dz₁) (neS hq_ne.2.1)
    (neS D.dw₂₃) (neS D.dz₂) (neS hq_ne.2.2.1) (neS D.dz₃) (neS hq_ne.2.2.2.1) (neS hq_ne.2.2.2.2)
    (fun x hx => let h := hsubM x.1 hx; ⟨neS h.1, neS h.2.1, neS h.2.2.1, neS h.2.2.2.1, neS h.2.2.2.2.1, neS h.2.2.2.2.2⟩)
    (fun x hx => let h := hsubK x.1 hx; ⟨neS h.1, neS h.2.1, neS h.2.2.1, neS h.2.2.2.1, neS h.2.2.2.2.1, neS h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    ha
    (fun u v hu uv => by rcases exM u.1 v.1 hu uv with h | e | e; exact .inl h; exact .inr (.inl (Subtype.ext e)); exact .inr (.inr (Subtype.ext e)))
    (fun u v hu uv => by rcases exK u.1 v.1 hu uv with h | e | e | e; exact .inl h; exact .inr (.inl (Subtype.ext e)); exact .inr (.inr (.inl (Subtype.ext e))); exact .inr (.inr (.inr (Subtype.ext e))))
    (fun u nM nK nr nw1 nw2 nw3 => hOut_nr u.1 u.2 nM nK (fun e => nr (Subtype.ext e)) (fun e => nw1 (Subtype.ext e)) (fun e => nw2 (Subtype.ext e)) (fun e => nw3 (Subtype.ext e)))
    (fun u nM nK nr nw1 nw2 nw3 => hOut_nw3 u.1 u.2 nM nK (fun e => nr (Subtype.ext e)) (fun e => nw1 (Subtype.ext e)) (fun e => nw2 (Subtype.ext e)) (fun e => nw3 (Subtype.ext e)))
    (fun x hx => hP_supp x.1 hx)
    ((D.subGraph_mass fun v nv => Classical.byContradiction fun h => nv (hsubK_S v (hP_supp v (by omega)))).trans hP_four)
    (fun x => hP_ev x.1)
    (fun hd => hno1 (D.subGraph_delivers (fun x => by by_cases hx : K x.1 <;> simp [addBoard, onSet, hx]) hd))
    (fun hd => hno2 (D.subGraph_delivers (fun x => by by_cases hx : K x.1 <;> simp [addBoard, onSet, hx]) hd))

/-! ## Section 4: Complete Closure of `FFFs.case_111` -/

theorem disj_111 (nj12 : ¬ D.K₁ D.h₂) (nj13 : ¬ D.K₁ D.h₃) (nj23 : ¬ D.K₂ D.h₃) :
    (∀ v, D.K₁ v → ¬ D.K₂ v) ∧ (∀ v, D.K₁ v → ¬ D.K₃ v) ∧ (∀ v, D.K₂ v → ¬ D.K₃ v) :=
  ⟨fun _ a b => nj12 (a.trans b.symm), fun _ a b => nj13 (a.trans b.symm), fun _ a b => nj23 (a.trans b.symm)⟩

theorem lobe_fork_K (D : FFFs G r C) {u t : V} (hu : D.R₁' u) (ut : G.adj u t) (nt : ¬ D.K₁ t) :
    Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₁ 1 ⊞ single t 1) :=
  (D.lobe_fork hu ut nt).more fun v => by
    dsimp only [addBoard, onSet]
    by_cases h : D.R₁' v ∨ v = D.h₁
    · rw [if_pos h, if_pos (h.elim (fun x => (D.R₁'_sub x).1) (fun e => e ▸ D.K₁_h₁))]; omega
    · rw [if_neg h]; omega

theorem onSet_K1_swap12 (D : FFFs G r C) (v : V) : onSet D.swap12.K₁ v = onSet D.K₂ v := rfl
theorem onSet_K1_swap13 (D : FFFs G r C) (v : V) : onSet D.swap13.K₁ v = onSet D.K₃ v := rfl

theorem O_z_swap12 (D : FFFs G r C) {u : V} (h : D.swap12.O_z u) : D.O_z u := by
  have nk : ∀ x, D.swap12.O_rest x → D.O_rest x := fun x hx =>
    ⟨hx.1, fun hk => hx.2 (hk.elim (fun a => .inr (.inl a)) (fun hk => hk.elim (fun a => .inl a) (fun a => .inr (.inr a))))⟩
  exact ⟨nk u h.1, h.2.mono fun x hx => hx.elim .inl (fun a => .inr (nk x a))⟩

theorem O_z_swap23 (D : FFFs G r C) {u : V} (h : D.swap23.O_z u) : D.O_z u := by
  have nk : ∀ x, D.swap23.O_rest x → D.O_rest x := fun x hx =>
    ⟨hx.1, fun hk => hx.2 (hk.elim .inl (fun hk => hk.elim (fun a => .inr (.inr a)) (fun a => .inr (.inl a))))⟩
  exact ⟨nk u h.1, h.2.mono fun x hx => hx.elim .inl (fun a => .inr (nk x a))⟩

theorem O_z_swap13 (D : FFFs G r C) {u : V} (h : D.swap13.O_z u) : D.O_z u := by
  have nk : ∀ x, D.swap13.O_rest x → D.O_rest x := fun x hx =>
    ⟨hx.1, fun hk => hx.2 (hk.elim (fun a => .inr (.inr a)) (fun hk => hk.elim (fun a => .inr (.inl a)) (fun a => .inl a)))⟩
  exact ⟨nk u h.1, h.2.mono fun x hx => hx.elim .inl (fun a => .inr (nk x a))⟩

theorem Z_reaches_swap12 (D : FFFs G r C) {t : V} (h : D.swap12.Z_reaches t) : D.Z_reaches t :=
  h.elim .inl (fun ⟨u, hu, ut⟩ => .inr ⟨u, D.O_z_swap12 hu, ut⟩)

theorem Z_reaches_swap23 (D : FFFs G r C) {t : V} (h : D.swap23.Z_reaches t) : D.Z_reaches t :=
  h.elim .inl (fun ⟨u, hu, ut⟩ => .inr ⟨u, D.O_z_swap23 hu, ut⟩)

theorem Z_reaches_swap13 (D : FFFs G r C) {t : V} (h : D.swap13.Z_reaches t) : D.Z_reaches t :=
  h.elim .inl (fun ⟨u, hu, ut⟩ => .inr ⟨u, D.O_z_swap13 hu, ut⟩)

theorem onSet_Oz_swap23 (D : FFFs G r C) (v : V) : onSet D.swap23.O_z v = onSet D.O_z v := by
  dsimp only [onSet]
  by_cases h : D.O_z v
  · rw [if_pos h, if_pos (D.swap23.O_z_swap23 (by exact h))]
  · rw [if_neg h, if_neg (fun h' => h (D.O_z_swap23 h'))]

theorem onSet_Oz_swap13 (D : FFFs G r C) (v : V) : onSet D.swap13.O_z v = onSet D.O_z v := by
  dsimp only [onSet]
  by_cases h : D.O_z v
  · rw [if_pos h, if_pos (D.swap13.O_z_swap13 (by exact h))]
  · rw [if_neg h, if_neg (fun h' => h (D.O_z_swap13 h'))]

theorem cov_111 (nj12 : ¬ D.K₁ D.h₂) (nj13 : ¬ D.K₁ D.h₃) (nj23 : ¬ D.K₂ D.h₃) :
    ∀ v, onSet D.K₁ v + onSet D.K₂ v + onSet D.K₃ v + onSet D.O_z v ≤ onSet D.O v := by
  have ⟨d12, d13, d23⟩ := D.disj_111 nj12 nj13 nj23
  intro v; dsimp only [onSet]
  by_cases k1 : D.K₁ v
  · have nOz : ¬ D.O_z v := fun h => h.1.2 (.inl k1)
    rw [if_pos k1, if_neg (d12 v k1), if_neg (d13 v k1), if_neg nOz, if_pos k1.last]; omega
  · by_cases k2 : D.K₂ v
    · have nOz : ¬ D.O_z v := fun h => h.1.2 (.inr (.inl k2))
      rw [if_neg k1, if_pos k2, if_neg (d23 v k2), if_neg nOz, if_pos k2.last]; omega
    · by_cases k3 : D.K₃ v
      · have nOz : ¬ D.O_z v := fun h => h.1.2 (.inr (.inr k3))
        rw [if_neg k1, if_neg k2, if_pos k3, if_neg nOz, if_pos k3.last]; omega
      · by_cases oz : D.O_z v
        · rw [if_neg k1, if_neg k2, if_neg k3, if_pos oz, if_pos oz.1.1]; omega
        · rw [if_neg k1, if_neg k2, if_neg k3, if_neg oz]; omega

theorem case_111_one_wins (nj12 : ¬ D.K₁ D.h₂) (nj13 : ¬ D.K₁ D.h₃) (nj23 : ¬ D.K₂ D.h₃)
    (hw3 : Can G (onSet D.K₃ ⊞ D.P₃) (single r 1))
    (hn1 : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    (hn2 : ¬ Can G (onSet D.K₂ ⊞ D.P₂) (single r 1)) : Delivers G C r 2 := by
  have hcov := D.cov_111 nj12 nj13 nj23
  have hw_both_w3 : ∀ u₁ u₂, D.K₁ u₁ → G.adj u₁ D.w₃ → D.K₂ u₂ → G.adj u₂ D.w₃ → Delivers G C r 2 := by
    intro u₁ u₂ h1 u1w h2 u2w
    obtain ⟨a₁, pa₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
    obtain ⟨a₂, pa₂, _⟩ := LeafFiveProof.full_some_pair D.f₂
    have nw3_1 : ¬ D.K₁ D.w₃ := fun h => (D.O_ne_zeros h.last).2.2.2.1 rfl
    have nw3_2 : ¬ D.K₂ D.w₃ := fun h => (D.O_ne_zeros h.last).2.2.2.1 rfl
    have c1 : Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₃ 1) :=
      (D.send_one_from_comp (D.K₁_conn a₁ u₁ (D.sP₁_K₁ a₁ (by omega)) h1) u1w nw3_1).more fun v => by
        by_cases e : v = a₁; · subst v; simp [addBoard, single]; omega
        · simp [addBoard, single, e]
    have c2 : Can G (onSet D.K₂ ⊞ D.P₂) (single D.w₃ 1) :=
      (D.send_one_from_comp (D.K₂_conn a₂ u₂ (D.sP₂_K₂ a₂ (by omega)) h2) u2w nw3_2).more fun v => by
        by_cases e : v = a₂; · subst v; simp [addBoard, single]; omega
        · simp [addBoard, single, e]
    exact D.deliver_of_can (LeafFiveProof.can_join_door D.f₃.door.1 c1 c2) hw3 fun v => by
      have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  -- Direct version: branch on `K₁ ~ w₂` or `K₂ ~ w₁` first!
  have win_1_hits_2 : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      Can G (onSet D'.K₃ ⊞ D'.P₃) (single r 1) → (∃ u, D'.K₁ u ∧ G.adj u D'.w₂) → Delivers G C r 2 := by
    intro D' n12 n13 n23 w3 ⟨u, hu, uw⟩
    obtain ⟨a₁, pa₁, _⟩ := LeafFiveProof.full_some_pair D'.f₁
    have nw2 : ¬ D'.K₁ D'.w₂ := fun h => (D'.O_ne_zeros h.last).2.2.1 rfl
    have c1 : Can G (onSet D'.K₁ ⊞ D'.P₁) (single D'.w₂ 1) :=
      (D'.send_one_from_comp (D'.K₁_conn a₁ u (D'.sP₁_K₁ a₁ (by omega)) hu) uw nw2).more fun v => by
        by_cases e : v = a₁; · subst v; simp [addBoard, single]; omega
        · simp [addBoard, single, e]
    exact D'.deliver_of_can (LeafFiveProof.can_join_door D'.f₂.door.1 c1 (D'.full_one_door D'.f₂)) w3 fun v => by
      have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega
  by_cases h12 : ∃ u, D.K₁ u ∧ G.adj u D.w₂
  · exact win_1_hits_2 D nj12 nj13 nj23 hw3 h12
  by_cases h21 : ∃ u, D.K₂ u ∧ G.adj u D.w₁
  · exact win_1_hits_2 D.swap12 (fun h => nj12 h.symm) nj23 nj13 hw3 h21
  have go_nw3 : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      Can G (onSet D'.K₃ ⊞ D'.P₃) (single r 1) →
      ¬ Can G (onSet D'.K₁ ⊞ D'.P₁) (single r 1) → ¬ Can G (onSet D'.K₂ ⊞ D'.P₂) (single r 1) →
      (∀ u, D'.K₁ u → ¬ G.adj u D'.w₂) → (∀ u, D'.K₂ u → ¬ G.adj u D'.w₁) →
      (∀ u, D'.K₂ u → ¬ G.adj u D'.w₃) → Delivers G C r 2 := by
    intro D' n12 n13 n23 w3 n1 n2 k1nw2 k2nw1 k2nw3
    have hK2z2 : Delivers G (onSet D'.K₂ ⊞ D'.P₂) D'.z 2 := D'.swap12.K₁_to_z2 n2 fun u v ku uv => by
      rcases D'.swap12.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
      · exact .inl kv
      · exact absurd uv (D'.swap12.K₁_no_r n2 u ku)
      · exact .inr (.inl rfl)
      · exact absurd uv (k2nw1 u ku)
      · exact absurd uv (k2nw3 u ku)
      · exact .inr (.inr rfl)
    have hK1z : ∃ u, D'.K₁ u ∧ G.adj u D'.z := by
      apply Classical.byContradiction; intro noz
      have nw1 : ¬ D'.K₁ D'.w₁ := fun h => (D'.O_ne_zeros h.last).2.1 rfl
      have nw3 : ¬ D'.K₁ D'.w₃ := fun h => (D'.O_ne_zeros h.last).2.2.2.1 rfl
      rcases D'.K₁_L1_two_exits D'.w_ne_r.1 D'.w_ne_r.2.2 nw1 nw3 (fun u v ku uv => by
        rcases D'.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
        · exact .inl kv
        · exact absurd uv (D'.K₁_no_r n1 u ku)
        · exact .inr (.inl rfl)
        · exact absurd uv (k1nw2 u ku)
        · exact .inr (.inr rfl)
        · exact absurd ⟨u, ku, uv⟩ noz) with h1 | h3
      · exact D'.K₁_no_door2 n1 D'.f₁.door.1 h1
      · exact D'.K₁_no_door2 n1 D'.f₃.door.1 h3
    have w12 : Can G (onSet D'.K₁ ⊞ D'.P₁ ⊞ (onSet D'.K₂ ⊞ D'.P₂)) (single r 1) :=
      (((Can.deliver.2 hK2z2).left (onSet D'.K₁ ⊞ D'.P₁)).more fun v => by simp only [addBoard]; omega).trans
        ((D'.win_with_z2_into_K₁ hK1z).more fun v => by simp only [addBoard]; omega)
    exact D'.deliver_of_can w12 w3 fun v => by
      have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega
  by_cases h23 : ∃ u, D.K₂ u ∧ G.adj u D.w₃
  · by_cases h13 : ∃ u, D.K₁ u ∧ G.adj u D.w₃
    · obtain ⟨u₁, h1, u1w⟩ := h13; obtain ⟨u₂, h2, u2w⟩ := h23
      exact hw_both_w3 u₁ u₂ h1 u1w h2 u2w
    · exact go_nw3 D.swap12 (fun h => nj12 h.symm) nj23 nj13 hw3 hn2 hn1
        (fun u hu uw => h21 ⟨u, hu, uw⟩) (fun u hu uw => h12 ⟨u, hu, uw⟩) (fun u hu uw => h13 ⟨u, hu, uw⟩)
  · exact go_nw3 D nj12 nj13 nj23 hw3 hn1 hn2
      (fun u hu uw => h12 ⟨u, hu, uw⟩) (fun u hu uw => h21 ⟨u, hu, uw⟩) (fun u hu uw => h23 ⟨u, hu, uw⟩)

theorem case_111_two_forks (nj12 : ¬ D.K₁ D.h₂) (nj13 : ¬ D.K₁ D.h₃) (nj23 : ¬ D.K₂ D.h₃)
    (hn1 : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    (hn2 : ¬ Can G (onSet D.K₂ ⊞ D.P₂) (single r 1))
    (hn3 : ¬ Can G (onSet D.K₃ ⊞ D.P₃) (single r 1))
    (hR1 : ∃ u, D.R₁' u ∧ G.adj u D.w₃)
    (hR2 : ∃ u, D.swap12.R₁' u ∧ G.adj u D.w₃)
    (hR3z : ∃ u, D.swap13.R₁' u ∧ G.adj u D.z)
    (hR3_nw1 : ∀ u, D.swap13.R₁' u → ¬ G.adj u D.w₁)
    (hR3_nw2 : ∀ u, D.swap13.R₁' u → ¬ G.adj u D.w₂) : Delivers G C r 2 := by
  have hcov := D.cov_111 nj12 nj13 nj23
  obtain ⟨u₁, hu₁, u1w3⟩ := hR1; obtain ⟨u₂, hu₂, u2w3⟩ := hR2; obtain ⟨u₃, hu₃, u3z⟩ := hR3z
  have nw3_1 : ¬ D.K₁ D.w₃ := fun h => (D.O_ne_zeros h.last).2.2.2.1 rfl
  have nw3_2 : ¬ D.K₂ D.w₃ := fun h => (D.O_ne_zeros h.last).2.2.2.1 rfl
  have nz_3 : ¬ D.K₃ D.z := fun h => (D.O_ne_zeros h.last).2.2.2.2 rfl
  have fork1 : Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₁ 1 ⊞ single D.w₃ 1) :=
    (D.lobe_fork hu₁ u1w3 nw3_1).more fun v => by
      by_cases h : D.R₁' v ∨ v = D.h₁
      · have k : D.K₁ v := h.elim (fun x => (D.R₁'_sub x).1) (fun e => e ▸ D.K₁_h₁)
        simp [addBoard, onSet, h, k]
      · simp [addBoard, onSet, h]
  have fork2 : Can G (onSet D.K₂ ⊞ D.P₂) (single D.w₂ 1 ⊞ single D.w₃ 1) :=
    D.swap12.lobe_fork_K hu₂ u2w3 nw3_2
  -- 1. Clear `K₁ ≁ w₂` and `K₂ ≁ w₁`!
  have win_K1_w2 : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      (∃ u, D'.R₁' u ∧ G.adj u D'.w₃) → (∃ u, D'.swap12.R₁' u ∧ G.adj u D'.w₃) →
      (∃ u, D'.K₁ u ∧ G.adj u D'.w₂) → Delivers G C r 2 := by
    intro D' n12 n13 n23 ⟨r1, hr1, r1w3⟩ ⟨r2, hr2, r2w3⟩ ⟨x, hxK, xw2⟩
    have nw2_1 : ¬ D'.K₁ D'.w₂ := fun h => (D'.O_ne_zeros h.last).2.2.1 rfl
    have nw3_1' : ¬ D'.K₁ D'.w₃ := fun h => (D'.O_ne_zeros h.last).2.2.2.1 rfl
    have nw3_2' : ¬ D'.K₂ D'.w₃ := fun h => (D'.O_ne_zeros h.last).2.2.2.1 rfl
    have fk2 : Can G (onSet D'.K₂ ⊞ D'.P₂) (single D'.w₂ 1 ⊞ single D'.w₃ 1) :=
      D'.swap12.lobe_fork_K hr2 r2w3 nw3_2'
    by_cases xh1 : x = D'.h₁
    · exact absurd (xh1 ▸ xw2) D'.h₁_nw₂
    by_cases xR1 : D'.R₁' x
    · have fk1 : Can G (onSet D'.K₁ ⊞ D'.P₁) (single D'.w₁ 1 ⊞ single D'.w₂ 1) :=
        (D'.lobe_fork xR1 xw2 nw2_1).more fun v => by
          by_cases h : D'.R₁' v ∨ v = D'.h₁
          · simp [addBoard, onSet, h, h.elim (fun z => (D'.R₁'_sub z).1) (fun e => e ▸ D'.K₁_h₁)]
          · simp [addBoard, onSet, h]
      exact D'.win_two_doors D'.f₂.door.1 D'.f₃.door.1 D'.dw₂₃
        (((fk1.add fk2).add (D'.full_one_door D'.f₃)).less fun v => by
          by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, D'.dw₁₂.symm, D'.dw₂₃]
          by_cases e3 : v = D'.w₃; · subst v; simp [addBoard, single, D'.dw₁₃.symm, e2]
          simp [addBoard, single, e2, e3])
        fun v => by have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega
    · have fk1 : Can G (onSet D'.K₁ ⊞ D'.P₁) (single D'.w₃ 1 ⊞ single D'.w₂ 1) :=
        D'.behind_fork hr1 r1w3 nw3_1' ⟨hxK, xh1, xR1⟩ xw2 nw2_1
      exact D'.win_two_doors D'.f₂.door.1 D'.f₃.door.1 D'.dw₂₃
        ((fk1.add fk2).less fun v => by
          by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, D'.dw₂₃]
          by_cases e3 : v = D'.w₃; · subst v; simp [addBoard, single, e2]
          simp [addBoard, single, e2, e3])
        fun v => by have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega
  by_cases h12 : ∃ u, D.K₁ u ∧ G.adj u D.w₂
  · exact win_K1_w2 D nj12 nj13 nj23 ⟨u₁, hu₁, u1w3⟩ ⟨u₂, hu₂, u2w3⟩ h12
  by_cases h21 : ∃ u, D.K₂ u ∧ G.adj u D.w₁
  · exact win_K1_w2 D.swap12 (fun h => nj12 h.symm) nj23 nj13 ⟨u₂, hu₂, u2w3⟩ ⟨u₁, hu₁, u1w3⟩ h21
  have k1nw2 : ∀ u, D.K₁ u → ¬ G.adj u D.w₂ := fun u hu uw => h12 ⟨u, hu, uw⟩
  have k2nw1 : ∀ u, D.K₂ u → ¬ G.adj u D.w₁ := fun u hu uw => h21 ⟨u, hu, uw⟩
  -- 2. Clear `K₃ ≁ w₁, w₂`!
  have win_K3_w1 : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      (∃ u, D'.R₁' u ∧ G.adj u D'.w₃) → (∃ u, D'.swap12.R₁' u ∧ G.adj u D'.w₃) →
      (∃ u, D'.swap13.R₁' u ∧ G.adj u D'.z) → (∀ u, D'.swap13.R₁' u → ¬ G.adj u D'.w₁) →
      (∃ u, D'.K₃ u ∧ G.adj u D'.w₁) → Delivers G C r 2 := by
    intro D' n12 n13 n23 ⟨r1, hr1, r1w3⟩ ⟨r2, hr2, r2w3⟩ ⟨r3, hr3, r3z⟩ nr3w1 ⟨x, hxK, xw1⟩
    have xh3 : x ≠ D'.h₃ := fun e => D'.h₃_nw₁ (e ▸ xw1)
    have xR3 : ¬ D'.swap13.R₁' x := fun h => nr3w1 x h xw1
    have nw1_3 : ¬ D'.K₃ D'.w₁ := fun h => (D'.O_ne_zeros h.last).2.1 rfl
    have nz_3' : ¬ D'.K₃ D'.z := fun h => (D'.O_ne_zeros h.last).2.2.2.2 rfl
    have nw3_1' : ¬ D'.K₁ D'.w₃ := fun h => (D'.O_ne_zeros h.last).2.2.2.1 rfl
    have nw3_2' : ¬ D'.K₂ D'.w₃ := fun h => (D'.O_ne_zeros h.last).2.2.2.1 rfl
    have fk3 : Can G (onSet D'.K₃ ⊞ D'.P₃) (single D'.z 1 ⊞ single D'.w₁ 1) :=
      D'.swap13.behind_fork hr3 r3z nz_3' ⟨hxK, xh3, xR3⟩ xw1 nw1_3
    have fk1 : Can G (onSet D'.K₁ ⊞ D'.P₁) (single D'.w₁ 1 ⊞ single D'.w₃ 1) :=
      D'.lobe_fork_K hr1 r1w3 nw3_1'
    have fk2 : Can G (onSet D'.K₂ ⊞ D'.P₂) (single D'.w₂ 1 ⊞ single D'.w₃ 1) :=
      D'.swap12.lobe_fork_K hr2 r2w3 nw3_2'
    exact D'.win_two_doors D'.f₁.door.1 D'.f₃.door.1 D'.dw₁₃
      (((fk1.add fk2).add fk3).less fun v => by
        by_cases e1 : v = D'.w₁; · subst v; simp [addBoard, single, D'.dw₁₃] <;> omega
        by_cases e3 : v = D'.w₃; · subst v; simp [addBoard, single, e1] <;> omega
        simp [addBoard, single, e1, e3])
      fun v => by have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega
  by_cases h31 : ∃ u, D.K₃ u ∧ G.adj u D.w₁
  · exact win_K3_w1 D nj12 nj13 nj23 ⟨u₁, hu₁, u1w3⟩ ⟨u₂, hu₂, u2w3⟩ ⟨u₃, hu₃, u3z⟩ hR3_nw1 h31
  by_cases h32 : ∃ u, D.K₃ u ∧ G.adj u D.w₂
  · exact win_K3_w1 D.swap12 (fun h => nj12 h.symm) nj23 nj13 ⟨u₂, hu₂, u2w3⟩ ⟨u₁, hu₁, u1w3⟩ ⟨u₃, hu₃, u3z⟩ hR3_nw2 h32
  have k3nw1 : ∀ u, D.K₃ u → ¬ G.adj u D.w₁ := fun u hu uw => h31 ⟨u, hu, uw⟩
  have k3nw2 : ∀ u, D.K₃ u → ¬ G.adj u D.w₂ := fun u hu uw => h32 ⟨u, hu, uw⟩
  -- 3. `K₃ ⊞ P₃ → z (2)` by `L1`!
  have hK3z2 : Delivers G (onSet D.K₃ ⊞ D.P₃) D.z 2 := D.swap13.K₁_to_z2 hn3 fun u v ku uv => by
    rcases D.swap13.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
    · exact .inl kv
    · exact absurd uv (D.swap13.K₁_no_r hn3 u ku)
    · exact .inr (.inl rfl)
    · exact absurd uv (k3nw2 u ku)
    · exact absurd uv (k3nw1 u ku)
    · exact .inr (.inr rfl)
  -- 4. Clear `Z_reaches r`, `Z_reaches w₁`, `Z_reaches w₂`!
  have nOz_r : ¬ D.O_z r := fun h => (D.O_ne_zeros h.1.1).1 rfl
  have nOz_w1 : ¬ D.O_z D.w₁ := fun h => (D.O_ne_zeros h.1.1).2.1 rfl
  have nOz_w2 : ¬ D.O_z D.w₂ := fun h => (D.O_ne_zeros h.1.1).2.2.1 rfl
  by_cases hzr : D.Z_reaches r
  · have w1 : Can G (onSet D.K₁ ⊞ D.P₁ ⊞ (onSet D.K₂ ⊞ D.P₂)) (single r 1) :=
      ((fork1.add fork2).less fun v => by
        by_cases e : v = D.w₃; · subst v; simp [addBoard, single]; omega
        · simp [addBoard, single, e]).trans (Can.move D.f₃.door.1)
    have w2 : Can G (onSet D.K₃ ⊞ D.P₃ ⊞ onSet D.O_z) (single r 1) :=
      (((Can.deliver.2 hK3z2).left (onSet D.O_z)).more fun v => by simp only [addBoard]; omega).trans
        ((D.Z_reaches_send hzr D.zr.symm nOz_r).more fun v => by simp only [addBoard]; omega)
    exact D.deliver_of_can w1 w2 fun v => by
      have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  by_cases hzw1 : D.Z_reaches D.w₁
  · have c_w1 : Can G (onSet D.K₃ ⊞ D.P₃ ⊞ onSet D.O_z) (single D.w₁ 1) :=
      (((Can.deliver.2 hK3z2).left (onSet D.O_z)).more fun v => by simp only [addBoard]; omega).trans
        ((D.Z_reaches_send hzw1 D.dz₁.symm nOz_w1).more fun v => by simp only [addBoard]; omega)
    exact D.win_two_doors D.f₁.door.1 D.f₃.door.1 D.dw₁₃
      (((fork1.add fork2).add c_w1).less fun v => by
        by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dw₁₃] <;> omega
        by_cases e3 : v = D.w₃; · subst v; simp [addBoard, single, e1] <;> omega
        simp [addBoard, single, e1, e3])
      fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  by_cases hzw2 : D.Z_reaches D.w₂
  · have c_w2 : Can G (onSet D.K₃ ⊞ D.P₃ ⊞ onSet D.O_z) (single D.w₂ 1) :=
      (((Can.deliver.2 hK3z2).left (onSet D.O_z)).more fun v => by simp only [addBoard]; omega).trans
        ((D.Z_reaches_send hzw2 D.dz₂.symm nOz_w2).more fun v => by simp only [addBoard]; omega)
    exact D.win_two_doors D.f₂.door.1 D.f₃.door.1 D.dw₂₃
      (((fork1.add fork2).add c_w2).less fun v => by
        by_cases e2 : v = D.w₂; · subst v; simp [addBoard, single, D.dw₂₃] <;> omega
        by_cases e3 : v = D.w₃; · subst v; simp [addBoard, single, e2] <;> omega
        simp [addBoard, single, e2, e3])
      fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  -- 5. Run `menger_K1_two` on `K₁` and `K₂` to `{w₃, z}`!
  have kill_cut : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      ¬ Can G (onSet D'.K₁ ⊞ D'.P₁) (single r 1) → ¬ Can G (onSet D'.K₂ ⊞ D'.P₂) (single r 1) →
      ¬ Can G (onSet D'.K₃ ⊞ D'.P₃) (single r 1) →
      (∀ u, D'.K₂ u → ¬ G.adj u D'.w₁) → (∀ u, D'.K₃ u → ¬ G.adj u D'.w₁) →
      ¬ D'.Z_reaches r → ¬ D'.Z_reaches D'.w₁ →
      ∀ (M : V → Prop) (q : V), (∀ v, M v → D'.K₁ v) → D'.K₁ q → ¬ M q → M D'.h₁ →
        (∀ u v, M u → G.adj u v → D'.K₁ v → ¬ M v → v = q) →
        (∀ u, M u → ¬ G.adj u r ∧ ¬ G.adj u D'.w₂ ∧ ¬ G.adj u D'.w₃ ∧ ¬ G.adj u D'.z) →
        (∀ u, D'.K₁ u → ¬ M u → ¬ G.adj u D'.w₁) → False := by
    intro D' n12 n13 n23 n1 n2 n3 d2nw1 d3nw1 nzr nzw1 M q sub qK nq mh1 exM noM outnw1
    -- Call `D'.swap13.sub_cut_and_z_comp` (`w₁ := D'.w₃, w₂ := D'.w₂, w₃ := D'.w₁, M := M, K := D'.K₃, P := D'.P₃`)!
    have ⟨d12, d13, d23⟩ := D'.disj_111 n12 n13 n23
    have qne := D'.O_ne_zeros qK.last
    refine D'.swap13.sub_cut_and_z_comp (M := M) (K := D'.K₃) (P := D'.P₃) (q := q) (a := D'.h₁)
      (fun v mv => .inl (.inr (.inr (sub v mv))))
      (fun v kv => .inl (.inl kv))
      (.inl (.inr (.inr qK)))
      (fun v mv => let ne := D'.O_ne_zeros (sub v mv).last; ⟨ne.1, ne.2.2.2.1, ne.2.2.1, ne.2.1, ne.2.2.2.2, fun e => nq (e ▸ mv)⟩)
      (fun v kv => let ne := D'.O_ne_zeros kv.last; ⟨ne.1, ne.2.2.2.1, ne.2.2.1, ne.2.1, ne.2.2.2.2, fun e => d13 q qK (e ▸ kv), fun m => d13 v (sub v m) kv⟩)
      ⟨qne.1, qne.2.2.2.1, qne.2.2.1, qne.2.1, qne.2.2.2.2⟩ mh1
      (fun u v mu uv => by
        rcases D'.ex_K₁ (sub u mu) uv with kv | rfl | rfl | rfl | rfl | rfl
        · by_cases mv : M v; · exact .inl mv
          · exact .inr (.inl (exM u v mu uv kv mv))
        · exact absurd uv (noM u mu).1
        · exact .inr (.inr rfl)
        · exact absurd uv (noM u mu).2.1
        · exact absurd uv (noM u mu).2.2.1
        · exact absurd uv (noM u mu).2.2.2)
      (fun u v ku uv => by
        rcases D'.swap13.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
        · exact .inl kv
        · exact absurd uv (D'.swap13.K₁_no_r n3 u ku)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact absurd uv (d3nw1 u ku)
        · exact .inr (.inr (.inr rfl)))
      (fun u su nmu nk3u ur uw3 uw2 uw1 => by
        rcases su with (k3 | k2 | k1) | oz | e | d | rfl
        · exact absurd k3 nk3u
        · exact D'.swap12.K₁_no_r n2 u k2
        · exact D'.K₁_no_r n1 u k1
        · exact fun adjr => nzr (.inr ⟨u, D'.O_z_swap13 oz, adjr⟩)
        · exact absurd e ur
        · rcases d with e | e | e; exact absurd e uw3; exact absurd e uw2; exact absurd e uw1
        · exact fun adjr => nzr (.inl adjr))
      (fun u su nmu nk3u ur uw3 uw2 uw1 => by
        rcases su with (k3 | k2 | k1) | oz | e | d | rfl
        · exact absurd k3 nk3u
        · exact d2nw1 u k2
        · exact outnw1 u k1 nmu
        · exact fun adj1 => nzw1 (.inr ⟨u, D'.O_z_swap13 oz, adj1⟩)
        · exact absurd e ur
        · rcases d with e | e | e; exact absurd e uw3; exact absurd e uw2; exact absurd e uw1
        · exact fun adj1 => nzw1 (.inl adj1))
      (fun v hv => D'.sP₃_K₃ v hv) D'.f₃.four D'.f₃.even
      (D'.swap13.K₁_no_door2 n3 D'.f₃.door.1) (D'.swap13.K₁_no_door2 n3 D'.f₂.door.1)
  rcases D.menger_K1_two hn1 ⟨u₁, hu₁, u1w3⟩ k1nw2 with fl1 | ⟨M₁, q₁, sub, qK, nq, mh1, _, exM, noM, outnw1⟩
  · rcases D.swap12.menger_K1_two hn2 ⟨u₂, hu₂, u2w3⟩ k2nw1 with fl2 | ⟨M₂, q₂, sub, qK, nq, mh2, _, exM, noM, outnw2⟩
    · have fl2' : Can G (onSet D.K₂ ⊞ D.P₂) (single D.w₃ 1 ⊞ single D.z 1) := fl2
      have w1 : Can G (onSet D.K₁ ⊞ D.P₁ ⊞ (onSet D.K₂ ⊞ D.P₂)) (single D.w₃ 2 ⊞ single D.z 2) :=
        (fl1.add fl2').less fun v => by
          by_cases e1 : v = D.w₃; · subst v; simp [addBoard, single, D.dz₃.symm]
          by_cases e2 : v = D.z; · subst v; simp [addBoard, single, e1]
          simp [addBoard, single, e1, e2]
      have w2 : Can G (single D.w₃ 2 ⊞ single D.z 2 ⊞ (onSet D.K₃ ⊞ D.P₃)) (single r 2) :=
        (((Can.move D.f₃.door.1).add (D.swap13.win_with_z2_into_K₁ ⟨u₃, (D.swap13.R₁'_sub hu₃).1, u3z⟩)).more
          fun v => by
            change single D.w₃ 2 v + (onSet D.K₃ v + D.P₃ v + single D.z 2 v) ≤
              single D.w₃ 2 v + single D.z 2 v + (onSet D.K₃ v + D.P₃ v); omega).less fun v => by
            by_cases e : v = r <;> simp [addBoard, single, e]
      exact delivers_mono (G := G) (fun v => by
        have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega)
        (Can.deliver.1 ((w1.left (onSet D.K₃ ⊞ D.P₃)).trans w2))
    · exact absurd (kill_cut D.swap12 (fun h => nj12 h.symm) nj23 nj13 hn2 hn1 hn3 k1nw2 k3nw2
        (fun h => hzr (D.Z_reaches_swap12 h)) (fun h => hzw2 (D.Z_reaches_swap12 h)) M₂ q₂ sub qK nq mh2 exM noM outnw2) id
  · exact absurd (kill_cut D nj12 nj13 nj23 hn1 hn2 hn3 k2nw1 k3nw1 hzr hzw1 M₁ q₁ sub qK nq mh1 exM noM outnw1) id

theorem case_111_one_fork (nj12 : ¬ D.K₁ D.h₂) (nj13 : ¬ D.K₁ D.h₃) (nj23 : ¬ D.K₂ D.h₃)
    (hn1 : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    (hn2 : ¬ Can G (onSet D.K₂ ⊞ D.P₂) (single r 1))
    (hn3 : ¬ Can G (onSet D.K₃ ⊞ D.P₃) (single r 1))
    (hR3 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₁)
    (hR1z : ∃ u, D.R₁' u ∧ G.adj u D.z) (hR1_nw2 : ∀ u, D.R₁' u → ¬ G.adj u D.w₂) (hR1_nw3 : ∀ u, D.R₁' u → ¬ G.adj u D.w₃)
    (hR2z : ∃ u, D.swap12.R₁' u ∧ G.adj u D.z) (hR2_nw1 : ∀ u, D.swap12.R₁' u → ¬ G.adj u D.w₁) (hR2_nw3 : ∀ u, D.swap12.R₁' u → ¬ G.adj u D.w₃) :
    Delivers G C r 2 := by
  have hcov := D.cov_111 nj12 nj13 nj23
  obtain ⟨u₃, hu₃, u3w1⟩ := hR3; obtain ⟨u₁, hu₁, u1z⟩ := hR1z; obtain ⟨u₂, hu₂, u2z⟩ := hR2z
  have nw1_3 : ¬ D.K₃ D.w₁ := fun h => (D.O_ne_zeros h.last).2.1 rfl
  have nz_1 : ¬ D.K₁ D.z := fun h => (D.O_ne_zeros h.last).2.2.2.2 rfl
  have nz_2 : ¬ D.K₂ D.z := fun h => (D.O_ne_zeros h.last).2.2.2.2 rfl
  have fork1 : Can G (onSet D.K₁ ⊞ D.P₁) (single D.w₁ 1 ⊞ single D.z 1) :=
    (D.lobe_fork hu₁ u1z nz_1).more fun v => by
      by_cases h : D.R₁' v ∨ v = D.h₁
      · simp [addBoard, onSet, h, h.elim (fun x => (D.R₁'_sub x).1) (fun e => e ▸ D.K₁_h₁)]
      · simp [addBoard, onSet, h]
  have fork2 : Can G (onSet D.K₂ ⊞ D.P₂) (single D.w₂ 1 ⊞ single D.z 1) :=
    D.swap12.lobe_fork_K hu₂ u2z nz_2
  have fork3 : Can G (onSet D.K₃ ⊞ D.P₃) (single D.w₃ 1 ⊞ single D.w₁ 1) :=
    D.swap13.lobe_fork_K hu₃ u3w1 nw1_3
  -- 1. Clear `Z_reaches r, w₂, w₃`!
  have nOz_r : ¬ D.O_z r := fun h => (D.O_ne_zeros h.1.1).1 rfl
  have nOz_w2 : ¬ D.O_z D.w₂ := fun h => (D.O_ne_zeros h.1.1).2.2.1 rfl
  have nOz_w3 : ¬ D.O_z D.w₃ := fun h => (D.O_ne_zeros h.1.1).2.2.2.1 rfl
  have h123 : Can G (onSet D.K₁ ⊞ D.P₁ ⊞ (onSet D.K₂ ⊞ D.P₂) ⊞ (onSet D.K₃ ⊞ D.P₃))
      (single D.w₁ 2 ⊞ single D.w₂ 1 ⊞ single D.w₃ 1 ⊞ single D.z 2) :=
    ((fork1.add fork2).add fork3).less fun v => by
      by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dw₁₂, D.dw₁₃, D.dz₁.symm] <;> omega
      by_cases e2 : v = D.w₂; · subst v; simp [addBoard, single, e1, D.dw₂₃, D.dz₂.symm] <;> omega
      by_cases e3 : v = D.w₃; · subst v; simp [addBoard, single, e1, e2, D.dz₃.symm] <;> omega
      by_cases ez : v = D.z; · subst v; simp [addBoard, single, e1, e2, e3] <;> omega
      simp [addBoard, single, e1, e2, e3, ez]
  by_cases hzr : D.Z_reaches r
  · have c_end : Can G (single D.w₁ 2 ⊞ single D.w₂ 1 ⊞ single D.w₃ 1 ⊞ single D.z 2 ⊞ onSet D.O_z) (single r 2) :=
      ((Can.move D.f₁.door.1).add (D.Z_reaches_send hzr D.zr.symm nOz_r)).more (fun v => by simp only [addBoard]; omega)
      |>.less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
    exact delivers_mono (G := G) (fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega)
      (Can.deliver.1 ((h123.left (onSet D.O_z)).trans c_end))
  by_cases hzw2 : D.Z_reaches D.w₂
  · have c_end : Can G (single D.w₁ 2 ⊞ single D.w₂ 1 ⊞ single D.w₃ 1 ⊞ single D.z 2 ⊞ onSet D.O_z) (single D.w₁ 2 ⊞ single D.w₂ 2) :=
      ((Can.refl (G := G) (single D.w₁ 2 ⊞ single D.w₂ 1)).add (D.Z_reaches_send hzw2 D.dz₂.symm nOz_w2)).more
        (fun v => by simp only [addBoard]; omega)
      |>.less fun v => by
        by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dw₁₂] <;> omega
        by_cases e2 : v = D.w₂; · subst v; simp [addBoard, single, e1] <;> omega
        simp [addBoard, single, e1, e2]
    exact D.win_two_doors D.f₁.door.1 D.f₂.door.1 D.dw₁₂ ((h123.left (onSet D.O_z)).trans c_end)
      fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  by_cases hzw3 : D.Z_reaches D.w₃
  · have c_end : Can G (single D.w₁ 2 ⊞ single D.w₂ 1 ⊞ single D.w₃ 1 ⊞ single D.z 2 ⊞ onSet D.O_z) (single D.w₁ 2 ⊞ single D.w₃ 2) :=
      ((Can.refl (G := G) (single D.w₁ 2 ⊞ single D.w₃ 1)).add (D.Z_reaches_send hzw3 D.dz₃.symm nOz_w3)).more
        (fun v => by simp only [addBoard]; omega)
      |>.less fun v => by
        by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dw₁₃] <;> omega
        by_cases e3 : v = D.w₃; · subst v; simp [addBoard, single, e1] <;> omega
        simp [addBoard, single, e1, e3]
    exact D.win_two_doors D.f₁.door.1 D.f₃.door.1 D.dw₁₃ ((h123.left (onSet D.O_z)).trans c_end)
      fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  -- 2. Run `menger_K1_three` on `D3 := D.swap13.swap23` (`K₁ = D.K₃, w₁ = D.w₃, w₂ = D.w₁, w₃ = D.w₂`)!
  let D3 := D.swap13.swap23
  rcases D3.menger_K1_three hn3 ⟨u₃, hu₃, u3w1⟩ with fl12 | fl1z | fl2z | ⟨M₃, q₃, sub3, q3K, nq3, mh3, _, exM3, noM3, outnw3⟩
  · -- Flow `(w₁, w₂)` + `K₁ (w₁)` + `K₂ (w₂)` = `r (2)`!
    have fl12' : Can G (onSet D.K₃ ⊞ D.P₃) (single D.w₁ 1 ⊞ single D.w₂ 1) := fl12
    exact D.win_two_doors D.f₁.door.1 D.f₂.door.1 D.dw₁₂
      (((fl12'.add (D.full_one_door D.f₁)).add (D.full_one_door D.f₂)).less fun v => by
        by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dw₁₂]
        by_cases e2 : v = D.w₂; · subst v; simp [addBoard, single, e1]
        simp [addBoard, single, e1, e2])
      fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  · -- Flow `(w₁, z)` + `K₁ → (w₁, z)` = `w₁ (2) + z (2)`, `+ K₂ (rec. z(2))` = `r (2)`!
    have fl1z' : Can G (onSet D.K₃ ⊞ D.P₃) (single D.w₁ 1 ⊞ single D.z 1) := fl1z
    have w1 : Can G (onSet D.K₃ ⊞ D.P₃ ⊞ (onSet D.K₁ ⊞ D.P₁)) (single D.w₁ 2 ⊞ single D.z 2) :=
      (fl1z'.add fork1).less fun v => by
        by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dz₁.symm]
        by_cases ez : v = D.z; · subst v; simp [addBoard, single, e1]
        simp [addBoard, single, e1, ez]
    have w2 : Can G (single D.w₁ 2 ⊞ single D.z 2 ⊞ (onSet D.K₂ ⊞ D.P₂)) (single r 2) :=
      (((Can.move D.f₁.door.1).add (D.swap12.win_with_z2_into_K₁ ⟨u₂, (D.swap12.R₁'_sub hu₂).1, u2z⟩)).more
        fun v => by
          change single D.w₁ 2 v + (onSet D.K₂ v + D.P₂ v + single D.z 2 v) ≤
            single D.w₁ 2 v + single D.z 2 v + (onSet D.K₂ v + D.P₂ v); omega).less fun v => by
          by_cases e : v = r <;> simp [addBoard, single, e]
    exact delivers_mono (G := G) (fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega)
      (Can.deliver.1 ((w1.left (onSet D.K₂ ⊞ D.P₂)).trans w2))
  · -- Flow `(w₂, z)` + `K₂ → (w₂, z)` = `w₂ (2) + z (2)`, `+ K₁ (rec. z(2))` = `r (2)`!
    have fl2z' : Can G (onSet D.K₃ ⊞ D.P₃) (single D.w₂ 1 ⊞ single D.z 1) := fl2z
    have w1 : Can G (onSet D.K₃ ⊞ D.P₃ ⊞ (onSet D.K₂ ⊞ D.P₂)) (single D.w₂ 2 ⊞ single D.z 2) :=
      (fl2z'.add fork2).less fun v => by
        by_cases e2 : v = D.w₂; · subst v; simp [addBoard, single, D.dz₂.symm]
        by_cases ez : v = D.z; · subst v; simp [addBoard, single, e2]
        simp [addBoard, single, e2, ez]
    have w2 : Can G (single D.w₂ 2 ⊞ single D.z 2 ⊞ (onSet D.K₁ ⊞ D.P₁)) (single r 2) :=
      (((Can.move D.f₂.door.1).add (D.win_with_z2_into_K₁ ⟨u₁, (D.R₁'_sub hu₁).1, u1z⟩)).more
        fun v => by simp only [addBoard]; omega).less fun v => by
          by_cases e : v = r <;> simp [addBoard, single, e]
    exact delivers_mono (G := G) (fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega)
      (Can.deliver.1 ((w1.left (onSet D.K₁ ⊞ D.P₁)).trans w2))
  · -- 3. Clear `K₂ ≁ w₃`!
    by_cases h23 : ∃ x, D.K₂ x ∧ G.adj x D.w₃
    · obtain ⟨x, hxK, xw3⟩ := h23
      have xh2 : x ≠ D.h₂ := fun e => D.h₂_nw₃ (e ▸ xw3)
      have xR2 : ¬ D.swap12.R₁' x := fun h => hR2_nw3 x h xw3
      have nw3_2 : ¬ D.K₂ D.w₃ := fun h => (D.O_ne_zeros h.last).2.2.2.1 rfl
      have fk2_b : Can G (onSet D.K₂ ⊞ D.P₂) (single D.z 1 ⊞ single D.w₃ 1) :=
        D.swap12.behind_fork hu₂ u2z nz_2 ⟨hxK, xh2, xR2⟩ xw3 nw3_2
      exact D.win_two_doors D.f₁.door.1 D.f₃.door.1 D.dw₁₃
        (((fk2_b.add fork3).add (D.full_one_door D.f₁)).less fun v => by
          by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dw₁₃, D.dz₁.symm] <;> omega
          by_cases e3 : v = D.w₃; · subst v; simp [addBoard, single, e1, D.dz₃.symm] <;> omega
          simp [addBoard, single, e1, e3])
        fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
    have k2nw3 : ∀ x, D.K₂ x → ¬ G.adj x D.w₃ := fun x hx xw => h23 ⟨x, hx, xw⟩
    -- 4. `nuclear_cut_or_z2` directly on `G` gives `K₂ ⊞ P₂ → z (2)`!
    have ⟨d12, d13, d23⟩ := D.disj_111 nj12 nj13 nj23
    have qne := D.O_ne_zeros q3K.last
    have hK2z2 : Delivers G (onSet D.K₂ ⊞ D.P₂) D.z 2 :=
      nuclear_cut_or_z2 D.up (w₁ := D.w₁) (w₂ := D.w₂) (w₃ := D.w₃) (z := D.z) (q := q₃) (a := D.h₃)
        (M := M₃) (K := D.K₂) (P := D.P₂)
        D.w_ne_r.1 D.w_ne_r.2.1 D.w_ne_r.2.2 D.zr qne.1
        D.dw₁₂ D.dw₁₃ D.dz₁ qne.2.1 D.dw₂₃ D.dz₂ qne.2.2.1 D.dz₃ qne.2.2.2.1 qne.2.2.2.2
        (fun v mv => let ne := D.O_ne_zeros (sub3 v mv).last; ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => nq3 (e ▸ mv)⟩)
        (fun v kv => let ne := D.O_ne_zeros kv.last; ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => d23 q₃ (e ▸ kv) q3K, fun m => d23 v kv (sub3 v m)⟩)
        mh3
        (fun u v mu uv => by
          rcases D.swap13.ex_K₁ (sub3 u mu) uv with kv | rfl | rfl | rfl | rfl | rfl
          · by_cases mv : M₃ v; · exact .inl mv
            · exact .inr (.inl (exM3 u v mu uv kv mv))
          · exact absurd uv (noM3 u mu).1
          · exact .inr (.inr rfl)
          · exact absurd uv (noM3 u mu).2.2.1
          · exact absurd uv (noM3 u mu).2.1
          · exact absurd uv (noM3 u mu).2.2.2)
        (fun u v ku uv => by
          rcases D.swap12.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
          · exact .inl kv
          · exact absurd uv (D.swap12.K₁_no_r hn2 u ku)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inl rfl)
          · exact absurd uv (k2nw3 u ku)
          · exact .inr (.inr (.inr rfl)))
        (fun v hv => D.sP₂_K₂ v hv) D.f₂.four D.f₂.even
        (D.swap12.K₁_no_door2 hn2 D.f₁.door.1) (D.swap12.K₁_no_door2 hn2 D.f₂.door.1)
    -- 5. Clear `K₁ ≁ w₃` via `z2_into_lobe_fork_behind`!
    by_cases h13 : ∃ x, D.K₁ x ∧ G.adj x D.w₃
    · obtain ⟨x, hxK, xw3⟩ := h13
      have xh1 : x ≠ D.h₁ := fun e => D.h₁_nw₃ (e ▸ xw3)
      have xR1 : ¬ D.R₁' x := fun h => hR1_nw3 x h xw3
      have nw3_1 : ¬ D.K₁ D.w₃ := fun h => (D.O_ne_zeros h.last).2.2.2.1 rfl
      have c12 : Can G (onSet D.K₁ ⊞ D.P₁ ⊞ (onSet D.K₂ ⊞ D.P₂)) (single D.w₁ 1 ⊞ single D.w₃ 1) :=
        (((Can.deliver.2 hK2z2).left (onSet D.K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
          ((D.z2_into_lobe_fork_behind hu₁ u1z ⟨hxK, xh1, xR1⟩ xw3 nw3_1).more fun v => by simp only [addBoard]; omega)
      exact D.win_two_doors D.f₁.door.1 D.f₃.door.1 D.dw₁₃
        ((c12.add fork3).less fun v => by
          by_cases e1 : v = D.w₁; · subst v; simp [addBoard, single, D.dw₁₃] <;> omega
          by_cases e3 : v = D.w₃; · subst v; simp [addBoard, single, e1] <;> omega
          simp [addBoard, single, e1, e3])
        fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
    have k1nw3 : ∀ x, D.K₁ x → ¬ G.adj x D.w₃ := fun x hx xw => h13 ⟨x, hx, xw⟩
    -- 6. Close via `D.sub_cut_and_z_comp` (`M = M₃, q = q₃, w₃ = D.w₃, K = D.K₂, P = D.P₂`).
    exfalso
    exact D.sub_cut_and_z_comp (M := M₃) (K := D.K₂) (P := D.P₂) (q := q₃) (a := D.h₃)
      (fun v mv => .inl (.inr (.inr (sub3 v mv))))
      (fun v kv => .inl (.inr (.inl kv)))
      (.inl (.inr (.inr q3K)))
      (fun v mv => let ne := D.O_ne_zeros (sub3 v mv).last; ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => nq3 (e ▸ mv)⟩)
      (fun v kv => let ne := D.O_ne_zeros kv.last; ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => d23 q₃ (e ▸ kv) q3K, fun m => d23 v kv (sub3 v m)⟩)
      ⟨qne.1, qne.2.1, qne.2.2.1, qne.2.2.2.1, qne.2.2.2.2⟩ mh3
      (fun u v mu uv => by
        rcases D.swap13.ex_K₁ (sub3 u mu) uv with kv | rfl | rfl | rfl | rfl | rfl
        · by_cases mv : M₃ v; · exact .inl mv
          · exact .inr (.inl (exM3 u v mu uv kv mv))
        · exact absurd uv (noM3 u mu).1
        · exact .inr (.inr rfl)
        · exact absurd uv (noM3 u mu).2.2.1
        · exact absurd uv (noM3 u mu).2.1
        · exact absurd uv (noM3 u mu).2.2.2)
      (fun u v ku uv => by
        rcases D.swap12.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
        · exact .inl kv
        · exact absurd uv (D.swap12.K₁_no_r hn2 u ku)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inl rfl)
        · exact absurd uv (k2nw3 u ku)
        · exact .inr (.inr (.inr rfl)))
      (fun u su nmu nk2u ur uw1 uw2 uw3 => by
        rcases su with (k1 | k2 | k3) | oz | e | d | rfl
        · exact D.K₁_no_r hn1 u k1
        · exact absurd k2 nk2u
        · exact D.swap13.K₁_no_r hn3 u k3
        · exact fun adjr => hzr (.inr ⟨u, oz, adjr⟩)
        · exact absurd e ur
        · rcases d with e | e | e; exact absurd e uw1; exact absurd e uw2; exact absurd e uw3
        · exact fun adjr => hzr (.inl adjr))
      (fun u su nmu nk2u ur uw1 uw2 uw3 => by
        rcases su with (k1 | k2 | k3) | oz | e | d | rfl
        · exact k1nw3 u k1
        · exact absurd k2 nk2u
        · exact outnw3 u k3 nmu
        · exact fun adj3 => hzw3 (.inr ⟨u, oz, adj3⟩)
        · exact absurd e ur
        · rcases d with e | e | e; exact absurd e uw1; exact absurd e uw2; exact absurd e uw3
        · exact fun adj3 => hzw3 (.inl adj3))
      (fun v hv => D.sP₂_K₂ v hv) D.f₂.four D.f₂.even
      (D.swap12.K₁_no_door2 hn2 D.f₁.door.1) (D.swap12.K₁_no_door2 hn2 D.f₂.door.1)

theorem case_111_zero_forks (nj12 : ¬ D.K₁ D.h₂) (nj13 : ¬ D.K₁ D.h₃) (nj23 : ¬ D.K₂ D.h₃)
    (hn1 : ¬ Can G (onSet D.K₁ ⊞ D.P₁) (single r 1))
    (hn2 : ¬ Can G (onSet D.K₂ ⊞ D.P₂) (single r 1))
    (hn3 : ¬ Can G (onSet D.K₃ ⊞ D.P₃) (single r 1))
    (hR1z : ∃ u, D.R₁' u ∧ G.adj u D.z) (hR1_nw2 : ∀ u, D.R₁' u → ¬ G.adj u D.w₂) (hR1_nw3 : ∀ u, D.R₁' u → ¬ G.adj u D.w₃)
    (hR2z : ∃ u, D.swap12.R₁' u ∧ G.adj u D.z) (hR2_nw1 : ∀ u, D.swap12.R₁' u → ¬ G.adj u D.w₁) (hR2_nw3 : ∀ u, D.swap12.R₁' u → ¬ G.adj u D.w₃)
    (hR3z : ∃ u, D.swap13.R₁' u ∧ G.adj u D.z) (hR3_nw1 : ∀ u, D.swap13.R₁' u → ¬ G.adj u D.w₁) (hR3_nw2 : ∀ u, D.swap13.R₁' u → ¬ G.adj u D.w₂) :
    Delivers G C r 2 := by
  have hcov := D.cov_111 nj12 nj13 nj23
  have ⟨d12, d13, d23⟩ := D.disj_111 nj12 nj13 nj23
  -- 1. Clear ALL `Kᵢ ~ wⱼ` (`i ≠ j`) via one symmetric helper!
  have win_cross : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      (∃ u, D'.R₁' u ∧ G.adj u D'.z) → (∀ u, D'.R₁' u → ¬ G.adj u D'.w₂) →
      (∃ u, D'.swap12.R₁' u ∧ G.adj u D'.z) → (∃ u, D'.swap13.R₁' u ∧ G.adj u D'.z) →
      (∃ x, D'.K₁ x ∧ G.adj x D'.w₂) → Delivers G C r 2 := by
    intro D' n12 n13 n23 ⟨r1, hr1, r1z⟩ nr1w2 ⟨r2, hr2, r2z⟩ ⟨r3, hr3, r3z⟩ ⟨x, hxK, xw2⟩
    have xh1 : x ≠ D'.h₁ := fun e => D'.h₁_nw₂ (e ▸ xw2)
    have xR1 : ¬ D'.R₁' x := fun h => nr1w2 x h xw2
    have nz1 : ¬ D'.K₁ D'.z := fun h => (D'.O_ne_zeros h.last).2.2.2.2 rfl
    have nz2 : ¬ D'.K₂ D'.z := fun h => (D'.O_ne_zeros h.last).2.2.2.2 rfl
    have nw21 : ¬ D'.K₁ D'.w₂ := fun h => (D'.O_ne_zeros h.last).2.2.1 rfl
    have fk1 : Can G (onSet D'.K₁ ⊞ D'.P₁) (single D'.z 1 ⊞ single D'.w₂ 1) :=
      D'.behind_fork hr1 r1z nz1 ⟨hxK, xh1, xR1⟩ xw2 nw21
    have fk2 : Can G (onSet D'.K₂ ⊞ D'.P₂) (single D'.w₂ 1 ⊞ single D'.z 1) :=
      D'.swap12.lobe_fork_K hr2 r2z nz2
    have w1 : Can G (onSet D'.K₁ ⊞ D'.P₁ ⊞ (onSet D'.K₂ ⊞ D'.P₂)) (single D'.w₂ 2 ⊞ single D'.z 2) :=
      (fk1.add fk2).less fun v => by
        by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, D'.dz₂.symm] <;> omega
        by_cases ez : v = D'.z; · subst v; simp [addBoard, single, e2] <;> omega
        simp [addBoard, single, e2, ez]
    have w2 : Can G (single D'.w₂ 2 ⊞ single D'.z 2 ⊞ (onSet D'.K₃ ⊞ D'.P₃)) (single r 2) :=
      (((Can.move D'.f₂.door.1).add (D'.swap13.win_with_z2_into_K₁ ⟨r3, (D'.swap13.R₁'_sub hr3).1, r3z⟩)).more
        fun v => by
          change single D'.w₂ 2 v + (onSet D'.K₃ v + D'.P₃ v + single D'.z 2 v) ≤
            single D'.w₂ 2 v + single D'.z 2 v + (onSet D'.K₃ v + D'.P₃ v); omega).less fun v => by
          by_cases e : v = r <;> simp [addBoard, single, e]
    exact delivers_mono (G := G) (fun v => by have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega)
      (Can.deliver.1 ((w1.left (onSet D'.K₃ ⊞ D'.P₃)).trans w2))
  by_cases c12 : ∃ x, D.K₁ x ∧ G.adj x D.w₂
  · exact win_cross D nj12 nj13 nj23 hR1z hR1_nw2 hR2z hR3z c12
  by_cases c13 : ∃ x, D.K₁ x ∧ G.adj x D.w₃
  · exact win_cross D.swap23 nj13 nj12 (fun h => nj23 h.symm) hR1z hR1_nw3 hR3z hR2z c13
  by_cases c21 : ∃ x, D.K₂ x ∧ G.adj x D.w₁
  · exact win_cross D.swap12 (fun h => nj12 h.symm) nj23 nj13 hR2z hR2_nw1 hR1z hR3z c21
  by_cases c23 : ∃ x, D.K₂ x ∧ G.adj x D.w₃
  · exact win_cross D.swap12.swap23 nj23 (fun h => nj12 h.symm) (fun h => nj13 h.symm) hR2z hR2_nw3 hR3z hR1z c23
  by_cases c31 : ∃ x, D.K₃ x ∧ G.adj x D.w₁
  · exact win_cross D.swap13.swap23 (fun h => nj13 h.symm) (fun h => nj23 h.symm) nj12 hR3z hR3_nw1 hR1z hR2z c31
  by_cases c32 : ∃ x, D.K₃ x ∧ G.adj x D.w₂
  · exact win_cross D.swap13 (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm) hR3z hR3_nw2 hR2z hR1z c32
  have k1nw2 : ∀ x, D.K₁ x → ¬ G.adj x D.w₂ := fun x hx xw => c12 ⟨x, hx, xw⟩
  have k1nw3 : ∀ x, D.K₁ x → ¬ G.adj x D.w₃ := fun x hx xw => c13 ⟨x, hx, xw⟩
  have k2nw1 : ∀ x, D.K₂ x → ¬ G.adj x D.w₁ := fun x hx xw => c21 ⟨x, hx, xw⟩
  have k2nw3 : ∀ x, D.K₂ x → ¬ G.adj x D.w₃ := fun x hx xw => c23 ⟨x, hx, xw⟩
  have k3nw1 : ∀ x, D.K₃ x → ¬ G.adj x D.w₁ := fun x hx xw => c31 ⟨x, hx, xw⟩
  have k3nw2 : ∀ x, D.K₃ x → ¬ G.adj x D.w₂ := fun x hx xw => c32 ⟨x, hx, xw⟩
  -- 2. All three `Kᵢ ⊞ Pᵢ → z (2)` via `L1`!
  have hK1z2 : Delivers G (onSet D.K₁ ⊞ D.P₁) D.z 2 := D.K₁_to_z2 hn1 fun u v ku uv => by
    rcases D.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
    · exact .inl kv
    · exact absurd uv (D.K₁_no_r hn1 u ku)
    · exact .inr (.inl rfl)
    · exact absurd uv (k1nw2 u ku)
    · exact absurd uv (k1nw3 u ku)
    · exact .inr (.inr rfl)
  have hK2z2 : Delivers G (onSet D.K₂ ⊞ D.P₂) D.z 2 := D.swap12.K₁_to_z2 hn2 fun u v ku uv => by
    rcases D.swap12.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
    · exact .inl kv
    · exact absurd uv (D.swap12.K₁_no_r hn2 u ku)
    · exact .inr (.inl rfl)
    · exact absurd uv (k2nw1 u ku)
    · exact absurd uv (k2nw3 u ku)
    · exact .inr (.inr rfl)
  have hK3z2 : Delivers G (onSet D.K₃ ⊞ D.P₃) D.z 2 := D.swap13.K₁_to_z2 hn3 fun u v ku uv => by
    rcases D.swap13.ex_K₁ ku uv with kv | rfl | rfl | rfl | rfl | rfl
    · exact .inl kv
    · exact absurd uv (D.swap13.K₁_no_r hn3 u ku)
    · exact .inr (.inl rfl)
    · exact absurd uv (k3nw2 u ku)
    · exact absurd uv (k3nw1 u ku)
    · exact .inr (.inr rfl)
  -- 3. Clear `Z_reaches r`!
  obtain ⟨u₁, hu₁, u1z⟩ := hR1z; obtain ⟨u₂, hu₂, u2z⟩ := hR2z; obtain ⟨u₃, hu₃, u3z⟩ := hR3z
  by_cases hzr : D.Z_reaches r
  · have nOz_r : ¬ D.O_z r := fun h => (D.O_ne_zeros h.1.1).1 rfl
    have w1 : Can G (onSet D.K₁ ⊞ D.P₁ ⊞ onSet D.O_z) (single r 1) :=
      (((Can.deliver.2 hK1z2).left (onSet D.O_z)).more fun v => by simp only [addBoard]; omega).trans
        ((D.Z_reaches_send hzr D.zr.symm nOz_r).more fun v => by simp only [addBoard]; omega)
    have w2 : Can G (onSet D.K₂ ⊞ D.P₂ ⊞ (onSet D.K₃ ⊞ D.P₃)) (single r 1) :=
      (((Can.deliver.2 hK2z2).left (onSet D.K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
        ((D.swap13.win_with_z2_into_K₁ ⟨u₃, (D.swap13.R₁'_sub hu₃).1, u3z⟩).more fun v => by
          change onSet D.K₃ v + D.P₃ v + single D.z 2 v ≤ single D.z 2 v + (onSet D.K₃ v + D.P₃ v); omega)
    exact D.deliver_of_can w1 w2 fun v => by
      have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
  -- 4. Helper: if any `i` has `¬ Z_reaches wᵢ ∧ Bᵢf ≁ wᵢ`, Reduction 3 (`z_three_comps_contradiction` on `D.subGraph`) gives `False`.
  have kill_no_reach1 : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      ¬ Can G (onSet D'.K₁ ⊞ D'.P₁) (single r 1) → ¬ Can G (onSet D'.K₂ ⊞ D'.P₂) (single r 1) →
      ¬ Can G (onSet D'.K₃ ⊞ D'.P₃) (single r 1) →
      (∀ x, D'.K₁ x → ¬ G.adj x D'.w₂ ∧ ¬ G.adj x D'.w₃) →
      (∀ x, D'.K₂ x → ¬ G.adj x D'.w₁ ∧ ¬ G.adj x D'.w₃) →
      (∀ x, D'.K₃ x → ¬ G.adj x D'.w₁ ∧ ¬ G.adj x D'.w₂) →
      ¬ D'.Z_reaches r → ¬ D'.Z_reaches D'.w₁ → (∀ u, D'.B₁f u → ¬ G.adj u D'.w₁) → False := by
    intro D' n12 n13 n23 n1 n2 n3 k1n k2n k3n nzr nzw1 nb1fw1
    have ⟨d12', d13', d23'⟩ := D'.disj_111 n12 n13 n23
    obtain ⟨a₃, pa₃, _⟩ := LeafFiveProof.full_some_pair D'.f₃
    have ha3_R3 : D'.swap13.R₁' a₃ := D'.swap13.R₁'_supp (show 1 ≤ D'.P₃ a₃ by omega)
    have neS : ∀ {x y : V} {hx : D'.S x} {hy : D'.S y}, x ≠ y → (⟨x, hx⟩ : {v // D'.S v}) ≠ ⟨y, hy⟩ :=
      fun h e => h (congrArg Subtype.val e)
    have h1ne := D'.O_ne_zeros D'.O_h₁; have h3ne := D'.O_ne_zeros D'.O_h₃
    let OutO : {v // D'.S v} → Prop := fun x => D'.K₂ x.1 ∨ D'.swap13.B₁ x.1 ∨ D'.O_z x.1
    refine z_three_comps_contradiction (G := D'.subGraph) (r := ⟨r, D'.S_r⟩) D'.subGraph_upN
      (w₁ := ⟨D'.w₁, D'.S_w1⟩) (w₂ := ⟨D'.w₂, D'.S_w2⟩) (w₃ := ⟨D'.w₃, D'.S_w3⟩)
      (z := ⟨D'.z, D'.S_z⟩) (h₁ := ⟨D'.h₁, .inl (.inl D'.K₁_h₁)⟩) (h₃ := ⟨D'.h₃, .inl (.inr (.inr D'.K₃_h₃))⟩)
      (a₃ := ⟨a₃, .inl (.inr (.inr (D'.sP₃_K₃ a₃ (by omega))))⟩)
      (R₁ := fun x => D'.R₁' x.1) (B₁n := fun x => D'.B₁n x.1) (B₁f := fun x => D'.B₁f x.1)
      (R₃ := fun x => D'.swap13.R₁' x.1) (OutO := OutO) (P₁ := fun x => D'.P₁ x.1)
      (neS D'.w_ne_r.1) (neS D'.w_ne_r.2.1) (neS D'.w_ne_r.2.2) (neS D'.zr) (neS h3ne.1) (neS h1ne.1)
      (neS D'.dw₁₂) (neS D'.dw₁₃) (neS D'.dz₁) (neS h3ne.2.1) (neS h1ne.2.1)
      (neS D'.dw₂₃) (neS D'.dz₂) (neS h3ne.2.2.1) (neS h1ne.2.2.1)
      (neS D'.dz₃) (neS h3ne.2.2.2.1) (neS h1ne.2.2.2.1)
      (neS h3ne.2.2.2.2) (neS h1ne.2.2.2.2) (neS D'.dh₁₃)
      (fun x nr nw1 nw2 nw3 nz nh1 nh3 => by
        rcases D'.sub_eq_K_or_Oz nr nw1 nw2 nw3 nz with (k1 | k2 | k3) | oz
        · have xh1 : x.1 ≠ D'.h₁ := fun e => nh1 (Subtype.ext e)
          by_cases r1 : D'.R₁' x.1; · exact .inl r1
          by_cases bf : D'.B₁f x.1; · exact .inr (.inr (.inl bf))
          exact .inr (.inl ⟨⟨k1, xh1, r1⟩, bf⟩)
        · exact .inr (.inr (.inr (.inr (.inl k2))))
        · have xh3 : x.1 ≠ D'.h₃ := fun e => nh3 (Subtype.ext e)
          by_cases r3 : D'.swap13.R₁' x.1; · exact .inr (.inr (.inr (.inl r3)))
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨k3, xh3, r3⟩)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr oz))))))
      (fun ⟨xv, xS⟩ => by
        have mkne : ∀ {v : V} {hv : D'.S v}, D'.O v → (⟨v, hv⟩ : {w // D'.S w}) ≠ ⟨r, D'.S_r⟩ ∧
            (⟨v, hv⟩ : {w // D'.S w}) ≠ ⟨D'.w₁, D'.S_w1⟩ ∧ (⟨v, hv⟩ : {w // D'.S w}) ≠ ⟨D'.w₂, D'.S_w2⟩ ∧
            (⟨v, hv⟩ : {w // D'.S w}) ≠ ⟨D'.w₃, D'.S_w3⟩ ∧ (⟨v, hv⟩ : {w // D'.S w}) ≠ ⟨D'.z, D'.S_z⟩ :=
          fun ho => let ne := D'.O_ne_zeros ho; ⟨neS ne.1, neS ne.2.1, neS ne.2.2.1, neS ne.2.2.2.1, neS ne.2.2.2.2⟩
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have k1 := (D'.R₁'_sub h).1; have ne := mkne (hv := xS) k1.last
          exact ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, neS (D'.R₁'_sub h).2, fun e => by cases e; exact d13' D'.h₃ k1 D'.K₃_h₃,
            fun b => b.1.2.2 h, fun b => b.1.2.2 h, fun r3 => d13' xv k1 (D'.swap13.R₁'_sub r3).1,
            fun o => o.elim (d12' xv k1) (fun o => o.elim (fun b => d13' xv k1 b.1) (fun oz => oz.1.2 (.inl k1)))⟩
        · have k1 := h.1.1; have ne := mkne (hv := xS) k1.last
          exact ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, neS h.1.2.1, fun e => by cases e; exact d13' D'.h₃ k1 D'.K₃_h₃,
            h.2, fun r3 => d13' xv k1 (D'.swap13.R₁'_sub r3).1,
            fun o => o.elim (d12' xv k1) (fun o => o.elim (fun b => d13' xv k1 b.1) (fun oz => oz.1.2 (.inl k1)))⟩
        · have k1 := h.1.1; have ne := mkne (hv := xS) k1.last
          exact ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, neS h.1.2.1, fun e => by cases e; exact d13' D'.h₃ k1 D'.K₃_h₃,
            fun r3 => d13' xv k1 (D'.swap13.R₁'_sub r3).1,
            fun o => o.elim (d12' xv k1) (fun o => o.elim (fun b => d13' xv k1 b.1) (fun oz => oz.1.2 (.inl k1)))⟩
        · have k3 := (D'.swap13.R₁'_sub h).1; have ne := mkne (hv := xS) k3.last
          exact ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact d13' D'.h₁ D'.K₁_h₁ k3,
            neS (D'.swap13.R₁'_sub h).2, fun o => o.elim (fun k2 => d23' xv k2 k3) (fun o => o.elim (fun b => b.2.2 h) (fun oz => oz.1.2 (.inr (.inr k3))))⟩
        · rcases h with k2 | b3 | oz
          · have ne := mkne (hv := xS) k2.last
            exact ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact d12' D'.h₁ D'.K₁_h₁ k2, fun e => by cases e; exact d23' D'.h₃ k2 D'.K₃_h₃⟩
          · have ne := mkne (hv := xS) b3.1.last
            exact ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact d13' D'.h₁ D'.K₁_h₁ b3.1, neS b3.2.1⟩
          · have ne := mkne (hv := xS) oz.1.1
            exact ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact oz.1.2 (.inl D'.K₁_h₁), fun e => by cases e; exact oz.1.2 (.inr (.inr D'.K₃_h₃))⟩)
      ha3_R3 (fun x hx => D'.R₁'_supp hx)
      ((D'.subGraph_mass fun v nv => Classical.byContradiction fun h => nv (.inl (.inl (D'.sP₁_K₁ v (by omega))))).trans D'.f₁.four)
      (fun x => D'.f₁.even x.1)
      (fun u v hu uv => by
        change G.adj u.1 v.1 at uv
        rcases D'.ex_K₁ (D'.R₁'_sub hu).1 uv with kv | e | e | e | e | e
        · by_cases vh : v.1 = D'.h₁; · exact .inr (.inl (Subtype.ext vh))
          · exact .inl (D'.R₁'_closed hu uv ⟨kv, vh⟩)
        · rw [e] at uv; exact absurd uv (D'.K₁_no_r n1 u.1 (D'.R₁'_sub hu).1)
        · rw [e] at uv; exact absurd uv (D'.lobe_no_r_w1 n1 u.1 hu).2
        · rw [e] at uv; exact absurd uv (k1n u.1 (D'.R₁'_sub hu).1).1
        · rw [e] at uv; exact absurd uv (k1n u.1 (D'.R₁'_sub hu).1).2
        · exact .inr (.inr (Subtype.ext e)))
      (fun u v hu uv => by
        change G.adj u.1 v.1 at uv
        rcases D'.ex_K₁ hu.1.1 uv with kv | e | e | e | e | e
        · by_cases vh : v.1 = D'.h₁; · exact .inr (.inl (Subtype.ext vh))
          · have bv : D'.B₁ v.1 := D'.B₁_closed hu.1 uv ⟨kv, vh⟩
            have nbf : ¬ D'.B₁f v.1 := fun bf => hu.2 ⟨hu.1, bf.2.tail (G.symm uv) (.inr hu.1)⟩
            exact .inl ⟨bv, nbf⟩
        · rw [e] at uv; exact absurd uv (D'.K₁_no_r n1 u.1 hu.1.1)
        · exact .inr (.inr (Subtype.ext e))
        · rw [e] at uv; exact absurd uv (k1n u.1 hu.1.1).1
        · rw [e] at uv; exact absurd uv (k1n u.1 hu.1.1).2
        · rw [e] at uv; exact absurd ⟨hu.1, (Join.refl (.inl rfl)).tail (G.symm uv) (.inr hu.1)⟩ hu.2)
      (fun u v hu uv => by
        change G.adj u.1 v.1 at uv
        rcases D'.ex_K₁ hu.1.1 uv with kv | e | e | e | e | e
        · by_cases vh : v.1 = D'.h₁; · exact .inr (.inl (Subtype.ext vh))
          · have bv : D'.B₁ v.1 := D'.B₁_closed hu.1 uv ⟨kv, vh⟩
            exact .inl ⟨bv, hu.2.tail uv (.inr bv)⟩
        · rw [e] at uv; exact absurd uv (D'.K₁_no_r n1 u.1 hu.1.1)
        · rw [e] at uv; exact absurd uv (nb1fw1 u.1 hu)
        · rw [e] at uv; exact absurd uv (k1n u.1 hu.1.1).1
        · rw [e] at uv; exact absurd uv (k1n u.1 hu.1.1).2
        · exact .inr (.inr (Subtype.ext e)))
      (fun v uv => by
        change G.adj D'.h₁ v.1 at uv
        rcases D'.ex_K₁ D'.K₁_h₁ uv with kv | e | e | e | e | e
        · have vh : v.1 ≠ D'.h₁ := fun e' => by rw [e'] at uv; exact G.irrefl _ uv
          by_cases r1 : D'.R₁' v.1; · exact .inl r1
          by_cases bf : D'.B₁f v.1; · exact .inr (.inr (.inl bf))
          exact .inr (.inl ⟨⟨kv, vh, r1⟩, bf⟩)
        · rw [e] at uv; exact absurd uv D'.h₁_nr
        · exact .inr (.inr (.inr (.inl (Subtype.ext e))))
        · rw [e] at uv; exact absurd uv D'.h₁_nw₂
        · rw [e] at uv; exact absurd uv D'.h₁_nw₃
        · exact .inr (.inr (.inr (.inr (Subtype.ext e)))))
      (fun u v hu uv => by
        change G.adj u.1 v.1 at uv
        rcases D'.swap13.ex_K₁ (D'.swap13.R₁'_sub hu).1 uv with kv | e | e | e | e | e
        · by_cases vh : v.1 = D'.h₃; · exact .inr (.inl (Subtype.ext vh))
          · exact .inl (D'.swap13.R₁'_closed hu uv ⟨kv, vh⟩)
        · rw [e] at uv; exact absurd uv (D'.swap13.K₁_no_r n3 u.1 (D'.swap13.R₁'_sub hu).1)
        · rw [e] at uv; exact absurd uv (D'.swap13.lobe_no_r_w1 n3 u.1 hu).2
        · rw [e] at uv; exact absurd uv (k3n u.1 (D'.swap13.R₁'_sub hu).1).2
        · rw [e] at uv; exact absurd uv (k3n u.1 (D'.swap13.R₁'_sub hu).1).1
        · exact .inr (.inr (Subtype.ext e)))
      (fun v uv => by
        change G.adj D'.h₃ v.1 at uv
        rcases D'.swap13.ex_K₁ D'.K₃_h₃ uv with kv | e | e | e | e | e
        · have vh : v.1 ≠ D'.h₃ := fun e' => by rw [e'] at uv; exact G.irrefl _ uv
          by_cases r3 : D'.swap13.R₁' v.1; · exact .inl r3
          exact .inr (.inl (.inr (.inl ⟨kv, vh, r3⟩)))
        · rw [e] at uv; exact absurd uv D'.h₃_nr
        · exact .inr (.inr (.inl (Subtype.ext e)))
        · rw [e] at uv; exact absurd uv D'.h₃_nw₂
        · rw [e] at uv; exact absurd uv D'.h₃_nw₁
        · exact .inr (.inr (.inr (Subtype.ext e))))
      (fun u v hu uv => by
        change G.adj u.1 v.1 at uv
        rcases hu with k2 | b3 | oz
        · rcases D'.swap12.ex_K₁ k2 uv with kv | e | e | e | e | e
          · exact .inl (.inl kv)
          · rw [e] at uv; exact absurd uv (D'.swap12.K₁_no_r n2 u.1 k2)
          · exact .inr (.inr (.inr (.inl (Subtype.ext e))))
          · rw [e] at uv; exact absurd uv (k2n u.1 k2).1
          · rw [e] at uv; exact absurd uv (k2n u.1 k2).2
          · exact .inr (.inr (.inl (Subtype.ext e)))
        · rcases D'.swap13.ex_K₁ b3.1 uv with kv | e | e | e | e | e
          · by_cases vh : v.1 = D'.h₃; · exact .inr (.inl (Subtype.ext vh))
            · exact .inl (.inr (.inl (D'.swap13.B₁_closed b3 uv ⟨kv, vh⟩)))
          · rw [e] at uv; exact absurd uv (D'.swap13.K₁_no_r n3 u.1 b3.1)
          · exact .inr (.inr (.inr (.inr (Subtype.ext e))))
          · rw [e] at uv; exact absurd uv (k3n u.1 b3.1).2
          · rw [e] at uv; exact absurd uv (k3n u.1 b3.1).1
          · exact .inr (.inr (.inl (Subtype.ext e)))
        · rcases D'.ex_Oz oz uv with ozv | e | e | e | e | e
          · exact .inl (.inr (.inr ozv))
          · rw [e] at uv; exact absurd (.inr ⟨u.1, oz, uv⟩) nzr
          · rw [e] at uv; exact absurd (.inr ⟨u.1, oz, uv⟩) nzw1
          · exact .inr (.inr (.inr (.inl (Subtype.ext e))))
          · exact .inr (.inr (.inr (.inr (Subtype.ext e))))
          · exact .inr (.inr (.inl (Subtype.ext e))))
      (fun h => nzr (.inl h)) (fun h => nzw1 (.inl h))
  -- Check if ANY `i ∈ {1, 2, 3}` misses both `Z_reaches wᵢ` and `Bᵢf ~ wᵢ`!
  by_cases r1_hit : D.Z_reaches D.w₁ ∨ ∃ u, D.B₁f u ∧ G.adj u D.w₁
  · by_cases r2_hit : D.Z_reaches D.w₂ ∨ ∃ u, D.swap12.B₁f u ∧ G.adj u D.w₂
    · by_cases r3_hit : D.Z_reaches D.w₃ ∨ ∃ u, D.swap13.B₁f u ∧ G.adj u D.w₃
      · -- 5. Helper: if `B₁f ~ w₁` (and `r2_hit`), win in 3 lines!
        have win_bf1 : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
            (∃ u, D'.R₁' u ∧ G.adj u D'.z) → (∃ u, D'.swap12.R₁' u ∧ G.adj u D'.z) →
            Delivers G (onSet D'.K₃ ⊞ D'.P₃) D'.z 2 →
            (∃ u, D'.B₁f u ∧ G.adj u D'.w₁) →
            (D'.Z_reaches D'.w₂ ∨ ∃ u, D'.swap12.B₁f u ∧ G.adj u D'.w₂) → Delivers G C r 2 := by
          intro D' n12 n13 n23 ⟨r1, hr1, r1z⟩ ⟨r2, hr2, r2z⟩ k3z2 ⟨b1, hb1, b1w1⟩ h2hit
          have nz1 : ¬ D'.K₁ D'.z := fun h => (D'.O_ne_zeros h.last).2.2.2.2 rfl
          have nz2 : ¬ D'.K₂ D'.z := fun h => (D'.O_ne_zeros h.last).2.2.2.2 rfl
          have nb1_w1 : ¬ D'.B₁f D'.w₁ := fun h => (D'.O_ne_zeros h.1.1.last).2.1 rfl
          have fk1 := D'.lobe_fork hr1 r1z nz1
          have fk2 : Can G (onSet (fun v => D'.swap12.R₁' v ∨ v = D'.h₂) ⊞ D'.P₂) (single D'.w₂ 1 ⊞ single D'.z 1) :=
            D'.swap12.lobe_fork hr2 r2z nz2
          have c_z4 : Can G (onSet (fun v => D'.R₁' v ∨ v = D'.h₁) ⊞ D'.P₁ ⊞
              (onSet (fun v => D'.swap12.R₁' v ∨ v = D'.h₂) ⊞ D'.P₂) ⊞ (onSet D'.K₃ ⊞ D'.P₃))
              (single D'.w₁ 1 ⊞ single D'.w₂ 1 ⊞ single D'.z 2 ⊞ single D'.z 2) :=
            ((fk1.add fk2).add (Can.deliver.2 k3z2)).less fun v => by
              by_cases e1 : v = D'.w₁; · subst v; simp [addBoard, single, D'.dw₁₂, D'.dz₁.symm] <;> omega
              by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, e1, D'.dz₂.symm] <;> omega
              by_cases ez : v = D'.z; · subst v; simp [addBoard, single, e1, e2] <;> omega
              simp [addBoard, single, e1, e2, ez]
          have c_b1 : Can G (onSet D'.B₁f ⊞ single D'.z 2) (single D'.w₁ 1) := D'.B₁f_send hb1 b1w1 nb1_w1
          have hcov' := D'.cov_111 n12 n13 n23
          have hon1 : ∀ v, onSet (fun x => D'.R₁' x ∨ x = D'.h₁) v + onSet D'.B₁f v ≤ onSet D'.K₁ v := fun v => by
            dsimp only [onSet]
            by_cases h : D'.R₁' v ∨ v = D'.h₁
            · have nb : ¬ D'.B₁f v := fun b => h.elim b.1.2.2 b.1.2.1
              rw [if_pos h, if_neg nb, if_pos (h.elim (fun x => (D'.R₁'_sub x).1) (fun e => e ▸ D'.K₁_h₁))]; omega
            · by_cases b : D'.B₁f v
              · rw [if_neg h, if_pos b, if_pos b.1.1]; omega
              · rw [if_neg h, if_neg b]; omega
          rcases h2hit with hz2 | ⟨b2, hb2, b2w2⟩
          · have nOz_w2 : ¬ D'.O_z D'.w₂ := fun h => (D'.O_ne_zeros h.1.1).2.2.1 rfl
            have c_w2 := D'.Z_reaches_send hz2 D'.dz₂.symm nOz_w2
            have c_end : Can G (single D'.w₁ 1 ⊞ single D'.w₂ 1 ⊞ single D'.z 2 ⊞ single D'.z 2 ⊞ (onSet D'.B₁f ⊞ onSet D'.O_z))
                (single D'.w₁ 2 ⊞ single D'.w₂ 2) :=
              ((Can.refl (G := G) (single D'.w₁ 1 ⊞ single D'.w₂ 1)).add (c_b1.add c_w2)).more
                (fun v => by simp only [addBoard]; omega)
              |>.less fun v => by
                by_cases e1 : v = D'.w₁; · subst v; simp [addBoard, single, D'.dw₁₂] <;> omega
                by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, e1] <;> omega
                simp [addBoard, single, e1, e2]
            exact D'.win_two_doors D'.f₁.door.1 D'.f₂.door.1 D'.dw₁₂
              ((c_z4.left (onSet D'.B₁f ⊞ onSet D'.O_z)).trans c_end)
              fun v => by
                have hc := D'.cover v; have ho := hcov' v; have h1 := hon1 v
                have h2 : onSet (fun x => D'.swap12.R₁' x ∨ x = D'.h₂) v ≤ onSet D'.K₂ v := by
                  dsimp only [onSet]
                  by_cases h : D'.swap12.R₁' v ∨ v = D'.h₂
                  · have hk : D'.K₂ v := h.elim (fun x => (D'.swap12.R₁'_sub x).1) (fun e => e ▸ D'.K₂_h₂)
                    rw [if_pos h, if_pos hk]; omega
                  · rw [if_neg h]; omega
                unfold FFFs.O at ho; simp only [addBoard]; omega
          · have nb2_w2 : ¬ D'.swap12.B₁f D'.w₂ := fun h => (D'.O_ne_zeros h.1.1.last).2.2.1 rfl
            have c_w2 : Can G (onSet D'.swap12.B₁f ⊞ single D'.z 2) (single D'.w₂ 1) := D'.swap12.B₁f_send hb2 b2w2 nb2_w2
            have c_end : Can G (single D'.w₁ 1 ⊞ single D'.w₂ 1 ⊞ single D'.z 2 ⊞ single D'.z 2 ⊞ (onSet D'.B₁f ⊞ onSet D'.swap12.B₁f))
                (single D'.w₁ 2 ⊞ single D'.w₂ 2) :=
              ((Can.refl (G := G) (single D'.w₁ 1 ⊞ single D'.w₂ 1)).add (c_b1.add c_w2)).more
                (fun v => by simp only [addBoard]; omega)
              |>.less fun v => by
                by_cases e1 : v = D'.w₁; · subst v; simp [addBoard, single, D'.dw₁₂] <;> omega
                by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, e1] <;> omega
                simp [addBoard, single, e1, e2]
            exact D'.win_two_doors D'.f₁.door.1 D'.f₂.door.1 D'.dw₁₂
              ((c_z4.left (onSet D'.B₁f ⊞ onSet D'.swap12.B₁f)).trans c_end)
              fun v => by
                have hc := D'.cover v; have ho := hcov' v; have h1 := hon1 v
                have h2 : onSet (fun x => D'.swap12.R₁' x ∨ x = D'.h₂) v + onSet D'.swap12.B₁f v ≤ onSet D'.K₂ v := by
                  dsimp only [onSet]
                  by_cases h : D'.swap12.R₁' v ∨ v = D'.h₂
                  · have nb : ¬ D'.swap12.B₁f v := fun b => h.elim b.1.2.2 b.1.2.1
                    have hk : D'.K₂ v := h.elim (fun x => (D'.swap12.R₁'_sub x).1) (fun e => e ▸ D'.K₂_h₂)
                    rw [if_pos h, if_neg nb, if_pos hk]; omega
                  · by_cases b : D'.swap12.B₁f v
                    · have hk : D'.K₂ v := b.1.1
                      rw [if_neg h, if_pos b, if_pos hk]; omega
                    · rw [if_neg h, if_neg b]; omega
                unfold FFFs.O at ho; simp only [addBoard]; omega
        by_cases bf1 : ∃ u, D.B₁f u ∧ G.adj u D.w₁
        · exact win_bf1 D nj12 nj13 nj23 ⟨u₁, hu₁, u1z⟩ ⟨u₂, hu₂, u2z⟩ hK3z2 bf1 r2_hit
        by_cases bf2 : ∃ u, D.swap12.B₁f u ∧ G.adj u D.w₂
        · exact win_bf1 D.swap12 (fun h => nj12 h.symm) nj23 nj13 ⟨u₂, hu₂, u2z⟩ ⟨u₁, hu₁, u1z⟩ hK3z2 bf2
            (r1_hit.elim (fun h => .inl (D.swap12.Z_reaches_swap12 (by exact h))) .inr)
        by_cases bf3 : ∃ u, D.swap13.B₁f u ∧ G.adj u D.w₃
        · exact win_bf1 D.swap13 (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
            ⟨u₃, hu₃, u3z⟩ ⟨u₂, hu₂, u2z⟩ hK1z2 bf3
            (r2_hit.elim (fun h => .inl (D.swap13.Z_reaches_swap13 (by exact h))) .inr)
        -- 6. ALL THREE `Bᵢf ≁ wᵢ`, so `O_z ∪ {z}` reaches ALL THREE `{w₁, w₂, w₃}`! Run `menger_Oz_doors`!
        have hz1 : D.Z_reaches D.w₁ := r1_hit.resolve_right bf1
        have hz2 : D.Z_reaches D.w₂ := r2_hit.resolve_right bf2
        have hz3 : D.Z_reaches D.w₃ := r3_hit.resolve_right bf3
        have win_Oz_pair : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
            (∃ u, D'.R₁' u ∧ G.adj u D'.z) → (∃ u, D'.swap12.R₁' u ∧ G.adj u D'.z) →
            Delivers G (onSet D'.K₃ ⊞ D'.P₃) D'.z 2 →
            Can G (onSet D'.O_z ⊞ single D'.z 4) (single D'.w₁ 1 ⊞ single D'.w₂ 1) → Delivers G C r 2 := by
          intro D' n12 n13 n23 ⟨r1, hr1, r1z⟩ ⟨r2, hr2, r2z⟩ k3z2 hfl
          have nz1 : ¬ D'.K₁ D'.z := fun h => (D'.O_ne_zeros h.last).2.2.2.2 rfl
          have nz2 : ¬ D'.K₂ D'.z := fun h => (D'.O_ne_zeros h.last).2.2.2.2 rfl
          have fk1 : Can G (onSet D'.K₁ ⊞ D'.P₁) (single D'.w₁ 1 ⊞ single D'.z 1) :=
            D'.lobe_fork_K hr1 r1z nz1
          have fk2 : Can G (onSet D'.K₂ ⊞ D'.P₂) (single D'.w₂ 1 ⊞ single D'.z 1) :=
            D'.swap12.lobe_fork_K hr2 r2z nz2
          have c_z4 : Can G (onSet D'.K₁ ⊞ D'.P₁ ⊞ (onSet D'.K₂ ⊞ D'.P₂) ⊞ (onSet D'.K₃ ⊞ D'.P₃))
              (single D'.w₁ 1 ⊞ single D'.w₂ 1 ⊞ single D'.z 4) :=
            ((fk1.add fk2).add (Can.deliver.2 k3z2)).less fun v => by
              by_cases e1 : v = D'.w₁; · subst v; simp [addBoard, single, D'.dw₁₂, D'.dz₁.symm] <;> omega
              by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, e1, D'.dz₂.symm] <;> omega
              by_cases ez : v = D'.z; · subst v; simp [addBoard, single, e1, e2] <;> omega
              simp [addBoard, single, e1, e2, ez]
          have c_end : Can G (single D'.w₁ 1 ⊞ single D'.w₂ 1 ⊞ single D'.z 4 ⊞ onSet D'.O_z) (single D'.w₁ 2 ⊞ single D'.w₂ 2) :=
            ((Can.refl (G := G) (single D'.w₁ 1 ⊞ single D'.w₂ 1)).add hfl).more (fun v => by simp only [addBoard]; omega)
            |>.less fun v => by
              by_cases e1 : v = D'.w₁; · subst v; simp [addBoard, single, D'.dw₁₂] <;> omega
              by_cases e2 : v = D'.w₂; · subst v; simp [addBoard, single, e1] <;> omega
              simp [addBoard, single, e1, e2]
          exact D'.win_two_doors D'.f₁.door.1 D'.f₂.door.1 D'.dw₁₂ ((c_z4.left (onSet D'.O_z)).trans c_end)
            fun v => by have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega
        rcases D.menger_Oz_doors hz1 hz2 hz3 with fl12 | fl13 | fl23 | ⟨N', qz, subN, qzOz, nqzN, exN, noNw⟩
        · exact win_Oz_pair D nj12 nj13 nj23 ⟨u₁, hu₁, u1z⟩ ⟨u₂, hu₂, u2z⟩ hK3z2 fl12
        · exact win_Oz_pair D.swap23 nj13 nj12 (fun h => nj23 h.symm) ⟨u₁, hu₁, u1z⟩ ⟨u₃, hu₃, u3z⟩ hK2z2
            (fl13.more fun v => by
              change onSet D.O_z v + single D.z 4 v ≤ onSet D.swap23.O_z v + single D.z 4 v
              rw [D.onSet_Oz_swap23 v]; exact Nat.le_refl _)
        · exact win_Oz_pair D.swap13 (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
            ⟨u₃, hu₃, u3z⟩ ⟨u₂, hu₂, u2z⟩ hK1z2
            ((fl23.more fun v => by
              change onSet D.O_z v + single D.z 4 v ≤ onSet D.swap13.O_z v + single D.z 4 v
              rw [D.onSet_Oz_swap13 v]; exact Nat.le_refl _).less fun v => by
              change single D.w₃ 1 v + single D.w₂ 1 v ≤ single D.w₂ 1 v + single D.w₃ 1 v; omega)
        · -- 7. Cut `(N', qz)` in `O_z`: close via Reduction 4 (`z_cut_qz_contradiction` on `D.subGraph`).
          exfalso
          obtain ⟨a₂, pa₂, _⟩ := LeafFiveProof.full_some_pair D.f₂
          have ha2_R2 : D.swap12.R₁' a₂ := D.swap12.R₁'_supp (show 1 ≤ D.P₂ a₂ by omega)
          have neS : ∀ {x y : V} {hx : D.S x} {hy : D.S y}, x ≠ y → (⟨x, hx⟩ : {v // D.S v}) ≠ ⟨y, hy⟩ :=
            fun h e => h (congrArg Subtype.val e)
          have h1ne := D.O_ne_zeros D.O_h₁; have h2ne := D.O_ne_zeros D.O_h₂; have qne := D.O_ne_zeros qzOz.1.1
          have h1q : D.h₁ ≠ qz := fun e => qzOz.1.2 (.inl (e ▸ D.K₁_h₁))
          have h2q : D.h₂ ≠ qz := fun e => qzOz.1.2 (.inr (.inl (e ▸ D.K₂_h₂)))
          let Oout : {v // D.S v} → Prop := fun x => D.O_z x.1 ∧ ¬ N' x.1 ∧ x.1 ≠ qz
          have mkne : ∀ {v : V} {hv : D.S v}, D.O v → (⟨v, hv⟩ : {w // D.S w}) ≠ ⟨r, D.S_r⟩ ∧
              (⟨v, hv⟩ : {w // D.S w}) ≠ ⟨D.w₁, D.S_w1⟩ ∧ (⟨v, hv⟩ : {w // D.S w}) ≠ ⟨D.w₂, D.S_w2⟩ ∧
              (⟨v, hv⟩ : {w // D.S w}) ≠ ⟨D.w₃, D.S_w3⟩ ∧ (⟨v, hv⟩ : {w // D.S w}) ≠ ⟨D.z, D.S_z⟩ :=
            fun ho => let ne := D.O_ne_zeros ho; ⟨neS ne.1, neS ne.2.1, neS ne.2.2.1, neS ne.2.2.2.1, neS ne.2.2.2.2⟩
          refine z_cut_qz_contradiction (G := D.subGraph) (r := ⟨r, D.S_r⟩) D.subGraph_upN
            (w₁ := ⟨D.w₁, D.S_w1⟩) (w₂ := ⟨D.w₂, D.S_w2⟩) (w₃ := ⟨D.w₃, D.S_w3⟩)
            (z := ⟨D.z, D.S_z⟩) (qz := ⟨qz, .inr (.inl qzOz)⟩)
            (h₁ := ⟨D.h₁, .inl (.inl D.K₁_h₁)⟩) (h₂ := ⟨D.h₂, .inl (.inr (.inl D.K₂_h₂))⟩)
            (a₂ := ⟨a₂, .inl (.inr (.inl (D.sP₂_K₂ a₂ (by omega))))⟩)
            (R₁ := fun x => D.R₁' x.1) (B₁n := fun x => D.B₁n x.1) (B₁f := fun x => D.B₁f x.1)
            (R₂ := fun x => D.swap12.R₁' x.1) (B₂n := fun x => D.swap12.B₁n x.1) (B₂f := fun x => D.swap12.B₁f x.1)
            (K₃ := fun x => D.K₃ x.1) (N' := fun x => N' x.1) (Oout := Oout) (P₁ := fun x => D.P₁ x.1)
            (neS D.w_ne_r.1) (neS D.w_ne_r.2.1) (neS D.w_ne_r.2.2) (neS D.zr) (neS qne.1)
            (neS D.dw₁₂) (neS D.dw₁₃) (neS D.dz₁) (neS qne.2.1)
            (neS D.dw₂₃) (neS D.dz₂) (neS qne.2.2.1) (neS D.dz₃) (neS qne.2.2.2.1) (neS qne.2.2.2.2)
            ⟨neS h1ne.1, neS h1ne.2.1, neS h1ne.2.2.1, neS h1ne.2.2.2.1, neS h1ne.2.2.2.2, neS h1q⟩
            ⟨neS h2ne.1, neS h2ne.2.1, neS h2ne.2.2.1, neS h2ne.2.2.2.1, neS h2ne.2.2.2.2, neS h2q, neS D.dh₁₂⟩
            (fun x nr nw1 nw2 nw3 nz nq nh1 nh2 => by
              rcases D.sub_eq_K_or_Oz nr nw1 nw2 nw3 nz with (k1 | k2 | k3) | oz
              · have xh1 : x.1 ≠ D.h₁ := fun e => nh1 (Subtype.ext e)
                by_cases r1 : D.R₁' x.1; · exact .inl r1
                by_cases bf : D.B₁f x.1; · exact .inr (.inr (.inl bf))
                exact .inr (.inl ⟨⟨k1, xh1, r1⟩, bf⟩)
              · have xh2 : x.1 ≠ D.h₂ := fun e => nh2 (Subtype.ext e)
                by_cases r2 : D.swap12.R₁' x.1; · exact .inr (.inr (.inr (.inl r2)))
                by_cases bf : D.swap12.B₁f x.1; · exact .inr (.inr (.inr (.inr (.inr (.inl bf)))))
                exact .inr (.inr (.inr (.inr (.inl ⟨⟨k2, xh2, r2⟩, bf⟩))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl k3))))))
              · by_cases nx : N' x.1; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl nx)))))))
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨oz, nx, fun e => nq (Subtype.ext e)⟩))))))))
            (fun ⟨xv, xS⟩ hx => by
              have ⟨k1, xh1⟩ : D.K₁ xv ∧ xv ≠ D.h₁ := by
                rcases hx with r1 | b1 | b1
                · exact D.R₁'_sub r1
                · exact ⟨b1.1.1, b1.1.2.1⟩
                · exact ⟨b1.1.1, b1.1.2.1⟩
              have ne := mkne (hv := xS) k1.last
              refine ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact qzOz.1.2 (.inl k1),
                neS xh1, fun e => by cases e; exact d12 D.h₂ k1 D.K₂_h₂, fun h => ?_⟩
              rcases h with r2 | b2 | b2 | k3 | nx | oo
              · exact d12 xv k1 (D.swap12.R₁'_sub r2).1
              · exact d12 xv k1 b2.1.1
              · exact d12 xv k1 b2.1.1
              · exact d13 xv k1 k3
              · exact (subN xv nx).1.2 (.inl k1)
              · exact oo.1.1.2 (.inl k1))
            (fun x => ⟨fun r1 => ⟨fun b => b.1.2.2 r1, fun b => b.1.2.2 r1⟩, fun b => b.2⟩)
            (fun ⟨xv, xS⟩ hx => by
              have ⟨k2, xh2⟩ : D.K₂ xv ∧ xv ≠ D.h₂ := by
                rcases hx with r2 | b2 | b2
                · exact D.swap12.R₁'_sub r2
                · exact ⟨b2.1.1, b2.1.2.1⟩
                · exact ⟨b2.1.1, b2.1.2.1⟩
              have ne := mkne (hv := xS) k2.last
              refine ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact qzOz.1.2 (.inr (.inl k2)),
                fun e => by cases e; exact d12 D.h₁ D.K₁_h₁ k2, neS xh2, fun h => ?_⟩
              rcases h with k3 | nx | oo
              · exact d23 xv k2 k3
              · exact (subN xv nx).1.2 (.inr (.inl k2))
              · exact oo.1.1.2 (.inr (.inl k2)))
            (fun x => ⟨fun r2 => ⟨fun b => b.1.2.2 r2, fun b => b.1.2.2 r2⟩, fun b => b.2⟩)
            (fun x => ⟨fun k3 => let ne := mkne k3.last
                ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact qzOz.1.2 (.inr (.inr k3)),
                  fun e => by cases e; exact d13 D.h₁ D.K₁_h₁ k3, fun e => by cases e; exact d23 D.h₂ D.K₂_h₂ k3,
                  fun nx => (subN x.1 nx).1.2 (.inr (.inr k3)), fun oo => oo.1.1.2 (.inr (.inr k3))⟩,
              fun nx => let oz := subN x.1 nx; let ne := mkne oz.1.1
                ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, fun e => by cases e; exact nqzN nx,
                  fun e => by cases e; exact oz.1.2 (.inl D.K₁_h₁), fun e => by cases e; exact oz.1.2 (.inr (.inl D.K₂_h₂)),
                  fun oo => oo.2.1 nx⟩,
              fun oo => let ne := mkne oo.1.1.1
                ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, neS oo.2.2,
                  fun e => by cases e; exact oo.1.1.2 (.inl D.K₁_h₁), fun e => by cases e; exact oo.1.1.2 (.inr (.inl D.K₂_h₂))⟩⟩)
            ha2_R2 (fun x hx => D.R₁'_supp hx)
            ((D.subGraph_mass fun v nv => Classical.byContradiction fun h => nv (.inl (.inl (D.sP₁_K₁ v (by omega))))).trans D.f₁.four)
            (fun x => D.f₁.even x.1)
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.ex_K₁ (D.R₁'_sub hu).1 uv with kv | e | e | e | e | e
              · by_cases vh : v.1 = D.h₁; · exact .inr (.inl (Subtype.ext vh))
                · exact .inl (D.R₁'_closed hu uv ⟨kv, vh⟩)
              · rw [e] at uv; exact absurd uv (D.K₁_no_r hn1 u.1 (D.R₁'_sub hu).1)
              · rw [e] at uv; exact absurd uv (D.lobe_no_r_w1 hn1 u.1 hu).2
              · rw [e] at uv; exact absurd uv (k1nw2 u.1 (D.R₁'_sub hu).1)
              · rw [e] at uv; exact absurd uv (k1nw3 u.1 (D.R₁'_sub hu).1)
              · exact .inr (.inr (Subtype.ext e)))
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.ex_K₁ hu.1.1 uv with kv | e | e | e | e | e
              · by_cases vh : v.1 = D.h₁; · exact .inr (.inl (Subtype.ext vh))
                · have bv : D.B₁ v.1 := D.B₁_closed hu.1 uv ⟨kv, vh⟩
                  exact .inl ⟨bv, fun bf => hu.2 ⟨hu.1, bf.2.tail (G.symm uv) (.inr hu.1)⟩⟩
              · rw [e] at uv; exact absurd uv (D.K₁_no_r hn1 u.1 hu.1.1)
              · exact .inr (.inr (Subtype.ext e))
              · rw [e] at uv; exact absurd uv (k1nw2 u.1 hu.1.1)
              · rw [e] at uv; exact absurd uv (k1nw3 u.1 hu.1.1)
              · rw [e] at uv; exact absurd ⟨hu.1, (Join.refl (.inl rfl)).tail (G.symm uv) (.inr hu.1)⟩ hu.2)
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.ex_K₁ hu.1.1 uv with kv | e | e | e | e | e
              · by_cases vh : v.1 = D.h₁; · exact .inr (.inl (Subtype.ext vh))
                · have bv : D.B₁ v.1 := D.B₁_closed hu.1 uv ⟨kv, vh⟩
                  exact .inl ⟨bv, hu.2.tail uv (.inr bv)⟩
              · rw [e] at uv; exact absurd uv (D.K₁_no_r hn1 u.1 hu.1.1)
              · rw [e] at uv; exact absurd ⟨u.1, hu, uv⟩ bf1
              · rw [e] at uv; exact absurd uv (k1nw2 u.1 hu.1.1)
              · rw [e] at uv; exact absurd uv (k1nw3 u.1 hu.1.1)
              · exact .inr (.inr (Subtype.ext e)))
            (fun v uv => by
              change G.adj D.h₁ v.1 at uv
              rcases D.ex_K₁ D.K₁_h₁ uv with kv | e | e | e | e | e
              · have vh : v.1 ≠ D.h₁ := fun e' => by rw [e'] at uv; exact G.irrefl _ uv
                by_cases r1 : D.R₁' v.1; · exact .inl r1
                by_cases bf : D.B₁f v.1; · exact .inr (.inr (.inl bf))
                exact .inr (.inl ⟨⟨kv, vh, r1⟩, bf⟩)
              · rw [e] at uv; exact absurd uv D.h₁_nr
              · exact .inr (.inr (.inr (.inl (Subtype.ext e))))
              · rw [e] at uv; exact absurd uv D.h₁_nw₂
              · rw [e] at uv; exact absurd uv D.h₁_nw₃
              · exact .inr (.inr (.inr (.inr (Subtype.ext e)))))
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.swap12.ex_K₁ (D.swap12.R₁'_sub hu).1 uv with kv | e | e | e | e | e
              · by_cases vh : v.1 = D.h₂; · exact .inr (.inl (Subtype.ext vh))
                · exact .inl (D.swap12.R₁'_closed hu uv ⟨kv, vh⟩)
              · rw [e] at uv; exact absurd uv (D.swap12.K₁_no_r hn2 u.1 (D.swap12.R₁'_sub hu).1)
              · rw [e] at uv; exact absurd uv (D.swap12.lobe_no_r_w1 hn2 u.1 hu).2
              · rw [e] at uv; exact absurd uv (k2nw1 u.1 (D.swap12.R₁'_sub hu).1)
              · rw [e] at uv; exact absurd uv (k2nw3 u.1 (D.swap12.R₁'_sub hu).1)
              · exact .inr (.inr (Subtype.ext e)))
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.swap12.ex_K₁ hu.1.1 uv with kv | e | e | e | e | e
              · by_cases vh : v.1 = D.h₂; · exact .inr (.inl (Subtype.ext vh))
                · have bv : D.swap12.B₁ v.1 := D.swap12.B₁_closed hu.1 uv ⟨kv, vh⟩
                  exact .inl ⟨bv, fun bf => hu.2 ⟨hu.1, bf.2.tail (G.symm uv) (.inr hu.1)⟩⟩
              · rw [e] at uv; exact absurd uv (D.swap12.K₁_no_r hn2 u.1 hu.1.1)
              · exact .inr (.inr (Subtype.ext e))
              · rw [e] at uv; exact absurd uv (k2nw1 u.1 hu.1.1)
              · rw [e] at uv; exact absurd uv (k2nw3 u.1 hu.1.1)
              · rw [e] at uv; exact absurd ⟨hu.1, (Join.refl (.inl rfl)).tail (G.symm uv) (.inr hu.1)⟩ hu.2)
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.swap12.ex_K₁ hu.1.1 uv with kv | e | e | e | e | e
              · by_cases vh : v.1 = D.h₂; · exact .inr (.inl (Subtype.ext vh))
                · have bv : D.swap12.B₁ v.1 := D.swap12.B₁_closed hu.1 uv ⟨kv, vh⟩
                  exact .inl ⟨bv, hu.2.tail uv (.inr bv)⟩
              · rw [e] at uv; exact absurd uv (D.swap12.K₁_no_r hn2 u.1 hu.1.1)
              · rw [e] at uv; exact absurd ⟨u.1, hu, uv⟩ bf2
              · rw [e] at uv; exact absurd uv (k2nw1 u.1 hu.1.1)
              · rw [e] at uv; exact absurd uv (k2nw3 u.1 hu.1.1)
              · exact .inr (.inr (Subtype.ext e)))
            (fun v uv => by
              change G.adj D.h₂ v.1 at uv
              rcases D.swap12.ex_K₁ D.K₂_h₂ uv with kv | e | e | e | e | e
              · have vh : v.1 ≠ D.h₂ := fun e' => by rw [e'] at uv; exact G.irrefl _ uv
                by_cases r2 : D.swap12.R₁' v.1; · exact .inl r2
                by_cases bf : D.swap12.B₁f v.1; · exact .inr (.inr (.inl bf))
                exact .inr (.inl ⟨⟨kv, vh, r2⟩, bf⟩)
              · rw [e] at uv; exact absurd uv D.h₂_nr
              · exact .inr (.inr (.inr (.inl (Subtype.ext e))))
              · rw [e] at uv; exact absurd uv D.h₂_nw₁
              · rw [e] at uv; exact absurd uv D.h₂_nw₃
              · exact .inr (.inr (.inr (.inr (Subtype.ext e)))))
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.swap13.ex_K₁ hu uv with kv | e | e | e | e | e
              · exact .inl kv
              · rw [e] at uv; exact absurd uv (D.swap13.K₁_no_r hn3 u.1 hu)
              · exact .inr (.inl (Subtype.ext e))
              · rw [e] at uv; exact absurd uv (k3nw2 u.1 hu)
              · rw [e] at uv; exact absurd uv (k3nw1 u.1 hu)
              · exact .inr (.inr (Subtype.ext e)))
            (fun u v hu uv => by
              change G.adj u.1 v.1 at uv
              rcases D.ex_Oz (subN u.1 hu) uv with ozv | e | e | e | e | e
              · by_cases nv : N' v.1; · exact .inl nv
                · exact .inr (.inr (Subtype.ext (exN u.1 v.1 (.inr hu) uv ozv nv)))
              · rw [e] at uv; exact absurd (.inr ⟨u.1, subN u.1 hu, uv⟩) hzr
              · rw [e] at uv; exact absurd uv (noNw u.1 (.inr hu)).1
              · rw [e] at uv; exact absurd uv (noNw u.1 (.inr hu)).2.1
              · rw [e] at uv; exact absurd uv (noNw u.1 (.inr hu)).2.2
              · exact .inr (.inl (Subtype.ext e)))
            (fun v uv => by
              change G.adj D.z v.1 at uv
              have vr : v ≠ ⟨r, D.S_r⟩ := fun e => by cases e; exact hzr (.inl uv)
              have vw1 : v ≠ ⟨D.w₁, D.S_w1⟩ := fun e => by cases e; exact (noNw D.z (.inl rfl)).1 uv
              have vw2 : v ≠ ⟨D.w₂, D.S_w2⟩ := fun e => by cases e; exact (noNw D.z (.inl rfl)).2.1 uv
              have vw3 : v ≠ ⟨D.w₃, D.S_w3⟩ := fun e => by cases e; exact (noNw D.z (.inl rfl)).2.2 uv
              have vz : v ≠ ⟨D.z, D.S_z⟩ := fun e => by cases e; exact G.irrefl _ uv
              rcases D.sub_eq_K_or_Oz vr vw1 vw2 vw3 vz with (k1 | k2 | k3) | oz
              · by_cases eh1 : v.1 = D.h₁; · exact .inr (.inr (.inl (Subtype.ext eh1)))
                by_cases r1 : D.R₁' v.1; · exact .inl r1
                exact .inr (.inl ⟨⟨k1, eh1, r1⟩, (Join.refl (.inl rfl)).tail uv (.inr ⟨k1, eh1, r1⟩)⟩)
              · by_cases eh2 : v.1 = D.h₂; · exact .inr (.inr (.inr (.inr (.inr (.inl (Subtype.ext eh2))))))
                by_cases r2 : D.swap12.R₁' v.1; · exact .inr (.inr (.inr (.inl r2)))
                exact .inr (.inr (.inr (.inr (.inl ⟨⟨k2, eh2, r2⟩, (Join.refl (.inl rfl)).tail uv (.inr ⟨k2, eh2, r2⟩)⟩))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl k3))))))
              · by_cases nv : N' v.1; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl nv)))))))
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (Subtype.ext (exN D.z v.1 (.inl rfl) uv oz nv))))))))))
      · exfalso
        exact kill_no_reach1 D.swap13 (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
          hn3 hn2 hn1 (fun x hx => ⟨k3nw2 x hx, k3nw1 x hx⟩) (fun x hx => ⟨k2nw3 x hx, k2nw1 x hx⟩)
          (fun x hx => ⟨k1nw3 x hx, k1nw2 x hx⟩) (fun h => hzr (D.Z_reaches_swap13 h))
          (fun h => r3_hit (.inl (D.Z_reaches_swap13 h))) (fun u hu uw => r3_hit (.inr ⟨u, hu, uw⟩))
    · exfalso
      exact kill_no_reach1 D.swap12 (fun h => nj12 h.symm) nj23 nj13
        hn2 hn1 hn3 (fun x hx => ⟨k2nw1 x hx, k2nw3 x hx⟩) (fun x hx => ⟨k1nw2 x hx, k1nw3 x hx⟩)
        (fun x hx => ⟨k3nw2 x hx, k3nw1 x hx⟩) (fun h => hzr (D.Z_reaches_swap12 h))
        (fun h => r2_hit (.inl (D.Z_reaches_swap12 h))) (fun u hu uw => r2_hit (.inr ⟨u, hu, uw⟩))
  · exfalso
    exact kill_no_reach1 D nj12 nj13 nj23 hn1 hn2 hn3
      (fun x hx => ⟨k1nw2 x hx, k1nw3 x hx⟩) (fun x hx => ⟨k2nw1 x hx, k2nw3 x hx⟩)
      (fun x hx => ⟨k3nw1 x hx, k3nw2 x hx⟩) hzr (fun h => r1_hit (.inl h)) (fun u hu uw => r1_hit (.inr ⟨u, hu, uw⟩))

/-- **Complete closure of Case `(1 + 1 + 1)` (`¬ K₁ h₂ ∧ ¬ K₁ h₃ ∧ ¬ K₂ h₃`)!** -/
theorem case_111 (nj12 : ¬ D.K₁ D.h₂) (nj13 : ¬ D.K₁ D.h₃) (nj23 : ¬ D.K₂ D.h₃) :
    Delivers G C r 2 := by
  have hcov := D.cov_111 nj12 nj13 nj23
  by_cases w1 : Can G (onSet D.K₁ ⊞ D.P₁) (single r 1)
  · by_cases w2 : Can G (onSet D.K₂ ⊞ D.P₂) (single r 1)
    · exact D.deliver_of_can w1 w2 fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
    by_cases w3 : Can G (onSet D.K₃ ⊞ D.P₃) (single r 1)
    · exact D.deliver_of_can w1 w3 fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
    exact D.swap13.case_111_one_wins (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm) w1 w3 w2
  by_cases w2 : Can G (onSet D.K₂ ⊞ D.P₂) (single r 1)
  · by_cases w3 : Can G (onSet D.K₃ ⊞ D.P₃) (single r 1)
    · exact D.deliver_of_can w2 w3 fun v => by have hc := D.cover v; have ho := hcov v; unfold FFFs.O at ho; simp only [addBoard]; omega
    exact D.swap23.case_111_one_wins nj13 nj12 (fun h => nj23 h.symm) w2 w1 w3
  by_cases w3 : Can G (onSet D.K₃ ⊞ D.P₃) (single r 1)
  · exact D.case_111_one_wins nj12 nj13 nj23 w3 w1 w2
  -- None of `K₁, K₂, K₃` wins alone! Check lobe door-hits (`R₁', R₂', R₃'`)!
  -- Pigeonhole helper: if `R₁' ~ wₐ` and `R₂' ~ w_b` with `wₐ ≠ w_b` (`wₐ ∈ {w₂, w₃}, w_b ∈ {w₁, w₃}`), win!
  have win_diff_forks : ∀ (D' : FFFs G r C), ¬ D'.K₁ D'.h₂ → ¬ D'.K₁ D'.h₃ → ¬ D'.K₂ D'.h₃ →
      ∀ {t₁ t₂ : V}, (t₁ = D'.w₂ ∨ t₁ = D'.w₃) → (t₂ = D'.w₁ ∨ t₂ = D'.w₃) → t₁ ≠ t₂ →
      (∃ u, D'.R₁' u ∧ G.adj u t₁) → (∃ u, D'.swap12.R₁' u ∧ G.adj u t₂) → Delivers G C r 2 := by
    intro D' n12 n13 n23 t₁ t₂ ht1 ht2 hne ⟨r1, hr1, r1t1⟩ ⟨r2, hr2, r2t2⟩
    have nt1 : ¬ D'.K₁ t₁ := fun h => ht1.elim (fun e => (D'.O_ne_zeros h.last).2.2.1 e) (fun e => (D'.O_ne_zeros h.last).2.2.2.1 e)
    have nt2 : ¬ D'.K₂ t₂ := fun h => ht2.elim (fun e => (D'.O_ne_zeros h.last).2.1 e) (fun e => (D'.O_ne_zeros h.last).2.2.2.1 e)
    have fk1 : Can G (onSet D'.K₁ ⊞ D'.P₁) (single D'.w₁ 1 ⊞ single t₁ 1) :=
      D'.lobe_fork_K hr1 r1t1 nt1
    have fk2 : Can G (onSet D'.K₂ ⊞ D'.P₂) (single D'.w₂ 1 ⊞ single t₂ 1) :=
      D'.swap12.lobe_fork_K hr2 r2t2 nt2
    have t1r : G.adj t₁ r := ht1.elim (fun e => e ▸ D'.f₂.door.1) (fun e => e ▸ D'.f₃.door.1)
    have t2r : G.adj t₂ r := ht2.elim (fun e => e ▸ D'.f₁.door.1) (fun e => e ▸ D'.f₃.door.1)
    exact D'.win_two_doors t1r t2r hne
      (((fk1.add fk2).add (D'.full_one_door D'.f₃)).less fun v => by
        rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
        · by_cases e1 : v = D'.w₂; · subst v; simp [addBoard, single, D'.dw₁₂.symm] <;> omega
          by_cases e2 : v = D'.w₁; · subst v; simp [addBoard, single, e1] <;> omega
          simp [addBoard, single, e1, e2]
        · by_cases e1 : v = D'.w₂; · subst v; simp [addBoard, single, D'.dw₂₃] <;> omega
          by_cases e2 : v = D'.w₃; · subst v; simp [addBoard, single, e1] <;> omega
          simp [addBoard, single, e1, e2]
        · by_cases e1 : v = D'.w₃; · subst v; simp [addBoard, single, D'.dw₁₃.symm] <;> omega
          by_cases e2 : v = D'.w₁; · subst v; simp [addBoard, single, e1] <;> omega
          simp [addBoard, single, e1, e2]
        · exact absurd rfl hne)
      fun v => by have hc := D'.cover v; have ho := D'.cov_111 n12 n13 n23 v; unfold FFFs.O at ho; simp only [addBoard]; omega
  -- Helper: pure `z`-lobe extraction from `lobe_exits_some`!
  have pure_z : ∀ (D' : FFFs G r C), ¬ Can G (onSet D'.K₁ ⊞ D'.P₁) (single r 1) →
      (∀ u, D'.R₁' u → ¬ G.adj u D'.w₂) → (∀ u, D'.R₁' u → ¬ G.adj u D'.w₃) → ∃ u, D'.R₁' u ∧ G.adj u D'.z := by
    intro D' hn nw2 nw3
    obtain ⟨u, t, hu, ut, ht⟩ := D'.lobe_exits_some hn
    rcases ht with rfl | rfl | rfl
    · exact absurd ut (nw2 u hu)
    · exact absurd ut (nw3 u hu)
    · exact ⟨u, hu, ut⟩
  -- Branch on door-hits of `R₁'`, `R₂'`, `R₃'`!
  by_cases r12 : ∃ u, D.R₁' u ∧ G.adj u D.w₂
  · by_cases r21 : ∃ u, D.swap12.R₁' u ∧ G.adj u D.w₁
    · exact win_diff_forks D nj12 nj13 nj23 (.inl rfl) (.inl rfl) D.dw₁₂.symm r12 r21
    by_cases r23 : ∃ u, D.swap12.R₁' u ∧ G.adj u D.w₃
    · exact win_diff_forks D nj12 nj13 nj23 (.inl rfl) (.inr rfl) D.dw₂₃ r12 r23
    have r2z := pure_z D.swap12 w2 (fun u hu uw => r21 ⟨u, hu, uw⟩) (fun u hu uw => r23 ⟨u, hu, uw⟩)
    by_cases r31 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₁
    · exact win_diff_forks D.swap23 nj13 nj12 (fun h => nj23 h.symm) (.inr rfl) (.inl rfl) D.dw₁₂.symm r12 r31
    by_cases r32 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₂
    · exact D.swap23.case_111_two_forks nj13 nj12 (fun h => nj23 h.symm) w1 w3 w2 r12 r32 r2z
        (fun u hu uw => r21 ⟨u, hu, uw⟩) (fun u hu uw => r23 ⟨u, hu, uw⟩)
    have r3z := pure_z D.swap13 w3 (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
    exact D.swap12.swap23.case_111_one_fork nj23 (fun h => nj12 h.symm) (fun h => nj13 h.symm)
      w2 w3 w1 r12 r2z (fun u hu uw => r23 ⟨u, hu, uw⟩) (fun u hu uw => r21 ⟨u, hu, uw⟩)
      r3z (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
  by_cases r13 : ∃ u, D.R₁' u ∧ G.adj u D.w₃
  · by_cases r21 : ∃ u, D.swap12.R₁' u ∧ G.adj u D.w₁
    · exact win_diff_forks D nj12 nj13 nj23 (.inr rfl) (.inl rfl) D.dw₁₃.symm r13 r21
    by_cases r23 : ∃ u, D.swap12.R₁' u ∧ G.adj u D.w₃
    · by_cases r31 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₁
      · exact win_diff_forks D.swap23 nj13 nj12 (fun h => nj23 h.symm) (.inl rfl) (.inl rfl) D.dw₁₃.symm r13 r31
      by_cases r32 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₂
      · exact win_diff_forks D.swap23 nj13 nj12 (fun h => nj23 h.symm) (.inl rfl) (.inr rfl) D.dw₂₃.symm r13 r32
      have r3z := pure_z D.swap13 w3 (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
      exact D.case_111_two_forks nj12 nj13 nj23 w1 w2 w3 r13 r23 r3z
        (fun u hu uw => r31 ⟨u, hu, uw⟩) (fun u hu uw => r32 ⟨u, hu, uw⟩)
    have r2z := pure_z D.swap12 w2 (fun u hu uw => r21 ⟨u, hu, uw⟩) (fun u hu uw => r23 ⟨u, hu, uw⟩)
    by_cases r31 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₁
    · exact win_diff_forks D.swap23 nj13 nj12 (fun h => nj23 h.symm) (.inl rfl) (.inl rfl) D.dw₁₃.symm r13 r31
    by_cases r32 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₂
    · exact win_diff_forks D.swap23 nj13 nj12 (fun h => nj23 h.symm) (.inl rfl) (.inr rfl) D.dw₂₃.symm r13 r32
    have r3z := pure_z D.swap13 w3 (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
    exact D.swap13.case_111_one_fork (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
      w3 w2 w1 r13 r3z (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
      r2z (fun u hu uw => r23 ⟨u, hu, uw⟩) (fun u hu uw => r21 ⟨u, hu, uw⟩)
  -- `R₁'` is pure `z`-lobe!
  have r1z := pure_z D w1 (fun u hu uw => r12 ⟨u, hu, uw⟩) (fun u hu uw => r13 ⟨u, hu, uw⟩)
  by_cases r21 : ∃ u, D.swap12.R₁' u ∧ G.adj u D.w₁
  · by_cases r31 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₁
    · exact D.swap13.case_111_two_forks (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
        w3 w2 w1 r31 r21 r1z (fun u hu uw => r13 ⟨u, hu, uw⟩) (fun u hu uw => r12 ⟨u, hu, uw⟩)
    by_cases r32 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₂
    · exact win_diff_forks D.swap13 (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
        (.inl rfl) (.inr rfl) D.dw₁₂.symm r32 r21
    have r3z := pure_z D.swap13 w3 (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
    exact D.swap23.case_111_one_fork nj13 nj12 (fun h => nj23 h.symm)
      w1 w3 w2 r21 r1z (fun u hu uw => r13 ⟨u, hu, uw⟩) (fun u hu uw => r12 ⟨u, hu, uw⟩)
      r3z (fun u hu uw => r31 ⟨u, hu, uw⟩) (fun u hu uw => r32 ⟨u, hu, uw⟩)
  by_cases r23 : ∃ u, D.swap12.R₁' u ∧ G.adj u D.w₃
  · by_cases r31 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₁
    · exact win_diff_forks D.swap13 (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
        (.inr rfl) (.inl rfl) D.dw₁₃ r31 r23
    by_cases r32 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₂
    · exact win_diff_forks D.swap13 (fun h => nj23 h.symm) (fun h => nj13 h.symm) (fun h => nj12 h.symm)
        (.inl rfl) (.inl rfl) D.dw₂₃ r32 r23
    have r3z := pure_z D.swap13 w3 (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
    exact D.swap13.swap23.case_111_one_fork (fun h => nj13 h.symm) (fun h => nj23 h.symm) nj12
      w3 w1 w2 r23 r3z (fun u hu uw => r31 ⟨u, hu, uw⟩) (fun u hu uw => r32 ⟨u, hu, uw⟩)
      r1z (fun u hu uw => r13 ⟨u, hu, uw⟩) (fun u hu uw => r12 ⟨u, hu, uw⟩)
  -- `R₁', R₂'` are BOTH pure `z`-lobes!
  have r2z := pure_z D.swap12 w2 (fun u hu uw => r21 ⟨u, hu, uw⟩) (fun u hu uw => r23 ⟨u, hu, uw⟩)
  by_cases r31 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₁
  · exact D.case_111_one_fork nj12 nj13 nj23 w1 w2 w3 r31
      r1z (fun u hu uw => r12 ⟨u, hu, uw⟩) (fun u hu uw => r13 ⟨u, hu, uw⟩)
      r2z (fun u hu uw => r21 ⟨u, hu, uw⟩) (fun u hu uw => r23 ⟨u, hu, uw⟩)
  by_cases r32 : ∃ u, D.swap13.R₁' u ∧ G.adj u D.w₂
  · exact D.swap12.case_111_one_fork (fun h => nj12 h.symm) nj23 nj13 w2 w1 w3 r32
      r2z (fun u hu uw => r21 ⟨u, hu, uw⟩) (fun u hu uw => r23 ⟨u, hu, uw⟩)
      r1z (fun u hu uw => r12 ⟨u, hu, uw⟩) (fun u hu uw => r13 ⟨u, hu, uw⟩)
  have r3z := pure_z D.swap13 w3 (fun u hu uw => r32 ⟨u, hu, uw⟩) (fun u hu uw => r31 ⟨u, hu, uw⟩)
  exact D.case_111_zero_forks nj12 nj13 nj23 w1 w2 w3
    r1z (fun u hu uw => r12 ⟨u, hu, uw⟩) (fun u hu uw => r13 ⟨u, hu, uw⟩)
    r2z (fun u hu uw => r21 ⟨u, hu, uw⟩) (fun u hu uw => r23 ⟨u, hu, uw⟩)
    r3z (fun u hu uw => r31 ⟨u, hu, uw⟩) (fun u hu uw => r32 ⟨u, hu, uw⟩)

end FFFs
end Seven
#print axioms Seven.FFFs.case_111
