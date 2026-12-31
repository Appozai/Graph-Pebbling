import SevenSpareFive

/-! # The five-pair board: three doors, three hubs, pairs 2 + 2 + 1

    `Quint G r E`: the shape of a fill-free board with five pairs and three empty doors.
    `build_quint`: every board of `FiveDoors` has this shape.
    `fiveDoors_of_quint`: so `FiveDoors` follows from two wins on every `Quint`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

structure Quint (G : Graph V) (r : V) (E : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  d₁ : V
  d₂ : V
  d₃ : V
  h₁ : V
  h₂ : V
  h₃ : V
  a₁ : V
  b₁ : V
  a₂ : V
  b₂ : V
  e : V
  d₁r : G.adj d₁ r
  d₂r : G.adj d₂ r
  d₃r : G.adj d₃ r
  d₁₂ : d₁ ≠ d₂
  d₁₃ : d₁ ≠ d₃
  d₂₃ : d₂ ≠ d₃
  Er : E r = 0
  Ed₁ : E d₁ = 0
  Ed₂ : E d₂ = 0
  Ed₃ : E d₃ = 0
  odd : ∀ v, v ≠ r → v ≠ d₁ → v ≠ d₂ → v ≠ d₃ → E v % 2 = 1
  Eh₁ : E h₁ = 1
  Eh₂ : E h₂ = 1
  Eh₃ : E h₃ = 1
  h₁₂ : h₁ ≠ h₂
  h₁₃ : h₁ ≠ h₃
  h₂₃ : h₂ ≠ h₃
  hd₁ : G.adj h₁ d₁
  hd₂ : G.adj h₂ d₂
  hd₃ : G.adj h₃ d₃
  a₁h₁ : G.adj a₁ h₁
  b₁h₁ : G.adj b₁ h₁
  a₂h₂ : G.adj a₂ h₂
  b₂h₂ : G.adj b₂ h₂
  eh₃ : G.adj e h₃
  pairs_le : ∀ v, single a₁ 2 v + single b₁ 2 v + single a₂ 2 v + single b₂ 2 v + single e 2 v ≤ 2 * (E v / 2)
  unit_nr : ∀ v, 2 ≤ E v → ¬ G.adj v r
  h₁_nr : ¬ G.adj h₁ r
  h₂_nr : ¬ G.adj h₂ r
  h₃_nr : ¬ G.adj h₃ r
  h₁_nd : ¬ G.adj h₁ d₂ ∧ ¬ G.adj h₁ d₃
  h₂_nd : ¬ G.adj h₂ d₁ ∧ ¬ G.adj h₂ d₃
  h₃_nd : ¬ G.adj h₃ d₁ ∧ ¬ G.adj h₃ d₂

private theorem three_sites_q {p : V → Prop} (h : sites G p = 3) :
    ∃ a b c, p a ∧ p b ∧ p c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ v, p v → v = a ∨ v = b ∨ v = c := by
  classical
  obtain ⟨a, ha⟩ := site_of (G := G) (p := p) (by omega)
  have h1 := sites_drop (G := G) ha
  obtain ⟨b, hb⟩ := site_of (G := G) (p := fun v => p v ∧ v ≠ a) (by omega)
  have h2 := sites_drop (G := G) (p := fun v => p v ∧ v ≠ a) hb
  obtain ⟨c, hc⟩ := site_of (G := G) (p := fun v => (p v ∧ v ≠ a) ∧ v ≠ b) (by omega)
  have h3 := sites_drop (G := G) (p := fun v => (p v ∧ v ≠ a) ∧ v ≠ b) hc
  refine ⟨a, b, c, ha, hb.1, hc.1.1, hb.2.symm, hc.1.2.symm, hc.2.symm, fun v hv => Classical.byContradiction fun no => ?_⟩
  have h4 := sites_drop (G := G) (p := fun v => ((p v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) (a := v)
    ⟨⟨⟨hv, fun e => no (.inl e)⟩, fun e => no (.inr (.inl e))⟩, fun e => no (.inr (.inr e))⟩
  omega

theorem build_quint {C E : Board V} (up : UpN G r) (conn : IsKConnected G 2) (d : Within G r)
    (F : Filled G r C E) (ff : FillFree G E) (five : pairSum G E = 5) (ev : evenCount G E = 4) : Nonempty (Quint G r E) := by
  classical
  obtain ⟨q, H, canon⟩ := F.shape_canon ff d
  obtain ⟨z₁, z₂, z₃, pz₁, pz₂, pz₃, z₁₂, z₁₃, z₂₃, onlyZ⟩ := three_sites_q (G := G) (p := fun v => v ≠ r ∧ E v = 0)
    (by have := even_empty (G := G) F.root ff.1; omega)
  have l_zero : ∀ w, w ≠ z₁ → w ≠ z₂ → w ≠ z₃ → mass G (load E q w) = 0 := by
    intro w n1 n2 n3
    apply Nat.eq_zero_of_not_pos; intro pos
    obtain ⟨wr, cw⟩ := load_door H pos
    rcases onlyZ w ⟨fun e => G.irrefl _ (e ▸ wr), cw⟩ with e | e | e
    · exact n1 e
    · exact n2 e
    · exact n3 e
  have sum3 : mass G (load E q z₁) + mass G (load E q z₂) + mass G (load E q z₃) = 5 := by
    have ls := load_sum (G := G) (D := E) (q := q)
    rw [five] at ls
    have eq_sum : total G.verts (fun w => mass G (load E q w)) =
        total G.verts (fun w => (if w = z₁ then mass G (load E q z₁) else 0) + (if w = z₂ then mass G (load E q z₂) else 0) +
          (if w = z₃ then mass G (load E q z₃) else 0)) := by
      refine total_congr fun w _ => ?_
      by_cases e1 : w = z₁
      · subst e1; simp [z₁₂, z₁₃]
      · by_cases e2 : w = z₂
        · subst e2; simp [e1, z₂₃]
        · by_cases e3 : w = z₃
          · subst e3; simp [e1, e2]
          · simp [e1, e2, e3, l_zero w e1 e2 e3]
    rw [eq_sum, total_add, total_add, total_ite_eq G.nodup (G.complete z₁), total_ite_eq G.nodup (G.complete z₂),
      total_ite_eq G.nodup (G.complete z₃)] at ls
    exact ls
  have l1 := F.few H z₁; have l2 := F.few H z₂; have l3 := F.few H z₃
  have oz : ∀ v, v ≠ r → E v = 0 → v = z₁ ∨ v = z₂ ∨ v = z₃ := fun v vr h => onlyZ v ⟨vr, h⟩
  obtain ⟨d₁, d₂, d₃, d₁₂, d₁₃, d₂₃, m1, m2, m3, only⟩ : ∃ d₁ d₂ d₃, d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧ mass G (load E q d₁) = 2 ∧
      mass G (load E q d₂) = 2 ∧ mass G (load E q d₃) = 1 ∧ ∀ v, v ≠ r → E v = 0 → v = d₁ ∨ v = d₂ ∨ v = d₃ := by
    rcases (by omega : mass G (load E q z₃) = 1 ∨ mass G (load E q z₂) = 1 ∨ mass G (load E q z₁) = 1) with h | h | h
    · exact ⟨z₁, z₂, z₃, z₁₂, z₁₃, z₂₃, by omega, by omega, h, oz⟩
    · exact ⟨z₁, z₃, z₂, z₁₃, z₁₂, z₂₃.symm, by omega, by omega, h, fun v vr h => by rcases oz v vr h with k | k | k <;> simp [k]⟩
    · exact ⟨z₂, z₃, z₁, z₂₃, z₁₂.symm, z₁₃.symm, by omega, by omega, h, fun v vr h => by rcases oz v vr h with k | k | k <;> simp [k]⟩
  obtain ⟨a₁, b₁, le1⟩ := two_units m1
  obtain ⟨a₂, b₂, le2⟩ := two_units m2
  obtain ⟨e, le3⟩ := some_site (G := G) (U := load E q d₃) (by omega)
  obtain ⟨qa₁, ca₁⟩ := load_at (show 1 ≤ load E q d₁ a₁ by have := le1 a₁; simp only [single, ite_true] at this; omega)
  obtain ⟨qb₁, cb₁⟩ := load_at (show 1 ≤ load E q d₁ b₁ by have := le1 b₁; simp only [single, ite_true] at this; omega)
  obtain ⟨qa₂, ca₂⟩ := load_at (show 1 ≤ load E q d₂ a₂ by have := le2 a₂; simp only [single, ite_true] at this; omega)
  obtain ⟨qb₂, cb₂⟩ := load_at (show 1 ≤ load E q d₂ b₂ by have := le2 b₂; simp only [single, ite_true] at this; omega)
  obtain ⟨qe, ce⟩ := load_at le3
  obtain ⟨p1, p2, p3, p4⟩ := H.pick a₁ ca₁
  obtain ⟨q1, q2, q3, q4⟩ := H.pick a₂ ca₂
  obtain ⟨s1, s2, s3, s4⟩ := H.pick e ce
  rw [qa₁] at p3 p4; rw [qa₂] at q3 q4; rw [qe] at s3 s4
  have hb₁ := (F.same H cb₁ ca₁ (qb₁.trans qa₁.symm)) ▸ (H.pick b₁ cb₁).1
  have hb₂ := (F.same H cb₂ ca₂ (qb₂.trans qa₂.symm)) ▸ (H.pick b₂ cb₂).1
  have hx : ∀ {x y dx dy}, 2 ≤ E x → 2 ≤ E y → (q x).2 = dx → (q y).2 = dy → dx ≠ dy → (q x).1 ≠ (q y).1 := fun cx cy qx qy ne k =>
    ne (qx.symm.trans ((canon _ _ cx cy k).trans qy))
  have xy : ∀ {x y dx dy : V}, (q x).2 = dx → (q y).2 = dy → dx ≠ dy → x ≠ y := fun qx qy ne k => ne (qx.symm.trans (k ▸ qy))
  have h₁₂ := hx ca₁ ca₂ qa₁ qa₂ d₁₂
  have h₁₃ := hx ca₁ ce qa₁ qe d₁₃
  have h₂₃ := hx ca₂ ce qa₂ qe d₂₃
  refine ⟨{
    up := up, conn := conn, d₁ := d₁, d₂ := d₂, d₃ := d₃, h₁ := (q a₁).1, h₂ := (q a₂).1, h₃ := (q e).1
    a₁ := a₁, b₁ := b₁, a₂ := a₂, b₂ := b₂, e := e
    d₁r := p4.1, d₂r := q4.1, d₃r := s4.1, d₁₂ := d₁₂, d₁₃ := d₁₃, d₂₃ := d₂₃
    Er := F.root, Ed₁ := p4.2, Ed₂ := q4.2, Ed₃ := s4.2
    odd := fun v vr v1 v2 v3 => (ff.1 v).resolve_left fun z => by
      rcases only v vr z with k | k | k
      · exact v1 k
      · exact v2 k
      · exact v3 k
    Eh₁ := p2, Eh₂ := q2, Eh₃ := s2, h₁₂ := h₁₂, h₁₃ := h₁₃, h₂₃ := h₂₃, hd₁ := p3, hd₂ := q3, hd₃ := s3
    a₁h₁ := p1, b₁h₁ := hb₁, a₂h₂ := q1, b₂h₂ := hb₂, eh₃ := s1
    pairs_le := fun v => by
      have l1 := le1 v; have l2 := le2 v
      have l3 : single e 1 v ≤ load E q d₃ v := by
        by_cases k : v = e
        · subst k; simp only [single, ite_true]; exact le3
        · simp [single, k]
      rw [Tri.single_two, Tri.single_two, Tri.single_two, Tri.single_two, Tri.single_two]
      by_cases c1 : (q v).2 = d₁
      · simp only [load, if_pos c1, if_neg (fun k => d₁₂ (c1.symm.trans k)), if_neg (fun k => d₁₃ (c1.symm.trans k))] at l1 l2 l3; omega
      · by_cases c2 : (q v).2 = d₂
        · simp only [load, if_neg c1, if_pos c2, if_neg (fun k => d₂₃ (c2.symm.trans k))] at l1 l2 l3; omega
        · by_cases c3 : (q v).2 = d₃
          · simp only [load, if_neg c1, if_neg c2, if_pos c3] at l1 l2 l3; omega
          · simp only [load, if_neg c1, if_neg c2, if_neg c3] at l1 l2 l3; omega
    unit_nr := fun v h => F.pair_not_adj_r h
    h₁_nr := F.hub_not_adj_r ca₁ p1 (by omega)
    h₂_nr := F.hub_not_adj_r ca₂ q1 (by omega)
    h₃_nr := F.hub_not_adj_r ce s1 (by omega)
    h₁_nd := ⟨F.hub_not_adj_other_door ca₁ p1 p2 ca₂ q1 q2 q3 q4.1 h₁₂ (xy qa₁ qa₂ d₁₂),
      F.hub_not_adj_other_door ca₁ p1 p2 ce s1 s2 s3 s4.1 h₁₃ (xy qa₁ qe d₁₃)⟩
    h₂_nd := ⟨F.hub_not_adj_other_door ca₂ q1 q2 ca₁ p1 p2 p3 p4.1 h₁₂.symm (xy qa₂ qa₁ d₁₂.symm),
      F.hub_not_adj_other_door ca₂ q1 q2 ce s1 s2 s3 s4.1 h₂₃ (xy qa₂ qe d₂₃)⟩
    h₃_nd := ⟨F.hub_not_adj_other_door ce s1 s2 ca₁ p1 p2 p3 p4.1 h₁₃.symm (xy qe qa₁ d₁₃.symm),
      F.hub_not_adj_other_door ce s1 s2 ca₂ q1 q2 q3 q4.1 h₂₃.symm (xy qe qa₂ d₂₃.symm)⟩ }⟩

/-- `FiveDoors` follows from two wins on every five-pair board of this shape. -/
theorem fiveDoors_of_quint (h : ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V) (E : Board V), Quint G r E → Delivers G E r 2) : FiveDoors := by
  intro V _ G r d k up C E F ff five ev
  obtain ⟨Q⟩ := build_quint up k d F ff five ev
  exact h V G r E Q

end Seven
#print axioms Seven.fiveDoors_of_quint
