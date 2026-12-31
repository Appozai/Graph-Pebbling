import SevenTwoDone

/-! # Flows of two units, with the root as a sink and in either layer
    `two_unit_arcs`: the arcs. `flow_root`: in the donor layer, where the root may be a sink. `flow_up`: in the root layer.
    `win_rooted`: a root-layer pebble walks to the root. `near_to_e`: units next to `e` move to `e`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- Two units reach the sinks, if no single site cuts the first off them. -/
theorem two_unit_arcs {a b : V} {Pass Sink : V → Prop} {cs : V → Nat} (hs : ∀ v, Sink v → v ≠ a ∧ v ≠ b ∧ 1 ≤ cs v) (wa : ∃ s, Sink s ∧ Way G Pass s a)
    (strong : ∀ z, z ≠ a → ¬ (Sink z ∧ 2 ≤ cs z) → ∃ s, Sink s ∧ s ≠ z ∧ Way G (fun v => Pass v ∧ v ≠ z) s a) (weak : ∃ s, Sink s ∧ Way G Pass s b) :
    ∃ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) ∧ (∀ v, Sink v → ∀ b, m v b = 0) ∧ total G.verts (fun v => if Sink v then into G m v else 0) = 2 ∧
      (∀ v, Sink v → into G m v ≤ cs v) ∧
      ∀ v, ¬ Sink v → outOf G m v ≤ (single a 1 v + single b 1 v) + into G m v ∧ (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0) := by
  rcases menger_cap (G:=G) (fun v => single a 1 v + single b 1 v) cs Pass Sink 2 (fun v k => by
      simp only [single,if_neg (hs v k).1,if_neg (hs v k).2.1]) with ⟨m,madj,mstop,mhit,mcap,mbal⟩ | ⟨R,hR,hlt⟩
  · exact ⟨m,madj,mstop,mhit,mcap,mbal⟩
  · exfalso
    let k : V → Nat := fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sink w then cs w else if Pass w then 1 else 0) else 0
    have kk : ∀ {z}, ¬ R z → (∃ u, R u ∧ G.adj u z) → (Sink z ∨ Pass z) → 1 ≤ k z := fun {z} nz ez w => by
      simp only [k]; rw [if_pos ⟨nz,ez⟩]
      by_cases s : Sink z
      · rw [if_pos s]; exact (hs z s).2.2
      · rw [if_neg s,if_pos (w.resolve_left s)]; exact Nat.le_refl _
    have one : ∀ z, k z ≤ total G.verts k := fun z => le_total_of_mem (f:=k) (G.complete z)
    have same : total G.verts k = total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sink w then cs w else if Pass w then 1 else 0) else 0) := rfl
    have supA : ¬ R a → 1 + (if a = b then 1 else 0) ≤ total G.verts (fun v => if ¬ R v then single a 1 v + single b 1 v else 0) := fun ra => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then single a 1 v + single b 1 v else 0) (G.complete a)
      rw [if_pos ra] at h
      simp only [single,if_true] at h ⊢; exact h
    by_cases ra : R a
    · have exit : ∀ {z}, z ≠ a → ¬ (Sink z ∧ 2 ≤ cs z) → ∃ z', ¬ R z' ∧ (∃ u, R u ∧ G.adj u z') ∧ (Sink z' ∨ Pass z') ∧ z' ≠ z := fun {z} za big => by
        obtain ⟨s,ss,sz,w⟩ := strong z za big
        obtain ⟨z',n,h,ex⟩ := way_exit (fun q => hR s q ss) ra w
        rcases h with h | h
        · exact ⟨z',n,ex,.inl (h ▸ ss),h ▸ sz⟩
        · exact ⟨z',n,ex,.inr h.1,h.2⟩
      obtain ⟨z1,n1,x1,c1⟩ : ∃ z', ¬ R z' ∧ (∃ u, R u ∧ G.adj u z') ∧ (Sink z' ∨ Pass z') := by
        obtain ⟨s,ss,w⟩ := wa
        obtain ⟨z',n,h,ex⟩ := way_exit (fun q => hR s q ss) ra w
        exact ⟨z',n,ex,h.imp (fun q : z' = s => (q ▸ ss : Sink z')) id⟩
      have k1 := kk n1 x1 c1
      by_cases big : Sink z1 ∧ 2 ≤ cs z1
      · have : 2 ≤ k z1 := by simp only [k]; rw [if_pos ⟨n1,x1⟩,if_pos big.1]; exact big.2
        have := one z1; omega
      · obtain ⟨z2,n2,x2,c2,n21⟩ := exit (fun q => n1 (by rw [q]; exact ra)) big
        have := kk n2 x2 c2
        have := pay_two (G:=G) (k:=k) n21
        omega
    · have sa := supA ra
      by_cases rb : R b
      · obtain ⟨s,ss,w⟩ := weak
        obtain ⟨z',n,h,ex⟩ := way_exit (fun q => hR s q ss) rb w
        have := kk n ex (h.imp (fun q : z' = s => (q ▸ ss : Sink z')) id)
        have := one z'
        omega
      · by_cases ab : a = b
        · rw [if_pos ab] at sa; omega
        · have h := total_le_total (xs:=G.verts) (f:=fun v => (if v = a then 1 else 0) + if v = b then 1 else 0)
            (g:=fun v => if ¬ R v then single a 1 v + single b 1 v else 0) fun v _ => by
              by_cases va : v = a
              · subst va; rw [if_pos ra]; exact Nat.le_refl _
              · by_cases vb : v = b
                · subst vb; rw [if_pos rb]; exact Nat.le_refl _
                · rw [if_neg va,if_neg vb]; exact Nat.zero_le _
          rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at h
          omega

open Classical in
/-- `flow_two` with the root allowed as a sink. -/
theorem flow_root (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {a b : V} {Pass Sink : V → Prop} {cs : V → Nat}
    (units : ∀ v, single a 1 v + single b 1 v ≤ B v / 2) (hP : ∀ v, Pass v → B v % 2 = 1) (hs : ∀ v, Sink v → v ≠ a ∧ v ≠ b ∧ 1 ≤ cs v)
    (br : B r = 0) (wa : ∃ s, Sink s ∧ Way G Pass s a)
    (strong : ∀ z, z ≠ a → ¬ (Sink z ∧ 2 ≤ cs z) → ∃ s, Sink s ∧ s ≠ z ∧ Way G (fun v => Pass v ∧ v ≠ z) s a) (weak : ∃ s, Sink s ∧ Way G Pass s b) :
    ∃ (B' : Board V) (i : V → Nat), ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧ (∀ v, ¬ Sink v → B v / 2 ≤ B' v / 2 + single a 1 v + single b 1 v) ∧
      (∀ v, ¬ Pass v → ¬ Sink v → v ≠ a → v ≠ b → B' v = B v) ∧ (∀ v, Sink v → i v ≤ cs v ∧ B' v = B v + i v) ∧
      total G.verts (fun v => if Sink v then i v else 0) = 2 := by
  obtain ⟨m,madj,mstop,mhit,mcap,mbal⟩ := two_unit_arcs hs wa strong weak
  have os : ∀ v, Sink v → outOf G m v = 0 := fun v k => total_zero_of_all_zero fun b _ => mstop v k b
  have hE : ∀ v, 2 * outOf G m v ≤ B v + into G m v := fun v => by
    by_cases k : Sink v
    · rw [os v k]; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v k
      have := units v
      by_cases p : Pass v
      · have := b2 p; have := hP v p; omega
      · have := b3 p; omega
  refine ⟨fun v => B v + into G m v - 2 * outOf G m v,fun v => into G m v,?_,fun v k => ?_,fun v p k va vb => ?_,fun v k => ⟨mcap v k,?_⟩,mhit⟩
  · refine flow_loss (l0:=fun _ _ => 0) bad (fun _ _ h => absurd h (Nat.lt_irrefl 0)) madj (fun _ => rfl) (fun b => ?_)
      (fun v => by rw [out_blank,into_blank]; omega) (fun v => by have := hE v; omega)
    by_cases rs : Sink r
    · exact mstop r rs b
    · have b0 := mbal r rs
      have := b0.1; have := b0.2.2 (fun p => by have := hP r p; rw [br] at this; omega); have := units r; have := le_out (G:=G) m r b
      omega
  · obtain ⟨b1,b2,b3⟩ := mbal v k
    dsimp only
    by_cases p : Pass v
    · have := b2 p; have := hP v p; omega
    · have := b3 p; omega
  · obtain ⟨b1,b2,b3⟩ := mbal v k
    have := b3 p
    simp only [single,if_neg va,if_neg vb] at b1
    dsimp only; omega
  · dsimp only; rw [os v k]; omega

open Classical in
/-- The same in the root layer. -/
theorem flow_up (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {a b : V} {Pass Sink : V → Prop} {cs : V → Nat}
    (units : ∀ v, 2 * (single a 1 v + single b 1 v) ≤ A v) (hP : ∀ v, Pass v → 2 * (single a 1 v + single b 1 v) + 1 ≤ A v) (hs : ∀ v, Sink v → v ≠ a ∧ v ≠ b ∧ 1 ≤ cs v)
    (ar : A r = 0) (wa : ∃ s, Sink s ∧ Way G Pass s a)
    (strong : ∀ z, z ≠ a → ¬ (Sink z ∧ 2 ≤ cs z) → ∃ s, Sink s ∧ s ≠ z ∧ Way G (fun v => Pass v ∧ v ≠ z) s a) (weak : ∃ s, Sink s ∧ Way G Pass s b) :
    ∃ (A' : Board V) (i : V → Nat), ¬ Solves (Cart G K2Graph) (two A' B) (r,0) ∧
      (∀ v, ¬ Pass v → ¬ Sink v → v ≠ a → v ≠ b → A' v = A v) ∧ (∀ v, Sink v → i v ≤ cs v ∧ A' v = A v + i v) ∧
      total G.verts (fun v => if Sink v then i v else 0) = 2 := by
  obtain ⟨m,madj,mstop,mhit,mcap,mbal⟩ := two_unit_arcs hs wa strong weak
  have os : ∀ v, Sink v → outOf G m v = 0 := fun v k => total_zero_of_all_zero fun b _ => mstop v k b
  have hE : ∀ v, 2 * outOf G m v ≤ A v + into G m v := fun v => by
    by_cases k : Sink v
    · rw [os v k]; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v k
      have := units v
      by_cases p : Pass v
      · have := b2 p; have := hP v p; omega
      · have := b3 p; omega
  refine ⟨fun v => A v + into G m v - 2 * outOf G m v,fun v => into G m v,?_,fun v p k va vb => ?_,fun v k => ⟨mcap v k,?_⟩,mhit⟩
  · refine flow_loss (l1:=fun _ _ => 0) bad madj (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun b => ?_) (fun _ => rfl)
      (fun v => by have := hE v; omega) (fun v => by rw [out_blank,into_blank]; omega)
    by_cases rs : Sink r
    · exact mstop r rs b
    · have b0 := mbal r rs
      have := b0.1; have := b0.2.2 (fun p => by have := hP r p; omega); have := units r; have := le_out (G:=G) m r b
      omega
  · obtain ⟨b1,b2,b3⟩ := mbal v k
    have := b3 p
    simp only [single,if_neg va,if_neg vb] at b1
    dsimp only; omega
  · dsimp only; rw [os v k]; omega

/-- A walk does not need its start again. -/
theorem way_off_end {S : V → Prop} {b a : V} (w : Way G S b a) : Way G (fun v => S v ∧ ¬ v = a) b a := ((FarCtx.meet_at a w.rev).elim id id).rev

/-- A root-layer pebble walks to the root. -/
theorem win_rooted (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {w : V → Nat} (lift : ∀ v, 2 * w v ≤ B v) {s : V} (start : 2 ≤ A s + w s) (sr : s ≠ r)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v + w v) (nr : ¬ S r) (way : Way G S r s) : False := by
  have l1 := lifts bad lift
  obtain ⟨P,hP,l2⟩ := push0 l1 (S:=S) (fun v k => hS v k) nr sr sr start way
  refine l2 (done0 ?_)
  have p : ¬ P r := fun k => (hP r k).2.2 rfl
  simp only [sent,if_neg sr.symm,if_true,if_neg p]; omega

/-- `push_unit` for any count at the root. -/
theorem push_any (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {S : V → Prop} (odd : ∀ v, S v → B v % 2 = 1) (nr : ¬ S r) {x w : V}
    (xr : x ≠ r) (xw : x ≠ w) (px : 2 ≤ B x) (way : Way G S w x) :
    ∃ B' : Board V, ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧ B' x = B x - 2 ∧ B' w = B w + 1 ∧ (∀ v, v ≠ x → B v / 2 ≤ B' v / 2) ∧
      (∀ v, v ≠ x → v ≠ w → ¬ S v → B' v = B v) := by
  obtain ⟨P,hP,l⟩ := push1 bad (fun v k => by have := odd v k; omega) nr xw xr px way
  refine ⟨_,l,by simp only [sent,if_true],by simp only [sent,if_neg xw.symm,if_true],fun v vx => ?_,fun v vx vw ns => ?_⟩
  · simp only [sent,if_neg vx]
    by_cases vw : v = w
    · rw [if_pos vw]; omega
    · rw [if_neg vw]
      by_cases p : P v
      · have := odd v (hP v p).1; rw [if_pos p]; omega
      · rw [if_neg p]; exact Nat.le_refl _
  · simp only [sent,if_neg vx,if_neg vw,if_neg fun p => ns (hP v p).1]

open Classical in
/-- `k` units next to `e` move to `e`. -/
theorem near_to_e {e : V} {F : V → Prop} (hF : ∀ t, F t → G.adj t e) : ∀ (k : Nat) {B : Board V}, ¬ Solves (Cart G K2Graph) (two A B) (r,0) →
    k ≤ total G.verts (fun t => if F t then B t / 2 else 0) →
    ∃ B' : Board V, ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧ B' e = B e + k ∧ (∀ v, v ≠ e → B' v % 2 = B v % 2) ∧ (∀ v, v ≠ e → ¬ F v → B' v = B v) ∧
      total G.verts (fun t => if F t then B t / 2 else 0) ≤ total G.verts (fun t => if F t then B' t / 2 else 0) + k
  | 0, B, bad, _ => ⟨B,bad,rfl,fun _ _ => rfl,fun _ _ _ => rfl,Nat.le_refl _⟩
  | k+1, B, bad, h => by
    obtain ⟨t,ft,pt⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun v => B v / 2) (by omega)
    have te := hF t ft
    have te' : t ≠ e := adj_ne te
    have l1 : ¬ Solves (Cart G K2Graph) (two A (hop B t e)) (r,0) := fun q => bad (hop1 te (by omega) q)
    have ht : hop B t e t = B t - 2 := by simp only [hop,if_true]
    have he : hop B t e e = B e + 1 := by simp only [hop,if_neg te'.symm,if_true]
    have ho : ∀ v, v ≠ t → v ≠ e → hop B t e v = B v := fun v a b => by simp only [hop,if_neg a,if_neg b]
    have le := near_left1 (G:=G) (F:=F) (u:=fun v => B v / 2) (v:=fun v => hop B t e v / 2) (a:=t) fun v fv => by
      by_cases vt : v = t
      · have : single t 1 v = 1 := if_pos vt
        rw [vt] at this ⊢; rw [ht]; omega
      · rw [ho v vt (adj_ne (hF v fv))]; omega
    obtain ⟨B',l,b1,b2,b3,b4⟩ := near_to_e hF k l1 (by omega)
    refine ⟨B',l,by rw [b1,he]; omega,fun v ve => ?_,fun v ve nf => ?_,by omega⟩
    · rw [b2 v ve]
      by_cases vt : v = t
      · rw [vt,ht]; omega
      · rw [ho v vt ve]
    · rw [b3 v ve nf]; exact ho v (fun q => nf (q ▸ ft)) ve

open Classical in
/-- One pebble at `g`, four units next to `e`, and a road from `e` to the root. -/
theorem lane_g (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {e g : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) {F : V → Prop}
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r) (four : 4 ≤ total G.verts (fun t => if F t then B t / 2 else 0)) {S : V → Prop}
    (odd : ∀ v, S v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ g) (way : Way G S r e) (Bg : 1 ≤ B g) : False := by
  have eg' : e ≠ g := adj_ne eg
  obtain ⟨B1,l1,b1,o1,s1,n1⟩ := near_to_e (r:=r) (fun t k => (hF t k).1) 2 bad (by omega)
  have l2 : ¬ Solves (Cart G K2Graph) (two A (hop B1 e g)) (r,0) := fun q => l1 (hop1 eg (by omega) q)
  have ho : ∀ v, v ≠ e → v ≠ g → hop B1 e g v = B1 v := fun v a b => by simp only [hop,if_neg a,if_neg b]
  have g1 : B1 g = B g := s1 g eg'.symm fun k => (hF g k).2.1 rfl
  refine lane_finish l2 (by rw [ho r er.symm (adj_ne gr).symm,s1 r er.symm fun k => (hF r k).2.2 rfl]; exact br) er gr eg' (F:=F) hF ?_ (S:=S)
    (fun v k => ⟨?_,(odd v k).2⟩) way (by simp only [hop,if_neg eg'.symm,if_true]; omega)
  · have := near_left0 (G:=G) (F:=F) (u:=fun v => B1 v / 2) (v:=fun v => hop B1 e g v / 2) fun v k => by
      rw [ho v (adj_ne (hF v k).1) (hF v k).2.1]; exact Nat.le_refl _
    omega
  · have o := odd v k
    rw [ho v o.2.1 o.2.2,o1 v o.2.1]; exact o.1

open Classical in
/-- One pebble at the root, one at `g`, and two units next to `e`. -/
theorem finish_rg (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {e g : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) {F : V → Prop}
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r) (two' : 2 ≤ total G.verts (fun t => if F t then B t / 2 else 0)) (Br : 1 ≤ B r) (Bg : 1 ≤ B g) : False := by
  have eg' : e ≠ g := adj_ne eg
  have gr' : g ≠ r := adj_ne gr
  obtain ⟨B1,l1,b1,o1,s1,n1⟩ := near_to_e (r:=r) (fun t k => (hF t k).1) 2 bad (by omega)
  have g1 : B1 g = B g := s1 g eg'.symm fun k => (hF g k).2.1 rfl
  have r1 : B1 r = B r := s1 r er.symm fun k => (hF r k).2.2 rfl
  refine l1 (hop1 eg (by omega) (hop1 gr ?_ (done1 ?_)))
  · simp only [hop,if_neg eg'.symm,if_true]; omega
  · simp only [hop,if_neg gr'.symm,if_neg er.symm,if_true]; omega
end Seven
#print axioms Seven.flow_root
#print axioms Seven.flow_up
#print axioms Seven.win_rooted
#print axioms Seven.lane_g
#print axioms Seven.finish_rg
