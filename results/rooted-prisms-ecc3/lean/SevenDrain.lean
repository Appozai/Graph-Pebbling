import SevenDebt

/-! # No private triple near the root
    `cut_near`: a one-layer win that brings enough to a site `e` within two steps of the root can be replaced by one that
    ends through `e` and uses at most two arcs out of `e`.
    `triple_near`: in a loss at the price, no even site within two steps of the root is the only even neighbour of three odd
    donor pairs, each with at least two pebbles in `A + ⌊B/2⌋`.
    Any graph, any price, any number of pairs, any shape of the other sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Within two steps of the root. -/
def Close (G : Graph V) (r e : V) : Prop := G.adj e r ∨ ∃ d, G.adj e d ∧ G.adj d r

theorem cut_near {C : Board V} {m : Arcs V} (f : Flow G r C m) (src : Sourced G m) {e : V} (er : e ≠ r)
    (near : Close G r e) (much : 4 ≤ C e + into G m e) :
    ∃ m', Flow G r C m' ∧ into G m' e = into G m e ∧ outOf G m' e ≤ 2 ∧ 1 ≤ into G m' r := by
  classical
  let u : Arcs V := upFlow m e
  have le : ∀ a b, u a b ≤ m a b := upFlow_le m e
  have oute : outOf G u e = 0 := total_zero_of_all_zero fun b _ => by
    simp only [u,upFlow]
    by_cases h : b = e ∨ PathTo m b e
    · rw [if_pos h]
      apply Nat.eq_zero_of_not_pos; intro p
      rcases h with q | q
      · rw [q] at p; exact PathTo.irrefl src (.edge p)
      · exact PathTo.irrefl src (.step p q)
    · rw [if_neg h]
  have ine : into G u e = into G m e := by
    unfold into; refine total_congr fun a _ => ?_
    show (if e = e ∨ PathTo m e e then m a e else 0) = m a e
    rw [if_pos (Or.inl rfl)]
  have bal : ∀ v, v ≠ r → 2 * outOf G u v ≤ C v + into G u v := by
    intro v vr
    by_cases z : outOf G u v = 0
    · omega
    obtain ⟨b,hb⟩ := of_out (Nat.pos_of_ne_zero z)
    have p : PathTo m v e := by
      have hm : 0 < m v b := Nat.lt_of_lt_of_le hb (le v b)
      by_cases h : b = e ∨ PathTo m b e
      · rcases h with q | q
        · rw [q] at hm; exact .edge hm
        · exact .step hm q
      · simp only [u,upFlow] at hb; rw [if_neg h] at hb; omega
    have same : into G u v = into G m v := by
      unfold into; refine total_congr fun a _ => ?_
      simp only [u,upFlow]; rw [if_pos (Or.inr p)]
    have := f.bal v vr
    have : outOf G u v ≤ outOf G m v := total_le_total fun b _ => le v b
    omega
  have adj : ∀ a b, 0 < u a b → G.adj a b := fun a b h => f.adj a b (Nat.lt_of_lt_of_le h (le a b))
  have stop : ∀ b, u r b = 0 := fun b => by have := f.stop b; have := le r b; omega
  rcases near with a | ⟨d,a,b⟩
  · refine ⟨addArcs u (oneArc e r),⟨edge_add adj (oneArc_edge a),stop_add stop (oneArc_stop er),?_,?_⟩,?_,?_,?_⟩
    · rw [into_addArcs,into_oneArc,if_pos rfl]; omega
    · intro v vr
      have := bal v vr
      rw [outOf_addArcs,into_addArcs,out_oneArc,into_oneArc,if_neg vr]
      by_cases q : v = e
      · subst q; rw [if_pos rfl]; omega
      · rw [if_neg q]; omega
    · rw [into_addArcs,into_oneArc,if_neg er]; omega
    · rw [outOf_addArcs,out_oneArc,if_pos rfl]; omega
    · rw [into_addArcs,into_oneArc,if_pos rfl]; omega
  · have dr : d ≠ r := fun q => G.irrefl r (by rw [q] at b; exact b)
    have de : e ≠ d := fun q => G.irrefl d (by rw [q] at a; exact a)
    refine ⟨addArcs (addArcs u (addArcs (oneArc e d) (oneArc e d))) (oneArc d r),
      ⟨edge_add (edge_add adj (edge_add (oneArc_edge a) (oneArc_edge a))) (oneArc_edge b),
        stop_add (stop_add stop (stop_add (oneArc_stop er) (oneArc_stop er))) (oneArc_stop dr),?_,?_⟩,?_,?_,?_⟩
    · simp only [into_addArcs,into_oneArc,if_true]; omega
    · intro v vr
      have := bal v vr
      simp only [outOf_addArcs,into_addArcs,out_oneArc,into_oneArc,if_neg vr]
      by_cases q : v = e
      · subst q; simp only [if_true,if_neg de]; omega
      · by_cases q' : v = d
        · subst q'; simp only [if_true,if_neg q]; omega
        · simp only [if_neg q,if_neg q']; omega
    · simp only [into_addArcs,into_oneArc,if_neg er,if_neg de]; omega
    · simp only [outOf_addArcs,out_oneArc,if_true,if_neg de]; omega
    · simp only [into_addArcs,into_oneArc,if_true]; omega

/-- The first outcome of `two_debts` cannot hold for two choices of the reserve. -/
theorem one_common {B : Board V} {x x' z : V} (h : Common G r B x x' z) (h' : Common G r B x z x') : False := by
  obtain ⟨y,yr,oy,a,a',yz,far,rest⟩ := h
  obtain ⟨t,tr,ot,b,b',ty,far',_⟩ := h'
  have q : t ≠ y := fun q => far (q ▸ b')
  have tx : t ≠ x := fun q => G.irrefl x (by rw [q] at b; exact b)
  exact (rest t tr ot tx ty q b').2 b

/-- Three different sites that send to `e`. -/
theorem three_into {m : Arcs V} {e x x' z : V} (n : x ≠ x') (n1 : x ≠ z) (n2 : x' ≠ z) :
    m x e + m x' e + m z e ≤ into G m e := by
  have le : total G.verts (fun u => (if u = x then m x e else 0) + (if u = x' then m x' e else 0) +
      (if u = z then m z e else 0)) ≤ into G m e := by
    refine total_le_total fun u _ => ?_
    by_cases a : u = x
    · subst a; simp only [if_true,if_neg n,if_neg n1]; omega
    by_cases b : u = x'
    · subst b; simp only [if_true,if_neg n.symm,if_neg n2]; omega
    by_cases c : u = z
    · subst c; simp only [if_true,if_neg n1.symm,if_neg n2.symm]; omega
    · simp only [if_neg a,if_neg b,if_neg c]; omega
  rw [total_add,total_add,total_ite_eq G.nodup (G.complete x),total_ite_eq G.nodup (G.complete x'),
    total_ite_eq G.nodup (G.complete z)] at le
  exact le

theorem out_one {m : Arcs V} {x e : V} (to : ∀ b, 0 < m x b → b = e) : outOf G m x = m x e := by
  have : (fun w => m x w) = fun w => if w = e then m x e else 0 := by
    funext w
    by_cases q : w = e
    · rw [if_pos q,q]
    · rw [if_neg q]; exact Nat.eq_zero_of_not_pos (fun h => q (to w h))
  unfold outOf; rw [this,total_ite_eq G.nodup (G.complete e)]

theorem lent_flow {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p) (size : p ≤ mass G A + pairSum G B + 1)
    {x x' z : V} (pz : 2 ≤ B z) : ∃ m, Flow G r (lent A B x x' z) m ∧ Sourced G m := by
  apply sourced_flow
  apply up
  rw [mass_lent pz]; omega

/-- What a drained centre receives. -/
theorem Drains.much {A B : Board V} {m : Arcs V} {e x x' z : V} (d : Drains G r A B m e x x' z) (n : x ≠ x') (n1 : x ≠ z)
    (n2 : x' ≠ z) (dx : 2 ≤ A x + B x / 2) (dx' : 2 ≤ A x' + B x' / 2) (dz : 2 ≤ A z + B z / 2) : 5 ≤ into G m e := by
  have le := three_into (G:=G) (m:=m) (e:=e) n n1 n2
  rw [← out_one (G:=G) d.to,← out_one (G:=G) d.to',← out_one (G:=G) d.toz] at le
  have := d.tx; have := d.tx'; have := d.tz
  omega

theorem triple_common {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p) (size : p ≤ mass G A + pairSum G B + 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (ar : A r = 0) (br : B r = 0) {e x x' z : V} (er : e ≠ r)
    (ee : B e % 2 = 0) (near : Close G r e) (T : Tied G r B e x) (T' : Tied G r B e x') (S : Tied G r B e z)
    (n : x ≠ x') (n1 : x ≠ z) (n2 : x' ≠ z) (dx : 2 ≤ A x + B x / 2) (dx' : 2 ≤ A x' + B x' / 2)
    (dz : 2 ≤ A z + B z / 2) : Common G r B x x' z := by
  obtain ⟨m,f,src⟩ := lent_flow (x:=x) (x':=x') up size (show 2 ≤ B z by have := S.b; omega)
  rcases two_debts bad ar br er ee T T' S n n1 n2 f with c | d
  · exact c
  have many := d.much n n1 n2 dx dx' dz
  obtain ⟨m',f',same,few,_⟩ := cut_near f src er near (by omega)
  rcases two_debts bad ar br er ee T T' S n n1 n2 f' with c | d'
  · exact c
  have := d'.te
  omega

/-- **No private triple near the root.** -/
theorem triple_near {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p) (size : p ≤ mass G A + pairSum G B + 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (ar : A r = 0) (br : B r = 0) {e x x' z : V} (er : e ≠ r)
    (ee : B e % 2 = 0) (near : Close G r e) (T : Tied G r B e x) (T' : Tied G r B e x') (S : Tied G r B e z)
    (n : x ≠ x') (n1 : x ≠ z) (n2 : x' ≠ z) (dx : 2 ≤ A x + B x / 2) (dx' : 2 ≤ A x' + B x' / 2)
    (dz : 2 ≤ A z + B z / 2) : False :=
  one_common (triple_common up size bad ar br er ee near T T' S n n1 n2 dx dx' dz)
    (triple_common up size bad ar br er ee near T S T' n1 n n2.symm dx dz dx')
end Seven
#print axioms Seven.triple_near
