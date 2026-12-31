import SevenPileExit
import SevenFan

/-! # One pile is impossible

The price forces an exit that avoids any given odd site. So there are two exits, each behind one
reached neighbour of the pile. Each takes three donor pairs and sends one pebble to the root, and
the two ways to the root can be taken disjoint. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {p : Nat} {x : V}

theorem swap_total (l l' : List V) (f : V → V → Nat) :
    total l (fun a => total l' (fun b => f a b)) = total l' (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => simp only [total_nil]; exact (total_zero_of_all_zero fun _ _ => rfl).symm
  | cons a l ih => simp only [total_cons,ih]; rw [← total_add]

/-- **Weights.** If no site other than `x` and `r` can raise the weight, the weight that reaches `r`
    is at most the weight that leaves `x`. -/
theorem weigh {m : Arcs V} (w : V → Nat) (xr : x ≠ r) (stop : ∀ b, m r b = 0)
    (h : ∀ a, a ≠ r → a ≠ x → total G.verts (fun b => m a b * w b) ≤ into G m a * w a) :
    into G m r * w r ≤ total G.verts (fun b => m x b * w b) := by
  have e1 : total G.verts (fun b => into G m b * w b) =
      total G.verts (fun a => total G.verts (fun b => m a b * w b)) := by
    rw [swap_total]
    refine total_congr (fun b _ => ?_)
    unfold into
    generalize G.verts = l
    induction l with
    | nil => simp only [total_nil,Nat.zero_mul]
    | cons a l ih => simp only [total_cons,Nat.add_mul,ih]
  have e2 : total G.verts (fun a => total G.verts (fun b => m a b * w b)) +
      total G.verts (fun a => if a = r then into G m r * w r else 0) ≤
      total G.verts (fun b => into G m b * w b) +
      total G.verts (fun a => if a = x then total G.verts (fun b => m x b * w b) else 0) := by
    rw [← total_add,← total_add]
    refine total_le_total (fun a _ => ?_)
    by_cases ar : a = r
    · subst ar
      have : total G.verts (fun b => m a b * w b) = 0 :=
        total_zero_of_all_zero fun b _ => by rw [stop b,Nat.zero_mul]
      rw [this,if_pos rfl]; omega
    · rw [if_neg ar]
      by_cases ax : a = x
      · subst ax; rw [if_pos rfl]; omega
      · rw [if_neg ax]; have := h a ar ax; omega
  have e3 := total_ite_eq G.nodup (G.complete r) (into G m r * w r)
  have e4 := total_ite_eq G.nodup (G.complete x) (total G.verts (fun b => m x b * w b))
  omega

theorem weigh_le {m : Arcs V} {w : V → Nat} {a : V} {k : Nat} (h : ∀ b, 0 < m a b → w b ≤ k) :
    total G.verts (fun b => m a b * w b) ≤ outOf G m a * k := by
  unfold outOf
  generalize G.verts = l
  induction l with
  | nil => simp only [total_nil,Nat.zero_mul]; omega
  | cons b l ih =>
    simp only [total_cons,Nat.add_mul]
    have : m a b * w b ≤ m a b * k := by
      by_cases z : 0 < m a b
      · exact Nat.mul_le_mul_left _ (h b z)
      · have : m a b = 0 := by omega
        rw [this]; omega
    omega

/-- Odd, not the pile, not `q`. -/
def Sq (B : Board V) (x q c : V) : Prop := (Od B c ∧ c ≠ x) ∧ c ≠ q

namespace Lone
variable (L : Lone G r A B p x)
include L

/-- **An exit that avoids `q`.** -/
theorem exit_past (d : Within G r) (Bx : B x = 13) (h : p + 7 ≤ mass G B) {q : V} (qx : q ≠ x) :
    ∃ y, y ≠ r ∧ B y % 2 = 0 ∧ Way G (Sq B x q) y x ∧ Way G (Sq B x q) r y := by
  obtain ⟨v,t,a,b0,e⟩ := path_three d L.xr L.far1 (fun _ a => L.far2 a)
  apply Classical.byContradiction
  intro none
  have xr := L.xr
  let C : Board V := fun c => if c = x then 7 else if c = q then 0 else B c
  have split : addBoard (addBoard C (single x 6)) (single q (B q)) = B := by
    funext c
    simp only [C,addBoard,single]
    by_cases cx : c = x
    · subst cx; simp [Bx,Ne.symm qx]
    · by_cases cq : c = q
      · subst cq; simp [cx]
      · simp [cx,cq]
  have big : p ≤ mass G C := by
    have e := mass_add G (addBoard C (single x 6)) (single q (B q))
    have e' := mass_add G C (single x 6)
    rw [split,mass_single] at e
    rw [mass_single] at e'
    have := L.low qx
    omega
  obtain ⟨m,f,src⟩ := sourced_flow (L.s.up C big)
  have Cx : C x = 7 := by simp [C]
  have Co : ∀ c, c ≠ x → c ≠ q → C c = B c := fun c h k => by simp [C,h,k]
  have Cq : C q = 0 := by simp [C,qx]
  have Cle : ∀ c, c ≠ x → C c ≤ 1 := by
    intro c cx
    by_cases cq : c = q
    · rw [cq,Cq]; omega
    · rw [Co c cx cq]; exact L.low cx
  have ix : into G m x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro z
    obtain ⟨u,path,zero⟩ := source_of_into src z
    have o := path.out_pos (G:=G)
    have ur : u ≠ r := fun e => by rw [e,no_out f.stop] at o; omega
    have ux : u ≠ x := fun e => PathTo.irrefl src (by rw [e] at path; exact path)
    have := f.bal u ur; have := Cle u ux; omega
  have ox : outOf G m x ≤ 3 := by have := f.bal x xr; omega
  have hit : 1 ≤ into G m r := by
    have := f.hit; have br := L.s.br
    by_cases rq : r = q
    · rw [rq,Cq] at this; rw [rq]; omega
    · rw [Co r xr.symm rq,br] at this; omega
  -- the three levels
  let S := Sq B x q
  let Zero : V → Prop := fun u => u ≠ r ∧ u ≠ x ∧ C u = 0
  let Top : V → Prop := fun u => u = r ∨ (S u ∧ Way G S r u)
  let Mid : V → Prop := fun u => (Zero u ∧ Way G S r u) ∨
    (S u ∧ ∃ y, Zero y ∧ Way G S r y ∧ Way G S y u)
  letI : DecidablePred Top := fun _ => Classical.propDecidable _
  letI : DecidablePred Mid := fun _ => Classical.propDecidable _
  let w : V → Nat := fun u => if Top u then 4 else if Mid u then 2 else 1
  have w4 : ∀ u, w u ≤ 4 := fun u => by simp only [w]; split <;> (try split) <;> omega
  have w2 : ∀ u, ¬ Top u → w u ≤ 2 := fun u h => by simp only [w,if_neg h]; split <;> omega
  have w1 : ∀ u, ¬ Top u → ¬ Mid u → w u = 1 := fun u h k => by simp only [w,if_neg h,if_neg k]
  have wt : ∀ u, Top u → w u = 4 := fun u h => by simp only [w,if_pos h]
  have wm : ∀ u, Mid u → 2 ≤ w u := fun u h => by simp only [w]; split <;> (try split) <;> first | omega | contradiction
  have toOd : ∀ {c a}, Way G S c a → Way G (Od B) c a := fun w => w.mono fun _ h => h.1.1
  have main := weigh (G:=G) (m:=m) w xr f.stop (by
    intro u ur ux
    have bu := f.bal u ur
    by_cases cu : C u = 0
    · -- a zero site at most doubles
      have zu : Zero u := ⟨ur,ux,cu⟩
      have : ∀ b, 0 < m u b → w b ≤ 2 * w u := by
        intro b mb
        have ab := f.adj u b mb
        by_cases tb : Top b
        · have mu : Mid u := by
            rcases tb with e | ⟨sb,wb⟩
            · exact Or.inl ⟨zu,Way.edge (e ▸ ab)⟩
            · exact Or.inl ⟨zu,Way.step ab sb wb⟩
          have := wm u mu; have := w4 b; omega
        · have := w2 b tb
          have : 1 ≤ w u := by simp only [w]; split <;> (try split) <;> omega
          omega
      have le := weigh_le (G:=G) this
      have : outOf G m u * (2 * w u) = (2 * outOf G m u) * w u := by
        rw [Nat.mul_left_comm,Nat.mul_assoc]
      have : (2 * outOf G m u) * w u ≤ into G m u * w u := Nat.mul_le_mul_right _ (by omega)
      omega
    · -- an odd site keeps the weight
      have uq : u ≠ q := fun e => cu (by rw [e]; exact Cq)
      have c1 := Cle u ux
      have cb := Co u ux uq
      have su : S u := ⟨⟨by unfold Od; omega,ux⟩,uq⟩
      have : ∀ b, 0 < m u b → w b ≤ w u := by
        intro b mb
        have ab := f.adj u b mb
        by_cases tb : Top b
        · have tu : Top u := by
            rcases tb with e | ⟨sb,wb⟩
            · exact Or.inr ⟨su,Way.edge (e ▸ ab)⟩
            · exact Or.inr ⟨su,Way.step ab sb wb⟩
          have := wt u tu; have := w4 b; omega
        · by_cases mb : Mid b
          · have mu : Mid u := by
              rcases mb with ⟨zb,wb⟩ | ⟨sb,y,zy,wy,wb⟩
              · exact Or.inr ⟨su,b,zb,wb,Way.edge ab⟩
              · exact Or.inr ⟨su,y,zy,wy,Way.step ab sb wb⟩
            have := wm u mu; have := w2 b tb; omega
          · have := w1 b tb mb
            have : 1 ≤ w u := by simp only [w]; split <;> (try split) <;> omega
            omega
      have le := weigh_le (G:=G) this
      have : outOf G m u * w u ≤ into G m u * w u := Nat.mul_le_mul_right _ (by omega)
      omega)
  -- the pile only sends weight one
  have low : ∀ b, 0 < m x b → w b ≤ 1 := by
    intro b mb
    have ab := f.adj x b mb
    have bx := (adj_ne ab).symm
    have nt : ¬ Top b := by
      rintro (e | ⟨sb,wb⟩)
      · exact L.far1 (e ▸ ab)
      · exact L.no_way_out (toOd wb) (Or.inr ⟨sb.1.1,Way.edge ab⟩)
    have nm : ¬ Mid b := by
      rintro (⟨zb,wb⟩ | ⟨sb,y,zy,wy,wb⟩)
      · by_cases eb : B b % 2 = 0
        · exact L.no_exit a b0 e ab eb (toOd wb)
        · exact L.no_way_out (toOd wb) (Or.inr ⟨by unfold Od; omega,Way.edge ab⟩)
      · by_cases ey : B y % 2 = 0
        · exact none ⟨y,zy.1,ey,Way.step ab sb wb,wy⟩
        · exact L.no_way_out (toOd wy) (Or.inr ⟨by unfold Od; omega,(Way.step ab sb wb |> toOd)⟩)
    rw [w1 b nt nm]; exact Nat.le_refl 1
  have le := weigh_le (G:=G) low
  rw [wt r (Or.inl rfl)] at main
  omega

omit L in
/-- The last site before the end of a walk. -/
theorem _root_.Seven.Way.last {S : V → Prop} {a b : V} (w : Way G S b a) :
    G.adj a b ∨ ∃ c, S c ∧ Way G S c a ∧ G.adj c b := by
  induction w with
  | edge h => exact Or.inl h
  | @step a c h sc _ ih =>
    rcases ih with q | ⟨e,se,we,q⟩
    · exact Or.inr ⟨c,sc,Way.edge h,q⟩
    · exact Or.inr ⟨e,se,Way.step h sc we,q⟩

omit L in
/-- Five even sites are all of them. -/
theorem _root_.Seven.five_even (five : evenCount G B ≤ 5) {a b c d e u : V} (ha : B a % 2 = 0)
    (hb : B b % 2 = 0) (hc : B c % 2 = 0) (hd : B d % 2 = 0) (he : B e % 2 = 0)
    (hu : B u % 2 = 0) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (bc : b ≠ c)
    (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e := by
  apply Classical.byContradiction
  intro no
  have ua : u ≠ a := fun h => no (Or.inl h)
  have ub : u ≠ b := fun h => no (Or.inr (Or.inl h))
  have uc : u ≠ c := fun h => no (Or.inr (Or.inr (Or.inl h)))
  have ud : u ≠ d := fun h => no (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have ue : u ≠ e := fun h => no (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have le : total G.verts (fun v => (((((if v = a then 1 else 0) + (if v = b then 1 else 0)) +
      (if v = c then 1 else 0)) + (if v = d then 1 else 0)) + (if v = e then 1 else 0)) +
      (if v = u then 1 else 0)) ≤ evenCount G B := by
    refine total_le_total (fun v _ => ?_)
    by_cases h : v = a
    · subst h; simp [*,ua.symm]
    by_cases h : v = b
    · subst h; simp [*,ub.symm]
    by_cases h : v = c
    · subst h; simp [*,uc.symm]
    by_cases h : v = d
    · subst h; simp [*,ud.symm]
    by_cases h : v = e
    · subst h; simp [*,ue.symm]
    by_cases h : v = u
    · subst h; simp [*]
    simp [*]
  simp only [total_add,total_ite_eq G.nodup (G.complete _)] at le
  omega

/-- A pile, two full sites, an empty neighbour of the root. -/
theorem near_exit (Ax : A x = 1) (Bx : B x = 13) {h w y : V} (xh : G.adj x h) (hw : G.adj h w)
    (wy : G.adj w y) (yr : G.adj y r) (fh : A h = 1 ∧ B h = 1) (fw : A w = 1 ∧ B w = 1)
    (fy : A y = 0 ∧ B y = 0) : False := by
  obtain ⟨Ah,Bh⟩ := fh; obtain ⟨Aw,Bw⟩ := fw; obtain ⟨Ay,By⟩ := fy
  have br := L.s.br
  have h1 := L.xr; have h2 := adj_ne xh; have h3 := adj_ne hw; have h4 := adj_ne wy
  have h5 := adj_ne yr
  have h6 : x ≠ w := fun q => by rw [q] at Bx; omega
  have h7 : x ≠ y := fun q => by rw [q] at Bx; omega
  have h8 : h ≠ y := fun q => by rw [q] at Bh; omega
  have h9 : h ≠ r := fun q => by rw [q] at Bh; omega
  have h0 : w ≠ r := fun q => by rw [q] at Bw; omega
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := h8.symm
  have g9 := h9.symm; have g0 := h0.symm
  refine L.s.no (m0:=addArcs (addArcs (addArcs (arc x h 2) (arc h w 2)) (arc w y 2)) (arc y r 1))
    (m1:=addArcs (arc x h 3) (arc h w 1))
    ⟨add_adj (add_adj (add_adj (arc_adj xh) (arc_adj hw)) (arc_adj wy)) (arc_adj yr),
     add_adj (arc_adj xh) (arc_adj hw),
     add_stop (add_stop (add_stop (arc_stop g1) (arc_stop g9)) (arc_stop g0)) (arc_stop g5),
     add_stop (arc_stop g1) (arc_stop g9),?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with k | k
    · subst k; ffin
    rcases Classical.em (c = h) with k | k
    · subst k; ffin
    rcases Classical.em (c = w) with k | k
    · subst k; ffin
    rcases Classical.em (c = y) with k | k
    · subst k; ffin
    ffin
end Lone
end Seven
#print axioms Seven.Lone.exit_past
#print axioms Seven.Lone.near_exit
