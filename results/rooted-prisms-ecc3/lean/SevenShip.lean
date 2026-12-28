import SevenGateShut

/-! # Donor-layer shipping, in one lemma
    `Lo`: the two-layer board does not win. `ship`: `k` units go to one target `s` through open sites, or a region holding a unit is cut off by fewer than `k`
    sites. `hopOn`: `m` pairs step along one edge. `Op r l`: the sites off the root and off the list `l`. `gate_list`: the common gate for a list of at most five.
    `two_way`: two-connectedness as a walk. `ship_two`: two sources and the root. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A D : Board V}

/-- The board `A` in the root layer and `D` in the donor layer does not win. -/
def Lo (G : Graph V) (r : V) (A D : Board V) : Prop := ¬ Solves (Cart G K2Graph) (two A D) (r,0)

theorem Lo.low (h : Lo G r A D) : D r ≤ 1 := Nat.le_of_not_lt fun q => h (done1 q)

theorem Lo.mono {D' : Board V} (h : Lo G r A D) (le : ∀ v, D' v ≤ D v) : Lo G r A D' :=
  flow_loss (l0:=fun _ _ => 0) (l1:=fun _ _ => 0) h (fun _ _ k => absurd k (Nat.lt_irrefl 0)) (fun _ _ k => absurd k (Nat.lt_irrefl 0)) (fun _ => rfl) (fun _ => rfl)
    (fun v => by rw [out_blank,into_blank]; omega) (fun v => by rw [out_blank,into_blank]; have := le v; omega)

/-- `m` pairs step along one edge. -/
theorem hopOn (h : Lo G r A D) {a b : V} (ab : G.adj a b) (ar : a ≠ r) (m : Nat) (le : 2 * m ≤ D a) :
    Lo G r A (fun v => if v = b then D b + m else if v = a then D a - 2 * m else D v) := by
  have ne : a ≠ b := adj_ne ab
  refine flow_loss (l0:=fun _ _ => 0) (l1:=copies m a b) h (fun _ _ k => absurd k (Nat.lt_irrefl 0)) (fun a b k => copies_adj ab k) (fun _ => rfl) (copies_stop ar)
    (fun v => by rw [out_blank,into_blank]; omega) (fun v => ?_)
  rw [out_copies,into_copies]
  by_cases vb : v = b
  · subst vb; rw [if_pos rfl,if_neg ne.symm,if_pos rfl]; omega
  · by_cases va : v = a
    · subst va; rw [if_neg vb,if_pos rfl,if_pos rfl,if_neg vb]; omega
    · rw [if_neg vb,if_neg va,if_neg va,if_neg vb]; omega

open Classical in
/-- **Shipping.** -/
theorem ship (bad : Lo G r A D) {Pass : V → Prop} {sup : V → Nat} {s : V} (nr : ¬ Pass r) (sr : sup r = 0) (ps : ¬ Pass s) (ss : sup s = 0)
    (h1 : ∀ v, 2 * sup v ≤ D v) (h2 : ∀ v, Pass v → 2 * sup v + 1 ≤ D v) (k : Nat) :
    (∃ D', Lo G r A D' ∧ D s + k ≤ D' s ∧ (∀ v, v ≠ s → ¬ Pass v → D v ≤ D' v + 2 * sup v) ∧ ∀ v, v ≠ s → D v ≤ D' v + 2 * sup v + 1) ∨
    (∃ R D0 : V → Prop, ¬ R s ∧ (∀ v, D0 v → Pass v ∧ ¬ R v) ∧ (∀ x, R x → ¬ Way G (fun v => Pass v ∧ ¬ D0 v) s x) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) + sites G D0 < k) := by
  obtain ⟨Sk,hS⟩ : ∃ Sk : V → Prop, ∀ v, Sk v ↔ v = s := ⟨_,fun _ => Iff.rfl⟩
  have sk : Sk s := (hS s).2 rfl
  rcases menger_cap (G:=G) sup (fun _ => k) Pass Sk k (fun v e => by rw [(hS v).1 e]; exact ss) with ⟨m,madj,mstop,mhit,mcap,mbal⟩ | ⟨R,hR,hlt⟩
  · left
    have os : outOf G m s = 0 := total_zero_of_all_zero fun b _ => mstop s sk b
    have is : into G m s = k := by
      rw [← mhit,← total_ite_eq G.nodup (G.complete s) (into G m s)]
      refine total_congr fun v _ => ?_
      by_cases vs : v = s
      · rw [if_pos vs,if_pos ((hS v).2 vs),vs]
      · rw [if_neg vs,if_neg fun q => vs ((hS v).1 q)]
    refine ⟨fun v => D v + into G m v - 2 * outOf G m v,?_,by dsimp only; rw [os,is]; omega,fun v vs p => ?_,fun v vs => ?_⟩
    · refine flow_loss (l0:=fun _ _ => 0) bad (fun _ _ h => absurd h (Nat.lt_irrefl 0)) madj (fun _ => rfl) (fun b => ?_)
        (fun v => by rw [out_blank,into_blank]; omega) (fun v => ?_)
      · by_cases rs : r = s
        · exact mstop r ((hS r).2 rs) b
        · have b0 := mbal r fun q => rs ((hS r).1 q)
          have := b0.1; have := b0.2.2 nr; have := le_out (G:=G) m r b; omega
      · by_cases vs : v = s
        · subst vs; rw [os]; omega
        · obtain ⟨b1,b2,b3⟩ := mbal v fun q => vs ((hS v).1 q)
          have := h1 v
          by_cases p : Pass v
          · have := b2 p; have := h2 v p; omega
          · have := b3 p; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v fun q => vs ((hS v).1 q)
      have := b3 p; dsimp only; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v fun q => vs ((hS v).1 q)
      by_cases p : Pass v
      · have := b2 p; dsimp only; omega
      · have := b3 p; dsimp only; omega
  · right
    obtain ⟨D0,hD⟩ : ∃ D0 : V → Prop, ∀ v, D0 v ↔ ¬ R v ∧ (∃ u, R u ∧ G.adj u v) ∧ Pass v := ⟨_,fun _ => Iff.rfl⟩
    have nadj : ∀ u, R u → ¬ G.adj u s := fun u ru us => by
      have := le_total_of_mem (f:=fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sk w then k else if Pass w then 1 else 0) else 0) (G.complete s)
      rw [if_pos ⟨fun q => hR s q sk,u,ru,us⟩,if_pos sk] at this; omega
    refine ⟨R,D0,fun q => hR s q sk,fun v d => ⟨((hD v).1 d).2.2,((hD v).1 d).1⟩,fun x rx w => ?_,?_⟩
    · obtain ⟨z,nz,h,u,ru,uz⟩ := way_exit (fun q => hR s q sk) rx w
      rcases h with h | h
      · subst h; exact nadj u ru uz
      · exact h.2 ((hD z).2 ⟨nz,⟨u,ru,uz⟩,h.1⟩)
    · have : sites G D0 ≤ total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sk w then k else if Pass w then 1 else 0) else 0) := by
        unfold sites
        refine total_le_total fun v _ => ?_
        by_cases d : D0 v
        · obtain ⟨a,b,c⟩ := (hD v).1 d
          rw [if_pos d,if_pos ⟨a,b⟩,if_neg (fun e => ps ((hS v).1 e ▸ c)),if_pos c]; exact Nat.le_refl _
        · rw [if_neg d]; exact Nat.zero_le _
      omega

/-- The sites off the root and off a list. -/
def Op (r : V) (l : List V) (v : V) : Prop := v ≠ r ∧ v ∉ l

theorem Op.sub {l l' : List V} {a b : V} (h : ∀ v, v ∈ l' → v ∈ l) (w : Way G (Op r l) b a) : Way G (Op r l') b a :=
  w.mono fun v k => ⟨k.1,fun q => k.2 (h v q)⟩

theorem sites_list : ∀ l : List V, sites G (fun v => v ∈ l) ≤ l.length
  | [] => by
    have : sites G (fun v => v ∈ ([] : List V)) = 0 := by
      classical
      unfold sites; exact total_zero_of_all_zero fun v _ => by simp
    omega
  | a :: l => by
    classical
    have ih := sites_list l
    have : sites G (fun v => v ∈ a :: l) ≤ 1 + sites G (fun v => v ∈ l) := by
      rw [sites_drop (G:=G) (p:=fun v => v ∈ a :: l) (a:=a) (by simp)]
      exact Nat.add_le_add_left (sites_mono fun v h => by
        rcases List.mem_cons.1 h.1 with q | q
        · exact absurd q h.2
        · exact q) 1
    simp only [List.length_cons]; omega

/-- Split a walk at the first visit of `f`. -/
theorem way_split {S : V → Prop} {a b : V} (f : V) (w : Way G S b a) :
    Way G (fun c => S c ∧ ¬ c = f) b a ∨ Way G (fun c => S c ∧ ¬ c = f) f a := by
  rcases w.meet (P:=fun v => v = f) with q | ⟨y,yf,q⟩
  · exact .inl q
  · have k := yf.symm; subst k; exact .inr q

/-- **The common gate for a list.** -/
theorem gate_list (up : HasRootedUpper G r 1 G.order) {l : List V} (len : l.length ≤ 5) (rl : r ∉ l) {x : V} (xr : x ≠ r) (xl : x ∉ l) :
    Way G (Op r l) r x ∨ ∃ z ∈ l, Way G (Op r l) z x ∧ Way G (Op r l) r z := by
  have s := sites_list (G:=G) l
  have fix : ∀ {a b}, Way G (fun v => (¬ v ∈ l) ∧ ¬ v = r) b a → Way G (Op r l) b a := fun w => w.mono fun v k => ⟨k.2,k.1⟩
  rcases common_gate up (Z:=fun v => v ∈ l) rl xr xl (by omega) with w | ⟨z,zl,w,w'⟩
  · exact .inl ((way_split r w).elim fix fix)
  · rcases way_split r w with q | q
    · exact .inr ⟨z,zl,fix q,(way_split r w').elim fix fix⟩
    · exact .inl (fix q)

/-- Two-connectedness as a walk. -/
theorem two_way (k : IsKConnected G 2) {d x : V} (dr : d ≠ r) (xr : x ≠ r) (xd : x ≠ d) : Way G (Op r [d]) r x := by
  apply Classical.byContradiction; intro no
  obtain ⟨u,v,xu,nv,uv,vd,_⟩ := cutless_of_two (r:=r) k (fun v => v = x ∨ (Op r [d] v ∧ Way G (Op r [d]) v x)) d dr ⟨x,.inl rfl⟩
    (fun h => h.elim (fun e => xr e.symm) fun h => h.1.1 rfl) (fun _ _ h => h)
  have w : Way G (Op r [d]) v x := xu.elim (fun e => .edge (e ▸ uv)) fun h => h.2.snoc h.1 uv
  by_cases vr : v = r
  · subst vr; exact no w
  · exact nv (.inr ⟨⟨vr,by simpa using vd⟩,w⟩)

/-- **Two sources and the root.** If the board loses, one site cuts both off. -/
theorem ship_two (bad : Lo G r A D) {Pass : V → Prop} {a b : V} (ab : a ≠ b) (nr : ¬ Pass r) (ar : a ≠ r) (br : b ≠ r)
    (ha : 2 ≤ D a) (hb : 2 ≤ D b) (pa : Pass a → 3 ≤ D a) (pb : Pass b → 3 ≤ D b) (hp : ∀ v, Pass v → 1 ≤ D v) :
    ∃ d, (a = d ∨ ¬ Way G (fun v => Pass v ∧ v ≠ d) r a) ∧ (b = d ∨ ¬ Way G (fun v => Pass v ∧ v ≠ d) r b) := by
  classical
  let sup : V → Nat := fun v => if v = a then 1 else if v = b then 1 else 0
  have sa : sup a = 1 := if_pos rfl
  have sb : sup b = 1 := by simp only [sup,if_neg ab.symm,if_true]
  have so : ∀ v, v ≠ a → v ≠ b → sup v = 0 := fun v h k => by simp only [sup,if_neg h,if_neg k]
  rcases ship bad (Pass:=Pass) (sup:=sup) (s:=r) nr (so r ar.symm br.symm) nr (so r ar.symm br.symm)
    (fun v => by
      by_cases va : v = a
      · subst va; rw [sa]; exact ha
      · by_cases vb : v = b
        · subst vb; rw [sb]; exact hb
        · rw [so v va vb]; omega)
    (fun v p => by
      by_cases va : v = a
      · subst va; rw [sa]; exact pa p
      · by_cases vb : v = b
        · subst vb; rw [sb]; exact pb p
        · rw [so v va vb]; exact hp v p) 2 with ⟨D',l,h,_⟩ | ⟨R,D0,_,hD,cut,cost⟩
  · have := l.low; omega
  · have le : ∀ v, (if ¬ R v then sup v else 0) ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun v =>
      le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete v)
    have empty : sites G D0 = 0 → ∀ v, ¬ D0 v := fun z v d => by have := sites_drop (G:=G) d; omega
    by_cases ra : R a
    · by_cases rb : R b
      · by_cases e : ∃ d, D0 d
        · obtain ⟨d,hd⟩ := e
          have uniq : ∀ v, D0 v → v = d := fun v hv => Classical.byContradiction fun ne => by
            have := sites_drop (G:=G) hd
            have := sites_drop (G:=G) (p:=fun v => D0 v ∧ v ≠ d) ⟨hv,ne⟩
            omega
          have k : ∀ {x}, Way G (fun v => Pass v ∧ v ≠ d) r x → Way G (fun v => Pass v ∧ ¬ D0 v) r x := fun w => w.mono fun v h => ⟨h.1,fun q => h.2 (uniq v q)⟩
          exact ⟨d,.inr fun w => cut a ra (k w),.inr fun w => cut b rb (k w)⟩
        · have k : ∀ {x}, Way G (fun v => Pass v ∧ v ≠ a) r x → Way G (fun v => Pass v ∧ ¬ D0 v) r x := fun w => w.mono fun v h => ⟨h.1,fun q => e ⟨v,q⟩⟩
          exact ⟨a,.inl rfl,.inr fun w => cut b rb (k w)⟩
      · have := le b; rw [if_pos rb,sb] at this
        exact ⟨b,.inr fun w => cut a ra (w.mono fun v h => ⟨h.1,empty (by omega) v⟩),.inl rfl⟩
    · have la := le a; rw [if_pos ra,sa] at la
      by_cases rb : R b
      · exact ⟨a,.inl rfl,.inr fun w => cut b rb (w.mono fun v h => ⟨h.1,empty (by omega) v⟩)⟩
      · exfalso
        have h := total_le_total (xs:=G.verts) (f:=fun v => (if v = a then 1 else 0) + if v = b then 1 else 0)
            (g:=fun v => if ¬ R v then sup v else 0) fun v _ => by
              by_cases va : v = a
              · subst va; rw [if_pos ra,sa,if_pos rfl,if_neg ab]; exact Nat.le_refl _
              · by_cases vb : v = b
                · subst vb; rw [if_pos rb,sb,if_pos rfl,if_neg va]; exact Nat.le_refl _
                · rw [if_neg va,if_neg vb]; exact Nat.zero_le _
        rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at h
        omega
end Seven
#print axioms Seven.ship
#print axioms Seven.ship_two
#print axioms Seven.gate_list
