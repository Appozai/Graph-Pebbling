import SevenLawNet

/-! # Settling a board at distance two

Every pair farther than two from `r` is sent to a chosen neighbour at distance two. If no win
costs eight or less, the settled board has at most three pebbles on each such site, and a site
with two or more owns a private empty neighbour of the root. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Distance exactly two. -/
def Mid (G : Graph V) (r v : V) : Prop := v ≠ r ∧ ¬ G.adj v r ∧ ∃ w, G.adj v w ∧ G.adj w r
/-- Farther than two. -/
def Outer (G : Graph V) (r v : V) : Prop := v ≠ r ∧ ¬ G.adj v r ∧ ¬ ∃ w, G.adj v w ∧ G.adj w r

theorem outer_nbr (d : Within G r) {x : V} (h : Outer G r x) : ∃ y, G.adj x y ∧ Mid G r y := by
  obtain ⟨k,l,w⟩ := d x
  obtain ⟨xr,no1,no2⟩ := h
  cases w with
  | refl => exact absurd rfl xr
  | step a w =>
    cases w with
    | refl => exact absurd a no1
    | step b w =>
      cases w with
      | refl => exact absurd ⟨_,a,b⟩ no2
      | step c w =>
        cases w with
        | refl =>
          exact ⟨_,a,fun e => no1 (e ▸ a),fun e => no2 ⟨_,a,e⟩,_,b,c⟩
        | step _ _ => omega

/-- `k` pairs move along one edge. -/
theorem haul {u v : V} (e : G.adj u v) : ∀ (k : Nat) (B : Board V), 2*k ≤ B u →
    Reach G B (fun w => if w = u then B u - 2*k else if w = v then B v + k else B w) := by
  have uv : u ≠ v := fun h => G.irrefl _ (h ▸ e)
  intro k
  induction k with
  | zero =>
    intro B _
    have : (fun w => if w = u then B u - 2*0 else if w = v then B v + 0 else B w) = B := by
      funext w; by_cases a : w = u
      · subst a; simp
      · by_cases b : w = v
        · subst b; simp [a]
        · simp [a,b]
    rw [this]; exact .refl _
  | succ k ih =>
    intro B h
    refine .tail (ih B (by omega)) ⟨u,v,e,?_,?_,?_,?_⟩
    · simp only [if_pos]; omega
    · simp only [if_pos]; omega
    · simp only [if_neg (Ne.symm uv),if_pos]; omega
    · intro w a b; simp only [if_neg a,if_neg b]

open Classical in
/-- Chosen routes: `a` from far sites to distance two, `z` from there to distance one. -/
structure TokenFrame (G : Graph V) (r : V) where
  a : V → V
  z : V → V
  outer : ∀ x, Outer G r x → G.adj x (a x) ∧ Mid G r (a x)
  mid : ∀ y, Mid G r y → G.adj y (z y) ∧ G.adj (z y) r

theorem exists_frame (d : Within G r) : Nonempty (TokenFrame G r) := by
  classical
  refine ⟨⟨fun x => if h : Outer G r x then Classical.choose (outer_nbr d h) else x,
    fun y => if h : Mid G r y then Classical.choose h.2.2 else y,?_,?_⟩⟩
  · intro x h
    simp only [dif_pos h]
    exact Classical.choose_spec (outer_nbr d h)
  · intro y h
    simp only [dif_pos h]
    exact Classical.choose_spec h.2.2

namespace TokenFrame
variable (F : TokenFrame G r) (C : Board V)

open Classical in
/-- Pairs received at `y`. -/
noncomputable def got (y : V) : Nat :=
  total G.verts fun x => if Outer G r x ∧ F.a x = y then C x / 2 else 0

open Classical in
/-- The settled board. -/
noncomputable def rest (v : V) : Nat :=
  if Outer G r v then C v % 2 else if Mid G r v then C v + F.got C v else C v

def Big (y : V) : Prop := Mid G r y ∧ 2 ≤ F.rest C y
/-- A reserved neighbour of the root. -/
def Res (v : V) : Prop := ∃ y, F.Big C y ∧ F.z y = v

theorem not_outer_of_mid {v : V} (h : Mid G r v) : ¬ Outer G r v := fun o => o.2.2 h.2.2
theorem rest_mid {y : V} (h : Mid G r y) : F.rest C y = C y + F.got C y := by
  simp only [rest,if_neg (not_outer_of_mid h),if_pos h]
theorem rest_outer {y : V} (h : Outer G r y) : F.rest C y = C y % 2 := by
  simp only [rest,if_pos h]
theorem rest_near {y : V} (h : G.adj y r) : F.rest C y = C y := by
  simp only [rest,if_neg fun o : Outer G r y => o.2.1 h,if_neg fun o : Mid G r y => o.2.1 h]
theorem res_adj {v : V} (h : F.Res C v) : G.adj v r := by
  obtain ⟨y,b,e⟩ := h; exact e ▸ (F.mid y b.1).2

/-- Pairs of far sites bring `k` pebbles to a common neighbour for `2k` pebbles. -/
theorem gather_list {y : V} : ∀ (l : List V), l.Nodup → (∀ x, x ∈ l → G.adj x y) →
    ∀ k, k ≤ total l (fun x => C x / 2) → ∃ W : Board V, leBoard W C ∧ mass G W = 2*k ∧
      (∀ v, W v ≠ 0 → v ∈ l) ∧ ∃ E, Reach G W E ∧ k ≤ E y := by
  intro l
  induction l with
  | nil =>
    intro _ _ k h
    simp only [total] at h
    have : k = 0 := by omega
    subst this
    refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_,fun v h => absurd rfl h,_,.refl _,Nat.zero_le _⟩
    have := mass_single G y 0
    have e : (single y 0 : Board V) = fun _ => 0 := by funext v; simp [single]
    rw [e] at this; omega
  | cons x l ih =>
    intro nd adj k h
    obtain ⟨nx,nl⟩ := List.nodup_cons.1 nd
    have adjx := adj x (List.mem_cons_self ..)
    simp only [total] at h
    obtain ⟨W,le,m,sup,E,w,g⟩ := ih nl (fun v h => adj v (List.mem_cons_of_mem _ h))
      (k - min k (C x / 2)) (by omega)
    have zx : W x = 0 := Classical.byContradiction fun h => nx (sup x h)
    refine ⟨addBoard (single x (2 * min k (C x / 2))) W,?_,?_,?_,?_⟩
    · intro v
      by_cases e : v = x
      · subst e; simp only [addBoard,single,if_pos,zx]; omega
      · have := le v; simp only [addBoard,single,if_neg e]; omega
    · rw [mass_add,mass_single,m]; omega
    · intro v h
      by_cases e : v = x
      · subst e; exact List.mem_cons_self ..
      · refine List.mem_cons_of_mem _ (sup v fun z => h ?_)
        simp only [addBoard,single,if_neg e,z]
    · have q := haul adjx (min k (C x / 2)) (single x (2 * min k (C x / 2))) (by simp [single])
      refine ⟨_,reach_add G q w,?_⟩
      have xy : y ≠ x := fun e => G.irrefl _ (e ▸ adjx)
      simp only [addBoard,if_neg xy]; simp only [if_true]; omega

/-- `k` pebbles on a site at distance two cost at most `2k` and only use its own far sites. -/
theorem gather {y : V} (hy : Mid G r y) {k : Nat} (h : k ≤ F.rest C y) :
    ∃ W : Board V, leBoard W C ∧ mass G W ≤ 2*k ∧
      (∀ v, W v ≠ 0 → v = y ∨ (Outer G r v ∧ F.a v = y)) ∧ ∃ E, Reach G W E ∧ k ≤ E y := by
  classical
  rw [F.rest_mid C hy] at h
  let l := G.verts.filter fun x => decide (Outer G r x ∧ F.a x = y)
  have nl : l.Nodup := G.nodup.filter _
  have ml : ∀ x, x ∈ l ↔ Outer G r x ∧ F.a x = y := by
    intro x
    simp [l,List.mem_filter,G.complete x]
  have tl : total l (fun x => C x / 2) = F.got C y := by
    have gen : ∀ m : List V, total (m.filter fun x => decide (Outer G r x ∧ F.a x = y))
        (fun x => C x / 2) = total m fun x => if Outer G r x ∧ F.a x = y then C x / 2 else 0 := by
      intro m
      induction m with
      | nil => rfl
      | cons x m ih =>
        by_cases p : Outer G r x ∧ F.a x = y
        · rw [List.filter_cons_of_pos (by simpa using p)]; simp only [total,if_pos p,ih]
        · rw [List.filter_cons_of_neg (by simpa using p)]; simp only [total,if_neg p,ih]; omega
    exact gen _
  obtain ⟨W,le,m,sup,E,w,g⟩ := gather_list (G := G) C (y := y) l nl
    (fun x h => by have := (ml x).1 h; exact this.2 ▸ (F.outer x this.1).1)
    (k - min k (C y)) (by rw [tl]; omega)
  have yl : y ∉ l := fun h => not_outer_of_mid hy ((ml y).1 h).1
  have zy : W y = 0 := Classical.byContradiction fun h => yl (sup y h)
  refine ⟨addBoard (single y (min k (C y))) W,?_,?_,?_,_,reach_add_left G _ w,?_⟩
  · intro v
    by_cases e : v = y
    · subst e; simp only [addBoard,single,if_pos,zy]; omega
    · have := le v; simp only [addBoard,single,if_neg e]; omega
  · rw [mass_add,mass_single,m]; omega
  · intro v h
    by_cases e : v = y
    · exact Or.inl e
    · refine Or.inr ((ml v).1 (sup v fun z => h ?_))
      simp only [addBoard,single,if_neg e,z]
  · simp only [addBoard,single,if_pos]; omega
end TokenFrame

/-- Two pebbles next to the root win. -/
theorem near_two {w : V} (h : G.adj w r) {B : Board V} (k : Delivers G B w 2) : Solves G B r := by
  obtain ⟨E,p,q⟩ := k
  have wr : r ≠ w := fun e => G.irrefl _ (e ▸ h)
  exact ⟨_,reach_trans p (haul h 1 E (by omega)),by simp only [if_neg wr]; simp only [if_true]; omega⟩

/-- Two pebbles on a site put one on a neighbour. -/
theorem move_one {u v : V} (h : G.adj u v) {B : Board V} {k : Nat} (d : Delivers G B u (2*k)) :
    Delivers G B v k := by
  obtain ⟨E,p,q⟩ := d
  have uv : v ≠ u := fun e => G.irrefl _ (e ▸ h)
  refine ⟨_,reach_trans p (haul h k E (by omega)),?_⟩
  rw [if_neg uv,if_pos rfl]; omega

theorem delivers_plus {A B : Board V} {v : V} {i j : Nat} (a : Delivers G A v i)
    (b : Delivers G B v j) : Delivers G (addBoard A B) v (i+j) := by
  obtain ⟨E,p,q⟩ := a
  obtain ⟨F,p',q'⟩ := b
  exact ⟨_,reach_add G p p',by simp only [addBoard]; omega⟩

theorem lone (v : V) (k : Nat) : Delivers G (single v k) v k := ⟨_,.refl _,by simp [single]⟩

/-- No win of eight pebbles or fewer. -/
def Costly (G : Graph V) (r : V) (C : Board V) : Prop :=
  ∀ W, leBoard W C → Solves G W r → 9 ≤ mass G W

namespace TokenFrame
variable (F : TokenFrame G r) {C : Board V}

theorem near_le (h : Costly G r C) {w : V} (n : G.adj w r) : C w ≤ 1 := by
  apply Classical.byContradiction
  intro big
  have := h (single w 2) (fun v => by by_cases e : v = w <;> simp [single,e]; omega)
    (near_two n (lone w 2))
  rw [mass_single] at this; omega

theorem rest_le (h : Costly G r C) {y : V} (hy : Mid G r y) : F.rest C y ≤ 3 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨W,le,m,_,E,w,g⟩ := F.gather C hy (k := 4) (by omega)
  have := h W le (near_two (F.mid y hy).2 (move_one (k := 2) (F.mid y hy).1 ⟨E,w,g⟩))
  omega

theorem big_nbr (h : Costly G r C) {y b : V} (hy : F.Big C y) (e : G.adj y b) (n : G.adj b r) :
    C b = 0 := by
  apply Classical.byContradiction
  intro pos
  obtain ⟨W,le,m,sup,E,w,g⟩ := F.gather C hy.1 (k := 2) hy.2
  have zb : W b = 0 := Classical.byContradiction fun q => by
    rcases sup b q with q | q
    · exact hy.1.2.1 (q ▸ n)
    · exact q.1.2.1 n
  have := h (addBoard W (single b 1)) (fun v => by
      by_cases e : v = b
      · subst e; simp only [addBoard,single,if_pos,zb]; omega
      · have := le v; simp only [addBoard,single,if_neg e]; omega)
    (near_two n (delivers_plus (move_one (k := 1) e ⟨E,w,g⟩) (lone b 1)))
  rw [mass_add,mass_single] at this; omega

theorem big_private (h : Costly G r C) {y y' b : V} (hy : F.Big C y) (hy' : F.Big C y')
    (e : G.adj y b) (e' : G.adj y' b) (n : G.adj b r) : y = y' := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨W,le,m,sup,E,w,g⟩ := F.gather C hy.1 (k := 2) hy.2
  obtain ⟨W',le',m',sup',E',w',g'⟩ := F.gather C hy'.1 (k := 2) hy'.2
  have := h (addBoard W W') (fun v => by
      have a := le v
      have b := le' v
      by_cases p : W v = 0
      · simp only [addBoard,p]; omega
      · by_cases p' : W' v = 0
        · simp only [addBoard,p']; omega
        · exfalso
          rcases sup v p with q | q
          · rcases sup' v p' with q' | q'
            · exact ne (q.symm.trans q')
            · exact not_outer_of_mid hy.1 (q ▸ q'.1)
          · rcases sup' v p' with q' | q'
            · exact not_outer_of_mid hy'.1 (q' ▸ q.1)
            · exact ne (q.2.symm.trans q'.2))
    (near_two n (delivers_plus (move_one (k := 1) e ⟨E,w,g⟩) (move_one (k := 1) e' ⟨E',w',g'⟩)))
  rw [mass_add] at this; omega

theorem z_inj (h : Costly G r C) {y y' : V} (hy : F.Big C y) (hy' : F.Big C y')
    (e : F.z y = F.z y') : y = y' :=
  F.big_private h hy hy' (F.mid y hy.1).1 (e ▸ (F.mid y' hy'.1).1) (F.mid y hy.1).2

theorem big_not_res {y : V} (hy : F.Big C y) : ¬ F.Res C y := fun h => hy.1.2.1 (F.res_adj C h)
theorem res_empty (h : Costly G r C) {v : V} (hv : F.Res C v) : C v = 0 := by
  obtain ⟨y,b,e⟩ := hv
  exact e ▸ F.big_nbr h b (F.mid y b.1).1 (F.mid y b.1).2
end TokenFrame
end Seven
#print axioms Seven.TokenFrame.z_inj
