import SevenLegs

/-! # Two full groups joined by single pebbles
    `linked_two`: two ports joined by a path `l` of single pebbles, and a board `K` with at most two
    pairs. If `K` with all of `l` but any one chosen site still wins, there are two wins.
    `linked_price`: so in a counterexample to `LossLaw` some site of `l` is needed, and the board that
    loses reaches many empty sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- One pebble for each entry of a list. -/
def sg (l : List V) : Board V := fun x => l.count x

theorem sg_split (l1 l2 : List V) (v x : V) :
    sg (l1 ++ v :: l2) x = sg l1 x + single v 1 x + sg l2 x := by
  simp only [sg,List.count_append,List.count_cons,single]
  by_cases e : x = v
  · subst e; simp; omega
  · have : ¬ v = x := fun h => e h.symm
    simp [e,this]

theorem sg_zero {l : List V} {x : V} (h : x ∉ l) : sg l x = 0 := List.count_eq_zero.2 h

/-- At every site of `l` there is a port on either side: `A` with the sites before, `B` with those after. -/
def Linked (G : Graph V) (r : V) (A B : Board V) (l : List V) : Prop :=
  ∀ l1 v l2, l = l1 ++ v :: l2 → Port G r (addBoard A (sg l1)) v ∧ Port G r (addBoard B (sg l2)) v

theorem Port.congr {A A' : Board V} {v : V} (e : ∀ x, A x = A' x) (p : Port G r A v) : Port G r A' v := by
  have : A = A' := funext e
  rwa [← this]

theorem linked_one {A B : Board V} {v : V} (a : Port G r A v) (b : Port G r B v) :
    Linked G r A B [v] := by
  intro l1 w l2 e
  cases l1 with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨a.congr fun x => by simp [addBoard,sg],b.congr fun x => by simp [addBoard,sg]⟩
  | cons u l1 => simp at e

/-- Longer paths, one site at a time. -/
theorem linked_cons {A B : Board V} {v y : V} {l : List V} (a : Port G r A v) (vy : G.adj v y)
    (h : Linked G r (addBoard A (single v 1)) B (y :: l)) : Linked G r A B (v :: y :: l) := by
  intro l1 w l2 e
  cases l1 with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨a.congr fun x => by simp [addBoard,sg],?_⟩
    refine ((h [] y l rfl).2.walk (G.symm vy)).congr fun x => ?_
    have := sg_split [] l y x
    simp only [List.nil_append] at this
    simp only [addBoard,this]; simp [sg]; omega
  | cons u l1 =>
    simp only [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,e⟩ := e
    refine ⟨(h l1 w l2 e).1.congr fun x => ?_,(h l1 w l2 e).2⟩
    have := sg_split [] l1 v x
    simp only [List.nil_append] at this
    simp only [addBoard,this]; simp [sg]; omega

/-- The two ports alone win along the path. -/
theorem linked_win {A B : Board V} {l : List V} (h : Linked G r A B l) (ne : l ≠ []) :
    Solves G (addBoard (addBoard A B) (sg l)) r := by
  cases l with
  | nil => exact absurd rfl ne
  | cons v l =>
    obtain ⟨a,b⟩ := h [] v l rfl
    refine dmono (fun x => ?_) (b.absorb a.1)
    have := sg_split [] l v x
    simp only [List.nil_append] at this
    simp only [addBoard,this]; omega

theorem first_mem {M : Board V} : ∀ l : List V, (∃ x ∈ l, 1 ≤ M x) →
    ∃ l1 v l2, l = l1 ++ v :: l2 ∧ 1 ≤ M v ∧ ∀ x ∈ l1, M x = 0
  | [], h => by simp at h
  | a :: l, h => by
    by_cases p : 1 ≤ M a
    · exact ⟨[],a,l,rfl,p,by simp⟩
    · obtain ⟨x,m,q⟩ := h
      have m' : x ∈ l := by
        rcases List.mem_cons.1 m with e | e
        · exact absurd (e ▸ q) p
        · exact e
      obtain ⟨l1,v,l2,e,u,z⟩ := first_mem l ⟨x,m',q⟩
      refine ⟨a :: l1,v,l2,by rw [e]; rfl,u,fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with e | e
      · subst e; omega
      · exact z y e

theorem last_mem {M : Board V} : ∀ l : List V, (∃ x ∈ l, 1 ≤ M x) →
    ∃ l1 v l2, l = l1 ++ v :: l2 ∧ 1 ≤ M v ∧ ∀ x ∈ l2, M x = 0
  | [], h => by simp at h
  | a :: l, h => by
    by_cases p : ∃ x ∈ l, 1 ≤ M x
    · obtain ⟨l1,v,l2,e,u,z⟩ := last_mem l p
      exact ⟨a :: l1,v,l2,by rw [e]; rfl,u,z⟩
    · obtain ⟨x,m,q⟩ := h
      have e : x = a := by
        rcases List.mem_cons.1 m with e | e
        · exact e
        · exact absurd ⟨x,e,q⟩ p
      subst e
      refine ⟨[],x,l,rfl,q,fun y hy => ?_⟩
      apply Classical.byContradiction
      intro h; exact p ⟨y,hy,by omega⟩

/-- A win that uses some sites `M` of the path: either two wins, or one site of `M` is enough. -/
theorem one_site {A B K : Board V} {l : List V} (link : Linked G r A B l) (nd : l.Nodup) (rl : r ∉ l)
    (lose : ¬ Solves G K r) : ∀ n, ∀ M : Board V, mass G M = n → leBoard M (sg l) →
      Solves G (addBoard K M) r →
      Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2 ∨
        ∃ v ∈ l, 1 ≤ M v ∧ Solves G (addBoard K (single v 1)) r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M m le win
    have smaller : ∀ v, 1 ≤ M v → Solves G (addBoard K (drop M v)) r →
        Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2 ∨
        ∃ v ∈ l, 1 ≤ M v ∧ Solves G (addBoard K (single v 1)) r := by
      intro v p w
      have e := congrArg (mass G) (drop_add p)
      rw [mass_add,mass_single] at e
      rcases ih _ (by omega) (drop M v) rfl (fun x => Nat.le_trans (drop_le x) (le x)) w with h | h
      · exact Or.inl h
      · obtain ⟨w,a,b,c⟩ := h
        exact Or.inr ⟨w,a,Nat.le_trans b (drop_le w),c⟩
    by_cases ex : ∃ x ∈ l, 1 ≤ M x
    · obtain ⟨l1,v,l2,e,mv,z1⟩ := first_mem l ex
      have vl : v ∈ l := by rw [e]; simp
      by_cases ex2 : ∃ x ∈ l2, 1 ≤ M x
      · obtain ⟨l3,w,l4,e2,mw,z4⟩ := last_mem l2 ex2
        have wl : w ∈ l := by rw [e,e2]; simp
        have vw : v ≠ w := by
          rintro rfl
          rw [e,e2] at nd
          have := (List.nodup_append.1 nd).2.1
          simp at this
        by_cases a1 : Solves G (addBoard K (drop M v)) r
        · exact smaller v mv a1
        by_cases a2 : Solves G (addBoard K (drop M w)) r
        · exact smaller w mw a2
        refine Or.inl ?_
        have mw' : 1 ≤ drop M v w := by simp only [drop,if_neg vw.symm]; exact mw
        have mv' : 1 ≤ drop M w v := by simp only [drop,if_neg vw]; exact mv
        have e1 := drop_add mv
        have e3 := drop_add mw
        have e4 := drop_add mw'
        have e5 : addBoard (drop (drop M v) w) (single v 1) = drop M w := by
          funext x
          have q1 := congrFun e1 x; have q3 := congrFun e3 x; have q4 := congrFun e4 x
          simp only [addBoard] at *; omega
        have pa := (link l1 v l2 e).1
        have pb := (link (l1 ++ v :: l3) w l4 (by rw [e,e2]; simp)).2
        have := two_ports (K := addBoard K (drop (drop M v) w)) (s := v) (t := w) (r := r) vw
          (fun h => rl (h ▸ vl)) (fun h => rl (h ▸ wl))
          (fun h => a2 (dmono (fun x => by
            have := congrFun e5 x; simp only [addBoard] at *; omega) h))
          (fun h => a1 (dmono (fun x => by
            have := congrFun e4 x; simp only [addBoard] at *; omega) h))
          (dmono (fun x => by
            have q1 := congrFun e1 x; have q4 := congrFun e4 x
            simp only [addBoard] at *; omega) win) pa pb
        refine dmono (fun x => ?_) this
        have q1 := congrFun e1 x; have q4 := congrFun e4 x
        have c1 := sg_split l1 l2 v x
        have c2 := sg_split l3 l4 w x
        have lx := le x
        rw [e2] at c1
        rw [e,e2] at lx ⊢
        by_cases h1 : x ∈ l1
        · have := z1 x h1
          simp only [addBoard] at *; omega
        · by_cases h4 : x ∈ l4
          · have := z4 x h4
            simp only [addBoard] at *; omega
          · have := sg_zero h1; have := sg_zero h4
            simp only [addBoard] at *; omega
      · refine Or.inr ⟨v,vl,mv,dmono (fun x => ?_) win⟩
        have lx := le x
        rw [e,sg_split] at lx
        rw [e] at nd
        have nd' := List.nodup_append.1 nd
        by_cases xv : x = v
        · subst xv
          have a1 : x ∉ l1 := fun h => nd'.2.2 x h x (by simp) rfl
          have a2 : x ∉ l2 := (List.nodup_cons.1 nd'.2.1).1
          rw [sg_zero a1,sg_zero a2] at lx
          simp only [addBoard]; omega
        · have : M x = 0 := by
            by_cases h1 : x ∈ l1
            · exact z1 x h1
            · by_cases h2 : x ∈ l2
              · apply Classical.byContradiction
                intro h; exact ex2 ⟨x,h2,by omega⟩
              · rw [sg_zero h1,sg_zero h2] at lx
                simp only [single,if_neg xv] at lx; omega
          simp only [addBoard,this]; omega
    · refine absurd (dmono (fun x => ?_) win) lose
      have : M x = 0 := by
        have lx := le x
        by_cases h : x ∈ l
        · apply Classical.byContradiction
          intro q; exact ex ⟨x,h,by omega⟩
        · rw [sg_zero h] at lx; omega
      simp only [addBoard,this]; omega

/-- **Two ports joined by a path, and at most two further pairs.** If the path is never needed in one
    fixed site, there are two wins. -/
theorem linked_two {A B K : Board V} {l : List V} (link : Linked G r A B l) (nd : l.Nodup) (rl : r ∉ l)
    (ne : l ≠ []) (few : pairSum G K ≤ 2)
    (avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r) :
    Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2 := by
  by_cases lose : Solves G K r
  · refine two_of lose (linked_win link ne) (fun x => ?_)
    simp only [addBoard]; omega
  obtain ⟨v0,m0⟩ := List.exists_mem_of_ne_nil l ne
  rcases one_site link nd rl lose _ (sg l) rfl (fun _ => Nat.le_refl _)
    (dmono (fun x => by have := drop_le (C := sg l) (v := v0) x; simp only [addBoard]; omega)
      (avoid v0 m0)) with h | ⟨v,vl,_,wv⟩
  · exact h
  rcases one_site link nd rl lose _ (drop (sg l) v) rfl drop_le (avoid v vl) with h | ⟨w,wl,mw,ww⟩
  · exact h
  have wv' : w ≠ v := by
    rintro rfl
    have : (sg l) w ≤ 1 := List.nodup_iff_count.1 nd w
    simp only [drop,if_true] at mw; omega
  have rv : v ≠ r := fun h => rl (h ▸ vl)
  have rw' : w ≠ r := fun h => rl (h ▸ wl)
  -- the pair in path order
  have ordered : ∀ l1 p l3 q l4, l = l1 ++ p :: (l3 ++ q :: l4) → p ≠ r → q ≠ r →
      Solves G (addBoard K (single p 1)) r → Solves G (addBoard K (single q 1)) r →
      Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2 := by
    intro l1 p l3 q l4 e pr qr wp wq
    have pa := (link l1 p _ e).1
    have pb := (link (l1 ++ p :: l3) q l4 (by rw [e]; simp)).2
    refine dmono (fun x => ?_) (two_pairs pr qr few lose wp wq pa pb)
    have c1 := sg_split l1 (l3 ++ q :: l4) p x
    have c2 := sg_split l3 l4 q x
    rw [e]
    simp only [addBoard] at *; omega
  obtain ⟨l1,l2,e⟩ := List.append_of_mem vl
  rw [e] at wl
  rcases List.mem_append.1 wl with h | h
  · obtain ⟨l3,l4,e'⟩ := List.append_of_mem h
    exact ordered l3 w l4 v l2 (by rw [e,e']; simp) rw' rv ww wv
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h wv'
    · obtain ⟨l3,l4,e'⟩ := List.append_of_mem h
      exact ordered l1 v l3 w l4 (by rw [e,e']) rv rw' wv ww

/-- **What a counterexample to `LossLaw` must look like between two full groups.** Keep the path `l` and
    any board `K` with at most two pairs, all disjoint from the two groups `A`, `B`. Then some site `v` of
    the path is needed, and the losing board that is left obeys the price of `kept_reach`. -/
theorem linked_price {C A B K : Board V} {l : List V} (all : Priced G r C) (fail : ¬ Delivers G C r 2)
    (link : Linked G r A B l) (nd : l.Nodup) (rl : r ∉ l) (ne : l ≠ []) (few : pairSum G K ≤ 2)
    (le : leBoard (addBoard (addBoard K (sg l)) (addBoard A B)) C) :
    ∃ v ∈ l, ¬ Solves G (addBoard K (drop (sg l) v)) r ∧
      mass G K + mass G (sg l) + 1 +
        sites G (fun z => z ≠ r ∧ ¬ Delivers G (addBoard K (drop (sg l) v)) z 1) ≤
      oddCount G C + pairSum G C := by
  apply Classical.byContradiction
  intro none
  refine fail (dmono le (linked_two link nd rl ne few (fun v vl => ?_)))
  apply Classical.byContradiction
  intro lose
  refine none ⟨v,vl,lose,?_⟩
  have h := kept_reach all lose
  have p : 1 ≤ sg l v := List.one_le_count_iff.2 vl
  have e := congrArg (mass G) (drop_add p)
  rw [mass_add,mass_single] at e
  rw [mass_add] at h
  omega
end Seven
#print axioms Seven.linked_two
#print axioms Seven.linked_price
