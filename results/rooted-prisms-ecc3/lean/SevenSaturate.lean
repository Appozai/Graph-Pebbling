import SevenTwoFold

/-! # What an edge-maximal loss looks like

If one more edge always wins, then sites that can never hold a pair form a clique with the root,
and every other site can be loaded by play. No distance or connectivity hypothesis is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `G` with the edge `uv`. -/
def addEdge (G : Graph V) (u v : V) (ne : u ≠ v) : Graph V where
  verts := G.verts
  nodup := G.nodup
  complete := G.complete
  adj := fun a b => G.adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  irrefl := by
    rintro a (h | ⟨h,k⟩ | ⟨h,k⟩)
    · exact G.irrefl a h
    · exact ne (h.symm.trans k)
    · exact ne (k.symm.trans h)
  symm := by
    rintro a b (h | ⟨h,k⟩ | ⟨h,k⟩)
    · exact Or.inl (G.symm h)
    · exact Or.inr (Or.inr ⟨k,h⟩)
    · exact Or.inr (Or.inl ⟨k,h⟩)

theorem addEdge_extends (u v : V) (ne : u ≠ v) : Extends G (addEdge G u v ne) :=
  ⟨rfl,fun _ _ h => Or.inl h⟩

/-- No play from `C` ever puts a pair on `v`, in either layer. -/
def Cold (G : Graph V) (C : Board (V × Fin 2)) (v : V) : Prop :=
  ∀ E, Reach (Cart G K2Graph) C E → ∀ i, E (v,i) ≤ 1

/-- An edge between two cold sites is never used. -/
theorem cold_edge {C E : Board (V × Fin 2)} {u v : V} (ne : u ≠ v)
    (cu : Cold G C u) (cv : Cold G C v)
    (w : Reach (Cart (addEdge G u v ne) K2Graph) C E) : Reach (Cart G K2Graph) C E := by
  induction w with
  | refl => exact .refl _
  | tail _ s ih =>
    obtain ⟨⟨a,i⟩,⟨b,k⟩,h,two,rest⟩ := s
    rcases h with h | ⟨e,h | ⟨h,_⟩ | ⟨h,_⟩⟩
    · exact .tail ih ⟨_,_,Or.inl h,two,rest⟩
    · exact .tail ih ⟨_,_,Or.inr ⟨e,h⟩,two,rest⟩
    · have : a = u := h
      subst this
      have := cu _ ih i
      omega
    · have : a = v := h
      subst this
      have := cv _ ih i
      omega

/-- Two pebbles on the upper copy of the root win. -/
theorem upper_two {E : Board (V × Fin 2)} (h : 2 ≤ E (r,1)) :
    Solves (Cart G K2Graph) E (r,0) := by
  have a : (Cart G K2Graph).adj (r,1) (r,0) := Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩
  exact ⟨hop E (r,1) (r,0),.tail (.refl _) (hop_step a h),by
    have ne : ((r,0) : V × Fin 2) ≠ (r,1) := by intro e; simp at e
    simp [hop,ne]⟩

theorem win_after {C E : Board (V × Fin 2)} (w : Reach (Cart G K2Graph) C E)
    (h : Solves (Cart G K2Graph) E (r,0)) : Solves (Cart G K2Graph) C (r,0) := by
  obtain ⟨F,v,l⟩ := h; exact ⟨F,reach_trans w v,l⟩

/-- In a loss the root itself is cold. -/
theorem root_cold {C : Board (V × Fin 2)} (bad : ¬ Solves (Cart G K2Graph) C (r,0)) :
    Cold G C r := by
  intro E w i
  apply Classical.byContradiction
  intro h
  rcases fin2_cases i with rfl | rfl
  · exact bad ⟨E,w,by omega⟩
  · exact bad (win_after w (upper_two (by omega)))

/-- **Cold clique.** In an edge-maximal loss any two cold sites are adjacent. -/
theorem cold_adj {A B : Board V}
    (sat : EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G)
    {u v : V} (ne : u ≠ v) (cu : Cold G (two A B) u) (cv : Cold G (two A B) v) :
    G.adj u v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨E,w,l⟩ := sat.2 _ (addEdge_extends u v ne) ⟨u,v,Or.inr (Or.inl ⟨rfl,rfl⟩),no⟩
  exact sat.1 ⟨E,cold_edge ne cu cv w,l⟩

/-- A cold site other than the root is adjacent to the root. -/
theorem cold_root_adj {A B : Board V}
    (sat : EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G)
    {v : V} (ne : v ≠ r) (cv : Cold G (two A B) v) : G.adj v r :=
  cold_adj sat ne cv (root_cold sat.1)

/-- **Loading law.** In an edge-maximal loss every site not adjacent to the root can be loaded:
    with a pair below, or with a pair above beside a pebble on the upper root, or with two pairs
    above. -/
theorem loading {A B : Board V}
    (sat : EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G)
    {v : V} (ne : v ≠ r) (no : ¬ G.adj v r) :
    ∃ E, Reach (Cart G K2Graph) (two A B) E ∧
      (2 ≤ E (v,0) ∨ (2 ≤ E (v,1) ∧ 1 ≤ E (r,1)) ∨ 4 ≤ E (v,1)) := by
  apply Classical.byContradiction
  intro none
  have dry : ∀ E, Reach (Cart G K2Graph) (two A B) E →
      E (v,0) < 2 ∧ (2 ≤ E (v,1) → E (r,1) = 0) ∧ E (v,1) < 4 := by
    intro E w
    refine ⟨?_,?_,?_⟩
    · exact Nat.lt_of_not_ge fun h => none ⟨E,w,Or.inl h⟩
    · intro h
      exact Nat.eq_zero_of_not_pos fun k => none ⟨E,w,Or.inr (Or.inl ⟨h,k⟩)⟩
    · exact Nat.lt_of_not_ge fun h => none ⟨E,w,Or.inr (Or.inr h)⟩
  have cold := root_cold sat.1
  -- every position with the new edge is a position without it, up to one use of `(v,1)→(r,1)`
  have track : ∀ F, Reach (Cart (addEdge G v r ne) K2Graph) (two A B) F →
      ∃ E, Reach (Cart G K2Graph) (two A B) E ∧
        (E = F ∨ ∀ x, E x + single (r,1) 1 x = F x + single (v,1) 2 x) := by
    intro F w
    induction w with
    | refl => exact ⟨_,.refl _,Or.inl rfl⟩
    | @tail F F' _ s ih =>
      obtain ⟨E,wE,rel⟩ := ih
      obtain ⟨⟨a,i⟩,⟨b,k⟩,h,pair,ha,hb,hr⟩ := s
      have d := dry E wE
      have c0 := cold E wE 0
      have c1 := cold E wE 1
      have r0 : E (r,0) = 0 := Nat.eq_zero_of_not_pos fun h => sat.1 ⟨E,wE,h⟩
      have nv : ((r,1) : V × Fin 2) ≠ (v,1) := by
        intro e; exact ne (congrArg Prod.fst e).symm
      -- values of `F` at the four special sites
      have F0 : F (v,0) = E (v,0) ∧ F (r,0) = E (r,0) ∧ F (r,1) ≤ E (r,1) + 1 ∧
          F (v,1) ≤ E (v,1) := by
        rcases rel with rel | rel
        · subst rel; exact ⟨rfl,rfl,by omega,by omega⟩
        · have a1 := rel (v,0)
          have a2 := rel (r,0)
          have a3 := rel (r,1)
          have a4 := rel (v,1)
          simp [single,ne,Ne.symm ne] at a1 a2 a3 a4
          exact ⟨by omega,by omega,by omega,by omega⟩
      have F1 : ¬ 2 ≤ F (r,1) := by
        intro t
        rcases rel with rel | rel
        · subst rel; omega
        · have a3 := rel (r,1)
          have a4 := rel (v,1)
          simp [single,ne,Ne.symm ne] at a3 a4
          have := d.2.1 (by omega)
          omega
      have old : (Cart G K2Graph).adj (a,i) (b,k) →
          ∃ E', Reach (Cart G K2Graph) (two A B) E' ∧
            (E' = F' ∨ ∀ x, E' x + single (r,1) 1 x = F' x + single (v,1) 2 x) := by
        intro adj
        rcases rel with rel | rel
        · subst rel
          exact ⟨F',.tail wE ⟨_,_,adj,pair,ha,hb,hr⟩,Or.inl rfl⟩
        · have ar : ((a,i) : V × Fin 2) ≠ (r,1) := by
            intro e; rw [e] at pair; exact F1 pair
          have ge : F (a,i) ≤ E (a,i) := by
            have := rel (a,i)
            simp only [single,if_neg ar] at this
            omega
          have ab : ((a,i) : V × Fin 2) ≠ (b,k) := fun e => (Cart G K2Graph).irrefl _ (e ▸ adj)
          refine ⟨hop E (a,i) (b,k),.tail wE (hop_step adj (by omega)),Or.inr ?_⟩
          intro x
          have q := rel x
          by_cases xa : x = (a,i)
          · subst xa
            have : hop E (a,i) (b,k) (a,i) + 2 = E (a,i) := by simp [hop]; omega
            omega
          · by_cases xb : x = (b,k)
            · subst xb
              have : hop E (a,i) (b,k) (b,k) = E (b,k) + 1 := by simp [hop,Ne.symm ab]
              omega
            · have : hop E (a,i) (b,k) x = E x := by simp [hop,xa,xb]
              have := hr x xa xb
              omega
      rcases h with h | ⟨e,h | ⟨h,h'⟩ | ⟨h,h'⟩⟩
      · exact old (Or.inl h)
      · exact old (Or.inr ⟨e,h⟩)
      · have e1 : a = v := h
        have e2 : b = r := h'
        have e3 : i = k := e
        subst e1 e2 e3
        rcases fin2_cases i with rfl | rfl
        · exact absurd pair (by have := d.1; omega)
        · rcases rel with rel | rel
          · subst rel
            refine ⟨E,wE,Or.inr ?_⟩
            intro x
            by_cases xa : x = (a,1)
            · subst xa; simp [single,Ne.symm nv]; omega
            · by_cases xb : x = (b,1)
              · subst xb; simp [single,nv]; omega
              · have := hr x xa xb
                simp [single,xa,xb]; omega
          · have a4 := rel (a,1)
            simp [single,ne] at a4
            have := d.2.2
            omega
      · have e1 : a = r := h
        subst e1
        rcases fin2_cases i with rfl | rfl
        · omega
        · exact absurd pair F1
  obtain ⟨F,w,l⟩ := sat.2 _ (addEdge_extends v r ne) ⟨v,r,Or.inr (Or.inl ⟨rfl,rfl⟩),no⟩
  obtain ⟨E,wE,rel⟩ := track F w
  apply sat.1
  refine ⟨E,wE,?_⟩
  rcases rel with rel | rel
  · subst rel; exact l
  · have := rel (r,0)
    simp [single,Ne.symm ne] at this
    omega

end Seven
