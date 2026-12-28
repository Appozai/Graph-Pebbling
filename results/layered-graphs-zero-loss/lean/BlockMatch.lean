import BlockPlan
namespace BlockCost
set_option maxHeartbeats 1200000
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
theorem two_counts {a b : X} (ne : a ≠ b) (l : List X) :
    l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x=a
    · subst x; rw [List.count_cons_self,List.count_cons_of_ne ne,List.length_cons]; omega
    rw [List.count_cons_of_ne h,List.count_cons,List.length_cons]; split <;> omega

theorem distinct_counts (l : List X) (n : l.Nodup) (x : X) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.nodup_cons] at n
    by_cases h : y=x
    · subst y; rw [List.count_cons_self,List.count_eq_zero.mpr n.1]; decide
    · rw [List.count_cons_of_ne h]; exact ih n.2

/-- The class of a token is its source group. The labels in slots
are destination groups. Only equal labels are forbidden. -/
theorem assign (color : Y → X) (slots : List X) (pool : List Y)
    (slack : slots.length < pool.length)
    (room : ∀ x, slots.count x + (pool.map color).count x ≤ pool.length) :
    ∃ (edges : List (X × Y)) (rest : List Y), edges.map Prod.fst = slots ∧
      pool.Perm (edges.map Prod.snd ++ rest) ∧ ∀ a ∈ edges, a.1 ≠ color a.2 := by
  induction slots generalizing pool with
  | nil => exact ⟨[],pool,rfl,.refl _,by simp⟩
  | cons x slots ih =>
    have choose : ∃ y ∈ pool, x ≠ color y ∧
        ∀ z, slots.count z + (pool.map color).count z = pool.length → color y = z := by
      by_cases tight : ∃ z, slots.count z + (pool.map color).count z = pool.length
      · obtain ⟨z,hz⟩ := tight
        have nz : x ≠ z := by
          intro a; subst z; have := room x; rw [List.count_cons_self] at this; omega
        have p : 0 < (pool.map color).count z := by
          have := List.count_le_length (l:=slots) (a:=z)
          simp only [List.length_cons] at slack; omega
        obtain ⟨y,hy,e⟩ := List.mem_map.mp (List.count_pos_iff.mp p)
        refine ⟨y,hy,by rw [e]; exact nz,?_⟩
        intro w hw; rw [e]
        apply Classical.byContradiction
        intro ne
        have a := two_counts ne slots
        have b := two_counts ne (pool.map color)
        rw [List.length_map] at b
        rw [List.length_cons] at slack
        omega
      have ex : ∃ y ∈ pool, x ≠ color y := by
        apply Classical.byContradiction
        intro none
        have all : (pool.map color).count x = (pool.map color).length := by
          apply List.count_eq_length.mpr
          intro z hz
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
          exact Classical.byContradiction fun ne => none ⟨_,hy,ne⟩
        have := room x
        rw [List.count_cons_self,all,List.length_map] at this
        omega
      obtain ⟨y,hy,e⟩ := ex
      exact ⟨y,hy,e,fun z h => False.elim (tight ⟨z,h⟩)⟩
    obtain ⟨y,hy,ne,key⟩ := choose
    have perm := List.perm_cons_erase hy
    have len := perm.length_eq
    rw [List.length_cons] at len slack
    have room' (z : X) : slots.count z + ((pool.erase y).map color).count z ≤ (pool.erase y).length := by
      have v := (perm.map color).count_eq z
      have b := room z
      rw [List.count_cons] at b
      rw [List.map_cons] at v
      by_cases e : color y = z
      · rw [e,List.count_cons_self] at v; omega
      have neq : slots.count z + (pool.map color).count z ≠ pool.length := fun h => e (key z h)
      rw [List.count_cons_of_ne e] at v
      omega
    obtain ⟨l,t,hl,ht,ok⟩ := ih (pool.erase y) (by omega) room'
    refine ⟨(x,y)::l,t,by simp [hl],perm.trans (.cons y ht),?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ne
    exact ok a h

theorem paired (color : Y → X) (good : List X) (nd : good.Nodup) (pool : List Y)
    (slack : 2*good.length < pool.length)
    (room : ∀ x ∈ good, (pool.map color).count x + 2 ≤ pool.length) :
    ∃ (edges : List (X × Y)) (rest : List Y), edges.map Prod.fst = good ++ good ∧
      pool.Perm (edges.map Prod.snd ++ rest) ∧ ∀ a ∈ edges, a.1 ≠ color a.2 := by
  apply assign
  · rw [List.length_append]; omega
  intro x
  rw [List.count_append]
  by_cases h : x ∈ good
  · have := room x h; have := distinct_counts good nd x; omega
  rw [List.count_eq_zero.mpr h]
  have b := List.count_le_length (l:=pool.map color) (a:=x)
  rw [List.length_map] at b
  omega

theorem heavy_unique (l : List X) (n : 3 ≤ l.length) {x y : X}
    (hx : l.length < l.count x + 2) (hy : l.length < l.count y + 2) : x=y := by
  apply Classical.byContradiction; intro ne
  have := two_counts ne l; omega

end BlockCost
