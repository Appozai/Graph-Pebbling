import SiteInside
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll.AllSites
set_option maxHeartbeats 2000000
variable {D : Nat} {spec : Profile D}
variable {r x : V spec} {B C : Board (V spec)} {i : I D} {y : Nat}

def Stops (C : Board (V spec)) (r : V spec) (y : Nat) :=
  ∀ (i j : I D) (k l : Nat), k+l ≤ y →
    ¬ Delivers (G spec) (bonus (bonus C i k) j l) r 2

theorem residual {hD : 4 ≤ D} (d : Least hD r C) :
    ∃ y, Stops (bottom C) r y ∧
      6*m D+1 ≤ low (rounded C) + m D*(y-1) := by
  obtain ⟨y,a,h⟩ := outbound hD C
  refine ⟨y,?_,?_⟩
  · intro i j k l le sol
    have p : CoversDist (G spec) (load C (upper spec)) (addBoard (single (.mid i) (y-l)) (single (.mid j) l)) := by
      rw [←dots_repeat,←dots_repeat,←dots_append]
      apply a
      · simp; omega
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [(List.mem_replicate.mp h).2]; exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
      rw [(List.mem_replicate.mp h).2]; exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
    have s := coversDist_add _ (covers_id _ (bottom C)) p
    rw [split] at s
    obtain ⟨E,w,q⟩ := s
    have sub : leBoard (bonus (bonus (bottom C) i k) j l) E := by
      intro v
      have u := q v
      apply Nat.le_trans _ u
      simp only [bonus,addBoard,single]
      split <;> (try split) <;> omega
    obtain ⟨F,f,g⟩ := delivers_mono _ sub sol
    exact d.fail.1 ⟨F,reach_trans w f,g⟩
  have b := dispute d
  rw [order,split_mass] at b
  rw [length_top] at h
  omega

theorem thin_base {hD : 4 ≤ D} (d : Least hD r C) (hr : Base r) :
    ∀ x, Base x → C x ≤ 1 := by
  intro x hx
  have direct {u v : V spec} (h : Least hD v C) (e : (G spec).adj u v) := Prepub.Far.gate h e
  have z {u : V spec} (h : Least hD u C) : C u ≤ 1 := by have := Prepub.Far.zero h; omega
  rcases hr with rfl | ⟨i,rfl⟩ | ⟨i,h⟩
  · rcases hx with rfl | ⟨j,rfl⟩ | ⟨j,g⟩
    · exact z d
    · obtain ⟨v,hv⟩ := group_some (spec:=spec) j
      exact close d ((G spec).symm (match_adj hv)) ((G spec).symm (vx_adj hv))
    exact direct d ((G spec).symm (vx_adj g))
  · rcases hx with rfl | ⟨j,rfl⟩ | ⟨j,g⟩
    · obtain ⟨v,hv⟩ := group_some (spec:=spec) i
      exact close d (vx_adj hv) (match_adj hv)
    · by_cases e : j=i
      · subst j; exact z d
      exact direct d (mid_adj e)
    by_cases e : j=i
    · subst j; exact direct d (match_adj g)
    exact close d (match_adj g) (mid_adj e)
  rcases hx with rfl | ⟨j,rfl⟩ | ⟨j,g⟩
  · exact direct d (vx_adj h)
  · by_cases e : j=i
    · subst j; exact direct d ((G spec).symm (match_adj h))
    exact close d (mid_adj e) ((G spec).symm (match_adj h))
  exact close d ((G spec).symm (vx_adj g)) (vx_adj h)

theorem floor_case {hD : 4 ≤ D} (d : Least hD r C) (hr : Base r) :
    ∃ B y, Stops B r y ∧ 6*m D+1 ≤ low B + m D*(y-1) ∧
      B r = 0 ∧ (∀ v, Base v → B v ≤ 1) ∧ low B ≤ 6*m D ∧ 2 ≤ y := by
  obtain ⟨y,stop,b⟩ := residual d
  have sm := thin_base d hr
  have t : low (rounded C) ≤ low (bottom C) := by
    apply low_mono
    intro x hx; rw [on_base C hx]; unfold rounded; omega
  have z : bottom C r = 0 := (on_base C hr).trans (Prepub.Far.zero d)
  have smallB (x) (hx : Base x) : bottom C x ≤ 1 := by rw [on_base C hx]; exact sm x hx
  have lowB : low (bottom C) ≤ 6*m D := by
    have h : low (addBoard (bottom C) (single r 1)) ≤ low (fun _ : V spec => 1) := by
      apply low_mono; intro x hx
      by_cases e : x=r
      · subst x; simp [addBoard,z,single]
      simpa [addBoard,single,e] using smallB x hx
    rw [low_add,low_single hr,size_low] at h; omega
  refine ⟨_,_,stop,by omega,z,smallB,lowB,?_⟩
  apply Nat.le_of_not_gt; intro p
  rw [show y-1=0 by omega,Nat.mul_zero] at b; omega

theorem reserve (s : Stops B r y) {W : Board (V spec)} {k : Nat}
    (ge : k ≤ y) (sub : leBoard W B) (win : Solves (G spec) (bonus W i k) r) :
    ∃ A, Blocked A r (y-k) ∧ low B = low A + low W := by
  let A := fun x => B x-W x
  have e : B = addBoard A W := by
    funext x; have := sub x; simp only [A,addBoard]; omega
  refine ⟨A,?_,by rw [e,low_add]⟩
  intro j h
  apply s i j k (y-k) (by omega)
  refine (delivers_split _ _ _ 1 1).mpr ⟨_,_,?_,win,h⟩
  intro x
  rw [e]
  unfold bonus addBoard
  omega

theorem apex_budget (hD : 4 ≤ D) (h : Blocked B .vx y) :
    low B + 2*m D*y ≤ 6*m D := by
  have f := plain hD h
  have ax := empty f
  have v := vx_cap h ⟨0,by have := wm hD; omega⟩
  have : y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · have := vx_zero hD f; omega
  · have := vx_one hD h; omega
  · have := only_mids (C:=B) 1 (fun i => by have := vx_cap h i; omega)
      (fun i => vx_hole h i (by omega))
    omega
  · have := only_mids (C:=B) 0 (fun i => by have := vx_cap h i; omega)
      (fun i => vx_hole h i (by omega))
    omega

theorem foot_budget (hD : 4 ≤ D) (hr : r ∈ groups spec i) (h : Blocked B r y) :
    low B + 2*m D*y ≤ 6*m D := by
  have a := Separator.pair_forbidden (h i) ((G spec).symm (match_adj hr))
  simp [bonus,addBoard,single] at a
  have : y=0 ∨ y=1 := by omega
  rcases this with rfl | rfl
  · have := bot_gate hD hr (plain hD h); omega
  have := bot_one hD hr h; omega

theorem spend (hD : 4 ≤ D) (s : Stops B r y)
    (b : 6*m D+1 ≤ low B + m D*(y-1))
    (bound : ∀ A z, Blocked A r z → low A + 2*m D*z ≤ 6*m D)
    {W : Board (V spec)} {k : Nat}
    (pos : 1 ≤ k) (ge : 2*k ≤ y) (sub : leBoard W B) (bill : low W ≤ 2)
    (win : Solves (G spec) (bonus W i k) r) : False := by
  obtain ⟨A,h,e⟩ := reserve s (by omega) sub win
  have a := bound A _ h
  have := Nat.mul_le_mul_left (m D) (show (y-1)+1 ≤ 2*(y-k) by omega)
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm _ 2] at this
  have := wm hD
  omega
end WideAll.AllSites
