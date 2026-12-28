import PaperF_Universal
import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperF
namespace TargetSaving
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A E : Board V}

/-- Extra tokens may only be placed at demanded sites, one each.
Before the first is spent the true board already hits a demanded site. -/
def Extra (D A : Board V) : Prop := ∀ x, A x ≤ 1 ∧ (0 < A x → 0 < D x)
def Hit (G : Graph V) (C D : Board V) : Prop := ∃ x, 0 < D x ∧ Solves G C x

omit [DecidableEq V] in
theorem first_hit (a : Extra D A) (play : Reach G (addBoard C A) E) :
    Hit G C D ∨ ∃ F, Reach G C F ∧ E = addBoard F A := by
  induction play with
  | refl => exact .inr ⟨C,.refl _,rfl⟩
  | @tail X Y prev step ih =>
    rcases ih with win|⟨F,r,rfl⟩
    · exact .inl win
    obtain ⟨x,y,e,src,fromX,toY,other⟩ := step
    have ne : x ≠ y := by intro h; subst y; exact G.irrefl x e
    unfold addBoard at src fromX toY other
    by_cases h : 0 < A x
    · have h1 := a x
      exact .inl ⟨x,h1.2 h,F,r,by omega⟩
    let B : Board V := fun v => Y v - A v
    have le (v : V) : A v ≤ Y v := by
      by_cases ex : v = x
      · subst v; omega
      by_cases ey : v = y
      · subst v; omega
      rw [other _ ex ey]; omega
    have st : Step G F B := by
      refine ⟨x,y,e,by omega,?_,?_,?_⟩
      · unfold B; omega
      · unfold B; omega
      · intro v hv hw
        unfold B; rw [other v hv hw]; omega
    exact .inr ⟨B,.tail r st,funext fun v => (Nat.sub_add_cancel (le v)).symm⟩

omit [DecidableEq V] in
theorem hit (a : Extra D A) {x : V} (hx : 0 < D x) (zero : A x = 0)
    (win : Solves G (addBoard C A) x) : Hit G C D := by
  obtain ⟨E,r,h⟩ := win
  rcases first_hit a r with w|⟨F,f,rfl⟩
  · exact w
  · exact ⟨x,hx,F,f,by simpa [addBoard,zero] using h⟩

/-- A stacked k-delivery with the extra tokens implies k disjoint hits,
counted here by their minimum real cost. The hit sites may coincide. -/
theorem hit_count (a : Extra D A) {x : V} (hx : 0 < D x) (zero : A x = 0)
    {k q : Nat} (win : Delivers G (addBoard C A) x k)
    (minimum : ∀ B, leBoard B C → Hit G B D → q ≤ mass G B) :
    k*q ≤ mass G C := by
  induction k generalizing C A with
  | zero => simp
  | succ k ih =>
    obtain ⟨U,W,le,u,r⟩ := (delivers_split G (addBoard C A) x 1 k).mp
      (by rw [Nat.add_comm]; exact win)
    let B : Board V := fun v => min (C v) (U v)
    let T : Board V := fun v => U v - B v
    let E : Board V := fun v => C v - B v
    let F : Board V := fun v => A v - T v
    have sub (v) : T v ≤ A v := by have := le v; unfold addBoard at this; unfold T B; omega
    have smaller {Y : Board V} (s : leBoard Y A) : Extra D Y := by
      intro v
      have := s v; have h := a v
      exact ⟨by omega,fun h' => h.2 (by omega)⟩
    have be : addBoard B E = C := by funext v; unfold addBoard E B; omega
    have bt : addBoard B T = U := by funext v; unfold addBoard T B; omega
    rw [← bt] at u
    have left := minimum B (fun v => Nat.min_le_left _ _) (hit (smaller sub) hx
      (Nat.eq_zero_of_le_zero (by have := sub x; omega)) u)
    have rwle : leBoard W (addBoard E F) := by
      intro v
      have := le v
      unfold addBoard at this ⊢
      unfold E F T B; omega
    have right := ih (smaller (Y:=F) (fun v => Nat.sub_le ..))
      (by unfold F; rw [zero]; simp) (delivers_mono G rwle r)
      (fun Y hY => minimum Y (fun v => Nat.le_trans (hY v) (Nat.sub_le ..)))
    have hm := mass_add G B E
    rw [be] at hm
    rw [Nat.succ_mul]; omega

def marks (D : Board V) : Board V := fun v => if 0 < D v then 1 else 0

omit [DecidableEq V] in
theorem marks_count (G : Graph V) (D : Board V) : mass G (marks D) = supportSize G D := by
  unfold mass marks supportSize support
  induction G.verts with
  | nil => rfl
  | cons x xs ih => by_cases h : 0 < D x <;> simp [h,ih,Nat.add_comm]

omit [DecidableEq V] in
theorem positive (G : Graph V) (D : Board V) (pos : 0 < mass G D) :
    ∃ x, 0 < D x := by
  apply Classical.byContradiction
  intro none
  have h : mass G D = 0 := total_zero_of_all_zero (fun x _ =>
    Nat.eq_zero_of_not_pos (fun hx => none ⟨x,hx⟩))
  omega

omit [DecidableEq V] in
theorem size (G : Graph V) (D : Board V) (pos : 0 < mass G D) :
    1 ≤ supportSize G D ∧ supportSize G D ≤ G.order ∧ supportSize G D ≤ mass G D := by
  obtain ⟨x,hx⟩ := positive G D pos
  refine ⟨?_,List.length_filter_le _ _,?_⟩
  · rw [← marks_count]; exact Nat.le_trans (by simp [marks,hx]) (le_total_of_mem (G.complete x))
  · rw [← marks_count]; exact mass_mono G (fun v => by unfold marks; split <;> omega)

theorem cheap (conn : Connected G) (pos : 0 < mass G D)
    {k q : Nat} (budget : piK G conn k + 1 ≤ mass G C + supportSize G D)
    (small : mass G C < k*(q+1)) :
    ∃ B, leBoard B C ∧ mass G B ≤ q ∧ Hit G B D := by
  obtain ⟨x,hx⟩ := positive G D pos
  let A := decAt (marks D) x
  have a : Extra D A := by
    intro y
    by_cases e : y = x
    · simp [A,decAt,e,marks,hx]
    simp [A,decAt,e,marks]; split <;> omega
  have h := mass_decAt G (B:=marks D) (v:=x) (by simp [marks,hx])
  rw [marks_count] at h
  have win := (piK_spec G conn k).1 x (addBoard C A) (by
    rw [mass_add]; unfold A; omega)
  apply Classical.byContradiction
  intro none
  apply Nat.not_le_of_gt small
  apply hit_count a hx (by simp [A,decAt,marks,hx]) win
  intro B hb hitB
  exact Nat.le_of_not_gt (fun hq => none ⟨B,hb,by omega,hitB⟩)

end TargetSaving
