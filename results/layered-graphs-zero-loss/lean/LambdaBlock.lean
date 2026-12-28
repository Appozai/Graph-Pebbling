import LambdaSweep
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves Separator
namespace StdAll
set_option maxHeartbeats 1400000
variable {D : Nat} {i j : I D} {x z r : V D} {C : Board (V D)} {y : Nat}

def Base (x : V D) : Prop :=
  x = .vx ∨ (∃ i, x = .mid i) ∨ ∃ i : I D, x ∈ groups i

theorem bot {v : V D} (hv : v ∈ groups i) : Base v := .inr (.inr ⟨_,hv⟩)
theorem middle (i : I D) : Base (.mid i) := .inr (.inl ⟨_,rfl⟩)
theorem apexB : Base (D:=D) .vx := .inl rfl

theorem group_some (i : I D) : ∃ x, x ∈ groups i := by
  unfold groups groupVerts; split
  · exact ⟨_,List.mem_map.mpr ⟨⟨0,by decide⟩,List.mem_finRange _,rfl⟩⟩
  · exact ⟨_,List.mem_singleton.mpr rfl⟩

theorem other (hD : 4 ≤ D) (i : I D) : ∃ j : I D, j ≠ i := by
  have := wm hD
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this; omega⟩
  exact ⟨⟨0,by omega⟩,by intro e; exact h (congrArg Fin.val e.symm)⟩

theorem mid_adj (h : i ≠ j) : (G D).adj (.mid i) (.mid j) := decide_eq_true h

theorem kinds (h : x ∈ groups i) :
    (∀ j, x ≠ .mid j) ∧ x ≠ .vx ∧ x ≠ .v0 ∧ ∀ j t, x ≠ .up j t := by
  unfold groups groupVerts at h
  split at h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp
  · obtain rfl := List.mem_singleton.mp h; simp

theorem vx_adj (h : x ∈ groups i) : (G D).adj .vx x := by
  unfold groups groupVerts at h
  split at h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
  · obtain rfl := List.mem_singleton.mp h; rfl

theorem match_adj (h : x ∈ groups i) : (G D).adj x (.mid i) := by
  unfold groups groupVerts at h
  split at h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact decide_eq_true rfl
  · obtain rfl := List.mem_singleton.mp h
    simp only [G,LambdaStd,LambdaCanon,LambdaTTF,lambdaAdjBool,decide_eq_true_eq]; unfold m at *; omega

theorem across (ne : i ≠ j) (h : x ∈ groups i) (k : z ∈ groups j) : (G D).adj x z := by
  unfold groups groupVerts at h k
  split at h <;> split at k
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    apply decide_eq_true; intro e; have he := congrArg Fin.val e; exact ne (Fin.ext he)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; obtain rfl := List.mem_singleton.mp k; rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp k; obtain rfl := List.mem_singleton.mp h; rfl
  · obtain rfl := List.mem_singleton.mp h; obtain rfl := List.mem_singleton.mp k
    simp only [G,LambdaStd,LambdaCanon,LambdaTTF,lambdaAdjBool,decide_eq_true_eq]
    intro e; have := congrArg Fin.val e; dsimp only at this; exact ne (Fin.ext (by omega))

theorem low_mono {A B : Board (V D)} (le : ∀ x, Base x → A x ≤ B x) : low A ≤ low B := by
  apply Nat.add_le_add _ (le _ apexB)
  apply total_le_total
  intro i _
  exact Nat.add_le_add (le _ (middle i)) (total_le_total fun _ hx => le _ (bot hx))

theorem low_single (hx : Base x) (n : Nat) : low (single x n) = n := by
  have e : ∀ u ∈ upper D, u ≠ x := by
    intro u hu
    suffices u = .v0 ∨ ∃ j t, u = .up j t by
      rcases hx with rfl | ⟨_,rfl⟩ | ⟨i,h⟩ <;> rcases this with rfl | ⟨j,t,rfl⟩ <;>
        first | (solve | simp) | exact Ne.symm (kinds h).2.2.1 | exact Ne.symm ((kinds h).2.2.2 j t)
    unfold upper at hu
    suffices ∀ k (hk : k ≤ D-3), u ∈ upperLayersUpTo k hk → u = .v0 ∨ ∃ j t, u = .up j t from
      this _ _ hu
    intro k
    induction k with
    | zero => intro _ h; left; simpa [upperLayersUpTo] using h
    | succ k ih =>
      intro hk h
      rw [upperLayersUpTo] at h
      rcases List.mem_append.mp h with a | b
      · exact ih _ a
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp b; exact .inr ⟨_,_,rfl⟩
  have hz : total (upper D) (single x n) = 0 := total_zero_of_all_zero (fun u h => by simp [single,e u h])
  have h := mass_single (G D) x n
  rwa [split_mass,hz,Nat.zero_add] at h

def bonus (C : Board (V D)) (i : I D) (y : Nat) := addBoard C (single (.mid i) y)
def Blocked (C : Board (V D)) (r : V D) (y : Nat) :=
  ∀ i : I D, ¬ Solves (G D) (bonus C i y) r

theorem plain (hD : 4 ≤ D) (h : Blocked C r y) : ¬ Solves (G D) C r :=
  fun s => h ⟨0,by have := wm hD; omega⟩ (solves_mono _ (fun x => Nat.le_add_right _ _) s)

theorem lift_price (hD : 4 ≤ D)
    (bound : ∀ B y, Blocked B r y → low B + 2*m D*y ≤ 6*m D) :
    HasRootedUpper (G D) r 1 (G D).order := by
  intro A ha
  apply Classical.byContradiction
  intro fail
  let t := (ids D).map (fun i => (LambdaVert.mid i : V D))
  have join : ∀ u ∈ upperLayerVerts (D-3) (Nat.le_refl _), ∀ v ∈ t, (G D).adj u v := by
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    suffices ∀ (k : Nat) (hk : k ≤ D-3), D-3 = k → u ∈ upperLayerVerts k hk → (G D).adj u (.mid i) from
      this _ _ rfl hu
    intro k hk he hu
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      exact decide_eq_true he.symm
  obtain ⟨y,send,cost⟩ := sweep A _ _ t join
  let B := fun x => low (single x (A x))
  have splitA : addBoard B (load A (upper D)) = A := by
    funext x; unfold addBoard B; rw [load_val,Nat.add_comm,←split_mass,mass_single]
  have hb : low A ≤ low B := low_mono fun x hx => Nat.le_of_eq (low_single hx _).symm
  have no : Blocked B r y := by
    intro i s
    have sendi := delivers_iff_coversDist_single.mp (aim_deliver send
      (show (LambdaVert.mid i : V D) ∈ t from List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    have c := coversDist_add _ (covers_id _ B) sendi
    rw [splitA] at c
    obtain ⟨E,hr,le⟩ := c
    exact remains fail hr (solves_mono _ le s)
  have := bound B y no
  rw [order hD,split_mass] at ha
  change total (upper D) A + 1 ≤ 2^(D-3+1)*(y+1) at cost
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_add,Nat.mul_one] at cost
  unfold m at *
  omega
end StdAll
