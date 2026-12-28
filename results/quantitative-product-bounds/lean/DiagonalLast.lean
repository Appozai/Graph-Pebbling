import DiagonalMass
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

def Hard (G : Graph V) (H : Graph W) (r : V) (s : W) (C : Board (V × W)) :=
  ∀ A, leBoard A C → mass (Strong G H) A ≤ 4 → ¬ Solves (Strong G H) A (r,s)

theorem lone (h : Meet G r) (a : Near H i s)
    (miss : Hard G H r s (addBoard (single (x,i) 2) B))
    (b : Near H j s) (y : V) : B (y,j) ≤ 1 := by
  apply Nat.le_of_not_gt
  intro p
  have u : leBoard (single (y,j) 2) B := by
    intro v; by_cases e : v=(y,j)
    · subst v; simp [single];omega
    simp [single,e]
  have t := combine (H:=H) (s:=s) h (raw a x) (raw b y)
  apply miss _ _ _ (flex_hit (t s (.inl rfl)))
  · exact fun v => Nat.add_le_add_left (u v) _
  rw [mass_add,mass_single,mass_single]; decide

theorem hole {z : V} (a : Near H i j) (b : Near H j s)
    (g : Near G x z) (e : Near G z r)
    (miss : Hard G H r s (addBoard (single (x,i) 2) B)) :
    B (z,j) = 0 := by
  apply Nat.eq_zero_of_not_pos;intro p
  obtain ⟨E,w,v⟩ := raw a x z g
  have u : leBoard (single (z,j) 2) (addBoard E (single (z,j) 1)) := by
    intro t; by_cases c : t=(z,j)
    · subst t; simp [single,addBoard];omega
    simp [single,c]
  obtain ⟨F,d,k⟩ := solves_mono _ u (raw b z r e)
  apply miss (addBoard (single (x,i) 2) (single (z,j) 1)) _ _
    ⟨F,reach_trans (reach_add_right _ _ w) d,k⟩
  · intro q
    apply Nat.add_le_add_left
    by_cases eq : q=(z,j)
    · subst q; simp [single];omega
    simp [single,eq]
  rw [mass_add,mass_single,mass_single];decide

theorem last_pair (h : Meet G r) (a : Near H i s)
    (miss : Hard G H r s (addBoard (single (x,i) 2) B)) :
    mass G (fibre B s) + 2 ≤ G.order ∧
    ∃ k, Pool G H r s i k (sheet i (addBoard (single x 2) (fibre B i))) ∧
      mass G (addBoard (single x 2) (fibre B i)) ≤ G.order + k := by
  obtain ⟨z,g,_,e⟩ := h x x
  have n : z ≠ r := by
    intro u; subst z
    exact miss _ (fun v => Nat.le_add_right _ (B v)) (by rw [mass_single]; decide) (raw a x r g)
  have f : fibre B s z = 0 := hole a (.inl rfl) g e miss
  have t : fibre B s r = 0 := by
    apply Nat.eq_zero_of_not_pos;intro p
    apply miss (single (r,s) 1) _ (by rw [mass_single];decide) ⟨_,.refl _,by simp [single]⟩
    intro v
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    by_cases eq : v=(r,s)
    · subst v;simpa [single] using (show 1 ≤ B (r,s) from p)
    simp [single,eq]
  have l : ∀ y, fibre B s y ≤ 1 := lone h a miss (.inl rfl)
  have zz : addBoard (fibre B s) (single z 1) r = 0 := by
    simp [single,addBoard,t,Ne.symm n]
  have b := ones G (fill (fill l f) zz)
  rw [mass_add,mass_add,mass_single,mass_single] at b
  refine ⟨by omega,?_⟩
  exact near_one (D:=fibre B i) (lone h a miss a)
    (hole (.inl rfl) a g e miss) g

def Out (G : Graph V) (H : Graph W) (r : V) (s : W) (C : Board (V × W))
    (i : W) (u : Nat) :=
  ∃ k, Pool G H r s i k (sheet i (fibre C i)) ∧ mass G (fibre C i) + 1 ≤ G.order + k + u

theorem ordinary (b : H.adj i s → ∀ x, C (x,i) ≤ 1) (d : i ≠ s) :
    Out G H r s C i 0 := by
  by_cases e : Near H i s
  · exact thin (D:=fibre C i) (b (e.resolve_left d))
  exact distant e _

theorem exception_case (h : Meet G r) (a : H.adj i s)
    (miss : Hard G H r s (addBoard (single (x,i) 2) B)) :
    let C := addBoard (single (x,i) 2) B
    mass G (fibre C s) + 2 ≤ G.order ∧
    ∀ j, j ≠ s → Out G H r s C j (single i 1 j) := by
  let C := addBoard (single (x,i) 2) B
  have ne : s ≠ i := by intro u; subst i;exact H.irrefl _ a
  have same (j) (d : j ≠ i) : fibre C j = fibre B j := by
    funext y; simp [C,fibre,addBoard,single,d]
  obtain ⟨cost,k,t,b⟩ := last_pair h (.inr a) miss
  change mass G (fibre C s)+2 ≤ _ ∧ _
  refine ⟨by rw [same s ne];exact cost,?_⟩
  intro j d
  by_cases u : j=i
  · subst j
    have eq : fibre C i = addBoard (single x 2) (fibre B i) := by
      funext y; simp [C,fibre,addBoard,single]
    change Out G H r s C i _
    unfold Out;rw [eq]
    exact ⟨k,t,by simp [single];omega⟩
  rw [show single i 1 j = 0 by simp [single,u]]
  apply ordinary _ d
  intro w y
  change fibre C j y ≤ 1
  rw [same j u]
  exact lone h (.inr a) miss (.inr w) y

theorem target_cap (h : Meet G r) (hard : Hard G H r s C) : mass G (fibre C s) ≤ G.order := by
  by_cases u : ∃ x, 2 ≤ C (x,s)
  · obtain ⟨x,a⟩ := u
    obtain ⟨B,rfl⟩ := extract a
    have t := (last_pair h (.inl rfl) hard).1
    have eq : fibre (addBoard (single (x,s) 2) B) s = addBoard (single x 2) (fibre B s) := by
      funext v; simp [fibre,addBoard,single]
    rw [eq,mass_add,mass_single];omega
  exact ones G (fun x => Nat.le_of_not_gt fun p => u ⟨x,p⟩)

end Prepub.Diagonal
