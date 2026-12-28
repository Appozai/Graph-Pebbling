import StrongTarget
import PaperD_TwoPebbling

open GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
namespace Prepub
variable {V : Type} [DecidableEq V] {G : Graph V}

theorem occupied_bound (c : Cut G) (B : Board V) (r : V) (br : B r = 0)
    (hy : c.b r = false) :
    supportSize G B + 1 ≤ mass G (outer c) + part G (outside G c) (pairs B)
      + part G (mid G c) (spare B) := by
  rw [← mass_single G r 1,support_count]
  unfold part mass
  simp only [← total_add]
  apply total_le_total
  intro v _
  by_cases q : v = r
  · subst v; simp [outer,mid,br,hy,single]
  cases i : c.a v <;> cases j : c.b v <;>
    simp [outer,outside,mid,single,q,i,j,pairs,spare] <;> split <;> omega

theorem root_routing (conn : Connected G) (r : V) (B : Board V)
    (h : 2*piRooted G conn r 1 + 1 ≤ mass G B + supportSize G B)
    (sh : Shared G ∨ mass G (pairs B) ≤ 2) : Delivers G B r 2 := by
  have sr := piRooted_ge_order G conn r
  have pp : piRooted G conn r 1 + 1 ≤ mass G (pairs B) + supportSize G B := by
    have aux : mass G B ≤ 2 * mass G (pairs B) + supportSize G B := by
      rw [support_count]
      unfold mass
      rw [← total_scale_left,← total_add]
      apply total_le_total
      intro z _
      unfold pairs; split <;> omega
    omega
  have ss : supportSize G B ≤ G.order := List.length_filter_le _ _
  by_cases hit : 1 ≤ B r
  · have k := mass_decAt G hit
    obtain ⟨E,a,w⟩ := (piRooted_spec G conn r 1).1 (decAt B r) (by omega)
    have b := reach_add_right G (single r 1) a
    rw [restore hit] at b
    exact ⟨_,b,by simp [addBoard,single]; omega⟩
  have br : B r = 0 := by omega
  have q : supportSize G B + 1 ≤ G.order := by
    rw [← mass_single G r 1,support_count]
    unfold Graph.order mass
    rw [← total_add,← Nat.mul_one G.verts.length,← total_const]
    apply total_le_total
    intro v _
    by_cases e : v = r
    · subst v; simp [br,single]
    simp [single,e]; split <;> omega
  have v : Valid G (pairs B) (spare B) (single r 2) (4 - mass G (pairs B)) := by
    intro c
    unfold cap
    cases y : c.b r with
    | true =>
      have l : part G c.b (single r 2) = 2 := by
        have m : (fun z => if c.b z then single r 2 z else 0) = single r 2 := by
          funext z; by_cases e : z = r <;> simp [e,y,single]
        unfold part; rw [m,mass_single]
      omega
    | false =>
      by_cases e : ∃ x, c.a x = true
      · obtain ⟨x,hx⟩ := e
        have := sep_root conn c hx y (t:=1) (by decide)
        have := occupied_bound c B r br y
        omega
      have l : part G (outside G c) (pairs B) = mass G (pairs B) := by
        apply total_congr; intro z _
        have zz : c.a z = false := by cases g : c.a z <;> first | rfl | exact False.elim (e ⟨z,g⟩)
        simp [outside,zz]
      omega
  rw [delivers_iff_coversDist_single]
  apply coversDist_mono G _ (routeAux (sh.imp_right (fun k => by rw [mass_single]; omega)) (fun _ => 0) v (by rw [mass_single]; omega))
  intro z; simp only [pile,pairs,spare]; omega

theorem shared_two (conn : Connected G) (sh : Shared G) :
    HasGlobal2PP G conn := by
  intro r B h
  have := piRooted_le_piK G conn r 1
  exact root_routing conn r B (by omega) (.inl sh)

/-- A finite graph represented with at most k missing neighbours per site. -/
def sparseComplement (G : Graph V) (k : Nat) : Prop :=
  ∀ u, ∃ f : Board V, mass G f ≤ k ∧ ∀ v, u ≠ v → ¬G.adj u v → 1 ≤ f v

theorem dense_shared {k : Nat} (m : sparseComplement G k) (size : 3*k ≤ G.order) :
    Shared G := by
  intro r x y hx hy
  obtain ⟨f,a,u⟩ := m r
  obtain ⟨g,b,v⟩ := m x
  obtain ⟨h,c,w⟩ := m y
  have rx : x ≠ r := fun e => hx (.inl e)
  have ry : y ≠ r := fun e => hy (.inl e)
  have gx := v r rx (fun e => hx (.inr e))
  have gy := w r ry (fun e => hy (.inr e))
  apply Classical.byContradiction
  intro no
  have l : leBoard (addBoard (fun _ => 1) (single r 1)) (addBoard (addBoard f g) h) := by
    intro z
    by_cases er : z = r
    · subst z; simp [addBoard,single]; omega
    have o : 1 ≤ f z + g z + h z := by
      by_cases e : G.adj z r
      · have xx : x ≠ z := fun eq => hx (.inr (eq ▸ e))
        have yy : y ≠ z := fun eq => hy (.inr (eq ▸ e))
        by_cases p : G.adj x z
        · have := w z yy (fun q => no ⟨z,p,q,e⟩); omega
        have := v z xx p; omega
      have := u z (Ne.symm er) (fun q => e (G.symm q)); omega
    simpa [addBoard,single,er] using o
  have d := mass_mono G l
  rw [mass_add,mass_single,mass_add,mass_add] at d
  have eq : mass G (fun _ => 1) = G.order := by unfold mass Graph.order; rw [total_const,Nat.mul_one]
  omega

theorem dense_two (conn : Connected G) {k : Nat} (m : sparseComplement G k)
    (size : 3*k ≤ G.order) : HasGlobal2PP G conn :=
  shared_two conn (dense_shared m size)

#print axioms shared_two
#print axioms dense_two
end Prepub
