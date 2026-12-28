import PairTarget

open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {r x y z : V} {D : Board V}

def Together (G : Graph V) (r x y : V) : Prop :=
  ∃ g, G.adj r g ∧ G.adj x g ∧ G.adj y g

/-- No three far sites with pairwise disjoint sets of gates. Repetitions
    ensure that a single far site must have a gate. -/
def Three (G : Graph V) (r : V) : Prop :=
  ∀ x y z, ¬ Near G x r → ¬ Near G y r → ¬ Near G z r →
    Together G r x y ∨ Together G r x z ∨ Together G r y z

theorem pair_gate (ok : Near G x r ∨ Near G y r ∨ Together G r x y) :
    Solves G (scale 2 (addBoard (single x 1) (single y 1))) r := by
  apply delivers_iff_coversDist_single.mpr
  have e (u : V) : scale 2 (single u 1) = single u 2 := by
    funext i; by_cases j : i=u <;> simp [single,scale,j]
  rw [double_join,e,e]
  rcases ok with a|b|⟨g,rg,xg,yg⟩
  · exact coversDist_mono G (fun i => Nat.le_add_right ..) (one_pair a)
  · exact coversDist_mono G (fun i => Nat.le_add_left ..) (one_pair b)
  have l := reach_add G (reach_edge_push G xg 1) (reach_edge_push G yg 1)
  rw [show addBoard (single g 1) (single g 1) = single g 2 by
    funext i; unfold addBoard single; split <;> rfl] at l
  exact ⟨_,reach_trans l (reach_edge_push G (G.symm rg) 1),leBoard_refl _⟩

theorem three_select (ok : Three G r) : Selects G r 1 := by
  intro U b
  obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=U) (by omega)
  obtain ⟨A,e,_,m⟩ := take_pile G (B:=U) (x:=x) (a:=1) hx
  obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=A) (by omega)
  obtain ⟨B,d,_,n⟩ := take_pile G (B:=A) (x:=y) (a:=1) hy
  obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=B) (by omega)
  obtain ⟨C,f,_,_⟩ := take_pile G (B:=B) (x:=z) (a:=1) hz
  have choose (i j : V) (s : leBoard (addBoard (single i 1) (single j 1)) U)
      (a : Near G i r ∨ Near G j r ∨ Together G r i j) :
      ∃ W, leBoard W U ∧ mass G W = 2 ∧ Solves G (scale 2 W) r :=
    ⟨_,s,by rw [mass_add,mass_single,mass_single],pair_gate a⟩
  have xy := choose x y (by rw [e,d]; intro i; unfold addBoard; omega)
  have xz := choose x z (by rw [e,d,f]; intro i; unfold addBoard; omega)
  have yz := choose y z (by rw [e,d,f]; intro i; unfold addBoard; omega)
  by_cases px : Near G x r
  · exact xy (.inl px)
  by_cases py : Near G y r
  · exact xy (.inr (.inl py))
  by_cases pz : Near G z r
  · exact xz (.inr (.inl pz))
  rcases ok _ _ _ px py pz with a|a|a
  · exact xy (.inr (.inr a))
  · exact xz (.inr (.inr a))
  exact yz (.inr (.inr a))

theorem target_three (h : Connected G) (pos : 0 < mass G D)
    (ok : ∀ r, 0 < D r → Three G r) :
    piDist G h D ≤ piK G h (mass G D) :=
  target_three_pairs h pos (fun i p => three_select (ok i p))

open scoped Classical

noncomputable def neighbors (G : Graph V) (x : V) : Board V :=
  fun i => if G.adj x i then 1 else 0

noncomputable def degree (G : Graph V) (x : V) := mass G (neighbors G x)

noncomputable def closed (G : Graph V) (x : V) : Board V :=
  fun i => if Near G x i then 1 else 0

theorem size_closed (G : Graph V) (x : V) :
    mass G (closed G x) = degree G x + 1 := by
  have e : closed G x = addBoard (neighbors G x) (single x 1) := by
    funext i; by_cases d : i=x
    · subst i; simp [closed,Near,neighbors,single,addBoard,G.irrefl]
    simp [closed,Near,neighbors,single,addBoard,d,Ne.symm d]
  rw [e,mass_add,mass_single]; rfl

omit [DecidableEq V] in
theorem incompatible (a : ¬ Near G x r) (b : ¬ Near G y r)
    (c : ¬ Together G r x y) (i : V) (g : G.adj r i) :
    closed G x i + closed G y i ≤ 1 := by
  by_cases p : Near G x i
  · have u := p.resolve_left (fun h => a (.inr (h.symm ▸ G.symm g)))
    have q : ¬ Near G y i := fun d => c ⟨i,g,u,d.resolve_left
      (fun h => b (.inr (h.symm ▸ G.symm g)))⟩
    simp [closed,p,q]
  simp [closed,p]; split <;> omega

theorem degree_sum (a : ¬ Near G x r) (b : ¬ Near G y r) (c : ¬ Near G z r)
    (xy : ¬ Together G r x y) (xz : ¬ Together G r x z) (yz : ¬ Together G r y z) :
    2*degree G r + degree G x + degree G y + degree G z + 6 ≤ 3*G.order := by
  have s : leBoard (addBoard (scale 2 (closed G r))
      (addBoard (closed G x) (addBoard (closed G y) (addBoard (closed G z) (single r 1)))))
      (fun _ => 3) := by
    intro i
    by_cases e : i=r
    · subst i; simp [closed,scale,addBoard,single,a,b,c,show Near G r r from .inl rfl]
    by_cases f : G.adj r i
    · have p := incompatible a b xy i f
      have q := incompatible a c xz i f
      have k := incompatible b c yz i f
      have u : closed G r i = 1 := by simp [closed,show Near G r i from .inr f]
      simp only [addBoard,single,e,↓reduceIte,scale,u]; omega
    have u : closed G r i = 0 := by simp [closed,Near,Ne.symm e,f]
    simp only [addBoard,single,e,↓reduceIte,scale,u]
    unfold closed; split <;> split <;> split <;> omega
  have t := mass_mono G s
  simp only [mass_add,mass_single,scale_mass,size_closed] at t
  rw [show mass G (fun _ => 3) = G.order*3 from total_const G.verts 3] at t
  omega

theorem degree_three {δ : Nat} (low : ∀ v, δ ≤ degree G v)
    (density : 3*G.order < 2*degree G r + 3*δ + 6) : Three G r := by
  intro x y z a b c
  apply Classical.byContradiction
  intro no
  have w := degree_sum a b c (fun v => no (.inl v))
    (fun v => no (.inr (.inl v))) (fun v => no (.inr (.inr v)))
  have := low x
  have := low y
  have := low z
  omega

theorem dense_target (h : Connected G) {δ : Nat} (low : ∀ v, δ ≤ degree G v)
    (density : 3*G.order < 5*δ + 6) (D : Board V) (pos : 0 < mass G D) :
    piDist G h D ≤ piK G h (mass G D) :=
  target_three h pos (fun i _ => degree_three low (by have := low i; omega))

end Prepub.Payment
