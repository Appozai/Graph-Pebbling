import SmallExtra
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.SmallPrice
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v g : V}
  {B : Board V} {c : Connected G} {T U : V → Prop}

theorem Stock.counts (h : Stock G c r B) (w : Prism.Within G r)
    (p : piRooted G c r 1≤9) :
    count G (busy G r B) ≤ count G (Zero.freeGate G r B) ∧
    1+2*count G (busy G r B)+count G (distant G r) ≤ G.order ∧
    mass G B+1+count G (Zero.freeGate G r B) ≤ G.order+2*count G (busy G r B)+
      2*count G (distant G r)+2*count G (heavy G r B) := by
  classical
  have k := thm_odd2pp_failure_structure_part4 G c r _ (Nat.le_refl _) B h.fail
  have act : count G (busy G r B) ≤ count G (Zero.freeGate G r B) := by
    apply Zero.injection G _ _ G.adj
    · intro i j; obtain ⟨g,e,f⟩ := j.1.2
      exact ⟨g,⟨f,k.2.1 i g e f j.2⟩,e⟩
    intro g t i j a b e f
    exact Classical.byContradiction (fun n => by have := k.2.2 i j g n e f t.1 a.2; have := b.2; omega)
  have order : G.order=mass G (fun _ => 1) := by simp [Graph.order,mass,total_const]
  have one : 1=mass G (single r 1) := (mass_single _ _ _).symm
  have cover : 1+count G (busy G r B)+count G (Zero.freeGate G r B)+count G (distant G r)≤G.order := by
    rw [one,order]; unfold count mass; simp only [←total_add]
    apply total_le_total; intro i _
    by_cases t : i=r
    · subst i; simp [single,mark,busy,Zero.freeGate,middle,distant,Away,G.irrefl]
    by_cases a : G.adj i r
    · simp [single,mark,busy,Zero.freeGate,middle,distant,Away,t,a]; split <;> omega
    by_cases b : Exit G r i <;> simp [single,mark,busy,Zero.freeGate,middle,distant,Away,t,a,b] <;>
      (try split) <;> omega
  refine ⟨act,by omega,?_⟩
  rw [one,order]; unfold count mass; simp only [←total_scale_left,←total_add]
  apply total_le_total; intro i _
  by_cases t : i=r
  · subst i; simp [single,mark,busy,Zero.freeGate,middle,distant,Away,G.irrefl,h.zero]
  by_cases a : G.adj i r
  · have := h.gate a
    simp [single,mark,Zero.freeGate,t,a]; split <;> omega
  by_cases b : Exit G r i
  · obtain ⟨g,e,f⟩ := b
    have := k.1 i g e f
    by_cases z : 2≤B i
    · have j : busy G r B i := ⟨⟨⟨t,a⟩,g,e,f⟩,z⟩
      simp [single,mark,Zero.freeGate,t,a,j]; omega
    simp [single,mark,Zero.freeGate,t,a]; omega
  have d : distant G r i := ⟨⟨t,a⟩,b⟩
  have m : B i≤5 := by
    rcases h.odds with o|o
    · by_cases v : piRooted G c r 1=9
      · exact h.nine d o v
      have := h.eight d o (by omega); omega
    exact h.extra w d p o
  by_cases l : 4≤B i <;> simp [single,mark,Zero.freeGate,t,a,d,heavy,l] <;> omega

theorem Stock.impossible (h : Stock G c r B) (w : Prism.Within G r)
    (p : piRooted G c r 1≤9) : False := by
  classical
  by_cases b : ∃ x, distant G r x
  · obtain ⟨x,d⟩ := b
    have f := high_price c d
    have l := deep_size c d
    have n := piRooted_ge_order G c r
    have m := h.size
    obtain ⟨a,k,o⟩ := h.counts w p
    have i := sub (T:=heavy G r B) (U:=distant G r) G (fun _ t => t.1)
    have mh : 0<count G (heavy G r B) := by omega
    obtain ⟨v,j⟩ := (positive G _).mp mh
    have z := miss (T:=busy G r B) c j.1 (fun u s => ⟨s.1, fun e => by
      have := h.no_pair j s.1 e; have := s.2; omega⟩)
    have tight : count G (heavy G r B) = count G (distant G r) := by omega
    have all (y) (t : distant G r y) : heavy G r B y := by
      apply Classical.byContradiction; intro no
      have q : count G (heavy G r B)+1≤count G (distant G r) := by
        rw [show 1=mass G (single y 1) from (mass_single _ _ _).symm]
        unfold count mass; rw [←total_add]
        apply total_le_total; intro u _
        by_cases s : u=y
        · subst u; simp [single,mark,t,no]
        by_cases z : heavy G r B u
        · simp [single,mark,s,z,z.1]
        simp [single,mark,s,z]
      omega
    have emp : count G (busy G r B) = 0 := by
      apply Nat.eq_zero_of_le_zero; apply Nat.le_of_not_gt; intro t
      obtain ⟨u,s⟩ := (positive _ _).mp t
      obtain ⟨y,dy,e⟩ := hit_all c d (by omega) s.1
      have := h.no_pair (all y dy) s.1 e; have := s.2; omega
    have hit : ∃ u g, G.adj v u ∧ G.adj u g ∧ G.adj g r := by
      obtain ⟨t,s,tv⟩ := w v
      cases tv with
      | refl => exact (j.1.1.1 rfl).elim
      | step e t =>
        cases t with
        | refl => exact (j.1.1.2 e).elim
        | step a t =>
          cases t with
          | refl => exact (j.1.2 ⟨_,e,a⟩).elim
          | step t b =>
            cases b with
            | refl => exact ⟨_,_,e,a,t⟩
            | step => omega
    obtain ⟨_,g,e,f,k⟩ := hit
    have := (positive G (Zero.freeGate G r B)).mpr ⟨g,k,h.edge j.1 j.2 e f k⟩
    omega
  apply h.fail.1
  apply thm_ecc_le_2_rooted_odd2pp G c r _ B h.fail.2
  intro i
  by_cases t : i=r
  · exact Or.inl t
  by_cases s : G.adj i r
  · exact Or.inr (Or.inl s)
  exact Or.inr (Or.inr (Classical.byContradiction (fun z => b ⟨_,⟨t,s⟩,z⟩)))
end Prepub.SmallPrice
