import PairAllowance
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

variable {r : V}

def Four (G : Graph V) (r : V) : Prop :=
  ∀ x y z w, ¬ Near G x r → ¬ Near G y r → ¬ Near G z r → ¬ Near G w r →
    Together G r x y ∨ Together G r x z ∨ Together G r x w ∨
    Together G r y z ∨ Together G r y w ∨ Together G r z w

omit [DecidableEq V] in
theorem Four.two (q : Four G r) : ReachTwo G r := by
  intro x n
  have t : Together G r x x := by
    rcases q x x x x n n n n with a|a|a|a|a|a <;> exact a
  obtain ⟨u,j,k,_⟩ := t
  exact ⟨u,k,G.symm j⟩

theorem four_select (ok : Four G r) : Selects G r 2 := by
  intro U b
  obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=U) (by omega)
  obtain ⟨A,e,_,m⟩ := take_pile G (B:=U) (x:=x) (a:=1) hx
  obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=A) (by omega)
  obtain ⟨B,d,_,n⟩ := take_pile G (B:=A) (x:=y) (a:=1) hy
  obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=B) (by omega)
  obtain ⟨C,f,_,l⟩ := take_pile G (B:=B) (x:=z) (a:=1) hz
  obtain ⟨w,hw⟩ := positive_site (G:=G) (B:=C) (by omega)
  obtain ⟨R,g,_,_⟩ := take_pile G (B:=C) (x:=w) (a:=1) hw
  have choose (i j : V) (s : leBoard (addBoard (single i 1) (single j 1)) U)
      (a : Near G i r ∨ Near G j r ∨ Together G r i j) :
      ∃ W, leBoard W U ∧ mass G W = 2 ∧ Solves G (scale 2 W) r :=
    ⟨_,s,by rw [mass_add,mass_single,mass_single],pair_gate a⟩
  have xy := choose x y (by rw [e,d]; intro i; unfold addBoard; omega)
  have xz := choose x z (by rw [e,d,f]; intro i; unfold addBoard; omega)
  have yz := choose y z (by rw [e,d,f]; intro i; unfold addBoard; omega)
  have xw := choose x w (by rw [e,d,f,g]; intro i; unfold addBoard; omega)
  have yw := choose y w (by rw [e,d,f,g]; intro i; unfold addBoard; omega)
  have zw := choose z w (by rw [e,d,f,g]; intro i; unfold addBoard; omega)
  by_cases px : Near G x r
  · exact xy (.inl px)
  by_cases py : Near G y r
  · exact xy (.inr (.inl py))
  by_cases pz : Near G z r
  · exact xz (.inr (.inl pz))
  by_cases pw : Near G w r
  · exact xw (.inr (.inl pw))
  rcases ok _ _ _ _ px py pz pw with a|a|a|a|a|a
  · exact xy (.inr (.inr a))
  · exact xz (.inr (.inr a))
  · exact xw (.inr (.inr a))
  · exact yz (.inr (.inr a))
  · exact yw (.inr (.inr a))
  exact zw (.inr (.inr a))

theorem target_four (h : Connected G) (pos : 0 < mass G D)
    (ok : ∀ r, 0 < D r → Four G r) :
    piDist G h D ≤ piK G h (mass G D) :=
  target_four_pairs h pos (fun i p => (ok i p).two) (fun i p => four_select (ok i p))

open scoped Classical

theorem degree_sum_four (a : ¬ Near G x r) (b : ¬ Near G y r)
    (c : ¬ Near G z r) (d : ¬ Near G w r)
    (xy : ¬ Together G r x y) (xz : ¬ Together G r x z) (xw : ¬ Together G r x w)
    (yz : ¬ Together G r y z) (yw : ¬ Together G r y w) (zw : ¬ Together G r z w) :
    3*degree G r + degree G x + degree G y + degree G z + degree G w + 8 ≤ 4*G.order := by
  have s : leBoard (addBoard (scale 3 (closed G r))
      (addBoard (closed G x) (addBoard (closed G y)
        (addBoard (closed G z) (addBoard (closed G w) (single r 1)))))) (fun _ => 4) := by
    intro i
    by_cases e : i=r
    · subst i; simp [closed,scale,addBoard,single,a,b,c,d,show Near G r r from .inl rfl]
    by_cases f : G.adj r i
    · have := incompatible a b xy i f
      have := incompatible a c xz i f
      have := incompatible a d xw i f
      have := incompatible b c yz i f
      have := incompatible b d yw i f
      have := incompatible c d zw i f
      have u : closed G r i = 1 := by simp [closed,show Near G r i from .inr f]
      simp only [addBoard,single,e,↓reduceIte,scale,u]; omega
    have u : closed G r i = 0 := by simp [closed,Near,Ne.symm e,f]
    simp only [addBoard,single,e,↓reduceIte,scale,u]
    have small (v : V) : closed G v i ≤ 1 := by unfold closed; split <;> omega
    have := small x
    have := small y
    have := small z
    have := small w
    omega
  have t := mass_mono G s
  simp only [mass_add,mass_single,scale_mass,size_closed] at t
  rw [show mass G (fun _ => 4) = G.order*4 from total_const G.verts 4] at t
  omega

theorem degree_four {δ : Nat} (low : ∀ v, δ ≤ degree G v)
    (density : 4*G.order < 3*degree G r + 4*δ + 8) : Four G r := by
  intro x y z w a b c d
  apply Classical.byContradiction
  intro no
  have m := degree_sum_four a b c d (fun k => no (.inl k))
    (fun k => no (.inr (.inl k))) (fun k => no (.inr (.inr (.inl k))))
    (fun k => no (.inr (.inr (.inr (.inl k)))))
    (fun k => no (.inr (.inr (.inr (.inr (.inl k))))))
    (fun k => no (.inr (.inr (.inr (.inr (.inr k))))))
  have := low x
  have := low y
  have := low z
  have := low w
  omega

theorem dense_target_four (h : Connected G) {δ : Nat} (low : ∀ v, δ ≤ degree G v)
    (density : 4*G.order < 7*δ + 8) (D : Board V) (pos : 0 < mass G D) :
    piDist G h D ≤ piK G h (mass G D) :=
  target_four h pos (fun i _ => degree_four low (by have := low i; omega))

end Prepub.Payment
