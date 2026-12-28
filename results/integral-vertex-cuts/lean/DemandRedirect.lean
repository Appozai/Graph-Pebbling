import DemandStates
import UniversalSaving
open GraphPebbling.Core TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {C A D : Board V} {t : Nat} {y : V} [DecidableEq V]

/-- In a stack of t disjoint deliveries, a mark spent on one delivery
cannot be charged to any of the remaining deliveries. -/
theorem marked_part (extra : Extra D A) (zero : A y = 0)
    (room : t ≤ D y) (win : Delivers G (addBoard C A) y t) :
    ∃ B, leBoard B D ∧ mass G B = t ∧ CoversDist G C B := by
  induction t generalizing C A D with
  | zero =>
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,total_zero_of_all_zero (fun _ _ => rfl),
      C,.refl _,fun _ => Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G _ y 1 t).mp (by rw [Nat.add_comm]; exact win)
    let U := realPart C L
    let F := minus L U
    have su : leBoard U C := real_sub _ _
    have sf : leBoard F A := by
      intro x; have := s x; simp only [addBoard,F,U,realPart,minus] at *; omega
    have e : L = addBoard U F := by
      funext x; simp only [addBoard,F,U,realPart,minus]; omega
    have f0 : F y = 0 := by have := sf y; omega
    have choice : ∃ x, (x = y ∨ 0 < F x) ∧ Solves G U x := by
      obtain ⟨E,w,b⟩ := l
      rw [e] at w
      have ff : Extra F F := fun x =>
        ⟨Nat.le_trans (sf x) (extra x).1,fun h => h⟩
      rcases first_hit ff w with ⟨x,p,a⟩|⟨B,rB,rfl⟩
      · exact ⟨x,.inr p,a⟩
      · exact ⟨y,.inl rfl,B,rB,by simpa [addBoard,f0] using b⟩
    obtain ⟨x,hx,a⟩ := choice
    have hxD : 1 ≤ D x := by
      rcases hx with rfl|p
      · omega
      exact (extra x).2 (Nat.lt_of_lt_of_le p (sf x))
    obtain ⟨E,de,_,_⟩ := take_pile G (B:=D) (x:=x) (a:=1) hxD
    have ex : Extra E (minus A F) := by
      intro z
      have eq := congrFun de z
      have := extra z
      simp only [addBoard,single] at eq
      refine ⟨Nat.le_trans (Nat.sub_le ..) this.1,?_⟩
      intro p
      unfold minus at p
      have pos := this.2 (by omega)
      by_cases h : z = x
      · subst z; rcases hx with rfl|q <;> omega
      simp only [h,↓reduceIte] at eq; omega
    have ry : t ≤ E y := by
      have b := congrFun de y
      simp only [addBoard,single] at b; split at b <;> omega
    have rem : leBoard R (addBoard (minus C U) (minus A F)) := by
      intro z; have := s z
      simp only [addBoard,U,realPart,F,minus] at *; omega
    obtain ⟨B,sub,m,b⟩ := ih ex (by unfold minus; omega) ry (delivers_mono G rem r)
    refine ⟨addBoard B (single x 1),?_,by rw [mass_add,mass_single,m],?_⟩
    · rw [de]; exact fun z => Nat.add_le_add_right (sub z) _
    · have c := coversDist_add G b (delivers_iff_coversDist_single.mp a)
      rw [subtract su] at c
      exact c

/-- Arbitrarily many requests can be redirected if the designated site
has room for the bounded residual stack. -/
theorem redirect (h : Connected G) {m : Nat} (diam : HasDiam G m)
    (extra : Extra D A) (zero : A y = 0)
    (room : cutoff G.order (2^m) ≤ D y) (totalD : t ≤ mass G D)
    (big : t * 2^m ≤ mass G C + G.order) (win : Delivers G (addBoard C A) y t) :
    ∃ B, leBoard B D ∧ mass G B = t ∧ CoversDist G C B := by
  induction t using Nat.strongRecOn generalizing C with
  | ind t ih =>
    by_cases small : t ≤ D y
    · exact marked_part extra zero small win
    have peel : Peel G (2^m) C A y t := by
      apply Classical.byContradiction
      intro bad
      have := peel_or_bound (Nat.pow_pos (by decide)) big win bad
      omega
    obtain ⟨k,S,hk,kt,s,sub,r⟩ := peel
    have count := minus_mass G sub
    rw [scale_mass,s,Nat.mul_comm (2^m)] at count
    have size : (t-k)*2^m ≤ mass G (minus C (scale (2^m) S)) + G.order := by
      rw [Nat.sub_mul]; omega
    obtain ⟨B,bd,mb,b⟩ := ih (t-k) (by omega) (by omega) size r
    have := minus_mass G bd
    obtain ⟨E,es,me⟩ := trim_board G (minus D B) k (by omega)
    refine ⟨addBoard B E,?_,?_,?_⟩
    · intro x; have := es x; have := bd x
      simp only [addBoard,minus] at *; omega
    · rw [mass_add,mb,me]; omega
    · have c := coversDist_add G b (chunk_play h diam S E (by omega))
      rw [subtract sub] at c
      exact c

end Prepub.Demand
