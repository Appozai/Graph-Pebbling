import ReservePlan
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {P R : Board V}

/-- Match direct pairs until no unmatched pair can pay a remaining request. -/
theorem maximal (G : Graph V) (P D : Board V) :
    ∃ Q L R E, P = addBoard Q R ∧ D = addBoard L E ∧ mass G Q = mass G L ∧
      CoversDist G (scale 2 Q) L ∧
      ∀ x y, 0 < R x → 0 < E y → ¬ Near G x y := by
  induction hn : mass G D using Nat.strongRecOn generalizing P D with
  | ind n ih =>
    by_cases step : ∃ x y, 0 < P x ∧ 0 < D y ∧ Near G x y
    · obtain ⟨x,y,g,b,a⟩ := step
      obtain ⟨T,pe,_,_⟩ := take_pile G (B:=P) (x:=x) (a:=1) g
      obtain ⟨K,de,_,m⟩ := take_pile G (B:=D) (x:=y) (a:=1) b
      obtain ⟨Q,L,R,E,r,s,t,j,k⟩ := ih _ (by omega : mass G K < n) T K rfl
      refine ⟨addBoard Q (single x 1),addBoard L (single y 1),R,E,?_,?_,?_,?_,k⟩
      · rw [pe,r]; funext i; simp only [addBoard]; omega
      · rw [de,s]; funext i; simp only [addBoard]; omega
      · rw [mass_add,mass_add,mass_single,mass_single,t]
      rw [double_join,show scale 2 (single x 1) = single x 2 by
        funext i; by_cases l:i=x <;> simp [scale,single,l]]
      exact coversDist_add G j (one_pair a)
    let Z : Board V := fun _ => 0
    exact ⟨Z,Z,P,D,by funext i; simp [Z,addBoard],by funext i; simp [Z,addBoard],
      rfl,⟨_,.refl _,fun i => Nat.zero_le _⟩,fun x y p q w => step ⟨x,y,p,q,w⟩⟩

theorem single_rest (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (empty : ∀ i, 0 < D i → C i = 0)
    (sum : D = addBoard B E) (sub : leBoard P (pairs C)) (eq : mass G P = mass G B)
    (win : CoversDist G (scale 2 P) B) (one : ¬ spread E) :
    CoversDist G C D := by
  by_cases z : mass G E = 0
  · obtain ⟨y,q⟩ := positive_site pos
    have e : E = single y 0 := by
      funext i; simp [single,total_eq_zero_iff.mp z i (G.complete i)]
    rw [e] at sum; exact except_one h q empty (cash y q) sum sub eq win
  obtain ⟨y,q⟩ := positive_site (G:=G) (B:=E) (by omega)
  have a : 0 < D y := by rw [sum]; unfold addBoard; omega
  rw [one_site y q one] at sum
  exact except_one h a empty (cash y a) sum sub eq win

def Joint (G : Graph V) (P E : Board V) :=
  ∀ x z y, 0 < P x → 0 < P z → 0 < E y → Together G y x z

theorem joint_pay (joint : Joint G P E) (enough : 2 * mass G E ≤ mass G P) :
    CoversDist G (scale 2 P) E := by
  induction hn : mass G E using Nat.strongRecOn generalizing P E with
  | ind n ih =>
    by_cases zero : mass G E = 0
    · exact noDemand G _ zero
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=E) (by omega)
    obtain ⟨T,e,s,m⟩ := take_pile G (B:=E) (x:=y) (a:=1) hy
    obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=P) (by omega)
    obtain ⟨U,a,r,l⟩ := take_pile G (B:=P) (x:=x) (a:=1) hx
    obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=U) (by omega)
    obtain ⟨W,b,d,o⟩ := take_pile G (B:=U) (x:=z) (a:=1) hz
    have j := direct (joint _ _ _ hx (Nat.lt_of_lt_of_le hz (r z)) hy)
    have sub (i : V) (p : 0 < W i) := Nat.lt_of_lt_of_le p (Nat.le_trans (d i) (r i))
    have w := ih _ (by omega : mass G T < n) (P:=W) (E:=T)
      (fun i u v p q g => joint _ _ _ (sub i p) (sub u q) (Nat.lt_of_lt_of_le g (s v)))
      (by omega) rfl
    rw [e,show P = addBoard W (tokens x z) by
      rw [a,b]; funext i; simp only [tokens,addBoard]; omega,double_join]
    exact coversDist_add G w j

end Prepub.Reserve
