import ReserveAugment
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {Q L R M : Board V}

/-- In every free payment only x may have a pair, and any temporary
    marks in this payment are outside the closed neighborhood of x. -/
structure Free (G : Graph V) (x y : V) (C A Q U M : Board V) (n : Nat) : Prop where
  stock : leBoard U C
  marks : leBoard M A
  remote : ∀ i, Near G x i → M i = 0
  few : ∀ i, i ≠ x → U i ≤ 1
  kept : ∀ i, i ≠ x → pairs (minus C U) i = Q i
  hit : Solves G (addBoard U M) y
  rest : Delivers G (addBoard (minus C U) (minus A M)) y n

theorem extract (site : Q y = 0)
    (out : ∀ i, i ≠ x → pairs C i = Q i)
    (bound : part G (nx G x) A ≤ Q x)
    (win : Delivers G (addBoard C A) y (mass G Q + k + 1)) :
    ∃ U M, Free G x y C A Q U M (mass G Q + k) := by
  let T := fun i => if i=x then 0 else Q i
  let H := fun i => if nx G x i then A i else 0
  let S := minus C (scale 2 T)
  let W := minus A H
  have mh : mass G H ≤ Q x := bound
  have mt : mass G T + Q x = mass G Q := by
    rw [←mass_single G x (Q x),←mass_add]
    exact congrArg (mass G) (show addBoard T (single x (Q x)) = Q by
      funext i; by_cases e : i=x <;> simp [T,addBoard,single,e])
  have w : Delivers G (addBoard (addBoard (addBoard S W) H) (scale 2 T)) y
      (mass G Q + k + 1) := by
    apply delivers_mono G _ win
    intro i; simp only [addBoard,S,W,minus]; omega
  obtain ⟨F,sub,f,d⟩ := avoid_pairs (P:=T) (by simp [T,site]) w (by omega)
  let U := realPart S F
  let M := minus F U
  have u : leBoard U S := real_sub _ _
  have m : leBoard M W := by
    intro i; have := sub i; simp only [M,U,realPart,minus,addBoard] at *; omega
  have eq : F = addBoard U M := by
    funext i; simp only [M,U,realPart,minus,addBoard]; omega
  refine ⟨U,M,fun i => Nat.le_trans (u i) (Nat.sub_le ..),
    fun i => Nat.le_trans (m i) (Nat.sub_le ..),?_,?_,?_,by rw [←eq]; exact f,?_⟩
  · intro i e; have := m i; simpa [W,H,nx,e,minus] using this
  · intro i e; have a := u i; have b := out i e
    simp only [S,minus,scale,T,e,↓reduceIte,pairs] at a b; omega
  · intro i e; have a := u i; have b := out i e
    simp only [S,minus,scale,T,e,↓reduceIte,pairs] at a b ⊢; omega
  rw [Nat.add_sub_cancel] at d
  apply delivers_mono G _ d
  intro i
  have ts : 2 * T i ≤ C i := by
    by_cases e : i=x
    · simp [T,e]
    have a := out i e; simp only [T,e,↓reduceIte,pairs] at *; omega
  have hs : H i ≤ A i := by unfold H; split <;> omega
  have b := congrFun eq i
  have q := u i
  have j := m i
  simp only [S,W,scale,minus,addBoard] at b q j ⊢; omega

theorem relock (out : ∀ i, i ≠ x → pairs C i = Q i)
    (thin : ∀ i, A i ≤ 1) (apart : ∀ i, 0 < A i → C i = 0)
    (off : C y = 0) (clear : A y = 0)
    (win : Delivers G (addBoard C A) y (mass G Q + k)) : leBoard Q (pairs C) := by
  obtain ⟨l,u,b,_,_,ord,g⟩ := ranges (F:=fun _ => true) thin apart off clear (by simp) win
  have z : l ≤ 0 := by simpa [part,other,mass,total_const] using b
  obtain ⟨B,R,s,_,n,_⟩ := g 0 z (Nat.zero_le _)
  have m : mass G Q ≤ mass G (pairs C) := by
    refine Nat.le_trans (show mass G Q ≤ mass G R by omega) ?_
    apply mass_mono; intro i; have := s i
    simp only [pairs,addBoard,scale] at *; omega
  intro i
  by_cases e : i=x
  · subst i
    apply Nat.le_of_not_gt; intro p
    have l : leBoard (addBoard (pairs C) (single x 1)) Q := by
      intro j; by_cases a : j=x
      · subst j; simp [single,addBoard]; omega
      simp [single,addBoard,a,out _ a]
    have := mass_mono G l; rw [mass_add,mass_single] at this; omega
  exact Nat.le_of_eq (out _ e).symm

end Prepub.Reserve
