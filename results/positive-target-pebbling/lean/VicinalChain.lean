import VicinalStack
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

variable [DecidableEq V]

theorem chain_cover (h : Connected G) (pos : 0 < mass G D) (cash : Priced h C D)
    (chain : Chain G D) : CoversDist G C D := by
  apply Classical.byContradiction; intro bad
  obtain ⟨money,p,empty,f⟩ := disjoint_reduction h pos cash bad
  have l : Chain G (minus D C) := fun x y a b => chain x y
    (Nat.lt_of_lt_of_le a (Nat.sub_le ..)) (Nat.lt_of_lt_of_le b (Nat.sub_le ..))
  obtain ⟨y,a,b⟩ := bottom l p
  apply f
  apply flexible_cover h a (money _ a)
  intro U s win z u
  exact redirect (b _ u) (Nat.eq_zero_of_le_zero (Nat.le_trans (s y)
    (Nat.le_of_eq (empty _ a)))) win

theorem chain_price (h : Connected G) (pos : 0 < mass G D) (chain : Chain G D)
    (P : Nat) (price : ∀ y, 0 < D y → piRooted G h y (mass G D) ≤ P) :
    piDist G h D + supportSize G D ≤ P + 1 := by
  obtain ⟨y,hy⟩ := positive_site pos
  have low : supportSize G D ≤ P := by
    have q := price y hy
    have a : piRooted G h y 1 ≤ piRooted G h y (mass G D) := by
      apply piRooted_le_of_upper
      intro A m; obtain ⟨F,w,g⟩ := (piRooted_spec G h y _).1 A m
      exact ⟨F,w,by omega⟩
    have := GraphPebbling.PaperD.piRooted_ge_order G h y
    have := (TargetSaving.size G D pos).2.1
    omega
  have high : piDist G h D ≤ P+1-supportSize G D := by
    apply piDist_le_of_upper
    intro C money
    exact chain_cover h pos (fun i hi => by have := price i hi; omega) chain
  omega

theorem strong_chain (h : Connected G) (pos : 0 < mass G D) (chain : Chain G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  chain_price h pos chain _ (fun y _ => piRooted_le_piK G h y _)

/-- With only one exceptional singleton, some disjoint payment
    for each output can be kept if every single hit can avoid it. -/
theorem ignore_one (empty : C x = 0) (ne : x ≠ y) (easy : Below G x y)
    (win : Delivers G (addBoard C (single x 1)) y t) : Delivers G C y t := by
  induction t generalizing C with
  | zero => exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G _ y 1 t).mp (by rw [Nat.add_comm]; exact win)
    let U := realPart C L
    let B := minus C U
    have u : leBoard U C := real_sub _ _
    have c : leBoard L (addBoard U (single x 1)) := by
      intro i; have := s i; simp only [U,realPart,addBoard] at *; omega
    have first : Solves G U y := by
      rcases solves_add_single_cases G ne (solves_mono G c l) with a|a
      · exact a
      exact redirect easy (Nat.eq_zero_of_le_zero (Nat.le_trans (u x) (by omega))) a
    have b : leBoard R (addBoard B (single x 1)) := by
      intro i; have := s i; simp only [B,minus,U,realPart,addBoard] at *; omega
    have rest := ih (C:=B) (by simp [B,minus,empty]) (delivers_mono G b r)
    rw [Nat.add_comm]; apply (delivers_split G _ y 1 t).mpr
    exact ⟨U,B,by intro i; have := u i; simp only [B,minus,addBoard]; omega,first,rest⟩

end Prepub.Vicinal
