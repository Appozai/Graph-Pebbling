import StackOnset
open GraphPebbling.Core
namespace Prepub.Table
open Prepub.Demand
variable {V : Type} {G : Graph V} {C : Board V} {x y : V} {m t : Nat} [DecidableEq V]

theorem repeat_loss (far : HasDist G x y m) (b : 3*G.order*2^m ≤ C x + 1)
    (loss : ¬ Delivers G C y t) (k : Nat) :
    ¬ Delivers G (addBoard C (single x (k*2^m))) y (t+k) := by
  induction k with
  | zero =>
    have e : addBoard C (single x (0*2^m)) = C := by funext v; simp [addBoard,single]
    rwa [e,Nat.add_zero]
  | succ k ih =>
    intro win
    have n : 0 < G.order := List.length_pos_of_mem (G.complete x)
    have q : 0 < 2^m := Nat.one_le_two_pow
    have big : 3*G.order*2^m < addBoard C (single x ((k+1)*2^m)) x + G.order := by
      rw [Nat.succ_mul k]; simp only [addBoard,single,↓reduceIte]; omega
    have a := drop_distant far big win
    have eq : minus (addBoard C (single x ((k+1)*2^m))) (single x (2^m)) =
        addBoard C (single x (k*2^m)) := by
      funext v; by_cases e : v=x <;> simp [minus,addBoard,single,e,Nat.succ_mul] <;> omega
    rw [eq,show t+k.succ-1=t+k by omega] at a
    exact ih a

/-- Every losing board within one of the distance bound or above it
    contains a fixed pile on which one may extend all later losses. -/
theorem fixed_source (h : Connected G) (cap : ∀ x, d h x y ≤ m)
    (large : onset G.order ≤ t) (massive : t*2^m ≤ mass G C+1)
    (loss : ¬ Delivers G C y t) :
    ∃ x, HasDist G x y m ∧ ∀ k, ¬ Delivers G (addBoard C (single x (k*2^m))) y (t+k) := by
  obtain ⟨x,b⟩ := large_pile G y large massive
  have n : 0 < G.order := List.length_pos_of_mem (G.complete y)
  have p : 0 < 2^m := Nat.one_le_two_pow
  have rich : G.order*2^m ≤ C x := by
    rw [Nat.mul_assoc] at b
    have := Nat.mul_pos n p
    omega
  have eq : d h x y = m := Nat.le_antisymm (cap x)
    (Nat.le_of_not_gt fun z => loss (near_hit h cap z rich massive (many G y large)))
  have far : HasDist G x y m := by rw [←eq]; exact metric h x y
  exact ⟨x,far,repeat_loss far b loss⟩

theorem later_upper (h : Connected G) (cap : ∀ x, d h x y ≤ m)
    {a : Nat} (large : G.order*2^m ≤ a) (bound : HasRootedUpper G y t a) (k : Nat) :
    HasRootedUpper G y (t+k) (a+k*2^m) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    intro B big
    rw [Nat.succ_mul] at big
    have p : 0 < 2^m := Nat.one_le_two_pow
    obtain ⟨x,_,u⟩ := exists_ge_of_total_gt G.verts B (2^m)
      (show G.order*2^m < mass G B by omega)
    obtain ⟨R,e,_,z⟩ := take_pile G (show 2^m ≤ B x by omega)
    have one : Delivers G (single x (2^m)) y 1 :=
      delivers_of_walkLen G (metric h x y).1
        (by simpa [single] using Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (cap x))
    exact (delivers_split G B y (t+k) 1).mpr
      ⟨R,_,by rw [←e]; exact leBoard_refl _,ih R (by omega),one⟩

theorem rooted_tail (h : Connected G) (cap : ∀ x, d h x y ≤ m)
    (attain : ∃ x, HasDist G x y m) (large : onset G.order ≤ t) (k : Nat) :
    piRooted G h y (t+k) = piRooted G h y t + k*2^m := by
  obtain ⟨v,hv⟩ := attain
  have b := pile_lower h (single y t) v
  rw [single_bill,piDist_single_eq_piRooted,cost,dist_eq h hv] at b
  have n : 0 < G.order := List.length_pos_of_mem (G.complete y)
  have g := many G y large
  have p := Nat.mul_pos (show 0 < t by omega) (show 0 < 2^m from Nat.one_le_two_pow)
  apply Nat.le_antisymm
  · apply piRooted_le_of_upper
    exact later_upper h cap (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) b)
      (piRooted_spec G h y t).1 k
  obtain ⟨C,size,loss⟩ := (piRooted_spec G h y t).2 (by omega)
  obtain ⟨x,_,l⟩ := fixed_source h cap large (C:=C) (by omega) loss
  have := piRooted_gt_of_fail _ h _ _ (l k)
  rw [mass_add,mass_single] at this
  omega

/-- Uniform in the diameter. The same root, source and losing board
    certify every subsequent global stacked price. -/
theorem global_witness (h : Connected G) (diam : HasDiam G m) (large : onset G.order ≤ t) :
    ∃ y x C, HasDist G x y m ∧ mass G C + 1 = piK G h t ∧
      ∀ k, (¬ Delivers G (addBoard C (single x (k*2^m))) y (t+k)) ∧
        piK G h (t+k) = piK G h t + k*2^m ∧
        piRooted G h y (t+k) = piK G h (t+k) := by
  obtain ⟨v,_,_⟩ := diam.2
  have n : 0 < G.order := List.length_pos_of_mem (G.complete v)
  have g := many G v large
  have b := stack_floor h diam t
  have p := Nat.mul_pos (show 0 < t by omega) (show 0 < 2^m from Nat.one_le_two_pow)
  obtain ⟨y,C,size,loss⟩ := (piK_spec G h t).2 (by omega)
  obtain ⟨x,a,l⟩ := fixed_source h (fun z => bounded h diam z y) large (C:=C) (by omega) loss
  refine ⟨y,x,C,a,by omega,fun k => ⟨l k,?_⟩⟩
  have lower := piRooted_gt_of_fail _ h _ _ (l k)
  rw [mass_add,mass_single] at lower
  have u : piK G h (t+k) ≤ piK G h t + k*2^m :=
    piK_le_of_upper G h _ fun r => later_upper h (fun z => bounded h diam z r)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) b) ((piK_spec G h t).1 r) k
  have := piRooted_le_piK G h y (t+k)
  omega

theorem global_tail (h : Connected G) (diam : HasDiam G m)
    (large : onset G.order ≤ t) (k : Nat) :
    piK G h (t+k) = piK G h t + k*2^m := by
  obtain ⟨_,_,_,_,_,p⟩ := global_witness h diam large
  exact (p k).2.1
end Prepub.Table
