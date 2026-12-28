import ParityDepth
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Parity
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {J : Graph V} {D l : Nat} {s : Fin (D-3) → Nat}

omit [DecidableEq V] in
theorem preserve {B C : Board V} {n : Nat} (play : ZeroLossReachN J n B C) (x : V) :
    (B x = 0 → C x=0) ∧ B x/2 ≤ C x/2+n := by
  induction play with
  | zero => simp
  | @succ n A E F h st ih =>
    obtain ⟨u,v,_,pu,ov,a,b,r⟩ := st
    by_cases j : x=u
    · subst x; omega
    by_cases k : x=v
    · subst x; omega
    rw [r x j k]; omega

/-- On any graph, a donor supported on the two outermost levels and a
receiver stack at the last level admit this bound on successful play. -/
theorem potential {B C : Board V} {n : Nat} (play : ZeroLossReachN J n B C)
    (f : V → Nat) (hi : ∀ y, f y ≤ D) (lip : ∀ {u v}, J.adj u v → f u ≤ f v+1)
    (x r : V) (far : f x=D) (root : f r=0) (outer : ∀ y, B y ≠ 0 → D ≤ f y+1)
    (a : Nat) (ok : Solves J (addBoard (single x a) (halfFloor C)) r) :
    2^D+B x/2 ≤ a+2*pairSum J B+n := by
  let F := addBoard (single x a) (halfFloor C)
  let w y := 2^(D-f y)
  have bound (y) : F y*w y + single x (C x/2) y ≤ single x a y + 2*(C y/2) := by
    by_cases h : y=x
    · subst y; simp [F,w,far,addBoard,halfFloor,single]; omega
    by_cases z : B y=0
    · have v := (preserve play y).1 z
      simp [F,addBoard,halfFloor,single,h,v]
    have e : w y ≤ 2 := Nat.pow_le_pow_right (n:=2) (by decide)
      (show D-f y ≤ 1 by have := outer y z; omega)
    have p := Nat.mul_le_mul_left (C y/2) e
    simp [F,addBoard,halfFloor,single,h]; omega
  have up := total_le_total (xs:=J.verts) (fun y _ => bound y)
  rw [total_add,total_add,total_scale_left] at up
  change total J.verts (fun y => F y*w y) + mass J (single x (C x/2)) ≤
    mass J (single x a)+2*pairSum J C at up
  rw [mass_single,mass_single,pairs_invariant play] at up
  obtain ⟨E,p,h⟩ := ok
  have dn := dyadic_potential_reach J D f hi lip p
  have e := Nat.le_trans (le_total_of_mem (f:=fun y => E y*w y) (J.complete r)) dn
  change E r * w r ≤ total J.verts (fun y => F y*w y) at e
  have wr : w r = 2^D := by simp [w,root]
  rw [wr] at e
  have low := Nat.le_trans (Nat.mul_le_mul_right _ h) e
  have := (preserve play x).2
  omega

abbrev donor (s : Fin (D-3) → Nat) (l : Nat) : Board (X s l) :=
  lambdaBqS (5*M D-1) (fun _ => false)
abbrev amount (D l : Nat) := 3*M D-l+1
abbrev stack (s : Fin (D-3) → Nat) (l : Nat) : Board (X s l) := single .vx (amount D l)

theorem losing (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hl : l ≤ M D) :
    ¬ Delivers (H s l) (donor s l) .v0 2 := by
  have aux (u : Nat) (hu : u ≤ M D) :
      ¬ Delivers (H s (M D-u)) (donor s (M D-u)) .v0 2 := by
    let S : X s (M D-u) → Bool := fun _ => false
    have z : botSetSize S = 0 := total_zero_of_all_zero fun _ _ => total_zero_of_all_zero fun _ _ => rfl
    have hm : 1 ≤ M D := Nat.one_le_pow _ _ (by decide)
    exact (thm_lambda_single_delivery_bound D u s hD hs hu (5*M D-1) S
      (by change 2*M D ≤ _; omega) (by change _ ≤ 5*M D-1; omega)).2
  have h := aux (M D-l) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hl] at h; exact h

theorem sizes (s : Fin (D-3) → Nat) (l : Nat) (hl : l ≤ M D) :
    mass (H s l) (stack s l) + mass (H s l) (donor s l) = 2*(8*M D) ∧
    mass (H s l) (donor s l) + oddCount (H s l) (donor s l) = 2*(8*M D+l) ∧
    pairSum (H s l) (donor s l) = 5*M D-1 := by
  let S : X s l → Bool := fun _ => false
  have z : botSetSize S = 0 := total_zero_of_all_zero fun _ _ => total_zero_of_all_zero fun _ _ => rfl
  have hm : 1 ≤ M D := Nat.one_le_pow _ _ (by decide)
  obtain ⟨h,k⟩ := lambdaBqS_mass_and_odd (5*M D-1) S
  change mass (H s l) (donor s l) = 3*M D+l+botSetSize S+(2*(5*M D-1)+1) at h
  change oddCount (H s l) (donor s l) + botSetSize S = 3*M D+l+1 at k
  have a := mass_add_odd_eq_two_ceilHalf (H s l) (donor s l)
  have b := ceilHalfMass_eq_pairSum_add_odd (H s l) (donor s l)
  unfold stack amount; rw [mass_single]; omega

theorem pow8 (hD : 4 ≤ D) : 2^D = 8*M D := by
  rw [show 8*M D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]

theorem needed (hD : 4 ≤ D) (hl : l ≤ M D) {n : Nat} {C : Board (X s l)}
    (play : ZeroLossReachN (H s l) n (donor s l) C)
    (ok : Solves (H s l) (addBoard (stack s l) (halfFloor C)) .v0) : l ≤ n := by
  have hi (y : X s l) : lambdaLayer y ≤ D := by cases y <;> simp [lambdaLayer] <;> omega
  have outer (y : X s l) : donor s l y ≠ 0 → D ≤ lambdaLayer y+1 := by
    cases y <;> simp [donor,lambdaBqS,lambdaLayer] <;> omega
  have bound := potential play lambdaLayer hi (fun e => (lambdaLayer_adj_diff hD e).2)
    .vx .v0 rfl rfl outer (amount D l) ok
  rw [(sizes s l hl).2.2,pow8 hD] at bound
  have apex : donor s l .vx = 2*(5*M D-1)+1 := rfl
  unfold amount at bound; omega

theorem exact_depth (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (tight : price s = 2^D) (hl : l ≤ M D) (k : Nat) :
    HasKStepPZL2PP (H s l) .v0 (2^D) k ↔ l ≤ k := by
  constructor
  · intro h
    by_cases pos : 1 ≤ l
    · obtain ⟨eq,score,_⟩ := sizes s l hl
      rw [←pow8 hD] at eq score
      obtain ⟨n,le,C,p,g⟩ := h (stack s l) (donor s l) ⟨losing hD hs hl,by omega⟩
        (by simp [stack,single]) eq
      exact Nat.le_trans (needed hD hl p g) le
    omega
  intro good
  have upper := depth hD hs star hl
  rw [tight,show 8*M D+l-2^D=l by rw [pow8 hD];omega] at upper
  exact mono good upper

theorem exact_trunc (D t k : Nat) (hD : 4 ≤ D) :
    HasKStepPZL2PP (LambdaTrunc D t) .v0 (2^D) k ↔ 2^(D-3)-t ≤ k :=
  exact_depth hD Attach.std_wide (stdWidths_starCond D) (Attach.standard_size hD) (Nat.sub_le _ _) k
end Parity
