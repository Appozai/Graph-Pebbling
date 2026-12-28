import WidthExact
import ParityExtend
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Width
set_option maxHeartbeats 2200000
variable {D l t q : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

theorem attached (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (wide : price s = 8*M D+q) (e : Ext J) :
    HasKStepPZL2PP J (.inl .v0) (price s+t) (l-2*q) := by
  intro A B fail _ eq
  let d := ceilHalfMass J B - (price s+t)
  have a := mass_add_odd_eq_two_ceilHalf J B
  have b := ceilHalfMass_eq_pairSum_add_odd J B
  have score := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass J B = price s + t + d := by unfold d; omega
  have cap := Sharp.side_cap hD hs star hl e B fail.1
  obtain ⟨good,pool,apex⟩ := excess hD hs star hl e B d pos fail.1 (Nat.le_of_eq big.symm)
  let k := min d (l-2*q)
  have kd : k ≤ d := Nat.min_le_left _ _
  obtain ⟨n,len,F,path,save⟩ := Parity.improve (main A) (main B) k (by omega)
    (by omega) (fun h => apex (by omega))
  have play := lift_zero e (side B) path
  rw [blend_id] at play
  let C := addBoard A (halfFloor (blend F (side B)))
  refine ⟨n,Nat.le_trans len (Nat.min_le_right _ _),_,play,?_⟩
  have stock : mass J C + d = price s+t := by
    unfold C; rw [mass_add]
    change _ + pairSum J (blend F (side B)) + d = _
    rw [pairs_invariant play]; omega
  by_cases hit : d ≤ k
  · exact accept hD hs star hl e C d (by omega) (Nat.le_trans hit save)
  have left : 2*(q+d) > l+d := by unfold k at hit; omega
  have right : d ≤ k+q := by unfold k; omega
  apply Classical.byContradiction
  intro no
  have m := mass_cap J C
  have z := dichotomy hD hs star hl (main C) (avoid e (q:=1) no) (pairs C)
    (pay hD hs e 1 (.inl rfl) C no) d q (by omega) wide
  change k ≤ total (rows (main C)) Row.improved at save
  have low := z.resolve_right (by omega)
  have mc := ceil_cap J B
  have pay' := (donor_clean hD hs star hl (main B) (avoid e fail.1) (pairs B)
    (pay hD hs e 2 (.inr rfl) B fail.1) (q+d) (by omega) (by omega) (by omega)).2.2
  have limit := compressed hl (main A) path
  change botPool (main B) ≤ 2*botPool (main C) + total (rows (main B)) load + 1 + n at limit
  omega

theorem exact_attached (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (mask : Fin t → Bool) (k : Nat) :
    HasKStepPZL2PP (family s mask) (.inl .v0) (price s+t) k ↔
      M D-2*(price s-8*M D) ≤ k := by
  let J := family s mask
  let q := price s - 8*M D
  have wide : price s = 8*M D+q := by unfold q; have := minimum hD star; omega
  have mf (B : Board (X s (M D))) : mass J (Parity.fill t B) = mass (H s (M D)) B+t := by
    rw [sum_split]
    change mass (H s (M D)) B + total (ids t) (fun _ => 1) = _
    simp [ids,total_const]
  have ofl (B : Board (X s (M D))) : oddCount J (Parity.fill t B) = oddCount (H s (M D)) B+t := by
    have c : ceilHalfMass J (Parity.fill t B) = ceilHalfMass (H s (M D)) B+t := by
      change mass J (fun x => (Parity.fill t B x + 1)/2) = _
      rw [sum_split]
      congr 1
      change total (ids t) (fun _ => (1+1)/2) = t
      simp [ids,total_const]
    have r := mass_add_odd_eq_two_ceilHalf J (Parity.fill t B)
    have p := mass_add_odd_eq_two_ceilHalf (H s (M D)) B
    rw [mf,c] at r; omega
  constructor
  · intro yes
    by_cases pos : 2*q < M D
    · let amt := Parity.amount D (M D)+2*q
      let A : Board (X s (M D)) := single .vx amt
      let B := Parity.donor s (M D)
      obtain ⟨eq,score,ps⟩ := Parity.sizes s (M D) (Nat.le_refl _)
      have fail : IsOdd2PPFailure J (.inl .v0) (price s+t) (Parity.fill t B) :=
        ⟨Sharp.retain hD mask _ (Parity.losing hD hs (Nat.le_refl _)),by rw [mf,ofl]; unfold B; omega⟩
      have zero : Parity.fill t A (.inl .v0) = 0 := by change A .v0=0; simp [A,single]
      have sum : mass J (Parity.fill t A)+mass J (Parity.fill t B) = 2*(price s+t) := by
        rw [mf,mf]; unfold A B amt; rw [mass_single]
        unfold Parity.stack at eq; rw [mass_single] at eq; omega
      obtain ⟨n,le,C,p,g⟩ := yes _ _ fail zero sum
      obtain ⟨path,flat⟩ := Parity.stay hD p
      let E := addBoard (Parity.fill t A) (halfFloor C)
      have z : External.credit E = 0 := by
        apply total_zero_of_all_zero; intro w _
        change (1+side C w/2)/2=0
        rw [flat w]
      have win := External.restrict (G:=H s (M D)) (J:=family s mask) (r:=.v0)
        (fun _ _ g => g) (fun x w a => (Parity.link hD mask x w a).2) (fun _ _ h => h) E 1 g
      rw [z] at win
      have hi (y : X s (M D)) : lambdaLayer y ≤ D := by cases y <;> simp [lambdaLayer] <;> omega
      have outer (y : X s (M D)) : Parity.donor s (M D) y ≠ 0 → D ≤ lambdaLayer y+1 := by
        cases y <;> simp [Parity.donor,lambdaBqS,lambdaLayer] <;> omega
      have bound := Parity.potential path lambdaLayer hi (fun e => (lambdaLayer_adj_diff hD e).2)
        .vx .v0 rfl rfl outer amt win
      rw [ps,Parity.pow8 hD] at bound
      have apex : Parity.donor s (M D) .vx = 2*(5*M D-1)+1 := rfl
      unfold amt Parity.amount at bound
      change M D-2*q ≤ k; omega
    change M D-2*q ≤ k; omega
  exact fun ge => Parity.mono ge (attached hD hs star (Nat.le_refl _) wide (extended s mask))
end Width
