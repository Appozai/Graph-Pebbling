import ParityLower
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Parity
set_option maxHeartbeats 1600000
variable {D t : Nat} {s : Fin (D-3) → Nat}
abbrev fill (t : Nat) (B : Board (X s (M D))) := blend B (fun _ : Fin t => 1)

theorem link (hD : 4 ≤ D) (mask : Fin t → Bool) (x : X s (M D)) (w : Fin t)
    (a : (family s mask).adj (.inl x) (.inr w)) :
    lambdaLayer x ≤ 1 ∧ (x = .v0 ∨ (H s (M D)).adj x .v0) := by
  cases h : mask w
  · have z : x = .v0 := by simpa [family,h] using a
    exact ⟨by simp [z,lambdaLayer],.inl z⟩
  have ly : lambdaLayer x = 1 := by simpa [family,h] using a
  refine ⟨Nat.le_of_eq ly,.inr ?_⟩
  cases x <;> simp [H,G,LambdaTTF,lambdaAdjBool,lambdaLayer] at ly ⊢ <;> omega

theorem stay (hD : 4 ≤ D) {mask : Fin t → Bool} {n : Nat}
    {C : Board (Y s (M D) t)}
    (play : ZeroLossReachN (family s mask) n (fill t (donor s (M D))) C) :
    ZeroLossReachN (H s (M D)) n (donor s (M D)) (main C) ∧ ∀ w, side C w = 1 := by
  have go {A E : Board (Y s (M D) t)} {k : Nat}
      (p : ZeroLossReachN (family s mask) k A E) (start : A=fill t (donor s (M D))) :
      ZeroLossReachN (H s (M D)) k (donor s (M D)) (main E) ∧ ∀ w, side E w = 1 := by
    induction p with
    | zero => rw [start]; exact ⟨.zero _,fun _ => rfl⟩
    | @succ k A B C p step ih =>
      obtain ⟨q,flat⟩ := ih start
      obtain ⟨u,v,adj,stock,_,a,b,g⟩ := step
      cases u with
      | inr w =>
        change 2 ≤ side B w at stock
        have := flat w; omega
      | inl x =>
        cases v with
        | inr w =>
          have ly := (link hD mask x w adj).1
          have z : donor s (M D) x = 0 := by
            cases x <;> simp [lambdaLayer,donor,lambdaBqS] at ly ⊢ <;> omega
          have := (preserve q x).1 z
          change 2 ≤ main B x at stock; omega
        | inl y =>
          rename_i odd
          exact ⟨.succ q ⟨x,y,adj,stock,odd,a,b,fun j n m => g _ (by simpa) (by simpa)⟩,
            fun w => (g _ (by simp) (by simp)).trans (flat w)⟩
  exact go play rfl

theorem after (hD : 4 ≤ D) {mask : Fin t → Bool} {n : Nat}
    {C : Board (Y s (M D) t)}
    (play : ZeroLossReachN (family s mask) n (fill t (donor s (M D))) C)
    (ok : Solves (family s mask) (addBoard (fill t (stack s (M D))) (halfFloor C)) (.inl .v0)) :
    M D ≤ n := by
  obtain ⟨p,f⟩ := stay hD play
  let E := addBoard (fill t (stack s (M D))) (halfFloor C)
  have z : External.credit E = 0 := by
    apply total_zero_of_all_zero; intro w _
    change (1+side C w/2)/2=0
    rw [f w]
  have h := External.restrict (G:=H s (M D)) (J:=family s mask) (r:=.v0)
    (fun _ _ g => g) (fun x w a => (link hD mask x w a).2) (fun _ _ h => h) E 1 ok
  rw [z] at h
  exact needed hD (Nat.le_refl _) p h

theorem exact_attached (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (tight : price s = 2^D) (mask : Fin t → Bool) (k : Nat) :
    HasKStepPZL2PP (family s mask) (.inl .v0) (2^D+t) k ↔ M D ≤ k := by
  let J := family s mask
  have mf (B : Board (X s (M D))) : mass J (fill t B) = mass (H s (M D)) B+t := by
    rw [sum_split]
    change mass (H s (M D)) B + total (ids t) (fun _ => 1) = _
    simp [ids,total_const]
  have ofl (B : Board (X s (M D))) : oddCount J (fill t B) = oddCount (H s (M D)) B+t := by
    have c : ceilHalfMass J (fill t B) = ceilHalfMass (H s (M D)) B+t := by
      change mass J (fun x => (fill t B x + 1)/2) = _
      rw [sum_split]
      congr 1
      change total (ids t) (fun _ => (1+1)/2) = t
      simp [ids,total_const]
    have r := mass_add_odd_eq_two_ceilHalf J (fill t B)
    have p := mass_add_odd_eq_two_ceilHalf (H s (M D)) B
    rw [mf,c] at r; omega
  constructor
  · intro yes
    obtain ⟨eq,score,_⟩ := sizes s (M D) (Nat.le_refl _)
    rw [←pow8 hD] at eq score
    have pos : 1 ≤ M D := Nat.one_le_pow _ _ (by decide)
    have fail : IsOdd2PPFailure J (.inl .v0) (2^D+t) (fill t (donor s (M D))) :=
      ⟨Sharp.retain hD mask _ (losing hD hs (Nat.le_refl _)),by rw [mf,ofl]; omega⟩
    have zero : fill t (stack s (M D)) (.inl .v0) = 0 := by
      change stack s (M D) .v0 = 0; simp [stack,single]
    obtain ⟨n,le,C,p,g⟩ := yes _ _ fail zero (by rw [mf,mf];omega)
    exact Nat.le_trans (after hD p g) le
  intro ge
  have u := attached hD hs star (Nat.le_refl _) (extended s mask)
  rw [tight,show 8*M D+M D-2^D=M D by rw [pow8 hD];omega] at u
  exact mono ge u

theorem wave_three (D k : Nat) (hD : 4 ≤ D) (mask : Fin t → Bool) :
    HasKStepPZL2PP (family (stdWidths D) mask) (.inl .v0) (2^D+t) k ↔ 2^(D-3) ≤ k :=
  exact_attached hD std_wide (stdWidths_starCond D) (standard_size hD) mask k
end Parity
