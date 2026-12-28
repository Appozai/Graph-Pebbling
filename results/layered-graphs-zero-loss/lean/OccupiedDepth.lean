import OccupiedRepair
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Occupied
set_option maxHeartbeats 2100000
variable {D l t p q : Nat} {s : Fin (D-3) → Nat}

theorem lower (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hl : l ≤ M D)
    (wide : p = 8*M D+q) {k : Nat}
    (yes : HasKStepPZL2PP (H s l) .v0 (p) k) : l-2*q ≤ k := by
  by_cases pos : 2*q < l
  · obtain ⟨eq,score,ps⟩ := Parity.sizes s l hl
    let amt := Parity.amount D l+2*q
    let A : Board (X s l) := single .vx amt
    have sum : mass (H s l) A + mass (H s l) (Parity.donor s l) = 2*p := by
      unfold A amt; rw [mass_single]
      unfold Parity.stack at eq; rw [mass_single] at eq; omega
    obtain ⟨n,le,F,play,win⟩ := yes A (Parity.donor s l)
      ⟨Parity.losing hD hs hl,by omega⟩ (by simp [A,single]) sum
    have hi (y : X s l) : lambdaLayer y ≤ D := by cases y <;> simp [lambdaLayer] <;> omega
    have outer (y : X s l) : Parity.donor s l y ≠ 0 → D ≤ lambdaLayer y+1 := by
      cases y <;> simp [Parity.donor,lambdaBqS,lambdaLayer] <;> omega
    have bound := Parity.potential play lambdaLayer hi (fun e => (lambdaLayer_adj_diff hD e).2)
      .vx .v0 rfl rfl outer amt win
    rw [ps,Parity.pow8 hD] at bound
    have apex : Parity.donor s l .vx = 2*(5*M D-1)+1 := rfl
    unfold amt Parity.amount at bound; omega
  omega

theorem depth (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (valid : cost s l ≤ p) (k : Nat) :
    HasKStepPZL2PP (H s l) .v0 p k ↔ l-2*(p-8*M D) ≤ k := by
  have wide : p = 8*M D+(p-8*M D) := by unfold cost at valid; omega
  exact ⟨lower hD hs hl wide,fun h => Parity.mono h (steps hD hs star hl valid wide)⟩

open Parity in
theorem stay (hD : 4 ≤ D) {mask : Fin t → Bool} {n : Nat}
    {C : Board (Y s l t)}
    (play : ZeroLossReachN (extend l s mask) n (Occupied.fill t (donor s l)) C) :
    ZeroLossReachN (H s l) n (donor s l) (main C) ∧ ∀ w, side C w = 1 := by
  have go {A E : Board (Y s l t)} {k : Nat}
      (p : ZeroLossReachN (extend l s mask) k A E) (start : A=Occupied.fill t (donor s l)) :
      ZeroLossReachN (H s l) k (donor s l) (main E) ∧ ∀ w, side E w = 1 := by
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
          have ly := (Occupied.link hD mask x w adj).1
          have z : donor s l x = 0 := by
            cases x <;> simp [lambdaLayer,Parity.donor,lambdaBqS] at ly ⊢ <;> omega
          have := (preserve q x).1 z
          change 2 ≤ main B x at stock; omega
        | inl y =>
          rename_i odd
          exact ⟨.succ q ⟨x,y,adj,stock,odd,a,b,fun j n m => g _ (by simpa) (by simpa)⟩,
            fun w => (g _ (by simp) (by simp)).trans (flat w)⟩
  exact go play rfl

theorem extended_depth (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (mask : Fin t → Bool) (valid : cost s l ≤ p) (k : Nat) :
    HasKStepPZL2PP (extend l s mask) (.inl .v0) (p+t) k ↔ l-2*(p-8*M D) ≤ k := by
  let J := extend l s mask
  let q := p - 8*M D
  have wide : p = 8*M D+q := by unfold q; unfold cost at valid; omega
  have mf (B : Board (X s l)) : mass J (fill t B) = mass (H s l) B+t := (filled mask B).1
  have ofl (B : Board (X s l)) : oddCount J (fill t B) = oddCount (H s l) B+t := (filled mask B).2
  constructor
  · intro yes
    by_cases pos : 2*q < l
    · let amt := Parity.amount D l+2*q
      let A : Board (X s l) := single .vx amt
      let B := Parity.donor s l
      obtain ⟨eq,score,ps⟩ := Parity.sizes s l hl
      have fail : IsOdd2PPFailure J (.inl .v0) (p+t) (fill t B) :=
        ⟨retain hD mask _ (Parity.losing hD hs hl),by rw [mf,ofl]; unfold B; omega⟩
      have zero : fill t A (.inl .v0) = 0 := by change A .v0=0; simp [A,single]
      have sum : mass J (fill t A)+mass J (fill t B) = 2*(p+t) := by
        rw [mf,mf]; unfold A B amt; rw [mass_single]
        unfold Parity.stack at eq; rw [mass_single] at eq; omega
      obtain ⟨n,le,C,p,g⟩ := yes _ _ fail zero sum
      obtain ⟨path,flat⟩ := stay hD p
      let E := addBoard (fill t A) (halfFloor C)
      have z : External.credit E = 0 := by
        apply total_zero_of_all_zero; intro w _
        change (1+side C w/2)/2=0
        rw [flat w]
      have win := External.restrict (G:=H s l) (J:=extend l s mask) (r:=.v0)
        (fun _ _ g => g) (fun x w a => (link hD mask x w a).2) (fun _ _ h => h) E 1 g
      rw [z] at win
      have hi (y : X s l) : lambdaLayer y ≤ D := by cases y <;> simp [lambdaLayer] <;> omega
      have outer (y : X s l) : Parity.donor s l y ≠ 0 → D ≤ lambdaLayer y+1 := by
        cases y <;> simp [Parity.donor,lambdaBqS,lambdaLayer] <;> omega
      have bound := Parity.potential path lambdaLayer hi (fun e => (lambdaLayer_adj_diff hD e).2)
        .vx .v0 rfl rfl outer amt win
      rw [ps,Parity.pow8 hD] at bound
      have apex : Parity.donor s l .vx = 2*(5*M D-1)+1 := rfl
      unfold amt Parity.amount at bound
      change l-2*q ≤ k; omega
    change l-2*q ≤ k; omega
  exact fun ge => Parity.mono ge (side_steps hD hs star hl valid wide (extended l s mask))

theorem rooted_depth (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (c : Connected (H s l)) (k : Nat) :
    HasKStepPZL2PP (H s l) .v0 (piRooted (H s l) c .v0 1) k ↔
      l-2*((H s l).order-8*M D) ≤ k := by
  rw [exactRootedPrice_unique (piRooted_spec _ c .v0 1) (exact_price hD hs star hl),
    depth hD hs star hl (Nat.le_refl _)]
  unfold cost; omega

theorem extended_rooted_depth (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (mask : Fin t → Bool) (c : Connected (extend l s mask)) (k : Nat) :
    HasKStepPZL2PP (extend l s mask) (.inl .v0) (piRooted (extend l s mask) c (.inl .v0) 1) k ↔
      l-2*((H s l).order-8*M D) ≤ k := by
  rw [exactRootedPrice_unique (piRooted_spec _ c _ 1) (extended_price hD hs star hl mask),
    extended_depth hD hs star hl mask (Nat.le_refl _)]
  unfold cost; omega
end Occupied
