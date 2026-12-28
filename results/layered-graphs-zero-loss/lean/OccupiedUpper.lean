import WidthExtend
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Occupied
set_option maxHeartbeats 2000000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

def occ {Y : Type} (B : Board Y) : Board Y := fun x => if 0 < B x then 1 else 0

theorem size {Y : Type} (J : Graph Y) (B : Board Y) : supportSize J B = mass J (occ B) := by
  unfold supportSize support mass occ
  rw [filter_len_eq_total_prop]

theorem site {Y : Type} (B : Board Y) (x : Y) : occ B x ≤ 1 ∧ occ B x ≤ B x ∧
    occ B x ≤ B x/2+B x%2 := by
  unfold occ; split <;> omega

theorem level (B : Board (V s m l)) (j : Fin (D-3)) :
    upMass (occ B) j ≤ s j ∧ upMass (occ B) j ≤ upMass B j := by
  have h := total_le_total (xs:=ids (s j)) (f:=fun k => occ B (.up j k)) (g:=fun _ => 1)
    (fun k _ => (site B _).1)
  unfold ids at h
  rw [total_const,List.length_finRange,Nat.mul_one] at h
  exact ⟨h,total_le_total (fun k _ => (site B _).2.1)⟩

-- The prefix argument follows BlockCost.upper_ceiling and keeps both mass and support.
theorem ceiling {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hstar : StarWidthCond D s)
    (B : Board (LambdaVert D s r3 r1))
    (hp_lt : ∀ (k : Nat) (hk : k < D - 3), upPairs B ⟨k, hk⟩ < reqTwo B k (by omega)) :
    2 * min 2 (B .v0) + total (List.finRange (D - 3)) (fun j => upMass B j + upMass (occ B) j) + 2 * reqTwo B (D - 3) (Nat.le_refl _) ≤
      4 + 2 * sumUp D s := by
  let isB : Fin (D - 3) → Bool := fun j =>
    decide (upOdds B j < reqTwo B j.val (by omega) - upPairs B j)
  have hprefix : ∀ (t : Nat) (ht : t ≤ D - 3),
      let pref := (List.finRange t).map (fun x : Fin t => (⟨x.val, by omega⟩ : Fin (D - 3)))
      let b := total pref (fun j => if isB j then 1 else 0)
      reqTwo B t ht ≤ 2 * 2 ^ b ∧
      2 * min 2 (B .v0) + total pref (fun j => upMass B j + upMass (occ B) j) + 2 * reqTwo B t ht + 2 * total pref (fun j => if isB j then s j else 0) ≤
        4 + 2 * total pref s + 2 * (2 ^ (b + 1) - 2) := by
    intro t; induction t with
    | zero =>
      intro ht; simp [reqTwo]; omega
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨ihR, ihSum⟩
      let j : Fin (D - 3) := ⟨k, by omega⟩
      have hsplit_pref :
          (List.finRange (k + 1)).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin (D - 3))) =
          (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3))) ++ [j] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map]; rfl
      have htot_step : ∀ f : Fin (D - 3) → Nat,
          total ((List.finRange (k + 1)).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin (D - 3)))) f =
          total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) f + f j := fun f => by
        rw [hsplit_pref, total_append, total_cons, total_nil, Nat.add_zero]
      dsimp only at ihR ihSum ⊢
      rw [htot_step (fun j => if isB j then 1 else 0),
          htot_step (fun j => upMass B j + upMass (occ B) j), htot_step (fun j => if isB j then s j else 0), htot_step s]
      have hM := upMass_eq B j
      have hocc := level B j
      have ho := upOdds_le_s B j
      have hp := hp_lt k (by omega)
      have hRk_eq : reqTwo B (k + 1) hk = max (reqTwo B k (by omega) - upPairs B j) (2 * reqTwo B k (by omega) - upMass B j) := rfl
      by_cases hBj : isB j = true
      · have hgt : upOdds B j < reqTwo B k (by omega) - upPairs B j := by
          simpa [isB, j] using hBj
        simp only [hBj, ↓reduceIte]
        have hRval : reqTwo B (k + 1) hk = 2 * reqTwo B k (by omega) - upMass B j := by
          rw [hRk_eq]; omega
        have hpow1 : 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) =
            2 * 2 ^ total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) := by
          rw [Nat.pow_succ]; omega
        have hpow2 : 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1 + 1) =
            2 * 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) := by
          rw [Nat.pow_succ]; omega
        have hpow_ge : 2 ≤ 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) := by
          have : 1 ≤ 2 ^ total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) :=
            Nat.one_le_pow _ _ (by omega)
          omega
        constructor <;> omega
      · have hle : reqTwo B k (by omega) - upPairs B j ≤ upOdds B j := by
          have : ¬ (upOdds B j < reqTwo B k (by omega) - upPairs B j) := by simpa [isB, j] using hBj
          omega
        have hfalse : isB j = false := by cases hc : isB j; rfl; exact absurd hc hBj
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hp' : upPairs B j < reqTwo B k (by omega) := hp
        have hRval : reqTwo B (k + 1) hk = reqTwo B k (by omega) - upPairs B j := by
          change max (reqTwo B k (by omega) - upPairs B j) (2 * reqTwo B k (by omega) - upMass B j) = _
          rw [Nat.max_def]; split <;> omega
        rw [hRval]
        constructor <;> omega
  have hfull := (hprefix (D - 3) (Nat.le_refl _)).2
  have hmap_id : (List.finRange (D - 3)).map (fun x : Fin (D - 3) => (⟨x.val, x.isLt⟩ : Fin (D - 3))) =
      List.finRange (D - 3) := by
    have : (fun x : Fin (D - 3) => (⟨x.val, x.isLt⟩ : Fin (D - 3))) = id := by funext x; rfl
    rw [this, List.map_id]
  rw [hmap_id] at hfull
  unfold sumUp
  by_cases hb0 : total (List.finRange (D - 3)) (fun j => if isB j then 1 else 0) = 0
  · rw [hb0] at hfull; simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self] at hfull; omega
  · have hst := hstar isB (by omega); omega

-- In the high regime we can count the entire mass, as in Sharp.sparse.
theorem sparse (B : Board (X s l)) (high : M D < reqTwo B (D-3) (Nat.le_refl _)) :
    B .v0 + total (ids (D-3)) (upMass B) +
      reqTwo B (D-3) (Nat.le_refl _) ≤ 2*M D := by
  have aux (k : Nat) (hk : k ≤ D-3) :
      let xs := (List.finRange k).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3)))
      reqTwo B k hk ≤ 2*2^k ∧
      (2^k < reqTwo B k hk → B .v0 + total xs (upMass B) +
        reqTwo B k hk ≤ 2*2^k) := by
    induction k with
    | zero => simp [reqTwo]; omega
    | succ k ih =>
      let j : Fin (D-3) := ⟨k,hk⟩
      obtain ⟨a,b⟩ := ih (by omega)
      have split :
          (List.finRange (k+1)).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3))) =
          (List.finRange k).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3))) ++ [j] := by
        rw [List.finRange_succ_last,List.map_append,List.map_map]; rfl
      have e : reqTwo B (k+1) hk =
          max (reqTwo B k (by omega) - upPairs B j) (2*reqTwo B k (by omega) - upMass B j) := rfl
      dsimp only
      rw [split,total_append,total_cons,total_nil,Nat.pow_succ,e]
      have := upMass_eq B j
      constructor
      · omega
      intro gt; specialize b (by omega); omega
  have a := (aux _ (Nat.le_refl _)).2 high
  have e : (fun x : Fin (D-3) => (⟨x.val,x.isLt⟩ : Fin (D-3))) = id := by funext x; rfl
  rw [e,List.map_id] at a
  exact a

end Occupied
