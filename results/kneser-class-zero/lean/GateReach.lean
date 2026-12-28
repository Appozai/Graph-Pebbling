import GateFan0
import GateFan1
import GateFan2
import GateFan3
import GateFan4
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 26000000
set_option maxRecDepth 6000
variable {C : Board Pt} {x : Pt} {i : Idx}
def Y (C : Board Pt) := mass graph (fun v => if net v=7 then 0 else voids C v)

theorem ycount (C : Board Pt) :
    sumFive (costY C)=2*Y C ∧ holesAll C=Y C + Em C := by
  have shape : ∀ v, (sumFive (fun i => if chart i v=4 then 1 else 0) =
      if net v=7 then 0 else if tagged v then 2 else 0) ∧ (net v=7 → tagged v=true) := by decide
  constructor
  · rw [show sumFive (costY C) = _ from five_total (yLoss C)]
    unfold Y mass; rw [←total_scale_left]
    apply total_congr; intro v _
    have q := congrArg (fun z => z*(1-C v%2)) (shape v).1
    have mul (p : Prop) [Decidable p] (a b c : Nat) : (if p then a else b)*c = (if p then a*c else b*c) := by split <;> rfl
    simp only [sumFive,Nat.add_mul,mul,Nat.one_mul,Nat.zero_mul] at q
    simp only [yLoss,sumFive,voids]
    rw [q]; split <;> (try split) <;> omega
  unfold holesAll Y Em mass; rw [← total_add]
  apply total_congr; intro v _
  by_cases z : net v=7
  · simp [z,voids,zEven,(shape v).2 z]
  simp [z,zEven]

theorem fan (i : Idx) (a : net x=7) : ∃ ls, checked i x ls=true := by
  match i with
  | 0 => exact ⟨_,fans0 x a⟩
  | 1 => exact ⟨_,fans1 x a⟩
  | 2 => exact ⟨_,fans2 x a⟩
  | 3 => exact ⟨_,fans3 x a⟩
  | 4 => exact ⟨_,fans4 x a⟩

theorem charge_paths (h : Losing C) (a : net x=7) (b : 2 ≤ C x) (i : Idx) :
    3*(2*need C i) ≤ costY C i + Em C * (2*need C i) := by
  obtain ⟨ls,q⟩ := fan i a
  simp only [checked,trident,distinct,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
  obtain ⟨⟨g,l,j⟩,n⟩ := q
  let k := 2*need C i
  have u : ls.length*k ≤ total ls.flatten (debit C i) + total ls.flatten (zEven C)*k := by
    clear n l
    induction ls with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatten_cons] at j ⊢
      obtain ⟨f,o⟩ := List.nodup_cons.mp j
      simp only [List.mem_append,not_or] at f
      obtain ⟨p,s,_⟩ := List.nodup_append.mp o
      have v := ih (fun y t => g y (.tail _ t)) (List.nodup_cons.mpr ⟨f.2,s⟩)
      have z : k ≤ total r (debit C i) + total r (zEven C)*k := by
        by_cases e : total r (zEven C)=0
        · have t := g r (by simp)
          simp only [line,Bool.and_eq_true,decide_eq_true_eq] at t
          have w := follow (i:=i) h a b r (List.nodup_cons.mpr ⟨f.1,p⟩) t.1 e
          have d := Nat.mul_le_mul_right (need C i) (show 2 ≤ (onSites i r).length from t.2)
          unfold k;omega
        have := Nat.mul_le_mul_right k (show 1 ≤ total r (zEven C) by omega);omega
      rw [List.length_cons,Nat.succ_mul,total_append,total_append,Nat.add_mul];omega
  rw [l] at u
  have z := Nat.mul_le_mul_right k (submass (zEven C) (List.nodup_cons.mp j).2)
  have c := submass (yLoss C i) n
  have eq (vs : List Pt) : total (vs.flatMap (fun v => if chart i v=2 then into i v else [])) (yLoss C i) =
      total vs (debit C i) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,total_append,ih,total_cons]
      unfold debit; split <;> rfl
  rw [eq] at c
  change 3*k ≤ mass graph (yLoss C i) + mass graph (zEven C)*k
  omega

theorem pressure (h : Losing C) (a : net x=7) (b : 2 ≤ C x) (k : Nat) (v : Em C+k ≤ 3) :
    10*k ≤ k*sumFive (slack C) + Y C := by
  have u := five_mono (f:=fun _ => 4*k) (g:=fun i => 2*k*slack C i + costY C i) (by
    intro i
    have q := charge_paths h a b i
    have p := Nat.mul_le_mul_right (2*need C i) v
    rw [Nat.add_mul,Nat.mul_left_comm k 2 (need C i),← Nat.mul_assoc 2 k (need C i)] at p
    have w : 2 ≤ slack C i + need C i := by unfold slack need; omega
    have d := Nat.mul_le_mul_left (2*k) w
    rw [Nat.mul_add] at d
    omega)
  have z := (ycount C).1
  simp only [sumFive,Nat.mul_add,Nat.mul_assoc] at *; omega
end Prepub.K94.Packing
