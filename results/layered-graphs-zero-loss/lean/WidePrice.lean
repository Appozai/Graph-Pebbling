import WideAll
import TargetTriangle
import SweepBound
open GraphPebbling.Core GraphPebbling.PaperD
namespace WideAll
variable {D : Nat} {spec : Profile D}
set_option maxHeartbeats 1200000

theorem exact_profile (hD : 4 ≤ D) (s : Fin (D-3) → Nat) (hs : ∀ j, 2 ≤ s j)
    (st : StarWidthCond D s) (hc : Connected (LambdaCanon D s)) :
    piK (LambdaCanon D s) hc 1 = (LambdaCanon D s).order ∧
    ∀ x, piRooted (LambdaCanon D s) hc x 1 = (LambdaCanon D s).order :=
  class_zero (spec:=⟨s,hs,st⟩) hD

theorem constant_width (hD : 4 ≤ D) (k : Nat) (hk : 2 ≤ k)
    (lo : 2^(D-2)-2 ≤ (D-3)*k) (hi : (D-3)*k ≤ 3*2^(D-3)-3) (mid : k ≤ 2^(D-2)) :
    let H := LambdaCanon D (fun _ => k)
    ∃ c : Connected H, IsTrueTwinFree H ∧ IsKConnected H k ∧
      piK H c 1 = H.order ∧ (∀ x, piRooted H c x 1 = H.order) ∧
      ¬HasGlobalOdd2PP H c ∧ ¬HasGlobal2PP H c := by
  intro H
  let p : Profile D := ⟨fun _ => k,fun _ => hk,uniform_width_starCond _ _ hD lo⟩
  have c := conn p hD
  obtain ⟨t,g,_,f⟩ := thm_lambda_high_conn_odd2pp_failure D k hD hk lo hi mid
  obtain ⟨u,v⟩ := class_zero (spec:=p) hD
  have non : ¬HasGlobalOdd2PP H c := by
    intro ok
    apply f.1
    apply ok .v0
    rw [u]; exact f.2
  refine ⟨c,t,g,u,v,non,?_⟩
  intro ok
  apply non
  intro x B h
  apply ok x
  have := odd_le_support H B
  omega

theorem tight_order (tight : 2+sumUp D spec.width = 2*m D) (hD : 4 ≤ D) :
    (G spec).order = 2^D := by
  rw [order,tight,show 2*m D + 6*m D = 2^(D-3)*2^3 by unfold m; omega,
    ← Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]

theorem linear (hD : 4 ≤ D) (tight : 2+sumUp D spec.width = 2*m D) (k : Nat) : piK (G spec) (conn spec hD) k = k * (G spec).order := by
  apply Nat.le_antisymm
  · have b := piK_mul_le _ (conn spec hD) k
    rw [(class_zero (spec:=spec) hD).1] at b
    exact b
  let n := piK (G spec) (conn spec hD) k
  obtain ⟨E,r,h⟩ := (piK_spec _ (conn spec hD) k).1 .v0 (single .vx n) (by rw [mass_single]; exact Nat.le_refl _)
  have hz (x : V spec) : lambdaLayer x ≤ D := by cases x <;> simp [lambdaLayer] <;> omega
  have q := dyadic_potential_reach (G spec) D lambdaLayer hz (fun e => (lambdaLayer_adj_diff hD e).2) r
  have eq : (fun x : V spec => single .vx n x * 2^(D-lambdaLayer x)) = single .vx n := by
    funext x; by_cases e : x = .vx <;> simp [single,e,lambdaLayer]
  rw [eq] at q
  have a := Nat.le_trans (le_total_of_mem (f:=fun x => E x * 2^(D-lambdaLayer x)) ((G spec).complete .v0)) q
  change E .v0 * 2^D ≤ mass (G spec) (single .vx n) at a
  rw [mass_single] at a
  rw [tight_order tight hD]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) a

theorem fails (hD : 4 ≤ D) (tight : 2+sumUp D spec.width = 2*m D) :
    ∃ B : Board (V spec), ¬ Delivers (G spec) B .v0 2 ∧
      mass (G spec) B + oddCount (G spec) B = 2*(G spec).order + 2*m D := by
  let S := fun _ : V spec => false
  have z : botSetSize S = 0 :=
    total_zero_of_all_zero fun _ _ => total_zero_of_all_zero fun _ _ => rfl
  have hm := wm hD
  have a : 2*m D ≤ 5*m D-1 := by omega
  have b : 5*m D-1+botSetSize S ≤ 5*m D-1 := by omega
  have t := (thm_lambda_single_delivery_bound D 0 spec.width hD spec.wide (Nat.zero_le _)
    (5*m D-1) S a b).2
  refine ⟨lambdaBqS (5*m D-1) S,t,?_⟩
  rw [order,tight]
  obtain ⟨h,k⟩ := lambdaBqS_mass_and_odd (5*m D-1) S
  change mass (G spec) (lambdaBqS (5*m D-1) S) = _ at h
  change oddCount (G spec) (lambdaBqS (5*m D-1) S) + botSetSize S = _ at k
  omega

def trim {d : Nat} (i : Fin d) (k : Nat) (j : Fin d) := if j=i then k-2 else k

theorem sum_trim {d : Nat} (i : Fin d) (k : Nat) (hk : 2 ≤ k) :
    total (List.finRange d) (trim i k) + 2 = d*k := by
  have eq : total (List.finRange d) (fun j => trim i k j + (if j=i then 2 else 0)) =
      total (List.finRange d) (fun _ => k) := by
    apply total_congr
    intro j _
    unfold trim; split <;> omega
  rwa [total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange _),total_const,
    List.length_finRange] at eq

theorem trim_star (i : Fin (D-3)) (k : Nat) (eq : (D-3)*k = 2^(D-3+1)) :
    StarWidthCond D (trim i k) := by
  intro mask pos
  have c : num mask ≤ D-3 := by
    have a : total (List.finRange (D-3)) (fun _ => 1) = D-3 := by simp [total_const]
    refine Nat.le_trans ?_ (Nat.le_of_eq a)
    apply total_le_total; intro j _; split <;> simp
  have p := LayerMoves.pow_back (d:=num mask) (p:=1) (c:=k) pos c (Nat.le_of_eq eq.symm)
  have h : total (List.finRange (D-3)) (fun j => k*(if mask j then 1 else 0)) ≤
      total (List.finRange (D-3)) (fun j => (if mask j then trim i k j else 0) + (if j=i then 2 else 0)) := by
    apply total_le_total; intro j _
    by_cases e : j=i <;> cases mask j <;> simp [trim,e] <;> omega
  rw [total_scale_left,total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange _),Nat.mul_comm k] at h
  dsimp only [num,tally] at p
  omega
end WideAll
