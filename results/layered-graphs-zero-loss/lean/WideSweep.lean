import WideSeparator
import LayerMoves
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll
set_option maxHeartbeats 1300000
variable {D : Nat} {spec : Profile D}

theorem order (spec : Profile D) : (G spec).order = 2+sumUp D spec.width+6*m D := by
  unfold G LambdaCanon; rw [lambda_order]; unfold m; omega

abbrev upper (spec : Profile D) : List (V spec) := upperLayersUpTo (D-3) (Nat.le_refl _)
abbrev groups (spec : Profile D) (i : I D) : List (V spec) := groupVerts i
abbrev ids (D : Nat) := List.finRange (m D+m D)
def low (C : Board (V spec)) :=
  total (ids D) (fun i => C (.mid i) + total (groups spec i) C) + C .vx

theorem sum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    total (l.map g) f = total l (fun i => f (g i)) := by
  induction l <;> simp_all

theorem sum_prefix (C : Board (V spec)) (k : Nat) (hk : k ≤ D-3) :
    total (upperLayersUpTo k hk) C = C .v0 +
      total (List.finRange k) (fun i =>
       total (List.finRange (spec.width ⟨i.val,by omega⟩))
         (fun t => C (.up ⟨i.val,by omega⟩ t))) := by
  induction k with
  | zero => simp [upperLayersUpTo]
  | succ k ih =>
    rw [upperLayersUpTo,total_append,ih,List.finRange_succ_last]
    simp only [upperLayerVerts,total_append,sum_map,total_cons,total_nil,Nat.add_zero,Nat.add_assoc]
    rfl

theorem split_mass (C : Board (V spec)) : mass (G spec) C = total (upper spec) C + low C := by
  unfold mass G LambdaCanon low ids groups upper
  rw [lambda_total_eq,sum_prefix,total_add,←total_bot_eq_sum_groups]
  simp only [Nat.add_assoc]

theorem low_add (A B : Board (V spec)) : low (addBoard A B) = low A + low B := by
  unfold low addBoard
  simp only [total_add]
  omega

theorem size_low : low (fun _ : V spec => 1) = 6*m D+1 := by
  unfold low groups ids
  rw [total_add,←total_bot_eq_sum_groups (fun _ : V spec => 1)]
  simp only [total_const,List.length_finRange]
  omega

theorem load_val (C : Board (V spec)) (l : List (V spec)) (x : V spec) :
    load C l x = total l (fun y => single x (C x) y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : x=a
    · subst a; simp [load,addBoard,ih,single]
    simp [load,addBoard,ih,single,h,Ne.symm h]

theorem append_rev (C : Board (V spec)) (l t : List (V spec)) :
    load C (l ++ t) = addBoard (load C t) (load C l) := by
  funext x; simp only [load_val,total_append,addBoard,Nat.add_comm]

def tally {n : Nat} (mask : Fin n → Bool) (f : Fin n → Nat) :=
  total (List.finRange n) (fun j => if mask j then f j else 0)
abbrev num {n : Nat} (mask : Fin n → Bool) := tally mask (fun _ => 1)

theorem mark {n : Nat} (mask : Fin n → Bool) (f : Fin n → Nat) (i : Fin n) (h : mask i = false) :
    tally (fun j => if j=i then true else mask j) f = tally mask f + f i := by
  have heq : (fun j => if (if j=i then true else mask j) then f j else 0) =
      (fun j => (if mask j then f j else 0) + (if j=i then f i else 0)) := by
    funext j
    by_cases e : j=i
    · subst j; simp [h]
    simp [e]
  unfold tally
  rw [heq,total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange _)]

theorem marked_bound {M T a b q W w : Nat} (hw : 2 ≤ w) (ha : a ≤ W)
    (h : M ≤ T + w*(q+1)) :
    (q ≤ a → M+(2*b+a) ≤ T+W+w*(sends a b q+1)) ∧
    (a < q → M+(2*b+a) ≤ T+w*2*(sends a b q+1)) := by
  have hb := Nat.mul_le_mul_right b hw
  constructor
  · intro le
    have e : sends a b q = b+q := by unfold sends; omega
    rw [e]; simp only [Nat.mul_add,Nat.mul_one] at *; omega
  · intro lt
    have e : sends a b q = b+(q+a)/2 := by unfold sends; omega
    have hq := Nat.mul_le_mul_left w (show q+a ≤ 2*((q+a)/2)+1 by omega)
    have aa := Nat.mul_le_mul_right a hw
    rw [e]; simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w 2] at *
    omega

theorem marked (C : Board (V spec)) (k : Nat) (hk : k ≤ D-3)
    (t : List (V spec)) (join : ∀ u ∈ upperLayerVerts k hk, ∀ v ∈ t, (G spec).adj u v) :
    ∃ y, Aim (G spec) (load C (upperLayersUpTo k hk)) t y ∧
      ∃ mask : Fin (D-3) → Bool, (∀ i, k ≤ i.val → mask i = false) ∧
      total (upperLayersUpTo k hk) C + 2 + tally mask spec.width ≤
        (upperLayersUpTo (D:=D) (s:=spec.width) (r3:=m D) (r1:=m D) k hk).length +
        2^(num mask+1)*(y+1) := by
  induction k generalizing t with
  | zero =>
    have h : load C (upperLayersUpTo 0 hk) = single .v0 (C .v0) := by
      funext x; simp [upperLayersUpTo,load,addBoard]
    rw [h]
    refine ⟨_,aim_site _ (join .v0 (by simp [upperLayerVerts])) _,fun _ => false,fun _ _ => rfl,?_⟩
    simp [upperLayersUpTo,num,tally,total_const]; omega
  | succ k ih =>
    let j : Fin (D-3) := ⟨k,by omega⟩
    let l : List (V spec) := upperLayerVerts (k+1) hk
    have len : l.length = spec.width j :=
      (List.length_map (f:=fun x => (LambdaVert.up j x : V spec)) (as:=List.finRange (spec.width j))).trans List.length_finRange
    have pos := spec.wide j
    have ne : l ≠ [] := fun e => by simp [e] at len; omega
    have adj : ∀ u ∈ upperLayerVerts k (by omega), ∀ v ∈ l, (G spec).adj u v := by
      intro u hu v hv
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      apply touches; left
      cases k with
      | zero => simp [upperLayerVerts] at hu; subst u; rfl
      | succ k => obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu; rfl
    obtain ⟨q,hq,mask,zero,hm⟩ := ih (by omega) l adj
    have ha : odds C l ≤ spec.width j := by
      have hl : total l (fun _ => 1) = spec.width j := by simp [total_const,len]
      rw [←hl]; exact total_le_total (by intro x _; omega)
    rw [upperLayersUpTo,append_rev,total_append,List.length_append,len]
    refine ⟨_,dispatch_layer C ne join hq,?_⟩
    rw [LayerMoves.count C l]
    have v := marked_bound (b:=pairs C l)
      (Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ num mask+1 by omega)) ha hm
    by_cases e : q ≤ odds C l
    · exact ⟨mask,fun i hi => zero i (by omega),by have := v.1 e; omega⟩
    refine ⟨fun i => if i=j then true else mask i,?_,?_⟩
    · intro i hi
      have neq : i ≠ j := fun h => by subst i; simp [j] at hi; omega
      simp [neq,zero i (by omega)]
    have z := zero j (Nat.le_refl _)
    unfold num
    rw [mark mask _ j z,mark mask _ j z,Nat.pow_succ _ (_+1)]
    have := v.2 (by omega)
    unfold num at this
    omega

theorem sweep (C : Board (V spec)) (t : List (V spec))
    (join : ∀ u ∈ upperLayerVerts (D-3) (Nat.le_refl _), ∀ v ∈ t, (G spec).adj u v) :
    ∃ y, Aim (G spec) (load C (upper spec)) t y ∧
      total (upper spec) C ≤ 1 + sumUp D spec.width + 2*m D*y := by
  obtain ⟨y,h,mask,_,c⟩ := marked C _ _ t join
  refine ⟨y,h,?_⟩
  have len : (upper spec).length = 1 + sumUp D spec.width := by
    have p := sum_prefix (fun _ : V spec => 1) _ (Nat.le_refl (D-3))
    simp only [total_const,Nat.mul_one,List.length_finRange] at p
    exact p
  have ns : num mask ≤ D-3 := by
    have a : total (List.finRange (D-3)) (fun _ => 1) = D-3 := by simp [total_const]
    refine Nat.le_trans ?_ (Nat.le_of_eq a)
    apply total_le_total; intro i _; split <;> simp
  have pay : 2^(num mask+1) ≤ tally mask spec.width + 2 := by
    by_cases z : num mask = 0
    · rw [z]; omega
    have k : 2^(num mask+1) - 2 ≤ tally mask spec.width := spec.star mask (by change 0 < num mask; omega)
    omega
  have coef : 2^(num mask+1) ≤ 2*m D := by
    rw [Nat.pow_succ,Nat.mul_comm _ 2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ns)
  have le := Nat.mul_le_mul_right y coef
  rw [len,Nat.mul_add,Nat.mul_one] at c
  unfold upper at *
  omega
end WideAll
