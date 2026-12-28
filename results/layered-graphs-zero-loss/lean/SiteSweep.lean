import WideAll
import FarCore
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll.AllSites
set_option maxHeartbeats 2000000
variable {D : Nat} {spec : Profile D}

def rounded (B : Board (V spec)) := fun v => (B v+1)/2
abbrev part (spec : Profile D) (k : Nat) (hk : k ≤ D-3) : List (V spec) := upperLayersUpTo k hk
abbrev layer (spec : Profile D) (k : Nat) (hk : k ≤ D-3) : List (V spec) := upperLayerVerts k hk

theorem link (k : Nat) (hk : k+1 ≤ D-3) :
    ∀ u ∈ layer spec k (by omega), ∀ v ∈ layer spec (k+1) hk, (G spec).adj u v := by
  intro u hu v hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
  apply touches; left
  cases k with
  | zero => simp [layer,upperLayerVerts] at hu; subst u; rfl
  | succ k => obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu; rfl

theorem turn {M T a b q W w : Nat} (hw : 1 ≤ w) (ha : a ≤ W)
    (h : M ≤ T + w*(q+1)) :
    (q ≤ a → M+(b+a) ≤ T+W+w*(sends a b q+1)) ∧
    (a < q → M+(b+a) ≤ T+w*2*(sends a b q+1)) := by
  have hb := Nat.mul_le_mul_right b hw
  constructor
  · intro le
    have e : sends a b q = b+q := by unfold sends; omega
    rw [e]; simp only [Nat.mul_add,Nat.mul_one] at *; omega
  · intro lt
    have e : sends a b q = b+(q+a)/2 := by unfold sends; omega
    rw [e]
    have hq := Nat.mul_le_mul_left w (show q+a ≤ 2*((q+a)/2)+1 by omega)
    have aa := Nat.mul_le_mul_right a hw
    simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w 2] at *
    omega

theorem bill (C : Board (V spec)) (l : List (V spec)) :
    total l (rounded C) = pairs C l + odds C l := by
  unfold pairs odds rounded; rw [←total_add]; apply total_congr; intro _ _; omega

theorem account (C : Board (V spec)) (k : Nat) (hk : k ≤ D-3)
    (t : List (V spec)) (join : ∀ u ∈ layer spec k hk, ∀ v ∈ t, (G spec).adj u v) :
    ∃ y, Aim (G spec) (load C (part spec k hk)) t y ∧
      ∃ mask : Fin (D-3) → Bool, (∀ i, k ≤ i.val → mask i = false) ∧
      total (part spec k hk) (rounded C) + 1 + tally mask spec.width ≤
        (part spec k hk).length + 2^num mask*(y+1) := by
  induction k generalizing t with
  | zero =>
    have h : load C (part spec 0 hk) = single .v0 (C .v0) := by
      funext x; simp [part,upperLayersUpTo,load,addBoard]
    rw [h]
    refine ⟨_,aim_site _ (join .v0 (by simp [layer,upperLayerVerts])) _,fun _ => false,fun _ _ => rfl,?_⟩
    simp [part,upperLayersUpTo,num,tally,total_const,rounded]; omega
  | succ k ih =>
    let j : Fin (D-3) := ⟨k,by omega⟩
    let l := layer spec (k+1) hk
    have len : l.length = spec.width j :=
      (List.length_map (f:=fun x => (LambdaVert.up j x : V spec)) (as:=List.finRange (spec.width j))).trans List.length_finRange
    have pos := spec.wide j
    have ne : l ≠ [] := fun e => by simp [e] at len; omega
    obtain ⟨q,hq,mask,zero,hm⟩ := ih (by omega) l (link k hk)
    have ha : odds C l ≤ spec.width j := by
      have hl : total l (fun _ => 1) = spec.width j := by simp [total_const,len]
      rw [←hl]; exact total_le_total (by intro x _; omega)
    change ∃ y, Aim _ (load C (part spec k (by omega) ++ l)) _ y ∧ _
    rw [append_rev]
    refine ⟨_,dispatch_layer C ne join hq,?_⟩
    have eq : part spec (k+1) hk = part spec k (by omega) ++ l := rfl
    rw [eq,total_append,List.length_append,len,bill C l]
    have v := turn (b:=pairs C l) (Nat.one_le_pow _ _ (by decide)) ha hm
    by_cases e : q ≤ odds C l
    · exact ⟨mask,fun i hi => zero i (by omega),by have := v.1 e; omega⟩
    refine ⟨fun i => if i=j then true else mask i,?_,?_⟩
    · intro i hi
      have neq : i ≠ j := fun h => by subst i; simp [j] at hi; omega
      simp [neq,zero i (by omega)]
    have z := zero j (Nat.le_refl _)
    unfold num
    rw [mark mask _ j z,mark mask _ j z,Nat.pow_succ]
    have := v.2 (by omega)
    unfold num at this
    omega

theorem paid (spec : Profile D) (mask : Fin (D-3) → Bool) :
    2^num mask*2 ≤ tally mask spec.width + 2 := by
  by_cases z : num mask = 0
  · rw [z]; omega
  have k : 2^(num mask+1) - 2 ≤ tally mask spec.width := spec.star mask (by change 0 < num mask; omega)
  rw [Nat.pow_succ] at k; omega

theorem small (spec : Profile D) (mask : Fin (D-3) → Bool) {y : Nat} (le : y ≤ 1) :
    2^num mask*(y+1) ≤ tally mask spec.width + 1 + y := by
  have := paid spec mask
  have : y=0 ∨ y=1 := by omega
  rcases this with rfl | rfl <;> simp <;> omega

theorem length_top (spec : Profile D) : (upper spec).length = 1+sumUp D spec.width := by
  have p := sum_prefix (fun _ : V spec => 1) _ (Nat.le_refl (D-3))
  simp only [total_const,Nat.mul_one,List.length_finRange] at p
  exact p

theorem mid_link (hD : 4 ≤ D) :
    ∀ u ∈ upperLayerVerts (D-3) (Nat.le_refl _), ∀ v ∈ (ids D).map (fun i => (LambdaVert.mid i : V spec)), (G spec).adj u v := by
  intro u hu v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  suffices ∀ (k : Nat) (hk : k ≤ D-3), D-3 = k → u ∈ layer spec k hk → (G spec).adj u (.mid i) from
    this _ _ rfl hu
  intro k hk he hu
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact decide_eq_true he.symm

theorem outbound (hD : 4 ≤ D) (C : Board (V spec)) :
    ∃ y, Aim (G spec) (load C (upper spec)) ((ids D).map .mid) y ∧
      total (upper spec) (rounded C) ≤ (upper spec).length + 1 + m D*(y-1) := by
  obtain ⟨y,h,mask,_,c⟩ := account C _ _ _ (mid_link hD)
  refine ⟨y,h,?_⟩
  have ns : num mask ≤ D-3 := by
    have a : total (List.finRange (D-3)) (fun _ => 1) = D-3 := by simp [total_const]
    refine Nat.le_trans ?_ (Nat.le_of_eq a)
    apply total_le_total; intro i _; split <;> simp
  have pay := paid spec mask
  have co : 2^num mask ≤ m D := Nat.pow_le_pow_right (by decide) ns
  have le := Nat.mul_le_mul_left (2^num mask) (show y+1 ≤ 2+(y-1) by omega)
  rw [Nat.mul_add _ 2] at le
  have := Nat.mul_le_mul_right (y-1) co
  change total (upper spec) (rounded C) + 1 + tally mask spec.width ≤
    (upper spec).length + 2^num mask*(y+1) at c
  omega
end WideAll.AllSites
