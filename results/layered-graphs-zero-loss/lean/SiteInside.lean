import SiteBase
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll.AllSites
set_option maxHeartbeats 2000000
variable {D : Nat} {spec : Profile D}

/-- The initial contribution of the lower block is needed only up to m.
At level k the saturation threshold has dropped to 2^k. -/
theorem inward (hD : 4 ≤ D) (C : Board (V spec)) (k : Nat) (hk : k ≤ D-3) :
    ∃ A y, addBoard A (load C (part spec k hk)) = C ∧
    Aim (G spec) A (layer spec k hk) y ∧
    (2^k ≤ y ∨ ∃ mask : Fin (D-3) → Bool, (∀ i, i.val < k → mask i = false) ∧
      ceilHalfMass (G spec) C + (part spec k hk).length + 1 + tally mask spec.width ≤
        (G spec).order + total (part spec k hk) (rounded C) + 2^num mask*(y+1)) := by
  induction n : D-3-k using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases eq : k=D-3
    · subst k
      obtain ⟨y,aim,c⟩ := foundation hD C
      refine ⟨_,_,split C,aim,?_⟩
      rcases c with c|c
      · exact .inl c
      refine .inr ⟨fun _ => false,fun _ _ => rfl,?_⟩
      change mass (G spec) (rounded C) + (upper spec).length + 1 + tally _ _ ≤
        _ + total (upper spec) (rounded C) + _
      rw [split_mass,order,length_top]
      simp [num,tally,total_const]; omega
    have sk : k+1 ≤ D-3 := by omega
    obtain ⟨A,q,eqA,hq,c⟩ := ih (D-3-(k+1)) (by omega) (k+1) sk rfl
    let j : Fin (D-3) := ⟨k,by omega⟩
    let l := layer spec (k+1) sk
    have len : l.length = spec.width j :=
      (List.length_map (f:=fun x => (LambdaVert.up j x : V spec)) (as:=List.finRange (spec.width j))).trans List.length_finRange
    have pos := spec.wide j
    have ne : l ≠ [] := fun e => by simp [e] at len; omega
    have back : ∀ u ∈ l, ∀ v ∈ layer spec k hk, (G spec).adj u v :=
      fun u hu v hv => (G spec).symm (link k sk v hv u hu)
    have parts : part spec (k+1) sk = part spec k hk ++ l := rfl
    refine ⟨_,_,?_,dispatch_layer C ne back hq,?_⟩
    · rw [parts,append_rev] at eqA
      conv => rhs; rw [←eqA]
      funext x; simp only [addBoard]; omega
    rcases c with big | ⟨mask,zero,hm⟩
    · left; rw [Nat.pow_succ] at big; unfold sends; omega
    have ha : odds C l ≤ spec.width j := by
      have hl : total l (fun _ => 1) = spec.width j := by simp [total_const,len]
      rw [←hl]; exact total_le_total (by intro x _; omega)
    rw [parts,total_append,List.length_append,len,bill C l] at hm
    right
    have v := turn (b:=pairs C l) (Nat.one_le_pow _ _ (by decide)) ha hm
    by_cases e : q ≤ odds C l
    · exact ⟨mask,fun i hi => zero i (by omega),by have := v.1 e; omega⟩
    refine ⟨fun i => if i=j then true else mask i,?_,?_⟩
    · intro i hi
      have neq : i ≠ j := fun h => by subst i; simp [j] at hi
      simp [neq,zero i (by omega)]
    have z := zero j (by simp [j])
    unfold num
    rw [mark mask _ j z,mark mask _ j z,Nat.pow_succ]
    have := v.2 (by omega)
    unfold num at this
    omega

abbrev Least (hD : 4 ≤ D) (r : V spec) (C : Board (V spec)) :=
  Prepub.Far.Minimal (G spec) (conn spec hD) r C

theorem dispute {hD : 4 ≤ D} {r : V spec} {C : Board (V spec)}
    (d : Least hD r C) : (G spec).order + 1 ≤ mass (G spec) (rounded C) := by
  have h := Prepub.Far.score d
  rw [(class_zero hD).2 r] at h
  exact h

theorem close {hD : 4 ≤ D} {x v r : V spec} {C : Board (V spec)}
    (d : Least hD r C) (e : (G spec).adj x v) (f : (G spec).adj v r) : C x ≤ 1 :=
  Nat.le_of_not_gt fun p => (Prepub.Far.deep d p).2 ⟨v,e,f⟩

theorem inside {hD : 4 ≤ D} {j : Fin (D-3)} {t : Fin (spec.width j)}
    {C : Board (V spec)} (d : Least hD (.up j t) C) : False := by
  let k := j.val
  have sk : k+1 ≤ D-3 := j.isLt
  have hk : k ≤ D-3 := Nat.le_of_lt j.isLt
  let l := layer spec (k+1) sk
  let r : V spec := .up j t
  have mem : r ∈ l := List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩
  obtain ⟨A,y,splitA,hy,capY⟩ := inward hD C (k+1) sk
  obtain ⟨x,hx,mask,_,capX⟩ := account C k hk l (link k sk)
  have parts : part spec (k+1) sk = part spec k hk ++ l := rfl
  rw [parts,append_rev] at splitA
  have sub : leBoard (addBoard A (load C (part spec k hk))) C := by
    intro u; have := congrFun splitA u; simp only [addBoard] at *; omega
  have bound : y+x ≤ 1 := by
    obtain ⟨E,p,q⟩ := delivers_mono _ sub (aim_deliver (aim_add hy hx) mem)
    exact Nat.le_of_not_gt fun ge => d.fail.1 ⟨E,p,Nat.le_trans ge q⟩
  have sx := small spec mask (y:=x) (by omega)
  rcases capY with big | ⟨mask',_,cap⟩
  · have h : 2 ≤ 2^(k+1) := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ k+1 by omega)
    omega
  have sy := small spec mask' (y:=y) (by omega)
  rw [parts,total_append,List.length_append] at cap
  obtain ⟨v,ev⟩ := rank_site (spec:=spec) hD k (by omega)
  have thin : total l (rounded C) + 1 ≤ l.length := by
    have b : total l (fun u => rounded C u + single r 1 u) ≤ total l (fun _ => 1) := by
      apply total_le_total
      intro u hu
      by_cases a : u=r
      · subst u
        have z : C r=0 := Prepub.Far.zero d
        simp [rounded,z,single]
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
      have e := close d ((G spec).symm (touches j b (.inl ev))) (touches j t (.inl ev))
      simp only [rounded,single,ite_eq_right a]
      change (C (.up j b)+1)/2 + 0 ≤ 1
      omega
    rw [total_add,total_const,Nat.mul_one] at b
    have := le_total_of_mem (f:=single r 1) mem
    simp [single] at this
    omega
  have loss : (G spec).order+1 ≤ ceilHalfMass (G spec) C := dispute d
  omega
end WideAll.AllSites
