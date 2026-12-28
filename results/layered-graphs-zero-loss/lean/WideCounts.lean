import WideGates
open GraphPebbling.Core GraphPebbling.PaperD Separator
namespace WideAll
set_option maxHeartbeats 1400000
variable {D : Nat} {spec : Profile D} {i j : I D} {x z r : V spec} {C : Board (V spec)} {y : Nat}

theorem group_pos (i : I D) : 1 ≤ (groups spec i).length := by
  obtain ⟨u,h⟩ := group_some (spec:=spec) i
  exact List.length_pos_of_mem h

theorem group_max (h : ∀ x ∈ groups spec i, C x ≤ 1) : total (groups spec i) C ≤ (groups spec i).length := by
  simpa only [total_const,Nat.mul_one] using
    (total_le_total (g:=fun _ => 1) h)

theorem blocks (k : Nat) (e : I D → Nat)
    (h : ∀ i, C (.mid i) + total (groups spec i) C ≤ (groups spec i).length + k + e i) :
    low C ≤ 4*m D + (m D+m D)*k + total (ids D) e + C .vx := by
  have sum : total (ids D) (fun i => (groups spec i).length) = 4*m D := by
    have t := total_bot_eq_sum_groups (fun _ : V spec => 1)
    simp only [total_const,Nat.mul_one,List.length_finRange] at t
    unfold ids groups
    rw [←t]; omega
  have hh := total_le_total (xs:=ids D) (fun i _ => h i)
  rw [total_add,total_add,total_add,sum,total_const] at hh
  simp only [ids,List.length_finRange] at hh
  unfold low; rw [total_add]
  exact Nat.add_le_add_right hh _

theorem group_sum (k : Nat)
    (h : ∀ i, C (.mid i) + total (groups spec i) C ≤ (groups spec i).length + k) :
    low C ≤ 4*m D + (m D+m D)*k + C .vx := by
  simpa only [total_const,Nat.mul_zero,Nat.add_zero] using blocks (C:=C) k (fun _ => 0) h

theorem only_mids (k : Nat) (h : ∀ i, C (.mid i) ≤ k)
    (z : ∀ i, ∀ v ∈ groups spec i, C v = 0) : low C ≤ (m D+m D)*k + C .vx := by
  have hh : total (ids D) (fun i => C (.mid i) + total (groups spec i) C) ≤
      total (ids D) (fun _ => k) := by
    apply total_le_total
    intro i _
    rw [total_zero_of_all_zero (z i),Nat.add_zero]
    exact h i
  rw [total_const] at hh
  simp only [ids,List.length_finRange] at hh
  exact Nat.add_le_add_right hh _

theorem bot_one (hD : 4 ≤ D) (hr : r ∈ groups spec i) (h : Blocked C r 1) :
    low C ≤ 4*m D := by
  have f := plain hD h
  have adj := (G spec).symm (match_adj hr)
  have mi := pair_forbidden (h i) adj
  simp [bonus,addBoard,single] at mi
  have ax := pair_forbidden f (vx_adj hr)
  let A := addBoard C (single r 1)
  have md (j : I D) : A (.mid j) = C (.mid j) := by
    simp [A,addBoard,single,Ne.symm ((kinds hr).1 _)]
  have gr (j : I D) (x : V spec) (hx : x ∈ groups spec j) : A x ≤ 1 := by
    by_cases eq : x=r
    · subst x; simp [A,addBoard,single,empty f]
    simp [A,addBoard,single,eq]
    by_cases ji : j=i
    · subst j
      apply Nat.le_of_not_gt; intro big
      have e := gate_zero (h i) (x:=x) (by simp [bonus,addBoard,single,(kinds hx).1]; omega)
        (match_adj hx) adj
      simp [bonus,addBoard,single] at e
    exact pair_forbidden f (across ji hx hr)
  have bound : low A ≤ 4*m D+(m D+m D)*0+A .vx := by
    apply group_sum 0
    intro j
    rw [md]
    by_cases a : C (.mid j) = 0
    · simpa [a] using group_max (gr j)
    have ji : j ≠ i := by intro e; subst j; omega
    have atj : 2 ≤ bonus C j 1 (.mid j) := by simp [bonus,addBoard,single]; omega
    have z : total (groups spec j) A = 0 := by
      apply total_zero_of_all_zero
      intro x hx
      have e := across ji hx hr
      have ne : x ≠ r := by intro u; subst x; exact (G spec).irrefl _ e
      have g := gate_zero (h j) atj ((G spec).symm (match_adj hx)) e
      simp [bonus,addBoard,single,(kinds hx).1] at g
      simp [A,addBoard,single,ne,g]
    have one : C (.mid j) ≤ 1 := by
      apply Nat.le_of_not_gt; intro big
      have e := gate_zero (h i) (x:=.mid j)
        (by simp [bonus,addBoard,single,ji]; omega) (mid_adj (spec:=spec) ji) adj
      simp [bonus,addBoard,single] at e
    have := group_pos (spec:=spec) j; omega
  have av : A .vx = C .vx := by simp [A,addBoard,single,Ne.symm (kinds hr).2.1]
  rw [av] at bound
  unfold A at bound
  rw [low_add,low_single (bot hr)] at bound
  omega

theorem bot_price (hD : 4 ≤ D) (hr : r ∈ groups spec i) : HasRootedUpper (G spec) r 1 (G spec).order := by
  apply lift_price hD
  intro B y blocked
  have a := pair_forbidden (blocked i) ((G spec).symm (match_adj hr))
  simp [bonus,addBoard,single] at a
  have : y=0 ∨ y=1 := by omega
  rcases this with rfl | rfl
  · have := bot_gate hD hr (plain hD blocked); omega
  have := bot_one hD hr blocked; omega

theorem vx_zero (hD : 4 ≤ D) (h : Fail C .vx) : low C ≤ 6*m D := by
  have ax := empty h
  have a (i : I D) (x : V spec) (hx : x ∈ groups spec i) := pair_forbidden h ((G spec).symm (vx_adj hx))
  have z (i : I D) (p : 2 ≤ C (.mid i)) : total (groups spec i) C = 0 :=
    total_zero_of_all_zero fun x hx => gate_zero h p ((G spec).symm (match_adj hx)) ((G spec).symm (vx_adj hx))
  by_cases big : ∃ i, 3 ≤ C (.mid i)
  case neg =>
    have g : low C ≤ 4*m D+(m D+m D)*1+C .vx := by
      apply group_sum 1
      intro i
      have u := group_max (a i)
      by_cases p : 2 ≤ C (.mid i)
      · have := group_pos (spec:=spec) i; have := z i p
        have b : C (.mid i) < 3 := Nat.lt_of_not_ge fun e => big ⟨_,e⟩
        omega
      omega
    omega
  obtain ⟨i,p⟩ := big
  have g : low C ≤ 4*m D+(m D+m D)*0+total (ids D) (single i 2)+C .vx := by
    apply blocks
    intro j
    obtain ⟨x,hx⟩ := group_some (spec:=spec) j
    have b := (G spec).symm (match_adj hx)
    have c := (G spec).symm (vx_adj hx)
    have := group_pos (spec:=spec) j
    by_cases eq : j=i
    · subst j
      have := cap h b c
      rw [z i (by omega)]; simp [single]; omega
    have small : C (.mid j) ≤ 1 := by
      apply Nat.le_of_not_gt; intro t
      obtain ⟨A,f,v,_⟩ := spent h t (mid_adj (spec:=spec) eq)
      obtain ⟨u,hu⟩ := group_some (spec:=spec) i
      have := cap f ((G spec).symm (match_adj hu)) ((G spec).symm (vx_adj hu))
      omega
    by_cases o : C (.mid j) = 0
    · have := group_max (a j); omega
    obtain ⟨A,f,v,le⟩ := spent h (show 2 ≤ C (.mid i) by omega) (mid_adj (spec:=spec) (Ne.symm eq))
    have zz : total (groups spec j) C = 0 := by
      apply total_zero_of_all_zero
      intro w hw
      have := gate_zero f (show 2 ≤ A (.mid j) by omega) ((G spec).symm (match_adj hw)) ((G spec).symm (vx_adj hw))
      have := le w ((kinds hw).1 i); omega
    omega
  have t : total (ids D) (single i 2) = 2 := total_ite_eq (List.nodup_finRange _) (List.mem_finRange _) _
  have := wm hD; omega
end WideAll
