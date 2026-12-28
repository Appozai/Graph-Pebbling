import SiteDebit
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll.AllSites
set_option maxHeartbeats 2000000
variable {D : Nat} {spec : Profile D}
variable {r x : V spec} {B C : Board (V spec)} {i : I D} {y : Nat}

theorem mid_stop {hD : 4 ≤ D} (d : Least hD (.mid i) B) : False := by
  obtain ⟨A,y,s,_,_,_,_,ge⟩ := floor_case d (middle i)
  exact s i i 2 0 (by omega) ⟨_,.refl _,by simp [bonus,addBoard,single]⟩

def Budget (r : V spec) := ∀ A z, Blocked A r z → low A + 2*m D*z ≤ 6*m D

theorem one_site (hD : 4 ≤ D) (s : Stops B r y)
    (b : 6*m D+1 ≤ low B + m D*(y-1)) (bound : Budget r)
    {k n : Nat} (pos : 1 ≤ k) (ge : 2*k ≤ y)
    (hx : Base x) (p : n ≤ B x) (a : n ≤ 2)
    (win : Solves (G spec) (bonus (single x n) i k) r) : False := by
  apply spend hD s b bound pos ge _ _ win
  · intro v
    by_cases e : v=x
    · subst v; simpa [single] using p
    simp [single,e]
  rw [low_single hx]; exact a

theorem via (hx : x ∈ groups spec i) (e : (G spec).adj x r)
    (hm : 2 ≤ B (.mid i)) (p : 1 ≤ B x) : Solves (G spec) B r := by
  apply Classical.byContradiction
  intro fail
  have := gate_zero fail hm ((G spec).symm (match_adj hx)) e
  omega

theorem no_double (hD : 4 ≤ D) (s : Stops B r y)
    (b : 6*m D+1 ≤ low B + m D*(y-1)) (bound : Budget r)
    (ge : 2 ≤ y) (hx : x ∈ groups spec i) (e : (G spec).adj x r)
    (p : 1 ≤ B (.mid i)) : B x = 0 := by
  apply Nat.eq_zero_of_not_pos; intro q
  let W : Board (V spec) := addBoard (single (.mid i) 1) (single x 1)
  apply spend hD s b bound (i:=i) (W:=W) (k:=1) (by decide) ge
  · intro v
    by_cases a : v=x
    · subst v; simpa [W,addBoard,single,(kinds hx).1] using (show 1 ≤ B x from q)
    by_cases c : v=.mid i
    · subst v; simpa [W,addBoard,single,a] using p
    simp [W,addBoard,single,a,c]
  · unfold W; rw [low_add,low_single (middle i),low_single (bot hx)]; decide
  apply via hx e
  · simp [bonus,W,addBoard,single,Ne.symm ((kinds hx).1 _)]
  simp [bonus,W,addBoard,single,(kinds hx).1]

theorem foot_stop {hD : 4 ≤ D} (d : Least hD r C) (hr : r ∈ groups spec i) : False := by
  obtain ⟨B,y,s,b,z,one,_,ge⟩ := floor_case d (bot hr)
  have bound : Budget r := fun _ _ => foot_budget hD hr
  have e := (G spec).symm (match_adj hr)
  have mi : B (.mid i) = 0 := by
    apply Nat.eq_zero_of_not_pos; intro p
    apply one_site hD s b bound (k:=1) (i:=i) (by decide) ge (middle i) p (by decide)
    exact delivers_of_walkLen _ (.step e (.refl _)) (by simp [bonus,addBoard,single])
  by_cases a : 4 ≤ y
  · apply one_site hD s b bound (k:=2) (i:=i) (by decide) a (middle i) (Nat.zero_le _) (by decide)
    exact delivers_of_walkLen _ (.step e (.refl _)) (by simp [bonus,addBoard,single])
  let A := addBoard B (single r 1)
  have u : low A ≤ 4*m D+(m D+m D)*0+A .vx := by
    apply group_sum
    intro j
    have md : A (.mid j) = B (.mid j) := by simp [A,addBoard,single,Ne.symm ((kinds hr).1 _)]
    rw [md]
    by_cases c : B (.mid j) = 0
    · simp only [c,Nat.zero_add,Nat.add_zero]
      apply group_max; intro x hx
      by_cases xr : x=r
      · subst x; simp [A,addBoard,single,z]
      simpa [A,addBoard,single,xr] using one x (bot hx)
    have ne : j ≠ i := by intro h; subst j; omega
    have hole : total (groups spec j) A = 0 := by
      apply total_zero_of_all_zero
      intro x hx
      have edge := across ne hx hr
      have xr : x ≠ r := by intro h; subst x; exact (G spec).irrefl _ edge
      have emptyX := no_double hD s b bound ge hx edge (by omega)
      simp [A,addBoard,single,xr,emptyX]
    have := one _ (middle j); have := group_pos (spec:=spec) j
    omega
  have av : A .vx = B .vx := by simp [A,addBoard,single,Ne.symm (kinds hr).2.1]
  rw [av] at u
  unfold A at u
  rw [low_add,low_single (bot hr)] at u
  have := one _ apexB
  have := Nat.mul_le_mul_left (m D) (show y-1 ≤ 2 by omega)
  omega

theorem apex_stop {hD : 4 ≤ D} (d : Least hD (spec:=spec) .vx C) : False := by
  obtain ⟨B,y,s,b,z,one,_,ge⟩ := floor_case d apexB
  have bound : Budget (spec:=spec) .vx := fun _ _ => apex_budget hD
  have u : low B ≤ 4*m D+(m D+m D)*0+B .vx := by
    apply group_sum
    intro i
    by_cases c : B (.mid i) = 0
    · simpa [c] using group_max (C:=B) (i:=i) (fun _ hx => one _ (bot hx))
    have a : total (groups spec i) B = 0 :=
      total_zero_of_all_zero fun _ hx =>
        no_double hD s b bound ge hx ((G spec).symm (vx_adj hx)) (by omega)
    have := group_pos (spec:=spec) i; have := one _ (middle i); omega
  have four : 4 ≤ y := by
    apply Nat.le_of_not_gt; intro lt
    have := Nat.mul_le_mul_left (m D) (show y-1 ≤ 2 by omega)
    omega
  have hole (i : I D) (x) (hx : x ∈ groups spec i) : B x = 0 := by
    apply Nat.eq_zero_of_not_pos; intro p
    apply one_site hD s b bound (k:=2) (i:=i) (by decide) four (bot hx) p (by decide)
    apply via hx ((G spec).symm (vx_adj hx))
    · simp [bonus,addBoard,single,Ne.symm ((kinds hx).1 _)]
    simp [bonus,addBoard,single,(kinds hx).1]
  have six : 6 ≤ y := by
    apply Nat.le_of_not_gt; intro lt
    have := only_mids (C:=B) 1 (fun i => one _ (middle i)) hole
    have := Nat.mul_le_mul_left (m D) (show y-1 ≤ 4 by omega)
    omega
  have vacant (i : I D) : B (.mid i) ≤ 0 := by
    apply Nat.le_of_not_gt; intro p
    obtain ⟨x,hx⟩ := group_some (spec:=spec) i
    apply one_site hD s b bound (k:=3) (i:=i) (by decide) six (middle i) p (by decide)
    exact delivers_of_walkLen _ (.step ((G spec).symm (match_adj hx))
      (.step ((G spec).symm (vx_adj hx)) (.refl _))) (by simp [bonus,addBoard,single])
  have eight : 8 ≤ y := by
    apply Nat.le_of_not_gt; intro lt
    have := only_mids (C:=B) 0 vacant hole
    have := Nat.mul_le_mul_left (m D) (show y-1 ≤ 6 by omega)
    omega
  let i : I D := ⟨0,by have := wm hD; omega⟩
  obtain ⟨x,hx⟩ := group_some (spec:=spec) i
  apply one_site hD s b bound (k:=4) (i:=i) (by decide) eight (middle i) (Nat.zero_le _) (by decide)
  exact delivers_of_walkLen _ (.step ((G spec).symm (match_adj hx))
    (.step ((G spec).symm (vx_adj hx)) (.refl _))) (by simp [bonus,addBoard,single])
end WideAll.AllSites
