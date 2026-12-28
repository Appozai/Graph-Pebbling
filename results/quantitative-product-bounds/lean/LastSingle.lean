import LastSites
open BipartiteSquare BipartiteSquare.FinalEntry
namespace LastSites
open scoped Classical
variable {L : Nat}

theorem sees {h : 4 ≤ L} {a b : Letter L} {s : P L}
    (hs : prodRank s = 2 * DParam L - 1) (path : ProdUpPath h (mark h a b) s) :
    matchesFinal s a b := by
  have d := DParam_ge h
  have m := hParam_ge h
  obtain ⟨p,q⟩ := path.proj h
  unfold prodRank at hs
  unfold matchesFinal
  by_cases le : s.1.rank ≤ DParam L - 1
  · simp only [le,↓reduceIte]
    obtain ⟨j,hj,hk,w,l,e,u⟩ := letter_persistence h p
      (show (mark h a b).1 = word7 h a from rfl) (by omega)
    rw [e]
    exact u a (by simp [singleWord])
  simp only [le,↓reduceIte]
  obtain ⟨j,hj,hk,w,l,e,u⟩ := letter_persistence h q
    (show (mark h a b).2 = word7 h b from rfl) (by omega)
  rw [e]
  exact u b (by simp [singleWord])

theorem necessary_one (h : 4 ≤ L) (n K : Nat)
    (win : Many.Delivers (Y h) (stock h n) (pD L,pD L) K) :
    K * (FParam L * FParam L) ≤ n + unitCost * (K * BParam L) := by
  obtain ⟨cs,y,f⟩ := FinalFlow.stacked win
  let M := fun p : P L => ∃ a b, p = mark h a b ∧ Comp L a b ∧
    ¬ ∃ s ∈ cs, matchesFinal s a b
  have d := DParam_ge h
  have m := hParam_ge h
  have rank : prodRank (pD L,pD L) = 2 * DParam L := by
    change DParam L + DParam L = 2 * DParam L; omega
  have level (p) (hp : M p) : prodRank p = 14 := by
    obtain ⟨a,b,rfl,_⟩ := hp; rfl
  have low (p) (hp : M p) : stock h n p ≤ 1 := by
    obtain ⟨a,b,rfl,e,_⟩ := hp
    have ne : mark h a b ≠ (p0 L,p0 L) := by
      intro eq
      have v : (14:Nat) = 0 := congrArg prodRank eq
      omega
    simp [stock,boardAdd,base,ne,marked,one,e]
  have bound (p) (hp : ¬ M p) : stock h n p ≤ charge h n cs p := by
    unfold stock charge boardAdd
    apply Nat.add_le_add_left
    by_cases ex : ∃ a b, p = mark h a b
    · obtain ⟨a,b,rfl⟩ := ex
      rw [marked,marked]
      by_cases eq : Comp L a b
      · have keep : ∃ s ∈ cs, matchesFinal s a b := Classical.byContradiction
          fun no => hp ⟨a,b,rfl,eq,no⟩
        simp [one,kept,eq,keep]
      simp [one,kept,eq]
    rw [blank h one ex]; exact Nat.zero_le _
  have blocked (p) (hp : M p) : ¬ FinalFlow.Rising (Y h) prodRank y p (pD L,pD L) := by
    obtain ⟨a,b,rfl,_,bad⟩ := hp
    intro path
    obtain ⟨s,yes,e,up⟩ := last_arc h f.1 path
    rw [rank] at e
    exact bad ⟨s,f.2.2.1 s yes,sees (by omega) up⟩
  have a := FinalFlow.silent f (prodRank_valid h) M (charge h n cs)
    (by rw [rank];omega : 14 < prodRank (pD L,pD L)) level low bound blocked
  rw [rank,show 2 * DParam L = DParam L + DParam L by omega,Nat.pow_add] at a
  exact Nat.le_trans a (Nat.le_trans (charge_bound h n cs)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f.2.2.2)) _))

theorem power_gap (h : 4 ≤ L) :
    unitCost * BParam L < FParam L * FParam L := by
  have d := DParam_ge h
  have m := hParam_ge h
  have a : L ≤ mParam L := by unfold mParam; have := lt_two_pow L; omega
  have b : mParam L ≤ hParam L := by
    unfold hParam; rw [Nat.pow_two]; have := Nat.le_mul_self (mParam L); omega
  unfold unitCost BParam FParam
  rw [← Nat.pow_add,← Nat.pow_add]
  have u := Nat.pow_le_pow_right (show 0<(2:Nat) by decide)
    (show 14+(L-1)+1 ≤ DParam L + DParam L by omega)
  rw [Nat.pow_succ] at u
  have := two_pow_pos (14+(L-1)); omega

theorem origin_amount (h : 4 ≤ L) {K : Nat} (k : 1 ≤ K) :
    ∃ n, n + unitCost * (K * BParam L) + 1 = K * (FParam L * FParam L) := by
  have a := Nat.mul_lt_mul_of_pos_left (power_gap h) k
  rw [Nat.mul_left_comm K unitCost] at a
  exact ⟨K * (FParam L * FParam L) - unitCost * (K * BParam L) - 1,by omega⟩

theorem failure (h : 4 ≤ L) {K : Nat} (k : 1 ≤ K) :
    ∃ n, mass (Y h) (stock h n) + unitCost * (K * BParam L) + 1 =
      K * (FParam L * FParam L) + L * BParam L ∧
      ¬ Many.Delivers (Y h) (stock h n) (pD L,pD L) K := by
  obtain ⟨n,e⟩ := origin_amount h k
  exact ⟨n,by rw [stock_size];omega,fun w => by have := necessary_one h n K w;omega⟩

end LastSites
