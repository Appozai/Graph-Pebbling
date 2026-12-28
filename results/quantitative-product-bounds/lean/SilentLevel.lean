import FinalEntry
open BipartiteSquare BipartiteBalance
namespace FinalFlow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : Graph V} {X : Board V} {t : V}
  {K : Nat} {cs : List V} {y : V → V → Nat}

theorem credit (f : Record G X t K cs y) (M : V → Prop) (C Z : Board V)
    (off : ¬ M t) (one : ∀ i, M i → X i ≤ 1) (bound : ∀ i, ¬ M i → X i ≤ C i)
    (edge : ∀ i j, 0 < y i j → Z j ≤ if M i then Z i else 2 * Z i) :
    K * Z t ≤ total G.verts (fun i => Z i * C i) := by
  let g := fun i => if i = t then K else 0
  let r := fun i => if M i then Z i else 2 * Z i
  have localCost (i : V) :
      r i * total G.verts (y i) + Z i * g i ≤
      Z i * C i + Z i * arrivals G.verts y i := by
    have bal := f.2.1 i
    change 2 * total G.verts (y i) + g i ≤ _ at bal
    by_cases mi : M i
    · have n : i ≠ t := fun e => off (e ▸ mi)
      have z : g i = 0 := by simp [g,n]
      have := one i mi
      have a : total G.verts (y i) ≤ arrivals G.verts y i := by omega
      have := Nat.mul_le_mul_left (Z i) a
      simp only [r,mi,↓reduceIte,z,Nat.mul_zero]; omega
    have l : 2 * total G.verts (y i) + g i ≤ C i + arrivals G.verts y i :=
      Nat.le_trans bal (Nat.add_le_add_right (bound i mi) _)
    have u := Nat.mul_le_mul_left (Z i) l
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (Z i) 2] at u
    simpa only [r,mi,↓reduceIte] using u
  have a : total G.verts (fun j => Z j * arrivals G.verts y j) ≤
      total G.verts (fun i => r i * total G.verts (y i)) := by
    unfold arrivals
    simp only [← total_mul]
    rw [exchange]
    apply total_mono
    intro i
    apply total_mono
    intro j
    by_cases p : 0 < y i j
    · exact Nat.mul_le_mul_right _ (edge i j p)
    simp [Nat.eq_zero_of_not_pos p]
  have b := total_mono G.verts _ _ localCost
  rw [total_add,total_add] at b
  have eq : (fun i => Z i * g i) = fun i => if i = t then K * Z t else 0 := by
    funext i; by_cases e : i = t <;> simp [g,e,Nat.mul_comm]
  rw [eq,total_ite_eq G.nodup (G.complete t)] at b
  omega

abbrev Rising (G : Graph V) (rank : V → Nat) (y : V → V → Nat) :=
  IncPosPath G rank y (fun _ => .plain)

/-- A set of singletons on a common level contributes no required initial
weight if no increasing path of used arcs from that set reaches t. -/
theorem silent (f : Record G X t K cs y) {rank : V → Nat} (valid : ValidRank G rank)
    (M : V → Prop) (C : Board V) {a : Nat}
    (below : a < rank t) (level : ∀ i, M i → rank i = a)
    (one : ∀ i, M i → X i ≤ 1) (bound : ∀ i, ¬ M i → X i ≤ C i)
    (blocked : ∀ i, M i → ¬ Rising G rank y i t) :
    K * 2 ^ rank t ≤ rankWeight G rank C := by
  let low : V → Prop := fun v => ∃ i, M i ∧ Rising G rank y i v
  let Z := fun i => if low i then 2^rank i else 2 * 2^rank i
  have full (i : V) (mi : M i) : ¬ low i := by
    rintro ⟨j,mj,p⟩
    have u := p.rank_lt
    rw [level i mi,level j mj] at u; omega
  have atT : ¬ low t := fun ⟨i,mi,p⟩ => blocked i mi p
  have off : ¬ M t := fun mt => by have := level t mt; omega
  have up (i j : V) (p : 0 < y i j) (e : rank j = rank i + 1) (m : M i ∨ low i) :
      low j := by
    rcases m with mi|⟨u,mu,w⟩
    · exact ⟨i,mi,.single (by decide) p e⟩
    · exact ⟨u,mu,w.append_single (by decide) p e⟩
  have edge (i j : V) (p : 0 < y i j) :
      Z j ≤ if M i then Z i else 2 * Z i := by
    rcases valid i j (f.1 i j p) with e|e
    · by_cases mi : M i
      · simp only [Z,mi,full i mi,up i j p e (.inl mi),↓reduceIte,e,Nat.pow_succ]; omega
      by_cases d : low i
      · simp only [Z,mi,d,up i j p e (.inr d),↓reduceIte,e,Nat.pow_succ]; omega
      simp only [Z,mi,d,↓reduceIte,e,Nat.pow_succ]; split <;> omega
    · simp only [Z,e,Nat.pow_succ]
      split <;> split <;> split <;> omega
  have z := credit f M C Z off one bound edge
  have h : total G.verts (fun i => Z i * C i) ≤ 2 * rankWeight G rank C := by
    unfold rankWeight
    rw [← total_mul]
    apply total_mono
    intro i
    rw [Nat.mul_comm (C i),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold Z; split <;> omega)
  have u := Nat.le_trans z h
  simp only [Z,atT,↓reduceIte,Nat.mul_left_comm K 2] at u
  omega

end FinalFlow
