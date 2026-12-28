import Five
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 1800000

def W (x y : V) (n : Nat) : Prop := ∃ d, d ≤ n ∧ WalkLen G x y d
variable {x y z : V} {n m : Nat}
theorem W.refl (x : V) : W x x 0 := ⟨0,Nat.le_refl _,.refl _⟩
theorem W.edge (e : Edge x y) : W x y 1 :=
  ⟨1,Nat.le_refl _,.step (.inl e) (.refl _)⟩
theorem W.symm (h : W x y n) : W y x n := by
  obtain ⟨d,p,u⟩ := h; exact ⟨d,p,walkLen_symm u⟩
theorem W.trans (h : W x y n) (k : W y z m) : W x z (n+m) := by
  obtain ⟨d,p,u⟩ := h; obtain ⟨f,q,v⟩ := k
  exact ⟨d+f,Nat.add_le_add p q,walkLen_trans u v⟩
theorem W.weaken (h : W x y n) (e : n ≤ m) : W x y m := by
  obtain ⟨d,p,u⟩ := h; exact ⟨d,Nat.le_trans p e,u⟩

theorem climb (i : I) (a b : L) (e : a.val ≤ b.val) :
    W (line i a) (line i b) (b.val-a.val) := by
  induction a using Fin.reverseInduction with
  | last =>
    have h : b = Fin.last 59 := by apply Fin.ext; simp [Fin.last] at *; omega
    subst b; simpa using W.refl (line i (Fin.last 59))
  | cast i' ih =>
    by_cases h : b = i'.castSucc
    · subst b; simpa using W.refl (line i i'.castSucc)
    have hs : i'.succ.val = i'.castSucc.val + 1 := rfl
    have hn : b.val ≠ i'.castSucc.val := fun u => h (Fin.ext u)
    have f : i'.succ.val ≤ b.val := by omega
    exact ((W.edge (.along i i'.castSucc i'.succ rfl)).trans (ih f)).weaken (by omega)

theorem shuttle (i j : I) : W (line i 24) (line j 24) 5 := by
  have h : W (hub i) (hub j) 1 := by
    by_cases e : i=j
    · subst j; exact (W.refl _).weaken (by decide)
    exact W.edge (.clique _ _ e)
  have leg (r : I) := (W.edge (.entry r)).trans (W.edge (.center r))
  exact ((leg i).trans h).trans (leg j).symm
theorem shared (i j : I) : W (line i 59) (line j 59) 2 := by
  obtain ⟨g,p,q,_⟩ := triples i j j
  exact (W.edge (.port _ g p)).trans (W.edge (.port _ g q)).symm
theorem gates (a b : J) : W (gate a) (gate b) 1 := by
  by_cases e : a=b
  · subst b; exact (W.refl _).weaken (by decide)
  exact W.edge (.links _ _ e)
theorem gate_port (g : J) (i : I) : W (gate g) (line i 59) 2 := by
  obtain ⟨j,p,_⟩ := triples i i i
  exact (gates g j).trans (W.edge (.port i j p)).symm
theorem mid_port (g : J) (i : I) : W (mid g) (line i 59) 3 :=
  (W.edge (.up g)).symm.trans (gate_port g i)
theorem dest_port (b : Bool) (i : I) : W (dest b) (line i 59) 3 := by
  obtain ⟨j,e,p⟩ := color_site b i
  subst b
  exact (((W.edge (.port i j p)).trans (W.edge (.up j))).trans (W.edge (.last j))).symm

theorem to_pivot (x : V) (i : I) : W x (line i 24) 38 := by
  have top := (climb i 24 59 (by decide)).symm
  cases x with
  | spur j => exact ((W.edge (.entry j)).symm.trans (shuttle j i)).weaken (by decide)
  | hub j => exact (((W.edge (.entry j)).trans (W.edge (.center j))).symm.trans
      (shuttle j i)).weaken (by decide)
  | gate g => exact ((gate_port g i).trans top).weaken (by decide)
  | mid g => exact (mid_port g i).trans top
  | dest b => exact (dest_port b i).trans top
  | line j l =>
    by_cases a : l.val ≤ 24
    · exact ((climb j l 24 a).trans (shuttle j i)).weaken (by change _ - _ + 5 ≤ 38; omega)
    by_cases b : l.val ≤ 57
    · exact ((climb j 24 l (by omega)).symm.trans (shuttle j i)).weaken (by omega)
    exact (((climb j l 59 (by omega)).trans (shared j i)).trans top).weaken (by omega)

theorem conn : Connected G := by
  intro x y
  obtain ⟨d,_,e⟩ := (to_pivot x 0).trans (to_pivot y 0).symm
  exact ⟨d,e⟩

def bucket : V → Option I
  | line i l => if l.val < 24 then some i else none
  | _ => none

theorem low_site (p : bucket x = some i) : W x (line i 24) 24 := by
  cases x <;> simp [bucket] at p
  case line j l =>
    obtain ⟨_,rfl⟩ := p
    exact (climb j l 24 (by omega)).weaken (by omega)

theorem near_line (p : bucket x = none) :
    ∃ (j : I) (l : L), 24 ≤ l.val ∧ W x (line j l) 3 := by
  cases x with
  | line j l =>
    simp [bucket] at p
    exact ⟨j,l,by omega,(W.refl _).weaken (by decide)⟩
  | spur j => exact ⟨j,24,by decide,(W.edge (.entry j)).symm.weaken (by decide)⟩
  | hub j => exact ⟨j,24,by decide,((W.edge (.entry j)).trans (W.edge (.center j))).symm.weaken (by decide)⟩
  | gate g => exact ⟨0,59,by decide,(gate_port g 0).weaken (by decide)⟩
  | mid g => exact ⟨0,59,by decide,mid_port g 0⟩
  | dest b => exact ⟨0,59,by decide,dest_port b 0⟩

theorem high_dist (p : bucket x = none) (q : bucket y = none) : W x y 46 := by
  obtain ⟨i,a,pa,r⟩ := near_line p
  obtain ⟨j,b,pb,s⟩ := near_line q
  have h : W (line i a) (line j b) 40 := by
    by_cases e : a.val + b.val ≤ 83
    · exact (((climb i 24 a pa).symm.trans (shuttle i j)).trans (climb j 24 b pb)).weaken (by omega)
    exact (((climb i a 59 (by omega)).trans (shared i j)).trans
      (climb j b 59 (by omega)).symm).weaken (by omega)
  exact (r.trans h).trans s.symm
end Five
