import BlockSend
open GraphPebbling.Core GraphPebbling.PaperD BlockCost
namespace Blocks
set_option maxHeartbeats 1600000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

theorem unchanged {i j : Fin m} (ne : j ≠ i) (t : Fin 3) (C E : Board (V s m l))
    (same : ∀ v, v ≠ tri i t → v ≠ .vx → E v = C v) :
    (row E j).improved = (row C j).improved := by
  have a (k) : E (tri j k) = C (tri j k) := same _ (by simp [tri,ne]) (by simp [tri])
  have b (k) : E (.mid k) = C (.mid k) := same _ (by simp [tri]) (by simp)
  have c (k) : E (.bot1 k) = C (.bot1 k) := same _ (by simp [tri]) (by simp)
  have o : (row E j).o=(row C j).o := by rw [odd_tri,odd_tri,a,a,a]
  have z : (row E j).t=(row C j).t := by rw [ceil_tri,ceil_tri,a,a,a]
  unfold Row.improved
  rw [o,z]
  have gp (k : Fin l) : grpPairs E (right m k) = grpPairs C (right m k) := by
    unfold grpPairs groupVerts
    rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    simp [c]
  have go (k : Fin l) : grpOdds E (right m k) = grpOdds C (right m k) := by
    unfold grpOdds groupVerts
    rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    simp [c]
  simp only [row,bit,topHalf,sing,b,gp,go]

theorem repair (A B : Board (V s m l)) (i : Fin m) (hi : i.val < l)
    (odd : B .vx % 2 = 1)
    (stock : 2 ≤ B (tri i 0)/2 + B (tri i 1)/2 + B (tri i 2)/2) :
    (row (R A B) i).improved = 1 ∨
      ∃ C, ZeroLossStep (G s m l) B C ∧ (row (R A C) i).improved = 1 ∧
        ∀ j, j ≠ i → (row (R A C) j).improved = (row (R A B) j).improved := by
  by_cases win : (row (R A B) i).improved = 1
  · exact .inl win
  right
  let x := row (R A B) i
  have pp : x.paired = true := by simp [x,row,hi]
  have h := gamma x.hw x.hv x.ho x.hb x.ht x.hu
  have bad : bill x.w x.t x.o x.v x.u x.b = 8 := by
    change x.improved ≠ 1 at win
    unfold Row.improved at win
    simp only [pp, true_and] at win
    split at win <;> omega
  have mass : 2+x.o ≤ 2*x.t := by
    unfold x; rw [odd_tri,ceil_tri]
    unfold R addBoard halfFloor; omega
  have three : (row (R A B) i).o = 3 := h.2.2 bad mass
  rw [odd_tri] at three
  have ex : ∃ t, 2 ≤ B (tri i t) := by
    by_cases p : 2 ≤ B (tri i 0)
    · exact ⟨0,p⟩
    by_cases q : 2 ≤ B (tri i 1)
    · exact ⟨1,q⟩
    exact ⟨2,by omega⟩
  obtain ⟨t,p⟩ := ex
  let C := fun v => if v=tri i t then B v-2 else if v=.vx then B v+1 else B v
  have same (v) (a : v ≠ tri i t) (b : v ≠ .vx) : R A C v = R A B v := by
    simp [C,R,addBoard,halfFloor,a,b]
  have step : ZeroLossStep (G s m l) B C :=
    ⟨tri i t,.vx,by rfl,p,odd,by simp [C]; omega,by simp [C,tri],by intro v a b; simp [C,a,b]⟩
  refine ⟨C,step,?_,fun j ne => unchanged ne t _ _ same⟩
  have eq : R A C (tri i t) + 1 = R A B (tri i t) := by
    simp [R,C,halfFloor,addBoard]; omega
  have parity : (row (R A C) i).o = 2 := by
    rw [odd_tri]
    have a (j : Fin 3) (ne : j ≠ t) : R A C (tri i j) = R A B (tri i j) :=
      same _ (by simp [tri,ne]) (by simp [tri])
    have e : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases e with rfl | rfl | rfl
    · rw [a 1 (by decide),a 2 (by decide)]; omega
    · rw [a 0 (by decide),a 2 (by decide)]; omega
    · rw [a 0 (by decide),a 1 (by decide)]; omega
  exact score_down _ _ hi (Nat.le_of_eq parity) (Nat.le_trans (Nat.le_of_eq parity.symm) (row _ _).ht)

theorem improve (A B : Board (V s m l)) (d : Nat) (hd : 1 ≤ d)
    (good : d ≤ total (rows B) Row.bonus) (pairs : 2*d+1 ≤ botPool B)
    (apex : total (rows B) Row.bonus = d → B .vx%2 = 1) :
    ∃ n ≤ 2*d, ∃ C, ZeroLossReachN (G s m l) n B C ∧ d ≤ total (rows (R A C)) Row.improved := by
  unfold rows at *
  rw [sum_map] at good apex
  obtain ⟨ys,ny,eq,valid⟩ := select (xs:=ids m) (List.nodup_finRange _)
    (fun i => (row B i).bonus) (fun i => Nat.le_trans (row B i).caps.1 (row B i).caps.2.1)
  have P : 2*d+1 ≤ (pool B).length := by rw [pool_size]; exact pairs
  have ordinary (xs : List (Fin m)) (nd : xs.Nodup) (len : xs.length=d)
      (sub : ∀ i ∈ xs, i ∈ ys) (room : ∀ i ∈ xs, Room B i) :
      ∃ n ≤ 2*d, ∃ C, ZeroLossReachN (G s m l) n B C ∧ d ≤ total (rows (R A C)) Row.improved := by
    obtain ⟨C,play,ok,_⟩ := send A B xs nd (fun i hi => valid i (sub i hi)) room (by omega)
    refine ⟨_,by omega,C,play,?_⟩
    unfold rows; rw [sum_map,←len]
    exact length_le xs nd _ ok
  by_cases trouble : ∃ i ∈ ys, ¬ Room B i
  case neg =>
    exact ordinary (ys.take d) (take_nd ny _) (by simp; omega)
      (fun _ h => List.mem_of_mem_take h) (fun i h => Classical.byContradiction fun z =>
        trouble ⟨i,List.mem_of_mem_take h,z⟩)
  obtain ⟨i,hi,heavy⟩ := trouble
  let xs := ys.erase i
  have nd : xs.Nodup := ny.erase i
  have len : xs.length=ys.length-1 := List.length_erase_of_mem hi
  have sub (j) (h : j ∈ xs) := List.mem_of_mem_erase h
  have diff (j) (h : j ∈ xs) : j ≠ i := fun e => ny.not_mem_erase (e ▸ h)
  have room (j) (h : j ∈ xs) : Room B j := by
    apply Classical.byContradiction
    intro z
    unfold Room at heavy z
    have he := heavy_unique ((pool B).map color) (by rw [List.length_map]; omega)
      (x:=some j) (y:=some i)
      (by rw [List.length_map]; simpa only [List.count_eq_countP,compare] using Nat.lt_of_not_ge z)
      (by rw [List.length_map]; simpa only [List.count_eq_countP,compare] using Nat.lt_of_not_ge heavy)
    exact diff j h (Option.some.inj he)
  by_cases more : d < ys.length
  · exact ordinary (xs.take d) (take_nd nd _) (by simp; omega)
      (fun j h => sub j (List.mem_of_mem_take h)) (fun j h => room j (List.mem_of_mem_take h))
  obtain ⟨C,path,better,ax,res⟩ := send A B xs nd (fun j h => valid j (sub j h)) room (by omega)
  have rem := res i
  unfold Room at heavy
  have p := repair A C i (eligible B i (valid i hi)).1 (ax.trans (apex (by omega))) (by omega)
  have n : (i::xs).Nodup := List.nodup_cons.mpr ⟨ny.not_mem_erase,nd⟩
  have L : d = (i::xs).length := by clear p; simp only [List.length_cons]; omega
  rcases p with a|⟨E,step,b,c⟩
  · refine ⟨_,by omega,C,path,?_⟩
    rw [sum_map,L]
    apply length_le _ n
    intro j hj
    rcases List.mem_cons.mp hj with rfl|g
    · exact a
    exact better _ g
  refine ⟨2*xs.length+1,by omega,E,.succ path step,?_⟩
  rw [sum_map,L]
  apply length_le _ n
  intro j hj
  rcases List.mem_cons.mp hj with rfl|g
  · exact b
  rw [c j (diff j g)]; exact better _ g
end Blocks
