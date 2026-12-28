import PentRow
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.TwoFar
namespace Prepub.Cycle
set_option maxHeartbeats 1600000
variable {A B C D E : R}

def mat (A B C D E : R) : M := fun z => vec A B C D E z.1 z.2
def Bad (A B C D E : R) := ¬ Solves box (mat A B C D E) (0,0)
theorem reconstruct (X : M) : mat (rowFibre X 0) (rowFibre X 1)
    (rowFibre X 2) (rowFibre X 3) (rowFibre X 4) = X := by
  funext ⟨i,j⟩; rcases five i with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem amount (X : M) : mass box X = m (rowFibre X 0)+m (rowFibre X 1)+m (rowFibre X 2)
    +m (rowFibre X 3)+m (rowFibre X 4) := by
  rw [mass_cart_eq_sum_rows]; exact total5 (fun i => m (rowFibre X i))

def rev : I → I := vec 0 4 3 2 1
theorem rev_rev (i : I) : rev (rev i)=i := by
  rcases five i with rfl|rfl|rfl|rfl|rfl <;> rfl
theorem rev_adj : ∀ {i j : I}, pent.adj i j → pent.adj (rev i) (rev j) := by
  unfold pent; dsimp only; unfold arc; decide
def flip (x : I × I) := (rev x.1,x.2)
theorem flip_adj {u v} : box.adj u v → box.adj (flip u) (flip v) := by
  rintro (⟨h,e⟩|⟨h,e⟩)
  · exact .inl ⟨congrArg rev h,e⟩
  exact .inr ⟨h,rev_adj e⟩
def reflectBox : GraphIso box box :=
  ⟨flip,flip,fun _ => by simp [flip,rev_rev],fun _ => by simp [flip,rev_rev],flip_adj,flip_adj⟩

theorem Bad.flip (h : Bad A B C D E) : Bad A E D C B := by
  intro l
  have t := reflectBox.map_delivers l
  have eq : reflectBox.mapBoard (mat A E D C B) = mat A B C D E := by
    funext ⟨i,j⟩; rcases five i with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq] at t
  exact h t

def line (i : I) (B : R) : M := fun z => if z.1=i then B z.2 else 0
theorem line_win (i : I) (B : R) :
    CoversDist box (line i B) (single (i,0) (val B)) := by
  apply delivers_iff_coversDist_single.mp
  apply delivers_lift_fibre_right
  simpa [line] using gives B

theorem Bad.column (h : Bad A B C D E) :
    ¬ Solves pent (vec (val A) (val B) (val C) (val D) (val E)) 0 := by
  intro win
  have t := coversDist_add box (line_win 0 A) (coversDist_add box (line_win 1 B)
    (coversDist_add box (line_win 2 C) (coversDist_add box (line_win 3 D) (line_win 4 E))))
  have q : addBoard (line 0 A) (addBoard (line 1 B) (addBoard (line 2 C)
      (addBoard (line 3 D) (line 4 E)))) = mat A B C D E := by
    funext ⟨i,j⟩; rcases five i with rfl|rfl|rfl|rfl|rfl <;> simp [addBoard,line,mat,vec]
  rw [q] at t
  obtain ⟨Y,w,l⟩ := t
  let S := cartSwapIso pent pent
  have low : leBoard (vec (val A) (val B) (val C) (val D) (val E))
      (fun i => S.mapBoard Y (0,i)) := by
    intro i
    have j := l (i,0)
    change _ ≤ Y (i,0)
    rcases five i with rfl|rfl|rfl|rfl|rfl <;> simpa [addBoard,single,vec] using j
  have d := S.map_delivers (delivers_lift_fibre_right pent pent 0 0 1 (S.mapBoard Y)
    (delivers_mono pent low win))
  change Solves box Y (0,0) at d
  obtain ⟨Z,u,z⟩ := d
  exact h ⟨_,reach_trans w u,z⟩

theorem Bad.cap (h : Bad A B C D E) :
    val A=0 ∧ val A+val B+val C+val D+val E ≤4 ∧
    2*val B+val C+val D/2≤3 ∧ 2*val E+val D+val C/2≤3 := by
  have v := safe pent_pair h.column
  have u := v.2 1 edge10
  have l := v.2 4 edge40
  have w := piRooted_gt_of_fail pent pent_con 0 1 h.column
  rw [pent_price] at w
  change m (vec (val A) (val B) (val C) (val D) (val E))<5 at w
  rw [total5] at w
  simp [TwoFar.cap,edge,thru,pent,arc,vec] at u l w
  exact ⟨v.1,by omega,by omega,by omega⟩

def rest (B T : R) : R := fun i => B i-2*T i
def Ready (B T : R) := ∀ i, 2*T i ≤ B i
theorem ready (B : R) : Ready B (half B) := fun i => by unfold half halfBoard; omega
theorem rest_m (B T : R) (l : Ready B T) : m (rest B T)+2*m T=m B :=
  mass_sub_two_mul pent _ _ l

theorem transport {i j : I} {X Y : M} (e : pent.adj i j) (T : R)
    (t : Ready (rowFibre X i) T)
    (p : rowFibre Y i = rest (rowFibre X i) T)
    (q : rowFibre Y j = plus (rowFibre X j) T)
    (l : ∀ v, v≠i → v≠j → rowFibre Y v=rowFibre X v) :
    (¬ Solves box X (0,0)) → ¬ Solves box Y (0,0) := by
  obtain ⟨Z,w,a,b,c⟩ := reach_push_fibre_sub pent pent e X T t
  have eq : Z=Y := by
    funext ⟨v,u⟩
    by_cases s : v=i
    · subst v; exact (a u).trans (congrFun p u).symm
    by_cases d : v=j
    · subst v; exact (b u).trans (congrFun q u).symm
    exact (c v u s d).trans (congrFun (l v s d) u).symm
  subst Z
  rintro h ⟨K,k,z⟩; exact h ⟨_,reach_trans w k,z⟩

theorem Bad.step10 (h : Bad A B C D E) {T : R} (t : Ready B T) :
    Bad (plus A T) (rest B T) C D E := by
  unfold Bad at *
  refine transport (X:=mat A B C D E) (Y:=mat (plus A T) (rest B T) C D E) edge10 T t rfl rfl ?_ h
  intro v u w
  rcases five v with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | exact (u rfl).elim | exact (w rfl).elim

theorem Bad.step21 (h : Bad A B C D E) {T : R} (t : Ready C T) :
    Bad A (plus B T) (rest C T) D E := by
  unfold Bad at *
  refine transport (X:=mat A B C D E) (Y:=mat A (plus B T) (rest C T) D E) edge21 T t rfl rfl ?_ h
  intro v u w
  rcases five v with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | exact (u rfl).elim | exact (w rfl).elim

theorem Bad.step23 (h : Bad A B C D E) {T : R} (t : Ready C T) :
    Bad A B (rest C T) (plus D T) E := by
  unfold Bad at *
  refine transport (X:=mat A B C D E) (Y:=mat A B (rest C T) (plus D T) E) edge23 T t rfl rfl ?_ h
  intro v u w
  rcases five v with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | exact (u rfl).elim | exact (w rfl).elim

theorem Bad.step12 (h : Bad A B C D E) {T : R} (t : Ready B T) :
    Bad A (rest B T) (plus C T) D E := by
  unfold Bad at *
  refine transport (X:=mat A B C D E) (Y:=mat A (rest B T) (plus C T) D E) (pent.symm edge21) T t rfl rfl ?_ h
  intro v u w
  rcases five v with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | exact (u rfl).elim | exact (w rfl).elim
end Prepub.Cycle
