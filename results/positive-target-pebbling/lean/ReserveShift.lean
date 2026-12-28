import ReserveAtom
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {P R : Board V}

/-- Every output on an initially empty target uses at least two units of
    real mass. Equality makes the payment an intact pair. -/
theorem min_payment (off : C y = 0) (win : Solves G C y) :
    2 ≤ mass G C ∧ (mass G C = 2 → ∃ x, C = scale 2 (single x 1)) := by
  obtain ⟨x,g⟩ := pair_start off win
  obtain ⟨U,w,_,m⟩ := take_pile G g
  refine ⟨by omega,fun e => ⟨x,?_⟩⟩
  have z : mass G U = 0 := by omega
  rw [w]; funext i
  have q := total_eq_zero_iff.mp z i (G.complete i)
  simp only [addBoard,q,Nat.zero_add]; by_cases n : i=x <;> simp [single,scale,n]

theorem min_total (empty : ∀ i, 0 < E i → C i = 0)
    (win : CoversDist G C E) : 2 * mass G E ≤ mass G C := by
  induction n : mass G E using Nat.strongRecOn generalizing E C with
  | ind n ih =>
    by_cases z : mass G E = 0
    · omega
    obtain ⟨v,p⟩ := positive_site (G:=G) (B:=E) (by omega)
    obtain ⟨T,e,s,m⟩ := take_pile G (B:=E) (x:=v) (a:=1) p
    rw [e] at win
    obtain ⟨B,L,sub,b,l⟩ := (coversDist_split G _ _ _).mp win
    have a := ih _ (by omega) (C:=B) (E:=T) (by
      intro i j
      have := empty i (Nat.lt_of_lt_of_le j (s i))
      have := sub i; unfold addBoard at this; omega) b rfl
    have q := (min_payment (by have := empty v p; have := sub v; unfold addBoard at this; omega)
      (delivers_iff_coversDist_single.mpr l)).1
    have := mass_mono G sub; rw [mass_add] at this; omega

theorem drop_assigned (empty : ∀ i, 0 < E i → P i = 0)
    (win : CoversDist G (scale 2 P) E) (eq : mass G P = mass G E) (p : 0 < E z) :
    ∃ Q, leBoard Q P ∧ mass G Q = mass G (decAt E z) ∧
      CoversDist G (scale 2 Q) (decAt E z) := by
  have h := (coversDist_split G (scale 2 P) (decAt E z) (single z 1)).mp (by
    rw [restore p]; exact win)
  obtain ⟨B,L,sub,b,l⟩ := h
  have q := min_payment (by
    have v := sub z; simp [scale,addBoard,empty z p] at v; omega)
      (delivers_iff_coversDist_single.mpr l)
  have w := min_total (by
    intro i u
    have t : 0 < E i := by by_cases g:i=z <;> simp [decAt,g] at * <;> omega
    have := sub i; simp [scale,addBoard,empty i t] at this; omega) b
  have a := mass_mono G sub
  rw [mass_add,scale_mass] at a
  have := mass_decAt G (show 1 ≤ E z from p)
  obtain ⟨x,e⟩ := q.2 (by omega)
  rw [e] at sub
  have px : 1 ≤ P x := by
    have := sub x; simp [addBoard,scale,single] at this; omega
  refine ⟨decAt P x,by intro i; by_cases d:i=x <;> simp [decAt,d],
    by have := mass_decAt G px; omega,coversDist_mono G ?_ b⟩
  intro i; have := sub i
  by_cases d:i=x <;> simp [decAt,addBoard,scale,single,d] at * <;> omega

/-- A free choice of one real output together with the remaining stack.
    This output uses no reserved pairs. A diverted output spends the
    corresponding temporary mark. -/
theorem divert (off : P y = 0) (extra : Extra E A) (clear : A y = 0)
    (win : Delivers G (addBoard (addBoard C A) (scale 2 P)) y (t+1))
    (room : mass G P ≤ t) :
    ∃ U M z, leBoard U C ∧ leBoard M A ∧ (z=y ∨ 0 < M z) ∧ Solves G U z ∧
      Delivers G (addBoard (addBoard (minus C U) (minus A M)) (scale 2 P)) y t := by
  have w : Delivers G (addBoard (addBoard (addBoard C A) (fun _ => 0)) (scale 2 P)) y
      (t+1) := by
    rw [show addBoard (addBoard C A) (fun _ => 0) = addBoard C A by funext i; simp [addBoard]]
    exact win
  obtain ⟨L,sub,l,r⟩ := avoid_pairs off w (by have z : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp); omega)
  let U := realPart C L
  let M := minus L U
  have su : leBoard U C := real_sub _ _
  have sm : leBoard M A := by
    intro i; have := sub i; simp only [M,U,realPart,minus,addBoard] at *; omega
  have e : L = addBoard U M := by
    funext i; simp only [U,M,realPart,minus,addBoard]; omega
  have pay : ∃ z, (z=y ∨ 0 < M z) ∧ Solves G U z := by
    obtain ⟨B,j,g⟩ := l
    rw [e] at j
    have a : Extra M M := fun i => ⟨Nat.le_trans (sm i) (extra i).1, fun u => u⟩
    rcases first_hit a j with ⟨z,p,d⟩|⟨F,o,rfl⟩
    · exact ⟨z,.inr p,d⟩
    have n : M y = 0 := by have := sm y; omega
    exact ⟨y,.inl rfl,F,o,by simpa [addBoard,n] using g⟩
  obtain ⟨z,q,b⟩ := pay
  refine ⟨U,M,z,su,sm,q,b,delivers_mono G ?_ r⟩
  intro i; have := sub i; have := congrFun e i; have := su i; have := sm i
  simp only [minus,addBoard] at *; omega

end Prepub.Reserve
