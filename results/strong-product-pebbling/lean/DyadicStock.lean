import DyadicZero
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {C A : Board V} {y : V} {q t : Nat}
    {L S : List (Board V)}

theorem sum_sub (s : S.Sublist L) : leBoard (sumBoards S) (sumBoards L) := by
  obtain ⟨T,_,_,e⟩ := leftover s
  rw [← e]; exact fun x => Nat.le_add_right _ _

theorem packets [DecidableEq V] (win : Delivers G (addBoard C A) y (t+1)) :
    ∃ L, L.length = t+1 ∧ sumBoards L = C ∧
      ∀ S, S.Sublist L →
        Delivers G (addBoard (minus C (sumBoards S)) A) y (t+1-S.length) := by
  induction t generalizing C A with
  | zero =>
    refine ⟨[C],rfl,by funext x; simp,?_⟩
    intro S s
    cases s with
    | cons _ sub =>
      cases sub
      apply delivers_mono G _ win
      intro x; simp [minus,addBoard]
    | cons_cons _ sub =>
      cases sub; exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨B,R,s,l,r⟩ := (delivers_split G _ y 1 (t+1)).mp (by rw [Nat.add_comm]; exact win)
    let U := realPart C B
    let F := minus B U
    have su : leBoard U C := real_sub _ _
    have sf : leBoard F A := by
      intro x; have := s x; simp only [addBoard,F,U,realPart,minus] at *; omega
    have e : B = addBoard U F := by
      funext x; simp only [addBoard,F,U,realPart,minus]; omega
    have rem : leBoard R (addBoard (minus C U) (minus A F)) := by
      intro z; have := s z
      simp only [addBoard,U,realPart,F,minus] at *; omega
    obtain ⟨L,len,eq,play⟩ := ih (delivers_mono G rem r)
    refine ⟨U::L,by simp [len],?_,?_⟩
    · funext x; have := su x
      simp only [sumBoards_cons,eq,minus]; omega
    intro S h
    cases h with
    | cons _ sub =>
      have a := sub.length_le
      rw [len] at a
      rw [show t+1+1-S.length=1+(t+1-S.length) by omega]
      apply (delivers_split G _ y _ _).mpr
      refine ⟨_,_,?_,l,play S sub⟩
      intro x
      have h := sum_sub sub x
      rw [eq] at h
      have := sf x; have := su x
      rw [e]; simp only [addBoard,minus] at *
      omega
    | @cons_cons W _ _ sub =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      apply delivers_mono G _ (play W sub)
      intro x; simp only [addBoard,minus,sumBoards_cons]; omega

/-- No nonempty selection contains enough complete q-groups for itself. -/
def Rigid (G : Graph V) (q : Nat) (L : List (Board V)) : Prop :=
  ∀ S, S.Sublist L → 0 < S.length →
    ∀ B, mass G B = S.length → ¬ leBoard (scale q B) (sumBoards S)

theorem rigid_packets [DecidableEq V] (win : Delivers G (addBoard C A) y (t+1))
    (hard : ¬ Peel G q C A y (t+1)) : ∃ L, L.length = t+1 ∧ sumBoards L = C ∧ Rigid G q L := by
  obtain ⟨L,len,eq,r⟩ := packets win
  refine ⟨L,len,eq,?_⟩
  intro S sub pos B mb s
  have b := sub.length_le
  rw [len] at b
  have a := sum_sub sub
  rw [eq] at a
  apply hard
  refine ⟨_,B,pos,b,mb,leBoard_trans s a,delivers_mono G ?_ (r S sub)⟩
  intro x; have := s x; simp only [addBoard,minus]; omega

theorem rigid_short (hq : 0 < q) (r : Rigid G q L) :
    mass G (sumBoards L) ≤ L.length*q + G.order*(q-1) := by
  cases L with
  | nil =>
    have z : mass G (sumBoards []) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    rw [z]; exact Nat.zero_le _
  | cons B l =>
    apply Nat.le_of_not_gt
    intro b
    obtain ⟨U,m,s⟩ := sub_chunks G _ hq _ (Nat.le_of_lt b)
    exact r _ (.refl _) (by simp) U m s

theorem rigid_loss (_hq : 0 < q) (r : Rigid G q L) (s : S.Sublist L) (pos : 0 < S.length)
    (z : ∀ x, sumBoards S x % q = 0) :
    mass G (sumBoards S) + q ≤ S.length*q := by
  let U := fun x => sumBoards S x / q
  have e : scale q U = sumBoards S := by
    funext x
    have := Nat.div_add_mod (sumBoards S x) q
    rw [z,Nat.add_zero] at this
    exact this
  have lt : mass G U < S.length := by
    apply Nat.lt_of_not_ge
    intro b
    classical
    obtain ⟨B,a,m⟩ := trim_board G U _ b
    apply r _ s pos B m
    rw [← e]
    exact fun x => Nat.mul_le_mul_left _ (a x)
  rw [← e,scale_mass,Nat.mul_comm q,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ lt

end Prepub.Demand
