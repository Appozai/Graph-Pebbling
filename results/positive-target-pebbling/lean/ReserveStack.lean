import ReserveRange
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

theorem ranges (thin : ∀ i, A i ≤ 1) (apart : ∀ i, 0 < A i → C i = 0)
    (off : C y = 0) (clear : A y = 0)
    (near : ∀ i, F i = false → Near G i y)
    (win : Delivers G (addBoard C A) y t) : Interval G C A F y t := by
  induction t generalizing C A with
  | zero =>
    refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,by omega,by omega,?_⟩
    intro k _ h
    have : k = 0 := by omega
    subst k
    refine ⟨C,fun _ => 0,?_,⟨_,.refl _,Nat.zero_le _⟩,?_,?_⟩
    · intro i; simp [scale,addBoard]
    · simp [mass,total_const]
    exact fun _ j => False.elim (Nat.lt_irrefl _ j)
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G _ y 1 t).mp (by rw [Nat.add_comm]; exact win)
    let U := realPart C L
    let B := minus L U
    have su : leBoard U C := real_sub _ _
    have sb : leBoard B A := by
      intro i; have := s i; simp only [addBoard,B,U,realPart,minus] at *; omega
    have e : L = addBoard U B := by
      funext i; simp only [U,B,realPart,minus,addBoard]; omega
    have rem : leBoard R (addBoard (minus C U) (minus A B)) := by
      intro i; have := s i; have := su i; have := sb i
      have := congrFun e i; simp only [minus,addBoard] at *; omega
    have prev := ih (C:=minus C U) (A:=minus A B)
      (fun i => Nat.le_trans (Nat.sub_le ..) (thin i)) (by
        intro i j; have := apart i (Nat.lt_of_lt_of_le j (Nat.sub_le ..))
        simp [minus,this]) (by simp [minus,off]) (by simp [minus,clear])
      (delivers_mono G rem r)
    have ly : L y = 0 := by have := s y; simp [addBoard,off,clear] at this; omega
    obtain ⟨x,hx⟩ := pair_start ly l
    have px : 2 ≤ U x := by
      have := thin x; have := s x
      have ax : A x = 0 := by
        apply Nat.eq_zero_of_not_pos; intro a
        have := apart x a; unfold addBoard at *; omega
      simp only [U,realPart,addBoard] at *; omega
    apply extend su sb prev px (near x)
    intro z
    have eq : L = U := by
      rw [e]; funext i
      have := total_eq_zero_iff.mp z i (G.complete i)
      simp [addBoard,this]
    rw [←eq]; exact l

/-- A stacked guarantee gives a simultaneous reserve of intact pairs.
    Marks may only occur on otherwise empty vertices. -/
theorem hold_of_stack (thin : ∀ i, A i ≤ 1) (apart : ∀ i, 0 < A i → C i = 0)
    (off : C y = 0) (clear : A y = 0)
    (near : ∀ i, F i = false → Near G i y)
    (win : Delivers G (addBoard C A) y t)
    (few : part G (other F) (pairs C) ≤ k) (room : k + mass G A ≤ t) :
    Hold G C F y t k := by
  obtain ⟨l,u,f,g,_,_,q⟩ := ranges thin apart off clear near win
  exact q _ (by omega) (by omega)

theorem site_room (G : Graph V) (D : Board V) (y : V) :
    D y + supportSize G D ≤ mass G D + 1 := by
  have sub : leBoard (addBoard (single y (D y)) (marks D)) (addBoard D (single y 1)) := by
    intro i; by_cases e : i=y
    · subst i; simp [addBoard,single,marks]; split <;> omega
    simp [single,e,addBoard,marks]; split <;> omega
  have := mass_mono G sub
  rw [mass_add,mass_add,mass_single,mass_single,marks_count] at this
  exact this

theorem hold_site (h : Connected G) (hy : 0 < D y)
    (empty : ∀ i, 0 < D i → C i = 0)
    (budget : piRooted G h y (mass G D) + 1 ≤ mass G C + supportSize G D)
    (near : ∀ i, F i = false → Near G i y)
    (few : part G (other F) (pairs C) ≤ D y) :
    Hold G C F y (mass G D) (D y) := by
  let A := decAt (marks D) y
  have a : Extra D A := by
    intro i
    by_cases e : i=y
    · simp [A,decAt,e,marks,hy]
    simp [A,decAt,e,marks]; split <;> omega
  have z : A y = 0 := by simp [A,decAt,marks,hy]
  have m := mass_decAt G (B:=marks D) (v:=y) (by simp [marks,hy])
  rw [marks_count] at m
  have win := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by
    rw [mass_add]; unfold A; omega)
  exact hold_of_stack (fun i => (a i).1) (fun i j => empty i ((a i).2 j))
    (empty y hy) z near win few (by have := site_room G D y; unfold A; omega)

/-- No restriction on the locations of the pairs or on graph distances. -/
theorem preserve_pairs (h : Connected G) (hy : 0 < D y)
    (empty : ∀ i, 0 < D i → C i = 0)
    (budget : piRooted G h y (mass G D) + 1 ≤ mass G C + supportSize G D) :
    Hold G C (fun _ => true) y (mass G D) (D y) := by
  apply hold_site h hy empty budget (by simp)
  simp [part,other,mass,total_const]

end Prepub.Reserve
