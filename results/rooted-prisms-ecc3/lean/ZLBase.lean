import PrismPrice
import TwoFarProducts
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
namespace Prepub.Zero
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v : V}

def ev (B : Board V) : Board V := fun x => if B x%2=1 then 0 else 1
abbrev P (G : Graph V) (B : Board V) := pairSum G B
abbrev M (G : Graph V) (B : Board V) := mass G (ev B)
def twice (A : Board V) : Board V := fun x => 2*A x

structure Quiet (L : Levels G r) (B : Board V) : Prop where
  con : Connected G
  conn : IsKConnected G 3
  lip : ∀ x y, G.adj x y → L.d x ≤ L.d y+1
  fail : IsOdd2PPFailure G r (piRooted G con r 1) B
  still : ∀ x y, 2≤B x → G.adj x y → B y%2=0

omit [DecidableEq V] in
theorem ev_count (G : Graph V) (B : Board V) : M G B + oddCount G B = G.order := by
  unfold M ev mass oddCount Graph.order
  rw [filter_len_eq_total_prop,← total_add]
  have l : total G.verts (fun _ => 1) = G.verts.length := by simp [total_const]
  refine Eq.trans (total_congr ?_) l
  intro i _; split <;> simp_all

theorem Quiet.many (h : Quiet L B) : M G B + 1 ≤ P G B := by
  have := (odd2PP_threshold_iff G _ _).mp h.fail.2
  have := piRooted_ge_order G h.con r
  have := ceilHalfMass_eq_pairSum_add_odd G B
  have := ev_count G B
  unfold P; omega

theorem Quiet.ban (h : Quiet L B) {A : Board V} (s : leBoard A B)
    (l : mass G A ≤ P G B+1) (w : Solves G A r) : False := by
  have := (odd2PP_threshold_iff G _ _).mp h.fail.2
  have := EccTwo.cheap_forbidden h.con h.fail.1 A s w
  have := ceilHalfMass_eq_pairSum_add_odd G B
  have := mass_eq_two_pairSum_add_odd G B
  unfold P at l; omega

theorem Quiet.root (h : Quiet L B) : B r=0 :=
  (thm_odd2pp_failure_structure_part3 _ h.con _ _ (Nat.le_refl _) _ h.fail).1

theorem Quiet.gate (h : Quiet L B) (a : G.adj u r) : B u≤1 :=
  (thm_odd2pp_failure_structure_part3 _ h.con _ _ (Nat.le_refl _) _ h.fail).2.2 _ a

theorem Quiet.outer (h : Quiet L B) (a : G.adj u v) (b : G.adj v r) : B u≤3 :=
  (thm_odd2pp_failure_structure_part4 _ h.con _ _ (Nat.le_refl _) _ h.fail).1 _ _ a b

omit [DecidableEq V] in
theorem gate_level (d : L.d x=1) : G.adj x r := by
  have w := L.walks x; rw [d] at w
  cases w with | step e a => cases a; exact e

omit [DecidableEq V] in
theorem exit (d : L.d x=2) : ∃ g, G.adj x g ∧ L.d g=1 ∧ G.adj g r := by
  obtain ⟨g,e,l⟩ := L.down x (by omega)
  exact ⟨g,e,by omega,gate_level (L:=L) (by omega)⟩

theorem Quiet.depth (h : Quiet L B) (q : 2≤B x) : 2≤L.d x := by
  by_cases d : L.d x=1
  · have := h.gate (gate_level d); omega
  by_cases l : L.d x=0
  · have t := L.walks x; rw [l] at t
    cases t; have := h.root; omega
  omega

omit [DecidableEq V] in
theorem double_m (G : Graph V) (A : Board V) : mass G (twice A)=2*mass G A :=
  total_scale_left _ _ _

theorem collect (A : Board V) (near : ∀ i, 0<A i → G.adj i u) :
    Delivers G (twice A) u (mass G A) := by
  induction n : mass G A using Nat.strongRecOn generalizing A with
  | ind k ih =>
    by_cases t : k=0
    · subst k; exact ⟨_,.refl _,by omega⟩
    obtain ⟨x,p⟩ := remove_one G A (by omega)
    have m := mass_decAt G p
    have a := ih _ (by omega) (decAt A x) (by
      intro i y; apply near; unfold decAt at y; split at y <;> subst_vars <;> omega) rfl
    have eq : addBoard (twice (decAt A x)) (single x (2*1))=twice A := by
      funext i; by_cases j : i=x <;> simp [addBoard,decAt,single,twice,j] <;> omega
    have b := meet a (parcel (near x p) 1)
    rw [eq,show mass G (decAt A x)+1=k by omega] at b; exact b

omit [DecidableEq V] in
theorem swap_sum (G : Graph V) (T : V → V → Nat) :
    mass G (fun i => mass G (T i)) = mass G (fun j => mass G (fun i => T i j)) := by
  have aux (xs : List V) :
      total xs (fun i => mass G (T i)) = mass G (fun j => total xs (fun i => T i j)) := by
    induction xs with
    | nil => simp [mass,total_const]
    | cons x xs ih => rw [total_cons,ih]; simp only [mass,total_cons,total_add]
  exact aux _

omit [DecidableEq V] in
theorem pos {A : Board V} (h : 0<mass G A) : ∃ x, 0<A x := by
  apply Classical.byContradiction; intro no
  have l : mass G A=0 := total_zero_of_all_zero
    (fun i _ => Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun p => no ⟨i,p⟩)))
  omega

omit [DecidableEq V] in
theorem at_site (G : Graph V) (A : Board V) (x : V) : A x≤mass G A :=
  le_total_of_mem (G.complete _)

theorem at_two (G : Graph V) (A : Board V) (n : x≠y) : A x+A y≤mass G A := by
  have l : leBoard (addBoard (single x (A x)) (single y (A y))) A := by
    intro i; by_cases a : i=x
    · subst i; simp [addBoard,single,n]
    by_cases b : i=y <;> simp [addBoard,single,a,b,Ne.symm n]
  have t := mass_mono G l; rw [mass_add,mass_single,mass_single] at t; exact t
end Prepub.Zero
