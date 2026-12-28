import TreeCertificate
open GraphPebbling.Core
namespace Prepub.Tree
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} (T : Rooting G r)
variable {t : Nat} {A : Board V}

def Plain (t : Nat) (A f : Board V) : Prop :=
  f r = 0 ∧ ∀ v, if v=r then A v + incoming T f v < t
    else A v + incoming T f v ≤ 2*f v+1

def pack (A B : Board V) (i : Bool) : Board2 V :=
  fun p => if p.2=i then A p.1 else B p.1

omit [DecidableEq V] in
@[simp] theorem pack_a (A B : Board V) (i : Bool) (x : V) :
    pack A B i (x,i) = A x := by simp [pack]
omit [DecidableEq V] in
@[simp] theorem pack_b (A B : Board V) (i : Bool) (x : V) :
    pack A B i (x,!i) = B x := by simp [pack]

/-- Plain certificates for ordinary trees use exactly the same edge quotas. -/
theorem plain_safe {f : Board V} (p : Plain T t A f) (i : Bool) :
    Safe T i t (pack A (fun _ => 0) i) f := by
  refine ⟨p.1,fun v => ?_⟩
  have h := p.2 v
  simp only [Slot,pack_a,pack_b]
  split at h <;> split <;> first | contradiction | omega

theorem plain_fails {f : Board V} (p : Plain T t A f) : ¬ Delivers G A r t := by
  rintro ⟨B,u,v⟩
  apply sealed_fails T (i:=false) ⟨f,plain_safe T p false⟩
  let lift := fun X : Board V => pack X (fun _ => 0) false
  refine ⟨lift B,?_,by simpa [lift] using v⟩
  change Reach (Strong G edge2) (lift A) (lift B)
  clear p v
  induction u with
  | refl => exact .refl _
  | @tail Y Z a b ih =>
    obtain ⟨x,y,e,l,h,j,k⟩ := b
    refine .tail ih ⟨_,_,across e false false,by simpa [lift] using l,
      by simpa [lift] using h,by simpa [lift] using j,?_⟩
    rintro ⟨z,bit⟩ c d
    cases bit
    · simpa [lift] using k z (by simpa using c) (by simpa using d)
    rfl

theorem plain_exists (h : ¬ Delivers G A r t) : ∃ f, Plain T t A f := by
  induction hn : mass G A using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases b : ∃ x, x ≠ r ∧ 2 ≤ A x
    · obtain ⟨x,nr,p⟩ := b
      let B : Board V := fun v =>
        if v=x then A v-2 else if v=T.up x then A v+1 else A v
      have e := up_ne T nr
      have l : B x+2=A x := by simp [B]; omega
      have u : B (T.up x)=A (T.up x)+1 := by simp [B,e]
      have m : ∀ v, v ≠ x → v ≠ T.up x → B v=A v := by
        intro v y z; simp [B,y,z]
      have a : Step G A B := ⟨_,_,T.edge _ nr,p,l,u,m⟩
      have := step_mass _ a
      obtain ⟨f,s⟩ := ih _ (show mass G B < n by omega) (A:=B)
        (by rintro ⟨_,d,q⟩; exact h ⟨_,reach_head a d,q⟩) rfl
      let g := addBoard f (single x 1)
      have k : g x=f x+1 := by simp [g,addBoard,single]
      have w : ∀ v, v ≠ x → g v=f v := by intro v i; simp [g,addBoard,single,i]
      have edit := incoming_edit T nr k w
      refine ⟨g,(w r (Ne.symm nr)).trans s.1,fun v => ?_⟩
      have q := s.2 v
      rw [edit v]
      by_cases vx : v=x
      · subst v; simp only [nr,Ne.symm e,↓reduceIte,k] at q ⊢; omega
      rw [w _ vx]
      by_cases y : v=T.up x
      · subst v; simp only [↓reduceIte]; split at q <;> split <;> first | contradiction | omega
      simpa [m _ vx y,y] using q
    refine ⟨fun _ => 0,rfl,fun v => ?_⟩
    rw [incoming_zero]; split
    · rename_i e; subst v
      exact Nat.lt_of_not_ge (fun a => h ⟨_,.refl _,by omega⟩)
    rename_i nr
    have : A v ≤ 1 := Nat.le_of_not_gt (fun q => b ⟨v,nr,q⟩)
    omega

theorem ordinary_iff : (¬ Delivers G A r t) ↔ ∃ f, Plain T t A f :=
  ⟨plain_exists T,fun ⟨_,s⟩ => plain_fails T s⟩

omit [DecidableEq V] in
theorem two_mass (G : Graph V) (C : Board2 V) (i : Bool) :
    mass (Strong G edge2) C = mass G (fun x => C (x,i) + C (x,!i)) := by
  change total (G.verts.flatMap (fun v => [false,true].map fun j => (v,j))) C = total G.verts _
  induction G.verts with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      total_cons] at ih ⊢
    rw [ih]
    cases i <;> simp <;> omega

omit [DecidableEq V] in
theorem pack_mass (G : Graph V) (A B : Board V) (i : Bool) :
    mass (Strong G edge2) (pack A B i) = mass G A + mass G B := by
  rw [two_mass _ _ i]; simp only [pack_a,pack_b]; exact mass_add G A B

end Prepub.Tree
