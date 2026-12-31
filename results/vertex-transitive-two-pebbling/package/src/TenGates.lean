import TenHoles
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

/-- A gate that is the only way from some middle site to the root. -/
def Thin (G : Graph V) (r b : V) : Prop :=
  G.adj b r ∧ ∃ y, Mid G r y ∧ G.adj y b ∧ ∀ w, G.adj y w → G.adj w r → w = b

open Classical in
noncomputable def bill (Q : V → Prop) (F : TokenFrame G r) (B : Board V) (y b : V) : Nat :=
  if F.Big B y ∧ G.adj y b ∧ G.adj b r then 1 + (if Q b then 1 else 0) else 0

def Routes (G : Graph V) (r : V) (Q : V → Prop) (x y : V) : Prop :=
  G.adj x y ∧ Mid G r y ∧ ∀ b, G.adj y b → G.adj b r →
    (∀ w, G.adj y w → G.adj w r → w = b) → Q b

def Cover (G : Graph V) (r : V) (Q : V → Prop) : Prop :=
  ∀ x, Outer G r x → ∃ y, Routes G r Q x y

theorem row (Q : V → Prop) (F : TokenFrame G r)
    (ok : ∀ x, Outer G r x → Routes G r Q x (F.a x))
    (co : Costly G r B) {y : V} (big : F.Big B y) :
    B y / 2 + F.got B y + (if 0 < B y then 1 else 0) ≤ 1 + mass G (bill Q F B y) := by
  classical
  obtain ⟨b,e,n⟩ := big.1.2.2
  have cap := F.rest_le co big.1
  rw [F.rest_mid B big.1] at cap
  suffices bound : 2 ≤ mass G (bill Q F B y) ∨ (1 ≤ mass G (bill Q F B y) ∧ F.got B y = 0) by
    rcases bound with t | ⟨t,u⟩ <;> split <;> omega
  by_cases h : ∀ w, G.adj y w → G.adj w r → w = b
  · by_cases t : Q b
    · left
      rw [← mass_single G b 2]
      apply mass_mono
      intro v
      by_cases a : v=b
      · subst v
        simp [bill,single,big,e,n,t]
      simp [single,a]
    right
    refine ⟨?_,?_⟩
    · rw [← mass_single G b 1]
      apply mass_mono
      intro v
      by_cases a : v=b
      · subst v
        simp [bill,single,big,e,n,t]
      simp [single,a]
    apply total_zero_of_all_zero
    intro x _
    have off : ¬ (Outer G r x ∧ F.a x = y) := by
      intro z
      have a := ok x z.1
      rw [z.2] at a
      exact t (a.2.2 b e n h)
    exact ite_eq_right off
  · obtain ⟨w,hw⟩ := Classical.not_forall.mp h
    have j : G.adj y w := Classical.byContradiction (fun u => hw fun a => (u a).elim)
    have k : G.adj w r := Classical.byContradiction (fun u => hw fun _ a => (u a).elim)
    have ne : w ≠ b := fun a => hw (fun _ _ => a)
    have l : leBoard (addBoard (single b 1) (single w 1)) (bill Q F B y) := by
      intro v
      by_cases a : v=b
      · subst v
        simp [addBoard,single,Ne.symm ne,bill,big,e,n]
      by_cases i : v=w
      · subst v
        simp [addBoard,single,ne,bill,big,j,k]
      simp [addBoard,single,a,i]
    have m := mass_mono G l
    rw [mass_add,mass_single,mass_single] at m
    exact .inl m

open Classical in
theorem column (Q : V → Prop) (F : TokenFrame G r) (co : Costly G r B) (b : V) :
    mass G (fun y => bill Q F B y b) ≤
      if G.adj b r ∧ B b = 0 then 1 + (if Q b then 1 else 0) else 0 := by
  by_cases h : ∃ y, F.Big B y ∧ G.adj y b ∧ G.adj b r
  · obtain ⟨y,a,e,n⟩ := h
    rw [ite_eq_left ⟨n,F.big_nbr co a e n⟩,← mass_single G y (1 + (if Q b then 1 else 0))]
    apply mass_mono
    intro v
    by_cases t : F.Big B v ∧ G.adj v b ∧ G.adj b r
    · have eq := F.big_private co t.1 a t.2.1 e n
      simp only [bill,ite_eq_left t,single,ite_eq_left eq,Nat.le_refl]
    simp [bill,t]
  · have z : (fun y => bill Q F B y b) = single r 0 := by
      funext y
      have t : ¬ (F.Big B y ∧ G.adj y b ∧ G.adj b r) := fun u => h ⟨y,u⟩
      simp [bill,t,single]
    rw [z,mass_single]
    omega

open Classical in
theorem gate_account (d : Within G r) (Q : V → Prop) (cover : Cover G r Q) (co : Costly G r B) :
    pairSum G B + supportSize G B + 1 ≤ G.order + sites G Q := by
  obtain ⟨base⟩ := exists_frame d
  let a := fun x => if h : Outer G r x then Classical.choose (cover x h) else x
  have ok : ∀ x, Outer G r x → Routes G r Q x (a x) := by
    intro x hx
    simp only [a,dite_eq_left hx]
    exact Classical.choose_spec (cover x hx)
  let F : TokenFrame G r := ⟨a,base.z,fun x h => ⟨(ok x h).1,(ok x h).2.1⟩,base.mid⟩
  let out := fun x => if Outer G r x then B x / 2 else 0
  let loc := fun x => if Outer G r x then 0 else B x / 2
  let occ := fun x => if 0 < B x then 1 else 0
  let extra := fun x => if Q x then 1 else 0
  let pay := fun x => if G.adj x r ∧ B x = 0 then 1 + extra x else 0
  have got : mass G (F.got B) = mass G out :=
    Seven.push (G := G) G.verts F.a (Outer G r) (fun x => B x / 2)
  have eq : pairSum G B = mass G loc + mass G (F.got B) := by
    rw [got,← mass_add]
    apply total_congr
    intro v _
    unfold addBoard loc out
    split <;> omega
  have cols : mass G (fun v => mass G (bill Q F B v)) ≤ mass G pay := by
    unfold mass
    rw [Seven.total_swap]
    apply total_le_total
    intro v _
    exact column Q F co v
  have claim : mass G loc + mass G (F.got B) + mass G occ + mass G (single r 1) + mass G pay ≤
      mass G (fun _ => 1) + mass G extra + mass G (fun v => mass G (bill Q F B v)) := by
    simp only [← mass_add]
    apply mass_mono
    intro v
    simp only [addBoard,loc,occ,pay,single]
    have off : ¬ Mid G r v → F.got B v = 0 := by
      intro h
      apply total_zero_of_all_zero
      intro x _
      have z : ¬ (Outer G r x ∧ F.a x = v) := fun t => h (t.2 ▸ (F.outer x t.1).2)
      exact ite_eq_right z
    by_cases o : Outer G r v
    · have m : ¬ Mid G r v := fun u => o.2.2 u.2.2
      rw [ite_eq_left o,off m,ite_eq_right o.1,ite_eq_right (fun h : G.adj v r ∧ B v = 0 => o.2.1 h.1)]
      split <;> omega
    rw [ite_eq_right o]
    by_cases m : Mid G r v
    · rw [ite_eq_right m.1,ite_eq_right (fun h : G.adj v r ∧ B v = 0 => m.2.1 h.1)]
      have l := F.rest_le co m
      rw [F.rest_mid B m] at l
      by_cases t : 2 ≤ B v + F.got B v
      · have j := row Q F ok co (B:=B) (y:=v) ⟨m,by rw [F.rest_mid B m]; exact t⟩
        omega
      split <;> omega
    rw [off m]
    by_cases e : v = r
    · subst v
      simp [costly_root co,G.irrefl] <;> omega
    have n := near_of e o m
    have l := TokenFrame.near_le co n
    rw [ite_eq_right e]
    simp only [n,true_and]
    split <;> split <;> omega
  rw [mass_single,show mass G (fun _ => 1) = G.order from Seven.total_one] at claim
  have occEq : supportSize G B = mass G occ := support_count G B
  have exEq : sites G Q = mass G extra := rfl
  omega
end TenNext
#check TenNext.gate_account
#print axioms TenNext.gate_account
