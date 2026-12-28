import AttachReq
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Attach
set_option maxHeartbeats 1600000
variable {D l t : Nat} {s : Fin (D-3) → Nat}
abbrev Y {D : Nat} (s : Fin (D-3) → Nat) (l t : Nat) := X s l ⊕ Fin t
variable {J : Graph (Y s l t)}
structure Ext (J : Graph (Y s l t)) : Prop where
  edges : ∀ {x y}, (H s l).adj x y → J.adj (.inl x) (.inl y)
  touch : ∀ w, J.adj (.inr w) (.inl .v0) ∨
    ∀ j a, j.val = 0 → J.adj (.inr w) (.inl (.up j a))

abbrev main (B : Board (Y s l t)) : Board (X s l) := fun x => B (.inl x)
abbrev side (B : Board (Y s l t)) : Board (Fin t) := fun w => B (.inr w)
def blend (B : Board (X s l)) (W : Board (Fin t)) : Board (Y s l t) := Sum.elim B W
abbrev pairs (B : Board (Y s l t)) := total (ids t) (fun w => side B w/2)
theorem blend_id (B : Board (Y s l t)) : blend (main B) (side B) = B := by
  funext x; cases x <;> rfl

theorem sum_nd (s : Fin (D-3) → Nat) (l t : Nat) :
    (((H s l).verts.map Sum.inl ++ (ids t).map Sum.inr) : List (Y s l t)).Nodup := by
  rw [List.nodup_append]
  refine ⟨map_nd (H s l).nodup (by simp),map_nd (List.nodup_finRange t) (by simp),?_⟩
  intro x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  contradiction

theorem sum_all (s : Fin (D-3) → Nat) (l t : Nat) (y : Y s l t) :
    y ∈ ((H s l).verts.map Sum.inl ++ (ids t).map Sum.inr) := by
  cases y with
  | inl a => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,(H s l).complete _,rfl⟩))
  | inr b => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩))

theorem sum_split (J : Graph (Y s l t)) (B : Board (Y s l t)) :
    mass J B = mass (H s l) (main B) + total (ids t) (side B) := by
  unfold mass
  rw [total_nodup_perm_eq _ _ J.nodup (sum_nd s l t)
    (fun x => iff_of_true (J.complete x) (sum_all s l t x)),total_append,sum_map,sum_map]

theorem full_size (J : Graph (Y s l t)) : J.order = (H s l).order + t := by
  have a := sum_split J (fun _ => 1)
  simpa [Graph.order,mass,total_const,main,side,ids] using a

theorem mass_cap (J : Graph (Y s l t)) (B : Board (Y s l t)) :
    mass J B ≤ mass (H s l) (main B) + (2*pairs B+t) := by
  rw [sum_split]
  have a := total_le_total (xs:=ids t) (f:=side B) (g:=fun i => 2*(side B i/2)+1) (by intro i _; omega)
  rw [total_add,total_scale_left,total_const,Nat.mul_one,List.length_finRange] at a
  exact Nat.add_le_add_left a _

theorem ceil_cap (J : Graph (Y s l t)) (B : Board (Y s l t)) :
    ceilHalfMass J B ≤ ceilHalfMass (H s l) (main B) + (pairs B+t) := by
  have a := total_le_total (xs:=ids t) (f:=fun i => (side B i+1)/2)
    (g:=fun i => side B i/2+1) (by intro i _; omega)
  rw [total_add,total_const,Nat.mul_one,List.length_finRange] at a
  change mass J (fun x => (B x+1)/2) ≤ _
  rw [sum_split]
  exact Nat.add_le_add_left a _

theorem lift_step (e : Ext J) {B C : Board (X s l)} (W : Board (Fin t))
    (h : Step (H s l) B C) : Step J (blend B W) (blend C W) := by
  obtain ⟨x,y,xy,ge,a,b,eq⟩ := h
  refine ⟨_,_,e.edges xy,ge,a,b,?_⟩
  rintro (v|w) u h
  · exact eq v (fun a => u (congrArg _ a)) (fun a => h (congrArg _ a))
  rfl

theorem lift_play (e : Ext J) {B C : Board (X s l)} (W : Board (Fin t))
    (h : Reach (H s l) B C) : Reach J (blend B W) (blend C W) := by
  induction h with
  | refl => exact .refl _
  | tail _ last ih => exact .tail ih (lift_step e _ last)

theorem lift_zero (e : Ext J) {B C : Board (X s l)} (W : Board (Fin t)) {n : Nat}
    (h : ZeroLossReachN (H s l) n B C) : ZeroLossReachN J n (blend B W) (blend C W) := by
  induction h with
  | zero => exact .zero _
  | succ _ last ih =>
    obtain ⟨x,y,xy,ge,o,a,b,eq⟩ := last
    refine .succ ih ⟨_,_,e.edges xy,ge,o,a,b,?_⟩
    rintro (v|w) u h
    · exact eq v (fun a => u (congrArg _ a)) (fun a => h (congrArg _ a))
    rfl

theorem avoid (e : Ext J) {B : Board (Y s l t)} {q : Nat}
    (fail : ¬ Delivers J B (.inl .v0) q) : ¬ Delivers (H s l) (main B) .v0 q := by
  rintro ⟨C,h,ge⟩
  have g := lift_play e (side B) h
  rw [blend_id] at g
  exact fail ⟨_,g,ge⟩

theorem use_pair (B : Board (Y s l t)) (pos : 0 < pairs B) :
    ∃ w, 2 ≤ side B w ∧ ∃ W : Board (Fin t), total (ids t) (fun i => W i/2)+1=pairs B ∧
      W w + 2 = side B w ∧ ∀ j, j ≠ w → W j=side B j := by
  have ex : ∃ w, 2 ≤ side B w := by
    apply Classical.byContradiction
    intro no
    have a : pairs B = 0 := by
      apply total_zero_of_all_zero
      intro w _
      have h : ¬ 2 ≤ side B w := fun ge => no ⟨w,ge⟩
      change side B w/2 = 0; omega
    omega
  obtain ⟨w,h⟩ := ex
  let W i := if i=w then side B i-2 else side B i
  refine ⟨w,h,W,?_,by simp [W]; omega,by intro j ne; simp [W,ne]⟩
  have a (i) : W i/2 + (if i=w then 1 else 0) = side B i/2 := by
    unfold W; split
    · rename_i z; subst i; omega
    omega
  rw [←total_ite_eq (List.nodup_finRange t) (List.mem_finRange w) 1,←total_add]
  exact total_congr (fun i _ => a i)

/-- A failed delivery leaves too few bottom pairs even with one discount
    in the upper requirement for each external pair. -/
theorem pay (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (e : Ext J)
    (q : Nat) (qd : q=1 ∨ q=2) (B : Board (Y s l t))
    (fail : ¬ Delivers J B (.inl .v0) q) (f : Fin (M D+l) → Nat)
    (ok : top q (main B) ≤ midPairs (main B) + total (ids (M D+l)) f + pairs B) :
    botPool (main B) < total (ids (M D+l)) (fun j => fee (main B) j (f j)) := by
  generalize hx : pairs B = n at *
  induction n generalizing B with
  | zero =>
    rw [Nat.add_zero] at ok
    rcases qd with rfl|rfl
    · exact payC _ hD hs (avoid e fail) f ok
    exact payB _ hD hs (avoid e fail) f ok
  | succ n ih =>
    obtain ⟨w,h,W,ct,hw,rest⟩ := use_pair B (by omega)
    obtain ⟨x,a,nr,d⟩ := choose hD hs q (main B) (fun x => J.adj (.inr w) (.inl x)) (e.touch w)
    let F := blend (put (main B) x) W
    have step : Step J B F := by
      refine ⟨_,_,a,h,hw,?_,?_⟩
      · change put (main B) x x = main B x + 1; simp [put,addBoard,single]
      rintro (y|z) ne ng
      · have k : y ≠ x := fun eq => ng (congrArg _ eq)
        change put (main B) x y = main B y; simp [put,addBoard,single,k]
      exact rest z (fun eq => ne (congrArg _ eq))
    have bad : ¬ Delivers J F (.inl .v0) q := by
      rintro ⟨C,p,g⟩; exact fail ⟨C,reach_head step p,g⟩
    rcases d with hit | cut
    · exact False.elim (bad ⟨_,.refl _,hit⟩)
    obtain ⟨p,m,g⟩ := lower nr (main B)
    have z : main F = put (main B) x := rfl
    have k : pairs F = n := Nat.add_right_cancel (ct.trans hx)
    have r := ih F bad k (by rw [z,m]; omega)
    rw [z,p,g] at r
    exact r
end Attach
