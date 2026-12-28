import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD
namespace PairWeight
set_option maxHeartbeats 1900000
variable {V W : Type} [DecidableEq V] [DecidableEq W]

-- Each marked site is valued in pairs. Others are valued pebble by pebble.
def val (mark : V → Bool) (w : V → Nat) (B : Board V) : Board V :=
  fun x => (if mark x then B x/2 else B x) * w x

theorem mono (G : Graph V) (mark : V → Bool) (w : V → Nat)
    (edge : ∀ {x y}, G.adj x y → w y ≤ if mark x then w x else 2*w x)
    {B C : Board V} (p : Reach G B C) :
    mass G (val mark w C) ≤ mass G (val mark w B) := by
  induction p with
  | refl => exact Nat.le_refl _
  | @tail A C _ st ih =>
    obtain ⟨u,v,e,_,a,b,h⟩ := st
    have ne : u ≠ v := fun g => G.irrefl v (g ▸ e)
    have r := edge e
    have le : leBoard (addBoard (val mark w C) (single u (w v)))
        (addBoard (val mark w A) (single v (w v))) := by
      intro x
      by_cases i : x=u
      · subst x
        simp only [addBoard,val,single,ne,↓reduceIte,Nat.add_zero,←a]
        cases m : mark u <;> simp only [m,↓reduceIte,Bool.false_eq_true] at r ⊢
        · rw [Nat.add_mul]; omega
        rw [show (C u+2)/2 = C u/2+1 by omega,Nat.add_mul,Nat.one_mul]; omega
      by_cases j : x=v
      · subst x
        simp only [addBoard,val,single,i,↓reduceIte,Nat.add_zero,b]
        rw [←Nat.succ_mul]
        apply Nat.mul_le_mul_right
        split <;> omega
      simp [addBoard,val,single,i,j,h x i j]
    have t := mass_mono G le
    rw [mass_add,mass_add,mass_single,mass_single] at t
    omega

omit [DecidableEq V] [DecidableEq W] in
theorem replicated (G : Graph V) (H : Graph W) (B : Board V) :
    mass (Cart G H) (fun y => B y.1) = H.order * mass G B := by
  unfold mass Cart Graph.order
  change total (G.verts.flatMap (fun v => H.verts.map (fun w => (v,w)))) _ = _
  generalize G.verts = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,total_append,ih,total_cons,Nat.mul_add]
    congr 1
    generalize H.verts = ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp [ih,Nat.succ_mul,Nat.add_comm]

def singles (mark : V → Bool) : Board V := fun x => if mark x then 1 else 0

/-- In a Cartesian product, reserve one unused pebble per marked site per
copy. All edges incident with marked sites have constant height. -/
theorem product_lower (G : Graph V) (H : Graph W) (c : Connected (Cart G H))
    (r x : V) (i j : W) (ne : j ≠ i) (mark : V → Bool)
    (D : Nat) (f : V → Nat) (root : f r = 0) (far : f x = D)
    (mr : mark r=false) (mx : mark x=false)
    (slope : ∀ {u v}, G.adj u v → f u ≤ f v + 1)
    (flat : ∀ {u v}, G.adj u v → (mark u=true ∨ mark v=true) → f u = f v)
    (k : Nat) (pos : 1 ≤ k) :
    k*2^(D+1) + H.order * mass G (singles mark) ≤ piRooted (Cart G H) c (r,i) k := by
  let J := Cart G H
  let free (a : V × W) := mark a.1
  let base (a : V) := 2^(D-f a)
  let w (a : V × W) := if mark a.1 || decide (a.2=i) then 2*base a.1 else base a.1
  have rate {u v} (a : G.adj u v) : base v ≤ 2*base u := by
    have := slope a
    unfold base
    rw [Nat.mul_comm,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have edge {a b : V × W} (e : J.adj a b) : w b ≤ if free a then w a else 2*w a := by
    rcases e with ⟨h,_⟩ | ⟨h,g⟩
    · unfold w free; rw [h]; cases m : mark b.1 <;> simp <;> split <;> split <;> omega
    have r := rate g
    by_cases m : mark a.1=true ∨ mark b.1=true
    · have q : base a.1 = base b.1 := by unfold base; rw [flat g m]
      unfold w free
      rw [q,h]
      cases u : mark a.1 <;> cases v : mark b.1 <;> simp <;> (try split) <;> omega
    have l : mark a.1=false := by simp at m; exact m.1
    have d : mark b.1=false := by simp at m; exact m.2
    simp [w,free,h,l,d]
    split <;> omega
  let n := k*2^(D+1)-1
  let B := addBoard (single (x,j) n) (fun y : V × W => singles mark y.1)
  have start : val free w B = single (x,j) n := by
    funext a
    by_cases h : a=(x,j)
    · subst a; simp [val,free,w,base,far,B,addBoard,single,singles,mx,ne]
    cases u : mark a.1 <;> simp [val,B,addBoard,single,h,free,singles,u]
  have fail : ¬ Delivers J B (r,i) k := by
    rintro ⟨C,p,g⟩
    have h := mono J free w edge p
    rw [start,mass_single] at h
    have l := Nat.le_trans (le_total_of_mem (f:=val free w C) (J.complete (r,i))) h
    have e : val free w C (r,i) = C (r,i)*2^(D+1) := by
      simp [val,w,base,free,mr,root,Nat.pow_succ,Nat.mul_comm]
    rw [e] at l
    have m := Nat.mul_le_mul_right (2^(D+1)) g
    have z : 0 < k*2^(D+1) := Nat.mul_pos pos (Nat.pow_pos (by decide))
    unfold n at l; omega
  have bound := piRooted_gt_of_fail J c (r,i) k fail
  unfold B J at bound
  rw [mass_add,mass_single,replicated] at bound
  unfold n at bound; omega
end PairWeight
