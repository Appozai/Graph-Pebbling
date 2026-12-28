import StrongProduct
import Splitting
open GraphPebbling.Core
namespace Prepub.Fibre
set_option maxHeartbeats 1600000
variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {P : Graph (V × W)} (H : Graph W) {s : V → W}
    {C D : Board (V × W)} {x y : V}

def Routes (G : Graph V) (P : Graph (V × W)) (s : V → W) :=
  ∀ x y, G.adj x y → ∀ j, P.adj (x,j) (y,s y)

def token (s : V → W) (C : Board (V × W)) (x : V) (j : W) :=
  if j=s x then C (x,j) else 2*(C (x,j)/2)

def projection (s : V → W) (C : Board (V × W)) : Board V :=
  fun x => mass H (token s C x)

def Clean (s : V → W) (C : Board (V × W)) (r : V) :=
  ∀ j, j ≠ s r → C (r,j) ≤ 1

omit [DecidableEq V] in
theorem pick (p : 2 ≤ projection H s C x) : ∃ j, 2 ≤ C (x,j) := by
  apply Classical.byContradiction
  intro no
  have eq : token s C x = single (s x) (C (x,s x)) := by
    funext j
    have : C (x,j) ≤ 1 := Nat.le_of_not_gt (fun a => no ⟨j,a⟩)
    by_cases e : j=s x
    · simp [token,single,e]
    simp [token,single,e]; omega
  unfold projection at p
  rw [eq,mass_single] at p
  exact no ⟨_,p⟩

omit [DecidableEq V] in
theorem clean_eq {r : V} (p : Clean s C r) : projection H s C r = C (r,s r) := by
  have eq : token s C r = single (s r) (C (r,s r)) := by
    funext j; by_cases e : j=s r
    · simp [token,single,e]
    have := p j e; simp [token,single,e]; omega
  unfold projection; rw [eq,mass_single]

/-- Lift a projected move by choosing any physical pair that supplies it.
Only the receiving centre needs to be accessible. -/
theorem one (routes : Routes G P s) {E : Board V}
    (a : Step G (projection H s C) E) :
    ∃ D, Step P C D ∧ projection H s D = E ∧
      ∀ v j, j ≠ s v → D (v,j) ≤ C (v,j) := by
  obtain ⟨u,v,adj,p,src,dst,off⟩ := a
  obtain ⟨k,b⟩ := pick H p
  have ne : u ≠ v := by rintro rfl; exact G.irrefl u adj
  let D := fun z => if z=(u,k) then C z-2 else if z=(v,s v) then C z+1 else C z
  have a1 : D (u,k)+2=C (u,k) := by simp [D]; omega
  have a2 : D (v,s v)=C (v,s v)+1 := by simp [D,Ne.symm ne]
  have a3 (z) (i : z ≠ (u,k)) (j : z ≠ (v,s v)) : D z=C z := by simp [D,i,j]
  refine ⟨D,⟨_,_,routes _ _ adj k,b,a1,a2,a3⟩,?_,?_⟩
  · funext z
    by_cases e : z=u
    · subst z
      have eq : addBoard (token s D u) (single k 2) = token s C u := by
        funext j
        by_cases l : j=k
        · subst j; simp only [addBoard,token,single,↓reduceIte]; split <;> omega
        simp [addBoard,token,single,l,a3 (u,j) (by simp [l]) (by simp [ne])]
      have q := congrArg (mass H) eq
      rw [mass_add,mass_single] at q
      unfold projection at src ⊢; omega
    by_cases f : z=v
    · subst z
      have eq : token s D v = addBoard (token s C v) (single (s v) 1) := by
        funext j
        by_cases l : j=s v
        · subst j; simp [addBoard,token,single,a2]
        simp [addBoard,token,single,l,a3 (v,j) (by simp [Ne.symm ne]) (by simp [l])]
      unfold projection at dst ⊢; rw [eq,mass_add,mass_single,dst]
    rw [off _ e f]
    unfold projection mass
    apply total_congr
    intro j _; simp [token,a3 (z,j) (by simp [e]) (by simp [f])]
  intro z j d
  have w : (z,j) ≠ (v,s v) := by intro h; cases h; contradiction
  unfold D; split <;> simp

theorem lift (routes : Routes G P s) {E : Board V}
    (a : Reach G (projection H s C) E) :
    ∃ D, Reach P C D ∧ projection H s D = E ∧
      ∀ v j, j ≠ s v → D (v,j) ≤ C (v,j) := by
  induction a with
  | refl => exact ⟨_,.refl _,rfl,fun _ _ _ => Nat.le_refl _⟩
  | tail _ step ih =>
    obtain ⟨D,u,rfl,o⟩ := ih
    obtain ⟨F,h,k,p⟩ := one H routes step
    exact ⟨F,.tail u h,k,fun v j e => Nat.le_trans (p v j e) (o v j e)⟩

theorem deliver (routes : Routes G P s) {r : V} {t : Nat}
    (cl : Clean s C r) (h : Delivers G (projection H s C) r t) :
    Delivers P C (r,s r) t := by
  obtain ⟨E,u,e⟩ := h
  obtain ⟨D,d,rfl,k⟩ := lift H routes u
  have c : Clean s D r := fun j a => Nat.le_trans (k _ _ a) (cl j a)
  rw [clean_eq H c] at e
  exact ⟨D,d,e⟩

omit [DecidableEq V] [DecidableEq W] in
theorem rows (G : Graph V) (P : Graph (V × W)) (B : Board (V × W)) :
    mass P B = mass G (fun v => mass H (fun j => B (v,j))) := by
  classical
  rw [show mass P B = mass (Cart G H) B from total_nodup_perm_eq _ _ P.nodup
    (Cart G H).nodup (by intro a; exact iff_of_true (P.complete a) ((Cart G H).complete a)) B]
  unfold mass Cart
  have list (xs : List V) :
      total (xs.flatMap (fun v => H.verts.map (fun j => (v,j)))) B =
      total xs (fun v => total H.verts (fun j => B (v,j))) := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,total_append,total_cons,ih]
      congr 1
      have m (l : List W) : total (l.map (fun j => (v,j))) B = total l (fun j => B (v,j)) := by
        induction l with
        | nil => rfl
        | cons j js step => simp [step]
      exact m _
  exact list _

omit [DecidableEq V] in
theorem loss (G : Graph V) (P : Graph (V × W)) (s : V → W) (C : Board (V × W)) :
    mass P C ≤ mass G (projection H s C) + G.order*(H.order-1) := by
  have local_bound (x : V) :
      mass H (fun j => C (x,j)) ≤ projection H s C x + (H.order-1) := by
    have le : leBoard (addBoard (fun j => C (x,j)) (single (s x) 1))
        (addBoard (token s C x) (fun _ => 1)) := by
      intro j; by_cases e : j=s x
      · simp [addBoard,single,token,e]
      simp [addBoard,single,token,e]; omega
    have h := mass_mono H le
    rw [mass_add,mass_single,mass_add,show mass H (fun _ => 1)=H.order by
        unfold mass; rw [total_const,Nat.mul_one]; rfl] at h
    unfold projection; omega
  rw [rows H G]
  have a := mass_mono G (B:=addBoard (projection H s C) (fun _ => H.order-1)) local_bound
  rw [mass_add] at a
  exact Nat.le_trans a (Nat.le_of_eq (congrArg (_ + ·) (total_const G.verts (H.order-1))))
end Prepub.Fibre
