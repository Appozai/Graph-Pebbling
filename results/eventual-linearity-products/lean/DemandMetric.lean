import DemandBudget
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V}

def top : List V → Board V → Nat
  | [], _ => 0
  | x :: l, B => max (B x) (top l B)

theorem top_le (l : List V) (B : Board V) (a : Nat) (h : ∀ x ∈ l, B x ≤ a) :
    top l B ≤ a := by
  induction l with
  | nil => simp [top]
  | cons x l ih =>
    have := ih (fun y p => h y (by simp [p]))
    have := h x (by simp)
    rw [top]; omega

theorem le_top {l : List V} (B : Board V) {x : V} (h : x ∈ l) : B x ≤ top l B := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [top]
    rcases List.mem_cons.mp h with e|e
    · subst x; omega
    have := ih e
    omega

theorem attain [Nonempty V] (G : Graph V) (B : Board V) :
    ∃ x, B x = top G.verts B := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x⟩ := ‹Nonempty V›
  have lt (z : V) : B z < top G.verts B :=
    Nat.lt_of_le_of_ne (le_top B (G.complete z)) fun e => bad ⟨z,e⟩
  have := lt x
  have := top_le G.verts B (top G.verts B - 1) (fun z _ => by have := lt z; omega)
  omega

theorem has_dist (h : Connected G) (x y : V) : ∃ d, HasDist G x y d := by
  obtain ⟨k,w,hk⟩ := nat_least (WalkLen G x y) (h x y)
  exact ⟨k,w,fun d hd => Nat.le_of_not_gt fun lt => hk d lt hd⟩

noncomputable def d (h : Connected G) (x y : V) :=
  Classical.choose (has_dist h x y)

theorem metric (h : Connected G) (x y : V) : HasDist G x y (d h x y) :=
  Classical.choose_spec (has_dist h x y)

theorem dist_eq (h : Connected G) {x y : V} {k : Nat} (w : HasDist G x y k) :
    d h x y = k :=
  Nat.le_antisymm ((metric h x y).2 _ w.1) (w.2 _ (metric h x y).1)

theorem dist_step (h : Connected G) (x : V) {u v : V} (e : G.adj u v) :
    d h x v ≤ d h x u + 1 :=
  (metric h x v).2 _ (walkLen_trans (metric h x u).1 (.step e (.refl _)))

theorem bounded (h : Connected G) {m : Nat} (diam : HasDiam G m) (x y : V) :
    d h x y ≤ m := by
  obtain ⟨k,b,w⟩ := diam.1 x y
  exact Nat.le_trans ((metric h x y).2 _ w) b

theorem diameter_exists [Nonempty V] (h : Connected G) : ∃ m, HasDiam G m := by
  let e := fun x => top G.verts (d h x)
  obtain ⟨x,hx⟩ := attain G e
  obtain ⟨y,hy⟩ := attain G (d h x)
  refine ⟨d h x y,fun a b => ⟨_,?_,(metric h a b).1⟩,x,y,metric h x y⟩
  rw [hy,← show e x = top G.verts (d h x) from rfl,hx]
  exact Nat.le_trans (le_top _ (G.complete b)) (le_top e (G.complete a))

noncomputable def cost (h : Connected G) (x y : V) := 2 ^ d h x y
noncomputable def slope (h : Connected G) (B : Board V) :=
  top G.verts (bill G (cost h) B)

theorem cost_pos (h : Connected G) (x y : V) : 0 < cost h x y :=
  Nat.pow_pos (by decide)

theorem cost_self (h : Connected G) (x : V) : cost h x x = 1 := by
  simp [cost,dist_eq h (x:=x) (y:=x) (k:=0) ⟨.refl _,fun _ _ => Nat.zero_le _⟩]

theorem bill_le (h : Connected G) (B : Board V) (x : V) :
    bill G (cost h) B x ≤ slope h B := le_top _ (G.complete x)

variable [DecidableEq V]

theorem path_cost (h : Connected G) (x y : V) :
    Delivers G (single x (cost h x y)) y 1 :=
  delivers_of_walkLen G (metric h x y).1 (by simp [single,cost])

theorem single_bill (G : Graph V) (c : V → V → Nat) (x y : V) (k : Nat) :
    bill G c (single y k) x = k * c x y := by
  have eq : (fun z => single y k z * c x z) = single y (k * c x y) := by
    funext z; by_cases e : z = y <;> simp [single,e]
  unfold bill
  rw [eq,mass_single]

theorem pile_lower (h : Connected G) (D : Board V) (x : V) :
    bill G (cost h) D x ≤ piDist G h D := by
  let p := piDist G h D
  obtain ⟨B,r,l⟩ := (piDist_spec G h D).1 (single x p) (by rw [mass_single]; exact Nat.le_refl _)
  have t := tariff G (fun u j => j * cost h x u) (fun u => 2 * cost h x u)
    (by
      intro u v e j
      have w := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (dist_step h x e)
      rw [Nat.pow_succ,Nat.mul_comm] at w
      simp only [cost,Nat.add_mul,Nat.one_mul]; omega)
    (by intro u j; simp [Nat.add_mul]) r
  change bill G (cost h) B x ≤ bill G (cost h) (single x p) x at t
  rw [single_bill,cost_self,Nat.mul_one] at t
  exact Nat.le_trans (mass_mono G (fun z => Nat.mul_le_mul_right _ (l z))) t

theorem lower (h : Connected G) (D : Board V) : slope h D ≤ piDist G h D :=
  top_le _ _ _ fun x _ => pile_lower h D x

omit [DecidableEq V] in
theorem slope_scale (h : Connected G) (D : Board V) (k : Nat) :
    slope h (scale k D) = k * slope h D := by
  apply Nat.le_antisymm
  · apply top_le
    intro x _
    rw [scale_bill]
    exact Nat.mul_le_mul_left k (bill_le h D x)
  cases Classical.em (Nonempty V) with
  | inl ne =>
    obtain ⟨x,hx⟩ := attain G (bill G (cost h) D)
    have l := bill_le h (scale k D) x
    rw [scale_bill,hx] at l
    exact l
  | inr emp =>
    have : slope h D ≤ 0 := top_le _ _ _ fun x _ => False.elim (emp ⟨x⟩)
    simp [Nat.eq_zero_of_le_zero this]

theorem window (h : Connected G) (B : Board V) (k : Nat) {m : Nat} (diam : HasDiam G m) :
    k * slope h B ≤ piDist G h (scale k B) ∧
    piDist G h (scale k B) ≤ k * slope h B + G.order * (2^m - 1) := by
  rw [← slope_scale]
  refine ⟨lower h _,piDist_le_of_upper G h _ ?_⟩
  have l := budget_upper (cost_pos h) (path_cost h) (fun _ => 2^m - 1) (scale k B)
    (fun x y _ => Nat.le_trans (Nat.pow_le_pow_right (show 0 < (2:Nat) by decide)
      (bounded h diam x y)) (by omega)) (bill_le h _)
  unfold mass at l
  rw [total_const] at l
  exact l

end Prepub.Demand
