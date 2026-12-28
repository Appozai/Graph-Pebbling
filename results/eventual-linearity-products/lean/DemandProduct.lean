import DemandLinear
open GraphPebbling.Core
namespace Prepub.Demand
variable {V W : Type} {G : Graph V} {H : Graph W}

theorem walks_cart {x y : V} {a b : W} {m n : Nat}
    (u : WalkLen G x y m) (v : WalkLen H a b n) :
    WalkLen (Cart G H) (x,a) (y,b) (m+n) := by
  have f : WalkLen (Cart G H) (x,a) (y,a) m := by
    induction u with
    | refl => exact .refl _
    | @step _ z _ _ e _ ih => exact WalkLen.step (v:=(z,a)) (.inr ⟨rfl,e⟩) ih
  have g : WalkLen (Cart G H) (y,a) (y,b) n := by
    clear f
    induction v with
    | refl => exact .refl _
    | @step _ z _ _ e _ ih => exact WalkLen.step (v:=(y,z)) (.inl ⟨rfl,e⟩) ih
  exact walkLen_trans f g

theorem project_walk {p q : V × W} {k : Nat} (w : WalkLen (Cart G H) p q k) :
    ∃ i j, WalkLen G p.1 q.1 i ∧ WalkLen H p.2 q.2 j ∧ i+j = k := by
  induction w with
  | refl => exact ⟨_,_,.refl _,.refl _,rfl⟩
  | @step a b c k e _ ih =>
    obtain ⟨i,j,f,g,l⟩ := ih
    rcases e with ⟨s,t⟩|⟨s,t⟩
    · exact ⟨_,_,s.symm ▸ f,.step t g,by omega⟩
    · exact ⟨_,_,.step t f,s.symm ▸ g,by omega⟩

theorem cart_dist (h : Connected G) (l : Connected H) (p q : V × W) :
    d (Cart_connected h l) p q = d h p.1 q.1 + d l p.2 q.2 := by
  apply dist_eq
  refine ⟨walks_cart (metric h _ _).1 (metric l _ _).1,?_⟩
  intro k w
  obtain ⟨i,j,f,g,rfl⟩ := project_walk w
  exact Nat.add_le_add ((metric h _ _).2 i f) ((metric l _ _).2 j g)

theorem cart_diam (h : Connected G) (l : Connected H)
    {m n : Nat} (a : HasDiam G m) (b : HasDiam H n) : HasDiam (Cart G H) (m+n) := by
  constructor
  · intro p q
    refine ⟨_,?_,(metric (Cart_connected h l) p q).1⟩
    rw [cart_dist h l]
    exact Nat.add_le_add (bounded h a _ _) (bounded l b _ _)
  · obtain ⟨x,y,u⟩ := a.2
    obtain ⟨s,t,v⟩ := b.2
    have f := metric (Cart_connected h l) (x,s) (y,t)
    rw [cart_dist h l] at f
    refine ⟨(x,s),(y,t),?_⟩
    simpa only [dist_eq h u,dist_eq l v] using f

def tensor (A : Board V) (B : Board W) : Board (V × W) :=
  fun z => A z.1 * B z.2

theorem tensor_mass (G : Graph V) (H : Graph W) (A : Board V) (B : Board W) :
    mass (Cart G H) (tensor A B) = mass G A * mass H B := by
  have row (x : V) (l : List W) :
      total (l.map (fun y => (x,y))) (tensor A B) = A x * total l B := by
    induction l with
    | nil => simp
    | cons y l ih => simp only [List.map_cons,total_cons,ih,Nat.mul_add]; rfl
  unfold mass
  change total (G.verts.flatMap _) _ = _
  induction G.verts with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,total_append,row,ih,total_cons,Nat.add_mul]

theorem tensor_bill (h : Connected G) (l : Connected H) (A : Board V) (B : Board W)
    (z : V × W) :
    bill (Cart G H) (cost (Cart_connected h l)) (tensor A B) z =
      bill G (cost h) A z.1 * bill H (cost l) B z.2 := by
  unfold bill
  rw [← tensor_mass]
  congr 1
  funext p
  simp only [tensor,cost,cart_dist h l,Nat.pow_add]
  ac_rfl

theorem tensor_slope [Nonempty V] [Nonempty W] (h : Connected G) (l : Connected H)
    (A : Board V) (B : Board W) :
    slope (Cart_connected h l) (tensor A B) = slope h A * slope l B := by
  apply Nat.le_antisymm
  · apply top_le
    intro z _
    rw [tensor_bill h l]
    exact Nat.mul_le_mul (bill_le h A _) (bill_le l B _)
  obtain ⟨x,u⟩ := attain G (bill G (cost h) A)
  obtain ⟨y,v⟩ := attain H (bill H (cost l) B)
  have e := bill_le (Cart_connected h l) (tensor A B) (x,y)
  rw [tensor_bill h l] at e
  simpa only [u,v,slope] using e

variable [DecidableEq V] [DecidableEq W]

theorem product_tail [Nonempty V] [Nonempty W] (h : Connected G) (l : Connected H)
    (A : Board V) (B : Board W) :
    ∃ K c, ∀ k, K ≤ k → piDist (Cart G H) (Cart_connected h l) (scale k (tensor A B))
      = k * (slope h A * slope l B) + c := by
  obtain ⟨K,c,_,_,t⟩ := distribution_tail (Cart_connected h l) (tensor A B)
  rw [tensor_slope h l] at t
  exact ⟨K,c,t⟩

theorem stack_product_tail (h : Connected G) (l : Connected H)
    {m n : Nat} (a : HasDiam G m) (b : HasDiam H n) :
    ∃ K c, ∀ k, K ≤ k → piK (Cart G H) (Cart_connected h l) k = k * (2^m * 2^n) + c := by
  obtain ⟨K,c,_,_,t⟩ := stack_tail (Cart_connected h l) (cart_diam h l a b)
  rw [Nat.pow_add] at t
  exact ⟨K,c,t⟩

end Prepub.Demand
