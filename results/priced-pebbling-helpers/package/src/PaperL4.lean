import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Nat.Basic

/-! A constructive equivalence between ordinary moves and disjoint
resource trees for an arbitrary finite list of simultaneous targets. -/
namespace PaperL4
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
abbrev Board (V : Type) := V → ℕ
def token (u : V) : Board V := fun v => if v = u then 1 else 0

inductive Play (G : SimpleGraph V) : Board V → Board V → Prop
| stop (b) : Play G b b
| move {u v r z} : G.Adj u v → Play G (token v + r) z →
    Play G (token u + token u + r) z

theorem Play.append {a b c : Board V} (h : Play G a b) (g : Play G b c) :
    Play G a c := by
  induction h with
  | stop => exact g
  | move edge _ ih => exact .move edge (ih g)

theorem Play.frame {a b : Board V} (h : Play G a b) (s : Board V) :
    Play G (a+s) (b+s) := by
  induction h with
  | stop => exact .stop _
  | move edge _ ih =>
    rw [add_assoc] at ih ⊢
    exact .move edge ih

inductive Tree (G : SimpleGraph V) : Board V → V → Prop
| leaf (u) : Tree G (token u) u
| fork {a b u v} : G.Adj u v → Tree G a u → Tree G b u → Tree G (a+b) v

theorem Tree.run {a : Board V} {v : V} (h : Tree G a v) :
    Play G a (token v) := by
  induction h with
  | leaf => exact .stop _
  | @fork a b u v edge _ _ ha hb =>
    apply (ha.frame b).append
    rw [add_comm (token u) b]
    apply (hb.frame (token u)).append
    have p : Play G (token u + token u + 0) (token v + 0) := .move edge (.stop _)
    simpa using p

/-- The unused board belongs to the empty forest. -/
inductive Forest (G : SimpleGraph V) : Board V → List V → Prop
| empty (a) : Forest G a []
| join {a b v vs} : Tree G a v → Forest G b vs → Forest G (a+b) (v::vs)

def bill : List V → Board V
| [] => 0
| x::xs => token x + bill xs

theorem Forest.run {a : Board V} {xs} (h : Forest G a xs) :
    ∃ s, Play G a (bill xs+s) := by
  induction h with
  | empty a => exact ⟨a,by simpa [bill] using Play.stop (G:=G) a⟩
  | @join a b v vs t _ ih =>
    obtain ⟨s,g⟩ := ih
    refine ⟨s,(t.run.frame b).append ?_⟩
    rw [add_comm (token v) b, bill, add_assoc, add_comm (token v)]
    exact g.frame _

theorem extract {v : V} {a b r : Board V} (eq : a+b=token v+r) :
    (∃ z, a=token v+z ∧ r=z+b) ∨ (∃ z, b=token v+z ∧ r=a+z) := by
  have hv := congrFun eq v
  simp [token] at hv
  by_cases h : 0 < a v
  · left
    refine ⟨fun w => a w - token v w,?_,?_⟩
    · funext w
      by_cases e : w = v <;> simp [token,e]; omega
    · funext w
      have := congrFun eq w
      by_cases e : w = v <;> simp [token,e] at * <;> omega
  · right
    refine ⟨fun w => b w - token v w,?_,?_⟩
    · funext w
      by_cases e : w = v <;> simp [token,e]; omega
    · funext w
      have := congrFun eq w
      by_cases e : w = v <;> simp [token,e] at * <;> omega

theorem Tree.expand {v : V} {z : Board V} {x : V}
    (t : Tree G z x) {r p : Board V} (eq : z=token v+r) (q : Tree G p v) :
    Tree G (p+r) x := by
  induction t generalizing r with
  | leaf u =>
    have e : u=v := by
      have := congrFun eq v
      by_contra h
      simp [token,Ne.symm h] at this
      omega
    subst u
    have h : r = 0 := by
      funext w
      have := congrFun eq w
      simp at this
      simpa using this
    simpa [h] using q
  | @fork a b u w adj ta tb ia ib =>
    rcases extract eq with ⟨s,e,rfl⟩ | ⟨s,e,rfl⟩
    · rw [← add_assoc]
      exact .fork adj (ia e) tb
    · rw [← add_assoc,add_comm p a,add_assoc]
      exact .fork adj ta (ib e)

theorem Forest.expand {v : V} {z : Board V} {xs}
    (t : Forest G z xs) {r p : Board V} (eq : z=token v+r) (q : Tree G p v) :
    Forest G (p+r) xs := by
  induction t generalizing r with
  | empty => exact .empty _
  | @join a b w ws ta tb ih =>
    rcases extract eq with ⟨s,e,rfl⟩ | ⟨s,e,rfl⟩
    · rw [← add_assoc]
      exact .join (ta.expand e q) tb
    · rw [← add_assoc,add_comm p a,add_assoc]
      exact .join ta (ih e)

theorem Forest.back {a b : Board V} {xs} (h : Play G a b) (f : Forest G b xs) :
    Forest G a xs := by
  induction h with
  | stop => exact f
  | move adj _ ih => exact (ih f).expand rfl (.fork adj (.leaf _) (.leaf _))

theorem trivial_forest (G : SimpleGraph V) (xs : List V) (s : Board V) :
    Forest G (bill xs+s) xs := by
  induction xs with
  | nil => exact .empty _
  | cons v xs ih =>
    rw [bill,add_assoc]
    exact .join (.leaf v) ih

theorem reach_iff (G : SimpleGraph V) (a : Board V) (xs : List V) :
    (∃ s, Play G a (bill xs+s)) ↔ Forest G a xs := by
  constructor
  · rintro ⟨s,h⟩
    exact Forest.back h (trivial_forest G xs s)
  · exact Forest.run

omit [DecidableEq V] in
/-- Split one physical allocation across two colours without copying it. -/
theorem split_stock {a b h p : Board V} (e : a+b=h+p) :
    ∃ i j u w : Board V, h=i+j ∧ p=u+w ∧ a=i+u ∧ b=j+w := by
  refine ⟨fun v => min (a v) (h v),fun v => h v - a v,
    fun v => a v - h v,fun v => p v - (a v - h v),?_⟩
  refine ⟨?_,?_,?_,?_⟩ <;> funext v <;> have := congrFun e v <;> simp at * <;> omega

def Allocation (G : SimpleGraph V) : Board V → Board V → List V → Prop
| _,_,[] => True
| h,p,v::vs => ∃ i j u w, h=i+j ∧ p=u+w ∧ Tree G (i+u) v ∧ Allocation G j w vs

theorem allocation_iff (G : SimpleGraph V) (h p : Board V) (xs : List V) :
    Forest G (h+p) xs ↔ Allocation G h p xs := by
  induction xs generalizing h p with
  | nil => simp [Allocation,Forest.empty]
  | cons v xs ih =>
    rw [Allocation]
    constructor
    · intro f
      generalize e : h+p=z at f
      cases f with
      | join a b =>
        obtain ⟨i,j,u,w,eh,ep,rfl,rfl⟩ := split_stock e.symm
        exact ⟨i,j,u,w,eh,ep,a,(ih j w).mp b⟩
    · rintro ⟨i,j,u,w,rfl,rfl,t,f⟩
      rw [add_add_add_comm]
      exact .join t ((ih j w).mpr f)

theorem simultaneous (G : SimpleGraph V) (h p : Board V) (xs : List V) :
    (∃ s, Play G (h+p) (bill xs+s)) ↔ Allocation G h p xs :=
  (reach_iff G (h+p) xs).trans (allocation_iff G h p xs)

/-- Prices are additive on the paid stock. Supply restrictions can
be imposed separately on that stock. -/
theorem optimum_certificate (G : SimpleGraph V) (h : Board V) (xs : List V)
    (offer : Board V → Prop) (cost : Board V → ℕ) (price : ℕ) :
    (∃ p, offer p ∧ cost p ≤ price ∧ ∃ s, Play G (h+p) (bill xs+s)) ↔
    (∃ p, offer p ∧ cost p ≤ price ∧ Allocation G h p xs) := by
  simp only [simultaneous]

theorem leaf_partition {v : V} {h p : Board V} (e : token v = h+p) :
    (h=token v ∧ p=0) ∨ (h=0 ∧ p=token v) := by
  rcases extract (v:=v) (r:=0) (a:=h) (b:=p) (by simpa using e.symm) with
    ⟨s,hs,z⟩ | ⟨s,ps,z⟩
  · have a : s = 0 := by funext w; have := congrFun z w; simp at *; omega
    simp [a] at hs z
    exact .inl ⟨hs,z.symm⟩
  · have a : s = 0 := by funext w; have := congrFun z w; simp at *; omega
    simp [a] at ps z
    exact .inr ⟨z.symm,ps⟩

theorem label_bound (L : V → Board V → ℕ) (cost : Board V → ℕ)
    (paid : ∀ u, L u 0 ≤ cost (token u))
    (free : ∀ u, L u (token u) = 0)
    (split : ∀ u v, G.Adj u v → ∀ a b, L v (a+b) ≤ L u a + L u b)
    (plus : ∀ a b, cost (a+b) = cost a + cost b)
    {z : Board V} {v : V} (t : Tree G z v) {h p : Board V} (eq : z=h+p) :
    L v h ≤ cost p := by
  induction t generalizing h p with
  | leaf u =>
    rcases leaf_partition eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [free]
      exact Nat.zero_le _
    · exact paid u
  | @fork a b u v edge _ _ ha hb =>
    obtain ⟨i,j,x,y,rfl,rfl,ea,eb⟩ := split_stock eq
    rw [plus]
    exact Nat.le_trans (split u v edge i j) (Nat.add_le_add (ha ea) (hb eb))

/-- Remove a pure delivery from the first k requests at v.  The rest of
the output list is unrestricted. -/
theorem remove_pure (G : SimpleGraph V) (v : V) (xs : List V)
    (mass : Board V → ℕ) (add : ∀ a b, mass (a+b) = mass a + mass b)
    (pos : ∀ i, i ≠ 0 → 0 < mass i) (k : ℕ) {h p : Board V}
    (lt : mass h < k) (f : Allocation G h p (List.replicate k v ++ xs)) :
    ∃ a b, p = a+b ∧ Tree G a v ∧
      Allocation G h b (List.replicate (k-1) v ++ xs) := by
  induction k generalizing h p with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Allocation] at f
    obtain ⟨i,j,u,w,eh,ep,t,rest⟩ := f
    rw [Nat.succ_sub_one]
    by_cases e : i = 0
    · subst i
      rw [zero_add] at eh t
      subst h
      exact ⟨u,w,ep,t,rest⟩
    rw [eh,add] at lt
    have hi := pos i e
    have hj : mass j < k := by omega
    obtain ⟨a,b,ew,ta,next⟩ := ih hj rest
    refine ⟨a,u+b,?_,ta,?_⟩
    · rw [ep,ew,add_left_comm]
    · have hk : k = (k-1)+1 := by omega
      rw [hk,List.replicate_succ,List.cons_append,Allocation]
      exact ⟨i,j,u,b,eh,rfl,t,next⟩

def Affordable (G : SimpleGraph V) (h : Board V) (offer : Board V → Prop)
    (cost : Board V → ℕ) (budget : ℕ) (xs : List V) : Prop :=
  ∃ p, offer p ∧ cost p ≤ budget ∧ ∃ s, Play G (h+p) (bill xs+s)

/-- An arbitrary number of prepaid pure deliveries can be stripped in
one budget equivalence.  The price hypothesis is just the single-output
pure price at the chosen vertex. -/
theorem binary_truncation (G : SimpleGraph V) (h : Board V) (v : V) (xs : List V)
    (offer : Board V → Prop) (cost mass : Board V → ℕ)
    (ok : ∀ a b, offer (a+b) ↔ offer a ∧ offer b)
    (pay : ∀ a b, cost (a+b) = cost a + cost b)
    (add : ∀ a b, mass (a+b) = mass a + mass b)
    (pos : ∀ i, i ≠ 0 → 0 < mass i)
    (price : ℕ) (low : ∀ a, offer a → Tree G a v → price ≤ cost a)
    (high : ∃ a, offer a ∧ Tree G a v ∧ cost a = price)
    (budget d : ℕ) :
    Affordable G h offer cost budget (List.replicate (mass h+d) v ++ xs) ↔
    d*price ≤ budget ∧ Affordable G h offer cost (budget-d*price)
      (List.replicate (mass h) v ++ xs) := by
  induction d generalizing budget with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    constructor
    · unfold Affordable
      rw [optimum_certificate]
      rintro ⟨p,hp,cp,f⟩
      obtain ⟨a,b,ep,t,rest⟩ :=
        remove_pure G v xs mass add pos (mass h+d+1) (by omega) f
      rw [ep,ok] at hp
      rw [ep,pay] at cp
      have lb := low a hp.1 t
      rw [Nat.add_sub_cancel] at rest
      have g : Affordable G h offer cost (budget-price) (List.replicate (mass h+d) v ++ xs) :=
        (optimum_certificate G h _ offer cost _).mpr ⟨b,hp.2,by omega,rest⟩
      obtain ⟨bound,smaller⟩ := (ih (budget-price)).mp g
      rw [show budget-(d*price+price) = budget-price-d*price by omega]
      exact ⟨by omega,smaller⟩
    · rintro ⟨bound,smaller⟩
      rw [show budget-(d*price+price) = budget-price-d*price by omega] at smaller
      have g := (ih (budget-price)).mpr ⟨by omega,smaller⟩
      obtain ⟨p,hp,cp,f⟩ := (optimum_certificate G h _ offer cost _).mp g
      obtain ⟨a,ha,t,priceEq⟩ := high
      apply (optimum_certificate G h _ offer cost _).mpr
      refine ⟨a+p,(ok _ _).mpr ⟨ha,hp⟩,?_,?_⟩
      · rw [pay,priceEq]
        omega
      · rw [List.replicate_succ,List.cons_append,Allocation]
        exact ⟨0,h,a,p,(zero_add h).symm,rfl,by simpa using t,f⟩

#print axioms PaperL4.remove_pure
#print axioms PaperL4.binary_truncation
#print axioms PaperL4.optimum_certificate
#print axioms PaperL4.leaf_partition
#print axioms PaperL4.label_bound

end PaperL4
#print axioms PaperL4.Play.append
#print axioms PaperL4.Play.frame
#print axioms PaperL4.Tree.run
#print axioms PaperL4.Forest.run
#print axioms PaperL4.extract
#print axioms PaperL4.Tree.expand
#print axioms PaperL4.Forest.expand
#print axioms PaperL4.Forest.back
#print axioms PaperL4.trivial_forest
#print axioms PaperL4.reach_iff
#print axioms PaperL4.split_stock
#print axioms PaperL4.allocation_iff
#print axioms PaperL4.simultaneous
