import OrderBase
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {α β : Type}

theorem swap_total (l : List α) (m : List β) (f : α → β → Nat) :
    total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => simp [total_const]
  | cons a t ih => simp only [total_cons,ih,total_add]

noncomputable def ind (P : Prop) := if P then 1 else 0

theorem unique_weight (l : List α) (nd : l.Nodup) (f : α → Nat) (k : Nat)
    (cap : ∀ a ∈ l, f a ≤ k)
    (sep : ∀ a ∈ l, ∀ b ∈ l, 0 < f a → 0 < f b → a = b) :
    total l f ≤ k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [total_cons]
    by_cases z : f a = 0
    · rw [z,Nat.zero_add]
      exact ih d (fun _ m => cap _ (.tail _ m)) (fun _ m _ j => sep _ (.tail _ m) _ (.tail _ j))
    have zero : total t f = 0 := total_zero_of_all_zero (by
      intro b h
      apply Classical.byContradiction; intro he
      exact n ((sep a (.head _) b (.tail _ h) (by omega) (by omega)) ▸ h))
    rw [zero,Nat.add_zero]; exact cap a (.head _)

theorem injected_weight (G : Graph V) (l : List α) (nd : l.Nodup)
    (f : α → Nat) (g : α → V) (fee : Board V)
    (cap : ∀ a ∈ l, f a ≤ fee (g a))
    (sep : ∀ a ∈ l, ∀ b ∈ l, 0 < f a → 0 < f b → g a = g b → a = b) :
    total l f ≤ mass G fee := by
  let v := fun a => single (g a) (f a)
  have m : f = fun a => total G.verts (v a) := by
    funext a; exact (mass_single G _ _).symm
  conv => lhs; arg 2; rw [m]
  rw [swap_total]
  apply total_le_total
  intro i _
  apply unique_weight _ nd
  · intro a h; simp only [v,single]; split
    · next e => subst i; exact cap a h
    · exact Nat.zero_le _
  intro a h b j y z
  simp only [v,single] at y z
  split at y <;> split at z <;> try omega
  exact sep _ h _ j y z (by solve_by_elim [Eq.trans,Eq.symm])

theorem add_cost (l : List α) (f g h : α → Nat)
    (le : ∀ a ∈ l, f a ≤ g a + h a) : total l f ≤ total l g + total l h := by
  rw [← total_add]; exact total_le_total le

omit [DecidableEq V] in
theorem split_fee (G : Graph V) (fee : Board V) (p : V → Prop) :
    mass G (fun i => if p i then fee i else 0) +
    mass G (fun i => if p i then 0 else fee i) = mass G fee := by
  unfold mass; rw [← total_add]; apply total_congr; intro i _; split <;> simp

/-- Extend choices on the list arbitrarily off it. -/
theorem pick [Nonempty β] (l : List α) (p : α → β → Prop)
    (h : ∀ a ∈ l, ∃ b, p a b) : ∃ g : α → β, ∀ a ∈ l, p a (g a) := by
  have h' : ∀ a, ∃ b, a ∈ l → p a b := by
    intro a
    by_cases m : a ∈ l
    · obtain ⟨b,k⟩ := h _ m; exact ⟨b,fun _ => k⟩
    exact ⟨Classical.ofNonempty,fun i => (m i).elim⟩
  exact ⟨fun a => Classical.choose (h' a),fun a m => Classical.choose_spec (h' a) m⟩

/-- Multiplicity can be extracted without enumerating ordered tuples. -/
theorem fiber_two (l : List α) (nd : l.Nodup) (p : α → Prop)
    (m : 2 ≤ total l (fun a => ind (p a))) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ p a ∧ p b := by
  apply Classical.byContradiction
  intro h
  have k := unique_weight l nd (fun a => ind (p a)) 1
    (by intro a _; unfold ind; split <;> decide)
    (by
      intro a ha b hb ea eb
      apply Classical.byContradiction; intro n
      exact h ⟨a,ha,b,hb,n,by unfold ind at ea; split at ea <;> first | assumption | omega,by unfold ind at eb; split at eb <;> first | assumption | omega⟩)
  omega

theorem fiber_one (l : List α) (p : α → Prop)
    (m : 1 ≤ total l (fun a => ind (p a))) : ∃ a ∈ l, p a := by
  apply Classical.byContradiction
  intro h
  have u : total l (fun a => ind (p a)) = 0 :=
    total_zero_of_all_zero (by intro a i; simp [ind,show ¬p a from fun k => h ⟨a,i,k⟩])
  omega

theorem fiber_take (l : List α) (nd : l.Nodup) (p : α → Prop) (n : Nat)
    (m : n ≤ total l (fun a => ind (p a))) :
    ∃ k : List α, k.Nodup ∧ k.length = n ∧ ∀ i ∈ k, i ∈ l ∧ p i := by
  induction l generalizing n with
  | nil =>
    simp at m; exact ⟨[],by simp [m]⟩
  | cons a t ih =>
    obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
    rw [total_cons] at m
    cases n with
    | zero => exact ⟨[],by simp⟩
    | succ n =>
      by_cases u : p a
      · simp [ind,u] at m
        obtain ⟨k,d,e,h⟩ := ih nt n (by simp [ind] at *; omega)
        refine ⟨a::k,List.nodup_cons.mpr ⟨fun i => na (h a i).1,d⟩,by simp [e],?_⟩
        intro i j; rcases List.mem_cons.mp j with rfl|j
        · exact ⟨.head _,u⟩
        exact ⟨.tail _ (h i j).1,(h i j).2⟩
      · rw [show ind (p a) = 0 by simp [ind,u],Nat.zero_add] at m
        obtain ⟨k,d,e,h⟩ := ih nt _ m
        exact ⟨k,d,e,fun i j => ⟨.tail _ (h i j).1,(h i j).2⟩⟩
end ThreeOrder
