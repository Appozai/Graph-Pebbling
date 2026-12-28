import OrderPaths
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {α : Type}
def pool (b : α → Board V) (s : List α) : Board V := fun i => total s (fun a => b a i)
omit [DecidableEq V] in
theorem pool_append (b : α → Board V) (s t : List α) :
    pool b (s ++ t) = addBoard (pool b s) (pool b t) := by
  funext i; exact total_append _ _ _

theorem arrive (b : α → Board V) (s : List α)
    (h : ∀ a ∈ s, Solves G (b a) x) : Delivers G (pool b s) x s.length := by
  induction s with
  | nil => exact ⟨_,.refl _,Nat.zero_le _⟩
  | cons a t ih =>
    rw [List.length_cons,Nat.add_comm]
    exact combine (h _ (.head _)) (ih fun i j => h i (.tail _ j))

def rate (x w : V) := if x = w then 1 else 2

/-- The extra pebble of the pivot and any supporting packets are
zero-weight entries. Each entry can send one to its own destination. -/
structure Slots (G : Graph V) (w : V) (l : List α)
    (b : α → Board V) (g : α → V) : Prop where
  distinct : l.Nodup
  near : ∀ a ∈ l, g a = w ∨ G.adj (g a) w
  send : ∀ a ∈ l, Solves G (b a) (g a)
  locked : ∀ s : List α, s.Nodup → (∀ i ∈ s, i ∈ l) → s.length ≤ 4 →
    ¬Delivers G (pool b s) w 2

variable {w : V} {l : List α} {b : α → Board V} {g : α → V}
noncomputable def mult (l : List α) (g : α → V) (x : V) :=
  total l (fun a => ind (g a = x))

theorem at_site (h : Slots G w l b g) (s : List α)
    (sub : ∀ a ∈ s, a ∈ l ∧ g a = x) {n : Nat} (len : s.length = n*rate x w) :
    Delivers G (pool b s) w n := by
  have k := arrive (x := x) (G := G) b s (by
    intro a i; rw [← (sub _ i).2]; exact h.send _ (sub _ i).1)
  by_cases z : x = w
  · subst x; simp [rate] at len; rw [len] at k; exact k
  simp [rate,z] at len
  cases s with
  | nil => simp at len; exact ⟨_,.refl _,by omega⟩
  | cons a t =>
    obtain ⟨i,e⟩ := sub a (.head _)
    have near := h.near _ i
    rw [e] at near
    exact forward k (near.resolve_left z) (by omega)

theorem slot_cap (h : Slots G w l b g) (x : V) : mult l g x < 2*rate x w := by
  apply Nat.lt_of_not_ge; intro n
  obtain ⟨s,d,m,q⟩ := fiber_take l h.distinct (fun a => g a = x) _ n
  exact h.locked s d (fun i j => (q i j).1)
    (by unfold rate at m; split at m <;> omega) (at_site h s q m)

theorem unique_boost (h : Slots G w l b g)
    (m : rate x w ≤ mult l g x) (n : rate y w ≤ mult l g y) : x = y := by
  apply Classical.byContradiction; intro ne
  obtain ⟨s,d,i,u⟩ := fiber_take l h.distinct (fun a => g a = x) _ m
  obtain ⟨t,k,j,v⟩ := fiber_take l h.distinct (fun a => g a = y) _ n
  have nd : (s++t).Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨d,k,fun a p c q e => ne ((u a p).2.symm.trans ((congrArg g e).trans (v c q).2))⟩
  have ax := at_site h s u (n := 1) (by omega)
  have ay := at_site h t v (n := 1) (by omega)
  apply h.locked (s++t) nd
  · intro a p; rcases List.mem_append.mp p with p|p
    · exact (u a p).1
    exact (v a p).1
  · rw [List.length_append,i,j]; unfold rate; split <;> split <;> decide
  rw [pool_append]; exact combine ax ay

theorem five_paths (h : Slots G w l b g) (e : α → Nat) (fee : Board V) (exc : V)
    (cap : ∀ a ∈ l, e a ≤ 1)
    (cover : ∀ a ∈ l, 0 < e a → g a ≠ w → g a ≠ exc → fee (g a) = 0 →
      ∃ j ∈ l, a ≠ j ∧ g j = g a) :
    total l e ≤ mass G fee + 4 := by
  let f := fun a => single (g a) (e a)
  let D := fun i => total l (fun a => f a i)
  let boost := fun i => ind (rate i w ≤ mult l g i)
  have s : total l e = mass G D := by
    have m : e = fun a => total G.verts (f a) := by
      funext a; exact (mass_single G _ _).symm
    conv => lhs; arg 2; rw [m]
    exact swap_total l G.verts f
  have k : mass G boost ≤ 1 := by
    apply unique_weight _ G.nodup
    · intro i _; unfold boost ind; split <;> decide
    intro i _ j _ a c
    unfold boost ind at a c
    split at a <;> split at c <;> try omega
    exact unique_boost h (by assumption) (by assumption)
  have per : ∀ i, D i ≤ fee i + single exc 1 i + 3 * boost i := by
    intro i
    have m : D i ≤ mult l g i := by
      apply total_le_total; intro a q; have := cap a q
      by_cases z : g a = i
      · simp [f,single,z,ind,this]
      simp [f,single,ind,z,Ne.symm z]
    have bnd := slot_cap h i
    have small : rate i w ≤ 2 := by unfold rate; split <;> decide
    unfold boost ind
    split
    · omega
    next low =>
      by_cases z : i = exc
      · simp [single,z] at *; omega
      by_cases a : fee i = 0
      · have zero : D i = 0 := by
          apply total_zero_of_all_zero
          intro x p
          by_cases j : g x = i
          · subst i
            by_cases r0 : e x = 0
            · simp [f,single,r0]
            have nw : g x ≠ w := by
              intro eq
              have r1 : rate (g x) w = 1 := by simp [rate,eq]
              have j1 : f x (g x) ≤ D (g x) := le_total_of_mem (f := fun a => f a (g x)) p
              rw [show f x (g x) = e x by simp [f,single]] at j1
              omega
            obtain ⟨y,q,ne,eq⟩ := cover x p (by omega) nw z a
            have two : 2 ≤ mult l g (g x) := by
              let F := fun j => single x 1 j + single y 1 j
              have eqF : total l F = 2 := by
                unfold F; rw [total_add]
                unfold single; rw [total_ite_eq h.distinct p,total_ite_eq h.distinct q]
              rw [← eqF]
              apply total_le_total
              intro j _
              by_cases jx : j = x
              · subst j; simp [F,single,ne,ind]
              by_cases jy : j = y
              · subst j; simp [F,single,jx,eq,ind]
              simp [F,single,jx,jy]
            omega
          simp [f,single,Ne.symm j]
        omega
      omega
  have big : mass G D ≤ mass G (fun i => (fee i + single exc 1 i) + 3*boost i) :=
    mass_mono G per
  have se : total G.verts (single exc 1) = 1 := mass_single _ _ _
  unfold mass at big s k ⊢
  rw [total_add,total_add,total_scale_left] at big; omega
end ThreeOrder
