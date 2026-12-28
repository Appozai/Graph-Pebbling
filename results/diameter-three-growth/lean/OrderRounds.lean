import OrderPeel
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {α : Type} {S : List V} {l t : Parts G r}

theorem perm_sum {l t : List α} (h : l.Perm t) (f : α → Nat) : total l f = total t f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

theorem select_parts {l t : List α} (d : t.Nodup) (sub : t ⊆ l) :
    ∃ z, l.Perm (t++z) := by
  induction t generalizing l with
  | nil => exact ⟨l,by simp⟩
  | cons a t ih =>
    obtain ⟨n,b⟩ := List.nodup_cons.mp d
    have p := List.perm_cons_erase (show a ∈ l from sub (.head _))
    obtain ⟨z,h⟩ := ih (l := l.erase a) b (by
      intro x m
      have j := p.mem_iff.mp (sub (.tail _ m))
      rcases List.mem_cons.mp j with j|j
      · exact (n (j ▸ m)).elim
      exact j)
    exact ⟨z,p.trans (h.cons a)⟩

theorem purse_perm (u : l.Perm t) : purse l = purse t := by
  funext i; exact perm_sum u (fun p => p.funds i)

theorem append_paid (E F : Events G r) :
    paid (E++F) = addBoard (paid E) (paid F) := pool_append _ _ _

theorem append_removed (E F : Events G r) :
    removed (E++F) = removed E ++ removed F := by simp [removed]

def Lock (n : Nat) (l : Parts G r) := ∀ t : Parts G r, t.Nodup → t ⊆ l →
  t.length ≤ n → ¬Solves G (purse t) r

def Ones (l : Parts G r) := ∀ p ∈ l, p.cost ≤ 1 ∧ (0 < p.cost → p.units ≤ 2)

theorem cull (j : Round) (ne : j ≠ .external) (l : Parts G r) (low : j = .five → Ones l) :
    ∃ E t, l.Perm (removed E ++ t) ∧ (∀ e ∈ E, e.phase = j) ∧
    paid E = purse (removed E) ∧ Lock j.limit t := by
  induction eq : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases h : ∃ u : Parts G r, u.Nodup ∧ u ⊆ l ∧ u.length ≤ j.limit ∧ Solves G (purse u) r
    · obtain ⟨u,d,s,b,w⟩ := h
      have pos : 0 < u.length := by
        obtain ⟨X,a,m⟩ := w
        have c := reach_mass_le G a
        have k : X r ≤ mass G X := le_total_of_mem (G.complete r)
        cases u with
        | nil =>
          have y : mass G (purse ([] : Parts G r)) = 0 :=
            total_zero_of_all_zero (by intro _ _; rfl)
          omega
        | cons => simp
      obtain ⟨z,p⟩ := select_parts d s
      have sm : z.length < n := by have := p.length_eq; rw [List.length_append] at this; omega
      obtain ⟨E,t,g,m,a,k⟩ := ih _ sm z
        (fun e x i => low e x (p.mem_iff.mpr (List.mem_append_right _ i))) rfl
      have zero : mass G (fun _ => 0) = j.extra := by simp [mass,total_const,Round.extra,ne]
      let e : Event G r := ⟨j,u,b,fun _ => 0,zero,w,fun z => (ne z).elim,
        fun e x i => (low e x (s i)).1⟩
      have m1 : removed (e::E) = u ++ removed E := by simp [removed,e]
      refine ⟨e::E,t,?_,?_,?_,k⟩
      · rw [m1,List.append_assoc]; exact p.trans (g.append_left _)
      · intro v i; rcases List.mem_cons.mp i with i|i
        · subst v; rfl
        exact m v i
      rw [m1,purse_append,← a]; rfl
    exact ⟨[],l,by simp [removed],by simp,rfl,fun t a b c d => h ⟨t,a,b,c,d⟩⟩

theorem Trace.extend {E F : Events G r} (h : Trace G r C S E l)
    (p : l.Perm (removed F ++ t)) (a : paid F = purse (removed F)) :
    Trace G r C S (E++F) t := by
  have u : (removed E ++ l).Perm (removed (E++F) ++ t) := by
    rw [append_removed,List.append_assoc]; exact p.append_left _
  have k := List.Perm.flatMap_right Packet.sites u
  refine ⟨k.nodup h.nd,fun i => k.mem_iff.symm.trans (h.mem i),?_⟩
  rw [append_paid,a,← h.cash,purse_perm p,purse_append]
  funext i; simp [addBoard,Nat.add_assoc]

/-- At each stage the entire remaining list is kept. The order of
independent packets has no effect on stock or prohibitions. -/
structure Scene (G : Graph V) (r : V) (C : Board V) where
  first : Events G r
  second : Events G r
  third : Events G r
  last : Events G r
  live : Parts G r
  trace : Trace G r C (G.verts.erase r) (first++second++third++last) live
  ph1 : ∀ e ∈ first, e.phase = .external
  ph2 : ∀ e ∈ second, e.phase = .adjacent
  ph3 : ∀ e ∈ third, e.phase = .three
  ph4 : ∀ e ∈ last, e.phase = .five
  shield : Shield (removed second ++ (removed third ++ (removed last ++ live)))
  lock2 : Lock 2 (removed third ++ (removed last ++ live))
  lock3 : Lock 3 live
  lock5 : Ones live → Lock 5 live
  late : ¬Ones live → last = []

theorem lock_sub {n : Nat} (k : Lock n l) (s : t ⊆ l) : Lock n t :=
  fun u d a => k u d (fun _ i => s (a i))

theorem lock_perm {n : Nat} (k : Lock n l) (s : l.Perm t) : Lock n t :=
  lock_sub k (fun _ i => s.mem_iff.mpr i)

theorem scene (d : Short G) (q : Quiet G r C) : Nonempty (Scene G r C) := by
  obtain ⟨E,l,h,m,b⟩ := peel q (full_free d C r)
  obtain ⟨F,t,p,n,a,k⟩ := cull .adjacent (by decide) l (by simp)
  obtain ⟨H,v,i,o,c,j⟩ := cull .three (by decide) t (by simp)
  have endgame : ∃ J w, v.Perm (removed J ++ w) ∧ (∀ e ∈ J, e.phase = .five) ∧
      paid J = purse (removed J) ∧ (Ones w → Lock 5 w) ∧ (¬Ones w → J = []) := by
    by_cases u : Ones v
    · obtain ⟨J,w,g,e,f,z⟩ := cull .five (by decide) v (fun _ => u)
      exact ⟨J,w,g,e,f,fun _ => z,fun y =>
        (y (fun x s => u x (g.mem_iff.mpr (List.mem_append_right _ s)))).elim⟩
    exact ⟨[],v,by simp [removed],by simp,rfl,fun z => (u z).elim,fun _ => rfl⟩
  obtain ⟨J,w,g,e,f,z,y⟩ := endgame
  have t1 := i.trans (g.append_left (removed H))
  have l1 := p.trans (t1.append_left (removed F))
  refine ⟨E,F,H,J,w,((h.extend p a).extend i c).extend g f,m,n,o,e,?_,
    lock_perm k t1,lock_sub (lock_perm j g) (fun _ i => List.mem_append_right _ i),z,y⟩
  intro D s reg x u v w1 p1 a1 b1
  exact b s reg (l1.mem_iff.mpr x) u v w1 p1 (l1.mem_iff.mpr a1) b1
end ThreeOrder
