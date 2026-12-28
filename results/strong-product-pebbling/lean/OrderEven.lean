import OrderLarge
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {p : Packet G r}
namespace Packet

def Good (p : Packet G r) := ∀ x ∈ p.sites, Solves G (addBoard p.funds (single x 1)) r

theorem odd_rule (s : Star G r C) (h : 3 ≤ s.units) (j : x ∈ s.sites)
    (n : ¬Solves G (addBoard s.stock (single x 1)) r) :
    x ∈ s.kids ∧ odd C x = 0 := by
  rcases s.site_mem.mp j with u|⟨u,e⟩
  · rcases List.mem_cons.mp u with v|v
    · subst x; exact (n (s.pivot h)).elim
    exact ⟨v,by
      have a : odd C x ≠ 1 := fun o => n (s.odd_hit h v o)
      unfold odd at *; omega⟩
  subst x; exact (n (s.gate_hit u)).elim

theorem even_unique (a : 0 < p.cost) (h : 3 ≤ p.units)
    (i : x ∈ p.sites) (n : ¬Solves G (addBoard p.funds (single x 1)) r)
    (j : y ∈ p.sites) (m : ¬Solves G (addBoard p.funds (single y 1)) r) : x = y := by
  obtain ⟨D,s,k,rfl⟩ := active_star (active a)
  obtain ⟨u,v⟩ := odd_rule s h i n
  obtain ⟨w,z⟩ := odd_rule s h j m
  rw [tree_cost] at a
  have b : s.kids.length ≤ total s.kids (odd D) + 1 := (s.shape.classification.2.1 a).2.2
  apply Classical.byContradiction; intro ne
  have d := (List.nodup_cons.mp s.distinct).2
  have g := (List.Nodup.mem_erase_iff d).mpr ⟨Ne.symm ne,w⟩
  rw [take_site d u,take_site (d.erase x) g,v,z] at b
  have l := List.length_pos_of_mem g
  have f : total ((s.kids.erase x).erase y) (odd D) ≤
      total ((s.kids.erase x).erase y) (fun _ => 1) :=
    total_le_total (by intro i _; unfold odd; omega)
  rw [total_const,List.length_erase_of_mem g,List.length_erase_of_mem u] at f
  rw [List.length_erase_of_mem u] at l
  omega

theorem exception_site (a : 0 < p.cost) (h : 3 ≤ p.units) :
    ∃ x, ∀ y ∈ p.sites, ¬Solves G (addBoard p.funds (single y 1)) r → y = x := by
  by_cases k : ∃ x ∈ p.sites, ¬Solves G (addBoard p.funds (single x 1)) r
  · obtain ⟨x,j,n⟩ := k
    exact ⟨x,fun y i m => even_unique a h i m j n⟩
  exact ⟨r,fun y i m => (k ⟨y,i,m⟩).elim⟩

theorem singleton_stock (s : Star G r C) (a : s.shape.l = 1) (b : s.shape.c = 0)
    (i : x ∈ s.kids) : s.stock = single x s.shape.load := by
  have k : s.kids = [x] := by
    have t : s.kids.length = 1 := a
    generalize s.kids = l at t i ⊢
    cases l with
    | nil => simp at t
    | cons j l =>
      simp at t; subst l; simp at i; subst j; rfl
  have nd := (List.nodup_cons.mp s.distinct).1
  have m := s.mass_eq
  change C s.mid = 0 at b
  unfold Star.stock Star.nodes at m ⊢
  rw [clip_cons C nd,b,k,mass_add,mass_single,clip_mass G (by simp)] at m
  simp at m
  rw [clip_cons C nd,b,k,clip_cons C (by simp),m]
  funext i; simp [addBoard,single,clip]

theorem six (a : 3 ≤ p.cost) (n : ¬Good p) (i : x ∈ p.kids) :
    Delivers G p.funds x 6 ∧ p.funds = single x 6 := by
  obtain ⟨D,s,h,rfl⟩ := active_star (active (p := p) (by omega))
  have u : 3 ≤ s.units := Nat.le_of_eq (high (p := tree s h) (by omega)).symm
  rw [tree_cost] at a
  have even : s.shape.o < s.shape.l := by
    apply Nat.lt_of_not_ge; intro b
    apply n
    intro y j; apply Classical.byContradiction; intro v
    obtain ⟨e,f⟩ := odd_rule s u j v
    have d := (List.nodup_cons.mp s.distinct).2
    change s.kids.length ≤ total s.kids (odd D) at b
    rw [take_site d e,f] at b
    have k : total (s.kids.erase y) (odd D) ≤ total (s.kids.erase y) (fun _ => 1) :=
      total_le_total (by intro z _; unfold odd; omega)
    rw [total_const,List.length_erase_of_mem e] at k
    have := List.length_pos_of_mem e; omega
  obtain ⟨c,_,l,_,load,_⟩ := s.shape.classification.2.2.2.2 a even
  change Delivers G s.stock x 6 ∧ s.stock = single x 6
  rw [singleton_stock s l c i,load]
  exact ⟨⟨_,.refl _,by simp [single]⟩,rfl⟩

theorem five (a : 0 < p.cost) (h : p.units ≤ 2) :
    p.cost = 1 ∧ ∃ x ∈ p.kids, p.funds = single x 5 ∧ G.adj x p.head ∧ p.kids = [x] := by
  obtain ⟨D,s,g,rfl⟩ := active_star (active a)
  rw [tree_cost] at a ⊢
  obtain ⟨c,_,l,_,load,e⟩ := s.shape.classification.2.2.1 a h
  obtain ⟨x,i,_⟩ := s.source a
  have k : s.kids = [x] := by
    have t : s.kids.length = 1 := l
    generalize s.kids = L at t i ⊢
    cases L with
    | nil => simp at t
    | cons j L => simp at t; subst L; simp at i; subst j; rfl
  exact ⟨e,x,i,(singleton_stock s l c i).trans (by rw [load]),s.edges x i,k⟩
end Packet
end ThreeOrder
