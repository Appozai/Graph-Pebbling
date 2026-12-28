import OrderStar
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

namespace Star
variable (s : Star G r C)

theorem close {D : Board V} (d : Delivers G D s.mid 4) : Solves G D r :=
  forward (forward d s.down (b := 2) (by decide)) s.out (by decide)

theorem pivot (h : 3 ≤ s.units) : Solves G (addBoard s.stock (single s.mid 1)) r :=
  s.close (combine (s.cash (k := 3) h).get (show Delivers G (single s.mid 1) s.mid 1 from
    ⟨_,.refl _,by simp [single]⟩))

theorem gate_unit (h : 2 ≤ s.units) : Buy G s.stock s.gate 1 4 :=
  (s.cash (k := 2) h).send s.down (by decide)

theorem gate_hit (h : 2 ≤ s.units) : Solves G (addBoard s.stock (single s.gate 1)) r :=
  forward (combine (s.gate_unit h).get (show Delivers G (single s.gate 1) s.gate 1 from
    ⟨_,.refl _,by simp [single]⟩)) s.out (by decide)

theorem cut_leaf (a : x ∈ s.kids) :
    ∃ D, s.stock = addBoard D (single x (C x)) ∧
      ∀ k, k + pairs C x ≤ s.units → Delivers G D s.mid k := by
  obtain ⟨u,v⟩ := List.nodup_cons.mp s.distinct
  refine ⟨clip (s.mid::s.kids.erase x) C,?_,?_⟩
  · unfold stock nodes; rw [clip_cons C u,clip_site v a C,clip_cons C
      (show s.mid ∉ s.kids.erase x from fun m => u (List.mem_of_mem_erase m))]
    funext i; unfold addBoard; omega
  intro k h
  have d := List.nodup_cons.mpr
    (show s.mid ∉ s.kids.erase x ∧ (s.kids.erase x).Nodup from
      ⟨fun m => u (List.mem_of_mem_erase m),v.erase x⟩)
  apply Buy.get (n := 2*k)
  apply gather d (fun i m => s.edges i (List.mem_of_mem_erase m))
  unfold units unitsAt at h; rw [take_site v a (pairs C)] at h
  unfold unitsAt; omega

theorem odd_hit (h : 3 ≤ s.units) (a : x ∈ s.kids) (o : odd C x = 1) :
    Solves G (addBoard s.stock (single x 1)) r := by
  obtain ⟨D,e,f⟩ := s.cut_leaf a
  have p : pairs C x ≤ s.units := by
    have := le_total_of_mem (f := pairs C) a
    unfold units unitsAt; omega
  have g := f (3-pairs C x) (by omega)
  have k : 2*(pairs C x+1) ≤ addBoard (single x (C x)) (single x 1) x := by
    simp [addBoard,single,pairs]; unfold odd at o; omega
  have u := forward (show Delivers G (addBoard (single x (C x)) (single x 1)) x
      (2*(pairs C x+1)) from ⟨_,.refl _,k⟩) (s.edges x a) (b := pairs C x+1) (by omega)
  have w := combine g u
  have c := s.cap
  change s.units ≤ 3 at c
  rw [show 3-pairs C x+(pairs C x+1) = 4 by omega] at w
  have eq : addBoard s.stock (single x 1) =
      addBoard D (addBoard (single x (C x)) (single x 1)) := by
    rw [e]; funext i; simp [addBoard,Nat.add_assoc]
  rw [eq]; exact s.close w

theorem source (pos : 0 < s.shape.excess) :
    ∃ x ∈ s.kids, Delivers G s.stock x 4 := by
  by_cases z : ∃ x ∈ s.kids, 4 ≤ C x
  · obtain ⟨x,h,k⟩ := z
    exact ⟨x,h,_,.refl _,by simp [stock,nodes,clip,h,k]⟩
  have small : ∀ x ∈ s.kids, C x ≤ 3 := by
    intro x h; apply Nat.le_of_not_lt; intro k; exact z ⟨x,h,k⟩
  have t : ∃ x ∈ s.kids, C x = 3 := by
    apply Classical.byContradiction; intro no
    have j : total s.kids C = total s.kids (fun _ => 2) := by
      apply total_congr; intro i m; have := small i m; have := s.keep i m
      have n : C i ≠ 3 := fun e => no ⟨i,m,e⟩
      omega
    have b : s.shape.load = C s.mid + s.kids.length*2 := by
      rw [← s.mass_eq]; unfold stock nodes; rw [clip_mass G s.distinct,total_cons,j,total_const]
    have a := s.shape.classification.2.1 pos
    have u : s.shape.size = 1+s.kids.length+1 := by
      unfold Shape.size; simp [a.1]; rfl
    have m : 1 ≤ s.kids.length := a.2.1
    have c := s.cap; unfold unitsAt at c
    have d := s.shape_data.2
    unfold Shape.excess at pos; omega
  obtain ⟨x,h,e⟩ := t
  have k : 3 ≤ s.units := by
    apply Nat.le_of_not_lt; intro j
    have a := s.shape.classification.2.2.1 pos (show s.shape.units ≤ 2 from Nat.le_of_lt_succ j)
    have b : s.kids.length = 1 := a.2.2.1
    have l : C s.mid = 0 := a.1
    have m : total s.kids C ≤ total s.kids (fun _ => 3) := total_le_total small
    rw [total_const,b] at m
    have o := s.mass_eq
    unfold stock nodes at o; rw [clip_mass G s.distinct,total_cons] at o
    omega
  obtain ⟨D,p,q⟩ := s.cut_leaf h
  have g := forward (q 2 (by simp [pairs,e]; omega)) (G.symm (s.edges x h)) (b := 1) (by decide)
  refine ⟨x,h,?_⟩
  rw [p]
  exact combine g (show Delivers G (single x (C x)) x 3 from ⟨_,.refl _,by simp [single,e]⟩)

theorem large_hit (big : 4 ≤ s.shape.excess) (m : x ∈ s.kids) :
    Solves G (addBoard s.stock (single x 1)) r := by
  obtain ⟨c,b,o,_⟩ := s.shape.classification.2.2.2.1 big
  have un : 3 ≤ s.units := by change 3 ≤ s.shape.units; unfold Shape.units; omega
  apply s.odd_hit un m
  have d := (List.nodup_cons.mp s.distinct).2
  have j : total s.kids (odd C) = s.kids.length := o
  have k : total (s.kids.erase x) (odd C) ≤ total (s.kids.erase x) (fun _ => 1) :=
    total_le_total (by intro i _; unfold odd; omega)
  rw [take_site d m] at j
  rw [total_const,List.length_erase_of_mem m] at k
  have := List.length_pos_of_mem m
  unfold odd at *; omega

theorem borrow (big : 4 ≤ s.shape.excess) (m : x ∈ s.kids) (edge : G.adj y x) :
    Solves G (addBoard s.stock (single y 2)) r :=
  feed (forward (show Delivers G (single y 2) y 2 from ⟨_,.refl _,by simp [single]⟩)
    edge (by decide)) (s.large_hit big m)

theorem no_pair (q : Quiet G r C) (h : 3 ≤ s.units)
    (a : y ∉ s.nodes) (b : 2 ≤ C y) : ¬G.adj y s.mid := by
  intro e
  have f : Buy G (clip [y] C) y 2 2 := at_pile (by simp [clip,b]) (by decide)
  have j := (s.cash (k := 3) h).join (f.send e (i := 1) (by decide))
  have k := (j.send s.down (i := 2) (by decide)).send s.out (i := 1) (by decide)
  exact q.ban (k.mono (clip_separate (L := s.nodes)
    (by intro i m; simp; intro u; exact a (u ▸ m)) C) (by decide))

theorem no_gate (t : Star G r C) (q : Quiet G r C) (h : 2 ≤ s.units) (j : 2 ≤ t.units)
    (sep : ∀ i ∈ s.nodes, i ∉ t.nodes) : ¬G.adj t.mid s.gate := by
  intro e
  have f := (t.cash (k := 2) j).send e (i := 1) (by decide)
  have k := ((s.gate_unit h).join f).send s.out (i := 1) (by decide)
  exact q.ban (k.mono (clip_separate sep C) (by decide))

theorem gate_empty (q : Quiet G r C) (h : 2 ≤ s.units)
    (sep : s.gate ∉ s.nodes) : C s.gate = 0 := by
  apply Nat.eq_zero_of_not_pos; intro k
  have f : Buy G (clip [s.gate] C) s.gate 1 1 := at_pile (by simp [clip]; omega) (by decide)
  have j := ((s.gate_unit h).join f).send s.out (i := 1) (by decide)
  exact q.ban (j.mono (clip_separate (L := s.nodes)
    (by intro i m; simp; intro u; exact sep (u ▸ m)) C) (by decide))

theorem adjacent_hit (t : Star G r C) (h : 3 ≤ s.units) (j : 2 ≤ t.units)
    (e : G.adj t.mid s.mid) : Solves G (addBoard s.stock t.stock) r :=
  feed ((t.cash (k := 2) j).send e (i := 1) (by decide)).get (s.pivot h)
end Star
end ThreeOrder
