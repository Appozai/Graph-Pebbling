import OrderEnd
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

def clip (L : List V) (C : Board V) : Board V := fun i => if i ∈ L then C i else 0
def pairs (C : Board V) (i : V) := C i / 2
def odd (C : Board V) (i : V) := C i % 2

theorem clipped (L : List V) (C : Board V) : leBoard (clip L C) C := by
  intro i; unfold clip; split <;> omega

theorem clip_cons {L : List V} (C : Board V) (a : x ∉ L) :
    clip (x::L) C = addBoard (single x (C x)) (clip L C) := by
  funext i
  by_cases h : i = x
  · subst i; simp [clip,addBoard,single,a]
  simp [clip,addBoard,single,h]

theorem clip_mass (G : Graph V) {L : List V} (d : L.Nodup) (C : Board V) :
    mass G (clip L C) = total L C := by
  induction L with
  | nil => exact total_zero_of_all_zero (by intro i _; simp [clip])
  | cons x t ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    rw [clip_cons C a,mass_add,mass_single,ih b,total_cons]

theorem take_site {L : List V} (d : L.Nodup) (h : x ∈ L) (f : Board V) :
    total L f = f x + total (L.erase x) f := by
  apply total_nodup_perm_eq _ (x::L.erase x) d
  · simp [List.Nodup.mem_erase_iff d,d.erase x]
  intro i; simp only [List.mem_cons,List.Nodup.mem_erase_iff d]
  by_cases e : i = x <;> simp [e,h]

theorem clip_site {L : List V} (d : L.Nodup) (h : x ∈ L) (C : Board V) :
    clip L C = addBoard (single x (C x)) (clip (L.erase x) C) := by
  funext i; simp only [clip,addBoard,single,List.Nodup.mem_erase_iff d]
  by_cases e : i = x <;> simp [e,h]

theorem clip_separate {L T : List V} (d : ∀ i ∈ L, i ∉ T) (C : Board V) :
    leBoard (addBoard (clip L C) (clip T C)) C := by
  intro i
  by_cases h : i ∈ L
  · simp [clip,addBoard,h,d i h]
  simpa [clip,addBoard,h] using clipped T C i

/-- A source can deliver k at price at most n, with all stock
accounted for before any moves. -/
def Buy (G : Graph V) (A : Board V) (w : V) (k n : Nat) :=
  ∃ B, leBoard B A ∧ mass G B ≤ n ∧ Delivers G B w k

theorem at_pile {k n : Nat} (h : k ≤ A x) (p : k ≤ n) : Buy G A x k n := by
  refine ⟨single x k,?_,by rw [mass_single]; exact p,_,.refl _,by simp [single]⟩
  intro i; by_cases e : i = x <;> simp [single,e,h]

omit [DecidableEq V] in
theorem Buy.mono {k n m : Nat} (h : Buy G A x k n) (sub : leBoard A B) (p : n ≤ m) :
    Buy G B x k m := by
  obtain ⟨X,a,b,c⟩ := h
  exact ⟨X,leBoard_trans a sub,Nat.le_trans b p,c⟩

theorem Buy.join {k n i j : Nat} (h : Buy G A x k n) (g : Buy G B x i j) :
    Buy G (addBoard A B) x (k+i) (n+j) := by
  obtain ⟨X,a,b,c⟩ := h
  obtain ⟨Y,u,v,w⟩ := g
  exact ⟨addBoard X Y,fun i => Nat.add_le_add (a i) (u i),
    by rw [mass_add]; omega,combine c w⟩

theorem Buy.send {k n i : Nat} (h : Buy G A x k n) (edge : G.adj x y) (c : 2*i ≤ k) :
    Buy G A y i n := by
  obtain ⟨X,a,b,p⟩ := h
  exact ⟨X,a,b,forward p edge c⟩

omit [DecidableEq V] in
theorem Buy.get {k n : Nat} (h : Buy G A x k n) : Delivers G A x k := by
  obtain ⟨X,a,b,p⟩ := h
  exact delivers_mono G a p

omit [DecidableEq V] in
theorem Quiet.ban (q : Quiet G r C) (b : Buy G C r 1 8) : False := by
  obtain ⟨X,a,m,h⟩ := b
  exact q X a m h

theorem harvest {L : List V} (d : L.Nodup) (adj : ∀ i ∈ L, G.adj i x)
    (C : Board V) {k : Nat} (h : k ≤ total L (pairs C)) :
    Buy G (clip L C) x k (2*k) := by
  induction L generalizing k with
  | nil =>
    simp at h; subst k; exact at_pile (Nat.zero_le _) (by decide)
  | cons a t ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    rw [total_cons] at h
    let i := min k (pairs C a)
    have m : 2*i ≤ C a := by unfold i pairs; omega
    have s : Buy G (single a (C a)) a (2*i) (2*i) := at_pile (by simp [single,m]) (by omega)
    have l := s.send (adj a (.head _)) (i := i) (by omega)
    have j := ih v (fun b w => adj b (.tail _ w)) (k := k-i) (by unfold i; omega)
    have e : i + (k-i) = k := by unfold i; omega
    have t1 := l.join j
    rw [e,← Nat.mul_add,e] at t1
    rw [clip_cons C u]; exact t1

def unitsAt (C : Board V) (x : V) (L : List V) := C x + total L (pairs C)

theorem gather {L : List V} (d : (x::L).Nodup) (adj : ∀ i ∈ L, G.adj i x)
    (C : Board V) {k : Nat} (h : k ≤ unitsAt C x L) :
    Buy G (clip (x::L) C) x k (2*k) := by
  obtain ⟨u,v⟩ := List.nodup_cons.mp d
  let i := min k (C x)
  have s : Buy G (single x (C x)) x i (2*i) := at_pile (by simp [single,i]; omega) (by omega)
  have j := harvest v adj C (k := k-i) (by unfold i; unfold unitsAt at h; omega)
  have e : i + (k-i) = k := by unfold i; omega
  have t1 := s.join j
  rw [e,← Nat.mul_add,e] at t1
  rw [clip_cons C u]; exact t1

structure Star (G : Graph V) (r : V) (C : Board V) where
  mid : V
  gate : V
  kids : List V
  distinct : (mid::kids).Nodup
  edges : ∀ i ∈ kids, G.adj i mid
  keep : ∀ i ∈ kids, 2 ≤ C i
  down : G.adj mid gate
  out : G.adj gate r
  cap : unitsAt C mid kids ≤ 3

variable (s : Star G r C)
def Star.nodes := s.mid::s.kids
def Star.stock := clip s.nodes C
def Star.units := unitsAt C s.mid s.kids
theorem Star.cash {k : Nat} (h : k ≤ s.units) :
    Buy G s.stock s.mid k (2*k) := gather s.distinct s.edges C h

theorem quiet_cap (q : Quiet G r C) {L : List V} (d : (x::L).Nodup)
    (adj : ∀ i ∈ L, G.adj i x) (a : G.adj x y) (b : G.adj y r) :
    unitsAt C x L ≤ 3 := by
  apply Nat.le_of_not_lt; intro n
  have j := ((gather d adj C (k := 4) n).send a (i := 2) (by decide)).send b (i := 1) (by decide)
  exact q.ban (j.mono (clipped _ _) (by decide))

omit [DecidableEq V] in
theorem Star.shape_data : total s.kids (odd C) ≤ s.kids.length ∧
    s.kids.length ≤ total s.kids (pairs C) := by
  have a : total s.kids (odd C) ≤ total s.kids (fun _ => 1) :=
    total_le_total (by intro i _; unfold odd; omega)
  have b : total s.kids (fun _ => 1) ≤ total s.kids (pairs C) :=
    total_le_total (by intro i h; have := s.keep _ h; unfold pairs; omega)
  rw [total_const,Nat.mul_one] at a b
  exact ⟨a,b⟩

def Star.shape : Shape :=
  ⟨C s.mid,total s.kids (pairs C),s.kids.length,total s.kids (odd C),
    s.shape_data.1,s.shape_data.2,by
      intro z; have e := List.eq_nil_of_length_eq_zero z; rw [e]; rfl,s.cap⟩

theorem Star.mass_eq : mass G s.stock = s.shape.load := by
  have t : total s.kids C = total s.kids (fun i => 2*pairs C i + odd C i) :=
    total_congr (by intro i _; unfold pairs odd; omega)
  unfold Star.stock Star.nodes
  rw [clip_mass G s.distinct,total_cons,t,total_add,total_scale_left]
  simp [Star.shape,Shape.load,Nat.add_assoc]
end ThreeOrder
