import OrderMiddle
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

theorem pile (G : Graph V) (x : V) (n : Nat) : Delivers G (single x n) x n :=
  ⟨_,.refl _,by simp [single]⟩

namespace Scene
variable (s : Scene G r C) {p a t : Packet G r} {f : V}

structure FivePivot (s : Scene G r C) (p : Packet G r) (f : V) : Prop where
  ones : Ones s.live
  loc : p ∈ s.live
  pos : 0 < p.cost
  kid : f ∈ p.kids
  five : p.funds = single f 5
  adj : G.adj f p.head
  only : p.kids = [f]

variable {s} (h : FivePivot s p f)
namespace FivePivot
include h

theorem exceptions (q : Quiet G r C) : ∃ exc, ∀ a ∈ s.all, p ≠ a →
    ∀ x ∈ a.kids, G.adj x p.head → x = exc := by
  by_cases m : ∃ a ∈ s.all, p ≠ a ∧ ∃ x ∈ a.kids, G.adj x p.head
  · obtain ⟨a,i,d,x,k,e⟩ := m
    refine ⟨x,?_⟩
    intro b j c y l u
    apply Classical.byContradiction; intro n
    have xf : x ≠ f := fun z => d (s.unique (s.live_all h.loc) i (p.kid_in h.kid)
      (z ▸ a.kid_in k))
    have yf : y ≠ f := fun z => c (s.unique (s.live_all h.loc) j (p.kid_in h.kid)
      (z ▸ b.kid_in l))
    have fx : 2 ≤ C x := Nat.le_trans (a.kid_stock k) (s.bound i x)
    have fy : 2 ≤ C y := Nat.le_trans (b.kid_stock l) (s.bound j y)
    have ff := s.bound (s.live_all h.loc) f
    rw [h.five] at ff; simp [single] at ff
    have sub : leBoard (addBoard (single f 4) (addBoard (single x 2) (single y 2))) C := by
      intro z
      by_cases a : z = f
      · subst z; simp [single,addBoard,Ne.symm xf,Ne.symm yf]; omega
      by_cases b : z = x
      · subst z; simp [single,addBoard,a,Ne.symm n,fx]
      by_cases c : z = y
      · subst z; simp [single,addBoard,a,b,fy]
      simp [addBoard,single,a,b,c]
    have win := combine (forward (pile G f 4) h.adj (b := 2) (by decide))
      (combine (forward (pile G x 2) e (b := 1) (by decide))
        (forward (pile G y 2) u (b := 1) (by decide)))
    exact q _ sub (by simp [mass_add,mass_single]) (Packet.close (Packet.active h.pos) win)
  exact ⟨r,fun a i d x j e => (m ⟨a,i,d,x,j,e⟩).elim⟩

noncomputable def chips (p : Packet G r) (f : V) (a : Packet G r) :=
  if a = p then single f 1 else a.funds
noncomputable def weight (p : Packet G r) (a : Packet G r) :=
  if a = p then 0 else a.cost
def Uses (p : Packet G r) (a : Packet G r) :=
  0 < a.cost ∨ (0 < mass G a.funds ∧ G.adj a.head p.head)
noncomputable def entries (s : Scene G r C) (p : Packet G r) :=
  s.live.filter fun a => decide (Uses p a)

omit h in
theorem mem : a ∈ entries s p ↔ a ∈ s.live ∧ Uses p a := by simp [entries]

theorem value : total s.live Packet.cost = 1 + total (entries s p) (weight p) := by
  have j := perm_sum (List.perm_cons_erase h.loc) Packet.cost
  have k := perm_sum (List.perm_cons_erase h.loc) (weight p)
  have v : p.cost = 1 := (Packet.five h.pos ((h.ones p h.loc).2 h.pos)).1
  have m : total (s.live.erase p) (weight p) = total (s.live.erase p) Packet.cost :=
    total_congr (by intro a i; simp [weight,((List.Nodup.mem_erase_iff s.live_nd).mp i).1])
  have t : total s.live (weight p) = total (entries s p) (weight p) := by
    unfold entries
    generalize s.live = L
    induction L with
    | nil => rfl
    | cons a l ih =>
      by_cases u : Uses p a
      · simp [u,ih]
      have z : a.cost = 0 := Nat.eq_zero_of_not_pos (fun w => u (.inl w))
      simp [u,weight,z] at ih ⊢; exact ih
  rw [← t,k,j,total_cons,total_cons,m,v]
  simp [weight]

theorem locked (l : Parts G r) (nd : l.Nodup)
    (sub : ∀ a ∈ l, a ∈ entries s p) (len : l.length ≤ 4) :
    ¬Delivers G (pool (chips p f) l) p.head 2 := by
  intro hit
  have win := Packet.close (Packet.active h.pos)
    (combine (forward (pile G f 4) h.adj (b := 2) (by decide)) hit)
  have le : leBoard (addBoard (single f 4) (pool (chips p f) l)) (purse (p::l.erase p)) := by
    intro i
    have t : total (l.erase p) (fun a => chips p f a i) =
        total (l.erase p) (fun a => a.funds i) :=
      total_congr (by intro a j; simp [chips,((List.Nodup.mem_erase_iff nd).mp j).1])
    change single f 4 i + total l (fun a => chips p f a i) ≤
      p.funds i + total (l.erase p) (fun a => a.funds i)
    rw [h.five,← t]
    by_cases u : p ∈ l
    · rw [perm_sum (List.perm_cons_erase u),total_cons]
      simp only [chips,ite_true,single]; split <;> omega
    rw [List.erase_of_not_mem u]
    unfold single; split <;> omega
  refine s.lock5 h.ones (p::l.erase p)
    (List.nodup_cons.mpr ⟨fun m => ((List.Nodup.mem_erase_iff nd).mp m).1 rfl,nd.erase p⟩)
    ?_ ?_ (solves_mono G le win)
  · intro a j; rcases List.mem_cons.mp j with rfl|j
    · exact h.loc
    exact (mem.mp (sub _ (List.mem_of_mem_erase j))).1
  rw [List.length_cons]; have := List.length_erase_le (a := p) (l := l); omega

def Arrival (G : Graph V) (p : Packet G r) (f : V) (a : Packet G r) (x : V) :=
  (x = p.head ∨ G.adj x p.head) ∧ Solves G (chips p f a) x ∧
  (a = p → x = f) ∧ (a.cost = 0 → x = a.head) ∧
  (a ≠ p → 0 < a.cost → x ≠ p.head → ¬Solves G a.funds p.head)

theorem assign (d : Short G) : ∃ g : Packet G r → V,
    ∀ a ∈ entries s p, Arrival G p f a (g a) := by
  letI : Nonempty V := ⟨r⟩
  apply pick; intro b j
  obtain ⟨i,u⟩ := mem.mp j
  by_cases eq : b = p
  · subst b
    refine ⟨f,.inr h.adj,by simp [chips]; exact pile G f 1,fun _ => rfl,?_,?_⟩
    · intro z; have := h.pos; omega
    exact fun n => (n rfl).elim
  have eqb : chips p f b = b.funds := by simp [chips,eq]
  rcases u with pos|⟨funds,e⟩
  · by_cases w : Solves G b.funds p.head
    · exact ⟨p.head,.inl rfl,by rw [eqb]; exact w,fun z => (eq z).elim,
        fun z => (by omega),fun _ _ ne => (ne rfl).elim⟩
    obtain ⟨x,k,a⟩ := Packet.source pos
    obtain ⟨v,y,_,_,l,_,t,_⟩ := (route d a p.head).resolve_left w
    exact ⟨y,.inr l,by rw [eqb]; exact t,fun z => (eq z).elim,
      fun z => (by omega),fun _ _ _ => w⟩
  by_cases pos : 0 < b.cost
  · by_cases w : Solves G b.funds p.head
    · exact ⟨p.head,.inl rfl,by rw [eqb]; exact w,fun z => (eq z).elim,
        fun z => (by omega),fun _ _ ne => (ne rfl).elim⟩
    exact ⟨b.head,.inr e,by rw [eqb]; exact b.supply funds b.head_in,
      fun z => (eq z).elim,fun _ => rfl,fun _ _ _ => w⟩
  exact ⟨b.head,.inr e,by rw [eqb]; exact b.supply funds b.head_in,
    fun z => (eq z).elim,fun _ => rfl,fun _ i => (pos i).elim⟩
end FivePivot
end Scene
end ThreeOrder
