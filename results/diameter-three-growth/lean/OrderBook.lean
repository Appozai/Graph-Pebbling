import OrderTax
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

variable {α : Type}
namespace Event
variable (e : Event G r) (m : Mode)
noncomputable def batch : Batch m :=
  if h : e.phase = .five → m = .five then
    ⟨e.phase,e.group.map (Packet.row m (some e.phase)),by simpa using e.short,by
      intro b i
      obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
      exact p.allowed m e j h,h⟩
  else
    ⟨.three,[],by simp,by simp,by simp⟩
noncomputable def fees := pool (Packet.tariff m (some e.phase)) e.group
theorem batch_eq (ok : e.phase = .five → m = .five) :
    (e.batch m).phase = e.phase ∧
    (e.batch m).bills = e.group.map (Packet.row m (some e.phase)) := by
  unfold batch; split
  · exact ⟨rfl,rfl⟩
  · next n => exact (n ok).elim

theorem load_eq (ok : e.phase = .five → m = .five) :
    (e.batch m).load = mass G e.payment := by
  obtain ⟨a,b⟩ := e.batch_eq m ok
  unfold Batch.load payment purse; rw [a,b,sum_map,mass_add,pool_mass,e.extra,Nat.add_comm]
  rfl

theorem size_eq (ok : e.phase = .five → m = .five) :
    (e.batch m).size = (tiles e.group).length := by
  unfold Batch.size; rw [(e.batch_eq m ok).2,sum_map]
  have k := total_const (tiles e.group) 1
  rw [Nat.mul_one] at k
  rw [← k]; unfold tiles; rw [sum_flat]
  apply total_congr; intro p _; rw [total_const,Nat.mul_one]; rfl

theorem fees_eq (ok : e.phase = .five → m = .five) :
    (e.batch m).fee = mass G (e.fees m) := by
  unfold Batch.fee fees; rw [(e.batch_eq m ok).2,sum_map,pool_mass,← total_scale_left]
  exact total_congr (fun p _ => (p.tariff_mass m (some e.phase)).symm)
end Event

namespace Scene
variable (s : Scene G r C)
def events := s.first++s.second++s.third++s.last
def all := removed s.events ++ s.live
def midlist := removed s.third ++ (removed s.last ++ s.live)
def early := removed s.second ++ s.midlist
def Compatible (m : Mode) := ∀ e ∈ s.events, e.phase = .five → m = .five
noncomputable def hist (m : Mode) := s.events.map (fun e => e.batch m)
noncomputable def price (m : Mode) := addBoard
  (pool (fun e => e.fees m) s.events) (pool (Packet.tariff m none) s.live)

theorem ordinary (z : ¬Ones s.live) (m : Mode) : s.Compatible m := by
  intro e i a
  simp only [events,s.late z,List.append_nil,List.mem_append] at i
  rcases i with (i|i)|i
  · have := s.ph1 e i; simp [this] at a
  · have := s.ph2 e i; simp [this] at a
  · have := s.ph3 e i; simp [this] at a

omit [DecidableEq V] in
theorem card_parts (l : Parts G r) :
    (tiles l).length = total l (fun p => p.sites.length) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [tiles_cons,List.length_append,ih,total_cons]

theorem count_sites : (tiles s.all).length = G.order - 1 := by
  have t := total_nodup_perm_eq (tiles s.all) (G.verts.erase r)
    s.trace.nd (G.nodup.erase r) s.trace.mem (fun _ => 1)
  rw [total_const,total_const,Nat.mul_one,Nat.mul_one,List.length_erase_of_mem (G.complete r)] at t
  exact t

theorem funds_eq (q : Quiet G r C) : addBoard (paid s.events) (purse s.live) = C := by
  have t : clip (G.verts.erase r) C = C := by
    funext i; by_cases a : i = r <;> simp [clip,a,List.Nodup.mem_erase_iff G.nodup,
      G.complete,cheap_root q]
  exact s.trace.cash.trans t

theorem finalize (q : Quiet G r C) {m : Mode} (ok : s.Compatible m)
    (f : Finish G r (s.price m) m (s.hist m) (total s.live Packet.cost)) :
    Nonempty (Record G r C) := by
  refine ⟨m,s.hist m,s.live.map (Packet.row m none),s.events.map Event.payment,s.price m,
    by simp [hist],?_,?_,?_,?_,?_,?_,?_⟩
  · have u := s.funds_eq q
    intro i; have a := congrFun u i
    change pool id (s.events.map Event.payment) i ≤ C i
    unfold pool; rw [sum_map]
    change paid s.events i ≤ C i
    unfold addBoard at a; omega
  · intro D i; obtain ⟨e,j,rfl⟩ := List.mem_map.mp i; exact e.win
  · have j := mass_add G (paid s.events) (purse s.live)
    rw [s.funds_eq q] at j
    rw [j]; unfold hist paid purse; rw [sum_map,sum_map,pool_mass,pool_mass]
    exact congrArg (fun n => n + total s.live (fun p => mass G p.funds))
      (total_congr (fun e i => (e.load_eq m (ok e i)).symm))
  · rw [← s.count_sites]; unfold all hist
    rw [tiles_append,List.length_append,card_parts,card_parts,sum_map,sum_map]
    unfold removed; rw [sum_flat]
    apply congrArg (fun n => n + total s.live (fun p => p.sites.length))
    apply total_congr; intro e i; rw [e.size_eq m (ok e i),card_parts]
  · intro b j; obtain ⟨p,i,rfl⟩ := List.mem_map.mp j; exact p.live_ok m
  · unfold price hist; rw [mass_add,pool_mass,pool_mass,sum_map,sum_map,← total_scale_left]
    exact Nat.add_le_add
      (total_le_total (fun e i => Nat.le_of_eq (e.fees_eq m (ok e i)).symm))
      (total_le_total (fun p _ => Nat.le_of_eq (p.tariff_mass m none)))
  rw [sum_map]; exact f

theorem free_credit {p : Packet G r} (m : Mode) (i : p ∈ s.live)
    (z : mass G p.funds = 0) : m.price ≤ s.price m p.head := by
  have a := pool_at (b := Packet.tariff m none) i p.head
  have b : Packet.tariff m none p p.head = m.price := by
    simp [Packet.tariff,Packet.marked,z,clip]
  rw [b] at a
  unfold price addBoard; omega

theorem event_credit {p : Packet G r} {m : Mode} {e : Event G r}
    (i : e ∈ s.events) (j : p ∈ e.group) (k : x ∈ Packet.marked m (some e.phase) p) :
    m.price ≤ s.price m x := by
  have a := pool_at (b := Packet.tariff m (some e.phase)) j x
  have b : Packet.tariff m (some e.phase) p x = m.price := by simp [Packet.tariff,clip,k]
  rw [b] at a
  have c := Nat.le_trans a (pool_at (b := fun e => e.fees m) i x)
  unfold price addBoard; omega

end Scene
end ThreeOrder
