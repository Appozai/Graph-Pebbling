import CutLink
import PeakResult
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {r : V}

/-- `(v, i)` with `i` below half of the pile is the `i`-th pair at `v`. `(v, 0)` is a single. -/
abbrev Node (V : Type) := V × Nat

def Ok (B : Board V) (a : Node V) : Prop := (B a.1 = 1 ∧ a.2 = 0) ∨ (2 ≤ B a.1 ∧ a.2 < B a.1 / 2)
def Pair (B : Board V) (a : Node V) : Prop := 2 ≤ B a.1 ∧ a.2 < B a.1 / 2
/-- An occupied neighbor of the root accepts one arrival, an empty one accepts two. -/
def Goal (G : Graph V) (r : V) (B : Board V) (a : Node V) : Prop :=
  G.adj a.1 r ∧ ((B a.1 = 1 ∧ a.2 = 0) ∨ (B a.1 = 0 ∧ a.2 < 2))

def val (B : Board V) (v : V) : Nat := if 2 ≤ B v then 2 else B v

def load (B : Board V) : List (Node V) → Board V
  | [] => fun _ => 0
  | a :: p => addBoard (single a.1 (val B a.1)) (load B p)

theorem load_append (p q : List (Node V)) : load B (p ++ q) = addBoard (load B p) (load B q) := by
  induction p with
  | nil => funext v; simp [load, addBoard]
  | cons a p ih => funext v; simp only [List.cons_append, load, ih, addBoard]; omega

def cnt (N : List (Node V)) (v : V) : Nat := (N.filter fun a => decide (a.1 = v)).length

theorem cnt_cons (a : Node V) (N : List (Node V)) (v : V) :
    cnt (a :: N) v = (if a.1 = v then 1 else 0) + cnt N v := by
  unfold cnt
  by_cases h : a.1 = v
  · simp [h]; omega
  · simp [h]

theorem load_cnt (N : List (Node V)) (v : V) : load B N v = val B v * cnt N v := by
  induction N with
  | nil => simp [load, cnt]
  | cons a N ih =>
    rw [cnt_cons, Nat.mul_add, ← ih]
    by_cases h : a.1 = v
    · subst h; simp [load, addBoard, single]
    · simp [load, addBoard, single, h, Ne.symm h]

theorem cnt_total (N : List (Node V)) : N.length = mass G (cnt N) := by
  induction N with
  | nil => exact (total_zero_of_all_zero fun _ _ => rfl).symm
  | cons a N ih =>
    have : cnt (a :: N) = fun v => (if v = a.1 then 1 else 0) + cnt N v := by
      funext v; rw [cnt_cons]; simp only [eq_comm]
    rw [this]; unfold mass at ih ⊢
    rw [total_add, total_ite_eq G.nodup (G.complete a.1), ← ih, List.length_cons]; omega

theorem cnt_le {N : List (Node V)} (n : N.Nodup) {v : V} {m : Nat} (h : ∀ a, a ∈ N → a.1 = v → a.2 < m) :
    cnt N v ≤ m := by
  have nd : ((N.filter fun a => decide (a.1 = v)).map Prod.snd).Nodup := by
    have gen : ∀ l : List (Node V), l.Nodup → (∀ a, a ∈ l → a.1 = v) → (l.map Prod.snd).Nodup := by
      intro l
      induction l with
      | nil => intros; simp
      | cons a l ih =>
        intro n s
        have ⟨n1, n2⟩ := List.nodup_cons.mp n
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun k => ?_, ih n2 fun t i => s t (List.mem_cons_of_mem _ i)⟩
        obtain ⟨b, bm, be⟩ := List.mem_map.mp k
        have : b = a := Prod.ext ((s b (List.mem_cons_of_mem _ bm)).trans (s a (by simp)).symm) be
        exact n1 (this ▸ bm)
    exact gen _ (n.filter _) fun a i => by simpa using (List.mem_filter.mp i).2
  have := length_le nd (ys := List.range m) fun i k => by
    obtain ⟨b, bm, be⟩ := List.mem_map.mp k
    have t := List.mem_filter.mp bm
    exact List.mem_range.mpr (be ▸ h b t.1 (by simpa using t.2))
  rw [List.length_map, List.length_range] at this
  exact this

theorem le_cnt {N : List (Node V)} {v : V} {m : Nat} (h : ∀ i, i < m → (v, i) ∈ N) : m ≤ cnt N v := by
  have nd : ((List.range m).map fun i => (v, i)).Nodup := by
    have gen : ∀ l : List Nat, l.Nodup → (l.map fun i => (v, i)).Nodup := by
      intro l
      induction l with
      | nil => intros; simp
      | cons a l ih =>
        intro n
        have ⟨n1, n2⟩ := List.nodup_cons.mp n
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun k => ?_, ih n2⟩
        obtain ⟨b, bm, be⟩ := List.mem_map.mp k
        have : b = a := congrArg Prod.snd be
        exact n1 (this ▸ bm)
    exact gen _ List.nodup_range
  have := length_le nd (ys := N.filter fun a => decide (a.1 = v)) fun a k => by
    obtain ⟨i, im, e⟩ := List.mem_map.mp k
    exact List.mem_filter.mpr ⟨e ▸ h i (List.mem_range.mp im), by simp [← e]⟩
  rw [List.length_map, List.length_range] at this
  exact this

/-- Disjoint nodes can be paid from the board simultaneously. -/
theorem affordable {N : List (Node V)} (n : N.Nodup) (h : ∀ a, a ∈ N → Ok B a ∨ Goal G r B a) :
    leBoard (load B N) B := by
  intro v
  rw [load_cnt]
  by_cases z : B v = 0
  · simp [val, z]
  by_cases one : B v = 1
  · have := cnt_le (v := v) (m := 1) n fun a i e => by
      rcases h a i with (k | k) | k
      · omega
      · rw [e] at k; omega
      · rcases k.2 with k | k
        · omega
        · rw [e] at k; omega
    have v1 : val B v = 1 := by simp [val, one]
    rw [v1]; omega
  · have := cnt_le (v := v) (m := B v / 2) n fun a i e => by
      subst e
      rcases h a i with (k | k) | k
      · omega
      · exact k.2
      · rcases k.2 with k | k <;> omega
    have two : val B v = 2 := by unfold val; split <;> omega
    rw [two]; omega

theorem relayed {A C D : Board V} {b t : V} {j k : Nat} (h : Delivers G A b j)
    (le : leBoard D (addBoard C (single b j))) (q : Delivers G D t k) : Delivers G (addBoard A C) t k := by
  obtain ⟨E, p, e⟩ := h
  have step : Reach G (addBoard A C) (addBoard E C) := reach_add G p (.refl C)
  have : Delivers G (addBoard E C) t k := GraphPebbling.Core.delivers_mono G (fun v => by
    have := le v
    by_cases i : v = b
    · subst i; simp [addBoard, single] at this ⊢; omega
    · simp [addBoard, single, i] at this ⊢; omega) q
  obtain ⟨F, s, f⟩ := this
  exact ⟨F, reach_trans step s, f⟩

/-- A legal arc leaves an occupied node. -/
def Legal (G : Graph V) (r : V) (B : Board V) (L : List (Node V × Node V)) : Prop :=
  ∀ e, e ∈ L → Ok B e.1 ∧ G.adj e.1.1 e.2.1 ∧ (Ok B e.2 ∨ Goal G r B e.2)

theorem play {L : List (Node V × Node V)} (lg : Legal G r B L) {a t : Node V} {p : List (Node V)}
    (h : Route L a t p) (low : B t.1 ≤ 1) :
    Delivers G (addBoard (load B p) (single a.1 (if 2 ≤ B a.1 then 0 else 1))) t.1 (B t.1 + 1) := by
  induction h with
  | one a =>
    refine GraphPebbling.Core.delivers_mono G (fun v => ?_) (lone (G := G) a.1 (B a.1 + 1))
    have n : ¬ 2 ≤ B a.1 := by omega
    by_cases i : v = a.1 <;> simp [load, addBoard, single, val, i, n]
  | @step a b c p e _ ih =>
    obtain ⟨ok, adj, _⟩ := lg _ e
    have one : Delivers G (single a.1 2) b.1 1 := move_one (k := 1) adj (lone a.1 2)
    have q := relayed (C := load B p) one (fun v => by
      by_cases i : v = b.1
      · simp only [addBoard, single, i, ite_true]; split <;> omega
      · simp only [addBoard, single, i, ite_false]; omega) (ih low)
    refine GraphPebbling.Core.delivers_mono G (fun v => ?_) q
    have pos : 1 ≤ B a.1 := by
      rcases ok with ⟨k, _⟩ | ⟨k, _⟩
      · exact Nat.le_of_eq k.symm
      · exact Nat.le_of_lt k
    by_cases i : v = a.1
    · subst i
      simp only [load, addBoard, single, val, ite_true]
      split <;> omega
    · simp only [load, addBoard, single, i, ite_false]; omega

theorem route_nodes {L : List (Node V × Node V)} (lg : Legal G r B L) {a t : Node V}
    {p : List (Node V)} (h : Route L a t p) (s : Ok B a ∨ Goal G r B a) :
    ∀ n, n ∈ p → Ok B n ∨ Goal G r B n := by
  induction h with
  | one a => intro n m; simp at m; exact m ▸ s
  | step e _ ih =>
    intro n m
    rcases List.mem_cons.mp m with i | i
    · exact i ▸ s
    · exact ih (lg _ e).2.2 n i

/-- Used arrivals that produce a pebble at the root. -/
def Pays (G : Graph V) (r : V) (B : Board V) (ends : List (Node V)) (v : V) : Prop :=
  G.adj v r ∧ (v, 0) ∈ ends ∧ (B v = 0 → (v, 1) ∈ ends)

theorem pays_win {L : List (Node V × Node V)} (lg : Legal G r B L) {k : Nat}
    (q : Linked L (Pair B) (Goal G r B) k) {v : V} (h : Pays G r B q.ends v) :
    ∃ N : List (Node V), N.Nodup ∧ (∀ n, n ∈ N → ∃ t, t ∈ q.ends ∧ t.1 = v ∧ n ∈ q.path t) ∧
      Delivers G (load B N) r 1 := by
  have one : ∀ t, t ∈ q.ends → Delivers G (load B (q.path t)) t.1 (B t.1 + 1) := by
    intro t m
    obtain ⟨g, a, _, p⟩ := q.good t m
    have low : B t.1 ≤ 1 := by rcases g.2 with k | k <;> omega
    have := play lg p low
    rw [ite_eq_left a.1] at this
    refine GraphPebbling.Core.delivers_mono G (fun v => ?_) this
    simp [addBoard, single]
  obtain ⟨adj, m0, m1⟩ := h
  by_cases z : B v = 0
  · refine ⟨q.path (v, 0) ++ q.path (v, 1), ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨(q.good _ m0).2.2.1, (q.good _ (m1 z)).2.2.1, ?_⟩
      intro a i b j e
      have := q.apart _ _ m0 (m1 z) a i (e ▸ j)
      have : (0 : Nat) = 1 := congrArg Prod.snd this
      omega
    · intro n i
      rcases List.mem_append.mp i with i | i
      · exact ⟨_, m0, rfl, i⟩
      · exact ⟨_, m1 z, rfl, i⟩
    · rw [load_append]
      have a := one _ m0
      have b := one _ (m1 z)
      simp only [z] at a b
      exact near_two adj (delivers_plus a b)
  · refine ⟨q.path (v, 0), (q.good _ m0).2.2.1, fun n i => ⟨_, m0, rfl, i⟩, ?_⟩
    have a := one _ m0
    have : B v = 1 := by rcases (q.good _ m0).1.2 with k | k <;> simp only at k <;> omega
    simp only [this] at a
    exact near_two adj a

open Classical in
/-- Two more arrivals than empty neighbors of the root give two wins. -/
theorem two_wins {L : List (Node V × Node V)} (lg : Legal G r B L) {k : Nat}
    (q : Linked L (Pair B) (Goal G r B) k)
    (many : sites G (fun v => G.adj v r ∧ B v = 0) + 2 ≤ k) : Delivers G B r 2 := by
  have count : k ≤ sites G (fun v => G.adj v r ∧ B v = 0) + sites G (Pays G r B q.ends) := by
    refine Nat.le_trans (Nat.le_of_eq (q.size.symm.trans (cnt_total (G := G) _))) ?_
    unfold mass sites
    rw [← total_add]
    apply total_le_total
    intro v _
    by_cases some : ∃ i, (v, i) ∈ q.ends
    · obtain ⟨i, m⟩ := some
      obtain ⟨adj, c⟩ := (q.good _ m).1
      simp only at adj c
      rcases c with c | c
      · have le := cnt_le (v := v) (m := 1) q.nodup fun a h e => by
          rcases (q.good a h).1.2 with d | d
          · omega
          · rw [e] at d; omega
        have p : Pays G r B q.ends v := ⟨adj, c.2 ▸ m, fun z => by omega⟩
        rw [ite_eq_left p]; omega
      · have g : G.adj v r ∧ B v = 0 := ⟨adj, c.1⟩
        rw [ite_eq_left g]
        by_cases p : Pays G r B q.ends v
        · rw [ite_eq_left p]
          have := cnt_le (v := v) (m := 2) q.nodup fun a h e => by
            rcases (q.good a h).1.2 with d | d
            · rw [e] at d; omega
            · exact d.2
          omega
        · -- only one of the two arrivals occurs
          have sub : ∀ a, a ∈ q.ends.filter (fun a => decide (a.1 = v)) → a ∈ [(v, i)] := by
            intro a h0
            obtain ⟨h, e⟩ := List.mem_filter.mp h0
            clear h0
            have e : a.1 = v := by simpa using e
            obtain ⟨a1, a2⟩ := a
            simp only at e; subst e
            have d2 : a2 < 2 := by
              rcases (q.good _ h).1.2 with d | d <;> simp only at d <;> omega
            have ci := c.2
            have : a2 = i := by
              apply Classical.byContradiction; intro ne
              apply p
              have z : (a2 = 0 ∧ i = 1) ∨ (a2 = 1 ∧ i = 0) := by omega
              rcases z with ⟨z1, z2⟩ | ⟨z1, z2⟩ <;> subst z1 <;> subst z2
              · exact ⟨adj, h, fun _ => m⟩
              · exact ⟨adj, m, fun _ => h⟩
            simp [this]
          have := length_le (q.nodup.filter _) sub
          simp only [List.length_singleton] at this
          unfold cnt; omega
    · have : cnt q.ends v = 0 := by
        unfold cnt
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro a h e
        exact some ⟨a.2, by have e : a.1 = v := by simpa using e
                            exact e ▸ h⟩
      omega
  have two : 2 ≤ sites G (Pays G r B q.ends) := by omega
  obtain ⟨v, hv⟩ := sites_some (G := G) (p := Pays G r B q.ends) (by omega)
  obtain ⟨u, hu, ne⟩ := sites_two two v
  obtain ⟨N, n1, n2, n3⟩ := pays_win lg q hv
  obtain ⟨M, m1, m2, m3⟩ := pays_win lg q hu
  have nd : (N ++ M).Nodup := by
    refine List.nodup_append.mpr ⟨n1, m1, ?_⟩
    intro a i b j e
    obtain ⟨t, t1, t2, t3⟩ := n2 a i
    obtain ⟨s, s1, s2, s3⟩ := m2 b j
    have := q.apart t s t1 s1 a t3 (e ▸ s3)
    exact ne (s2.symm.trans ((congrArg Prod.fst this).symm.trans t2))
  have pay : leBoard (load B (N ++ M)) B := by
    refine affordable (G := G) (r := r) nd fun a i => ?_
    have node : ∀ t, t ∈ q.ends → a ∈ q.path t → Ok B a ∨ Goal G r B a := fun t m i =>
      route_nodes lg (q.good t m).2.2.2 (.inl (.inr (q.good t m).2.1)) a i
    rcases List.mem_append.mp i with i | i
    · obtain ⟨t, t1, _, t3⟩ := n2 a i; exact node t t1 t3
    · obtain ⟨t, t1, _, t3⟩ := m2 a i; exact node t t1 t3
  refine GraphPebbling.Core.delivers_mono G pay ?_
  rw [load_append]
  exact delivers_plus n3 m3

end Cut
#print axioms Cut.two_wins
