import WordBridge
open BipartiteSquare
namespace FinalFlow
variable {V : Type} [DecidableEq V] {G : Graph V} {X E : Board V} {t : V}

/-- One formal record of final arrivals. It need not contain all moves
of the input play. Only the balance inequalities are required. -/
def Record (G : Graph V) (X : Board V) (t : V) (k : Nat) (cs : List V) (y : V → V → Nat) :=
  (∀ u v, 0 < y u v → G.adj u v) ∧
  (∀ i, 2 * BipartiteBalance.total G.verts (y i) + (if i = t then k else 0) ≤
    X i + BipartiteBalance.arrivals G.verts y i) ∧
  (∀ u, 0 < y u t → u ∈ cs) ∧ cs.length ≤ k

theorem no_moves {k : Nat} (h : k ≤ X t) :
    Record G X t k [] (fun _ _ => 0) := by
  refine ⟨fun _ _ h => False.elim (Nat.lt_irrefl _ h),?_,
    fun _ h => False.elim (Nat.lt_irrefl _ h),Nat.zero_le _⟩
  intro i
  simp only [BipartiteBalance.arrivals,total_zero]
  by_cases e : i = t
  · subst i; simpa
  simp [e]

theorem prepend {X' : Board V} {u v : V} (a : G.adj u v) (p : 2 ≤ X u)
    (hu : X' u = X u - 2) (hv : X' v = X v + 1)
    (other : ∀ w, w ≠ u → w ≠ v → X' w = X w)
    {cs : List V} {y : V → V → Nat} (r : Record G X' t 1 cs y)
    (stop : 0 < X' t → cs = []) :
    ∃ L, Record G X t 1 L (arcInc y u v) := by
  obtain ⟨supp,bal,recT,len⟩ := r
  refine ⟨if v = t then [u] else cs,?_,?_,?_,?_⟩
  · intro i j h
    by_cases b : i = u ∧ j = v
    · rcases b with ⟨rfl,rfl⟩; exact a
    exact supp i j (by simpa [arcInc,b] using h)
  · intro i
    have b := bal i
    rw [total_arcInc_out G.nodup y (G.complete v) i,
        arrivals_arcInc G.nodup y (G.complete u) i]
    have ne : u ≠ v := fun h => G.irrefl u (h ▸ a)
    by_cases e : i = u
    · subst i; simp only [ne,↓reduceIte]; omega
    by_cases f : i = v
    · subst i; simp only [e,↓reduceIte]; omega
    have := other i e f
    simp only [e,f,↓reduceIte]; omega
  · intro i h
    by_cases e : v = t
    · subst v
      have z := stop (by omega)
      have b : y i t = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro l; have := recT i l; simp [z] at this
      by_cases eq : i = u
      · simp [eq]
      simp [arcInc,b,eq] at h
    exact (by simpa [e] using recT i (by simpa [arcInc,Ne.symm e] using h))
  · split <;> simp [len]

theorem first (r : Reach G X E) (hit : 1 ≤ E t) :
    ∃ cs y, Record G X t 1 cs y ∧ (0 < X t → cs = []) := by
  induction r with
  | refl => exact ⟨_,_,no_moves hit,fun _ => rfl⟩
  | @step A B C s _ ih =>
    by_cases a : 0 < A t
    · exact ⟨_,_,no_moves a,fun _ => rfl⟩
    obtain ⟨cs,y,f,h⟩ := ih hit
    cases s with
    | move u v adj p hu hv other =>
      obtain ⟨L,e⟩ := prepend adj p hu hv other f h
      exact ⟨L,_,e,fun b => False.elim (a b)⟩

theorem combine {A B : Board V} {m n : Nat} {cs ds : List V} {y z : V → V → Nat}
    (h : boardLe (boardAdd A B) X)
    (a : Record G A t m cs y) (b : Record G B t n ds z) :
    Record G X t (m+n) (cs++ds) (fun u v => y u v + z u v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v e
    by_cases p : 0 < y u v
    · exact a.1 u v p
    exact b.1 u v (by change 0 < y u v + z u v at e; omega)
  · intro i
    have p := a.2.1 i
    have q := b.2.1 i
    have hi := h i
    simp only [BipartiteBalance.arrivals,boardAdd,total_add_fn] at *
    split <;> split at p <;> split at q <;> omega
  · intro u e
    rw [List.mem_append]
    by_cases p : 0 < y u t
    · exact .inl (a.2.2.1 u p)
    exact .inr (b.2.2.1 u (by change 0 < y u t + z u t at e; omega))
  rw [List.length_append]; exact Nat.add_le_add a.2.2.2 b.2.2.2

theorem stacked {k : Nat} (w : Many.Delivers G X t k) :
    ∃ cs y, Record G X t k cs y := by
  induction k generalizing X with
  | zero => exact ⟨_,_,no_moves (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨A,B,le,u,v⟩ := (GraphPebbling.Core.delivers_split
      (WordBridge.graph G) X t 1 k).mp (by
        rw [Nat.add_comm]; exact WordBridge.delivers_iff.mpr w)
    obtain ⟨E,r,e⟩ := WordBridge.delivers_iff.mp u
    obtain ⟨cs,y,a,_⟩ := first r e
    obtain ⟨ds,z,b⟩ := ih (WordBridge.delivers_iff.mp v)
    rw [Nat.add_comm k 1]
    exact ⟨_,_,combine le a b⟩

end FinalFlow
