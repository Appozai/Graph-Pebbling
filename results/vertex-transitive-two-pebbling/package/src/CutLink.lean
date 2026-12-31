/- Vertex form of Menger's theorem for finite directed graphs given by a list of arcs.
   Self-contained: no project import. -/
namespace Cut
set_option autoImplicit false
variable {α : Type}

/-- A walk along arcs of `L` all of whose vertices avoid `S`. -/
inductive Walk (L : List (α × α)) (S : α → Prop) : α → α → Prop
  | nil {a : α} : ¬ S a → Walk L S a a
  | cons {a b c : α} : ¬ S a → (a, b) ∈ L → Walk L S b c → Walk L S a c

theorem Walk.left {L : List (α × α)} {S : α → Prop} {a b : α} (w : Walk L S a b) : ¬ S a := by
  cases w <;> assumption

theorem Walk.right {L : List (α × α)} {S : α → Prop} {a b : α} (w : Walk L S a b) : ¬ S b := by
  induction w with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

theorem Walk.weaken {L : List (α × α)} {S T : α → Prop} (h : ∀ v, T v → S v) {a b : α}
    (w : Walk L S a b) : Walk L T a b := by
  induction w with
  | nil n => exact .nil fun t => n (h _ t)
  | cons n e _ ih => exact .cons (fun t => n (h _ t)) e ih

theorem Walk.join {L : List (α × α)} {S : α → Prop} {a b c : α} (w : Walk L S a b)
    (q : Walk L S b c) : Walk L S a c := by
  induction w with
  | nil _ => exact q
  | cons n e _ ih => exact .cons n e (ih q)

def Sep (L : List (α × α)) (A T : α → Prop) (S : List α) : Prop :=
  ∀ a t, A a → T t → ¬ Walk L (· ∈ S) a t

/-- A walk together with its list of vertices. -/
inductive Route (L : List (α × α)) : α → α → List α → Prop
  | one (a : α) : Route L a a [a]
  | step {a b c : α} {p : List α} : (a, b) ∈ L → Route L b c p → Route L a c (a :: p)

theorem Route.head {L : List (α × α)} {a b : α} {p : List α} (h : Route L a b p) : a ∈ p := by
  cases h <;> simp

theorem Route.last {L : List (α × α)} {a b : α} {p : List α} (h : Route L a b p) : b ∈ p := by
  induction h with
  | one => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Route.mono {L M : List (α × α)} (s : ∀ e, e ∈ L → e ∈ M) {a b : α} {p : List α}
    (h : Route L a b p) : Route M a b p := by
  induction h with
  | one => exact .one _
  | step e _ ih => exact .step (s _ e) ih

theorem Route.join {L : List (α × α)} {a x y c : α} {p q : List α} (h : Route L a x p)
    (e : (x, y) ∈ L) (k : Route L y c q) : Route L a c (p ++ q) := by
  induction h with
  | one => exact .step e k
  | step f _ ih => exact .step f (ih e)

theorem Route.glue {L : List (α × α)} {a s c : α} {p q : List α} (h : Route L a s p)
    (k : Route L s c q) : Route L a c (p ++ q.tail) := by
  induction h with
  | one => cases k with
    | one => exact .one _
    | step e t => exact .step e t
  | step f _ ih => exact .step f (ih k)

theorem Route.clean {L : List (α × α)} {S : α → Prop} {a b : α} {p : List α} (h : Route L a b p)
    (n : ∀ v, v ∈ p → ¬ S v) : Walk L S a b := by
  induction h with
  | one => exact .nil (n _ (by simp))
  | step e _ ih => exact .cons (n _ (by simp)) e (ih fun v m => n v (List.mem_cons_of_mem _ m))

/-- Every route contains one without repeated vertices. -/
theorem Route.shorten [DecidableEq α] {L : List (α × α)} {a b : α} {p : List α} (h : Route L a b p) :
    ∃ q, Route L a b q ∧ q.Nodup ∧ ∀ v, v ∈ q → v ∈ p := by
  have suffix : ∀ {x y : α} {p : List α}, Route L x y p → p.Nodup → ∀ v, v ∈ p →
      ∃ q, Route L v y q ∧ q.Nodup ∧ ∀ u, u ∈ q → u ∈ p := by
    intro x y p h
    induction h with
    | one a => intro n v m; simp at m; subst m; exact ⟨[v], .one v, by simp, fun _ t => t⟩
    | @step a b c p e t ih =>
      intro n v m
      by_cases i : v = a
      · subst i; exact ⟨_, .step e t, n, fun _ t => t⟩
      · have m' : v ∈ p := by simpa [i] using m
        obtain ⟨q, r, d, s⟩ := ih (List.nodup_cons.mp n).2 v m'
        exact ⟨q, r, d, fun u k => List.mem_cons_of_mem _ (s u k)⟩
  induction h with
  | one a => exact ⟨[a], .one a, by simp, fun _ t => t⟩
  | @step a b c p e _ ih =>
    obtain ⟨q, r, d, s⟩ := ih
    by_cases m : a ∈ q
    · obtain ⟨q', r', d', s'⟩ := suffix r d a m
      exact ⟨q', r', d', fun v k => List.mem_cons_of_mem _ (s v (s' v k))⟩
    · refine ⟨a :: q, .step e r, List.nodup_cons.mpr ⟨m, d⟩, ?_⟩
      intro v k
      rcases List.mem_cons.mp k with i | i
      · subst i; simp
      · exact List.mem_cons_of_mem _ (s v i)

theorem length_le [DecidableEq α] : ∀ {xs ys : List α}, xs.Nodup → (∀ v, v ∈ xs → v ∈ ys) →
    xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intros; simp
  | cons a xs ih =>
    intro ys n s
    have ⟨na, nx⟩ := List.nodup_cons.mp n
    have am : a ∈ ys := s a (by simp)
    have := ih (ys := ys.erase a) nx fun v m => by
      have ne : v ≠ a := fun e => na (e ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (s v (List.mem_cons_of_mem _ m))
    rw [List.length_erase_of_mem am] at this
    have := List.length_pos_of_mem am
    simp only [List.length_cons]; omega

theorem fills [DecidableEq α] {xs ys : List α} (n : xs.Nodup) (s : ∀ v, v ∈ xs → v ∈ ys)
    (l : ys.length ≤ xs.length) : ∀ v, v ∈ ys → v ∈ xs := by
  intro v m
  apply Classical.byContradiction; intro no
  have := length_le (xs := v :: xs) (ys := ys) (List.nodup_cons.mpr ⟨no, n⟩) (by
    intro u t; rcases List.mem_cons.mp t with e | e
    · exact e ▸ m
    · exact s u e)
  simp only [List.length_cons] at this; omega

/-- `k` pairwise disjoint simple routes from `A` with distinct endpoints in `T`. -/
structure Linked (L : List (α × α)) (A T : α → Prop) (k : Nat) where
  ends : List α
  nodup : ends.Nodup
  size : ends.length = k
  start : α → α
  path : α → List α
  good : ∀ t, t ∈ ends → T t ∧ A (start t) ∧ (path t).Nodup ∧ Route L (start t) t (path t)
  apart : ∀ t u, t ∈ ends → u ∈ ends → ∀ v, v ∈ path t → v ∈ path u → t = u

theorem to_first {L M : List (α × α)} {N S : α → Prop} {x y : α}
    (arcs : ∀ e, e ∈ L → e = (x, y) ∨ e ∈ M) (sx : S x) {a t : α} (w : Walk L N a t) :
    (∃ s, S s ∧ Walk M N a s) ∨ Walk L (fun v => N v ∨ S v) a t := by
  induction w with
  | @nil a n =>
    by_cases s : S a
    · exact .inl ⟨a, s, .nil n⟩
    · exact .inr (.nil fun h => h.elim n s)
  | @cons a b c n e _ ih =>
    by_cases s : S a
    · exact .inl ⟨a, s, .nil n⟩
    have e' : (a, b) ∈ M := (arcs _ e).resolve_left fun h => by
      have : a = x := congrArg Prod.fst h
      exact s (this ▸ sx)
    rcases ih with ⟨u, k, q⟩ | q
    · exact .inl ⟨u, k, .cons n e' q⟩
    · exact .inr (.cons (fun h => h.elim n s) e q)

theorem from_last {L M : List (α × α)} {N S : α → Prop} {x y : α}
    (arcs : ∀ e, e ∈ L → e = (x, y) ∨ e ∈ M) (sy : S y) {a t : α} (w : Walk L N a t) :
    (∃ s, S s ∧ Walk M N s t) ∨ Walk L (fun v => N v ∨ S v) a t := by
  have clear : ∀ {b c : α}, Walk L (fun v => N v ∨ S v) b c → Walk M N b c := by
    intro b c q
    induction q with
    | nil n => exact .nil fun h => n (.inl h)
    | @cons a b c n e q ih =>
      refine .cons (fun h => n (.inl h)) ((arcs _ e).resolve_left fun h => ?_) ih
      have : b = y := congrArg Prod.snd h
      exact q.left (.inr (this ▸ sy))
  induction w with
  | @nil a n =>
    by_cases s : S a
    · exact .inl ⟨a, s, .nil n⟩
    · exact .inr (.nil fun h => h.elim n s)
  | @cons a b c n e _ ih =>
    rcases ih with h | q
    · exact .inl h
    by_cases s : S a
    · refine .inl ⟨a, s, .cons n ((arcs _ e).resolve_left fun h => ?_) (clear q)⟩
      have : b = y := congrArg Prod.snd h
      exact q.left (.inr (this ▸ sy))
    · exact .inr (.cons (fun h => h.elim n s) e q)

/-- Initial part of a simple route: only its end may lie in `S`. -/
theorem prefix_walk {L : List (α × α)} {S : α → Prop} {a u v : α} {p : List α} (h : Route L a u p)
    (n : p.Nodup) (only : ∀ w, w ∈ p → S w → w = u) (m : v ∈ p) (sv : ¬ S v) : Walk L S a v := by
  induction h with
  | one a => simp at m; subst m; exact .nil sv
  | @step a b c p e t ih =>
    have ⟨na, np⟩ := List.nodup_cons.mp n
    by_cases i : v = a
    · subst i; exact .nil sv
    have m' : v ∈ p := by simpa [i] using m
    refine .cons (fun s => ?_) e (ih np (fun w k => only w (List.mem_cons_of_mem _ k)) m')
    exact na (only a (by simp) s ▸ t.last)

/-- Final part of a simple route: only its start may lie in `S`. -/
theorem suffix_walk {L : List (α × α)} {S : α → Prop} {s t v : α} {p : List α} (h : Route L s t p)
    (n : p.Nodup) (only : ∀ w, w ∈ p → S w → w = s) (m : v ∈ p) (sv : ¬ S v) : Walk L S v t := by
  have free : ∀ {a b : α} {p : List α}, Route L a b p → (∀ w, w ∈ p → ¬ S w) → ∀ v, v ∈ p →
      Walk L S v b := by
    intro a b p h
    induction h with
    | one a => intro c v m; simp at m; subst m; exact .nil (c _ (by simp))
    | @step a b c p e t ih =>
      intro f v m
      by_cases i : v = a
      · subst i; exact (Route.step e t).clean f
      · exact ih (fun w k => f w (List.mem_cons_of_mem _ k)) v (by simpa [i] using m)
  cases h with
  | one => simp at m; subst m; exact .nil sv
  | @step _ b _ p e t =>
    have ⟨na, np⟩ := List.nodup_cons.mp n
    have f : ∀ w, w ∈ p → ¬ S w := fun w k i =>
      na (only w (List.mem_cons_of_mem _ k) i ▸ k)
    by_cases i : v = s
    · subst i; exact .cons sv e (t.clean f)
    · exact free t f v (by simpa [i] using m)

theorem dedupe [DecidableEq α] : ∀ xs : List α, ∃ ys : List α, ys.Nodup ∧ ∀ v, v ∈ ys ↔ v ∈ xs := by
  intro xs
  induction xs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨ys, n, h⟩ := ih
    by_cases m : a ∈ ys
    · refine ⟨ys, n, fun v => ⟨fun i => List.mem_cons_of_mem _ ((h v).mp i), fun i => ?_⟩⟩
      rcases List.mem_cons.mp i with e | e
      · exact e ▸ m
      · exact (h v).mpr e
    · refine ⟨a :: ys, List.nodup_cons.mpr ⟨m, n⟩, fun v => ?_⟩
      simp [h v]

theorem Route.fresh {L : List (α × α)} {a b : α} {p : List α} (h : Route L a b p) (n : p.Nodup) :
    a ∉ p.tail := by
  cases h with
  | one => simp
  | step _ _ => exact (List.nodup_cons.mp n).1

open Classical in
/-- **Menger.** If no set of fewer than `k` vertices separates `A` from `T`, there are `k`
disjoint routes. Only `A ∩ T` has to be finite. -/
theorem menger (k : Nat) :
    ∀ (L : List (α × α)) (A T : α → Prop), (∃ U : List α, ∀ v, A v → T v → v ∈ U) →
      (∀ S, Sep L A T S → k ≤ S.length) → Nonempty (Linked L A T k) := by
  intro L
  induction L with
  | nil =>
    intro A T fin h
    obtain ⟨U, un, uc⟩ : ∃ U : List α, U.Nodup ∧ ∀ v, A v → T v → v ∈ U := by
      obtain ⟨W, w⟩ := fin
      obtain ⟨U, n, u⟩ := dedupe W
      exact ⟨U, n, fun v a t => (u v).mpr (w v a t)⟩
    have big := h (U.filter fun v => decide (A v ∧ T v)) (by
      intro a t ha ht w
      cases w with
      | nil n => exact n (by simp [uc a ha ht, ha, ht])
      | cons _ e _ => simp at e)
    refine ⟨⟨(U.filter fun v => decide (A v ∧ T v)).take k, (un.filter _).sublist (List.take_sublist _ _), ?_, id, fun v => [v], ?_, ?_⟩⟩
    · rw [List.length_take]; omega
    · intro t m
      have := List.mem_of_mem_take m
      simp only [List.mem_filter, decide_eq_true_eq] at this
      exact ⟨this.2.2, this.2.1, by simp, .one t⟩
    · intro t u _ _ v a b
      simp at a b; exact a.symm.trans b
  | cons e M ih =>
    obtain ⟨x, y⟩ := e
    intro A T fin h
    by_cases small : ∀ S, Sep M A T S → k ≤ S.length
    · obtain ⟨q⟩ := ih A T fin small
      exact ⟨⟨q.ends, q.nodup, q.size, q.start, q.path,
        fun t m => ⟨(q.good t m).1, (q.good t m).2.1, (q.good t m).2.2.1,
          (q.good t m).2.2.2.mono fun _ i => List.mem_cons_of_mem _ i⟩, q.apart⟩⟩
    obtain ⟨S, sep, lt⟩ : ∃ S, Sep M A T S ∧ S.length < k := by
      apply Classical.byContradiction; intro none
      exact small fun S s => Nat.le_of_not_lt fun l => none ⟨S, s, l⟩
    have arcs : ∀ f, f ∈ (x, y) :: M → f = (x, y) ∨ f ∈ M := fun f m => List.mem_cons.mp m
    -- both one-vertex extensions separate in the full digraph
    have sepx : Sep ((x, y) :: M) A T (x :: S) := by
      intro a t ha ht w
      refine sep a t ha ht ?_
      clear ha ht
      induction w with
      | nil n => exact .nil fun i => n (List.mem_cons_of_mem _ i)
      | @cons a b c n f _ ih =>
        refine .cons (fun i => n (List.mem_cons_of_mem _ i)) ((arcs _ f).resolve_left fun i => ?_) ih
        have : a = x := congrArg Prod.fst i
        exact n (by simp [this])
    have sepy : Sep ((x, y) :: M) A T (y :: S) := by
      intro a t ha ht w
      refine sep a t ha ht ?_
      clear ha ht
      induction w with
      | nil n => exact .nil fun i => n (List.mem_cons_of_mem _ i)
      | @cons a b c n f q ih =>
        refine .cons (fun i => n (List.mem_cons_of_mem _ i)) ((arcs _ f).resolve_left fun i => ?_) ih
        have : b = y := congrArg Prod.snd i
        exact q.left (by simp [this])
    have size : S.length + 1 = k := by
      have := h _ sepx; simp only [List.length_cons] at this; omega
    obtain ⟨q1⟩ := ih A (· ∈ x :: S) ⟨x :: S, fun _ _ i => i⟩ (by
      intro N s
      apply h
      intro a t ha ht w
      rcases to_first (S := (· ∈ x :: S)) arcs (by simp) w with ⟨u, m, r⟩ | r
      · exact s a u ha m r
      · exact sepx a t ha ht (r.weaken fun _ i => .inr i))
    obtain ⟨q2⟩ := ih (· ∈ y :: S) T ⟨y :: S, fun _ i _ => i⟩ (by
      intro N s
      apply h
      intro a t ha ht w
      rcases from_last (S := (· ∈ y :: S)) arcs (by simp) w with ⟨u, m, r⟩ | r
      · exact s u t m ht r
      · exact sepy a t ha ht (r.weaken fun _ i => .inr i))
    -- every vertex of the two extended separators is used
    have all1 : ∀ v, v ∈ x :: S → v ∈ q1.ends :=
      fills q1.nodup (fun v m => (q1.good v m).1) (by rw [q1.size, List.length_cons]; omega)
    have xS : x ∉ S := by
      intro m
      have := length_le q1.nodup (ys := S) fun v i => by
        rcases List.mem_cons.mp (q1.good v i).1 with e | e
        · exact e ▸ m
        · exact e
      rw [q1.size] at this; omega
    have inj2 : ∀ t u, t ∈ q2.ends → u ∈ q2.ends → q2.start t = q2.start u → t = u := by
      intro t u a b e
      exact q2.apart t u a b _ (q2.good t a).2.2.2.head (e ▸ (q2.good u b).2.2.2.head)
    have all2 : ∀ v, v ∈ y :: S → ∃ t, t ∈ q2.ends ∧ q2.start t = v := by
      have nd : (q2.ends.map q2.start).Nodup := by
        have gen : ∀ l : List α, l.Nodup → (∀ t, t ∈ l → t ∈ q2.ends) → (l.map q2.start).Nodup := by
          intro l
          induction l with
          | nil => intros; simp
          | cons a l il =>
            intro n s
            have ⟨n1, n2⟩ := List.nodup_cons.mp n
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun m => ?_, il n2 fun t i => s t (List.mem_cons_of_mem _ i)⟩
            obtain ⟨b, bm, be⟩ := List.mem_map.mp m
            exact n1 (inj2 b a (s b (List.mem_cons_of_mem _ bm)) (s a (by simp)) be ▸ bm)
        exact gen _ q2.nodup fun _ i => i
      intro v m
      have := fills nd (fun v m => by
        obtain ⟨t, a, e⟩ := List.mem_map.mp m
        exact e ▸ (q2.good t a).2.1) (by rw [List.length_map, q2.size, List.length_cons]; omega) v m
      exact List.mem_map.mp this
    have cross : ∀ u t v, u ∈ q1.ends → t ∈ q2.ends → v ∈ q1.path u → v ∈ q2.path t →
        v ∈ S ∧ v = u ∧ v = q2.start t := by
      intro u t v hu ht a b
      have g1 := q1.good u hu
      have g2 := q2.good t ht
      have o1 : ∀ w, w ∈ q1.path u → w ∈ S → w = u := by
        intro w i s
        have wm := all1 w (List.mem_cons_of_mem _ s)
        exact q1.apart w u wm hu w (q1.good w wm).2.2.2.last i
      have o2 : ∀ w, w ∈ q2.path t → w ∈ S → w = q2.start t := by
        intro w i s
        obtain ⟨t', m, e⟩ := all2 w (List.mem_cons_of_mem _ s)
        have := q2.apart t' t m ht w (e ▸ (q2.good t' m).2.2.2.head) i
        subst this; exact e.symm
      by_cases s : v ∈ S
      · exact ⟨s, o1 v a s, o2 v b s⟩
      · exact (sep _ _ g1.2.1 g2.1 ((prefix_walk g1.2.2.2 g1.2.2.1 o1 a s).join
          (suffix_walk g2.2.2.2 g2.2.2.1 o2 b s))).elim
    -- splice
    let via : α → α := fun t => if q2.start t ∈ S then q2.start t else x
    let raw : α → List α := fun t => q1.path (via t) ++
      (if q2.start t ∈ S then (q2.path t).tail else q2.path t)
    have viaMem : ∀ t, via t ∈ q1.ends := by
      intro t; apply all1; by_cases s : q2.start t ∈ S <;> simp [via, s]
    have starty : ∀ t, t ∈ q2.ends → q2.start t ∉ S → q2.start t = y := fun t m s =>
      (List.mem_cons.mp (q2.good t m).2.1).resolve_right s
    have viaInj : ∀ t u, t ∈ q2.ends → u ∈ q2.ends → via t = via u → t = u := by
      intro t u a b e
      apply inj2 t u a b
      by_cases s : q2.start t ∈ S <;> by_cases r : q2.start u ∈ S <;> simp only [via, s, r, ite_true, ite_false] at e
      · exact e
      · exact (xS (e ▸ s)).elim
      · exact (xS (e ▸ r)).elim
      · rw [starty t a s, starty u b r]
    have rawRoute : ∀ t, t ∈ q2.ends → Route ((x, y) :: M) (q1.start (via t)) t (raw t) := by
      intro t m
      have r1 := (q1.good _ (viaMem t)).2.2.2.mono (M := (x, y) :: M) fun _ i => List.mem_cons_of_mem _ i
      have r2 := (q2.good t m).2.2.2.mono (M := (x, y) :: M) fun _ i => List.mem_cons_of_mem _ i
      by_cases s : q2.start t ∈ S
      · have v : via t = q2.start t := by simp [via, s]
        simp only [raw, s, ite_true]
        rw [v] at r1 ⊢
        exact r1.glue r2
      · have v : via t = x := by simp [via, s]
        simp only [raw, s, ite_false]
        rw [v] at r1 ⊢
        rw [starty t m s] at r2
        exact r1.join (by simp) r2
    have second : ∀ t v, v ∈ (if q2.start t ∈ S then (q2.path t).tail else q2.path t) → v ∈ q2.path t := by
      intro t v m
      by_cases s : q2.start t ∈ S
      · rw [ite_eq_left s] at m; exact List.mem_of_mem_tail m
      · rwa [ite_eq_right s] at m
    have mixed : ∀ t u v, t ∈ q2.ends → u ∈ q2.ends → v ∈ q1.path (via t) →
        v ∉ (if q2.start u ∈ S then (q2.path u).tail else q2.path u) := by
      intro t u v ht hu a b
      obtain ⟨s, _, e⟩ := cross _ u v (viaMem t) hu a (second u v b)
      rw [ite_eq_left (e ▸ s)] at b
      exact (q2.good u hu).2.2.2.fresh (q2.good u hu).2.2.1 (e ▸ b)
    have rawApart : ∀ t u, t ∈ q2.ends → u ∈ q2.ends → ∀ v, v ∈ raw t → v ∈ raw u → t = u := by
      intro t u ht hu v a b
      rcases List.mem_append.mp a with a | a <;> rcases List.mem_append.mp b with b | b
      · exact viaInj t u ht hu (q1.apart _ _ (viaMem t) (viaMem u) v a b)
      · exact (mixed t u v ht hu a b).elim
      · exact (mixed u t v hu ht b a).elim
      · exact q2.apart t u ht hu v (second t v a) (second u v b)
    have cut : ∀ t, ∃ q, t ∈ q2.ends → Route ((x, y) :: M) (q1.start (via t)) t q ∧ q.Nodup ∧
        ∀ v, v ∈ q → v ∈ raw t := by
      intro t
      by_cases m : t ∈ q2.ends
      · obtain ⟨q, a, b, c⟩ := (rawRoute t m).shorten
        exact ⟨q, fun _ => ⟨a, b, c⟩⟩
      · exact ⟨[], fun i => (m i).elim⟩
    let p : α → List α := fun t => Classical.choose (cut t)
    have hp := fun t => Classical.choose_spec (cut t)
    exact ⟨⟨q2.ends, q2.nodup, q2.size, fun t => q1.start (via t), p,
      fun t m => ⟨(q2.good t m).1, (q1.good _ (viaMem t)).2.1, (hp t m).2.1, (hp t m).1⟩,
      fun t u a b v i j => rawApart t u a b v ((hp t a).2.2 v i) ((hp u b).2.2 v j)⟩⟩

end Cut
#print axioms Cut.menger
