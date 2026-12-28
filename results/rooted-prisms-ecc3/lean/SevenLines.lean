import SevenDrain
import SevenLedger

/-! # Lines of an acyclic flow
    `lines`: for a set `Y` that contains every site sending into `Y` or into `R`, what enters `R` is at most the gain on `Y`
    less the loss on `Y`.
    `heads`: let at most four sites (`S`) gain one line each, and let every other site gain nothing. Let `T` be sources that
    send out exactly `(3 + in)/2`. Then the members of `T` have different targets, or exactly one clash occurs: two of them
    send everything to one site `b`, which receives four arcs, and all four sources lead to `b` without any loss.
    Any graph. Nothing about pebbles is used here. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem lines {m : Arcs V} {Y R : V → Prop} [DecidablePred Y] [DecidablePred R] {g l : V → Nat}
    (closed : ∀ a b, 0 < m a b → Y b ∨ R b → Y a) (dis : ∀ v, R v → ¬ Y v)
    (gain : ∀ v, Y v → outOf G m v + l v ≤ into G m v + g v) :
    total G.verts (fun v => if R v then into G m v else 0) + total G.verts (fun v => if Y v then l v else 0) ≤
      total G.verts (fun v => if Y v then g v else 0) := by
  let h : V → V → Nat := fun a b => if Y b ∨ R b then m a b else 0
  have sw := total_swap G.verts G.verts h
  have right : total G.verts (fun b => total G.verts (fun a => h a b)) =
      total G.verts (fun v => if R v then into G m v else 0) + total G.verts (fun v => if Y v then into G m v else 0) := by
    rw [← total_add]
    refine total_congr fun b _ => ?_
    by_cases y : Y b
    · have n : ¬ R b := fun q => dis b q y
      simp only [h,if_pos (Or.inl y : Y b ∨ R b),if_pos y,if_neg n]; unfold into; omega
    · by_cases q : R b
      · simp only [h,if_pos (Or.inr q : Y b ∨ R b),if_neg y,if_pos q]; unfold into; omega
      · have n : ¬ (Y b ∨ R b) := fun k => k.elim y q
        simp only [h,if_neg n,if_neg y,if_neg q]
        exact total_zero_of_all_zero fun _ _ => rfl
  have left : total G.verts (fun a => total G.verts (fun b => h a b)) ≤
      total G.verts (fun v => if Y v then outOf G m v else 0) := by
    refine total_le_total fun a _ => ?_
    by_cases y : Y a
    · rw [if_pos y]
      refine total_le_total fun b _ => ?_
      simp only [h]; split <;> omega
    · rw [if_neg y]
      refine Nat.le_of_eq (total_zero_of_all_zero fun b _ => ?_)
      simp only [h]
      by_cases q : Y b ∨ R b
      · rw [if_pos q]; exact Nat.eq_zero_of_not_pos fun p => y (closed a b p q)
      · rw [if_neg q]
  have mid : total G.verts (fun v => if Y v then outOf G m v else 0) + total G.verts (fun v => if Y v then l v else 0) ≤
      total G.verts (fun v => if Y v then into G m v else 0) + total G.verts (fun v => if Y v then g v else 0) := by
    rw [← total_add,← total_add]
    refine total_le_total fun v _ => ?_
    by_cases y : Y v
    · simp only [if_pos y]; exact gain v y
    · simp only [if_neg y]; omega
  omega

/-- An acyclic flow with at most four sources, each good for one line; two arcs into one site cost a line. -/
structure Four (G : Graph V) (r : V) (m : Arcs V) (S : V → Prop) : Prop where
  src : Sourced G m
  stop : ∀ b, m r b = 0
  four : sites G S ≤ 4
  gain : ∀ v, v ≠ r → outOf G m v ≤ into G m v + sites G (fun u => u = v ∧ S u)
  lose : ∀ v, v ≠ r → 2 ≤ into G m v → outOf G m v + 1 ≤ into G m v + sites G (fun u => u = v ∧ S u)

theorem sites_at (S : V → Prop) (v : V) [Decidable (S v)] : sites G (fun u => u = v ∧ S u) = if S v then 1 else 0 := by
  classical
  by_cases s : S v
  · rw [if_pos s]
    refine Nat.le_antisymm ?_ ?_
    · rw [← sites_eq (G:=G) v]; exact sites_mono fun u h => h.1
    · rw [← sites_eq (G:=G) v]; exact sites_mono fun u h => ⟨h,by rw [h]; exact s⟩
  · rw [if_neg s]
    apply Nat.eq_zero_of_not_pos; intro p
    obtain ⟨u,e,q⟩ := sites_some p
    exact s (e ▸ q)

theorem path_not_root {m : Arcs V} (stop : ∀ b, m r b = 0) {b : V} (p : PathTo m r b) : False := by
  cases p with
  | edge h => have := stop b; omega
  | step h _ => rename_i w _; have := stop w; omega

variable {m : Arcs V} {S T : V → Prop}

/-- Two targets, neither before the other. -/
theorem Four.two_in (F : Four G r m S) {s t : V} (ne : s ≠ t) (st : ¬ PathTo m s t) (ts : ¬ PathTo m t s) :
    into G m s + into G m t ≤ sites G (fun v => (PathTo m v s ∨ PathTo m v t) ∧ S v) := by
  classical
  have h := lines (G:=G) (m:=m) (Y:=fun v => PathTo m v s ∨ PathTo m v t) (R:=fun v => v = s ∨ v = t)
    (g:=fun v => if S v then 1 else 0) (l:=fun _ => 0) ?_ ?_ ?_
  · have e1 : total G.verts (fun v => if v = s ∨ v = t then into G m v else 0) = into G m s + into G m t := by
      have : (fun v => if v = s ∨ v = t then into G m v else 0) =
          fun v => (if v = s then into G m s else 0) + if v = t then into G m t else 0 := by
        funext v
        by_cases a : v = s
        · subst a; simp [ne]
        · by_cases b : v = t
          · subst b; simp [a]
          · simp [a,b]
      rw [this,total_add,total_ite_eq G.nodup (G.complete s),total_ite_eq G.nodup (G.complete t)]
    have e2 : total G.verts (fun v => if PathTo m v s ∨ PathTo m v t then (if S v then 1 else 0) else 0) =
        sites G (fun v => (PathTo m v s ∨ PathTo m v t) ∧ S v) := by
      unfold sites; refine total_congr fun v _ => ?_
      by_cases a : PathTo m v s ∨ PathTo m v t <;> by_cases b : S v <;> simp [a,b]
    rw [e1,e2] at h; omega
  · rintro a b p (q | q)
    · exact q.imp (.step p) (.step p)
    · rcases q with q | q
      · subst q; exact .inl (.edge p)
      · subst q; exact .inr (.edge p)
  · rintro v (q | q) (p | p)
    · subst q; exact PathTo.irrefl F.src p
    · subst q; exact st p
    · subst q; exact ts p
    · subst q; exact PathTo.irrefl F.src p
  · intro v y
    have vr : v ≠ r := fun q => by subst q; exact y.elim (path_not_root F.stop) (path_not_root F.stop)
    have := F.gain v vr; rw [sites_at] at this; exact this

/-- One target, and one site before it that may lose a line. -/
theorem Four.one_in (F : Four G r m S) (t : V) : into G m t ≤ sites G (fun v => PathTo m v t ∧ S v) ∧
    ∀ c, PathTo m c t → 2 ≤ into G m c → into G m t + 1 ≤ sites G (fun v => PathTo m v t ∧ S v) := by
  classical
  have key : ∀ l : V → Nat, (∀ v, PathTo m v t → outOf G m v + l v ≤ into G m v + if S v then 1 else 0) →
      into G m t + total G.verts (fun v => if PathTo m v t then l v else 0) ≤ sites G (fun v => PathTo m v t ∧ S v) := by
    intro l gain
    have h := lines (G:=G) (m:=m) (Y:=fun v => PathTo m v t) (R:=fun v => v = t) (g:=fun v => if S v then 1 else 0) (l:=l)
      (fun a b p q => q.elim (.step p) (fun e => by subst e; exact .edge p))
      (fun v q p => by subst q; exact PathTo.irrefl F.src p) gain
    have e1 : total G.verts (fun v => if v = t then into G m v else 0) = into G m t := by
      have : (fun v => if v = t then into G m v else 0) = fun v => if v = t then into G m t else 0 := by
        funext v; by_cases a : v = t
        · subst a; rfl
        · simp [a]
      rw [this,total_ite_eq G.nodup (G.complete t)]
    have e2 : total G.verts (fun v => if PathTo m v t then (if S v then 1 else 0) else 0) =
        sites G (fun v => PathTo m v t ∧ S v) := by
      unfold sites; refine total_congr fun v _ => ?_
      by_cases a : PathTo m v t <;> by_cases b : S v <;> simp [a,b]
    rw [e1,e2] at h; exact h
  have nr : ∀ v, PathTo m v t → v ≠ r := fun v p q => by subst q; exact path_not_root F.stop p
  constructor
  · have := key (fun _ => 0) (fun v p => by have := F.gain v (nr v p); rw [sites_at] at this; exact this)
    omega
  · intro c pc two
    have := key (fun v => if v = c then 1 else 0) (fun v p => by
      by_cases q : v = c
      · subst q; have := F.lose v (nr v p) two; rw [sites_at] at this; rw [if_pos rfl]; exact this
      · have := F.gain v (nr v p); rw [sites_at] at this; rw [if_neg q]; exact this)
    have e : total G.verts (fun v => if PathTo m v t then (if v = c then 1 else 0) else 0) = 1 := by
      have : (fun v => if PathTo m v t then (if v = c then 1 else 0) else 0) = fun v => if v = c then 1 else 0 := by
        funext v; by_cases q : v = c
        · subst q; simp [pc]
        · simp [q]
      rw [this,total_ite_eq G.nodup (G.complete c)]
    rw [e] at this; exact this

/-- A first member of a nonempty set. -/
theorem first_of (src : Sourced G m) {T : V → Prop} (some : ∃ x, T x) : ∃ x, T x ∧ ∀ y, T y → ¬ PathTo m y x := by
  classical
  have all : ∀ k x, sites G (fun v => PathTo m v x) = k → T x → ∃ x, T x ∧ ∀ y, T y → ¬ PathTo m y x := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x e tx
      by_cases h : ∃ y, T y ∧ PathTo m y x
      · obtain ⟨y,ty,p⟩ := h
        refine ih _ ?_ y rfl ty
        rw [← e]
        have drop := sites_drop (G:=G) (p:=fun v => PathTo m v x) (a:=y) p
        have le : sites G (fun v => PathTo m v y) ≤ sites G (fun v => PathTo m v x ∧ v ≠ y) :=
          sites_mono fun v q => ⟨q.trans p,fun w => by subst w; exact PathTo.irrefl src q⟩
        omega
      · exact ⟨x,tx,fun y ty p => h ⟨y,ty,p⟩⟩
  obtain ⟨x,tx⟩ := some
  exact all _ x rfl tx

theorem PathTo.first {x y : V} (p : PathTo m x y) : ∃ b, 0 < m x b ∧ (b = y ∨ PathTo m b y) := by
  cases p with
  | edge h => exact ⟨y,h,.inl rfl⟩
  | step h q => rename_i w; exact ⟨w,h,.inr q⟩
end Seven
#print axioms Seven.Four.one_in
#print axioms Seven.first_of
