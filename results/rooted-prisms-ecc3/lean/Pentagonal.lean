import GateLeaf
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y g h : V} {p : Nat}

def arc (i j : Fin 5) := (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=0)

def pent : Graph (Fin 5) where
  verts := List.finRange 5
  complete := List.mem_finRange
  nodup := List.nodup_finRange 5
  adj := fun i j => arc i j ∨ arc j i
  irrefl := by intro i; simp [arc]; omega
  symm := Or.symm

theorem pent_pair : Pair pent 0 2 3 := by
  refine ⟨⟨by decide,by simp [pent,arc]⟩,⟨by decide,by simp [pent,arc]⟩,by decide,?_⟩
  intro v h
  simp [Away,pent,arc] at h
  omega

omit [DecidableEq V] in
theorem Pair.small (s : Pair G r x y) : (far G r).length ≤ 2 := by
  classical
  have l : (far G r).length ≤ [x,y].length := by
    apply nodup_sub_length_le (Far.nodup _ _)
    intro v h
    simpa using s.full v ((Far.mem v).mp h)
  exact l

theorem pent_con : Connected pent := by
  have one (v : Fin 5) : ∃ n, WalkLen pent v 0 n := by
    have e : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
    have g : pent.adj 1 0 := by simp [pent,arc]
    have h : pent.adj 4 0 := by simp [pent,arc]
    rcases e with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,.refl _⟩
    · exact ⟨1,.step g (.refl _)⟩
    · exact ⟨2,.step (by simp [pent,arc] : pent.adj 2 1) (.step g (.refl _))⟩
    · exact ⟨2,.step (by simp [pent,arc] : pent.adj 3 4) (.step h (.refl _))⟩
    exact ⟨1,.step h (.refl _)⟩
  intro u v
  obtain ⟨_,a⟩ := one u
  obtain ⟨_,b⟩ := one v
  exact ⟨_,walkLen_trans a (walkLen_symm b)⟩

theorem pent_price : piRooted pent pent_con 0 1 = 5 := by
  have i : 0 < A pent 0 2 3 :=
    (positive _ _).mpr ⟨1,by simp [solo,pent,arc]⟩
  have j : 0 < A pent 0 3 2 :=
    (positive _ _).mpr ⟨4,by simp [solo,pent,arc]⟩
  have e : edge pent 2 3 = true := by simp [edge,pent,arc]
  rw [price pent_pair pent_con,e,show pent.order=5 by rfl]
  simp only [excess,↓reduceIte]; split <;> (try split) <;> omega

theorem pent_partner : Partner pent 0 5 := by
  have t : Partner pent 0 (piRooted pent pent_con 0 1) :=
    ⟨pent_con,(piRooted_spec _ _ _ _).1,four_far pent_con 0
    (Nat.le_trans pent_pair.small (by decide))⟩
  rw [pent_price] at t
  exact t

def FromPent (G : Graph V) (r : V) (p : Nat) : Prop :=
  ∀ ⦃W : Type⦄ [DecidableEq W] ⦃H : Graph W⦄ ⦃b : W⦄ ⦃q : Nat⦄,
    Partner H b q → HasRootedUpper (Cart pent H) (0,b) 1 (5*q) →
    HasRootedUpper (Cart G H) (r,b) 1 (p*q)

theorem use_pent (s : Pair G r x y) (e : G.adj x y)
    (gr : G.adj g r) (xg : G.adj x g) (hr : G.adj h r) (yh : G.adj y h)
    (n : g≠h) (le : G.order≤p) : FromPent G r p := by
  let f (i : Fin 5) := if i=0 then r else if i=1 then g else if i=2 then x else if i=3 then y else h
  have a {i j} (l : arc i j) : G.adj (f i) (f j) := by
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact G.symm gr
    · exact G.symm xg
    · exact e
    · exact yh
    exact hr
  have hom {i j} (l : pent.adj i j) : G.adj (f i) (f j) :=
    l.elim (fun i => a i) (fun i => G.symm (a i))
  have cov (v) (l : ∀ j, f j ≠ v) : G.adj v (f 0) := by
    apply Classical.byContradiction; intro bad
    rcases s.full v ⟨Ne.symm (l 0),bad⟩ with t|t
    · exact l 2 t.symm
    exact l 3 t.symm
  have size (L : List V) (m : ∀ i, f i ∈ L) : 5 ≤ L.length+0 := by
    have d := distinct_list s [g,h] (by simp [n]) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl <;> assumption)
    apply nodup_sub_length_le (ys:=L) d
    intro i l; simp at l
    rcases l with rfl|rfl|rfl|rfl|rfl
    · exact m 0
    · exact m 2
    · exact m 3
    · exact m 1
    exact m 4
  intro W _ H b q t up B mass
  exact extend t.odd up f hom cov size B (Nat.le_trans (Nat.mul_le_mul_right q le) mass)
end Prepub.TwoFar
