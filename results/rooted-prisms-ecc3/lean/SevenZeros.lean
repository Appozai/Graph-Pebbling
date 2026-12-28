import SevenWeights
import SevenBarrier

/-! # How far empty sites can keep a site from the root
    Let `G` have rooted price at most its order. Empty any set `S` of sites, not the root. Give every site a
    level: the root has level `0`, and going through a site of `S` costs one level.
    `walkers_worth`: pairs put on sites outside `S`, at least `(|S|+1)/2` of them, have total worth
    `sum 2^(-level) ≥ 1`.
    `zeros_far`: a site outside `S` of level `d` forces `|S| ≥ 2^(d+1) - 2`.
    `five_zeros`: with at most five empty sites every other site reaches, without entering `S`, the root or a
    site of `S` that is itself one free walk away from the root.
    `one_zero`: one empty site never cuts another site off from the root.
    Every order, no distance or connectivity hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

open Classical in
/-- Levels relative to a set of empty sites. -/
structure Levels (G : Graph V) (r : V) (S : V → Prop) (lev : V → Nat) : Prop where
  root : lev r = 0
  pos : ∀ v, S v → 1 ≤ lev v
  step : ∀ v u, v ≠ r → G.adj v u → lev v ≤ lev u + if S v then 1 else 0

variable {S : V → Prop} {lev : V → Nat}

theorem Levels.off (h : Levels G r S lev) : ¬ S r := fun s => by
  have := h.pos r s; have := h.root; omega

open Classical in
/-- The weights of a level function, cut off at `d`. -/
noncomputable def Levels.heights (h : Levels G r S lev) (d : Nat) : Heights G r where
  a := fun v => d - lev v
  b := fun v => d + (if S v then 1 else 0) - lev v
  lo := fun v => by split <;> omega
  hi := fun v => by split <;> omega
  top := fun v => by
    have := h.root
    by_cases s : S v
    · have := h.pos v s; rw [if_pos s]; omega
    · rw [if_neg s]; omega
  nbr := fun v u vr e => by have := h.step v u vr e; split at this <;> simp_all <;> omega

open Classical in
/-- **Worth of walkers.** Enough pairs outside `S` are worth a pebble at the root. -/
theorem walkers_worth (h : Levels G r S lev) (up : HasRootedUpper G r 1 G.order) (d : Nat) (u : V → Nat)
    (ur : u r = 0) (us : ∀ v, S v → u v = 0) (many : sites G S + 1 ≤ 2 * mass G u) :
    2 ^ d ≤ total G.verts fun v => u v * 2 ^ (d - lev v) := by
  let L : Board V := fun v => (if v = r ∨ S v then 0 else 1) + 2 * u v
  have one : ∀ l : List V, total l (fun _ => 1) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [total,List.length_cons] at *; omega
  have count : mass G L + (1 + sites G S) = G.order + 2 * mass G u := by
    have e : (1:Nat) = total G.verts (fun v => if v = r then 1 else 0) := by
      rw [total_ite_eq G.nodup (G.complete r)]
    rw [e]
    unfold mass sites
    rw [← total_scale_left,← total_add,← total_add,
      show G.order = total G.verts (fun _ => 1) from (one _).symm,← total_add]
    refine total_congr fun v _ => ?_
    by_cases a : v = r
    · subst a; have := h.off; simp [L,this]; omega
    · by_cases b : S v <;> simp [L,a,b] <;> omega
  have win : Solves G L r := up L (by omega)
  have t := (h.heights d).worth_delivers (k:=1) win
  have ar : (h.heights d).a r = d := by show d - lev r = d; rw [h.root]; rfl
  rw [ar,Nat.one_mul] at t
  refine Nat.le_trans t ?_
  refine total_le_total fun v _ => ?_
  unfold Heights.at_
  by_cases vr : v = r
  · subst vr; simp [L,ur]
  rw [if_neg vr]
  by_cases s : S v
  · simp [L,s,us v s]
  · have bv : (h.heights d).b v = d - lev v := by
      show d + (if S v then 1 else 0) - lev v = _; rw [if_neg s]; rfl
    have av : (h.heights d).a v = d - lev v := rfl
    have lv : L v = 1 + 2 * u v := by simp only [L]; rw [if_neg (fun q => q.elim vr s)]
    rw [av,bv,lv,Nat.sub_self,Nat.mul_zero,Nat.add_zero,show (1 + 2 * u v) / 2 = u v by omega]
    exact Nat.le_refl _

/-- **Levels cost empty sites.** A site of level `d` outside `S` needs `2^(d+1) - 2` empty sites. -/
theorem zeros_far (h : Levels G r S lev) (up : HasRootedUpper G r 1 G.order) {x : V} {d : Nat}
    (xs : ¬ S x) (far : d ≤ lev x) (xr : x ≠ r) : 2 ^ (d + 1) ≤ sites G S + 2 := by
  apply Classical.byContradiction
  intro lt
  have p := Nat.pow_pos (n := d) (show 0 < 2 by omega)
  rw [Nat.pow_succ] at lt
  have m : mass G (single x (2 ^ d - 1)) = 2 ^ d - 1 := mass_single G x _
  have t := walkers_worth h up d (single x (2 ^ d - 1)) (by simp [single,Ne.symm xr])
    (fun v s => by unfold single; rw [if_neg (fun e => xs (by rw [← e]; exact s))]) (by omega)
  have e : (total G.verts fun v => single x (2 ^ d - 1) v * 2 ^ (d - lev v)) = 2 ^ d - 1 := by
    refine Eq.trans (total_congr fun v _ => ?_) (total_ite_eq G.nodup (G.complete x) (2 ^ d - 1))
    unfold single
    by_cases q : v = x
    · subst q; rw [if_pos rfl,show d - lev v = 0 by omega]; simp
    · rw [if_neg q]; simp
  omega

/-- A free walk from `v` to the root. -/
def Free (G : Graph V) (r : V) (S : V → Prop) (v : V) : Prop :=
  v = r ∨ (¬ S v ∧ Way G (fun c => ¬ S c) r v)

/-- An empty site one free walk away from the root. -/
def Brink (G : Graph V) (r : V) (S : V → Prop) (z : V) : Prop := S z ∧ ∃ u, G.adj z u ∧ Free G r S u

theorem Free.back {v u : V} (f : Free G r S u) (a : G.adj v u) (s : ¬ S v) : Free G r S v := by
  rcases f with e | ⟨su,w⟩
  · subst e; exact .inr ⟨s,.edge a⟩
  · exact .inr ⟨s,.step a su w⟩

open Classical in
/-- **At most five empty sites.** Every other site walks freely to the root or to a brink site. -/
theorem five_zeros (up : HasRootedUpper G r 1 G.order) (sr : ¬ S r) (few : sites G S ≤ 5) {x : V}
    (xs : ¬ S x) (xr : x ≠ r) :
    Way G (fun c => ¬ S c) r x ∨ ∃ z, Brink G r S z ∧ Way G (fun c => ¬ S c) z x := by
  let near : V → Prop := fun v => Brink G r S v ∨ (¬ S v ∧ ∃ z, Brink G r S z ∧ Way G (fun c => ¬ S c) z v)
  let lev : V → Nat := fun v => if Free G r S v then 0 else if near v then 1 else 2
  have fr : Free G r S r := .inl rfl
  have h : Levels G r S lev := by
    refine ⟨if_pos fr,?_,?_⟩
    · intro v s
      have : ¬ Free G r S v := by
        rintro (e | e)
        · exact sr (e ▸ s)
        · exact e.1 s
      simp only [lev,if_neg this]; split <;> omega
    · intro v u vr a
      have top : lev v ≤ 2 := by simp only [lev]; split <;> (try split) <;> omega
      by_cases s : S v
      · rw [if_pos s]
        by_cases f : Free G r S u
        · have n : near v := .inl ⟨s,u,a,f⟩
          have : lev v ≤ 1 := by simp only [lev,if_pos n]; split <;> omega
          omega
        · have : 1 ≤ lev u := by simp only [lev,if_neg f]; split <;> omega
          omega
      · rw [if_neg s]
        by_cases f : Free G r S u
        · have : lev v = 0 := if_pos (f.back a s)
          omega
        · by_cases n : near u
          · have nv : near v := by
              rcases n with b | ⟨su,z,b,w⟩
              · exact .inr ⟨s,u,b,.edge a⟩
              · exact .inr ⟨s,z,b,.step a su w⟩
            have : lev v ≤ 1 := by simp only [lev,if_pos nv]; split <;> omega
            have : lev u = 1 := by simp only [lev,if_neg f,if_pos n]
            omega
          · have : lev u = 2 := by simp only [lev,if_neg f,if_neg n]
            omega
  by_cases f : Free G r S x
  · rcases f with e | e
    · exact absurd e xr
    · exact .inl e.2
  by_cases n : near x
  · rcases n with b | b
    · exact absurd b.1 xs
    · exact .inr b.2
  have l : 2 ≤ lev x := by simp only [lev,if_neg f,if_neg n]; omega
  have := zeros_far h up (d:=2) xs l xr
  omega

open Classical in
/-- **One empty site** cuts nothing off. -/
theorem one_zero (up : HasRootedUpper G r 1 G.order) {z x : V} (zr : z ≠ r) (xz : x ≠ z) (xr : x ≠ r) :
    Way G (fun c => c ≠ z) r x := by
  let S : V → Prop := fun v => v = z
  let lev : V → Nat := fun v => if Free G r S v then 0 else 1
  have h : Levels G r S lev := by
    refine ⟨if_pos (.inl rfl),?_,?_⟩
    · intro v s
      have : ¬ Free G r S v := by
        rintro (e | e)
        · exact zr (s.symm.trans e)
        · exact e.1 s
      simp only [lev,if_neg this]; omega
    · intro v u vr a
      by_cases s : S v
      · rw [if_pos s]; simp only [lev]; split <;> omega
      · rw [if_neg s]
        by_cases f : Free G r S u
        · have : lev v = 0 := if_pos (f.back a s)
          omega
        · have : lev u = 1 := if_neg f
          have : lev v ≤ 1 := by simp only [lev]; split <;> omega
          omega
  by_cases f : Free G r S x
  · rcases f with e | e
    · exact absurd e xr
    · exact e.2
  have one : sites G S = 1 := sites_eq z
  have := zeros_far h up (d:=1) (x:=x) xz (by simp only [lev,if_neg f]; omega) xr
  omega
end Seven
#print axioms Seven.walkers_worth
#print axioms Seven.zeros_far
#print axioms Seven.five_zeros
#print axioms Seven.one_zero
