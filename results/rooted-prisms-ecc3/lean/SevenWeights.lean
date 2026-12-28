import SevenOneCopy

/-! # Weight certificates
    Every site gets two exponents `a ≤ b ≤ a+1`. A pebble arriving at `v` is worth `2^(a v)`; a pair leaving `v`
    is worth `2^(b v)`, which is at least the worth of an arrival at any neighbour. Where `a = b` a lone pebble
    is worth nothing and lets one pebble through at full value; where `b = a+1` every pebble counts and passing
    costs half. The total worth never grows, so a small total proves that a board cannot deliver.

    `weight_law`: if such weights prove that `C` cannot put two pebbles on `r`, then some board that cannot put
    one there has at least `odd sites + pairs - 1` pebbles. Any graph, any distance, no connectivity. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

structure Heights (G : Graph V) (r : V) where
  a : V → Nat
  b : V → Nat
  lo : ∀ v, a v ≤ b v
  hi : ∀ v, b v ≤ a v + 1
  top : ∀ v, b v ≤ a r
  nbr : ∀ v u, v ≠ r → G.adj v u → a u ≤ b v

namespace Heights
variable (h : Heights G r)

/-- Worth of `m` pebbles at `v`. -/
def at_ (v : V) (m : Nat) : Nat :=
  if v = r then m * 2 ^ h.a r else m / 2 * 2 ^ h.b v + m % 2 * (2 ^ h.b v - 2 ^ h.a v)

def worth (C : Board V) : Nat := total G.verts fun v => h.at_ v (C v)

theorem pow_ab (v : V) : 2 ^ h.a v ≤ 2 ^ h.b v ∧ 2 ^ h.b v ≤ 2 * 2 ^ h.a v := by
  have l := h.lo v; have u := h.hi v
  rcases (show h.b v = h.a v ∨ h.b v = h.a v + 1 by omega) with e | e
  · rw [e]; omega
  · rw [e,Nat.pow_succ]; omega

theorem at_add (v : V) (m : Nat) : h.at_ v (m + 1) ≤ h.at_ v m + 2 ^ h.a v := by
  unfold at_
  by_cases vr : v = r
  · subst vr; simp only [if_true]; rw [Nat.succ_mul]; exact Nat.le_refl _
  · simp only [if_neg vr]
    have ⟨l,u⟩ := h.pow_ab v
    rcases Nat.mod_two_eq_zero_or_one m with e | e
    · have e1 : (m+1)/2 = m/2 := by omega
      have e2 : (m+1)%2 = 1 := by omega
      rw [e1,e2,e]; omega
    · have e1 : (m+1)/2 = m/2+1 := by omega
      have e2 : (m+1)%2 = 0 := by omega
      rw [e1,e2,e,Nat.succ_mul]; omega

theorem at_two (v : V) {m : Nat} (two : 2 ≤ m) : h.at_ v (m - 2) + 2 ^ h.b v ≤ h.at_ v m := by
  unfold at_
  by_cases vr : v = r
  · subst vr
    simp only [if_true]
    obtain ⟨k,rfl⟩ : ∃ k, m = k + 2 := ⟨m-2,by omega⟩
    have t := Nat.pow_le_pow_right (show 0 < 2 by omega) (h.top v)
    rw [show k + 2 - 2 = k by omega,Nat.add_mul]; omega
  · simp only [if_neg vr]
    have e1 : m/2 = (m-2)/2+1 := by omega
    have e2 : m%2 = (m-2)%2 := by omega
    rw [e1,e2,Nat.succ_mul]; omega

/-- A move never raises the worth. -/
theorem worth_step {B B' : Board V} (s : Step G B B') : h.worth B' ≤ h.worth B := by
  obtain ⟨u,v,e,two,eu,ev,rest⟩ := s
  have uv : u ≠ v := fun q => G.irrefl u (q ▸ e)
  have key : total G.verts (fun w => h.at_ w (B' w) + if w = u then 2 ^ h.b u else 0) ≤
      total G.verts (fun w => h.at_ w (B w) + if w = v then 2 ^ h.a v else 0) := by
    refine total_le_total fun w _ => ?_
    by_cases wu : w = u
    · subst wu
      rw [if_pos rfl,if_neg uv]
      have := h.at_two w two
      rw [show B' w = B w - 2 by omega]; omega
    · by_cases wv : w = v
      · subst wv
        rw [if_neg wu,if_pos rfl,ev]
        have := h.at_add w (B w); omega
      · rw [if_neg wu,if_neg wv,rest w wu wv]; omega
  rw [total_add,total_add,total_ite_eq G.nodup (G.complete u),total_ite_eq G.nodup (G.complete v)] at key
  have le : 2 ^ h.a v ≤ 2 ^ h.b u := by
    apply Nat.pow_le_pow_right (by omega)
    by_cases ur : u = r
    · subst ur; have := h.lo v; have := h.top v; have := h.lo u; omega
    · exact h.nbr u v ur e
  unfold worth; omega

theorem worth_reach {B B' : Board V} (s : Reach G B B') : h.worth B' ≤ h.worth B := by
  induction s with
  | refl => exact Nat.le_refl _
  | tail _ e ih => exact Nat.le_trans (h.worth_step e) ih

/-- Delivering `k` pebbles needs worth `k * 2^(a r)`. -/
theorem worth_delivers {C : Board V} {k : Nat} (d : Delivers G C r k) : k * 2 ^ h.a r ≤ h.worth C := by
  obtain ⟨E,re,ke⟩ := d
  refine Nat.le_trans ?_ (h.worth_reach re)
  have t : total G.verts (fun w => if w = r then k * 2 ^ h.a r else 0) ≤ h.worth E := by
    refine total_le_total fun w _ => ?_
    by_cases wr : w = r
    · subst wr; rw [if_pos rfl]; unfold at_; rw [if_pos rfl]; exact Nat.mul_le_mul_right _ ke
    · rw [if_neg wr]; exact Nat.zero_le _
  rwa [total_ite_eq G.nodup (G.complete r)] at t

/-- All exponents raised to at least `e`. -/
def trim (e : Nat) (le : e ≤ h.a r) : Heights G r where
  a := fun v => max (h.a v) e
  b := fun v => max (h.b v) e
  lo := fun v => by have := h.lo v; omega
  hi := fun v => by have := h.hi v; omega
  top := fun v => by have := h.top v; omega
  nbr := fun v u vr e => by have := h.nbr v u vr e; omega

/-- Every exponent `0`: only pairs count. -/
def flat : Heights G r where
  a := fun _ => 0
  b := fun _ => 0
  lo := fun _ => Nat.le_refl _
  hi := fun _ => by omega
  top := fun _ => Nat.le_refl _
  nbr := fun _ _ _ _ => Nat.le_refl _
end Heights

theorem total_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    total l (fun x => f x * c) = total l f * c := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total,ih,Nat.add_mul]

theorem oddCount_total (G : Graph V) (C : Board V) : oddCount G C = total G.verts fun v => C v % 2 := by
  have a := mass_eq_two_pairSum_add_odd G C
  have b : mass G C = 2 * pairSum G C + total G.verts fun v => C v % 2 := by
    unfold mass pairSum
    rw [Nat.mul_comm 2,← total_mul_right,← total_add]
    exact total_congr fun v _ => by omega
  omega

/-- A least element of a nonempty set of sites. -/
theorem exists_least {P : V → Prop} (f : V → Nat) (ex : ∃ v, P v) : ∃ v, P v ∧ ∀ u, P u → f v ≤ f u := by
  classical
  obtain ⟨v,hv⟩ := ex
  generalize en : f v = n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    by_cases least : ∀ u, P u → f v ≤ f u
    · exact ⟨v,hv,least⟩
    · obtain ⟨u,hu⟩ := Classical.not_forall.1 least
      obtain ⟨pu,lt⟩ := Classical.not_imp.1 hu
      exact ih (f u) (by omega) u pu rfl

open Classical in
/-- **Weight law.** If some weights prove that `C` does not put two pebbles on `r`, a board with at least
    `odd sites + pairs - 1` pebbles does not put one there. -/
theorem weight_law (h : Heights G r) {C : Board V} (r0 : C r = 0) (small : h.worth C < 2 * 2 ^ h.a r) :
    ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
  by_cases none : ∀ v, C v ≤ 1
  · refine ⟨C,fun s => ?_,?_⟩
    · have t := (Heights.flat (G:=G) (r:=r)).worth_delivers (C:=C) (k:=1) s
      have z : (Heights.flat (G:=G) (r:=r)).worth C = 0 :=
        total_zero_of_all_zero fun v _ => by
          unfold Heights.at_ Heights.flat
          by_cases vr : v = r
          · subst vr; simp [r0]
          · have := none v; simp only [if_neg vr]; rw [show C v / 2 = 0 by omega]; simp
      rw [z] at t; simp [Heights.flat] at t
    · have f0 : pairSum G C = 0 := total_zero_of_all_zero fun v _ => by have := none v; omega
      have := mass_eq_two_pairSum_add_odd G C; omega
  · obtain ⟨v1,hv1⟩ := Classical.not_forall.1 none
    obtain ⟨v0,two,least⟩ := exists_least (P := fun v => 2 ≤ C v) h.b ⟨v1,by omega⟩
    have v0r : v0 ≠ r := fun q => by rw [q,r0] at two; omega
    let e := h.b v0
    let g := h.trim e (h.top v0)
    have ga : ∀ v, g.a v = max (h.a v) e := fun _ => rfl
    have gb : ∀ v, g.b v = max (h.b v) e := fun _ => rfl
    have gr : g.a r = h.a r := by rw [ga]; have := h.top v0; omega
    -- the odd sites that cost half under the raised weights
    let cut : V → Nat := fun v => if g.b v = g.a v then 0 else C v % 2
    let D := total G.verts cut
    let k := (pairSum G C + D) / 2
    let L : Board V := fun v => (C v % 2 - cut v) + if v = v0 then 2 * k else 0
    have g0 : g.b v0 = g.a v0 := by rw [ga,gb]; have := h.lo v0; omega
    -- the worth of `C` pays for all pairs and all cut sites
    have paid : (pairSum G C + D) * 2 ^ e ≤ h.worth C := by
      have t : total G.verts (fun v => (C v / 2 + cut v) * 2 ^ e) ≤ h.worth C := by
        refine total_le_total fun v _ => ?_
        by_cases vr : v = r
        · subst vr; simp only [cut,r0]; simp
        · unfold Heights.at_; rw [if_neg vr,Nat.add_mul]
          refine Nat.add_le_add ?_ ?_
          · by_cases p : 2 ≤ C v
            · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (least v p))
            · rw [show C v / 2 = 0 by omega]; simp
          · by_cases q : g.b v = g.a v
            · simp only [cut,if_pos q]; simp
            · simp only [cut,if_neg q]
              refine Nat.mul_le_mul_left _ ?_
              have lo := h.lo v; have hi := h.hi v
              rw [ga,gb] at q
              have q1 : h.b v = h.a v + 1 := by omega
              have q2 : e ≤ h.a v := by omega
              have := Nat.pow_le_pow_right (show 0 < 2 by omega) q2
              rw [q1,Nat.pow_succ]; omega
      rwa [total_mul_right,total_add] at t
    have cutle : ∀ v, cut v ≤ C v % 2 := by
      intro v; simp only [cut]; split <;> omega
    refine ⟨L,fun s => ?_,?_⟩
    · have t := g.worth_delivers (k:=1) s
      have w : g.worth L ≤ k * 2 ^ e := by
        have u : g.worth L ≤ total G.verts (fun v => if v = v0 then k * 2 ^ e else 0) := by
          refine total_le_total fun v _ => ?_
          by_cases v0v : v = v0
          · subst v0v
            unfold Heights.at_
            have eb : g.b v = e := by rw [gb]; omega
            rw [if_neg v0r,if_pos rfl,← g0,Nat.sub_self,Nat.mul_zero,Nat.add_zero,eb]
            refine Nat.mul_le_mul_right _ ?_
            simp only [L,if_true]; omega
          · rw [if_neg v0v]
            have lv : L v = C v % 2 - cut v := by simp only [L,if_neg v0v]; omega
            unfold Heights.at_
            by_cases vr : v = r
            · rw [if_pos vr,lv]; subst vr; simp [r0]
            · rw [if_neg vr,lv,show (C v % 2 - cut v) / 2 = 0 by omega,Nat.zero_mul,Nat.zero_add]
              by_cases q : g.b v = g.a v
              · rw [q,Nat.sub_self]; simp
              · rw [show C v % 2 - cut v = 0 by simp only [cut,if_neg q]; omega]; simp
        rwa [total_ite_eq G.nodup (G.complete v0)] at u
      have half : 2 * (k * 2 ^ e) ≤ (pairSum G C + D) * 2 ^ e := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      rw [gr] at t; omega
    · have m : mass G L + D = oddCount G C + 2 * k := by
        have a : mass G L = total G.verts (fun v => C v % 2 - cut v) + 2 * k := by
          show total G.verts (fun v => (C v % 2 - cut v) + if v = v0 then 2 * k else 0) = _
          rw [total_add,total_ite_eq G.nodup (G.complete v0)]
        have b : total G.verts (fun v => C v % 2 - cut v) + D = oddCount G C := by
          rw [oddCount_total,← total_add]
          exact total_congr fun v _ => by have := cutle v; omega
        omega
      omega

/-- **No counterexample has a one-copy certificate.** At total `2p`, every choice of weights gives the donor
    layer of a losing prism board the worth of two pebbles on the root. -/
theorem loss_worth {p : Nat} (up : HasRootedUpper G r 1 p) {A B : Board V}
    (big : 2 * p ≤ mass G A + mass G B) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (h : Heights G r) :
    2 * 2 ^ h.a r ≤ h.worth B := by
  apply Classical.byContradiction
  intro lt
  obtain ⟨L,lose,m⟩ := weight_law h (B_root_zero up big bad) (by omega)
  have := gap_pos up bad big
  exact lose (up L (by omega))
end Seven
#print axioms Seven.weight_law
#print axioms Seven.loss_worth
