import SevenSolo

/-! # The unit law at a centre
    For every graph, every price and every number of pairs. `e` is an even site, the tied pairs are the odd pairs next to `e` and
    to no other even site. `D v = A v + B v / 2`.
    `units_law`: in a loss at the price, lend one pebble to a tied pair and take a smallest win of the one-layer board. Then
      4 · (arcs out of e) + 2 · (arcs from tied pairs to other sites)
        = 2 · D e + (sum of D over the tied pairs) + 1 + (lines into tied pairs) + 2 · (arcs into e from untied sites).
    `units_mod`: if all tied pairs are stacks, the units of the centre and the help from outside are 3 modulo 4.
    So a loss is always one unit short at each centre, and the help that the other sites must give is known modulo 4. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- Units of the centre `e`: a pebble in the root layer or a donor pair on `e` counts two, on a tied pair one. -/
noncomputable def units (G : Graph V) (r : V) (A B : Board V) (e : V) : Nat :=
  2 * (A e + B e / 2) + total G.verts fun u => if Tied G r B e u then A u + B u / 2 else 0

open Classical in
/-- Help from outside in `m`: a line into a tied pair counts one, an arc into `e` from an untied site two. -/
noncomputable def help (G : Graph V) (r : V) (B : Board V) (e : V) (m : Arcs V) : Nat :=
  (total G.verts fun u => if Tied G r B e u then into G m u else 0) + 2 * total G.verts fun u => if Tied G r B e u then 0 else m u e

open Classical in
/-- Arcs from tied pairs to sites other than `e`. -/
noncomputable def stray (G : Graph V) (r : V) (B : Board V) (e : V) (m : Arcs V) : Nat :=
  total G.verts fun u => if Tied G r B e u then outOf G m u - m u e else 0

/-- **The unit law.** -/
theorem units_law {p : Nat} (s : Short G r A B p) {e t : V} (ee : B e % 2 = 0) (er : e ≠ r) (T : Tied G r B e t) :
    ∃ m, Lean1 G r (debt A B t) m ∧ 4 * outOf G m e + 2 * stray G r B e m = units G r A B e + 1 + help G r B e m := by
  classical
  obtain ⟨m,L⟩ := lean_of (X:=debt A B t) s.up (by
    have := s.size
    have h : mass G (halfFloor B) = pairSum G B := rfl
    rw [debt,mass_add,mass_add,mass_single,h]; exact this)
  refine ⟨m,L,?_⟩
  obtain ⟨_,h1,h2,h3⟩ := one_debt s.bad s.ar s.br ee er T L.f
  have each : total G.verts (fun u => (if Tied G r B e u then 2 * outOf G m u else 0)) =
      total G.verts (fun u => (if Tied G r B e u then A u + B u / 2 else 0) + ((if Tied G r B e u then into G m u else 0) + if u = t then 1 else 0)) :=
    total_congr fun u _ => by
      by_cases k : Tied G r B e u
      · simp only [if_pos k]
        by_cases q : u = t
        · subst q; rw [if_pos rfl]; omega
        · rw [if_neg q]; have := (h3 u k q).1; omega
      · have q : u ≠ t := fun q => k (q ▸ T)
        simp only [if_neg k,if_neg q]
  rw [total_add,total_add,total_ite_eq G.nodup (G.complete t)] at each
  have split : total G.verts (fun u => (if Tied G r B e u then 2 * outOf G m u else 0)) =
      total G.verts (fun u => ((if Tied G r B e u then outOf G m u - m u e else 0) + if Tied G r B e u then outOf G m u - m u e else 0) +
        ((if Tied G r B e u then m u e else 0) + if Tied G r B e u then m u e else 0)) := total_congr fun u _ => by
    have := le_out (G:=G) m u e
    by_cases k : Tied G r B e u
    · simp only [if_pos k]; omega
    · simp only [if_neg k]
  rw [total_add,total_add,total_add] at split
  have ie : into G m e = total G.verts (fun u => (if Tied G r B e u then m u e else 0) + if Tied G r B e u then 0 else m u e) :=
    total_congr fun u _ => by by_cases k : Tied G r B e u <;> simp [k]
  rw [total_add] at ie
  unfold units help stray
  omega

/-- **The help is known modulo four** when every tied pair is a stack. -/
theorem units_mod {p : Nat} (s : Short G r A B p) {e t : V} (ee : B e % 2 = 0) (er : e ≠ r) (T : Tied G r B e t)
    (stacks : ∀ u, Tied G r B e u → 5 ≤ B u) : ∃ m, Lean1 G r (debt A B t) m ∧ (units G r A B e + help G r B e m) % 4 = 3 := by
  classical
  obtain ⟨m,L,h⟩ := units_law s ee er T
  obtain ⟨h0,_,_,h3⟩ := one_debt s.bad s.ar s.br ee er T L.f
  have z : stray G r B e m = 0 := total_zero_of_all_zero fun u _ => by
    by_cases k : Tied G r B e u
    · have to : ∀ b, 0 < m u b → b = e := by
        by_cases q : u = t
        · subst q; exact h0
        · exact (h3 u k q).2 (stacks u k)
      have := out_one (G:=G) to
      simp only [if_pos k]; omega
    · simp only [if_neg k]
  exact ⟨m,L,by omega⟩
end Seven
#print axioms Seven.units_law
#print axioms Seven.units_mod
