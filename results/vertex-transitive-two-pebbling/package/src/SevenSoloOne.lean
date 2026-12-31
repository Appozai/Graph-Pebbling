import SevenSolo

/-! # One tied stack
    `Solo.alone`: `Solo` with exactly one tied pair `t`. If no odd path of the prism joins the donor pebbles of `t` and `x0`, and
    the call of `t` is even, or `(call + 1) / 2` is odd, there is no loss. Six pairs give call 5 or 6, so both hold there. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- The line that leaves `x0` and reaches `t` runs on sites with a pebble in the root layer. -/
theorem way_of_line {Y : Board V} {m : Arcs V} {e t x0 : V} (L : Lean1 G r Y m) (ee : B e % 2 = 0) (T : Tied G r B e t)
    (one : ∀ v, A v ≤ 1) (sm : ∀ v, v ≠ t → v ≠ x0 → B v ≤ 1) (b3 : B x0 ≤ 3) (tx : t ≠ x0)
    (lo : ∀ v, PathTo m v t → v ≠ x0 → Y v ≤ 1) (l0 : Y x0 ≤ 2) (le : ∀ v, PathTo m v t → Y v ≤ A v + B v / 2)
    (ne : ¬ PathTo m e t) (i : 1 ≤ into G m t) :
    Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (t,1) (x0,1) := by
  have root : ∀ {v w}, PathTo m v w → v ≠ r := fun p => Tense.not_root L.f p
  have gain : ∀ v, PathTo m v t → outOf G m v ≤ into G m v + if v = x0 then 1 else 0 := fun v q => by
    have h := L.f.bal v (root q)
    by_cases k : v = x0
    · rw [if_pos k]; rw [k] at h ⊢; omega
    · rw [if_neg k]; have := lo v q k; omega
  have src : PathTo m x0 t := by
    apply Classical.byContradiction; intro no
    have := dry L.src (t:=t) fun v q => by have := gain v q; rw [if_neg (fun k : v = x0 => no (k ▸ q))] at this; exact this
    omega
  have oddA : ∀ v, PathTo m v t → A v % 2 = 1 := fun v q => by
    have h := L.f.bal v (root q)
    have o := q.out_pos (G:=G)
    have := one v; have := le v q
    by_cases k : v = x0
    · have z := dry L.src (t:=v) fun w p => by
        have := gain w (p.trans q); rw [if_neg (fun j : w = x0 => PathTo.irrefl L.src (by rw [k,← j] at p; exact p))] at this; exact this
      subst k; omega
    · have := one_enters L.src (s:=x0) (u:=v) fun w p => gain w (p.trans q)
      have := sm v (fun j => PathTo.irrefl L.src (j ▸ q)) k
      omega
  have walk : ∀ {v y}, PathTo m v y → y = t → Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (t,1) (v,0) := by
    intro v y q
    induction q with
    | @edge v y h =>
      intro k; subst k
      have a := L.f.adj v y h
      have odd : B v % 2 = 1 := by
        apply Classical.byContradiction; intro z
        exact ne (T.only v (G.symm a) (by omega) ▸ .edge h)
      exact .step (c:=(v,1)) (Or.inl ⟨rfl,show (0 : Fin 2) ≠ 1 by decide⟩) (by show B v % 2 = 1; exact odd) (.edge (Or.inr ⟨rfl,a⟩))
    | @step v w y h q ih =>
      intro k
      exact .step (c:=(w,0)) (Or.inr ⟨rfl,L.f.adj v w h⟩) (by show A w % 2 = 1; exact oddA w (k ▸ q)) (ih k)
  exact .step (c:=(x0,0)) (Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩) (by show A x0 % 2 = 1; exact oddA x0 src) (walk src rfl)

theorem Solo.alone {p : Nat} {e x0 t : V} (S : Solo G r A B p e x0) (T : Tied G r B e t) (only : ∀ v, Tied G r B e v → v = t)
    (sm : ∀ v, v ≠ t → v ≠ x0 → B v ≤ 1) (b3 : B x0 ≤ 3)
    (far : ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (t,1) (x0,1))
    (val : (A t + B t / 2) % 2 = 0 ∨ (A t + B t / 2 + 1) / 2 % 2 = 1) : False := by
  have tx : t ≠ x0 := fun q => S.xt (q ▸ T)
  have te : t ≠ e := adj_ne T.xe
  have untied : ∀ {m : Arcs V} {v}, Sourced G m → PathTo m v t → ¬ Tied G r B e v := fun src q k => PathTo.irrefl src (only _ k ▸ q)
  by_cases ev : (A t + B t / 2) % 2 = 0
  · obtain ⟨m,H⟩ := S.lend T
    have h1 := H.tt
    have nt : ∀ {v}, PathTo m v t → v ≠ t := fun q k => PathTo.irrefl H.src (k ▸ q)
    refine far (way_of_line ⟨H.f,H.src,H.no⟩ S.ee T S.one sm b3 tx (fun v q k => ?_) ?_ (fun v q => ?_)
      (Tense.not_e H.src (H.sends T)) (by omega))
    · rw [debt_at,if_neg (nt q)]; exact S.low v (Tense.not_root H.f q) (untied H.src q) k
    · rw [debt_at,if_neg tx.symm]; exact S.x2
    · rw [debt_at,if_neg (nt q)]; exact Nat.le_refl _
  · have half := val.resolve_left ev
    by_cases de : A e + B e / 2 = 0
    · -- `e` is empty: an odd number of arcs enters it
      let X : Board V := fun v => A v + B v / 2 + (if v = t then 1 else 0) + (if v = t then 1 else 0) - (if v = x0 then 1 else 0)
      obtain ⟨m,L⟩ := lean_of (X:=X) S.s.up (S.mass_shift (t:=t) (t':=t) fun v => by
        simp only [X]
        by_cases q : v = x0
        · have := S.x1; rw [if_pos q,q]; omega
        · rw [if_neg q]; omega)
      have quiet : ∀ v, v ≠ r → v ≠ t → X v ≤ 1 := fun v vr n => by
        have := S.quiet vr (fun k => n (only v k)); simp only [X,if_neg n]; omega
      have g : ∀ v, v ≠ r → v ≠ t → outOf G m v ≤ into G m v := fun v vr n => by
        have := L.f.bal v vr; have := quiet v vr n; omega
      have z := dry L.src (t:=t) fun v q => g v (Tense.not_root L.f q) fun k => PathTo.irrefl L.src (k ▸ q)
      have ht := L.f.bal t T.xr
      simp only [X,if_true,if_neg tx] at ht
      have f : Flow G r (fun v => if v = t then A t + B t / 2 + 1 else X v) m := by
        refine ⟨L.f.adj,L.f.stop,?_,fun v vr => ?_⟩
        · have := L.f.hit; simp only [if_neg T.xr.symm]; exact this
        · by_cases q : v = t
          · subst q; simp only [if_true]; omega
          · simp only [if_neg q]; exact L.f.bal v vr
      have H := S.tense T (X:=fun v => if v = t then A t + B t / 2 + 1 else X v) ⟨f,L.src,L.no⟩ fun v => by
        rw [debt_at]
        by_cases q : v = t
        · subst q; simp only [if_true]; omega
        · simp only [if_neg q,X]; omega
      have h1 := H.tt
      have h2 := H.te
      have h3 := H.sends T
      -- every arc into `e` leaves `t`
      have all : into G m e = m t e := by
        refine Eq.trans (total_congr fun v _ => ?_) (total_ite_eq G.nodup (G.complete t) (m t e))
        by_cases q : v = t
        · rw [if_pos q,q]
        · rw [if_neg q]
          refine Nat.eq_zero_of_not_pos fun k => ?_
          have vr : v ≠ r := fun j => by have := L.f.stop e; rw [j] at k; omega
          have o := le_out (G:=G) m v e
          have i := g v vr q
          have : PathTo m t v := by
            apply Classical.byContradiction; intro no
            have := dry L.src (t:=v) fun w p => g w (Tense.not_root L.f p) fun j => no (j ▸ p)
            omega
          obtain ⟨c,a,b⟩ := this.first
          have ce := H.to c a
          rw [ce] at b
          rcases b with b | b
          · exact G.irrefl e (by have := L.f.adj v e k; rwa [← b] at this)
          · exact PathTo.irrefl L.src (b.trans (.edge k))
      rw [H.arcs] at h1
      omega
    · -- `e` has one pebble: it is lent to `t`
      have d1 := S.de
      let X : Board V := fun v => A v + B v / 2 + (if v = t then 2 else 0) - (if v = e then 1 else 0)
      have eqn : addBoard X (single e 1) = addBoard (addBoard A (halfFloor B)) (single t 2) := by
        funext v; simp only [X,addBoard,single,halfFloor]
        by_cases q : v = e
        · subst q; simp only [if_true]; omega
        · simp only [if_neg q]; omega
      have k := congrArg (mass G) eqn
      rw [mass_add,mass_add,mass_add,mass_single,mass_single] at k
      have hp : mass G (halfFloor B) = pairSum G B := rfl
      have sz := S.s.size
      obtain ⟨m,L⟩ := lean_of (X:=X) S.s.up (by omega)
      have hx : ∀ v, v ≠ t → X v ≤ A v + B v / 2 := fun v n => by simp only [X,if_neg n]; omega
      have ht := L.f.bal t T.xr
      have he := L.f.bal e S.er
      simp only [X,if_true,if_neg te,if_neg te.symm] at ht he
      by_cases i : into G m t = 0
      · have f : Flow G r (fun v => if v = t then A t + B t / 2 + 1 else X v) m := by
          refine ⟨L.f.adj,L.f.stop,?_,fun v vr => ?_⟩
          · have := L.f.hit; simp only [if_neg T.xr.symm]; exact this
          · by_cases q : v = t
            · subst q; simp only [if_true]; omega
            · simp only [if_neg q]; exact L.f.bal v vr
        have H := S.tense T (X:=fun v => if v = t then A t + B t / 2 + 1 else X v) ⟨f,L.src,L.no⟩ fun v => by
          rw [debt_at]
          by_cases q : v = t
          · subst q; simp only [if_true]; omega
          · simp only [if_neg q]; have := hx v q; omega
        have := H.te
        omega
      · have nt : ∀ {v}, PathTo m v t → v ≠ t := fun q k => PathTo.irrefl L.src (k ▸ q)
        have lo : ∀ v, PathTo m v t → v ≠ x0 → X v ≤ 1 := fun v q k => by
          have := hx v (nt q); have := S.low v (Tense.not_root L.f q) (untied L.src q) k; omega
        refine far (way_of_line L S.ee T S.one sm b3 tx lo (by have := hx x0 tx.symm; have := S.x2; omega)
          (fun v q => hx v (nt q)) (fun q => ?_) (by omega))
        -- `e` is empty in this board, and at most one arc enters it
        have o := q.out_pos (G:=G)
        have := one_enters L.src (s:=x0) (u:=e) fun v p => by
          have pt := p.trans q
          have h := L.f.bal v (Tense.not_root L.f p)
          by_cases k : v = x0
          · have := hx x0 tx.symm; have := S.x2; rw [if_pos k]; rw [k] at h ⊢; omega
          · rw [if_neg k]; have := lo v pt k; omega
        omega
end Seven
#print axioms Seven.way_of_line
#print axioms Seven.Solo.alone
