import SevenStraight

/-! # One even centre and one other pair
    `Solo`: all pairs but at most one (`x0`, worth at most two) are odd and tied to the even site `e`. Any number of pairs.
    `call` = `A + B / 2` at a tied pair. In a smallest win of the board with one pebble lent to `t`, everything is used
    (`one_debt`), so a pair whose call has the wrong parity needs a line from outside. Only `x0` can send one, and only one.
    Results, all for losses at the price:
    `callers`     two such pairs cannot both be served;
    `one_even`    a pair with even call next to pairs of call one: impossible, unless another pair has even call;
    `two_evens`   exactly two pairs with even call and the rest of call one: impossible;
    `one_stack`   one pair with odd call and the rest of call one: impossible (at least two pairs, three if all have call one). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- All pairs but `x0` are tied to `e`. -/
structure Solo (G : Graph V) (r : V) (A B : Board V) (p : Nat) (e x0 : V) : Prop where
  s : Short G r A B p
  er : e ≠ r
  ee : B e % 2 = 0
  one : ∀ v, A v ≤ 1
  low : ∀ v, v ≠ r → ¬ Tied G r B e v → v ≠ x0 → A v + B v / 2 ≤ 1
  x2 : A x0 + B x0 / 2 ≤ 2
  x1 : 1 ≤ A x0 + B x0 / 2
  xt : ¬ Tied G r B e x0
  xr : x0 ≠ r
  de : A e + B e / 2 ≤ 1

/-- One pebble more at `t`. -/
def debt (A B : Board V) (t : V) : Board V := addBoard (addBoard A (halfFloor B)) (single t 1)

theorem debt_at (t v : V) : debt A B t v = A v + B v / 2 + if v = t then 1 else 0 := by
  simp only [debt,addBoard,halfFloor,single]

theorem Flow.up {X Y : Board V} {m : Arcs V} (f : Flow G r X m) (le : ∀ v, X v ≤ Y v) : Flow G r Y m :=
  ⟨f.adj,f.stop,by have := f.hit; have := le r; omega,fun v vr => by have := f.bal v vr; have := le v; omega⟩

/-- A smallest win. -/
structure Lean1 (G : Graph V) (r : V) (X : Board V) (m : Arcs V) : Prop where
  f : Flow G r X m
  src : Sourced G m
  no : ∀ a c b, G.adj a b → 0 < m a c → ¬ PathTo m c b

theorem lean_of {p : Nat} {X : Board V} (up : HasRootedUpper G r 1 p) (big : p ≤ mass G X) : ∃ m, Lean1 G r X m := by
  obtain ⟨m,f,src,no⟩ := strict_flow (up X big)
  exact ⟨m,f,src,no⟩

/-- What `one_debt` says, for a smallest win. -/
structure Tense (G : Graph V) (r : V) (A B : Board V) (e t : V) (m : Arcs V) : Prop where
  src : Sourced G m
  no : ∀ a c b, G.adj a b → 0 < m a c → ¬ PathTo m c b
  f : Flow G r (debt A B t) m
  to : ∀ b, 0 < m t b → b = e
  tt : 2 * outOf G m t = A t + B t / 2 + 1 + into G m t
  te : 2 * outOf G m e = A e + B e / 2 + into G m e
  rest : ∀ u, Tied G r B e u → u ≠ t → 2 * outOf G m u = A u + B u / 2 + into G m u ∧ (5 ≤ B u → ∀ b, 0 < m u b → b = e)

namespace Solo
variable {p : Nat} {e x0 t : V} {m : Arcs V}

theorem tense (S : Solo G r A B p e x0) (T : Tied G r B e t) {X : Board V} (L : Lean1 G r X m) (le : ∀ v, X v ≤ debt A B t v) :
    Tense G r A B e t m := by
  have f := L.f.up le
  obtain ⟨a,b,c,d⟩ := one_debt S.s.bad S.s.ar S.s.br S.ee S.er T f
  exact ⟨L.src,L.no,f,a,b,c,d⟩

theorem lend (S : Solo G r A B p e x0) (T : Tied G r B e t) : ∃ m, Tense G r A B e t m := by
  obtain ⟨m,L⟩ := lean_of (X:=debt A B t) S.s.up (by
    have := S.s.size
    have h : mass G (halfFloor B) = pairSum G B := rfl
    rw [debt,mass_add,mass_add,mass_single,h]; exact this)
  exact ⟨m,S.tense T L fun _ => Nat.le_refl _⟩

end Solo

namespace Tense
variable {p : Nat} {e x0 t u : V} {m : Arcs V}

theorem of_no (no : ∀ a c b, G.adj a b → 0 < m a c → ¬ PathTo m c b) (hu : 0 < m u e) {v : V} (T : Tied G r B e v) :
    ¬ PathTo m v u := fun p => by
  obtain ⟨c,h,q⟩ := p.first
  rcases q with q | q
  · exact no v c e T.xe h (by rw [q]; exact .edge hu)
  · exact no v c e T.xe h (q.trans (.edge hu))

theorem not_e (src : Sourced G m) (hu : 0 < m u e) : ¬ PathTo m e u := fun p => PathTo.irrefl src (p.trans (.edge hu))

theorem sends (H : Tense G r A B e t m) (T : Tied G r B e t) : 0 < m t e := by
  have := H.tt; have b := T.b
  obtain ⟨c,h⟩ := of_out (show 0 < outOf G m t by omega)
  exact H.to c h ▸ h

theorem arcs (H : Tense G r A B e t m) : outOf G m t = m t e := out_one H.to

theorem gain (H : Tense G r A B e t m) (S : Solo G r A B p e x0) {v : V} (vr : v ≠ r) (vt : ¬ Tied G r B e v) (n : v ≠ t) :
    outOf G m v ≤ into G m v + if v = x0 then 1 else 0 := by
  have h := H.f.bal v vr
  rw [debt_at,if_neg n] at h
  by_cases q : v = x0
  · rw [if_pos q]; have := S.x2; rw [q] at h ⊢; omega
  · rw [if_neg q]; have := S.low v vr vt q; omega

theorem not_root {X : Board V} (f : Flow G r X m) {v w : V} (p : PathTo m v w) : v ≠ r := fun q => path_not_root f.stop (q ▸ p)

/-- **Two callers.** -/
theorem callers (H : Tense G r A B e t m) (S : Solo G r A B p e x0) (T : Tied G r B e t) {u w : V} (ne : u ≠ w)
    (hu : 0 < m u e) (hw : 0 < m w e) (Tu : Tied G r B e u) (Tw : Tied G r B e w)
    (iu : 1 ≤ into G m u) (iw : 1 ≤ into G m w) : False := by
  have := one_line H.src (s:=x0) ne (of_no H.no hw Tu) (of_no H.no hu Tw) fun v q => by
    have vr : v ≠ r := by rcases q with q | q <;> exact not_root H.f q
    have vt : ¬ Tied G r B e v := fun T => q.elim (of_no H.no hu T) (of_no H.no hw T)
    exact H.gain S vr vt fun q => vt (q ▸ T)
  omega

end Tense

namespace Solo
variable {p : Nat} {e x0 : V}

/-- A tied pair of even call and an odd stack. -/
theorem even_stack (S : Solo G r A B p e x0) {t s : V} (T : Tied G r B e t) (et : (A t + B t / 2) % 2 = 0) (Q : Tied G r B e s)
    (n : s ≠ t) (b5 : 5 ≤ B s) (os : (A s + B s / 2) % 2 = 1) : False := by
  obtain ⟨m,H⟩ := S.lend T
  have h1 := H.tt
  obtain ⟨h2,h3⟩ := H.rest s Q n
  obtain ⟨c,h⟩ := of_out (show 0 < outOf G m s by omega)
  exact H.callers S T n.symm (H.sends T) (h3 b5 c h ▸ h) T Q (by omega) (by omega)

/-- Two odd stacks and a third pair. -/
theorem two_stacks (S : Solo G r A B p e x0) {t s s' : V} (T : Tied G r B e t) (Q : Tied G r B e s) (Q' : Tied G r B e s')
    (n : s ≠ t) (n' : s' ≠ t) (ne : s ≠ s') (b5 : 5 ≤ B s) (b5' : 5 ≤ B s') (os : (A s + B s / 2) % 2 = 1)
    (os' : (A s' + B s' / 2) % 2 = 1) : False := by
  obtain ⟨m,H⟩ := S.lend T
  obtain ⟨h2,h3⟩ := H.rest s Q n
  obtain ⟨h2',h3'⟩ := H.rest s' Q' n'
  obtain ⟨c,h⟩ := of_out (show 0 < outOf G m s by omega)
  obtain ⟨c',h'⟩ := of_out (show 0 < outOf G m s' by omega)
  exact H.callers S T ne (h3 b5 c h ▸ h) (h3' b5' c' h' ▸ h') Q Q' (by omega) (by omega)

/-- Nothing goes from `e` to a tied pair when two arcs enter `e` from `t`. -/
theorem no_back (S : Solo G r A B p e x0) {t b : V} {m : Arcs V} (H : Tense G r A B e t m) (T : Tied G r B e t)
    (two : 2 ≤ m t e) (Q : Tied G r B e b) : ¬ PathTo m e b := fun q => by
  obtain ⟨c,h,q⟩ := q.first
  rcases q with q | q
  · exact S.s.bad (through T.b H.f two (q ▸ h) Q.xr Q.o)
  · exact H.no e c b (G.symm Q.xe) h q

/-- One pair of even call, and a pair of call one. -/
theorem one_even (S : Solo G r A B p e x0) {t b : V} (T : Tied G r B e t) (et : (A t + B t / 2) % 2 = 0) (Q : Tied G r B e b)
    (n : b ≠ t) (o : A b + B b / 2 = 1) (only : ∀ v, Tied G r B e v → (A v + B v / 2) % 2 = 0 → v = t) : False := by
  obtain ⟨m,H⟩ := S.lend T
  have h1 := H.tt
  have tb := T.b
  have ht := H.sends T
  have two : 2 ≤ m t e := by rw [← H.arcs]; omega
  obtain ⟨h2,_⟩ := H.rest b Q n
  have eb := S.no_back H T two Q
  have away : ∀ {v}, PathTo m v b → (∀ c, 0 < m v c → c = e) → False := fun {v} q to => by
    obtain ⟨c,h,k⟩ := q.first
    have ce := to c h
    rcases k with k | k
    · exact G.irrefl e (by have := Q.xe; rwa [← k,ce] at this)
    · exact eb (ce ▸ k)
  have tb' : ¬ PathTo m t b := fun q => away q H.to
  have := one_line H.src (s:=x0) n.symm tb' (Tense.of_no H.no ht Q) fun v q => by
    have vr : v ≠ r := by rcases q with q | q <;> exact Tense.not_root H.f q
    by_cases vt : Tied G r B e v
    · rcases q with q | q
      · exact (Tense.of_no H.no ht vt q).elim
      · have nt : v ≠ t := fun k => tb' (k ▸ q)
        obtain ⟨h3,h4⟩ := H.rest v vt nt
        have small : ¬ 5 ≤ B v := fun k => away q (h4 k)
        have odd : ¬ (A v + B v / 2) % 2 = 0 := fun k => nt (only v vt k)
        have := S.one v; have := vt.b; have := vt.o; omega
    · exact H.gain S vr vt fun q => vt (q ▸ T)
  omega

/-- One pebble of `x0` is moved to `t`; nothing gains then outside the tied pairs. -/
theorem quiet (S : Solo G r A B p e x0) {v : V} (vr : v ≠ r) (vt : ¬ Tied G r B e v) :
    A v + B v / 2 - (if v = x0 then 1 else 0) ≤ 1 := by
  by_cases q : v = x0
  · rw [if_pos q,q]; have := S.x2; omega
  · rw [if_neg q]; exact S.low v vr vt q

theorem mass_shift (S : Solo G r A B p e x0) {X : Board V} {t t' : V}
    (eq : ∀ v, X v + (if v = x0 then 1 else 0) = A v + B v / 2 + (if v = t then 1 else 0) + (if v = t' then 1 else 0)) :
    p ≤ mass G X := by
  have h : addBoard X (single x0 1) = addBoard (addBoard (addBoard A (halfFloor B)) (single t 1)) (single t' 1) := by
    funext v; simp only [addBoard,single,halfFloor]; exact eq v
  have k := congrArg (mass G) h
  rw [mass_add,mass_add,mass_add,mass_add,mass_single,mass_single,mass_single] at k
  have : mass G (halfFloor B) = pairSum G B := rfl
  have := S.s.size
  omega

/-- Exactly two pairs of even call, and the rest of call one. -/
theorem two_evens (S : Solo G r A B p e x0) {t t' : V} (T : Tied G r B e t) (T' : Tied G r B e t') (ne : t ≠ t')
    (et : (A t + B t / 2) % 2 = 0) (et' : (A t' + B t' / 2) % 2 = 0)
    (rest : ∀ v, Tied G r B e v → v ≠ t → v ≠ t' → A v + B v / 2 = 1) : False := by
  let X : Board V := fun v => A v + B v / 2 + (if v = t then 1 else 0) + (if v = t' then 1 else 0) - (if v = x0 then 1 else 0)
  have tx : t ≠ x0 := fun q => S.xt (q ▸ T)
  have tx' : t' ≠ x0 := fun q => S.xt (q ▸ T')
  obtain ⟨m,L⟩ := lean_of (X:=X) S.s.up (S.mass_shift (t:=t) (t':=t') fun v => by
    simp only [X]
    by_cases q : v = x0
    · have := S.x1; rw [if_pos q,q]; omega
    · rw [if_neg q]; omega)
  have key : ∀ {t t' : V}, Tied G r B e t → Tied G r B e t' → t ≠ t' → (A t + B t / 2) % 2 = 0 → (A t' + B t' / 2) % 2 = 0 →
      (∀ v, Tied G r B e v → v ≠ t → v ≠ t' → A v + B v / 2 = 1) →
      (∀ v, X v = A v + B v / 2 + (if v = t then 1 else 0) + (if v = t' then 1 else 0) - (if v = x0 then 1 else 0)) →
      ¬ PathTo m t' t → False := by
    intro t t' T T' ne et et' rest eq np
    have quiet : ∀ v w, PathTo m v w → v ≠ t → v ≠ t' → outOf G m v ≤ into G m v := fun v w q n n' => by
      have vr := Tense.not_root L.f q
      have h := L.f.bal v vr
      rw [eq v,if_neg n,if_neg n'] at h
      by_cases vt : Tied G r B e v
      · have := rest v vt n n'; omega
      · have := S.quiet vr vt; omega
    have z := dry L.src (t:=t) fun v q => quiet v t q (fun k => PathTo.irrefl L.src (k ▸ q)) fun k => np (k ▸ q)
    have ht := L.f.bal t T.xr
    have tx : t ≠ x0 := fun q => S.xt (q ▸ T)
    have hX := eq t
    rw [if_pos rfl,if_neg ne,if_neg tx] at hX
    -- the win uses no more at `t` than there is
    have g : Flow G r (fun v => if v = t then A t + B t / 2 else X v) m := by
      refine ⟨L.f.adj,L.f.stop,?_,fun v vr => ?_⟩
      · have := L.f.hit; simp only [if_neg T.xr.symm]; exact this
      · by_cases q : v = t
        · subst q; simp only [if_true]; omega
        · simp only [if_neg q]; exact L.f.bal v vr
    have H := S.tense T' (X:=fun v => if v = t then A t + B t / 2 else X v) ⟨g,L.src,L.no⟩ fun v => by
      rw [debt_at]
      by_cases q : v = t
      · subst q; simp only [if_true]; omega
      · simp only [if_neg q]; rw [eq v,if_neg q]; omega
    have h1 := H.tt
    have ht' := H.sends T'
    have z' := dry L.src (t:=t') fun v q => quiet v t' q
      (fun k => Tense.of_no L.no ht' T (k ▸ q)) fun k => PathTo.irrefl L.src (k ▸ q)
    omega
  by_cases np : PathTo m t' t
  · refine key T' T ne.symm et' et (fun v h a b => rest v h b a) (fun v => ?_) fun q => PathTo.irrefl L.src (np.trans q)
    simp only [X]; omega
  · exact key T T' ne et et' rest (fun _ => rfl) np

/-- One pair of odd call, and the rest of call one. -/
theorem one_stack (S : Solo G r A B p e x0) {s b : V} (T : Tied G r B e s) (os : (A s + B s / 2) % 2 = 1)
    (rest : ∀ v, Tied G r B e v → v ≠ s → A v + B v / 2 = 1) (Q : Tied G r B e b) (n : b ≠ s)
    (more : 3 ≤ A s + B s / 2 ∨ ∃ b', Tied G r B e b' ∧ b' ≠ s ∧ b' ≠ b) : False := by
  let X : Board V := fun v => A v + B v / 2 + (if v = s then 1 else 0) + (if v = s then 1 else 0) - (if v = x0 then 1 else 0)
  have sx : s ≠ x0 := fun q => S.xt (q ▸ T)
  obtain ⟨m,L⟩ := lean_of (X:=X) S.s.up (S.mass_shift (t:=s) (t':=s) fun v => by
    simp only [X]
    by_cases q : v = x0
    · have := S.x1; rw [if_pos q,q]; omega
    · rw [if_neg q]; omega)
  have quiet : ∀ v w, PathTo m v w → v ≠ s → outOf G m v ≤ into G m v := fun v w q n => by
    have vr := Tense.not_root L.f q
    have h := L.f.bal v vr
    simp only [X,if_neg n] at h
    by_cases vt : Tied G r B e v
    · have := rest v vt n; omega
    · have := S.quiet vr vt; omega
  have z := dry L.src (t:=s) fun v q => quiet v s q fun k => PathTo.irrefl L.src (k ▸ q)
  have hs := L.f.bal s T.xr
  simp only [X,if_true,if_neg sx] at hs
  have g : Flow G r (fun v => if v = s then A s + B s / 2 + 1 else X v) m := by
    refine ⟨L.f.adj,L.f.stop,?_,fun v vr => ?_⟩
    · have := L.f.hit; simp only [if_neg T.xr.symm]; exact this
    · by_cases q : v = s
      · subst q; simp only [if_true]; omega
      · simp only [if_neg q]; exact L.f.bal v vr
  have H := S.tense T (X:=fun v => if v = s then A s + B s / 2 + 1 else X v) ⟨g,L.src,L.no⟩ fun v => by
    rw [debt_at]
    by_cases q : v = s
    · subst q; simp only [if_true]; omega
    · simp only [if_neg q,X]; omega
  have h1 := H.tt
  -- every other pair is served from `e`
  have back : ∀ b, Tied G r B e b → b ≠ s → 0 < m e b := by
    intro b Q n
    obtain ⟨h2,_⟩ := H.rest b Q n
    have h3 := rest b Q n
    have path : PathTo m s b := by
      apply Classical.byContradiction; intro no
      have := dry L.src (t:=b) fun v q => quiet v b q fun k => no (k ▸ q)
      omega
    obtain ⟨c,h,k⟩ := path.first
    have ce := H.to c h
    rw [ce] at k
    rcases k with k | k
    · exact absurd Q.o (by have := S.ee; rw [← k]; omega)
    · obtain ⟨c',h',k'⟩ := k.first
      rcases k' with k' | k'
      · exact k' ▸ h'
      · exact (L.no e c' b (G.symm Q.xe) h' k').elim
  rcases more with more | ⟨b',Q',n',nb⟩
  · have two : 2 ≤ m s e := by rw [← H.arcs]; omega
    exact S.no_back H T two Q (.edge (back b Q n))
  · by_cases big : 3 ≤ A s + B s / 2
    · have two : 2 ≤ m s e := by rw [← H.arcs]; omega
      exact S.no_back H T two Q (.edge (back b Q n))
    · have := T.b
      have enter := one_enters L.src (s:=s) (u:=e) fun v q => by
        by_cases k : v = s
        · rw [if_pos k,k]; omega
        · rw [if_neg k]; exact quiet v e q k
      have h4 := H.te
      have h5 := S.de
      have i1 := back b Q n
      have i2 := back b' Q' n'
      have : m e b + m e b' ≤ outOf G m e := by
        unfold outOf
        rw [← total_ite_eq G.nodup (G.complete b) (m e b),← total_ite_eq G.nodup (G.complete b') (m e b'),← total_add]
        refine total_le_total fun v _ => ?_
        by_cases k : v = b
        · subst k; simp only [if_true,if_neg nb.symm]; omega
        · by_cases k' : v = b'
          · subst k'; simp only [if_true,if_neg k]; omega
          · simp only [if_neg k,if_neg k']; omega
      omega
end Solo
end Seven
#print axioms Seven.Solo.even_stack
#print axioms Seven.Solo.two_stacks
#print axioms Seven.Solo.one_even
#print axioms Seven.Solo.two_evens
#print axioms Seven.Solo.one_stack
