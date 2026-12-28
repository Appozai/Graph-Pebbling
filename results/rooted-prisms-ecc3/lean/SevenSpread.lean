import SevenTightAll

/-! # Spread-out boards
    One layer `B` in which every pair site holds three pebbles and no win costs eight pebbles or fewer (`Costly`).
    `spread_count`: suppose
    * no odd site next to a door (a neighbour of the root) is shared by two pairs (`fork`),
    * every even neighbour of a pair is within two steps of the root (`near`),
    * every set `E` of even sites holds at most `2|E|` pairs whose even neighbours all lie in `E` (`spread`).
    Then there are at least as many even sites other than the root as pairs.
    `spread_split`: a two-layer loss with seven or more such pairs therefore has a fork, a far even neighbour or a
    concentrated set. Any graph within distance three, any number of pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-! ## Cheap wins -/

theorem cheap_two (co : Costly G r B) {W : Board V} (le : leBoard W B) {w : V} (wr : G.adj w r) (d : Delivers G W w 2)
    (few : mass G W ≤ 8) : False := by
  have := co W le (near_two wr d); omega

/-- The pair at `x` can put a pebble on the door `w` for three pebbles or fewer. -/
def Door1 (G : Graph V) (r : V) (B : Board V) (x w : V) : Prop :=
  G.adj w r ∧ (G.adj x w ∨ ∃ y, B y % 2 = 1 ∧ G.adj x y ∧ G.adj y w)

theorem pair_off (co : Costly G r B) {x : V} (px : 2 ≤ B x) : ¬ G.adj x r := fun a =>
  cheap_two co (W:=single x 2) (fun v => by unfold single; split <;> simp_all) a (lone x 2) (by rw [mass_single]; omega)

theorem pass_one {u v : V} (h : G.adj u v) {W : Board V} (d : Delivers G W u 2) : Delivers G W v 1 := move_one (k:=1) h d
theorem pass_two {u v : V} (h : G.adj u v) {W : Board V} (d : Delivers G W u 4) : Delivers G W v 2 := move_one (k:=2) h d
theorem plus_two {W W' : Board V} {v : V} (a : Delivers G W v 1) (b : Delivers G W' v 1) : Delivers G (addBoard W W') v 2 :=
  delivers_plus a b
theorem plus_four {W W' : Board V} {v : V} (a : Delivers G W v 1) (b : Delivers G W' v 3) : Delivers G (addBoard W W') v 4 :=
  delivers_plus a b

theorem door_even (co : Costly G r B) {x w : V} (px : 2 ≤ B x) (d : Door1 G r B x w) : B w % 2 = 0 := by
  obtain ⟨wr,h⟩ := d
  have xw : x ≠ w := fun q => pair_off co px (q ▸ wr)
  apply Classical.byContradiction; intro o
  rcases h with a | ⟨y,oy,a,b⟩
  · refine cheap_two co (W:=addBoard (single x 2) (single w 1)) (fun v => ?_) wr
      (plus_two (pass_one a (lone x 2)) (lone w 1)) (by rw [mass_add,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind
  · have xy := adj_ne a; have yw := adj_ne b
    refine cheap_two co (W:=addBoard (addBoard (single x 2) (single y 1)) (single w 1)) (fun v => ?_) wr
      (plus_two (pass_one b (plus_two (pass_one a (lone x 2)) (lone y 1))) (lone w 1))
      (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind

/-- Two pairs share an odd site next to a door. -/
def Forked (G : Graph V) (r : V) (B : Board V) : Prop :=
  ∃ x x' y w, x ≠ x' ∧ 2 ≤ B x ∧ 2 ≤ B x' ∧ B y % 2 = 1 ∧ G.adj x y ∧ G.adj x' y ∧ G.adj y w ∧ G.adj w r

/-- Two pairs do not use the same door, unless they share the odd site before it. -/
theorem door_once (co : Costly G r B) (three : ∀ x, 2 ≤ B x → B x = 3) (fork : ¬ Forked G r B)
    {x x' w : V} (ne : x ≠ x') (px : 2 ≤ B x) (px' : 2 ≤ B x') (d : Door1 G r B x w) (d' : Door1 G r B x' w) : False := by
  obtain ⟨wr,h⟩ := d
  obtain ⟨_,h'⟩ := d'
  have mixed : ∀ {x x' : V}, x ≠ x' → 2 ≤ B x → 2 ≤ B x' → G.adj x w → ∀ y, B y % 2 = 1 → G.adj x' y → G.adj y w → False := by
    intro x x' ne px px' a y oy a' b
    have x'y := adj_ne a'
    by_cases q : y = x
    · subst q
      refine cheap_two co (W:=addBoard (single x' 2) (single y 3)) (fun v => ?_) wr
        (pass_two b (plus_four (pass_one a' (lone x' 2)) (lone y 3))) (by rw [mass_add,mass_single,mass_single]; omega)
      have := three y px
      simp only [addBoard,single]; grind
    · refine cheap_two co (W:=addBoard (single x 2) (addBoard (single x' 2) (single y 1))) (fun v => ?_) wr
        (plus_two (pass_one a (lone x 2)) (pass_one b (plus_two (pass_one a' (lone x' 2)) (lone y 1))))
        (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
      simp only [addBoard,single]; grind
  rcases h with a | ⟨y,oy,a,b⟩ <;> rcases h' with a' | ⟨y',oy',a',b'⟩
  · refine cheap_two co (W:=addBoard (single x 2) (single x' 2)) (fun v => ?_) wr
      (plus_two (pass_one a (lone x 2)) (pass_one a' (lone x' 2))) (by rw [mass_add,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind
  · exact mixed ne px px' a y' oy' a' b'
  · exact mixed ne.symm px' px a' y oy a b
  · by_cases yy : y = y'
    · subst yy; exact fork ⟨x,x',y,w,ne,px,px',oy,a,a',b,wr⟩
    by_cases q : y = x'
    · rw [q] at a b oy; exact mixed ne.symm px' px b x' oy a b
    by_cases q' : y' = x
    · rw [q'] at a' b' oy'; exact mixed ne px px' b' x oy' a' b'
    have xy := adj_ne a; have x'y := adj_ne a'
    refine cheap_two co (W:=addBoard (addBoard (single x 2) (single y 1)) (addBoard (single x' 2) (single y' 1))) (fun v => ?_) wr
      (plus_two (pass_one b (plus_two (pass_one a (lone x 2)) (lone y 1)))
        (pass_one b' (plus_two (pass_one a' (lone x' 2)) (lone y' 1))))
      (by rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind

/-- Two pairs next to `e`, one step before the door `d`. -/
theorem duo_door (co : Costly G r B) {a b e d : V} (ne : a ≠ b) (pa : 2 ≤ B a) (pb : 2 ≤ B b) (ae : G.adj a e) (be : G.adj b e)
    (ed : G.adj e d) (dr : G.adj d r) : B d % 2 = 0 := by
  have ad : a ≠ d := fun q => pair_off co pa (q ▸ dr)
  have bd : b ≠ d := fun q => pair_off co pb (q ▸ dr)
  apply Classical.byContradiction; intro o
  refine cheap_two co (W:=addBoard (addBoard (single a 2) (single b 2)) (single d 1)) (fun v => ?_) dr
    (plus_two (pass_one ed (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2)))) (lone d 1))
    (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
  simp only [addBoard,single]; grind

/-- Two separate duos do not use the same door. -/
theorem duo_apart (co : Costly G r B) {a b a' b' e e' d : V} (ne : a ≠ b) (ne' : a' ≠ b') (h1 : a ≠ a') (h2 : a ≠ b')
    (h3 : b ≠ a') (h4 : b ≠ b') (pa : 2 ≤ B a) (pb : 2 ≤ B b) (pa' : 2 ≤ B a') (pb' : 2 ≤ B b')
    (ae : G.adj a e) (be : G.adj b e) (ae' : G.adj a' e') (be' : G.adj b' e') (ed : G.adj e d) (ed' : G.adj e' d)
    (dr : G.adj d r) : False := by
  refine cheap_two co (W:=addBoard (addBoard (single a 2) (single b 2)) (addBoard (single a' 2) (single b' 2))) (fun v => ?_) dr
    (plus_two (pass_one ed (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2))))
      (pass_one ed' (plus_two (pass_one ae' (lone a' 2)) (pass_one be' (lone b' 2)))))
    (by rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single]; omega)
  simp only [addBoard,single]; grind

/-- A duo and a single pair do not use the same door. -/
theorem duo_single (co : Costly G r B) {a b x e d : V} (ne : a ≠ b) (pa : 2 ≤ B a) (pb : 2 ≤ B b) (px : 2 ≤ B x)
    (na : ¬ Door1 G r B a d) (nb : ¬ Door1 G r B b d) (ae : G.adj a e) (be : G.adj b e) (ed : G.adj e d)
    (h : Door1 G r B x d) : False := by
  have ax : a ≠ x := fun q => na (q ▸ h)
  have bx : b ≠ x := fun q => nb (q ▸ h)
  obtain ⟨dr,h⟩ := h
  rcases h with c | ⟨y,oy,c,c'⟩
  · refine cheap_two co (W:=addBoard (addBoard (single a 2) (single b 2)) (single x 2)) (fun v => ?_) dr
      (plus_two (pass_one ed (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2)))) (pass_one c (lone x 2)))
      (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind
  · have ya : y ≠ a := fun q => na ⟨dr,.inl (q ▸ c')⟩
    have yb : y ≠ b := fun q => nb ⟨dr,.inl (q ▸ c')⟩
    have xy := adj_ne c
    refine cheap_two co (W:=addBoard (addBoard (single a 2) (single b 2)) (addBoard (single x 2) (single y 1))) (fun v => ?_) dr
      (plus_two (pass_one ed (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2))))
        (pass_one c' (plus_two (pass_one c (lone x 2)) (lone y 1))))
      (by rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind

/-! ## The count -/

/-- Centres that share a door serve at most one pair more than their number. -/
theorem class_bound {N : V → V → Prop} {P C : V → Prop} (many : 2 ≤ sites G C)
    (duo : ∀ e, C e → ∃ a b, a ≠ b ∧ N e a ∧ N e b)
    (no : ∀ e e' a b a' b', C e → C e' → N e a → N e b → N e' a' → N e' b' → a ≠ b → a' ≠ b' → a ≠ a' → a ≠ b' → b ≠ a' →
      b ≠ b' → False)
    (cover : ∀ x, P x → ∃ e, C e ∧ N e x) : sites G P ≤ sites G C + 1 := by
  classical
  by_cases h : ∃ e a b, C e ∧ a ≠ b ∧ N e a ∧ N e b ∧ ∀ x, N e x → x = a ∨ x = b
  · obtain ⟨e,a,b,ce,ab,na,nb,only⟩ := h
    have pick : ∀ x, ∃ e', P x ∧ ¬ N e x → C e' ∧ N e' x ∧ e' ≠ e := by
      intro x
      by_cases q : P x ∧ ¬ N e x
      · obtain ⟨e',c,n⟩ := cover x q.1
        exact ⟨e',fun _ => ⟨c,n,fun k => q.2 (k ▸ n)⟩⟩
      · exact ⟨x,fun k => (q k).elim⟩
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice pick
    have out : ∀ x, ¬ N e x → x ≠ a ∧ x ≠ b := fun x n => ⟨fun q => n (q ▸ na),fun q => n (q ▸ nb)⟩
    have h1 : sites G (fun x => P x ∧ ¬ N e x) ≤ sites G (fun v => C v ∧ v ≠ e) := by
      refine sites_inj g (fun x q => ⟨(hg x q).1,(hg x q).2.2⟩) fun x y q q' eq => ?_
      apply Classical.byContradiction; intro ne
      have k := hg x q; have k' := hg y q'
      rw [← eq] at k'
      have o := out x q.2; have o' := out y q'.2
      exact no e (g x) a b x y ce k.1 na nb k.2.1 k'.2.1 ab ne o.1.symm o'.1.symm o.2.symm o'.2.symm
    have h2 := sites_drop (G:=G) (p:=C) ce
    have h3 : sites G P ≤ sites G (fun v => (v = a ∨ v = b) ∨ (P v ∧ ¬ N e v)) := sites_mono fun x p => by
      by_cases q : N e x
      · exact .inl (only x q)
      · exact .inr ⟨p,q⟩
    have h4 := sites_or (G:=G) (fun v => v = a ∨ v = b) (fun v => P v ∧ ¬ N e v)
    have h5 := sites_or (G:=G) (fun v => v = a) (fun v => v = b)
    rw [sites_eq,sites_eq] at h5; omega
  · obtain ⟨e,ce⟩ := sites_some (G:=G) (p:=C) (by omega)
    obtain ⟨a,b,ab,na,nb⟩ := duo e ce
    obtain ⟨c,nc,ca,cb⟩ : ∃ c, N e c ∧ c ≠ a ∧ c ≠ b := by
      apply Classical.byContradiction; intro no'
      refine h ⟨e,a,b,ce,ab,na,nb,fun x n => ?_⟩
      by_cases q : x = a
      · exact .inl q
      · exact .inr (Classical.byContradiction fun q' => no' ⟨x,n,q,q'⟩)
    have h3 : sites G P ≤ sites G (fun v => (v = a ∨ v = b) ∨ v = c) := sites_mono fun x p => by
      apply Classical.byContradiction; intro out
      have xa : x ≠ a := fun q => out (.inl (.inl q))
      have xb : x ≠ b := fun q => out (.inl (.inr q))
      have xc : x ≠ c := fun q => out (.inr q)
      obtain ⟨e',ce',nx⟩ := cover x p
      obtain ⟨s,t,st,ns,nt⟩ := duo e' ce'
      obtain ⟨q,nq,qx⟩ : ∃ q, N e' q ∧ q ≠ x := by
        by_cases k : s = x
        · exact ⟨t,nt,fun k' => st (k.trans k'.symm)⟩
        · exact ⟨s,ns,k⟩
      by_cases qa : q = a
      · exact no e e' b c x q ce ce' nb nc nx nq cb.symm qx.symm xb.symm (fun k => ab (qa.symm.trans k.symm)) xc.symm
          (fun k => ca (k.trans qa))
      · by_cases qb : q = b
        · exact no e e' a c x q ce ce' na nc nx nq ca.symm qx.symm xa.symm (fun k => qa k.symm) xc.symm (fun k => cb (k.trans qb))
        · exact no e e' a b x q ce ce' na nb nx nq ab qx.symm xa.symm (fun k => qa k.symm) xb.symm (fun k => qb k.symm)
    have h4 := sites_or (G:=G) (fun v => v = a ∨ v = b) (fun v => v = c)
    have h5 := sites_or (G:=G) (fun v => v = a) (fun v => v = b)
    rw [sites_eq] at h4; rw [sites_eq,sites_eq] at h5; omega
end Seven
#print axioms Seven.class_bound
