import SevenPorts

/-! # Two pairs are enough for the exchange, three are not
    `two_pairs` and its form along a path, `linked_two`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- `C` without one pebble on `v`. -/
def drop (C : Board V) (v : V) : Board V := fun x => if x = v then C v - 1 else C x

theorem drop_le {C : Board V} {v : V} : leBoard (drop C v) C := fun x => by
  by_cases e : x = v
  · subst e; simp only [drop,if_true]; omega
  · simp only [drop,if_neg e]; omega

theorem drop_add {C : Board V} {v : V} (p : 1 ≤ C v) : addBoard (drop C v) (single v 1) = C := by
  funext x
  by_cases e : x = v
  · subst e; simp only [addBoard,drop,single,if_true]; omega
  · simp only [addBoard,drop,single,if_neg e]; omega

/-- `two_ports` for a board that contains the pebble on `v`. -/
theorem two_ports' {K A B : Board V} {v t : V} (vt : v ≠ t) (vr : v ≠ r) (tr : t ≠ r) (p : 1 ≤ K v)
    (lose : ¬ Solves G K r) (win : Solves G (addBoard K (single t 1)) r)
    (need : ¬ Solves G (addBoard (drop K v) (single t 1)) r) (a : Port G r A v) (b : Port G r B t) :
    Delivers G (addBoard (addBoard K (single t 1)) (addBoard A B)) r 2 := by
  have e : addBoard (addBoard (drop K v) (single t 1)) (single v 1) = addBoard K (single t 1) := by
    funext x
    have := congrFun (drop_add p) x
    simp only [addBoard] at this ⊢; omega
  have := two_ports vt vr tr (by rwa [drop_add p]) need (by rwa [e]) a b
  rwa [e] at this

/-- **Light departure.** A port at `v`; from `v` single pebbles lead to the root. -/
theorem out_leg {B : Board V} {t : V} (tr : t ≠ r) (b : Port G r B t) :
    ∀ n, ∀ (D A K : Board V) (v : V), mass G D = n → (∀ x, D x ≤ 1) → leBoard D K → K t = 0 →
      ¬ Solves G K r → Solves G (addBoard K (single t 1)) r → Port G r A v →
      Solves G (addBoard D (single v 1)) r →
      Delivers G (addBoard (addBoard K (single t 1)) (addBoard A B)) r 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D A K v m thin le kt lose win a d
    by_cases vr : v = r
    · subst vr
      exact two_of (X := A) (Y := addBoard K (single t 1)) a.1 win
        (fun x => by simp only [addBoard]; omega)
    have kr : K r = 0 := Classical.byContradiction fun h => lose ⟨K,.refl _,by omega⟩
    have dr : D r = 0 := by have := le r; omega
    obtain ⟨E,w,l⟩ := d
    have first : ∃ B', Step G (addBoard D (single v 1)) B' ∧ Solves G B' r := by
      refine head_ind (G := G) (E := E) (P := fun X => X r = 0 → ∃ B', Step G X B' ∧ Solves G B' r)
        (fun z => by omega) (fun X Y s w _ _ => ⟨Y,s,E,w,l⟩) w ?_
      simp [addBoard,single,dr,Ne.symm vr]
    obtain ⟨B',⟨u,y,uy,two,h1,h2,h3⟩,go⟩ := first
    have uv : u = v := by
      apply Classical.byContradiction
      intro n
      have := thin u
      simp only [addBoard,single,if_neg n] at two; omega
    subst uv
    have ne : u ≠ y := fun e => G.irrefl _ (e ▸ uy)
    have du : D u = 1 := by
      have := thin u; simp only [addBoard,single,if_true] at two; omega
    have ku : 1 ≤ K u := by have := le u; omega
    have ut : u ≠ t := fun e => by rw [e] at ku; omega
    by_cases again : Solves G (addBoard (drop K u) (single t 1)) r
    · have go' : Solves G (addBoard (drop D u) (single y 1)) r := by
        refine dmono (fun x => ?_) go
        by_cases xu : x = u
        · subst xu; simp only [addBoard,single,if_true] at h1 ⊢; omega
        · by_cases xy : x = y
          · subst xy; rw [h2]; simp only [addBoard,single,drop,if_neg xu,if_true]; omega
          · rw [h3 x xu xy]; simp only [addBoard,single,drop,if_neg xu,if_neg xy]; omega
      have small : mass G (drop D u) < n := by
        have e := congrArg (mass G) (drop_add (C := D) (v := u) (by omega))
        rw [mass_add,mass_single] at e; omega
      have := ih _ small (drop D u) (addBoard A (single u 1)) (drop K u) y rfl
        (fun x => Nat.le_trans (drop_le x) (thin x))
        (fun x => by
          have := le x
          by_cases xu : x = u
          · subst xu; simp only [drop,if_true]; omega
          · simp only [drop,if_neg xu]; exact this)
        (by simp only [drop,if_neg ut.symm]; exact kt) (fun h => lose (dmono drop_le h)) again
        (a.walk uy) go'
      refine dmono (fun x => ?_) this
      have := congrFun (drop_add ku) x
      simp only [addBoard] at this ⊢; omega
    · exact two_ports' ut vr tr ku lose win again a b

/-- `P` is a line of single pebbles from `v` to `x`, both ends left out. -/
inductive Line (G : Graph V) : Board V → V → V → Prop where
  | edge {P v x} : G.adj v x → (∀ u, P u = 0) → Line G P v x
  | cons {P Q v y x} : G.adj v y → Line G P y x → (∀ u, Q u = single y 1 u + P u) → Line G Q v x

theorem Line.snoc {P Q : Board V} {v z x : V} (l : Line G P v z) (a : G.adj z x)
    (e : ∀ u, Q u = P u + single z 1 u) : Line G Q v x := by
  induction l generalizing Q with
  | edge b z' => exact .cons b (.edge (P := fun _ => 0) a (fun _ => rfl)) (fun u => by rw [e,z' u]; omega)
  | @cons P Q' v y z b _ q ih =>
    exact .cons b (ih (Q := fun u => P u + single z 1 u) a (fun _ => rfl)) (fun u => by rw [e,q]; omega)

/-- At most one pair, not more than three pebbles on it. -/
def Thin (U : Board V) : Prop := (∀ x, U x ≤ 3) ∧ ∀ x y, 2 ≤ U x → 2 ≤ U y → x = y

/-- A board with at most one pair that reaches an empty site `s` does so along a line. -/
theorem line_of {s : V} {U : Board V} (thin : Thin U) (zero : U s = 0) (u : Delivers G U s 1) :
    ∃ x P, 2 ≤ U x ∧ Line G P s x ∧ leBoard (addBoard P (single x 2)) U := by
  obtain ⟨E,w,l⟩ := u
  refine head_ind (G := G) (E := E) (P := fun U => Thin U → U s = 0 → ∃ x P, 2 ≤ U x ∧ Line G P s x ∧
    leBoard (addBoard P (single x 2)) U) (fun _ z => by omega) ?_ w thin zero
  intro B B' st _ ih thin zero
  obtain ⟨x,z,a,two,h1,h2,h3⟩ := st
  have ne : x ≠ z := fun e => G.irrefl _ (e ▸ a)
  have xs : x ≠ s := fun e => by rw [e] at two; omega
  by_cases zs : z = s
  · subst zs
    refine ⟨x,fun _ => 0,two,.edge (G.symm a) (fun _ => rfl),fun y => ?_⟩
    by_cases e : y = x
    · subst e; simp only [addBoard,single,if_true]; omega
    · simp only [addBoard,single,if_neg e]; omega
  have b3 := thin.1 x
  have z1 : B z ≤ 1 := by
    apply Classical.byContradiction
    intro h; exact ne (thin.2 x z two (by omega))
  have only : ∀ y, 2 ≤ B' y → y = z := by
    intro y h
    apply Classical.byContradiction
    intro yz
    by_cases yx : y = x
    · subst yx; omega
    · rw [h3 y yx yz] at h; exact yx (thin.2 y x h two)
  have thin' : Thin B' := by
    refine ⟨fun y => ?_,fun y y' h h' => (only y h).trans (only y' h').symm⟩
    by_cases yx : y = x
    · subst yx; omega
    · by_cases yz : y = z
      · subst yz; omega
      · rw [h3 y yx yz]; exact thin.1 y
  obtain ⟨x',P,two',line,le⟩ := ih thin' (by rw [h3 s xs.symm (Ne.symm zs)]; exact zero)
  have e := only x' two'
  subst e
  refine ⟨x,fun u => P u + single x' 1 u,two,line.snoc (G.symm a) (fun _ => rfl),fun y => ?_⟩
  have := le y
  by_cases yx : y = x
  · subst yx; simp only [addBoard,single,if_true,if_neg ne] at this ⊢; omega
  · by_cases yz : y = x'
    · subst yz; simp only [addBoard,single,if_true,if_neg yx] at this ⊢; omega
    · rw [h3 y yx yz] at this; simp only [addBoard,single,if_neg yx,if_neg yz] at this ⊢; omega

/-- **Light arrival.** A port at `v`; a line of single pebbles joins `v` to a pair on `x`. -/
theorem in_leg {B : Board V} {t : V} (tr : t ≠ r) (b : Port G r B t) {P : Board V} {v x : V}
    (line : Line G P v x) : ∀ A K : Board V, leBoard (addBoard P (single x 2)) K → K t = 0 →
      ¬ Solves G K r → Solves G (addBoard K (single t 1)) r → Port G r A v →
      Delivers G (addBoard (addBoard K (single t 1)) (addBoard (addBoard A (single v 1)) B)) r 2 := by
  have back : ∀ {K : Board V} {y : V} {X : Board V}, 1 ≤ K y →
      leBoard (addBoard (addBoard (drop K y) (single t 1)) (addBoard (addBoard X (single y 1)) B))
        (addBoard (addBoard K (single t 1)) (addBoard X B)) := by
    intro K y X p x
    have := congrFun (drop_add p) x
    simp only [addBoard] at this ⊢; omega
  induction line with
  | @edge P v x a _ =>
    intro A K le kt lose win p
    have kx : 2 ≤ K x := by have := le x; simp only [addBoard,single,if_true] at this; omega
    have xt : x ≠ t := fun e => by rw [e] at kx; omega
    have xr : x ≠ r := fun e => lose ⟨K,.refl _,by rw [e] at kx; omega⟩
    have p' := p.walk a
    by_cases one : Solves G (addBoard (drop K x) (single t 1)) r
    · have kx' : 1 ≤ drop K x x := by simp only [drop,if_true]; omega
      have lose' : ¬ Solves G (drop K x) r := fun h => lose (dmono drop_le h)
      by_cases two : Solves G (addBoard (drop (drop K x) x) (single t 1)) r
      · refine two_of p'.2 two (fun y => ?_)
        by_cases e : y = x
        · subst e; simp only [addBoard,single,drop,if_true]; omega
        · simp only [addBoard,single,drop,if_neg e]; omega
      · refine dmono (fun y => ?_) (two_ports' xt xr tr kx' lose' one two p' b)
        have := drop_le (C := K) (v := x) y
        simp only [addBoard] at this ⊢; omega
    · exact two_ports' xt xr tr (by omega) lose win one p' b
  | @cons P Q v y x a _ q ih =>
    intro A K le kt lose win p
    have ky : 1 ≤ K y := by
      have := le y; rw [addBoard,q] at this; simp only [single,if_true] at this; omega
    have yt : y ≠ t := fun e => by rw [e] at ky; omega
    have yr : y ≠ r := fun e => lose ⟨K,.refl _,by rw [e] at ky; omega⟩
    have p' := p.walk a
    by_cases one : Solves G (addBoard (drop K y) (single t 1)) r
    · refine dmono (back ky) (ih (addBoard A (single v 1)) (drop K y) (fun z => ?_)
        (by simp only [drop,if_neg yt.symm]; exact kt) (fun h => lose (dmono drop_le h)) one p')
      have := le z; rw [addBoard,q] at this
      by_cases e : z = y
      · subst e; simp only [addBoard,single,drop,if_true] at this ⊢; omega
      · simp only [addBoard,single,drop,if_neg e] at this ⊢; omega
    · exact two_ports' yt yr tr ky lose win one p' b

theorem half_le {U : Board V} (x : V) : U x / 2 ≤ pairSum G U :=
  le_total_of_mem (f := fun v => U v / 2) (G.complete x)

theorem pairs_add {X Y K : Board V} (le : leBoard (addBoard X Y) K) :
    pairSum G X + pairSum G Y ≤ pairSum G K := by
  have gen : ∀ l : List V, total l (fun v => X v / 2) + total l (fun v => Y v / 2) ≤
      total l fun v => K v / 2 := by
    intro l
    induction l with
    | nil => simp [total]
    | cons a l ih => have := le a; simp only [total,addBoard] at this ⊢; omega
  exact gen _

theorem thin_of {U : Board V} (one : pairSum G U ≤ 1) : Thin U := by
  refine ⟨fun x => by have := half_le (G := G) (U := U) x; omega,fun x y hx hy => ?_⟩
  apply Classical.byContradiction
  intro ne
  have := pairs_add (G := G) (X := single x 2) (Y := single y 2) (K := U) (fun v => by
    by_cases e : v = x
    · subst e; simp only [addBoard,single,if_true,if_neg ne]; omega
    · by_cases e' : v = y
      · subst e'; simp only [addBoard,single,if_neg e,if_true]; omega
      · simp only [addBoard,single,if_neg e,if_neg e']; omega)
  have a := half_le (G := G) (U := single x 2) x
  have b := half_le (G := G) (U := single y 2) y
  simp only [single,if_true] at a b; omega

/-- **Light leg.** `K` loses and wins with one more pebble on `t`; ports at `s` and `t`. If a win through
    `s` brings its pebble to `s` with one pair, or leaves `s` without any pair, there are two wins.
    `K` may have any number of pairs. -/
theorem light_leg {K U D A B : Board V} {s t y : V} (tr : t ≠ r) (kt : K t = 0) (ks : K s = 0)
    (lose : ¬ Solves G K r) (wt : Solves G (addBoard K (single t 1)) r)
    (le : leBoard (addBoard U D) K) (u : Delivers G U s 1) (sy : G.adj s y)
    (d : Solves G (addBoard D (single y 1)) r) (light : pairSum G U ≤ 1 ∨ pairSum G D = 0)
    (a : Port G r A s) (b : Port G r B t) :
    Delivers G (addBoard (addBoard (addBoard K (single t 1)) (single s 1)) (addBoard A B)) r 2 := by
  have us : U s = 0 := by have := le s; simp only [addBoard] at this; omega
  rcases light with one | none
  · obtain ⟨x,P,_,line,lp⟩ := line_of (thin_of one) us u
    refine dmono (fun v => ?_) (in_leg tr b line A K (fun v => ?_) kt lose wt a)
    · simp only [addBoard]; omega
    · have := lp v; have := le v; simp only [addBoard] at *; omega
  · refine dmono (fun v => ?_) (out_leg tr b _ D (addBoard A (single s 1)) K y rfl (fun x => ?_)
      (fun v => ?_) kt lose wt (a.walk sy) d)
    · simp only [addBoard]; omega
    · have := half_le (G := G) (U := D) x; omega
    · have := le v; simp only [addBoard] at this; omega

/-- A pebble already on one of the two sites. -/
theorem settled {K A B : Board V} {s t : V} (sr : s ≠ r) (lose : ¬ Solves G K r)
    (ws : Solves G (addBoard K (single s 1)) r) (a : Port G r A s) (b : Port G r B t) (kt : 1 ≤ K t) :
    Delivers G (addBoard (addBoard (addBoard K (single t 1)) (single s 1)) (addBoard A B)) r 2 := by
  obtain ⟨U,D,y,le,u,sy,d⟩ := split sr lose ws
  have x := b.absorb (lone (G := G) t 1)
  have lt := le t
  simp only [addBoard] at lt
  by_cases h : 1 ≤ U t
  · refine two_of (glue a.1 sy d) x (fun v => ?_)
    have := le v
    by_cases e : v = t
    · subst e; simp only [addBoard,single,if_true] at this ⊢; omega
    · simp only [addBoard,single,if_neg e] at this ⊢; omega
  · refine two_of (a.absorb u) x (fun v => ?_)
    have := le v
    by_cases e : v = t
    · subst e; simp only [addBoard,single,if_true] at this ⊢; omega
    · simp only [addBoard,single,if_neg e] at this ⊢; omega

/-- **Two pairs.** `K` loses and has at most two pairs. If one more pebble on `s` wins, and one more on
    `t` wins, then ports at `s` and `t` give two wins. -/
theorem two_pairs {K A B : Board V} {s t : V} (sr : s ≠ r) (tr : t ≠ r)
    (few : pairSum G K ≤ 2) (lose : ¬ Solves G K r) (ws : Solves G (addBoard K (single s 1)) r)
    (wt : Solves G (addBoard K (single t 1)) r) (a : Port G r A s) (b : Port G r B t) :
    Delivers G (addBoard (addBoard (addBoard K (single t 1)) (single s 1)) (addBoard A B)) r 2 := by
  by_cases kt : 1 ≤ K t
  · exact settled sr lose ws a b kt
  by_cases ks : 1 ≤ K s
  · refine dmono (fun v => ?_) (settled tr lose wt b a ks)
    simp only [addBoard]; omega
  obtain ⟨U,D,y,le,u,sy,d⟩ := split sr lose ws
  have := pairs_add (G := G) le
  exact light_leg tr (by omega) (by omega) lose wt le u sy d (by omega) a b
end Seven
#print axioms Seven.light_leg
#print axioms Seven.two_pairs
