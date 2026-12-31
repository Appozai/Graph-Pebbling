import SevenGate

/-! # Crossing sites need private empty sites
    Two full groups `A`, `B` are joined by a path `l` of single pebbles, `K` is the rest, and there are no
    two wins. A site `w` of `l` is a crossing if `K` wins with one more pebble at `w`.
    `ends_exist`: every crossing has two different empty sites `z`, `e` off the path: `K` can double `z`,
    which is therefore not next to the root,
    from there a trail of single pebbles leads to `w`, and from `w` a trail leads to `e`, where one arrival
    is enough for the rest of `K`.
    `ends_apart`: the four empty sites of two crossings are different.
    `joined_at_most_ten`: a counterexample to `LossLaw` with all even sites empty and two joined full groups
    has at most ten pairs. Any graph, any distance. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- `E` puts a pebble on `s`, or wins once a pebble has been sent from `s`. -/
def Use (G : Graph V) (r : V) (E : Board V) (s : V) : Prop :=
  Delivers G E s 1 ∨ ∃ y, G.adj s y ∧ Solves G (addBoard E (single y 1)) r

theorem Use.mono {E F : Board V} {s : V} (le : leBoard E F) : Use G r E s → Use G r F s
  | .inl h => .inl (dmono le h)
  | .inr ⟨y,a,h⟩ => .inr ⟨y,a,dmono (fun x => by have := le x; simp only [addBoard]; omega) h⟩

/-- A pair on `s` that is free to move. -/
theorem Use.walk {E : Board V} {s t : V} (st : G.adj s t) : Use G r E s → Use G r (addBoard E (single s 1)) t
  | .inl h => .inl (move_one (k := 1) st (delivers_plus (i := 1) (j := 1) h (lone s 1)))
  | .inr ⟨y,a,h⟩ => .inr ⟨s,G.symm st,dmono (fun x => by simp only [addBoard]; omega) (glue (lone s 1) a h)⟩

theorem Use.port {E P : Board V} {s : V} (p : Port G r P s) :
    Use G r E s → Solves G (addBoard (addBoard P E) (single s 1)) r
  | .inl h => dmono (fun x => by simp only [addBoard]; omega) (p.absorb h)
  | .inr ⟨y,a,h⟩ => dmono (fun x => by simp only [addBoard]; omega) (glue p.1 a h)

/-- What is fixed in this file. -/
structure Joined (G : Graph V) (r : V) (A B K : Board V) (l : List V) : Prop where
  link : Linked G r A B l
  nd : l.Nodup
  rl : r ∉ l
  fail : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2
  lose : ¬ Solves G K r
  off : ∀ q ∈ l, K q = 0
  odd : ∀ x, K x % 2 = 0 → K x = 0

variable {A B K : Board V} {l : List V}

/-- **Exchange.** Two disjoint parts of `K` cannot use two different sites of the path. -/
theorem Joined.apart (j : Joined G r A B K l) {E F : Board V} {s t : V} (sl : s ∈ l) (tl : t ∈ l)
    (st : s ≠ t) (le : leBoard (addBoard E F) K) (u : Use G r E s) (v : Use G r F t) : False := by
  obtain ⟨A',B',a,b,c⟩ := ports_at j.link sl tl st
  refine j.fail (dmono (fun x => ?_) (two_of (u.port a) (v.port b) (fun _ => Nat.le_refl _)))
  have := c x; have := le x
  simp only [addBoard] at *; omega

theorem Joined.root (j : Joined G r A B K l) : K r = 0 := by
  apply Classical.byContradiction
  intro h; exact j.lose ⟨K,.refl _,by omega⟩

/-- A crossing: `U` reaches `v`, and `D` wins once a pebble has been sent from `v`; no pebble is spare. -/
structure Web (G : Graph V) (r : V) (K : Board V) (v : V) (U D : Board V) : Prop where
  le : leBoard (addBoard U D) K
  give : Delivers G U v 1
  take : ∃ y, G.adj v y ∧ Solves G (addBoard D (single y 1)) r
  minU : ∀ x, 1 ≤ U x → ¬ Delivers G (drop U x) v 1
  minD : ∀ x, 1 ≤ D x → ¬ ∃ y, G.adj v y ∧ Solves G (addBoard (drop D x) (single y 1)) r

theorem mass_drop {U : Board V} {x : V} (h : 1 ≤ U x) : mass G (drop U x) + 1 = mass G U := by
  have e := congrArg (mass G) (drop_add h)
  rwa [mass_add,mass_single] at e

theorem minimal_board (P : Board V → Prop) : ∀ n, ∀ U : Board V, mass G U = n → P U →
    ∃ U', leBoard U' U ∧ P U' ∧ ∀ x, 1 ≤ U' x → ¬ P (drop U' x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U m p
    by_cases h : ∃ x, 1 ≤ U x ∧ P (drop U x)
    · obtain ⟨x,a,b⟩ := h
      have := mass_drop (G := G) a
      obtain ⟨U',l,p',q⟩ := ih _ (by omega) (drop U x) rfl b
      exact ⟨U',fun y => Nat.le_trans (l y) (drop_le y),p',q⟩
    · exact ⟨U,fun _ => Nat.le_refl _,p,fun x a b => h ⟨x,a,b⟩⟩

theorem web_of {v : V} (vr : v ≠ r) (lose : ¬ Solves G K r) (win : Solves G (addBoard K (single v 1)) r) :
    ∃ U D, Web G r K v U D := by
  obtain ⟨U,D,y,le,u,vy,d⟩ := split vr lose win
  obtain ⟨U',l1,p1,q1⟩ := minimal_board (G := G) (fun U => Delivers G U v 1) _ U rfl u
  obtain ⟨D',l2,p2,q2⟩ := minimal_board (G := G)
    (fun D => ∃ y, G.adj v y ∧ Solves G (addBoard D (single y 1)) r) _ D rfl ⟨y,vy,d⟩
  refine ⟨U',D',fun x => ?_,p1,p2,q1,q2⟩
  have := le x; have := l1 x; have := l2 x
  simp only [addBoard] at *; omega

/-- At the site `g` the web of `v` can serve both `v` and any neighbour of `g`. -/
def Hook (G : Graph V) (r : V) (U D : Board V) (v g : V) : Prop :=
  ∃ E F, leBoard (addBoard E F) (addBoard U D) ∧ Use G r E v ∧ ∀ h, G.adj g h → Use G r F h

/-- **Every pebble of a web is a hook.** -/
theorem Web.hook {U D : Board V} {v q : V} (w : Web G r K v U D) (kr : K r = 0) (kv : K v = 0)
    (one : K q = 1) (used : 1 ≤ U q + D q) : Hook G r U D v q := by
  have lq := w.le q
  simp only [addBoard] at lq
  have qv : q ≠ v := by rintro rfl; omega
  have qr : q ≠ r := by rintro rfl; omega
  by_cases uq : 1 ≤ U q
  · obtain ⟨U1,D1,_,le,u,_,_⟩ := split qv (w.minU q uq) (by rw [drop_add uq]; exact w.give)
    refine ⟨D,addBoard U1 (single q 1),fun x => ?_,.inr w.take,fun h a => .inl ?_⟩
    · have := le x; have e := congrFun (drop_add uq) x
      simp only [addBoard] at *; omega
    · exact move_one (k := 1) a (delivers_plus (i := 1) (j := 1) u (lone q 1))
  · have dq : 1 ≤ D q := by omega
    obtain ⟨y,vy,win⟩ := w.take
    have lose : ¬ Solves G (addBoard (drop D q) (single y 1)) r := fun h => w.minD q dq ⟨y,vy,h⟩
    have e := drop_add dq
    obtain ⟨U1,D1,g,le,u,qg,d⟩ := split qr lose (dmono (fun x => by
      have := congrFun e x; simp only [addBoard] at *; omega) win)
    have far : ∀ x, x ≠ y → U1 x + D1 x ≤ drop D q x := by
      intro x n; have := le x; simp only [addBoard,single,if_neg n] at this; omega
    have near : U1 y + D1 y ≤ drop D q y + 1 := by
      have := le y; simpa only [addBoard,single,if_true] using this
    by_cases c : U1 y ≤ drop D q y
    · refine ⟨U,addBoard U1 (single q 1),fun x => ?_,.inl w.give,fun h a => .inl ?_⟩
      · have ex := congrFun e x
        have : U1 x ≤ drop D q x := by
          by_cases n : x = y
          · rw [n]; exact c
          · have := far x n; omega
        simp only [addBoard] at *; omega
      · exact move_one (k := 1) a (delivers_plus (i := 1) (j := 1) u (lone q 1))
    · refine ⟨U,addBoard D1 (single q 1),fun x => ?_,.inl w.give,fun h a => .inr ⟨q,G.symm a,?_⟩⟩
      · have ex := congrFun e x
        have : D1 x ≤ drop D q x := by
          by_cases n : x = y
          · rw [n]; omega
          · have := far x n; omega
        simp only [addBoard] at *; omega
      · exact dmono (fun x => by simp only [addBoard]; omega) (glue (lone q 1) qg d)

/-- A trail of single pebbles from `w` out to `h`. -/
inductive Stem (G : Graph V) (K : Board V) (w : V) : V → Board V → Prop where
  | nil : Stem G K w w (fun _ => 0)
  | step {h q T} : Stem G K w h T → G.adj q h → K q = 1 → T q = 0 →
      Stem G K w q (addBoard T (single q 1))

namespace Stem
variable {w h : V} {T : Board V}

theorem ones (t : Stem G K w h T) : ∀ x, T x = 0 ∨ (T x = 1 ∧ K x = 1) := by
  induction t with
  | nil => exact fun _ => Or.inl rfl
  | @step h q T _ _ k z ih =>
    intro x
    by_cases e : x = q
    · subst e; right; simp only [addBoard,single,if_true]; omega
    · have := ih x; simp only [addBoard,single,if_neg e]; omega

theorem carry (t : Stem G K w h T) : ∀ E : Board V, Use G r E h → Use G r (addBoard E T) w := by
  induction t with
  | nil => exact fun E u => u
  | @step h q T _ a _ _ ih =>
    intro E u
    exact (ih _ (u.walk a)).mono (fun x => by simp only [addBoard]; omega)

theorem cut (t : Stem G K w h T) : ∀ q, 1 ≤ T q → ∃ T0, Stem G K w q T0 ∧ leBoard T0 T := by
  induction t with
  | nil => intro q h; simp at h
  | @step h p T t a k z ih =>
    intro q hq
    by_cases e : q = p
    · subst e; exact ⟨_,t.step a k z,fun _ => Nat.le_refl _⟩
    · simp only [addBoard,single,if_neg e] at hq
      obtain ⟨T0,t0,l0⟩ := ih q (by omega)
      exact ⟨T0,t0,fun x => by have := l0 x; simp only [addBoard]; omega⟩

/-- One more single pebble, or go back to it. -/
theorem next {q : V} (t : Stem G K w h T) (a : G.adj q h) (k : K q = 1) :
    ∃ T0, Stem G K w q T0 ∧ leBoard T0 (addBoard T (single q 1)) := by
  by_cases z : T q = 0
  · exact ⟨_,t.step a k z,fun _ => Nat.le_refl _⟩
  · obtain ⟨T0,t0,l0⟩ := t.cut q (by omega)
    exact ⟨T0,t0,fun x => by have := l0 x; simp only [addBoard]; omega⟩
end Stem

/-- A hook of `v` cannot be met by a trail from another site of the path that avoids the web of `v`. -/
theorem Joined.no_hook (j : Joined G r A B K l) {U D T : Board V} {v w h g : V} (vl : v ∈ l) (wl : w ∈ l)
    (vw : v ≠ w) (web : Web G r K v U D) (hook : Hook G r U D v g) (t : Stem G K w h T)
    (free : ∀ x, 1 ≤ T x → U x + D x = 0) (a : G.adj g h) : False := by
  obtain ⟨E,F,le,u,f⟩ := hook
  refine j.apart vl wl vw (fun x => ?_) u (t.carry F (f h a))
  have := le x; have := web.le x; have := t.ones x; have := free x
  simp only [addBoard] at *; omega

/-- **Stems avoid the webs of other crossings.** -/
theorem Joined.avoid (j : Joined G r A B K l) {U D : Board V} {v w : V} (vl : v ∈ l) (wl : w ∈ l)
    (vw : v ≠ w) (web : Web G r K v U D) {h : V} {T : Board V} (t : Stem G K w h T) :
    ∀ x, 1 ≤ T x → U x + D x = 0 := by
  induction t with
  | nil => intro x h; simp at h
  | @step h q T t a k z ih =>
    intro x hx
    by_cases e : x = q
    · subst e
      apply Classical.byContradiction
      intro n
      exact j.no_hook vl wl vw web (web.hook j.root (j.off v vl) k (by omega)) t ih a
    · simp only [addBoard,single,if_neg e] at hx
      exact ih x (by omega)

/-- No pair of `K` lies next to a trail. -/
theorem Joined.no_pair (j : Joined G r A B K l) {U D T : Board V} {v w h q : V} (vl : v ∈ l) (wl : w ∈ l)
    (vw : v ≠ w) (web : Web G r K v U D) (t : Stem G K w h T) (a : G.adj q h) (two : 2 ≤ K q) : False := by
  have three : 3 ≤ K q := by have := j.odd q; omega
  have free := j.avoid vl wl vw web t
  have pair : Use G r (single q 2) h := .inl (move_one (k := 1) a (lone q 2))
  have lq := web.le q
  simp only [addBoard] at lq
  have od : K q % 2 = 1 := by have := j.odd q; omega
  have tq := t.ones q
  have rest : ∀ E : Board V, Use G r E v → (∀ x, E x ≤ U x + D x) → 2 * E q ≤ K q → False := by
    intro E u le half
    refine j.apart vl wl vw (fun x => ?_) u (t.carry _ pair)
    have := le x; have := web.le x; have := t.ones x; have := free x
    by_cases e : x = q
    · subst e; simp only [addBoard,single,if_true] at *; omega
    · simp only [addBoard,single,if_neg e] at *; omega
  by_cases c : U q ≤ D q
  · exact rest U (.inl web.give) (fun x => by omega) (by omega)
  · exact rest D (.inr web.take) (fun x => by omega) (by omega)

/-- Two arrivals come from two separate boards. -/
theorem halve {E : Board V} {q : V} (h : Delivers G E q 2) :
    ∃ X Y, leBoard (addBoard X Y) E ∧ Delivers G X q 1 ∧ Delivers G Y q 1 := by
  obtain ⟨F,w,two⟩ := h
  refine head_ind (G := G) (E := F) (P := fun E => ∃ X Y, leBoard (addBoard X Y) E ∧ Delivers G X q 1 ∧
    Delivers G Y q 1) ?_ ?_ w
  · refine ⟨single q 1,single q 1,fun x => ?_,lone q 1,lone q 1⟩
    by_cases e : x = q
    · subst e; simp only [addBoard,single,if_true]; omega
    · simp only [addBoard,single,if_neg e]; omega
  · intro B B' s _ ih
    obtain ⟨X,Y,le,x,y⟩ := ih
    obtain ⟨X0,Y0,le0,p,q⟩ := pull s le
    exact ⟨X0,Y0,le0,dafter p x,dafter q y⟩

theorem some_mass {Y : Board V} {q : V} (h : Delivers G Y q 1) : 1 ≤ mass G Y := by
  obtain ⟨F,w,one⟩ := h
  have main : (∃ x, 1 ≤ F x) → ∃ x, 1 ≤ Y x := by
    clear one
    induction w with
    | refl => exact id
    | tail _ s ih => obtain ⟨u,_,_,two,_⟩ := s; exact fun _ => ih ⟨u,by omega⟩
  obtain ⟨x,hx⟩ := main ⟨q,one⟩
  exact Nat.le_trans hx (le_total_of_mem (f := Y) (G.complete x))

theorem arrive {E : Board V} {h : V} (zero : E h = 0) (d : Delivers G E h 1) :
    ∃ q, G.adj q h ∧ Delivers G E q 2 := by
  obtain ⟨F,w,one⟩ := d
  have main : 1 ≤ F h → ∃ q, G.adj q h ∧ Delivers G E q 2 := by
    clear one
    induction w with
    | refl => intro h; omega
    | @tail F0 F w s ih =>
      intro one
      by_cases c : 1 ≤ F0 h
      · exact ih c
      · obtain ⟨u,v,a,two,h1,h2,h3⟩ := s
        have hv : h = v := by
          apply Classical.byContradiction
          intro n
          by_cases hu : h = u
          · subst hu; omega
          · rw [h3 h hu n] at one; omega
        subst hv
        exact ⟨u,a,F0,w,two⟩
  exact main one

/-- **The way in.** Follow a delivery to `w` back to an empty site that `K` doubles. -/
theorem Joined.way_in (j : Joined G r A B K l) {U D U' D' : Board V} {v w : V} (vl : v ∈ l) (wl : w ∈ l)
    (vw : v ≠ w) (web : Web G r K v U D) (web' : Web G r K w U' D') :
    ∀ n, ∀ (E : Board V) (h : V) (T : Board V), mass G E = n → leBoard E U' → Stem G K w h T → E h = 0 →
      Delivers G E h 1 → ∃ z h' T' E', Stem G K w h' T' ∧ G.adj z h' ∧ K z = 0 ∧ z ∉ l ∧ z ≠ r ∧
        leBoard E' U' ∧ Delivers G E' z 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E h T m le t zero d
    obtain ⟨q,qh,two⟩ := arrive zero d
    have sub : leBoard E K := fun x => by
      have := le x; have := web'.le x; simp only [addBoard] at this; omega
    have qr : q ≠ r := by
      rintro rfl
      obtain ⟨F,a,b⟩ := two
      exact j.lose (dmono sub ⟨F,a,by omega⟩)
    obtain ⟨X,Y,xy,dx,dy⟩ := halve two
    have less := mass_mono G xy
    rw [mass_add] at less
    have := some_mass (G := G) dx
    have := some_mass (G := G) dy
    by_cases big : 2 ≤ K q
    · exact (j.no_pair vl wl vw web t qh big).elim
    -- one of the two halves does not use a pebble on `q`
    obtain ⟨Z,zE,zm,z0,dz⟩ : ∃ Z, leBoard Z E ∧ mass G Z < n ∧ Z q = 0 ∧ Delivers G Z q 1 := by
      have a := xy q; have b := sub q
      simp only [addBoard] at a
      by_cases c : X q = 0
      · exact ⟨X,fun x => by have := xy x; simp only [addBoard] at this; omega,by omega,c,dx⟩
      · exact ⟨Y,fun x => by have := xy x; simp only [addBoard] at this; omega,by omega,by omega,dy⟩
    have zU : leBoard Z U' := fun x => Nat.le_trans (zE x) (le x)
    by_cases ql : q ∈ l
    · by_cases qw : q = w
      · subst qw
        exact ih _ zm Z q _ rfl zU .nil z0 dz
      · refine (j.apart ql wl qw (fun x => ?_) (.inl dz) (.inr web'.take)).elim
        have := zU x; have := web'.le x
        simp only [addBoard] at *; omega
    · by_cases k0 : K q = 0
      · exact ⟨q,h,T,E,t,qh,k0,ql,qr,le,two⟩
      · obtain ⟨T0,t0,_⟩ := t.next qh (by omega)
        exact ih _ zm Z q T0 rfl zU t0 z0 dz

/-- **The way out.** Follow the pebble sent from `w` to an empty site where it is needed. -/
theorem Joined.way_out (j : Joined G r A B K l) {U D U' D' : Board V} {v w : V} (vl : v ∈ l) (wl : w ∈ l)
    (vw : v ≠ w) (web : Web G r K v U D) (web' : Web G r K w U' D') :
    ∀ n, ∀ (E : Board V) (h : V) (T : Board V), mass G E = n → (∀ x, E x + T x ≤ D' x) → Stem G K w h T →
      (∃ y, G.adj h y ∧ Solves G (addBoard E (single y 1)) r) →
      ∃ e h' T' E', Stem G K w h' T' ∧ G.adj e h' ∧ K e = 0 ∧ e ∉ l ∧ e ≠ r ∧
        (∀ x, E' x + T' x ≤ D' x) ∧ Solves G (addBoard E' (single e 1)) r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E h T m both t ⟨y,hy,win⟩
    have le : leBoard E D' := fun x => by have := both x; omega
    have sub : leBoard E K := fun x => by
      have := le x; have := web'.le x; simp only [addBoard] at this; omega
    by_cases yr : y = r
    · subst yr
      have free := j.avoid vl wl vw web t
      have now : Use G y (fun _ => 0) h := .inr ⟨y,hy,_,.refl _,by simp [addBoard,single]⟩
      refine (j.apart vl wl vw (fun x => ?_) (.inl web.give) (t.carry _ now)).elim
      have := web.le x; have := t.ones x; have := free x
      simp only [addBoard] at *; omega
    by_cases big : 2 ≤ K y
    · exact (j.no_pair vl wl vw web t (G.symm hy) big).elim
    by_cases yl : y ∈ l
    · refine (j.fail ?_).elim
      by_cases yw : y = w
      · subst yw
        have ne : l ≠ [] := by rintro rfl; simp at yl
        have p : 1 ≤ sg l y := List.one_le_count_iff.2 yl
        have e := drop_add p
        have full := linked_win j.link ne
        have again : Solves G (addBoard (addBoard (addBoard A B) (drop (sg l) y)) U') r :=
          feed web'.give (dmono (fun x => by
            have := congrFun e x; simp only [addBoard] at *; omega) full)
        refine two_of win again (fun x => ?_)
        have := congrFun e x; have := le x; have := web'.le x
        simp only [addBoard] at *; omega
      · obtain ⟨A',B',a,_,c⟩ := ports_at j.link wl yl (fun e => yw e.symm)
        refine two_of win (a.absorb web'.give) (fun x => ?_)
        have := c x; have := le x; have := web'.le x
        simp only [addBoard] at *; omega
    · by_cases k0 : K y = 0
      · exact ⟨y,h,T,E,t,G.symm hy,k0,yl,yr,both,win⟩
      · have k1 : K y = 1 := by omega
        by_cases e0 : E y = 0
        · refine (j.lose (dmono (fun x => ?_) win)).elim
          by_cases e : x = y
          · subst e; simp only [addBoard,single,if_true]; omega
          · have := sub x; simp only [addBoard,single,if_neg e]; omega
        · have e1 : E y = 1 := by have := sub y; omega
          obtain ⟨U1,D1,g,le1,u,yg,d⟩ := split yr (fun h => j.lose (dmono sub h)) win
          have ly := le1 y
          simp only [addBoard] at ly
          obtain ⟨F,fE,f0,fw⟩ : ∃ F, leBoard F E ∧ F y = 0 ∧ Solves G (addBoard F (single g 1)) r := by
            by_cases c : D1 y = 0
            · exact ⟨D1,fun x => by have := le1 x; simp only [addBoard] at this; omega,c,d⟩
            · have q := drop_add (C := D1) (v := y) (by omega)
              refine ⟨addBoard (drop D1 y) U1,fun x => ?_,?_,?_⟩
              · have := congrFun q x; have := le1 x; simp only [addBoard] at *; omega
              · have := congrFun q y; simp only [addBoard,single,if_true] at *; omega
              · refine dmono (fun x => ?_) (feed (A := addBoard (drop D1 y) (single g 1)) u
                  (dmono (fun x => ?_) d))
                · simp only [addBoard]; omega
                · have := congrFun q x; simp only [addBoard] at *; omega
          have fm : mass G F < n := by
            have a := mass_drop (G := G) (U := E) (x := y) (by omega)
            have b : leBoard F (drop E y) := fun x => by
              by_cases c : x = y
              · subst c; omega
              · simp only [drop,if_neg c]; exact fE x
            have := mass_mono G b; omega
          obtain ⟨T0,t0,l0⟩ := t.next (G.symm hy) k1
          refine ih _ fm F y T0 rfl (fun x => ?_) t0 ⟨g,yg,fw⟩
          have a := l0 x; have b := t0.ones x; have c := both x; have d := fE x
          by_cases e : x = y
          · subst e; omega
          · simp only [addBoard,single,if_neg e] at a; omega

/-- An empty site that belongs to the crossing `w`: a trail from `w` ends next to it, and it is a hook. -/
def OwnEnd (G : Graph V) (r : V) (K : Board V) (l : List V) (w g : V) : Prop :=
  K g = 0 ∧ g ∉ l ∧ g ≠ r ∧ (∃ h T, Stem G K w h T ∧ G.adj g h) ∧
    ∃ U D, Web G r K w U D ∧ Hook G r U D w g

/-- **Two empty sites for each crossing.** -/
theorem Joined.ends_exist (j : Joined G r A B K l) {v w : V} (vl : v ∈ l) (wl : w ∈ l) (vw : v ≠ w)
    (kv : Solves G (addBoard K (single v 1)) r) (kw : Solves G (addBoard K (single w 1)) r) :
    ∃ z e, (z ≠ e ∧ ¬ G.adj z r) ∧ OwnEnd G r K l w z ∧ OwnEnd G r K l w e ∧
      ∃ U E T h, (∀ x, U x + E x + T x ≤ K x) ∧ Delivers G U w 1 ∧ Stem G K w h T ∧ G.adj e h ∧
        Solves G (addBoard E (single e 1)) r := by
  obtain ⟨U,D,web⟩ := web_of (show v ≠ r from fun h => j.rl (h ▸ vl)) j.lose kv
  obtain ⟨U',D',web'⟩ := web_of (show w ≠ r from fun h => j.rl (h ▸ wl)) j.lose kw
  have uw : U' w = 0 := by
    have h := web'.le w; have := j.off w wl; simp only [addBoard] at h; omega
  obtain ⟨z,h1,T1,E1,t1,a1,z0,zl,zr,le1,d1⟩ :=
    j.way_in vl wl vw web web' _ U' w _ rfl (fun _ => Nat.le_refl _) .nil uw web'.give
  obtain ⟨e,h2,T2,E2,t2,a2,e0,el,er,le2,d2⟩ :=
    j.way_out vl wl vw web web' _ D' w _ rfl (fun _ => Nat.le_refl _) .nil web'.take
  refine ⟨z,e,⟨?_,fun a => j.lose (dmono (fun x => by
    have := le1 x; have := web'.le x; simp only [addBoard] at *; omega) (near_two a d1))⟩,⟨z0,zl,zr,⟨h1,T1,t1,a1⟩,U',D',web',D',E1,fun x => ?_,.inr web'.take,fun h a => ?_⟩,
    ⟨e0,el,er,⟨h2,T2,t2,a2⟩,U',D',web',U',E2,fun x => ?_,.inl web'.give,fun h a => .inr ⟨e,G.symm a,d2⟩⟩,
    U',E2,T2,h2,fun x => ?_,web'.give,t2,a2,d2⟩
  · rintro rfl
    obtain ⟨F,p,q⟩ := d1
    refine j.lose (dmono (fun x => ?_) (feed (k := 1) ⟨F,p,by omega⟩ d2))
    have := le1 x; have := le2 x; have := web'.le x
    simp only [addBoard] at *; omega
  · have := le1 x; simp only [addBoard]; omega
  · exact .inl (move_one (k := 1) a d1)
  · have := le2 x; simp only [addBoard]; omega
  · have := le2 x; have := web'.le x; simp only [addBoard] at *; omega

/-- **Different crossings have different empty sites.** -/
theorem Joined.ends_apart (j : Joined G r A B K l) {v w g : V} (vl : v ∈ l) (wl : w ∈ l) (vw : v ≠ w)
    (a : OwnEnd G r K l v g) (b : OwnEnd G r K l w g) : False := by
  obtain ⟨_,_,_,_,U,D,web,hook⟩ := a
  obtain ⟨_,_,_,⟨h,T,t,gh⟩,_⟩ := b
  exact j.no_hook vl wl vw web hook t (j.avoid vl wl vw web t) gh

/-! ## The count -/

theorem mass_sg : ∀ l : List V, mass G (sg l) = l.length
  | [] => by
    have : ∀ L : List V, total L (sg ([] : List V)) = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => simp only [total,ih]; simp [sg]
    exact this _
  | a :: l => by
    have e : sg (a :: l) = addBoard (single a 1) (sg l) := by
      funext x
      have := sg_split [] l a x
      simp only [List.nil_append] at this
      rw [this]; simp [sg,addBoard]
    rw [e,mass_add,mass_single,mass_sg l,List.length_cons]; omega

/-- Different sites with a property are at most all of them. -/
theorem length_le_sites {Z : V → Prop} {L : List V} (nd : L.Nodup) (all : ∀ x ∈ L, Z x) :
    L.length ≤ sites G Z := by
  classical
  rw [← mass_sg (G := G) L]
  refine total_le_total (fun x _ => ?_)
  by_cases h : x ∈ L
  · rw [if_pos (all x h)]; exact List.nodup_iff_count.1 nd x
  · rw [sg_zero h]; exact Nat.zero_le _

theorem sg_parts (l : List V) (p : V → Bool) (x : V) :
    sg l x = sg (l.filter p) x + sg (l.filter fun v => !p v) x := by
  induction l with
  | nil => simp [sg]
  | cons a l ih =>
    simp only [sg] at ih ⊢
    cases h : p a <;> simp [List.filter_cons,h,List.count_cons,ih] <;> omega

/-- **Many crossings.** At least `pairs - 6` sites of the path are crossings. -/
theorem Joined.many {C : Board V} (j : Joined G r A B K l) (all : Priced G r C)
    (eC : ∀ v, K v + sg l v + A v + B v = C v) (ma : mass G A = 4) (mb : mass G B = 4) (p : V → Bool)
    (cross : ∀ v, p v = true ↔ Solves G (addBoard K (single v 1)) r) :
    pairSum G C ≤ (l.filter p).length + 6 := by
  have lose : ¬ Solves G (addBoard K (sg (l.filter fun v => !p v))) r := by
    intro win
    rcases one_site j.link j.nd j.rl j.lose _ _ rfl
      (fun x => by have := sg_parts l p x; omega) win with h | ⟨v,vl,mv,wv⟩
    · exact j.fail h
    · have : v ∈ l.filter fun v => !p v := List.one_le_count_iff.1 mv
      have := (List.mem_filter.1 this).2
      rw [(cross v).2 wv] at this; simp at this
  have h := kept_reach all lose
  rw [mass_add,mass_sg] at h
  have e : C = addBoard (addBoard K (addBoard (sg (l.filter p)) (sg (l.filter fun v => !p v))))
      (addBoard A B) := by
    funext x; have := eC x; have := sg_parts l p x; simp only [addBoard]; omega
  have m := congrArg (mass G) e
  rw [mass_add,mass_add,mass_add,mass_add,mass_sg,mass_sg,ma,mb] at m
  have t := mass_eq_two_pairSum_add_odd G C
  omega

/-- There are at most `pairs - 2` empty sites besides the root. -/
theorem few_empty {C : Board V} (all : Priced G r C) (root : C r = 0) (zero : ∀ v, C v % 2 = 0 → C v = 0) :
    sites G (fun v => C v = 0 ∧ v ≠ r) + 2 ≤ pairSum G C := by
  classical
  have still : ∀ {E : Board V}, Reach G (fun _ => 0) E → ∀ x, E x = 0 := by
    intro E w
    induction w with
    | refl => exact fun _ => rfl
    | tail _ s ih => obtain ⟨u,_,_,two,_⟩ := s; have := ih u; omega
  have h := kept_reach all (K := fun _ => 0) (fun ⟨E,w,o⟩ => by have := still w r; omega)
  have t := mass_eq_two_pairSum_add_odd G C
  have odd : total G.verts (fun v => C v % 2) = oddCount G C := by
    have : mass G C = 2 * pairSum G C + total G.verts (fun v => C v % 2) := by
      unfold mass pairSum
      rw [show 2 * total G.verts (fun v => C v / 2) =
        total G.verts (fun v => C v / 2) + total G.verts (fun v => C v / 2) by omega,← total_add,← total_add]
      exact total_congr fun v _ => by omega
    omega
  have z : mass G (fun _ : V => 0) = 0 := by
    exact mass_sg (G := G) ([] : List V)
  have e : sites G (fun v => v ≠ r ∧ ¬ Delivers G (fun _ => 0) v 1) =
      oddCount G C + sites G (fun v => C v = 0 ∧ v ≠ r) := by
    rw [← odd]
    unfold sites
    rw [← total_add]
    refine total_congr fun v _ => ?_
    have no : ¬ Delivers G (fun _ => 0) v 1 := fun ⟨E,w,o⟩ => by have := still w v; omega
    by_cases vr : v = r
    · subst vr; simp [root]
    · by_cases c : C v = 0
      · simp [vr,no,c]
      · have := zero v
        have o : C v % 2 = 1 := by omega
        simp [vr,no,c,o]
  rw [z,e] at h
  omega

theorem two_other : ∀ {L : List V}, L.Nodup → 2 ≤ L.length → ∀ w ∈ L, ∃ v ∈ L, v ≠ w
  | a :: b :: L, nd, _, w, _ => by
    by_cases h : a = w
    · refine ⟨b,by simp,?_⟩
      rintro rfl
      subst h; simp at nd
    · exact ⟨a,by simp,h⟩
  | [_], _, h, _, _ => by simp at h
  | [], _, h, _, _ => by simp at h

/-- **Joined full groups need few pairs.** Let `C` be as in `LossCore` with every even site empty, and let it
    fail two. If a path of odd sites joins the hubs of two full groups, `C` has at most ten pairs. -/
theorem joined_at_most_ten {C : Board V} {u u' w w' : V} (all : Priced G r C) (root : C r = 0)
    (zero : ∀ v, C v % 2 = 0 → C v = 0) (fail : ¬ Delivers G C r 2)
    (ma : mass G A = 4) (mb : mass G B = 4) (ea : ∀ v, A v % 2 = 0) (eb : ∀ v, B v % 2 = 0)
    (da : Delivers G A u 2) (db : Delivers G B u' 2)
    (uw : G.adj u w) (wr : G.adj w r) (uw' : G.adj u' w') (wr' : G.adj w' r)
    (path : PathList G u u' l) (nd : l.Nodup) (rl : r ∉ l)
    (le : leBoard (addBoard (sg l) (addBoard A B)) C) : pairSum G C ≤ 10 := by
  classical
  by_cases eight : 8 ≤ pairSum G C
  case neg => omega
  obtain ⟨K,eK,g⟩ := joined_gate all fail eight ma mb da db uw wr uw' wr' path nd rl le
  have link := linked_of_path path (port_hub db uw' wr') A (port_hub da uw wr)
  have eC : C = addBoard (addBoard K (sg l)) (addBoard A B) := by
    funext v; have := eK v; simp only [addBoard]; omega
  have j : Joined G r A B K l := by
    refine ⟨link,nd,rl,by rwa [← eC],g.lose,g.off,fun x h => ?_⟩
    by_cases xl : x ∈ l
    · exact g.off x xl
    · have := eK x; have := sg_zero xl; have := ea x; have := eb x; have := zero x
      omega
  let p : V → Bool := fun v => decide (Solves G (addBoard K (single v 1)) r)
  have cross : ∀ v, p v = true ↔ Solves G (addBoard K (single v 1)) r := fun v => by simp [p]
  have many := j.many all eK ma mb p cross
  let L := l.filter p
  have ndL : L.Nodup := nd.filter _
  have inL : ∀ v ∈ L, v ∈ l ∧ Solves G (addBoard K (single v 1)) r := fun v h =>
    ⟨(List.mem_filter.1 h).1,(cross v).1 (List.mem_filter.1 h).2⟩
  have len : 2 ≤ L.length := by show 2 ≤ (l.filter p).length; omega
  have ends : ∀ x, ∃ q : V × V, x ∈ L → q.1 ≠ q.2 ∧ OwnEnd G r K l x q.1 ∧ OwnEnd G r K l x q.2 := by
    intro x
    by_cases h : x ∈ L
    · obtain ⟨v,hv,vx⟩ := two_other ndL len x h
      obtain ⟨z,e,a,b,c,_⟩ := j.ends_exist (inL v hv).1 (inL x h).1 vx (inL v hv).2 (inL x h).2
      exact ⟨(z,e),fun _ => ⟨a.1,b,c⟩⟩
    · exact ⟨(r,r),fun h' => absurd h' h⟩
  let f : V → V × V := fun x => Classical.choose (ends x)
  have hf : ∀ x, x ∈ L → (f x).1 ≠ (f x).2 ∧ OwnEnd G r K l x (f x).1 ∧ OwnEnd G r K l x (f x).2 :=
    fun x => Classical.choose_spec (ends x)
  have same : ∀ x ∈ L, ∀ y ∈ L, ∀ s, OwnEnd G r K l x s → OwnEnd G r K l y s → x = y := by
    intro x hx y hy s a b
    apply Classical.byContradiction
    intro n; exact j.ends_apart (inL x hx).1 (inL y hy).1 n a b
  have key : ∀ M : List V, M.Nodup → (∀ x ∈ M, x ∈ L) →
      ∃ N : List V, N.Nodup ∧ N.length = 2 * M.length ∧ ∀ s ∈ N, ∃ x ∈ M, OwnEnd G r K l x s := by
    intro M
    induction M with
    | nil => intro _ _; exact ⟨[],by simp,by simp,by simp⟩
    | cons a M ih =>
      intro nm sub
      obtain ⟨N,n1,n2,n3⟩ := ih (List.nodup_cons.1 nm).2 (fun x h => sub x (List.mem_cons_of_mem _ h))
      obtain ⟨d,o1,o2⟩ := hf a (sub a (by simp))
      have new : ∀ s, OwnEnd G r K l a s → s ∉ N := by
        intro s o h
        obtain ⟨x,xm,o'⟩ := n3 s h
        have := same a (sub a (by simp)) x (sub x (List.mem_cons_of_mem _ xm)) s o o'
        subst this; exact (List.nodup_cons.1 nm).1 xm
      refine ⟨(f a).1 :: (f a).2 :: N,?_,by simp [n2]; omega,?_⟩
      · refine List.nodup_cons.2 ⟨fun h => ?_,List.nodup_cons.2 ⟨new _ o2,n1⟩⟩
        rcases List.mem_cons.1 h with h | h
        · exact d h
        · exact new _ o1 h
      · intro s h
        rcases List.mem_cons.1 h with h | h
        · exact ⟨a,by simp,h ▸ o1⟩
        · rcases List.mem_cons.1 h with h | h
          · exact ⟨a,by simp,h ▸ o2⟩
          · obtain ⟨x,xm,o⟩ := n3 s h
            exact ⟨x,List.mem_cons_of_mem _ xm,o⟩
  obtain ⟨N,n1,n2,n3⟩ := key L ndL (fun _ h => h)
  have bound := length_le_sites (G := G) (Z := fun v => C v = 0 ∧ v ≠ r) n1 (fun s h => by
    obtain ⟨x,_,k0,sl,sr,_⟩ := n3 s h
    have := eK s; have := sg_zero sl; have := ea s; have := eb s; have := zero s
    exact ⟨by omega,sr⟩)
  have few := few_empty all root zero
  have : (l.filter p).length = L.length := rfl
  omega
end Seven
#print axioms Seven.Joined.ends_exist
#print axioms Seven.Joined.ends_apart
#print axioms Seven.joined_at_most_ten
