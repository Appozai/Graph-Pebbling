import SevenDoors

/-! # Both parts of a crossing double the same empty site
    Setting of `SevenWeb`. At a crossing `w` the rest `K` contains three separate boards: `U` puts a pebble on
    `w`, `T` is a trail of single pebbles from `w` to a neighbour of a door `e`, and `E` puts a pebble on `e`.
    `door_in`: if `E` has the least possible mass, `E` can double an empty site off the path that is not next
    to the root. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B K : Board V} {l : List V}
open Ports

/-- A crossing at `v` that ends at a door `e`; `U` and `E` have no spare pebble. -/
structure Legs (G : Graph V) (r : V) (K : Board V) (l : List V) (v : V) (U E T : Board V) (h e : V) : Prop where
  le : ∀ x, U x + E x + T x ≤ K x
  give : Delivers G U v 1
  minU : ∀ x, 1 ≤ U x → ¬ Delivers G (drop U x) v 1
  arr : Delivers G E e 1
  minE : ∀ x, 1 ≤ E x → ¬ Delivers G (drop E x) e 1
  stem : Stem G K v h T
  eh : G.adj e h
  er : G.adj e r
  e0 : K e = 0
  el : e ∉ l

/-- The two halves of a trail at one of its sites. -/
theorem Stem.both {w h : V} {T : Board V} (t : Stem G K w h T) : ∀ q, 1 ≤ T q →
    ∃ T1, leBoard (addBoard T1 (single q 1)) T ∧ ∀ X, Use G r X h → Use G r (addBoard X T1) q := by
  induction t with
  | nil => intro q h; simp at h
  | @step h p T t a k z ih =>
    intro q hq
    by_cases e : q = p
    · subst e
      refine ⟨fun _ => 0,fun x => by simp only [addBoard]; omega,fun X u => u.mono fun x => by simp [addBoard]⟩
    · simp only [addBoard,single,if_neg e] at hq
      obtain ⟨T1,l1,c1⟩ := ih q (by omega)
      refine ⟨addBoard T1 (single p 1),fun x => ?_,fun X u => ?_⟩
      · have := l1 x; simp only [addBoard] at *; omega
      · exact (c1 _ (u.walk a)).mono fun x => by simp only [addBoard]; omega

/-- A trail carries a pebble to its start. -/
theorem Stem.bring {w h : V} {T : Board V} (t : Stem G K w h T) : ∀ X : Board V, Delivers G X h 1 →
    Delivers G (addBoard X T) w 1 := by
  induction t with
  | nil => exact fun X d => dmono (fun x => by simp [addBoard]) d
  | @step h q T _ a _ _ ih =>
    intro X d
    exact dmono (fun x => by simp only [addBoard]; omega)
      (ih _ (move_one (k := 1) a (delivers_plus (i := 1) (j := 1) d (lone q 1))))

namespace Legs
variable {v h e : V} {U E T : Board V}

theorem near (L : Legs G r K l v U E T h e) {X : Board V} (d : Delivers G X e 1) : Use G r X h :=
  .inr ⟨e,G.symm L.eh,near_two L.er (delivers_plus (i := 1) (j := 1) d (lone e 1))⟩

theorem out (L : Legs G r K l v U E T h e) {X : Board V} (d : Delivers G X e 1) :
    Use G r (addBoard X T) v := L.stem.carry X (L.near d)

/-- A pebble of `U` or `E` can be sent to any neighbour, while the other board serves `v`. -/
theorem lend (L : Legs G r K l v U E T h e) {q : V} (one : K q = 1) (kv : K v = 0) (used : 1 ≤ U q + E q) :
    ∃ X Y, (∀ x, X x + Y x ≤ U x + E x + T x) ∧ Use G r X v ∧ ∀ g, G.adj q g → Delivers G Y g 1 := by
  have qv : q ≠ v := by rintro rfl; omega
  have qe : q ≠ e := by rintro rfl; have := L.e0; omega
  by_cases uq : 1 ≤ U q
  · obtain ⟨U1,D1,_,le,u,_,_⟩ := split qv (L.minU q uq) (by rw [drop_add uq]; exact L.give)
    refine ⟨addBoard E T,addBoard U1 (single q 1),fun x => ?_,L.out L.arr,fun g a =>
      move_one (k := 1) a (delivers_plus (i := 1) (j := 1) u (lone q 1))⟩
    have := le x; have := congrFun (drop_add uq) x
    simp only [addBoard] at *; omega
  · have eq : 1 ≤ E q := by omega
    obtain ⟨U1,D1,_,le,u,_,_⟩ := split qe (L.minE q eq) (by rw [drop_add eq]; exact L.arr)
    refine ⟨U,addBoard U1 (single q 1),fun x => ?_,.inl L.give,fun g a =>
      move_one (k := 1) a (delivers_plus (i := 1) (j := 1) u (lone q 1))⟩
    have := le x; have := congrFun (drop_add eq) x
    simp only [addBoard] at *; omega

theorem hook (L : Legs G r K l v U E T h e) {q : V} (one : K q = 1) (kv : K v = 0)
    (used : 1 ≤ U q + E q + T q) :
    ∃ X Y, (∀ x, X x + Y x ≤ U x + E x + T x) ∧ Use G r X v ∧ ∀ g, G.adj q g → Use G r Y g := by
  by_cases c : 1 ≤ U q + E q
  · obtain ⟨X,Y,a,b,d⟩ := L.lend one kv c
    exact ⟨X,Y,a,b,fun g n => .inl (d g n)⟩
  · obtain ⟨T1,l1,c1⟩ := L.stem.both (r := r) q (by omega)
    refine ⟨U,addBoard (addBoard E T1) (single q 1),fun x => ?_,.inl L.give,fun g a =>
      (c1 E (L.near L.arr)).walk a⟩
    have := l1 x; simp only [addBoard] at *; omega
end Legs

/-- A board that serves `v` and a board that serves the end of a trail from `w`. -/
theorem Joined.no_meet (j : Joined G r A B K l) {v w h : V} (vl : v ∈ l) (wl : w ∈ l) (vw : v ≠ w)
    {X Y S : Board V} (le : ∀ x, X x + Y x + S x ≤ K x) (u : Use G r X v) (f : Use G r Y h)
    (t : Stem G K w h S) : False :=
  j.apart vl wl vw (fun x => by have := le x; simp only [addBoard]; omega) u (t.carry Y f)

theorem Joined.clear (j : Joined G r A B K l) {v w h e : V} {U E T : Board V} (vl : v ∈ l) (wl : w ∈ l)
    (vw : v ≠ w) (L : Legs G r K l v U E T h e) {g : V} {S : Board V} (t : Stem G K w g S) :
    ∀ x, 1 ≤ S x → U x + E x + T x = 0 := by
  induction t with
  | nil => intro x h; simp at h
  | @step g q S t a k z ih =>
    intro x hx
    by_cases e : x = q
    · subst e
      apply Classical.byContradiction
      intro n
      obtain ⟨X,Y,le,u,f⟩ := L.hook k (j.off v vl) (by omega)
      refine j.no_meet vl wl vw (fun x => ?_) u (f g a) t
      have := le x; have := L.le x; have := t.ones x; have := ih x
      omega
    · simp only [addBoard,single,if_neg e] at hx
      exact ih x (by omega)

/-- One of two separate boards leaves a pair of a pile free. -/
theorem Joined.spare_pair (j : Joined G r A B K l) {v h e q : V} {U E T : Board V}
    (L : Legs G r K l v U E T h e) (two : 2 ≤ K q) :
    ∃ X, Use G r X v ∧ (∀ x, X x ≤ U x + E x + T x) ∧ X q + 2 ≤ K q := by
  have od : K q % 2 = 1 := by have := j.odd q; omega
  have lq := L.le q
  have tq := L.stem.ones q
  by_cases c : U q ≤ E q
  · exact ⟨U,.inl L.give,fun x => by omega,by omega⟩
  · exact ⟨addBoard E T,L.out L.arr,fun x => by simp only [addBoard]; omega,by simp only [addBoard]; omega⟩

/-- `way_in` for any board that reaches `w`, while a separate board serves `w`. -/
theorem Joined.way_in2 (j : Joined G r A B K l) {v w h0 e0 : V} {U0 E0 T0 M R : Board V} (vl : v ∈ l)
    (wl : w ∈ l) (vw : v ≠ w) (L : Legs G r K l v U0 E0 T0 h0 e0) (le : ∀ x, M x + R x ≤ K x)
    (use : Use G r R w) :
    ∀ n, ∀ (E : Board V) (h : V) (T : Board V), mass G E = n → leBoard E M → Stem G K w h T → E h = 0 →
      Delivers G E h 1 → ∃ z h' T' E', Stem G K w h' T' ∧ G.adj z h' ∧ K z = 0 ∧ z ∉ l ∧ z ≠ r ∧
        leBoard E' M ∧ Delivers G E' z 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E h T m sub t zero d
    obtain ⟨q,qh,two⟩ := arrive zero d
    have subK : leBoard E K := fun x => by have := sub x; have := le x; omega
    have qr : q ≠ r := by
      rintro rfl
      obtain ⟨F,a,b⟩ := two
      exact j.lose (dmono subK ⟨F,a,by omega⟩)
    by_cases big : 2 ≤ K q
    · obtain ⟨X,u,lx,xq⟩ := j.spare_pair L big
      have free := j.clear vl wl vw L t
      refine (j.no_meet vl wl vw (X := X) (Y := single q 2) (fun x => ?_) u
        (.inl (move_one (k := 1) qh (lone q 2))) t).elim
      have := lx x; have := L.le x; have := t.ones x; have := free x
      by_cases e : x = q
      · subst e; simp only [single,if_true]; omega
      · simp only [single,if_neg e]; omega
    obtain ⟨X,Y,xy,dx,dy⟩ := halve two
    have less := mass_mono G xy
    rw [mass_add] at less
    have := some_mass (G := G) dx
    have := some_mass (G := G) dy
    obtain ⟨Z,zE,zm,z0,dz⟩ : ∃ Z, leBoard Z E ∧ mass G Z < n ∧ Z q = 0 ∧ Delivers G Z q 1 := by
      have a := xy q; have b := subK q
      simp only [addBoard] at a
      by_cases c : X q = 0
      · exact ⟨X,fun x => by have := xy x; simp only [addBoard] at this; omega,by omega,c,dx⟩
      · exact ⟨Y,fun x => by have := xy x; simp only [addBoard] at this; omega,by omega,by omega,dy⟩
    have zM : leBoard Z M := fun x => Nat.le_trans (zE x) (sub x)
    by_cases ql : q ∈ l
    · by_cases qw : q = w
      · subst qw
        exact ih _ zm Z q _ rfl zM .nil z0 dz
      · refine (j.apart ql wl qw (fun x => ?_) (.inl dz) use).elim
        have := zM x; have := le x
        simp only [addBoard] at *; omega
    · by_cases k0 : K q = 0
      · exact ⟨q,h,T,E,t,qh,k0,ql,qr,sub,two⟩
      · obtain ⟨T1,t1,_⟩ := t.next qh (by omega)
        exact ih _ zm Z q T1 rfl zM t1 z0 dz

/-- An arrival needs a pair. -/
theorem needs_pair {Y : Board V} {q : V} (zero : Y q = 0) (d : Delivers G Y q 1) : ∃ x, 2 ≤ Y x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨F,w,one⟩ := d
  have same : F = Y := by
    clear one
    induction w with
    | refl => rfl
    | tail _ s ih => obtain ⟨u,_,_,two,_⟩ := s; exact absurd ⟨u,ih ▸ two⟩ no
  rw [same] at one; omega

/-- Take away spare pebbles. -/
theorem Legs.trim {v h e : V} {U E T : Board V} (le : ∀ x, U x + E x + T x ≤ K x) (give : Delivers G U v 1)
    (arr : Delivers G E e 1) (stem : Stem G K v h T) (eh : G.adj e h) (er : G.adj e r) (e0 : K e = 0)
    (el : e ∉ l) : ∃ U' E', leBoard U' U ∧ leBoard E' E ∧ Legs G r K l v U' E' T h e := by
  obtain ⟨U',l1,p1,q1⟩ := minimal_board (G := G) (fun U => Delivers G U v 1) _ U rfl give
  obtain ⟨E',l2,p2,q2⟩ := minimal_board (G := G) (fun E => Delivers G E e 1) _ E rfl arr
  exact ⟨U',E',l1,l2,fun x => by have := le x; have := l1 x; have := l2 x; omega,p1,q1,p2,q2,stem,eh,er,e0,el⟩

/-- **The second part also starts at a doubled empty site.** -/
theorem Joined.door_in (j : Joined G r A B K l) {v w hv ev h e : V} {Uv Ev Tv U E T : Board V} (vl : v ∈ l)
    (wl : w ∈ l) (vw : v ≠ w) (Lv : Legs G r K l v Uv Ev Tv hv ev) (L : Legs G r K l w U E T h e)
    (least : ∀ U' E', Legs G r K l w U' E' T h e → mass G E ≤ mass G E') :
    ∀ n, ∀ (E0 : Board V) (g : V) (S : Board V), mass G E0 = n → (∀ x, E0 x + S x ≤ E x) →
      Stem G K e g S → (∀ x, 1 ≤ S x → Uv x + Ev x + Tv x = 0) → E0 g = 0 → Delivers G E0 g 1 →
      ∃ z E1, K z = 0 ∧ z ∉ l ∧ z ≠ r ∧ leBoard E1 E ∧ Delivers G E1 z 2 := by
  have freeT := j.clear vl wl vw Lv L.stem
  have freeTv := j.clear wl vl (Ne.symm vw) L Lv.stem
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E0 g S m both t free zero d
    obtain ⟨q,qg,two⟩ := arrive zero d
    have sub : leBoard E0 E := fun x => by have := both x; omega
    have subK : leBoard E0 K := fun x => by have := sub x; have := L.le x; omega
    have qr : q ≠ r := by
      rintro rfl
      obtain ⟨F,a,b⟩ := two
      exact j.lose (dmono subK ⟨F,a,by omega⟩)
    -- whatever can be sent to `g` serves `w`
    have serve : ∀ X Y : Board V, Use G r X v → (∀ x, X x + Y x + S x + T x ≤ K x) → Delivers G Y g 1 →
        False := by
      intro X Y u le y
      refine j.apart vl wl vw (fun x => ?_) u (L.out (t.bring Y y))
      have := le x; simp only [addBoard]; omega
    by_cases big : 2 ≤ K q
    · obtain ⟨X,u,lx,xq⟩ := j.spare_pair Lv big
      refine (serve X (single q 2) u (fun x => ?_) (move_one (k := 1) qg (lone q 2))).elim
      have := lx x; have := Lv.le x; have := t.ones x; have := L.stem.ones x
      have := free x; have := freeT x; have := both x; have := L.le x
      by_cases e : x = q
      · subst e; simp only [single,if_true]; omega
      · simp only [single,if_neg e]; omega
    obtain ⟨X,Y,xy,dx,dy⟩ := halve two
    have less := mass_mono G xy
    rw [mass_add] at less
    have := some_mass (G := G) dx
    have := some_mass (G := G) dy
    obtain ⟨Z,zE,zm,z0,dz⟩ : ∃ Z, leBoard Z E0 ∧ mass G Z < n ∧ Z q = 0 ∧ Delivers G Z q 1 := by
      have a := xy q; have b := subK q
      simp only [addBoard] at a
      by_cases c : X q = 0
      · exact ⟨X,fun x => by have := xy x; simp only [addBoard] at this; omega,by omega,c,dx⟩
      · exact ⟨Y,fun x => by have := xy x; simp only [addBoard] at this; omega,by omega,by omega,dy⟩
    by_cases ql : q ∈ l
    · refine False.elim ?_
      by_cases qw : q = w
      · -- two arrivals of `E` and one of `U` on `w`: both ports win there
        subst qw
        obtain ⟨l1,l2,el⟩ := List.append_of_mem ql
        obtain ⟨a,b⟩ := j.link l1 q l2 el
        refine j.fail (dmono (fun x => ?_) (two_of (a.absorb L.give) (feed two b.2) (fun _ => Nat.le_refl _)))
        have := sub x; have := L.le x; have := sg_split l1 l2 q x
        rw [el]; simp only [addBoard] at *; omega
      · refine j.apart ql wl qw (fun x => ?_) (.inl dz) (.inl L.give)
        have := zE x; have := sub x; have := L.le x
        simp only [addBoard]; omega
    by_cases k0 : K q = 0
    · exact ⟨q,E0,k0,ql,qr,sub,two⟩
    have k1 : K q = 1 := by omega
    by_cases tq : 1 ≤ T q
    · -- the site lies on the trail from `w`
      obtain ⟨T0,t0,_⟩ := L.stem.cut q tq
      obtain ⟨z,_,_,E',_,_,a,b,c,d',e'⟩ := j.way_in2 vl wl vw Lv (M := E) (R := U)
        (fun x => by have := L.le x; omega) (.inl L.give) _ Z q T0 rfl
        (fun x => Nat.le_trans (zE x) (sub x)) t0 z0 dz
      exact ⟨z,E',a,b,c,d',e'⟩
    by_cases sq : 1 ≤ S q
    · -- seen before
      obtain ⟨S0,t0,l0⟩ := t.cut q sq
      refine ih _ zm Z q S0 rfl (fun x => ?_) t0 (fun x hx => free x (Nat.le_trans hx (l0 x))) z0 dz
      have := zE x; have := l0 x; have := both x; omega
    by_cases eq : 1 ≤ E0 q
    · have no : Uv q + Ev q + Tv q = 0 := by
        apply Classical.byContradiction
        intro n
        have tv : Tv q = 0 := by
          apply Classical.byContradiction
          intro c
          have := freeTv q (by omega); have := sub q; omega
        obtain ⟨X',Y',le',u,f⟩ := Lv.lend k1 (j.off v vl) (by omega)
        refine serve X' Y' u (fun x => ?_) (f g qg)
        have := le' x; have := Lv.le x; have := t.ones x; have := L.stem.ones x
        have := free x; have := freeT x; have := both x; have := L.le x
        omega
      refine ih _ zm Z q _ rfl (fun x => ?_) (t.step qg k1 (by omega)) (fun x hx => ?_) z0 dz
      · have := zE x; have := both x
        by_cases e : x = q
        · subst e; simp only [addBoard,single,if_true]; omega
        · simp only [addBoard,single,if_neg e]; omega
      · by_cases e : x = q
        · subst e; exact no
        · simp only [addBoard,single,if_neg e] at hx; exact free x (by omega)
    · -- otherwise one of the two arrivals is enough, and `E` was not least
      refine False.elim ?_
      have xq : X q = 0 := by have := xy q; simp only [addBoard] at this; omega
      have yq : Y q = 0 := by have := xy q; simp only [addBoard] at this; omega
      have new : Delivers G (addBoard X (addBoard S (single q 1))) e 1 := (t.step qg k1 (by omega)).bring X dx
      obtain ⟨y,hy⟩ := needs_pair yq dy
      have my : 2 ≤ mass G Y := Nat.le_trans hy (le_total_of_mem (f := Y) (G.complete y))
      have mS := mass_mono G (A := addBoard E0 S) (B := E) (fun x => both x)
      rw [mass_add] at mS
      have finish : ∀ W : Board V, Delivers G W w 1 → (∀ x, x ≠ q → W x ≤ U x + Y x) → W q = 0 → False := by
        intro W give a b
        obtain ⟨U',E',_,l2,L'⟩ := Legs.trim (r := r) (l := l) (K := K) (T := T)
          (E := addBoard X (addBoard S (single q 1))) (fun x => by
            by_cases e : x = q
            · subst e; simp only [addBoard,single,if_true]; omega
            · have := a x e; have := xy x; have := both x; have := L.le x
              simp only [addBoard,single,if_neg e] at *; omega) give new L.stem L.eh L.er L.e0 L.el
        have p := least U' E' L'
        have q' := mass_mono G l2
        rw [mass_add,mass_add,mass_single] at q'
        omega
      by_cases uq : 1 ≤ U q
      · have e := drop_add uq
        have u1 : U q = 1 := by have := L.le q; omega
        refine finish (addBoard (drop U q) Y) (feed dy (by rw [e]; exact L.give)) (fun x n => ?_) ?_
        · simp only [addBoard,drop,if_neg n]; omega
        · simp only [addBoard,drop,if_true]; omega
      · exact finish U L.give (fun x _ => by omega) (by omega)
end Seven
#print axioms Seven.Joined.door_in
