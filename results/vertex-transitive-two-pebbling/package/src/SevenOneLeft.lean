import SevenSoloOne
import SevenSixPlain

/-! # Six pairs, one centre: one shape is left
    `far_one`: the centre is within two steps of the root (a door count with weights).
    `one_centre_left`: a six-pair loss with one centre has exactly two tied pairs, `s` with (A,B) = (0,7) and `t` with (1,5), and
    `x0` has a pebble in the root layer. Every other shape is excluded. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-! ## Doors with weights -/
theorem Cost8.door_big (co : Cost8 G r B) {x w : V} (px : 6 ≤ B x) (d : Door1 G r B x w) : False := by
  obtain ⟨wr,a | ⟨y,oy,a,b⟩⟩ := d
  · refine co.two (W:=single x 4) (fun v => ?_) wr (pass_two a (lone x 4)) (by rw [mass_single]; omega)
    unfold single; split <;> simp_all <;> omega
  · have xy := adj_ne a
    refine co.two (W:=addBoard (single x 6) (single y 1)) (fun v => ?_) wr
      (pass_two b (delivers_plus (i:=3) (j:=1) (move_one (k:=3) a (lone x 6)) (lone y 1))) (by rw [mass_add,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind

theorem Cost8.door_pair (co : Cost8 G r B) {x x' w : V} (ne : x ≠ x') (px : 4 ≤ B x) (px' : 2 ≤ B x')
    (d : Door1 G r B x w) (d' : Door1 G r B x' w) : False := by
  obtain ⟨y,oy,a,a',b,_⟩ := co.door_two ne (by omega) px' d d'
  have k := adj_ne a; have k' := adj_ne a'
  refine co.two (W:=addBoard (single x 4) (addBoard (single x' 2) (single y 1))) (fun v => ?_) d.1
    (pass_two b (delivers_plus (i:=2) (j:=2) (pass_two a (lone x 4)) (plus_two (pass_one a' (lone x' 2)) (lone y 1))))
    (by simp only [mass_add,mass_single]; omega)
  simp only [addBoard,single]; grind

theorem Cost8.door_direct (co : Cost8 G r B) {x x' w : V} (ne : x ≠ x') (px : 2 ≤ B x) (px' : 2 ≤ B x')
    (a : G.adj x w) (wr : G.adj w r) (d' : Door1 G r B x' w) : False := by
  obtain ⟨y,oy,c,c',b,_⟩ := co.door_two ne px px' ⟨wr,.inl a⟩ d'
  have k := adj_ne c; have k' := adj_ne c'
  refine co.two (W:=addBoard (single x 2) (addBoard (single x' 2) (single y 1))) (fun v => ?_) wr
    (plus_two (pass_one a (lone x 2)) (pass_one b (plus_two (pass_one c' (lone x' 2)) (lone y 1))))
    (by simp only [mass_add,mass_single]; omega)
  simp only [addBoard,single]; grind

open Classical in
/-- Pairs that each reach a door in `D` weigh at most twice the size of `D`. -/
theorem Cost8.doors_weight (co : Cost8 G r B) {T D : V → Prop} (h : ∀ x, T x → 2 ≤ B x ∧ ∃ w, D w ∧ Door1 G r B x w) :
    total G.verts (fun x => if T x then B x / 2 else 0) ≤ 2 * sites G D := by
  obtain ⟨g,hg⟩ : ∃ g : V → V, ∀ x, T x → D (g x) ∧ Door1 G r B x (g x) := by
    refine Classical.axiomOfChoice (r:=fun x w => T x → D w ∧ Door1 G r B x w) fun x => ?_
    by_cases q : T x
    · obtain ⟨w,k⟩ := (h x q).2; exact ⟨w,fun _ => k⟩
    · exact ⟨x,fun k => (q k).elim⟩
  have sw := total_swap G.verts G.verts (fun x w => if T x ∧ w = g x then B x / 2 else 0)
  have left : total G.verts (fun x => total G.verts (fun w => if T x ∧ w = g x then B x / 2 else 0)) =
      total G.verts (fun x => if T x then B x / 2 else 0) := total_congr fun x _ => by
    by_cases q : T x
    · simp only [q,true_and,if_true]; exact total_ite_eq G.nodup (G.complete (g x)) _
    · simp only [q,false_and,if_false]; exact total_zero_of_all_zero fun _ _ => rfl
  rw [← left,sw]
  have e : 2 * sites G D = total G.verts (fun w => (if D w then 1 else 0) + (if D w then 1 else 0)) := by
    rw [total_add]
    have : sites G D = total G.verts (fun w => if D w then 1 else 0) := rfl
    omega
  rw [e]
  refine total_le_total fun w _ => ?_
  by_cases no : ∃ a, T a ∧ w = g a
  · obtain ⟨a,ta,ea⟩ := no
    have dw : D w := ea ▸ (hg a ta).1
    have da : Door1 G r B a w := ea ▸ (hg a ta).2
    have pa := (h a ta).1
    have a2 : ¬ 6 ≤ B a := fun k => co.door_big k da
    rw [if_pos dw]
    by_cases more : ∃ b, b ≠ a ∧ T b ∧ w = g b
    · obtain ⟨b,ne,tb,eb⟩ := more
      have db : Door1 G r B b w := eb ▸ (hg b tb).2
      have pb := (h b tb).1
      have a1 : ¬ 4 ≤ B a := fun k => co.door_pair ne.symm k pb da db
      have b1 : ¬ 4 ≤ B b := fun k => co.door_pair ne k pa db da
      refine Nat.le_trans (total_le_total (g:=fun x => (if x = a then 1 else 0) + (if x = b then 1 else 0)) fun x _ => ?_) ?_
      · by_cases k : T x ∧ w = g x
        · rw [if_pos k]
          by_cases xa : x = a
          · subst xa; simp only [if_true]; omega
          · by_cases xb : x = b
            · subst xb; simp only [if_true]; omega
            · exact (co.door_three ne.symm (Ne.symm xa) (Ne.symm xb) pa pb (h x k.1).1 da db (k.2 ▸ (hg x k.1).2)).elim
        · rw [if_neg k]; exact Nat.zero_le _
      · rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)]; omega
    · refine Nat.le_trans (total_le_total (g:=fun x => if x = a then 2 else 0) fun x _ => ?_)
        (Nat.le_of_eq (total_ite_eq G.nodup (G.complete a) 2))
      by_cases k : T x ∧ w = g x
      · have xa : x = a := Classical.byContradiction fun q => more ⟨x,q,k.1,k.2⟩
        subst xa; simp only [if_pos k,if_true]; omega
      · rw [if_neg k]; exact Nat.zero_le _
  · refine Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero fun x _ => if_neg fun k => no ⟨x,k⟩)) (Nat.zero_le _)

/-! ## Weights of the pairs -/
open Classical in
theorem pair_rest (x0 : V) (B : Board V) :
    pairSum G B = total G.verts (fun x => if 2 ≤ B x ∧ x ≠ x0 then B x / 2 else 0) + B x0 / 2 := by
  have : pairSum G B = total G.verts (fun v => B v / 2) := rfl
  rw [this,← total_ite_eq G.nodup (G.complete x0) (B x0 / 2),← total_add]
  refine total_congr fun v _ => ?_
  by_cases q : v = x0
  · subst q; simp
  · by_cases k : 2 ≤ B v
    · simp [q,k]
    · simp [q,k]; omega

theorem two_sum {f : V → Nat} {a b : V} (ne : a ≠ b) (z : ∀ v, v ≠ a → v ≠ b → f v = 0) : total G.verts f = f a + f b := by
  rw [← total_ite_eq G.nodup (G.complete a) (f a),← total_ite_eq G.nodup (G.complete b) (f b),← total_add]
  refine total_congr fun v _ => ?_
  by_cases q : v = a
  · subst q; simp only [if_true,if_neg ne]; omega
  · by_cases k : v = b
    · subst k; simp only [if_true,if_neg q]; omega
    · simp only [if_neg q,if_neg k,z v q k]

theorem one_sum {f : V → Nat} {a : V} (z : ∀ v, v ≠ a → f v = 0) : total G.verts f = f a := by
  rw [← total_ite_eq G.nodup (G.complete a) (f a)]
  refine total_congr fun v _ => ?_
  by_cases q : v = a
  · subst q; simp only [if_true]
  · rw [if_neg q,z v q]

/-! ## The centre is near the root -/
theorem SixLoss.far_one {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) {e x0 : V} (O : OneCentre G r B e x0) :
    Close G r e := by
  classical
  apply Classical.byContradiction; intro no
  have br := L.s.br
  have co := L.cost
  obtain ⟨w0,we,wr0,sv⟩ := O.other
  have px0 := sv.1
  have five : sites G (fun v => B v % 2 = 0) = 5 := (sites_evens (G:=G) B).trans L.five
  have k1 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by rw [br])
  have k2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0 ∧ v ≠ r) (a:=e) ⟨O.ee,O.er⟩
  have k3 := sites_drop (G:=G) (p:=fun v => (B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=w0) ⟨⟨sv.2.1,wr0⟩,we⟩
  have few := co.doors_weight (T:=fun x => 2 ≤ B x ∧ x ≠ x0) (D:=fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ w0) fun x h => by
    refine ⟨h.1,?_⟩
    have go : ∃ w, Door1 G r B x w := by
      rcases Within.cases d x with q | q | ⟨w,a,b⟩ | ⟨y,w,a,b,k⟩
      · have := h.1; rw [q,br] at this; omega
      · exact (co.off h.1 q).elim
      · exact ⟨w,b,.inl a⟩
      · by_cases o : B y % 2 = 1
        · exact ⟨w,k,.inr ⟨y,o,a,b⟩⟩
        · have q := O.only x y h.2 h.1 a (by omega)
          exact (no (.inr ⟨w,q ▸ b,k⟩)).elim
    obtain ⟨w,hw⟩ := go
    refine ⟨w,⟨⟨⟨co.door_even h.1 hw,adj_ne hw.1⟩,fun q => no (.inl (q ▸ hw.1))⟩,fun q => ?_⟩,hw⟩
    rw [q] at hw
    rcases sv.2.2 with k | k
    · exact co.off px0 (by rw [k]; exact hw.1)
    · exact co.door_direct h.2.symm px0 h.1 k hw.1 hw
  have sum := pair_rest (G:=G) x0 B
  have := L.six; have := O.pair
  have same : total G.verts (fun x => if 2 ≤ B x ∧ x ≠ x0 then B x / 2 else 0) ≤
      2 * sites G (fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ w0) := by
    refine Nat.le_trans (Nat.le_of_eq (total_congr fun x _ => ?_)) few
    by_cases k : 2 ≤ B x ∧ x ≠ x0 <;> simp [k]
  omega

/-! ## The classification -/
/-- An odd stack next to another pair needs a line, so `x0` has a pebble in the root layer. -/
theorem Solo.rich {p : Nat} {e x0 t s : V} (S : Solo G r A B p e x0) (T : Tied G r B e t) (Q : Tied G r B e s) (n : s ≠ t)
    (b5 : 5 ≤ B s) (os : (A s + B s / 2) % 2 = 1) : A x0 + B x0 / 2 = 2 := by
  apply Classical.byContradiction; intro low
  have := S.x2
  obtain ⟨m,H⟩ := S.lend T
  obtain ⟨h2,h3⟩ := H.rest s Q n
  obtain ⟨c,h⟩ := of_out (show 0 < outOf G m s by omega)
  have hs : 0 < m s e := h3 b5 c h ▸ h
  have z := dry H.src (t:=s) fun v q => by
    have vr := Tense.not_root H.f q
    have vt : ¬ Tied G r B e v := Tense.of_no H.no hs |> fun k T => k T q
    have b := H.f.bal v vr
    rw [debt_at,if_neg (fun k : v = t => vt (k ▸ T))] at b
    by_cases k : v = x0
    · rw [k] at b ⊢; omega
    · have := S.low v vr vt k; omega
  omega

open Classical in
/-- A six-pair loss with one centre is a `Solo`. -/
theorem SixLoss.solo {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) {e x0 : V} (O : OneCentre G r B e x0) :
    Solo G r A B (piRooted G c r 1) e x0 := by
  have br := L.s.br
  have near := L.far_one d O
  obtain ⟨px,px3⟩ := O.pair
  obtain ⟨w0,we,wr0,sv⟩ := O.other
  have tied : ∀ v, 2 ≤ B v → v ≠ x0 → Tied G r B e v := fun v h n =>
    ⟨by have := (O.near v n h).1; omega,(O.near v n h).1,(O.near v n h).2,fun q => by rw [q,br] at h; omega,L.off v h,
      fun w a ev => O.only v w n h a ev⟩
  have xt : ¬ Tied G r B e x0 := fun T => by
    rcases sv.2.2 with k | k
    · have := T.o; have := sv.2.1; rw [k] at *; omega
    · exact we (T.only w0 k sv.2.1)
  have nx : ∀ {v}, Tied G r B e v → v ≠ x0 := fun T k => xt (k ▸ T)
  have sum : total G.verts (fun x => if 2 ≤ B x ∧ x ≠ x0 then B x / 2 else 0) = 5 := by
    have := pair_rest (G:=G) x0 B; have := L.six; omega
  have small : ∀ v, v ≠ x0 → ¬ Tied G r B e v → B v ≤ 1 := fun v n T => by
    apply Classical.byContradiction; intro h; exact T (tied v (by omega) n)
  have de : A e + B e / 2 ≤ 1 := by
    have a1 := L.one e
    by_cases q : e = x0
    · apply Classical.byContradiction; intro big
      have near' := near
      obtain ⟨g,eg,gr⟩ := near'.resolve_left (q ▸ L.off x0 px)
      refine L.s.bad (eight_units (e:=e) (g:=g) br O.ee O.er eg gr (T:=Tied G r B e) (fun t h => ⟨h.b,h.o,h.xe⟩) (fun h => h.off gr) ?_)
      have : 5 ≤ supply G A B (Tied G r B e) (fun _ _ => 0) (fun _ _ => 0) := by
        rw [← sum]; unfold supply
        refine total_le_total fun v _ => ?_
        by_cases k : 2 ≤ B v ∧ v ≠ x0
        · rw [if_pos k,if_pos (tied v k.1 k.2)]; unfold spare; rw [into_blank,out_blank]; omega
        · rw [if_neg k]; exact Nat.zero_le _
      omega
    · have := small e q (fun h => G.irrefl e h.xe)
      omega
  exact {
    s := L.s, er := O.er, ee := O.ee, one := L.one
    low := fun v _ t n => by have := L.one v; have := small v n t; omega
    x2 := by have := L.one x0; omega
    x1 := by omega
    xt := xt, xr := fun q => by rw [q,br] at px; omega
    de := de }

open Classical in
/-- **One centre: one shape is left.** -/
theorem SixLoss.one_centre_left {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) {e x0 : V} (O : OneCentre G r B e x0)
    (far : ∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
      ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) :
    ∃ s t, s ≠ t ∧ Tied G r B e s ∧ Tied G r B e t ∧ (A s = 0 ∧ B s = 7) ∧ (A t = 1 ∧ B t = 5) ∧ A x0 = 1 ∧
      ∀ v, v ≠ s → v ≠ t → v ≠ x0 → B v ≤ 1 := by
  have br := L.s.br
  have near := L.far_one d O
  obtain ⟨px,px3⟩ := O.pair
  obtain ⟨w0,we,wr0,sv⟩ := O.other
  have tied : ∀ v, 2 ≤ B v → v ≠ x0 → Tied G r B e v := fun v h n =>
    ⟨by have := (O.near v n h).1; omega,(O.near v n h).1,(O.near v n h).2,fun q => by rw [q,br] at h; omega,L.off v h,
      fun w a ev => O.only v w n h a ev⟩
  have xt : ¬ Tied G r B e x0 := fun T => by
    rcases sv.2.2 with k | k
    · have := T.o; have := sv.2.1; rw [k] at *; omega
    · exact we (T.only w0 k sv.2.1)
  have nx : ∀ {v}, Tied G r B e v → v ≠ x0 := fun T k => xt (k ▸ T)
  have sum : total G.verts (fun x => if 2 ≤ B x ∧ x ≠ x0 then B x / 2 else 0) = 5 := by
    have := pair_rest (G:=G) x0 B; have := L.six; omega
  have small : ∀ v, v ≠ x0 → ¬ Tied G r B e v → B v ≤ 1 := fun v n T => by
    apply Classical.byContradiction; intro h; exact T (tied v (by omega) n)
  have S := L.solo d O
  have val : ∀ {v}, Tied G r B e v → 1 ≤ A v + B v / 2 := fun T => by have := T.b; omega
  obtain ⟨t0,pt0,nt0⟩ := L.spread x0
  have T0 := tied t0 pt0 nt0
  -- a single tied pair
  have lone : ∀ t, Tied G r B e t → ¬ ∀ v, Tied G r B e v → v = t := by
    intro t T only
    have h := one_sum (G:=G) (f:=fun x => if 2 ≤ B x ∧ x ≠ x0 then B x / 2 else 0) (a:=t) fun v n =>
      if_neg fun k => n (only v (tied v k.1 k.2))
    have b := T.b
    rw [sum] at h
    simp only [if_pos (⟨by omega,nx T⟩ : 2 ≤ B t ∧ t ≠ x0)] at h
    have sm : ∀ v, v ≠ t → v ≠ x0 → B v ≤ 1 := fun v n n' => small v n' fun k => n (only v k)
    have := L.one t
    exact S.alone T only sm px3 (far t x0 (nx T).symm T.o px px3 sm) (by omega)
  have other : ∀ t, Tied G r B e t → ∃ v, Tied G r B e v ∧ v ≠ t := fun t T => by
    apply Classical.byContradiction; intro no
    exact lone t T fun v k => Classical.byContradiction fun n => no ⟨v,k,n⟩
  by_cases ev : ∃ t, Tied G r B e t ∧ (A t + B t / 2) % 2 = 0
  · exfalso
    obtain ⟨t,T,et⟩ := ev
    by_cases ev' : ∃ s, Tied G r B e s ∧ s ≠ t ∧ (A s + B s / 2) % 2 = 0
    · obtain ⟨s,Q,n,es⟩ := ev'
      refine S.two_evens T Q n.symm et es fun v K a b => ?_
      apply Classical.byContradiction; intro big
      have := val K; have := val T; have := val Q
      exact triple_near L.s.up L.s.size L.s.bad L.s.ar br O.er O.ee near T Q K n.symm (Ne.symm a) (Ne.symm b)
        (by omega) (by omega) (by omega)
    · have only : ∀ v, Tied G r B e v → (A v + B v / 2) % 2 = 0 → v = t := fun v K h =>
        Classical.byContradiction fun n => ev' ⟨v,K,n,h⟩
      obtain ⟨b,K,n⟩ := other t T
      have odd : (A b + B b / 2) % 2 = 1 := by
        apply Classical.byContradiction; intro h; exact n (only b K (by omega))
      by_cases b5 : 5 ≤ B b
      · exact S.even_stack T et K n b5 odd
      · have := K.b; have := K.o; have := L.one b
        exact S.one_even T et K n (by omega) only
  · have odd : ∀ v, Tied G r B e v → (A v + B v / 2) % 2 = 1 := fun v K => by
      apply Classical.byContradiction; intro h; exact ev ⟨v,K,by omega⟩
    have flat : ∀ v, Tied G r B e v → ¬ 5 ≤ B v → A v + B v / 2 = 1 := fun v K h => by
      have := K.b; have := K.o; have := L.one v; have := odd v K; omega
    by_cases st : ∃ s, Tied G r B e s ∧ 5 ≤ B s
    · obtain ⟨s,Q,b5⟩ := st
      by_cases st' : ∃ t, Tied G r B e t ∧ t ≠ s ∧ 5 ≤ B t
      · obtain ⟨t,T,n,b5'⟩ := st'
        have only : ∀ v, v ≠ s → v ≠ t → ¬ Tied G r B e v := fun v a b K =>
          S.two_stacks K Q T (Ne.symm a) (Ne.symm b) n.symm b5 b5' (odd s Q) (odd t T)
        have h := two_sum (G:=G) (f:=fun x => if 2 ≤ B x ∧ x ≠ x0 then B x / 2 else 0) n.symm fun v a b =>
          if_neg fun k => only v a b (tied v k.1 k.2)
        rw [sum] at h
        simp only [if_pos (⟨by omega,nx Q⟩ : 2 ≤ B s ∧ s ≠ x0),if_pos (⟨by omega,nx T⟩ : 2 ≤ B t ∧ t ≠ x0)] at h
        have rich := S.rich T Q n.symm b5 (odd s Q)
        have o1 := odd s Q; have o2 := odd t T; have a1 := L.one s; have a2 := L.one t
        have q1 := Q.o; have q2 := T.o
        have sm : ∀ v, v ≠ s → v ≠ t → v ≠ x0 → B v ≤ 1 := fun v a b k => small v k (only v a b)
        by_cases k : B s / 2 = 3
        · exact ⟨s,t,n.symm,Q,T,by omega,by omega,by omega,sm⟩
        · exact ⟨t,s,n,T,Q,by omega,by omega,by omega,fun v a b k => sm v b a k⟩
      · exfalso
        obtain ⟨b,K,n⟩ := other s Q
        have := odd s Q
        exact S.one_stack Q this (fun v K' n' => flat v K' fun h => st' ⟨v,K',n',h⟩) K n (.inl (by omega))
    · exfalso
      have flat' : ∀ v, Tied G r B e v → A v + B v / 2 = 1 := fun v K => flat v K fun h => st ⟨v,K,h⟩
      obtain ⟨b,K,n⟩ := other t0 T0
      refine S.one_stack T0 (odd t0 T0) (fun v K' _ => flat' v K') K n (.inr ?_)
      apply Classical.byContradiction; intro no
      have h := two_sum (G:=G) (f:=fun x => if 2 ≤ B x ∧ x ≠ x0 then B x / 2 else 0) n fun v a b' =>
        if_neg fun k => no ⟨v,tied v k.1 k.2,b',a⟩
      rw [sum] at h
      have := flat' b K; have := flat' t0 T0; have := T0.b; have := K.b
      simp only [if_pos (⟨by omega,nx K⟩ : 2 ≤ B b ∧ b ≠ x0),if_pos (⟨by omega,nx T0⟩ : 2 ≤ B t0 ∧ t0 ≠ x0)] at h
      omega
end Seven
#print axioms Seven.SixLoss.far_one
#print axioms Seven.SixLoss.one_centre_left
