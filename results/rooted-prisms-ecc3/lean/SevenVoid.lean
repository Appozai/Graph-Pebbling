import SevenNear

/-! What a loss must look like: a board with one pebble left over every site still wins in G, but
    loses once the doubly empty sites are deleted. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

def IsNear (G : Graph V) (r : V) (A B : Board V) (v : V) : Prop := ∃ n, Near G r A B n v

/-- The donor form of the core. A near site keeps one donor pebble. Every site next to the root or
    to a near site is occupied. -/
theorem near_core {A B C : Board V} (rb : B r = 0) (rc : C r = 0)
    (hall : ∀ v u, v ≠ r → G.adj v u → (u = r ∨ IsNear G r A B u) → 1 ≤ A v ∨ 1 ≤ B v)
    (le : ∀ v, C v ≤ B v) (slack : ∀ v, IsNear G r A B v → C v + 1 ≤ B v)
    (deep : (∀ n x, Near G r A B n x → B x ≤ 1) ∨
      ∃ n x, Near G r A B n x ∧ 2 ≤ B x ∧ C x + 2 ≤ B x)
    (win : Solves G C r) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  classical
  obtain ⟨m,f,src⟩ := sourced_flow win
  apply Classical.byContradiction
  intro bad
  have hitr : 0 < into G m r := by have := f.hit; omega
  have nr : ∀ {a b}, 0 < m a b → a ≠ r := by
    intro a b h q; subst q; have := f.stop b; omega
  have notready : ∀ n x, Lane G r m B n x →
      A x = 0 ∧ B x + into G m x ≤ 2 * outOf G m x + 1 := by
    intro n x t
    have : ¬ (1 ≤ A x ∨ 2 * outOf G m x + 2 ≤ B x + into G m x) := by
      intro h
      refine bad (run_donor _ A B m rfl f.adj f.stop src ?_ (Or.inr ⟨n,x,t,h⟩))
      intro v hv
      obtain ⟨b,hb⟩ := of_out hv
      have := f.bal v (nr hb); have := le v
      omega
    omega
  have near : ∀ x, Trail m r x → IsNear G r A B x ∧ ∃ n, Lane G r m B n x := by
    intro x t
    induction t with
    | @last x h =>
      have a := (notready 0 x h).1
      have := hall x r (nr h) (f.adj _ _ h) (Or.inl rfl)
      exact ⟨⟨0,f.adj _ _ h,a,by omega⟩,0,h⟩
    | @step x y h t ih =>
      obtain ⟨⟨n,hn⟩,j,hj⟩ := ih
      have good : Good G m B y := by
        obtain ⟨b,hb⟩ := of_out hj.sends
        have := f.bal y (nr hb); have := slack y ⟨n,hn⟩
        unfold Good; omega
      have lane : Lane G r m B (j+1) x := ⟨y,h,good,hj⟩
      have a := (notready _ x lane).1
      have := hall x y (nr h) (f.adj _ _ h) (Or.inr ⟨n,hn⟩)
      exact ⟨⟨n+1,⟨y,f.adj _ _ h,hn⟩,a,by omega⟩,_,lane⟩
  let T : V → Prop := fun z => z = r ∨ Trail m r z
  let n : Arcs V := fun a b => if T b then m a b else 0
  have nm : ∀ a b, n a b ≤ m a b := by intro a b; simp only [n]; split <;> omega
  have trail : ∀ {a b}, 0 < n a b → Trail m r a ∧ 0 < m a b := by
    intro a b h
    by_cases tb : T b
    · simp only [n,if_pos tb] at h
      rcases tb with q | t
      · subst q; exact ⟨.last h,h⟩
      · exact ⟨.step h t,h⟩
    · simp [n,if_neg tb] at h
  have inn : ∀ b, T b → into G n b = into G m b := by
    intro b tb; unfold into; congr 1; funext u; simp only [n,if_pos tb]
  have outn : ∀ a, outOf G n a ≤ outOf G m a := fun a => total_le_total (fun b _ => nm a b)
  rcases deep with none | ⟨k,x,hx,two_x,cx⟩
  · obtain ⟨a,ha⟩ := of_into hitr
    obtain ⟨v,b,pos,zero⟩ := src n nm ⟨a,r,by simp only [n,if_pos (show T r from Or.inl rfl)]; exact ha⟩
    obtain ⟨t,hb⟩ := trail pos
    obtain ⟨j,hj⟩ := (near v t).1
    have := none j v hj
    have := slack v ⟨j,hj⟩
    have := f.bal v (nr hb); have := t.sends (G:=G)
    have := inn v (Or.inr t)
    omega
  have nx : ¬ T x := by
    rintro (q | t)
    · subst q; omega
    · obtain ⟨_,j,hj⟩ := near x t
      have := notready j x hj
      have xr : x ≠ r := fun q => by subst q; omega
      have := f.bal x xr; omega
  obtain ⟨E,q,w,tq,eq,off⟩ := walkTo T (Or.inl rfl) k x B hx nx two_x
    (fun j _ y hy _ => hy.occ.2)
  have more : ∀ z, T z → B z ≤ E z := by
    intro z tz
    by_cases zq : z = q
    · subst zq; omega
    · rw [off z tz zq]; exact Nat.le_refl _
  have lane : ∀ z, Trail m r z → ∃ j, Lane G r n E j z := by
    intro z t
    induction t with
    | last h => exact ⟨0,by show 0 < n _ r; simp only [n,if_pos (show T r from Or.inl rfl)]; exact h⟩
    | @step z y h t ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨j+1,y,by simp only [n,if_pos (show T y from Or.inr t)]; exact h,?_,hj⟩
      obtain ⟨b,hb⟩ := of_out (t.sends (G:=G))
      have := f.bal y (nr hb); have := slack y (near y t).1; have := inn y (Or.inr t)
      have := outn y; have := more y (Or.inr t)
      unfold Good; omega
  refine bad (lower w (run_donor _ A E n rfl (fun a b h => f.adj a b (trail h).2)
    (fun b => by have := nm r b; have := f.stop b; omega)
    (fun m' h => src m' (fun a b => Nat.le_trans (h a b) (nm a b))) ?_ ?_))
  · intro v hv
    obtain ⟨b,hb⟩ := of_out hv
    obtain ⟨t,hb⟩ := trail hb
    have := f.bal v (nr hb); have := le v; have := inn v (Or.inr t)
    have := more v (Or.inr t); have := outn v
    omega
  · rcases tq with q0 | t
    · subst q0
      left; rw [inn q (Or.inl rfl)]; omega
    · right
      obtain ⟨j,hj⟩ := lane q t
      refine ⟨j,q,hj,Or.inr ?_⟩
      obtain ⟨b,hb⟩ := of_out (t.sends (G:=G))
      have := f.bal q (nr hb); have := slack q (near q t).1; have := inn q (Or.inr t)
      have := outn q
      omega

/-- `G` with every edge at a site of `S` removed. -/
def off (G : Graph V) (S : V → Prop) : Graph V where
  verts := G.verts
  nodup := G.nodup
  complete := G.complete
  adj a b := G.adj a b ∧ ¬ S a ∧ ¬ S b
  irrefl v h := G.irrefl v h.1
  symm h := ⟨G.symm h.1,h.2.2,h.2.1⟩

theorem reach_sub {W : Type} {H K : Graph W} (sub : ∀ a b, H.adj a b → K.adj a b) {X Y : Board W}
    (h : Reach H X Y) : Reach K X Y := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih =>
    obtain ⟨u,v,a,rest⟩ := s
    exact .tail ih ⟨u,v,sub _ _ a,rest⟩

theorem prism_sub {S : V → Prop} {X : Board (V × Fin 2)}
    (h : Solves (Cart (off G S) K2Graph) X (r,0)) : Solves (Cart G K2Graph) X (r,0) := by
  obtain ⟨E,w,e⟩ := h
  refine ⟨E,reach_sub (fun a b h => ?_) w,e⟩
  rcases h with h | ⟨h,a⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,a.1⟩

theorem near_off {S : V → Prop} {A B : Board V} : ∀ {n : Nat} {v : V},
    Near (off G S) r A B n v → Near G r A B n v
  | 0, _, h => ⟨h.1.1,h.2⟩
  | _+1, _, ⟨⟨u,a,hu⟩,h⟩ => ⟨⟨u,a.1,near_off hu⟩,h⟩

/-- Sites empty in both layers. -/
def Void (r : V) (A B : Board V) (v : V) : Prop := v ≠ r ∧ A v = 0 ∧ B v = 0
instance (r : V) (A B : Board V) (v : V) : Decidable (Void r A B v) := by unfold Void; infer_instance

def voids (r : V) (A B : Board V) : Board V := fun v => if Void r A B v then 1 else 0

/-- The board that leaves one pebble over every occupied site. -/
def shade (r : V) (A B : Board V) : Board V := fun v => if v = r then 0 else A v + B v - 1

theorem mass_shade {A B : Board V} (ra : A r = 0) :
    mass G (shade r A B) + G.order + B r = mass G A + mass G B + mass G (voids r A B) + 1 := by
  have e : addBoard (addBoard (shade r A B) (ones r)) (single r (B r)) =
      addBoard (addBoard A B) (voids r A B) := by
    funext v; unfold addBoard ones single shade voids Void
    by_cases vr : v = r
    · subst vr; simp [ra]
    · by_cases z : A v = 0 ∧ B v = 0
      · simp [vr,z]
      · simp only [vr,if_false,ne_eq,not_false_eq_true,true_and,z]; omega
  have a := mass_add G (addBoard (shade r A B) (ones r)) (single r (B r))
  have b := mass_add G (shade r A B) (ones r)
  have c := mass_add G (addBoard A B) (voids r A B)
  have c' := mass_add G A B
  have d := mass_single G r (B r)
  have o := mass_ones (G:=G) (r:=r)
  rw [e,c,c',b,d] at a; omega

theorem mass_less {X : Board V} {x : V} (h : 1 ≤ X x) : mass G (less X x 1) + 1 = mass G X := by
  have e : addBoard (less X x 1) (single x 1) = X := by
    funext v; unfold addBoard less single; split
    · next q => subst q; omega
    · rfl
  have s := mass_add G (less X x 1) (single x 1)
  have t : mass G (single x 1) = 1 := mass_single G x 1
  rw [e,t] at s; exact s.symm

/-- The hub theorem. In a loss some board under `A+B-1`, short by at most one pebble, loses after
    the doubly empty sites are deleted. No price is involved. -/
theorem hub {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    ∃ C : Board V, leBoard C (shade r A B) ∧
      mass G A + mass G B + mass G (voids r A B) ≤ mass G C + G.order ∧
      ¬ Solves (off G (Void r A B)) C r := by
  have ra : A r = 0 := Classical.byContradiction (fun h => bad (done0 (by omega)))
  have r2 : B r ≤ 1 := Classical.byContradiction (fun h => bad (done1 (by omega)))
  have count := mass_shade (G:=G) (B:=B) ra
  have cr : shade r A B r = 0 := by simp [shade]
  have cv : ∀ v u, v ≠ r → (off G (Void r A B)).adj v u → shade r A B v + 1 = A v + B v := by
    intro v u vr a
    have : ¬ (A v = 0 ∧ B v = 0) := fun h => a.2.1 ⟨vr,h⟩
    simp only [shade,if_neg vr]; omega
  by_cases r1 : B r = 1
  · refine ⟨shade r A B,fun _ => Nat.le_refl _,by omega,fun win => bad (prism_sub (S:=Void r A B) ?_)⟩
    obtain ⟨m,f,src⟩ := sourced_flow win
    refine run _ A B m rfl f.adj f.stop src ?_ (Or.inl ⟨by omega,by have := f.hit; omega⟩)
    intro v hv
    obtain ⟨b,hb⟩ := of_out hv
    have vr : v ≠ r := fun q => by subst q; have := f.stop b; omega
    have := f.bal v vr; have := cv v b vr (f.adj _ _ hb)
    right; omega
  by_cases deep : ∃ n x, Near (off G (Void r A B)) r A B n x ∧ 2 ≤ B x
  · obtain ⟨n,x,hx,x2⟩ := deep
    have xr : x ≠ r := fun q => by subst q; omega
    have cx : shade r A B x + 1 = A x + B x := by simp only [shade,if_neg xr]; omega
    have a0 := hx.occ.1
    have s := mass_less (G:=G) (X:=shade r A B) (x:=x) (by omega)
    refine ⟨less (shade r A B) x 1,fun v => by unfold less; split <;> omega,by omega,
      fun win => bad (prism_sub (full_core ra (by omega) (by simp [less,cr]) ?_ ?_
        (Or.inr ⟨n,x,hx,x2,by simp only [less,if_true]; omega⟩) win))⟩
    · intro v u vr a; have := cv v u vr a; omega
    · intro v u vr a; have := cv v u vr a; unfold less; split <;> omega
  · refine ⟨shade r A B,fun _ => Nat.le_refl _,by omega,
      fun win => bad (prism_sub (full_core ra (by omega) cr ?_ ?_ (Or.inl ?_) win))⟩
    · intro v u vr a; have := cv v u vr a; omega
    · intro v u vr a; have := cv v u vr a; omega
    · intro n x hx
      exact Classical.byContradiction (fun h => deep ⟨n,x,hx,by omega⟩)

/-- At twice the price a loss needs a doubly empty site, and deleting those sites makes a board of
    at least `p` plus their number lose. -/
theorem hub_price {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (big : 2 * p ≤ mass G A + mass G B) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    (∃ v, Void r A B v) ∧ ∃ C : Board V, leBoard C (shade r A B) ∧
      p + mass G (voids r A B) ≤ mass G C ∧ ¬ Solves (off G (Void r A B)) C r := by
  obtain ⟨C,le,m,lose⟩ := hub bad
  have := order_le up
  refine ⟨?_,C,le,by omega,lose⟩
  apply Classical.byContradiction
  intro none
  refine bad (full up (fun v vr => ?_) big)
  have : ¬ Void r A B v := fun h => none ⟨v,h⟩
  unfold Void at this
  by_cases h : A v = 0 ∧ B v = 0
  · exact absurd ⟨vr,h⟩ this
  · omega

/-- A doubly empty site next to the root or to a near site. -/
def NearVoid (G : Graph V) (r : V) (A B : Board V) (v : V) : Prop :=
  Void r A B v ∧ ∃ u, G.adj v u ∧ (u = r ∨ IsNear G r A B u)

open Classical in
noncomputable def nears (G : Graph V) (r : V) (A B : Board V) : Board V :=
  fun v => if v ≠ r ∧ IsNear G r A B v then 1 else 0

/-- Only near doubly empty sites matter. In a loss the donor, less one pebble on each near site and
    at most one more, loses once the near doubly empty sites are deleted. -/
theorem hub_near {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    ∃ C : Board V, leBoard (addBoard C (nears G r A B)) B ∧
      mass G B ≤ mass G C + mass G (nears G r A B) + 1 ∧
      ¬ Solves (off G (NearVoid G r A B)) C r := by
  classical
  have r2 : B r ≤ 1 := Classical.byContradiction (fun h => bad (done1 (by omega)))
  obtain ⟨N,hN⟩ : ∃ N, N = nears G r A B := ⟨_,rfl⟩
  rw [← hN]
  obtain ⟨C,hC⟩ : ∃ C : Board V, C = fun v => if v = r then 0 else B v - N v := ⟨_,rfl⟩
  have cr : C r = 0 := by simp [hC]
  have nv : ∀ v, N v ≤ B v := by
    intro v; simp only [hN,nears]; split
    · next h => obtain ⟨n,hn⟩ := h.2; exact hn.occ.2
    · omega
  have nr : N r = 0 := by simp [hN,nears]
  have cv : ∀ v, v ≠ r → C v + N v = B v := by
    intro v vr; have := nv v; simp only [hC,if_neg vr]; omega
  have count : mass G C + mass G N + B r = mass G B := by
    have e : addBoard (addBoard C N) (single r (B r)) = B := by
      funext v; unfold addBoard single
      by_cases vr : v = r
      · subst vr; simp only [if_true]; omega
      · have := cv v vr; simp only [if_neg vr]; omega
    have a := mass_add G (addBoard C N) (single r (B r))
    have b := mass_add G C N
    have d := mass_single G r (B r)
    rw [e,b,d] at a; exact a.symm
  have le : ∀ v, C v ≤ B v := by
    intro v; by_cases vr : v = r
    · subst vr; omega
    · have := cv v vr; omega
  have sum : leBoard (addBoard C N) B := by
    intro v; unfold addBoard; by_cases vr : v = r
    · subst vr; omega
    · have := cv v vr; omega
  obtain ⟨S,hS⟩ : ∃ S, S = NearVoid G r A B := ⟨_,rfl⟩
  rw [← hS]
  by_cases r1 : B r = 1
  · refine ⟨C,sum,by omega,
      fun win => bad (prism_sub (S:=S) ?_)⟩
    obtain ⟨m,f,src⟩ := sourced_flow win
    refine run_donor _ A B m rfl f.adj f.stop src ?_ (Or.inl ⟨by omega,by have := f.hit; omega⟩)
    intro v hv
    obtain ⟨b,hb⟩ := of_out hv
    have vr : v ≠ r := fun q => by subst q; have := f.stop b; omega
    have := f.bal v vr; have := le v
    omega
  have hall : ∀ v u, v ≠ r → (off G S).adj v u → (u = r ∨ IsNear (off G S) r A B u) →
      1 ≤ A v ∨ 1 ≤ B v := by
    intro v u vr a hu
    apply Classical.byContradiction
    intro h
    refine a.2.1 ?_
    rw [hS]
    refine ⟨⟨vr,by omega,by omega⟩,u,a.1,?_⟩
    rcases hu with q | ⟨n,hn⟩
    · exact Or.inl q
    · exact Or.inr ⟨n,near_off hn⟩
  have slack : ∀ v, IsNear (off G S) r A B v → C v + 1 ≤ B v := by
    rintro v ⟨n,hn⟩
    have vr : v ≠ r := fun q => by subst q; have := hn.occ.2; omega
    have one : N v = 1 := by simp only [hN,nears]; rw [if_pos ⟨vr,n,near_off hn⟩]
    have := cv v vr; omega
  by_cases deep : ∃ n x, Near (off G S) r A B n x ∧ 2 ≤ B x
  · obtain ⟨n,x,hx,x2⟩ := deep
    have sx := slack x ⟨n,hx⟩
    have xr : x ≠ r := fun q => by subst q; omega
    have one : N x = 1 := by simp only [hN,nears]; rw [if_pos ⟨xr,n,near_off hx⟩]
    have cx := cv x xr
    have s := mass_less (G:=G) (X:=C) (x:=x) (by omega)
    refine ⟨less C x 1,fun v => ?_,by omega,
      fun win => bad (prism_sub (S:=S) (near_core (by omega) (by simp [less,cr]) hall ?_ ?_
        (Or.inr ⟨n,x,hx,x2,by simp only [less,if_true]; omega⟩) win))⟩
    · have := sum v; unfold addBoard at this ⊢; unfold less; split <;> omega
    · intro v; have := le v; unfold less; split <;> omega
    · intro v h; have := slack v h; unfold less; split <;> omega
  · refine ⟨C,sum,by omega,
      fun win => bad (prism_sub (S:=S) (near_core (by omega) cr hall le slack (Or.inl ?_) win))⟩
    intro n x hx
    exact Classical.byContradiction (fun h => deep ⟨n,x,hx,by omega⟩)

/-- Sites empty in the root layer. -/
def zeros (r : V) (A : Board V) : Board V := fun v => if v ≠ r ∧ A v = 0 then 1 else 0

/-- At twice the price with single receiver pebbles, a loss has a doubly empty site next to the
    root or a near site, and the donor loses at mass `p` plus the number of other receiver zeros
    once those sites are deleted. -/
theorem hub_near_price {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (one : ∀ v, A v ≤ 1) (big : 2 * p ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    (∃ v, NearVoid G r A B v) ∧ ∃ C : Board V, leBoard (addBoard C (nears G r A B)) B ∧
      p + mass G (zeros r A) ≤ mass G C + mass G (nears G r A B) ∧
      ¬ Solves (off G (NearVoid G r A B)) C r := by
  obtain ⟨C,le,m,lose⟩ := hub_near bad
  have ra : A r = 0 := Classical.byContradiction (fun h => bad (done0 (by omega)))
  have np := order_le up
  have e : addBoard A (zeros r A) = ones r := by
    funext v; have := one v; unfold addBoard zeros ones
    by_cases vr : v = r
    · subst vr; simp [ra]
    · by_cases a0 : A v = 0
      · simp [vr,a0]
      · simp [vr,a0]; omega
  have a := mass_add G A (zeros r A)
  have o := mass_ones (G:=G) (r:=r)
  rw [e] at a
  have bound : p + mass G (zeros r A) ≤ mass G C + mass G (nears G r A B) := by omega
  refine ⟨?_,C,le,bound,lose⟩
  apply Classical.byContradiction
  intro none
  have less : mass G (nears G r A B) ≤ mass G (zeros r A) := by
    refine mass_mono G (fun v => ?_)
    unfold nears zeros
    by_cases h : v ≠ r ∧ IsNear G r A B v
    · obtain ⟨n,hn⟩ := h.2
      rw [if_pos h,if_pos ⟨h.1,hn.occ.1⟩]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _
  obtain ⟨E,w,x⟩ := up C (by omega)
  exact lose ⟨E,reach_sub (K:=off G (NearVoid G r A B)) (fun a b h => ⟨h,fun q => none ⟨a,q⟩,fun q => none ⟨b,q⟩⟩) w,x⟩

/-- Everything a counterexample to the target assertion must still satisfy. -/
structure Hollow (G : Graph V) (c : Connected G) (r : V) (C : Board (V × Fin 2)) : Prop where
  sharp : Sharp G c r C
  void : ∃ v, Void r (fibre C 0) (fibre C 1) v
  lost : ∃ D : Board V, leBoard D (shade r (fibre C 0) (fibre C 1)) ∧
    piRooted G c r 1 + mass G (voids r (fibre C 0) (fibre C 1)) ≤ mass G D ∧
    ¬ Solves (off G (Void r (fibre C 0) (fibre C 1))) D r

theorem mass_layers (C : Board (V × Fin 2)) :
    mass (Cart G K2Graph) C = mass G (fibre C 0) + mass G (fibre C 1) := by
  rw [mass_cart_eq_sum_fibres]
  show total [(0 : Fin 2),1] _ = _
  simp only [total_cons,total_nil]; omega

/-- Exact reduction of the target assertion to boards with a doubly empty site. -/
theorem hollow : Goal ↔
    ∀ (X : Type) [DecidableEq X] (H : Graph X) (g : Connected H) (x : X),
      Within H x → IsKConnected H 2 → ∀ B : Board (X × Fin 2),
      Hollow H g x B → Solves (Cart H K2Graph) B (x,0) := by
  constructor
  · intro h X inst H g x d k B t
    exact Seven.sharp.mp h X H g x d k B t.sharp
  intro h
  apply Seven.sharp.mpr
  intro X inst H g x d k B t
  apply Classical.byContradiction
  intro bad
  have two_eq := layers B
  have bad' := bad
  rw [← two_eq] at bad'
  have big : 2 * piRooted H g x 1 ≤ mass H (fibre B 0) + mass H (fibre B 1) := by
    have := t.base.size; rw [mass_layers] at this; omega
  obtain ⟨v,l⟩ := hub_price (piRooted_spec H g x 1).1 big bad'
  exact bad (h X H g x d k B ⟨t,v,l⟩)
end Seven
