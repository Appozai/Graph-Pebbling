import SevenStart

/-! General moves-level lemmas for the eccentricity-three prism problem. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `X` with `k` pebbles removed at `x`. -/
def less (X : Board V) (x : V) (k : Nat) : Board V := fun v => if v = x then X v - k else X v

/-- Head form of a solution. -/
theorem play {P : Board V → Prop}
    (done : ∀ X, 1 ≤ X r → P X)
    (move : ∀ X Y, Step G X Y → Solves G Y r → P Y → P X)
    {X : Board V} (h : Solves G X r) : P X := by
  obtain ⟨E,w,e⟩ := h
  have all : ∀ A B, Reach G A B → (Solves G B r → P B) → (Solves G B r) → P A := by
    intro A B w
    induction w with
    | refl => exact fun f s => f s
    | @tail B C w s ih =>
      intro f c
      have b : Solves G B r := by
        obtain ⟨E,u,e⟩ := c
        exact ⟨E,reach_head s u,e⟩
      exact ih (fun _ => move B C s c (f c)) b
  exact all X E w (fun _ => done E e) ⟨E,.refl _,e⟩

theorem Solves.of_step {X Y : Board V} (s : Step G X Y) (h : Solves G Y r) : Solves G X r := by
  obtain ⟨E,u,e⟩ := h
  exact ⟨E,reach_head s u,e⟩

/-- A pile with at least two pebbles can lose one, or its first move can be made at once. -/
theorem greedy {X : Board V} {x : V} (two : 2 ≤ X x) (h : Solves G X r) :
    Solves G (less X x 1) r ∨
      ∃ v, G.adj x v ∧ Solves G (addBoard (less X x 2) (single v 1)) r := by
  revert two
  refine play (G:=G) (r:=r)
    (P := fun X => 2 ≤ X x → Solves G (less X x 1) r ∨
      ∃ v, G.adj x v ∧ Solves G (addBoard (less X x 2) (single v 1)) r) ?_ ?_ h
  · intro X e two
    left
    refine ⟨_,.refl _,?_⟩
    unfold less; split
    · next q => subst q; omega
    · exact e
  intro X Y s c ih two
  obtain ⟨u,w,a,g,hu,hw,o⟩ := s
  have ne : u ≠ w := fun q => G.irrefl u (q ▸ a)
  by_cases q : u = x
  · subst q
    right
    refine ⟨w,a,?_⟩
    have eq : addBoard (less X u 2) (single w 1) = Y := by
      funext v
      unfold addBoard less single
      by_cases vu : v = u
      · subst vu; simp [ne]; omega
      by_cases vw : v = w
      · subst vw; simp [vu,hw]
      simp [vu,vw,o v vu vw]
    rwa [eq]
  have big : 2 ≤ Y x := by
    by_cases xw : x = w
    · subst xw; omega
    rw [o x (Ne.symm q) xw]; exact two
  rcases ih big with l | ⟨v,av,l⟩
  · left
    refine Solves.of_step ⟨u,w,a,?_,?_,?_,?_⟩ l
    · simp [less,q]; exact g
    · simp [less,q]; exact hu
    · unfold less; split
      · next wx => subst wx; omega
      · exact hw
    · intro v vu vw
      unfold less; split
      · next vx => subst vx; rw [o v vu vw]
      · exact o v vu vw
  · right
    refine ⟨v,av,Solves.of_step ⟨u,w,a,?_,?_,?_,?_⟩ l⟩
    · simp [addBoard,less,q]; omega
    · simp [addBoard,less,q]; omega
    · unfold addBoard less; split
      · next wx => subst wx; omega
      · omega
    · intro z zu zw
      unfold addBoard less; split
      · next zx => subst zx; rw [o z zu zw]
      · rw [o z zu zw]

/-- The two-layer board with receiver `A` and donor `B`. -/
def two (A B : Board V) : Board (V × Fin 2) := fun q => if q.2 = 0 then A q.1 else B q.1

@[simp] theorem two_zero (A B : Board V) : fibre (two A B) 0 = A := rfl
@[simp] theorem two_one (A B : Board V) : fibre (two A B) 1 = B := by
  funext v; simp [fibre,two]

/-- A step in the root layer. -/
theorem two_step {A A' B : Board V} (s : Step G A A') :
    Step (Cart G K2Graph) (two A B) (two A' B) := by
  obtain ⟨u,w,a,g,hu,hw,o⟩ := s
  refine ⟨(u,0),(w,0),Or.inr ⟨rfl,a⟩,g,hu,hw,?_⟩
  rintro ⟨v,i⟩ nu nw
  by_cases i0 : i = 0
  · subst i0
    simp only [two,ite_true]
    exact o v (fun q => nu (by rw [q])) (fun q => nw (by rw [q]))
  · simp [two,i0]

/-- Sites whose single root-layer pebble, with the donor `B`, already wins. -/
def Ready (G : Graph V) (r : V) (B : Board V) (v : V) : Prop :=
  Solves (Cart G K2Graph) (two (single v 1) B) (r,0)

/-- Extra pebbles on distinct ready sites are free: at the first use of one,
    the root layer already has its own pebble there and `B` is untouched. -/
theorem first_use {A B Q : Board V} (small : ∀ v, Q v ≤ 1) (root : Q r = 0)
    (ready : ∀ v, 1 ≤ Q v → Ready G r B v) (h : Solves G (addBoard A Q) r) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have all : ∀ X, Solves G X r → ∀ A, X = addBoard A Q →
      Solves (Cart G K2Graph) (two A B) (r,0) := by
    intro X s
    refine play (G:=G) (r:=r) (P := fun X => ∀ A, X = addBoard A Q →
      Solves (Cart G K2Graph) (two A B) (r,0)) ?_ ?_ s
    · intro X e A q
      refine ⟨_,.refl _,?_⟩
      have : X r = A r + Q r := by rw [q]; rfl
      change 1 ≤ A r
      omega
    intro X Y st _ ih A q
    obtain ⟨u,w,a,g,hu,hw,o⟩ := st
    have ne : u ≠ w := fun q => G.irrefl u (q ▸ a)
    have val : ∀ v, X v = A v + Q v := fun v => by rw [q]; rfl
    have xu := val u
    by_cases real : 2 ≤ A u
    · let A' : Board V := fun v => if v = u then A u - 2 else if v = w then A w + 1 else A v
      have st' : Step G A A' := by
        refine ⟨u,w,a,real,by simp [A']; omega,by simp [A',Ne.symm ne],?_⟩
        intro v vu vw; simp [A',vu,vw]
      apply Solves.of_step (two_step st')
      apply ih A'
      funext v
      have xv := val v
      by_cases vu : v = u
      · subst vu; simp [addBoard,A']; omega
      by_cases vw : v = w
      · subst vw; simp [addBoard,A',vu]; omega
      simp [addBoard,A',vu,vw,o v vu vw,xv]
    have qu := small u
    have one : 1 ≤ A u := by omega
    apply solves_mono _ _ (ready u (by omega))
    rintro ⟨v,i⟩
    by_cases i0 : i = 0
    · subst i0
      simp only [two,ite_true,single]
      split
      · next e => subst e; exact one
      · exact Nat.zero_le _
    · simp [two,i0]
  exact all _ h A rfl


theorem two_mono {A A' B B' : Board V} (a : leBoard A A') (b : leBoard B B') :
    leBoard (two A B) (two A' B') := by
  rintro ⟨v,i⟩
  simp only [two]; split
  · exact a v
  · exact b v

theorem two_add (A A' B B' : Board V) :
    addBoard (two A B) (two A' B') = two (addBoard A A') (addBoard B B') := by
  funext ⟨v,i⟩
  simp only [two,addBoard]; split <;> rfl

/-- A pair walks onto an occupied donor site and crosses there. -/
theorem walk {A E : Board V} {u w : V} (a : G.adj u w) (two_u : 2 ≤ E u) (one : 1 ≤ E w) :
    Reach (Cart G K2Graph) (two A E)
      (two (addBoard A (single w 1)) (fun v => if v = u then E u - 2 else if v = w then E w - 1 else E v)) := by
  have ne : u ≠ w := fun q => G.irrefl u (q ▸ a)
  let M : Board V := fun v => if v = u then E u - 2 else if v = w then E w + 1 else E v
  have s1 : Step (Cart G K2Graph) (two A E) (two A M) := by
    refine ⟨(u,1),(w,1),Or.inr ⟨rfl,a⟩,by simpa [two] using two_u,?_,?_,?_⟩
    · simp [two,M]; omega
    · simp [two,M,Ne.symm ne]
    · rintro ⟨v,i⟩ nu nw
      by_cases i0 : i = 0
      · simp [two,i0]
      have i1 : i = 1 := by omega
      subst i1
      have vu : v ≠ u := fun q => nu (by rw [q])
      have vw : v ≠ w := fun q => nw (by rw [q])
      simp [two,M,vu,vw]
  refine .tail (reach_step s1) ⟨(w,1),(w,0),Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩,?_,?_,?_,?_⟩
  · simp [two,M,Ne.symm ne]; omega
  · simp [two,M,Ne.symm ne]; omega
  · simp [two,addBoard,single]
  · rintro ⟨v,i⟩ nu nw
    by_cases i0 : i = 0
    · subst i0
      have vw : v ≠ w := fun q => nw (by rw [q])
      simp [two,addBoard,single,vw]
    have i1 : i = 1 := by omega
    subst i1
    have vw : v ≠ w := fun q => nu (by rw [q])
    simp [two,M,vw]

/-- Pair sites `Q` whose neighbours are all occupied, with no neighbour shared. -/
structure Savers (G : Graph V) (Q E : Board V) : Prop where
  small : ∀ x, Q x ≤ 1
  pair : ∀ x, 1 ≤ Q x → 2 ≤ E x
  near : ∀ x w, 1 ≤ Q x → G.adj x w → 1 + 2 * Q w ≤ E w
  apart : ∀ x y w, 1 ≤ Q x → 1 ≤ Q y → G.adj x w → G.adj y w → x = y

theorem Savers.next {Q E : Board V} (s : Savers G Q E) {u w : V} (q : 1 ≤ Q u) (a : G.adj u w) :
    Savers G (less Q u 1) (fun v => if v = u then E u - 2 else if v = w then E w - 1 else E v) := by
  have ne : u ≠ w := fun q => G.irrefl u (q ▸ a)
  have pos : ∀ x, 1 ≤ less Q u 1 x → x ≠ u ∧ 1 ≤ Q x := by
    intro x h
    have := s.small u
    unfold less at h
    split at h
    · next e => subst e; omega
    · next e => exact ⟨e,h⟩
  have qu := s.small u
  refine ⟨?_,?_,?_,?_⟩
  · intro x; have := s.small x; unfold less; split <;> omega
  · intro x h
    obtain ⟨xu,hx⟩ := pos x h
    simp only [xu,ite_false]
    split
    · next e => subst e; have := s.near u x q a; omega
    · exact s.pair x hx
  · intro x y h b
    obtain ⟨xu,hx⟩ := pos x h
    have n := s.near x y hx b
    by_cases yu : y = u
    · subst yu; simp [less]; omega
    by_cases yw : y = w
    · subst yw; exact (xu (s.apart x u y hx q b a)).elim
    simpa [less,yu,yw] using n
  · intro x y v h k b c
    exact s.apart x y v (pos x h).2 (pos y k).2 b c

/-- Savings combine. Each site of `Q` keeps one pair back and counts twice. Each site of `R`
    is ready with the separate donor stock `T`. If the enlarged one-layer board solves,
    the actual two-layer board solves. No price, distance or connectivity is used. -/
theorem mixed {A Q R E T : Board V} (s : Savers G Q E)
    (small : ∀ v, R v ≤ 1) (root : R r = 0) (ready : ∀ v, 1 ≤ R v → Ready G r T v)
    (h : Solves G (fun v => A v + 2 * Q v + R v) r) :
    Solves (Cart G K2Graph) (two A (addBoard E T)) (r,0) := by
  have all : ∀ X, Solves G X r → ∀ A Q E, Savers G Q E → X = (fun v => A v + 2 * Q v + R v) →
      Solves (Cart G K2Graph) (two A (addBoard E T)) (r,0) := by
    intro X sol
    refine play (G:=G) (r:=r) (P := fun X => ∀ A Q E, Savers G Q E →
      X = (fun v => A v + 2 * Q v + R v) →
      Solves (Cart G K2Graph) (two A (addBoard E T)) (r,0)) ?_ ?_ sol
    · intro X e A Q E s q
      have x : X r = A r + 2 * Q r + R r := by rw [q]
      by_cases ar : 1 ≤ A r
      · exact ⟨_,.refl _,ar⟩
      have qr : 1 ≤ Q r := by omega
      have er := s.pair r qr
      apply cross
      refine ⟨_,.refl _,?_⟩
      rw [two_one]; unfold addBoard; omega
    intro X Y st _ ih A Q E s q
    obtain ⟨u,w,a,g,hu,hw,o⟩ := st
    have ne : u ≠ w := fun q => G.irrefl u (q ▸ a)
    have val : ∀ v, X v = A v + 2 * Q v + R v := fun v => by rw [q]
    have xu := val u
    have xw := val w
    by_cases real : 2 ≤ A u
    · let A' : Board V := fun v => if v = u then A u - 2 else if v = w then A w + 1 else A v
      have st' : Step G A A' := by
        refine ⟨u,w,a,real,by simp [A']; omega,by simp [A',Ne.symm ne],?_⟩
        intro v vu vw; simp [A',vu,vw]
      apply Solves.of_step (two_step st')
      apply ih A' Q E s
      funext v
      have xv := val v
      by_cases vu : v = u
      · subst vu; simp [A']; omega
      by_cases vw : v = w
      · subst vw; simp [A',vu]; omega
      simp [A',vu,vw,o v vu vw,xv]
    by_cases save : 1 ≤ Q u
    · have pu := s.pair u save
      have ow := s.near u w save a
      have m := walk (G:=G) (A:=A) (E:=addBoard E T) a
        (by unfold addBoard; omega) (by unfold addBoard; omega)
      have res := ih (addBoard A (single w 1)) (less Q u 1) _ (s.next save a) (by
        funext v
        have xv := val v
        have qu := s.small u
        by_cases vu : v = u
        · subst vu; simp [addBoard,single,less,ne]; omega
        by_cases vw : v = w
        · subst vw; simp [addBoard,single,less,vu]; omega
        simp [addBoard,single,less,vu,vw,o v vu vw,xv])
      obtain ⟨Z,z,hz⟩ := res
      refine ⟨Z,reach_trans m ?_,hz⟩
      have eq : (fun v => if v = u then addBoard E T u - 2 else
          if v = w then addBoard E T w - 1 else addBoard E T v) =
          addBoard (fun v => if v = u then E u - 2 else if v = w then E w - 1 else E v) T := by
        funext v
        by_cases vu : v = u
        · subst vu; simp [addBoard]; omega
        by_cases vw : v = w
        · subst vw; simp [addBoard,vu]; omega
        simp [addBoard,vu,vw]
      rwa [eq]
    have ru := small u
    have one : 1 ≤ A u := by omega
    refine solves_mono _ (two_mono ?_ ?_) (ready u (by omega))
    · intro v; unfold single; split
      · next e => subst e; exact one
      · exact Nat.zero_le _
    · intro v; unfold addBoard; omega
  exact all _ h A Q E s rfl

/-- Crossing chosen donor pairs before anything else. -/
theorem keep {A E K : Board V}
    (h : Solves (Cart G K2Graph) (two (addBoard A K) E) (r,0)) :
    Solves (Cart G K2Graph) (two A (fun v => E v + 2 * K v)) (r,0) := by
  obtain ⟨X,w,l,_⟩ := reach_sweep_fibre G K2Graph
    (show K2Graph.adj 1 0 from (show (1 : Fin 2) ≠ 0 by decide)) (two A (fun v => 2 * K v))
  have w' := reach_add_right (Cart G K2Graph) (two (fun _ => 0) E) w
  have eq : addBoard (two A (fun v => 2 * K v)) (two (fun _ => 0) E) =
      two A (fun v => E v + 2 * K v) := by
    rw [two_add]; congr 1; funext v; simp only [addBoard]; omega
  rw [eq] at w'
  have le : leBoard (two (addBoard A K) E) (addBoard X (two (fun _ => 0) E)) := by
    rintro ⟨v,i⟩
    by_cases i0 : i = 0
    · subst i0
      have q := l v
      simp [addBoard,halfFloor,fibre,two] at q
      simp [two,addBoard]; exact q
    · simp [two,addBoard,i0]
  obtain ⟨Z,z,e⟩ := solves_mono _ le h
  exact ⟨Z,reach_trans w' z,e⟩

theorem plus {W : Type} {H : Graph W} {X Y : Board W} {t : W} {a b : Nat}
    (h : Delivers H X t a) (k : Delivers H Y t b) : Delivers H (addBoard X Y) t (a+b) := by
  obtain ⟨E,u,e⟩ := h
  obtain ⟨F,w,f⟩ := k
  exact ⟨addBoard E F,reach_add H u w,Nat.add_le_add e f⟩

theorem push_pair {W : Type} [DecidableEq W] {H : Graph W} {u t : W} (a : H.adj u t) :
    Delivers H (single u 2) t 1 :=
  ⟨_,reach_edge_push H a 1,by simp [single]⟩

theorem self {W : Type} [DecidableEq W] {H : Graph W} {t : W} (k : Nat) :
    Delivers H (single t k) t k := ⟨_,.refl _,by simp [single]⟩

/-- Donor stock of a star: one pair on each of three neighbours. -/
def stock (a b c : V) : Board V := fun v => 2 * (single a 1 v + single b 1 v + single c 1 v)

/-- The centre is ready. -/
theorem star_centre {m a b c : V} (mr : G.adj m r) (am : G.adj a m) (bm : G.adj b m) :
    Ready G r (stock a b c) m := by
  have h0 : Delivers (Cart G K2Graph) (single (a,1) 2) (m,1) 1 := push_pair (Or.inr ⟨rfl,am⟩)
  have h1 : Delivers (Cart G K2Graph) (single (b,1) 2) (m,1) 1 := push_pair (Or.inr ⟨rfl,bm⟩)
  have h2 := SolePile.step_from_two (G:=Cart G K2Graph) (u:=(m,1)) (r:=(m,0))
    (Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩) (plus h0 h1)
  have h3 := plus (self (H:=Cart G K2Graph) (t:=(m,0)) 1) h2
  have h4 := SolePile.step_from_two (G:=Cart G K2Graph) (u:=(m,0)) (r:=(r,0)) (Or.inr ⟨rfl,mr⟩) h3
  refine solves_mono _ ?_ h4
  rintro ⟨v,i⟩
  by_cases i0 : i = 0
  · subst i0; simp [two,addBoard,single]
  have i1 : i = 1 := by omega
  subst i1
  simp only [two,addBoard,single,stock,Prod.mk.injEq]
  simp; split <;> split <;> split <;> omega

/-- Each leaf is ready. -/
theorem star_leaf {m a b c : V} (mr : G.adj m r) (am : G.adj a m) (bm : G.adj b m)
    (cm : G.adj c m) : Ready G r (stock a b c) a := by
  have h0 : Delivers (Cart G K2Graph) (single (a,1) 2) (a,0) 1 :=
    push_pair (Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩)
  have h1 := SolePile.step_from_two (G:=Cart G K2Graph) (u:=(a,0)) (r:=(m,0)) (Or.inr ⟨rfl,am⟩)
    (plus (self (H:=Cart G K2Graph) (t:=(a,0)) 1) h0)
  have k0 : Delivers (Cart G K2Graph) (single (b,1) 2) (m,1) 1 := push_pair (Or.inr ⟨rfl,bm⟩)
  have k1 : Delivers (Cart G K2Graph) (single (c,1) 2) (m,1) 1 := push_pair (Or.inr ⟨rfl,cm⟩)
  have k2 := SolePile.step_from_two (G:=Cart G K2Graph) (u:=(m,1)) (r:=(m,0))
    (Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩) (plus k0 k1)
  have h4 := SolePile.step_from_two (G:=Cart G K2Graph) (u:=(m,0)) (r:=(r,0)) (Or.inr ⟨rfl,mr⟩)
    (plus h1 k2)
  refine solves_mono _ ?_ h4
  rintro ⟨v,i⟩
  by_cases i0 : i = 0
  · subst i0; simp [two,addBoard,single]
  have i1 : i = 1 := by omega
  subst i1
  simp only [two,addBoard,single,stock,Prod.mk.injEq]
  simp; split <;> split <;> split <;> omega

theorem stock_rot (a b c : V) : stock a b c = stock b c a := by
  funext v; unfold stock; omega

/-- One star centre and any savers count together. `K` is the rest of the donor's pairs. -/
theorem star_save {A K Q E : Board V} {m a b c : V} (s : Savers G Q E)
    (mr : G.adj m r) (am : G.adj a m) (bm : G.adj b m) (cm : G.adj c m)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (ar : a ≠ r) (br : b ≠ r) (cr : c ≠ r)
    (h : Solves G (fun v => A v + K v + 2 * Q v +
      (single a 1 v + single b 1 v + single c 1 v + single m 1 v)) r) :
    Solves (Cart G K2Graph) (two A (fun v => E v + stock a b c v + 2 * K v)) (r,0) := by
  have irr : ∀ {u v : V}, G.adj u v → u ≠ v := fun h q => G.irrefl _ (q ▸ h)
  have na := irr am; have nb := irr bm; have nc := irr cm; have nm := irr mr
  apply keep (E := addBoard E (stock a b c))
  apply mixed (R := fun v => single a 1 v + single b 1 v + single c 1 v + single m 1 v) s
  · intro v
    by_cases q : v = m
    · subst q; simp [single,Ne.symm na,Ne.symm nb,Ne.symm nc]
    by_cases q1 : v = a
    · subst q1; simp [single,q,ab,Ne.symm ca]
    by_cases q2 : v = b
    · subst q2; simp [single,q,q1,bc]
    by_cases q3 : v = c
    · subst q3; simp [single,q,q1,q2]
    simp [single,q,q1,q2,q3]
  · simp [single,Ne.symm ar,Ne.symm br,Ne.symm cr,Ne.symm nm]
  · intro v hv
    by_cases q : v = m
    · subst q; exact star_centre mr am bm
    by_cases q1 : v = a
    · subst q1; exact star_leaf mr am bm cm
    by_cases q2 : v = b
    · subst q2; rw [stock_rot]; exact star_leaf mr bm cm am
    by_cases q3 : v = c
    · subst q3; rw [stock_rot,stock_rot]; exact star_leaf mr cm am bm
    simp [single,q,q1,q2,q3] at hv
  · exact h

theorem no_savers (E : Board V) : Savers G (fun _ => 0) E :=
  ⟨fun _ => Nat.zero_le _,fun _ h => by omega,fun _ _ h => by omega,fun _ _ _ h => by omega⟩

/-- The layers of a prism board. -/
theorem layers (C : Board (V × Fin 2)) : two (fibre C 0) (fibre C 1) = C := by
  funext ⟨v,i⟩
  by_cases i0 : i = 0
  · subst i0; rfl
  have i1 : i = 1 := by omega
  subst i1; rfl

/-- Occupied-neighbourhood pair sites, pairwise without common neighbours, each save one. -/
theorem savings {p : Nat} {A B Q : Board V} (up : HasRootedUpper G r 1 p)
    (small : ∀ x, Q x ≤ 1) (pair : ∀ x, 1 ≤ Q x → 2 ≤ B x)
    (odd : ∀ x w, 1 ≤ Q x → G.adj x w → B w % 2 = 1)
    (apart : ∀ x y w, 1 ≤ Q x → 1 ≤ Q y → G.adj x w → G.adj y w → x = y)
    (size : p ≤ mass G A + pairSum G B + mass G Q) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have s : Savers G Q (fun v => B v % 2 + 2 * Q v) := by
    refine ⟨small,fun x h => by omega,fun x w h a => ?_,apart⟩
    have := odd x w h a; omega
  have eq : B = fun v => (B v % 2 + 2 * Q v) + 2 * (B v / 2 - Q v) := by
    funext v
    by_cases q : 1 ≤ Q v
    · have := pair v q; have := small v; omega
    · omega
  rw [eq]
  apply keep
  have m := mixed (T := fun _ => 0) (R := fun _ => 0) (A := addBoard A (fun v => B v / 2 - Q v)) s
    (fun _ => by omega) rfl (fun _ h => by omega) (r:=r) (by
      apply up
      have e : (fun v => addBoard A (fun v => B v / 2 - Q v) v + 2 * Q v + 0) =
          addBoard (addBoard A (halfFloor B)) Q := by
        funext v
        by_cases q : 1 ≤ Q v
        · have := pair v q; have := small v; simp only [addBoard,halfFloor]; omega
        · simp only [addBoard,halfFloor]; omega
      rw [e,mass_add,mass_add]; exact size)
  exact m

/-- One pebble short, a pair site with every neighbour occupied wins. -/
theorem one_short {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (size : p ≤ mass G A + pairSum G B + 1) {x : V} (pair : 2 ≤ B x)
    (odd : ∀ w, G.adj x w → B w % 2 = 1) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have at_x : ∀ y, 1 ≤ single x 1 y → y = x := by
    intro y h; unfold single at h; split at h
    · assumption
    · omega
  apply savings (Q := single x 1) up
  · intro y; unfold single; split <;> omega
  · intro y h; rw [at_x y h]; exact pair
  · intro y w h a; rw [at_x y h] at a; exact odd w a
  · intro y z _ h k _ _; rw [at_x y h,at_x z k]
  · rw [mass_single]; exact size

/-- In a counterexample one pebble short, every pair site has an even neighbour through
    which its extra pebble must leave. -/
theorem critical {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (size : p ≤ mass G A + pairSum G B + 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x : V} (pair : 2 ≤ B x) :
    ∃ y, G.adj x y ∧ B y % 2 = 0 ∧
      Solves G (addBoard (less (addBoard A (halfFloor B)) x 1) (single y 1)) r := by
  let L := addBoard A (halfFloor B)
  have lx : 1 ≤ L x := by simp only [L,addBoard,halfFloor]; omega
  have win : Solves G (addBoard L (single x 1)) r := by
    apply up; rw [mass_add,mass_single,mass_add]; exact size
  rcases greedy (x:=x) (by simp only [addBoard,single,ite_true]; omega) win with h | ⟨v,a,h⟩
  · refine (bad (receive (.refl _) ?_)).elim
    rw [two_zero,two_one]
    have e : less (addBoard L (single x 1)) x 1 = L := by
      funext v; by_cases q : v = x
      · subst q; simp [less,addBoard,single]
      · simp [less,addBoard,single,q]
    rwa [e] at h
  have e : less (addBoard L (single x 1)) x 2 = less L x 1 := by
    funext v; by_cases q : v = x
    · subst q; simp [less,addBoard,single]
    · simp [less,addBoard,single,q]
  rw [e] at h
  refine ⟨v,a,?_,h⟩
  apply Classical.byContradiction
  intro odd
  have ne : x ≠ v := fun q => G.irrefl x (q ▸ a)
  have w := walk (G:=G) (A:=A) (E:=B) a pair (by omega)
  have g := receive (r:=r) (C:=two (addBoard A (single v 1))
      (fun u => if u = x then B x - 2 else if u = v then B v - 1 else B u)) (.refl _) (by
    rw [two_zero,two_one]
    have e : addBoard (addBoard A (single v 1))
        (halfFloor (fun u => if u = x then B x - 2 else if u = v then B v - 1 else B u)) =
        addBoard (less L x 1) (single v 1) := by
      funext u
      by_cases ux : u = x
      · subst ux; simp [L,addBoard,halfFloor,less,single,ne]; omega
      by_cases uv : u = v
      · subst uv; simp [L,addBoard,halfFloor,less,single,ux]; omega
      simp [L,addBoard,halfFloor,less,single,ux,uv]
    rwa [e])
  obtain ⟨Z,z,hz⟩ := g
  exact bad ⟨Z,reach_trans w z,hz⟩

/-- A star and savings on any board the donor can reach, counted against the price. -/
theorem star_savings {p : Nat} {A B E Q : Board V} {m a b c : V} (up : HasRootedUpper G r 1 p)
    (w : Reach G B E) (mr : G.adj m r) (am : G.adj a m) (bm : G.adj b m) (cm : G.adj c m)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (ar : a ≠ r) (br : b ≠ r) (cr : c ≠ r)
    (have_star : leBoard (stock a b c) E) (small : ∀ x, Q x ≤ 1)
    (pair : ∀ x, 1 ≤ Q x → stock a b c x + 2 ≤ E x)
    (odd : ∀ x w, 1 ≤ Q x → G.adj x w → E w % 2 = 1)
    (apart : ∀ x y w, 1 ≤ Q x → 1 ≤ Q y → G.adj x w → G.adj y w → x = y)
    (size : p ≤ mass G A + pairSum G E + mass G Q + 1) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  let K : Board V := fun v => (E v - stock a b c v) / 2 - Q v
  have even : ∀ v, stock a b c v = 2 * (single a 1 v + single b 1 v + single c 1 v) := fun _ => rfl
  have s : Savers G Q (fun v => E v % 2 + 2 * Q v) := by
    refine ⟨small,fun x h => by omega,fun x w h a => ?_,apart⟩
    have := odd x w h a; omega
  have eq : E = fun v => (E v % 2 + 2 * Q v) + stock a b c v + 2 * K v := by
    funext v
    have h1 := have_star v
    have h2 := even v
    have h3 := small v
    have h4 : 1 ≤ Q v → stock a b c v + 2 ≤ E v := pair v
    simp only [K]; omega
  have won : Solves (Cart G K2Graph) (two A E) (r,0) := by
    rw [eq]
    apply star_save s mr am bm cm ab bc ca ar br cr
    apply up
    have e : (fun v => A v + K v + 2 * Q v +
        (single a 1 v + single b 1 v + single c 1 v + single m 1 v)) =
        addBoard (addBoard (addBoard A (halfFloor E)) Q) (single m 1) := by
      funext v
      have h1 := have_star v
      have h2 := even v
      have h3 := small v
      have h4 : 1 ≤ Q v → stock a b c v + 2 ≤ E v := pair v
      simp only [K,addBoard,halfFloor]; omega
    rw [e,mass_add,mass_add,mass_add,mass_single]; exact size
  obtain ⟨X,x,x1,x0⟩ := reach_lift_fibre G K2Graph 1 w (two A B) (two_one A B)
  have same : X = two A E := by
    rw [← layers X,x1,x0 0 (by decide),two_zero]
  rw [same] at x
  obtain ⟨Z,z,hz⟩ := won
  exact ⟨Z,reach_trans x z,hz⟩

/-- Savings on any board the donor can reach. -/
theorem savings_after {p : Nat} {A B E Q : Board V} (up : HasRootedUpper G r 1 p)
    (w : Reach G B E) (small : ∀ x, Q x ≤ 1) (pair : ∀ x, 1 ≤ Q x → 2 ≤ E x)
    (odd : ∀ x w, 1 ≤ Q x → G.adj x w → E w % 2 = 1)
    (apart : ∀ x y w, 1 ≤ Q x → 1 ≤ Q y → G.adj x w → G.adj y w → x = y)
    (size : p ≤ mass G A + pairSum G E + mass G Q) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨X,x,x1,x0⟩ := reach_lift_fibre G K2Graph 1 w (two A B) (two_one A B)
  have same : X = two A E := by
    rw [← layers X,x1,x0 0 (by decide),two_zero]
  rw [same] at x
  obtain ⟨Z,z,hz⟩ := savings (A:=A) up small pair odd apart size
  exact ⟨Z,reach_trans x z,hz⟩

/-- Everything a counterexample must now satisfy. -/
structure Sharp (G : Graph V) (c : Connected G) (r : V) (C : Board (V × Fin 2)) : Prop where
  base : Residual G c r C
  ready : ∀ R : Board V, (∀ v, R v ≤ 1) → R r = 0 → (∀ v, 1 ≤ R v → Ready G r (fibre C 1) v) →
    mass G (fibre C 0) + mass G R < piRooted G c r 1
  unready : ∀ v, 1 ≤ C (v,0) → ¬ Ready G r (fibre C 1) v
  savings : ∀ E Q : Board V, Reach G (fibre C 1) E → (∀ x, Q x ≤ 1) → (∀ x, 1 ≤ Q x → 2 ≤ E x) →
    (∀ x w, 1 ≤ Q x → G.adj x w → E w % 2 = 1) →
    (∀ x y w, 1 ≤ Q x → 1 ≤ Q y → G.adj x w → G.adj y w → x = y) →
    mass G (fibre C 0) + pairSum G E + mass G Q < piRooted G c r 1
  star : ∀ (E Q : Board V) (m a b d : V), Reach G (fibre C 1) E →
    G.adj m r → G.adj a m → G.adj b m → G.adj d m → a ≠ b → b ≠ d → d ≠ a →
    a ≠ r → b ≠ r → d ≠ r → leBoard (stock a b d) E → (∀ x, Q x ≤ 1) →
    (∀ x, 1 ≤ Q x → stock a b d x + 2 ≤ E x) →
    (∀ x w, 1 ≤ Q x → G.adj x w → E w % 2 = 1) →
    (∀ x y w, 1 ≤ Q x → 1 ≤ Q y → G.adj x w → G.adj y w → x = y) →
    mass G (fibre C 0) + pairSum G E + mass G Q + 1 < piRooted G c r 1
  exit : piRooted G c r 1 ≤ mass G (fibre C 0) + pairSum G (fibre C 1) + 1 →
    ∀ x, 2 ≤ C (x,1) → ∃ y, G.adj x y ∧ C (y,1) % 2 = 0 ∧
      Solves G (addBoard (less (addBoard (fibre C 0) (halfFloor (fibre C 1))) x 1) (single y 1)) r

theorem sharpen (c : Connected G) {C : Board (V × Fin 2)} (t : Residual G c r C)
    (bad : ¬ Solves (Cart G K2Graph) C (r,0)) : Sharp G c r C := by
  have up := (piRooted_spec G c r 1).1
  rw [← layers C] at bad
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · intro R small root ready
    apply Nat.lt_of_not_ge
    intro big
    exact bad (first_use small root ready (up _ (by rw [mass_add]; exact big)))
  · intro v pos h
    refine bad (solves_mono _ (two_mono ?_ (leBoard_refl _)) h)
    intro u; unfold single; split
    · next e => subst e; exact pos
    · exact Nat.zero_le _
  · intro E Q w small pair odd apart
    apply Nat.lt_of_not_ge
    intro big
    exact bad (savings_after up w small pair odd apart big)
  · intro E Q m a b d w mr am bm dm ab bd da ar br dr hs small pair odd apart
    apply Nat.lt_of_not_ge
    intro big
    exact bad (star_savings up w mr am bm dm ab bd da ar br dr hs small pair odd apart big)
  · intro size x pair
    exact critical up size bad pair

/-- Exact reduction of the target assertion to the sharpened boards. -/
theorem sharp : Goal ↔
    ∀ (X : Type) [DecidableEq X] (H : Graph X) (g : Connected H) (x : X),
      Within H x → IsKConnected H 2 → ∀ B : Board (X × Fin 2),
      Sharp H g x B → Solves (Cart H K2Graph) B (x,0) := by
  constructor
  · intro h X inst H g x d k B t
    exact reduce.mp h X H g x d k B t.base
  intro h
  apply reduce.mpr
  intro X inst H g x d k B t
  apply Classical.byContradiction
  intro bad
  exact bad (h X H g x d k B (sharpen g t bad))
end Seven
