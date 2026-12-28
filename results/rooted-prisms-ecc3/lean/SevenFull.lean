import SevenFlow

/-! The full-fibre theorem. A prism board with a pebble over every site other than the root and
    twice the rooted price solves the root. No connectivity or distance hypothesis is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- One move from `v` to `w`. -/
def hop (A : Board V) (v w : V) : Board V :=
  fun x => if x = v then A x - 2 else if x = w then A x + 1 else A x

theorem hop_step {A : Board V} {v w : V} (a : G.adj v w) (two : 2 ≤ A v) : Step G A (hop A v w) := by
  have ne : v ≠ w := fun q => G.irrefl v (q ▸ a)
  refine ⟨v,w,a,two,?_,?_,?_⟩
  · simp [hop]; omega
  · simp [hop,Ne.symm ne]
  · intro x xv xw; simp [hop,xv,xw]

theorem hop0 {A B : Board V} {v w : V} (a : G.adj v w) (h : 2 ≤ A v)
    (s : Solves (Cart G K2Graph) (two (hop A v w) B) (r,0)) :
    Solves (Cart G K2Graph) (two A B) (r,0) :=
  Solves.of_step (two_step (hop_step a h)) s

theorem lower {A B E : Board V} (w : Reach G B E)
    (s : Solves (Cart G K2Graph) (two A E) (r,0)) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨X,x,x1,x0⟩ := reach_lift_fibre G K2Graph 1 w (two A B) (two_one A B)
  have same : X = two A E := by
    rw [← layers X,x1,x0 0 (by decide),two_zero]
  rw [same] at x
  obtain ⟨Z,z,hz⟩ := s
  exact ⟨Z,reach_trans x z,hz⟩

theorem hop1 {A B : Board V} {v w : V} (a : G.adj v w) (h : 2 ≤ B v)
    (s : Solves (Cart G K2Graph) (two A (hop B v w)) (r,0)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := lower (reach_step (hop_step a h)) s

/-- Crossing one pair at `v`. -/
theorem lift1 {A B : Board V} {v : V} (h : 2 ≤ B v)
    (s : Solves (Cart G K2Graph) (two (addBoard A (single v 1)) (less B v 2)) (r,0)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  refine Solves.of_step ⟨(v,1),(v,0),Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩,h,?_,?_,?_⟩ s
  · simp [two,less]; omega
  · simp [two,addBoard,single]
  · rintro ⟨x,i⟩ n1 n0
    by_cases i0 : i = 0
    · subst i0
      have : x ≠ v := fun q => n0 (by rw [q])
      simp [two,addBoard,single,this]
    · have i1 : i = 1 := by omega
      subst i1
      have : x ≠ v := fun q => n1 (by rw [q])
      simp [two,less,this]

theorem done0 {A B : Board V} (h : 1 ≤ A r) : Solves (Cart G K2Graph) (two A B) (r,0) :=
  ⟨_,.refl _,h⟩
theorem done1 {A B : Board V} (h : 2 ≤ B r) : Solves (Cart G K2Graph) (two A B) (r,0) :=
  lift1 h (done0 (by simp [addBoard,single]))

theorem halved {o a b : Nat} (h : 2 * o + 1 ≤ a + b + 0) : o ≤ a / 2 + b / 2 := by omega
theorem halves {o a b : Nat} (h : o ≤ a / 2 + b / 2) (b2 : 2 ≤ b) :
    o ≤ a / 2 + (b - 2) / 2 + 1 := by omega

/-- A chain of arcs ending at the root. -/
inductive Trail (m : Arcs V) (r : V) : V → Prop
  | last {x : V} : 0 < m x r → Trail m r x
  | step {x y : V} : 0 < m x y → Trail m r y → Trail m r x

theorem Trail.sends {m : Arcs V} {x : V} (t : Trail m r x) : 0 < outOf G m x := by
  cases t with
  | last h => exact Nat.lt_of_lt_of_le h (le_out m _ _)
  | step h _ => exact Nat.lt_of_lt_of_le h (le_out m _ _)

theorem Trail.keep {m n : Arcs V} {v x : V} (src : into G m v = 0)
    (same : ∀ a b, a ≠ v → n a b = m a b) (t : Trail m r x) : x ≠ v → Trail n r x := by
  induction t with
  | last h => intro ne; exact .last (by rw [same _ _ ne]; exact h)
  | @step x y h _ ih =>
    intro ne
    refine .step (y:=y) (by rw [same _ _ ne]; exact h) (ih ?_)
    intro q; subst q
    have := le_into (G:=G) m x y; omega

/-- Firing a flow source by source. Every sending site can cover its arcs with one pebble lost to
    parity. Either the root is already hit once in the donor layer, or some site of a trail to the
    root can send one of its units in the root layer. -/
theorem run : ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) → (∀ b, m r b = 0) → Sourced G m →
    (∀ v, 0 < outOf G m v → outOf G m v ≤ A v / 2 + B v / 2 ∨
      2 * outOf G m v + 1 ≤ A v + B v + into G m v) →
    ((1 ≤ B r ∧ 0 < into G m r) ∨ ∃ x, Trail m r x ∧
      (1 ≤ A x ∨ 2 * outOf G m x + 2 ≤ B x + into G m x)) →
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  intro k
  induction k with
  | zero =>
    intro A B m e _ _ _ _ crit
    have none : ∀ a, outOf G m a = 0 := fun a => (total_eq_zero_iff.mp e) a (G.complete a)
    rcases crit with ⟨_,h⟩ | ⟨x,t,_⟩
    · obtain ⟨a,ha⟩ := of_into h
      have := none a; have := le_out (G:=G) m a r; omega
    · have := none x; have := t.sends (G:=G); omega
  | succ k ih =>
    intro A B m e edge stop src cap crit
    have some : ∃ a b, 0 < m a b := by
      rcases crit with ⟨_,h⟩ | ⟨x,t,_⟩
      · obtain ⟨a,ha⟩ := of_into h; exact ⟨a,r,ha⟩
      · obtain ⟨b,hb⟩ := of_out (t.sends (G:=G)); exact ⟨x,b,hb⟩
    obtain ⟨v,w0,pos0,root⟩ := src m (fun _ _ => Nat.le_refl _) some
    have vr : v ≠ r := fun q => by subst q; have := stop w0; omega
    -- facts about removing one arc out of `v`
    have facts : ∀ w, 0 < m v w → G.adj v w ∧ w ≠ v ∧
        (∀ x, outOf G m x = outOf G (take m v w) x + if x = v then 1 else 0) ∧
        (∀ x, into G m x = into G (take m v w) x + if x = w then 1 else 0) ∧
        size G (take m v w) = k ∧ (∀ a b, 0 < take m v w a b → G.adj a b) ∧
        (∀ b, take m v w r b = 0) ∧ Sourced G (take m v w) ∧
        (∀ x, Trail m r x → x ≠ v → Trail (take m v w) r x) := by
      intro w pos
      have eq := put_take pos
      have le : ∀ a b, take m v w a b ≤ m a b := fun a b => Nat.sub_le _ _
      refine ⟨edge v w pos,fun q => ?_,fun x => ?_,fun x => ?_,?_,?_,?_,?_,?_⟩
      · subst q; exact G.irrefl _ (edge _ _ pos)
      · have := out_put (G:=G) (take m v w) v w x; rwa [eq] at this
      · have := into_put (G:=G) (take m v w) v w x; rwa [eq] at this
      · have := size_put (G:=G) (take m v w) v w; rw [eq,e] at this; omega
      · exact fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b))
      · intro b; have := stop b; have := le r b; omega
      · exact fun m' h => src m' (fun a b => Nat.le_trans (h a b) (le a b))
      · intro x t ne
        exact t.keep root (fun a b q => by simp [take,q]) ne
    have capv := cap v (Nat.lt_of_lt_of_le pos0 (le_out m v w0))
    by_cases here : ∃ y, 0 < m v y ∧ (y = r ∨ Trail m r y) ∧
        (1 ≤ A v ∨ 2 * outOf G m v + 2 ≤ B v + into G m v)
    · -- `v` itself sends the root-layer unit
      obtain ⟨y,pos,next,ready⟩ := here
      obtain ⟨a,yv,o,i,sz,ed,st,so,tr⟩ := facts y pos
      have ov := o v; rw [if_pos rfl] at ov
      -- common finish: the boards after sending
      have finish : ∀ A1 B1 : Board V, 1 ≤ A1 y → (∀ x, x ≠ v → A x ≤ A1 x) →
          (∀ x, x ≠ v → B x ≤ B1 x) → (A y + 1 ≤ A1 y) →
          outOf G m v ≤ A1 v / 2 + B1 v / 2 + 1 →
          Solves (Cart G K2Graph) (two A1 B1) (r,0) := by
        intro A1 B1 one la lb ay cv
        rcases next with q | t
        · subst q; exact done0 one
        refine ih A1 B1 (take m v y) sz ed st so ?_ (Or.inr ⟨y,tr y t yv,Or.inl one⟩)
        intro x hx
        have ox := o x; have ix := i x
        by_cases xv : x = v
        · subst xv; left; rw [if_pos rfl] at ox; omega
        rw [if_neg xv] at ox
        have c := cap x (by omega)
        have := la x xv; have := lb x xv
        by_cases xy : x = y
        · subst xy; rw [if_pos rfl] at ix
          rcases c with c | c
          · left; omega
          · right; omega
        rw [if_neg xy] at ix
        rcases c with c | c
        · left; omega
        · right; omega
      by_cases a2 : 2 ≤ A v
      · refine hop0 a a2 (finish _ _ ?_ ?_ (fun _ _ => Nat.le_refl _) ?_ ?_)
        · simp [hop,yv]
        · intro x xv; simp only [hop,if_neg xv]; split <;> omega
        · simp [hop,yv]
        · simp only [hop,if_true]; omega
      by_cases a1 : A v = 1
      · have b2 : 2 ≤ B v := by omega
        refine lift1 b2 (hop0 a (by simp [addBoard,single]; omega) (finish _ _ ?_ ?_ ?_ ?_ ?_))
        · simp [hop,yv]
        · intro x xv; simp only [hop,if_neg xv,addBoard]; split <;> omega
        · intro x xv; simp [less,xv]
        · simp [hop,yv,addBoard]
        · simp only [hop,if_true,less]; omega
      have a0 : A v = 0 := by omega
      have b4 : 4 ≤ B v := by omega
      refine lift1 (v:=v) (by omega) (lift1 (v:=v) (by simp [less]; omega)
        (hop0 a (by simp [addBoard,single]) (finish _ _ ?_ ?_ ?_ ?_ ?_)))
      · simp [hop,yv]
      · intro x xv; simp only [hop,if_neg xv,addBoard]; split <;> omega
      · intro x xv; simp [less,xv]
      · simp only [hop,if_neg yv,if_true,addBoard]; omega
      · simp only [hop,if_true,less]; omega
    -- an ordinary firing out of `v`
    obtain ⟨a,wv,o,i,sz,ed,st,so,tr⟩ := facts w0 pos0
    have ov := o v; rw [if_pos rfl] at ov
    have crit' : (1 ≤ B r ∧ 0 < into G m r) ∨ ∃ x, x ≠ v ∧ Trail m r x ∧
        (1 ≤ A x ∨ 2 * outOf G m x + 2 ≤ B x + into G m x) := by
      rcases crit with h | ⟨x,t,h⟩
      · exact Or.inl h
      refine Or.inr ⟨x,?_,t,h⟩
      intro q; subst q
      cases t with
      | last p => exact here ⟨r,p,Or.inl rfl,h⟩
      | @step _ y p t => exact here ⟨y,p,Or.inr t,h⟩
    have finish : ∀ A1 B1 : Board V, (∀ x, x ≠ v → A x ≤ A1 x) → (∀ x, x ≠ v → B x ≤ B1 x) →
        (∀ x, x ≠ v → A x + B x + (if x = w0 then 1 else 0) = A1 x + B1 x) →
        outOf G m v ≤ A1 v / 2 + B1 v / 2 + 1 →
        (w0 = r → 1 ≤ B r → Solves (Cart G K2Graph) (two A1 B1) (r,0)) →
        Solves (Cart G K2Graph) (two A1 B1) (r,0) := by
      intro A1 B1 la lb sum cv hit
      by_cases fin : w0 = r ∧ 1 ≤ B r
      · exact hit fin.1 fin.2
      refine ih A1 B1 (take m v w0) sz ed st so ?_ ?_
      · intro x hx
        have ox := o x; have ix := i x
        by_cases xv : x = v
        · subst xv; left; rw [if_pos rfl] at ox; omega
        rw [if_neg xv] at ox
        have c := cap x (by omega)
        have := la x xv; have := lb x xv; have := sum x xv
        rcases c with c | c
        · left; omega
        · right; omega
      · rcases crit' with ⟨h1,h2⟩ | ⟨x,xv,t,h⟩
        · left
          have ir := i r; have := lb r (Ne.symm vr)
          rw [if_neg (fun q => fin ⟨q.symm,h1⟩)] at ir
          omega
        · right
          refine ⟨x,tr x t xv,?_⟩
          have ox := o x; have ix := i x
          rw [if_neg xv] at ox
          have := la x xv; have := lb x xv; have := sum x xv
          omega
    have some2 : 2 ≤ B v ∨ 2 ≤ A v := by omega
    have c0 : outOf G m v ≤ A v / 2 + B v / 2 := by
      rcases capv with c | c
      · exact c
      · rw [root] at c; exact halved c
    by_cases b2 : 2 ≤ B v
    · refine hop1 a b2 (finish _ _ (fun _ _ => Nat.le_refl _) ?_ ?_ ?_ ?_)
      · intro x xv; simp only [hop,if_neg xv]; split <;> omega
      · intro x xv; simp only [hop,if_neg xv]; split <;> omega
      · have e2 : hop B v w0 v = B v - 2 := by simp [hop]
        rw [e2]; exact halves c0 b2
      · intro q h; subst q; exact done1 (by simp [hop,wv]; omega)
    · have a2 : 2 ≤ A v := by omega
      refine hop0 a a2 (finish _ _ ?_ (fun _ _ => Nat.le_refl _) ?_ ?_ ?_)
      · intro x xv; simp only [hop,if_neg xv]; split <;> omega
      · intro x xv; simp only [hop,if_neg xv]; split <;> omega
      · simp only [hop,if_true]; omega
      · intro q h; subst q; exact done0 (by simp [hop,wv])

/-- Sites joined to the root through sites empty in the root layer and occupied in the donor. -/
def Near (G : Graph V) (r : V) (A B : Board V) : Nat → V → Prop
  | 0, v => G.adj v r ∧ A v = 0 ∧ 1 ≤ B v
  | n+1, v => (∃ u, G.adj v u ∧ Near G r A B n u) ∧ A v = 0 ∧ 1 ≤ B v

theorem Near.occ {A B : Board V} : ∀ {n : Nat} {v : V}, Near G r A B n v → A v = 0 ∧ 1 ≤ B v
  | 0, _, h => h.2
  | _+1, _, h => h.2

/-- A pair on such a site walks through the occupied sites until it first meets `T`. -/
theorem walkTo {A B : Board V} (T : V → Prop) (rT : T r) : ∀ (n : Nat) (x : V) (D : Board V),
    Near G r A B n x → ¬ T x → 2 ≤ D x → (∀ k, k < n → ∀ y, Near G r A B k y → ¬ T y → 1 ≤ D y) →
    ∃ E q, Reach G D E ∧ T q ∧ E q = D q + 1 ∧ ∀ z, T z → z ≠ q → E z = D z := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x D near nx two occ
    by_cases early : ∃ k, k < n ∧ Near G r A B k x
    · obtain ⟨k,kn,hk⟩ := early
      exact ih k kn x D hk nx two (fun j jk => occ j (by omega))
    have stop : ∀ u, G.adj x u → T u →
        ∃ E q, Reach G D E ∧ T q ∧ E q = D q + 1 ∧ ∀ z, T z → z ≠ q → E z = D z := by
      intro u a tu
      have ux : u ≠ x := fun q => nx (q ▸ tu)
      refine ⟨hop D x u,u,reach_step (hop_step a two),tu,by simp [hop,ux],fun z tz zu => ?_⟩
      have zx : z ≠ x := fun q => nx (q ▸ tz)
      simp [hop,zx,zu]
    cases n with
    | zero => exact stop r near.1 rT
    | succ n =>
      obtain ⟨⟨u,a,hu⟩,_,_⟩ := near
      by_cases tu : T u
      · exact stop u a tu
      have ux : u ≠ x := fun q => G.irrefl x (by rw [q] at a; exact a)
      have du := occ n (by omega) u hu tu
      obtain ⟨E,q,w,tq,eq,off⟩ := ih n (by omega) u (hop D x u) hu tu (by simp [hop,ux]; omega) (by
        intro k kn y hy ty
        have yx : y ≠ x := fun q => early ⟨k,by omega,q ▸ hy⟩
        have := occ k (by omega) y hy ty
        simp only [hop,if_neg yx]; split <;> omega)
      have same : ∀ z, T z → hop D x u z = D z := by
        intro z tz
        have zx : z ≠ x := fun q => nx (q ▸ tz)
        have zu : z ≠ u := fun q => tu (q ▸ tz)
        simp [hop,zx,zu]
      exact ⟨E,q,reach_head (hop_step a two) w,tq,by rw [eq,same q tq],
        fun z tz zq => by rw [off z tz zq,same z tz]⟩

/-- A board of single pebbles is stuck. -/
theorem stuck {X : Board V} (one : ∀ v, X v ≤ 1) (root : X r = 0) : ¬ Solves G X r := by
  intro h
  refine play (G:=G) (r:=r) (P := fun X => (∀ v, X v ≤ 1) → X r = 0 → False) ?_ ?_ h one root
  · intro X e _ z; omega
  · intro X Y s _ _ one _
    obtain ⟨u,_,_,g,_⟩ := s
    have := one u; omega

def ones (r : V) : Board V := fun v => if v = r then 0 else 1

theorem mass_ones : mass G (ones r) + 1 = G.order := by
  have e : addBoard (ones r) (single r 1) = fun _ => 1 := by
    funext v; unfold addBoard ones single; split <;> rfl
  have a := mass_add G (ones r) (single r 1)
  have b : mass G (single r 1) = 1 := mass_single G r 1
  have c : mass G (fun _ => 1) = G.order := by
    unfold mass Graph.order; rw [total_const]; omega
  rw [e,b,c] at a; omega

theorem order_le {p : Nat} (up : HasRootedUpper G r 1 p) : G.order ≤ p := by
  apply Classical.byContradiction
  intro h
  have e := mass_ones (G:=G) (r:=r)
  exact stuck (G:=G) (r:=r) (X:=ones r) (fun v => by unfold ones; split <;> omega) (by simp [ones])
    (up _ (by omega))

/-- The combinatorial core, free of prices: `C` is `A+B` with a pebble left over every site, and
    with one more left on a near site holding a donor pair, if there is one. -/
theorem full_core {A B C : Board V} (ra : A r = 0) (rb : B r = 0) (rc : C r = 0)
    (over : ∀ v u, v ≠ r → G.adj v u → 1 ≤ A v + B v)
    (le : ∀ v u, v ≠ r → G.adj v u → C v + 1 ≤ A v + B v)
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
  have notready : ∀ x, Trail m r x → A x = 0 ∧ B x + into G m x ≤ 2 * outOf G m x + 1 := by
    intro x t
    have : ¬ (1 ≤ A x ∨ 2 * outOf G m x + 2 ≤ B x + into G m x) := by
      intro h
      refine bad (run _ A B m rfl f.adj f.stop src ?_ (Or.inr ⟨x,t,h⟩))
      intro v hv
      obtain ⟨b,hb⟩ := of_out hv
      have := f.bal v (nr hb); have := le v b (nr hb) (f.adj _ _ hb)
      right; omega
    omega
  have near : ∀ x, Trail m r x → ∃ n, Near G r A B n x := by
    intro x t
    induction t with
    | @last x h =>
      have a := (notready x (.last h)).1
      have := over x _ (nr h) (f.adj _ _ h)
      exact ⟨0,f.adj _ _ h,a,by omega⟩
    | @step x y h t ih =>
      obtain ⟨n,hn⟩ := ih
      have a := (notready x (.step h t)).1
      have := over x _ (nr h) (f.adj _ _ h)
      exact ⟨n+1,⟨y,f.adj _ _ h,hn⟩,a,by omega⟩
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
    obtain ⟨j,hj⟩ := near v t
    have := none j v hj
    have := hj.occ
    have := f.bal v (nr hb); have := le v b (nr hb) (f.adj _ _ hb); have := t.sends (G:=G)
    have := inn v (Or.inr t)
    omega
  have nx : ¬ T x := by
    rintro (q | t)
    · subst q; omega
    · have := notready x t
      have xr : x ≠ r := fun q => by subst q; omega
      have := f.bal x xr; omega
  obtain ⟨E,q,w,tq,eq,off⟩ := walkTo T (Or.inl rfl) k x B hx nx two_x
    (fun j _ y hy _ => hy.occ.2)
  have more : ∀ z, T z → B z ≤ E z := by
    intro z tz
    by_cases zq : z = q
    · subst zq; omega
    · rw [off z tz zq]; exact Nat.le_refl _
  refine bad (lower w (run _ A E n rfl (fun a b h => f.adj a b (trail h).2)
    (fun b => by have := nm r b; have := f.stop b; omega)
    (fun m' h => src m' (fun a b => Nat.le_trans (h a b) (nm a b))) ?_ ?_))
  · intro v hv
    obtain ⟨b,hb⟩ := of_out hv
    obtain ⟨t,hb⟩ := trail hb
    have := f.bal v (nr hb); have := le v b (nr hb) (f.adj _ _ hb); have := inn v (Or.inr t)
    have := more v (Or.inr t); have := outn v
    right; omega
  · rcases tq with q0 | t
    · subst q0
      left; rw [inn q (Or.inl rfl)]; omega
    · right
      have keep : ∀ z, Trail m r z → Trail n r z := by
        intro z t
        induction t with
        | last h => exact .last (by simp only [n,if_pos (show T r from Or.inl rfl)]; exact h)
        | step h t ih => exact .step (by simp only [n,if_pos (show T _ from Or.inr t)]; exact h) ih
      refine ⟨q,keep q t,Or.inr ?_⟩
      obtain ⟨b,hb⟩ := of_out (t.sends (G:=G))
      have := f.bal q (nr hb); have := le q b (nr hb) (f.adj _ _ hb); have := inn q (Or.inr t)
      have := outn q; have := notready q t
      omega

/-- The full-fibre theorem. -/
theorem full {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (over : ∀ v, v ≠ r → 1 ≤ A v + B v) (big : 2 * p ≤ mass G A + mass G B) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  by_cases ra : 1 ≤ A r
  · exact done0 ra
  by_cases r2 : 2 ≤ B r
  · exact done1 r2
  let C : Board V := fun v => if v = r then 0 else A v + B v - 1
  have cr : C r = 0 := by simp [C]
  have cv : ∀ v, v ≠ r → C v + 1 = A v + B v := by
    intro v vr; have := over v vr; simp only [C,if_neg vr]; omega
  have count : mass G C + G.order + B r = mass G A + mass G B + 1 := by
    have e : addBoard (addBoard C (ones r)) (single r (B r)) = addBoard A B := by
      funext v; unfold addBoard ones single
      by_cases vr : v = r
      · subst vr; simp only [if_true]; omega
      · have := cv v vr; simp only [if_neg vr]; omega
    have a := mass_add G (addBoard C (ones r)) (single r (B r))
    have b := mass_add G C (ones r)
    have c := mass_add G A B
    have d := mass_single G r (B r)
    have o := mass_ones (G:=G) (r:=r)
    rw [e,c,b,d] at a; omega
  have np := order_le up
  by_cases r1 : 1 ≤ B r
  · obtain ⟨m,f,src⟩ := sourced_flow (up C (by omega))
    refine run _ A B m rfl f.adj f.stop src ?_ (Or.inl ⟨r1,by have := f.hit; omega⟩)
    intro v hv
    obtain ⟨b,hb⟩ := of_out hv
    have vr : v ≠ r := fun q => by subst q; have := f.stop b; omega
    have := f.bal v vr; have := cv v vr
    right; omega
  by_cases deep : ∃ n x, Near G r A B n x ∧ 2 ≤ B x
  · obtain ⟨n,x,hx,x2⟩ := deep
    have xr : x ≠ r := fun q => by subst q; omega
    have cx := cv x xr
    have a0 := hx.occ.1
    have e : addBoard (less C x 1) (single x 1) = C := by
      funext v; unfold addBoard less single; split
      · next q => subst q; omega
      · rfl
    have s := mass_add G (less C x 1) (single x 1)
    have t : mass G (single x 1) = 1 := mass_single G x 1
    rw [e,t] at s
    refine full_core (C:=less C x 1) (by omega) (by omega) (by simp [less,cr])
      (fun v _ vr _ => over v vr) ?_ (Or.inr ⟨n,x,hx,x2,by simp only [less,if_true]; omega⟩) (up _ (by omega))
    intro v _ vr _; have := cv v vr; unfold less; split <;> omega
  · refine full_core (C:=C) (by omega) (by omega) cr (fun v _ vr _ => over v vr)
      (fun v _ vr _ => by have := cv v vr; omega)
      (Or.inl (fun n x hx => ?_)) (up _ (by omega))
    apply Classical.byContradiction
    intro h
    exact deep ⟨n,x,hx,by omega⟩
end Seven
