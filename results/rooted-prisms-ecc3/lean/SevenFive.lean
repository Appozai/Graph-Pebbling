import SevenRules

/-! # No win inside one component, no half door touched
    Two disjoint wins are impossible, and this file records which sites a win needs. `Stage.no_self`: no
    component of a full group contains a win. `Stage.no_half`: none touches the door of a half group.
    The five full groups with the same sites are in `SevenShared` (`Stage.five`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- The components of the full groups in `Q` contain a win. -/
def Wi (G : Graph V) (r : V) (C : Board V) (q : V → V × V) (hb : V → V) (Q : V → Prop) : Prop :=
  Gives G C (fun v => ∃ i, Fu G C q i ∧ Q i ∧ Comp G C (hb i) v) (single r 1)

/-- Walk until the first site of `B`. -/
theorem Comp.first {C : Board V} {B : V → Prop} {u v : V} (c : Comp G C u v) : ¬ B u →
    Comp G (cut C fun x => ¬ B x) u v ∨
      ∃ a b, Comp G (cut C fun x => ¬ B x) u a ∧ G.adj a b ∧ B b ∧ 1 ≤ C b := by
  classical
  induction c with
  | refl p => exact fun n => .inl (.refl (by simp only [cut]; rw [if_pos n]; exact p))
  | @step u t w p e c ih =>
    intro n
    have pu : 1 ≤ cut C (fun x => ¬ B x) u := by simp only [cut]; rw [if_pos n]; exact p
    by_cases bt : B t
    · exact .inr ⟨u,t,.refl pu,e,bt,c.left⟩
    · rcases ih bt with h | ⟨a,b,h,x⟩
      · exact .inl (.step pu e h)
      · exact .inr ⟨a,b,.step pu e h,x⟩

theorem Comp.mono {C C' : Board V} {u v : V} (c : Comp G C u v) (h : ∀ x, 1 ≤ C x → 1 ≤ C' x) :
    Comp G C' u v := by
  induction c with
  | refl p => exact .refl (h _ p)
  | step p e _ ih => exact .step (h _ p) e ih

namespace Stage
variable {C : Board V} {q : V → V × V} {hb : V → V} (s : Stage G r C q hb)
include s

theorem clash {Q Q' : V → Prop} (a : Wi G r C q hb Q) (b : Wi G r C q hb Q') (n : ∀ i, Q i → Q' i → False) :
    False := s.no a b fun x ⟨i,fi,qi,ci⟩ ⟨j,fj,qj,cj⟩ => by
  by_cases e : i = j
  · exact n i qi (e ▸ qj)
  · exact s.apart fi fj e x ci cj

theorem wi1 {i : V} (f : Fu G C q i) : Wi G r C q hb (fun x => x = i) ↔ Gives G C (Comp G C (hb i)) (single r 1) :=
  ⟨fun g => g.mono (fun x ⟨_,_,e,c⟩ => e ▸ c) fun _ => Nat.le_refl _,
    fun g => g.mono (fun x c => ⟨i,f,rfl,c⟩) fun _ => Nat.le_refl _⟩

theorem wi2 {i j : V} (f : Fu G C q i) (g : Fu G C q j)
    (w : Gives G C (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) (single r 1)) :
    Wi G r C q hb fun x => x = i ∨ x = j :=
  w.mono (fun x c => c.elim (fun c => ⟨i,f,.inl rfl,c⟩) fun c => ⟨j,g,.inr rfl,c⟩) fun _ => Nat.le_refl _

theorem wi2' {i j : V} (w : Wi G r C q hb fun x => x = i ∨ x = j) :
    Gives G C (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) (single r 1) :=
  w.mono (fun x ⟨m,_,e,c⟩ => e.elim (fun e => .inl (e ▸ c)) fun e => .inr (e ▸ c)) fun _ => Nat.le_refl _

theorem wi3 {i j m : V} (f : Fu G C q i) (g : Fu G C q j) (h : Fu G C q m)
    (w : Gives G C (fun v => (Comp G C (hb i) v ∨ Comp G C (hb j) v) ∨ Comp G C (hb m) v) (single r 1)) :
    Wi G r C q hb fun x => x = i ∨ x = j ∨ x = m :=
  w.mono (fun x c => by
    rcases c with (c | c) | c
    · exact ⟨i,f,.inl rfl,c⟩
    · exact ⟨j,g,.inr (.inl rfl),c⟩
    · exact ⟨m,h,.inr (.inr rfl),c⟩) fun _ => Nat.le_refl _

theorem pile_of {i : V} (f : Fu G C q i) : ∃ x, 2 ≤ C x ∧ (q x).2 = i := by
  obtain ⟨x,hx⟩ := some_site (G := G) (U := load C q i) (by have : mass G (load C q i) = 2 := f; omega)
  exact ⟨x,(load_at hx).2,(load_at hx).1⟩

theorem loaded {i : V} (f : Fu G C q i) : Loaded C q i := s.pile_of f

theorem near_door {y : V} (l : Loaded C q y) : G.adj y r := by
  obtain ⟨x,p,e⟩ := l
  exact e ▸ (s.pick.pick x p).2.2.2.1

/-- The ledger of a set of full groups that touch only spare sites. -/
theorem book {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    {R : V → Prop} (full : ∀ i, R i → Fu G C q i)
    (n : ∀ i, R i → ¬ Gives G C (Comp G C (hb i)) (single r 1))
    (into : ∀ i, R i → ∀ z, Tt G C hb i z → Sp r C q z)
    (w2 : ∀ i j, R i → R j → i ≠ j → ¬ Wi G r C q hb fun x => x = i ∨ x = j)
    (w3 : ∀ i j m z, R i → R j → R m → i ≠ j → i ≠ m → j ≠ m → Tt G C hb i z → Tt G C hb j z →
      Tt G C hb m z → False) :
    Ledger G R (Sp r C q) (Tt G C hb) (Dd G C hb) k := by
  refine ⟨small,into,fun i z d => d.1,w3,fun i j z ri rj ne d t => ?_,fun i ri nd => ?_,
    fun i j ri rj ne nd nd' dis => ?_⟩
  · exact w2 i j ri rj ne (s.wi2 (full i ri) (full j rj) (s.at_double (full i ri) (full j rj) ne d t.1))
  · exact s.law_one (full i ri) (n i ri) nd hk
  · exact s.law_two (full i ri) (full j rj) ne (n i ri) (n j rj) nd nd' dis
      (fun t => (into i ri j t).2 (s.loaded (full j rj))) (fun t => (into j rj i t).2 (s.loaded (full i ri))) hk

/-- **A win beside all but one of the full groups.** Then `k = 0` and one more group touches doors only. -/
theorem beside {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    {c : V} (fc : Fu G C q c) {P : V → Prop} (win : Gives G C P (single r 1))
    (off : ∀ i, Fu G C q i → i ≠ c → ∀ v, Comp G C (hb i) v → P v → False)
    (uniq : ∀ i m y y', Fu G C q i → Fu G C q m → i ≠ c → m ≠ c → i ≠ m → Loaded C q y → Loaded C q y' →
      Tt G C hb i y → Tt G C hb m y' → False) :
    ∃ m, Fu G C q m ∧ m ≠ c ∧ (¬ Gives G C (Comp G C (hb m)) (single r 1)) ∧
      (∀ z, Tt G C hb m z → Loaded C q z) ∧ 3 ≤ sites G (Tt G C hb m) := by
  classical
  have free : ∀ {Q : V → Prop}, (∀ i, Q i → i ≠ c) → ¬ Wi G r C q hb Q := fun {Q} h w =>
    s.no w win fun x ⟨i,fi,qi,ci⟩ p => off i fi (h i qi) x ci p
  have self : ∀ i, Fu G C q i → i ≠ c → ¬ Gives G C (Comp G C (hb i)) (single r 1) := fun i fi ne w =>
    free (Q := fun x => x = i) (fun x e => e ▸ ne) ((s.wi1 fi).2 w)
  have cnt := s.many hk
  have d1 := sites_drop (G := G) fc
  obtain ⟨m,⟨fm,mc⟩,only⟩ : ∃ m, (Fu G C q m ∧ m ≠ c) ∧ ∀ i, Fu G C q i → i ≠ c → i ≠ m →
      ∀ z, Tt G C hb i z → Sp r C q z := by
    by_cases h : ∃ m y, (Fu G C q m ∧ m ≠ c) ∧ Loaded C q y ∧ Tt G C hb m y
    · obtain ⟨m,y,hm,ly,ty⟩ := h
      refine ⟨m,hm,fun i fi ic im z t => (s.kinds fi (self i fi ic) t).resolve_right fun l => ?_⟩
      exact uniq i m z y fi hm.1 ic hm.2 im l ly t ty
    · obtain ⟨m,hm⟩ := sites_some (G := G) (p := fun v => Fu G C q v ∧ v ≠ c) (by omega)
      exact ⟨m,hm,fun i fi ic _ z t => (s.kinds fi (self i fi ic) t).resolve_right fun l =>
        h ⟨i,z,⟨fi,ic⟩,l,t⟩⟩
  have d2 := sites_drop (G := G) (p := fun v => Fu G C q v ∧ v ≠ c) (a := m) ⟨fm,mc⟩
  have L := s.book small hk (R := fun i => (Fu G C q i ∧ i ≠ c) ∧ i ≠ m) (fun i h => h.1.1)
    (fun i h => self i h.1.1 h.1.2) (fun i h => only i h.1.1 h.1.2 h.2)
    (fun i j hi hj _ => free fun x e => by rcases e with e | e <;> rw [e] <;> first | exact hi.1.2 | exact hj.1.2)
    (fun i j l z hi hj hl ij il jl a b c' => free (Q := fun x => x = i ∨ x = j ∨ x = l)
      (fun x e => by rcases e with e | e | e <;> rw [e] <;> first | exact hi.1.2 | exact hj.1.2 | exact hl.1.2)
      (s.wi3 hi.1.1 hj.1.1 hl.1.1 (s.at_three hi.1.1 hj.1.1 hl.1.1 ij il jl a.1 b.1 c'.1)))
  obtain ⟨k0,own⟩ := L.all_owned (by omega)
  have doors : ∀ z, Tt G C hb m z → Loaded C q z := fun z t => by
    rcases s.kinds fm (self m fm mc) t with h | h
    · obtain ⟨d,hd,dd⟩ := own z h
      exact absurd (s.wi2 hd.1.1 fm (s.at_double hd.1.1 fm hd.2 dd t.1))
        (free fun x e => by rcases e with e | e <;> rw [e] <;> first | exact hd.1.2 | exact mc)
    · exact h
  have nd : ¬ ∃ z, Dd G C hb m z := fun ⟨z,d⟩ =>
    s.double_off (self m fm mc) d (s.near_door (doors z d.1))
  have := s.law_one fm (self m fm mc) nd hk
  exact ⟨m,fm,mc,self m fm mc,doors,by omega⟩

/-- A full group whose component meets the two foreign piles `x1`, `x2` wins with one of them, off the other. -/
theorem escape {j x1 x2 a b : V} (f : Fu G C q j) (p1 : 2 ≤ C x1) (p2 : 2 ≤ C x2) (n1 : (q x1).2 ≠ j)
    (n2 : (q x2).2 ≠ j) (n12 : (q x1).2 ≠ (q x2).2)
    (c : Comp G (cut C fun v => ¬ (Sm q x1 v ∨ Sm q x2 v)) (hb j) a) (e : G.adj a b) (sb : Sm q x1 b) :
    Gives G C (fun v => Comp G C (hb j) v ∧ ¬ Sm q x2 v) (single r 1) := by
  classical
  let C' : Board V := cut C fun v => ¬ Sm q x2 v
  have low : ∀ v, C' v ≤ C v := fun v => by simp only [C',cut]; split <;> omega
  have keep : ∀ v, ¬ Sm q x2 v → C' v = C v := fun v h => by simp only [C',cut,if_pos h]
  have lost : ∀ v, Sm q x2 v → C' v = 0 := fun v h => by simp only [C',cut]; rw [if_neg fun n => n h]
  have sm := s.small_apart p1 p2 n12
  obtain ⟨adj1,hub1,_⟩ := s.pick.pick x1 p1
  obtain ⟨adj2,hub2,_⟩ := s.pick.pick x2 p2
  have F := s.full j f
  obtain ⟨x0,p0,e0⟩ := s.pile_of f
  have hh := s.hub j x0 f p0 e0
  have hoff : ¬ Sm q x2 (hb j) := by
    rintro (h | h)
    · have := F.hub; rw [h] at this; omega
    · exact n2 ((s.canon x2 x0 p2 p0 (h.symm.trans hh.symm)).trans e0)
  have odd' : ∀ v, C' v = 0 ∨ C' v % 2 = 1 := fun v => by
    by_cases h : Sm q x2 v
    · exact .inl (lost v h)
    · rw [keep v h]; exact s.odd v
  have F' : FullAt G r C' (fun x => 2 * load C q j x) (hb j) j := by
    refine ⟨⟨F.door.1,Nat.le_zero.1 (by have := low j; rw [F.door.2] at this; exact this)⟩,F.hw,
      by rw [keep _ hoff]; exact F.hub,F.four,F.even,fun v => ?_,F.near,F.two⟩
    by_cases h : Sm q x2 v
    · have : load C q j v = 0 := by
        rcases h with h | h
        · subst h; simp only [load,if_neg n2]
        · have : C v / 2 = 0 := by rw [h,hub2]
          simp only [load,this]; split <;> rfl
      rw [this]; omega
    · rw [keep v h]; exact F.le v
  have pos : ∀ {v}, Sm q x1 v → 1 ≤ C' v := fun {v} h => by
    rw [keep v fun h' => sm v h h']
    rcases h with h | h <;> subst h <;> omega
  have c1 : Comp G C' (hb j) a := c.mono fun v h => by
    by_cases o : Sm q x1 v ∨ Sm q x2 v
    · simp only [cut] at h; rw [if_neg fun n => n o] at h; omega
    · rw [keep v fun h => o (.inr h)]
      simp only [cut] at h; rw [if_pos o] at h; exact h
  have c2 : Comp G C' (hb j) b := c1.trans (.step c1.right e (.refl (pos sb)))
  have c3 : Comp G C' (hb j) (q x1).1 := by
    rcases sb with h | h
    · subst h; exact c2.trans (.step (pos (.inl rfl)) adj1 (.refl (pos (.inr rfl))))
    · exact h ▸ c2
  obtain ⟨W,i1,t,win⟩ := home_tight odd' F' c3
  have up : ∀ {v}, Comp G C' (hb j) v → Comp G C (hb j) v := fun h => h.mono fun x hx => Nat.le_trans hx (low x)
  have x1x2 : ¬ Sm q x2 x1 := fun h => sm x1 (.inl rfl) h
  refine Gives.of_solves (W := addBoard (single x1 2) W) (fun v => ?_) (fun v hv => ?_)
    (win _ (move_one (k := 1) adj1 (lone x1 2)))
  · by_cases e : v = x1
    · subst e
      have := t v; have o := s.odd v
      simp only [load,if_neg n1] at this
      simp only [addBoard,single,if_true]; omega
    · have := i1.le v; have := low v; simp only [addBoard,single,if_neg e]; omega
  · by_cases e : v = x1
    · subst e
      exact ⟨up (c3.trans (.step c3.right (G.symm adj1) (.refl (pos (.inl rfl))))),x1x2⟩
    · have := i1.on v (by simp only [addBoard,single,if_neg e] at hv; omega)
      exact ⟨up this,fun h => by have := this.right; rw [lost v h] at this; omega⟩

/-- **Step A.** No full group wins alone in its component. -/
theorem no_self {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    {j : V} (f : Fu G C q j) : ¬ Gives G C (Comp G C (hb j)) (single r 1) := by
  classical
  intro win
  have free : ∀ {i}, Fu G C q i → i ≠ j → ¬ Gives G C (Comp G C (hb i)) (single r 1) := fun fi ne w =>
    s.no w win (s.apart fi f ne)
  -- a door touched by another group belongs to a pile of the winning component
  have inn : ∀ {i x}, Fu G C q i → i ≠ j → 2 ≤ C x → Tt G C hb i (q x).2 → ∃ v, Sm q x v ∧ Comp G C (hb j) v := by
    intro i x fi ne p t
    apply Classical.byContradiction
    intro h
    exact s.no (s.to_door fi p (Ne.symm (Ne.symm t.2.2)) (free fi ne) t.1) win fun v a b =>
      a.elim (fun a => s.apart fi f ne v a b) fun a => h ⟨v,a,b⟩
  have inx : ∀ {i x}, Fu G C q i → i ≠ j → 2 ≤ C x → Tt G C hb i (q x).2 → Comp G C (hb j) x := by
    intro i x fi ne p t
    obtain ⟨v,a,b⟩ := inn fi ne p t
    obtain ⟨e,o,_⟩ := s.pick.pick x p
    rcases a with a | a
    · exact a ▸ b
    · exact (a ▸ b : Comp G C (hb j) (q x).1).trans (.step (by omega) (G.symm e) (.refl (by omega)))
  have nodoor : ∀ {i m x}, Fu G C q i → Fu G C q m → i ≠ j → m ≠ j → 2 ≤ C x → Tt G C hb i (q x).2 →
      (q x).2 ≠ m := fun {i m x} fi fm ne mj p t e =>
    s.apart fm f mj x (s.small_in fm p e x (.inl rfl)) (inx fi ne p t)
  obtain ⟨m,fm,mj,nm,doors,three⟩ := s.beside small hk f win (fun i fi ne v a b => s.apart fi f ne v a b)
    (fun i m y y' fi fm ij mj im ⟨x,p,e⟩ ⟨x',p',e'⟩ t t' => by
      subst e; subst e'
      by_cases same : (q x).2 = (q x').2
      · exact s.no (s.same_door fi fm im t.1 (same ▸ t'.1) (s.near_door ⟨x,p,rfl⟩)) win fun v a b =>
          a.elim (fun a => s.apart fi f ij v a b) fun a => s.apart fm f mj v a b
      · refine s.no (s.to_door fi p t.2.2 (free fi ij) t.1) (s.to_door fm p' t'.2.2 (free fm mj) t'.1) ?_
        rintro v (a | a) (b | b)
        · exact s.apart fi fm im v a b
        · exact s.small_out fi p' (nodoor fm fi mj ij p' t') (free fi ij) v b a
        · exact s.small_out fm p (nodoor fi fm ij mj p t) (free fm mj) v a b
        · exact s.small_apart p p' same v a b)
  -- two half doors
  obtain ⟨y1,y2,⟨t1,n1⟩,⟨t2,n2⟩,n12⟩ : ∃ y1 y2, (Tt G C hb m y1 ∧ y1 ≠ j) ∧ (Tt G C hb m y2 ∧ y2 ≠ j) ∧ y1 ≠ y2 := by
    have two : 2 ≤ sites G (fun y => Tt G C hb m y ∧ y ≠ j) := by
      by_cases h : Tt G C hb m j
      · have := sites_drop (G := G) h; omega
      · have : sites G (Tt G C hb m) ≤ sites G (fun y => Tt G C hb m y ∧ y ≠ j) :=
          sites_mono fun y t => ⟨t,fun e => h (e ▸ t)⟩
        omega
    obtain ⟨y1,h1⟩ := sites_some (G := G) (p := fun y => Tt G C hb m y ∧ y ≠ j) (by omega)
    obtain ⟨y2,h2,ne⟩ := sites_two two y1
    exact ⟨y1,y2,h1,h2,ne.symm⟩
  obtain ⟨x1,p1,e1⟩ := doors y1 t1
  obtain ⟨x2,p2,e2⟩ := doors y2 t2
  subst e1; subst e2
  have cx := inx fm mj p1 t1
  have F := s.full j f
  obtain ⟨x0,p0,e0⟩ := s.pile_of f
  have hh := s.hub j x0 f p0 e0
  have hoff : ∀ {x}, 2 ≤ C x → (q x).2 ≠ j → ¬ Sm q x (hb j) := by
    rintro x p n (h | h)
    · have := F.hub; rw [h] at this; omega
    · exact n ((s.canon x x0 p p0 (h.symm.trans hh.symm)).trans e0)
  have done : ∀ {x x'}, 2 ≤ C x → (q x).2 ≠ j → Tt G C hb m (q x).2 → 2 ≤ C x' →
      Gives G C (fun v => Comp G C (hb j) v ∧ ¬ Sm q x v) (single r 1) → False := by
    intro x x' p n t _ g
    refine s.no (s.to_door fm p t.2.2 nm t.1) g ?_
    rintro v (a | a) ⟨b,c⟩
    · exact s.apart fm f mj v a b
    · exact c a
  rcases cx.first (B := fun v => Sm q x1 v ∨ Sm q x2 v) (fun h => h.elim (hoff p1 n1) (hoff p2 n2)) with
    h | ⟨a,b,c,e,sb,_⟩
  · have := h.right; simp only [cut] at this; rw [if_neg fun n => n (.inl (.inl rfl))] at this; omega
  · rcases sb with sb | sb
    · exact done p2 n2 t2 p1 (s.escape f p1 p2 n1 n2 n12 c e sb)
    · refine done p1 n1 t1 p2 (s.escape f p2 p1 n2 n1 (Ne.symm n12) (c.mono fun v hv => ?_) e sb)
      simp only [cut] at hv ⊢
      by_cases o : Sm q x1 v ∨ Sm q x2 v
      · rw [if_neg fun n => n o] at hv; omega
      · rw [if_pos o] at hv; rw [if_pos fun h => o h.symm]; exact hv

/-- **Step B.** The component of a full group touches spare sites and doors of full groups only. -/
theorem no_half {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    {i z : V} (f : Fu G C q i) (t : Tt G C hb i z) : Sp r C q z ∨ Fu G C q z := by
  classical
  have self := fun {j} (f : Fu G C q j) => s.no_self small hk f
  rcases s.kinds f (self f) t with h | ⟨x,p,e⟩
  · exact .inl h
  · refine .inr (Classical.byContradiction fun nf => ?_)
    subst e
    have win := s.to_door f p t.2.2 (self f) t.1
    have offx : ∀ {j}, Fu G C q j → ∀ v, Sm q x v → Comp G C (hb j) v → False := fun fj =>
      s.small_out fj p (fun e => nf (e ▸ fj)) (self fj)
    -- another touched door is `i` or the door of `x`
    have only : ∀ {m x'}, Fu G C q m → m ≠ i → 2 ≤ C x' → Tt G C hb m (q x').2 → (q x').2 = (q x).2 ∨ (q x').2 = i := by
      intro m x' fm mi p' t'
      apply Classical.byContradiction
      intro h
      refine s.no (s.to_door fm p' t'.2.2 (self fm) t'.1) win ?_
      rintro v (a | a) (b | b)
      · exact s.apart fm f mi v a b
      · exact offx fm v b a
      · exact s.small_out f p' (fun e => h (.inr e)) (self f) v a b
      · exact s.small_apart p' p (fun e => h (.inl e)) v a b
    obtain ⟨m,fm,mi,nm,doors,three⟩ := s.beside small hk f win
      (fun j fj ne v a b => b.elim (fun b => s.apart fj f ne v a b) fun b => offx fj v b a)
      (fun a m y y' fa fm ai mi am ⟨x1,p1,e1⟩ ⟨x2,p2,e2⟩ t1 t2 => by
        subst e1; subst e2
        by_cases same : (q x1).2 = (q x2).2
        · refine s.no (s.same_door fa fm am t1.1 (same ▸ t2.1) (s.near_door ⟨x1,p1,rfl⟩)) win ?_
          rintro v (a | a) (b | b)
          · exact s.apart fa f ai v a b
          · exact offx fa v b a
          · exact s.apart fm f mi v a b
          · exact offx fm v b a
        · have key : ∀ {a m x1 x2}, Fu G C q a → Fu G C q m → a ≠ i → m ≠ i → a ≠ m → 2 ≤ C x1 → 2 ≤ C x2 →
              Tt G C hb a (q x1).2 → Tt G C hb m (q x2).2 → (q x1).2 = (q x).2 → (q x2).2 = i → False := by
            intro a m x1 x2 fa fm ai mi am p1 p2 t1 t2 e1 e2
            refine s.no (s.to_door fa p1 t1.2.2 (self fa) t1.1) (s.to_door fm p2 t2.2.2 (self fm) t2.1) ?_
            rintro v (a | a) (b | b)
            · exact s.apart fa fm am v a b
            · exact s.apart fa f ai v a (s.small_in f p2 e2 v b)
            · exact s.small_out fm p1 (fun e => nf (e1 ▸ e.symm ▸ fm)) (self fm) v a b
            · exact s.small_apart p1 p2 (fun e => t.2.2 (e1.symm.trans (e.trans e2))) v a b
          rcases only fa ai p1 t1 with h1 | h1
          · rcases only fm mi p2 t2 with h2 | h2
            · exact same (h1.trans h2.symm)
            · exact key fa fm ai mi am p1 p2 t1 t2 h1 h2
          · rcases only fm mi p2 t2 with h2 | h2
            · exact key fm fa mi ai am.symm p2 p1 t2 t1 h2 h1
            · exact same (h1.trans h2.symm))
    have le : sites G (Tt G C hb m) ≤ sites G (fun y => y = (q x).2 ∨ y = i) := sites_mono fun y t' => by
      obtain ⟨x',p',e'⟩ := doors y t'
      subst e'; exact only fm mi p' t'
    have two := sites_or (G := G) (fun y => y = (q x).2) (fun y => y = i)
    rw [sites_eq,sites_eq] at two
    omega
end Stage
end Seven
#print axioms Seven.Stage.no_self
#print axioms Seven.Stage.no_half
