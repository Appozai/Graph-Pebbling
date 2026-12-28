import SevenFive

/-! # Steps C, D, E of the case split
    `no_arc`: no full group touches the door of another one. `no_pair`: no two components contain a win.
    `five`: five full groups touch exactly the same spare sites, at least one and at most `3 - k`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- The components of `i` and `j` contain a win. -/
abbrev Wp (G : Graph V) (r : V) (C : Board V) (q : V → V × V) (hb : V → V) (i j : V) : Prop :=
  Wi G r C q hb fun x => x = i ∨ x = j

namespace Stage
variable {C : Board V} {q : V → V × V} {hb : V → V} (s : Stage G r C q hb)
include s

theorem sp_ne {z i : V} (h : Sp r C q z) (f : Fu G C q i) : z ≠ i := fun e => h.2 (e ▸ s.loaded f)

theorem arc_win {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    {i j : V} (f : Fu G C q i) (g : Fu G C q j) (t : Tt G C hb i j) : Wp G r C q hb i j := by
  obtain ⟨x,p,e⟩ := s.pile_of g
  subst e
  exact s.wi2 f g ((s.to_door f p t.2.2 (s.no_self small hk f) t.1).mono
    (fun v h => h.elim .inl fun h => .inr (s.small_in g p rfl v h)) fun _ => Nat.le_refl _)

/-- The exclusion of two groups in the language of the case split. -/
theorem two_ex {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) {i j z : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j)
    (win : Wp G r C q hb i j) (ti : ∀ y, Tt G C hb i y → Sp r C q y → y = z)
    (tj : ∀ y, Tt G C hb j y → Sp r C q y → y = z)
    (iff : Tt G C hb i z → Sp r C q z → Tt G C hb j z) (iff' : Tt G C hb j z → Sp r C q z → Tt G C hb i z) : False := by
  have n := s.no_self small hk f
  have n' := s.no_self small hk g
  have near : ∀ {i}, Fu G C q i → ∀ t, Tt G C hb i t → G.adj t r ∨ Sp r C q t := fun f t h =>
    (s.no_half small hk f h).elim .inr fun h => .inl (s.near_door (s.loaded h))
  refine two_groups s.all s.root s.odd s.fail seven (z := z) (s.host f) (s.host g) (s.sep i j f g ne)
    (Nat.le_of_eq (s.pairs_two f g ne n n')) (s.root_off f n) (s.root_off g n') (fun t rt ct => ?_)
    (fun t rt ct => ?_) (s.wi2' win)
  · by_cases e : t = i
    · exact .inl (e ▸ (s.full i f).door.1)
    · have h : Tt G C hb i t := ⟨rt,ct,e⟩
      rcases near f t h with a | a
      · exact .inl a
      · have e := ti t h a
        subst e; exact .inr ⟨rfl,(iff h a).1⟩
  · by_cases e : t = j
    · exact .inl (e ▸ (s.full j g).door.1)
    · have h : Tt G C hb j t := ⟨rt,ct,e⟩
      rcases near g t h with a | a
      · exact .inl a
      · have e := tj t h a
        subst e; exact .inr ⟨rfl,(iff' h a).1⟩

/-- A group that touches at most two sites, all of them doors, does not exist for `k = 0`. -/
theorem few_doors {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    {i a b : V} (f : Fu G C q i) (d : ∀ y, Tt G C hb i y → Fu G C q y ∧ (y = a ∨ y = b)) :
    (¬ ∃ z, Dd G C hb i z) ∧ sites G (Tt G C hb i) ≤ 2 := by
  refine ⟨fun ⟨z,h⟩ => s.double_off (s.no_self small hk f) h (s.near_door (s.loaded (d z h.1).1)),?_⟩
  have le : sites G (Tt G C hb i) ≤ sites G (fun y => y = a ∨ y = b) := sites_mono fun y t => (d y t).2
  have two := sites_or (G := G) (fun y => y = a) (fun y => y = b)
  rw [sites_eq,sites_eq] at two
  omega

/-- **A win in two components** forces a third group to touch one of the two doors. -/
theorem third {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) {i j : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j)
    (win : Wp G r C q hb i j) : ∃ m, Fu G C q m ∧ m ≠ i ∧ m ≠ j ∧ (Tt G C hb m i ∨ Tt G C hb m j) := by
  classical
  apply Classical.byContradiction
  intro none
  have self := fun {j} (f : Fu G C q j) => s.no_self small hk f
  have into : ∀ m, Fu G C q m → m ≠ i → m ≠ j → ∀ z, Tt G C hb m z → Sp r C q z := by
    intro m fm mi mj z t
    refine (s.no_half small hk fm t).resolve_right fun fz => ?_
    by_cases zi : z = i
    · exact none ⟨m,fm,mi,mj,.inl (zi ▸ t)⟩
    · by_cases zj : z = j
      · exact none ⟨m,fm,mi,mj,.inr (zj ▸ t)⟩
      · exact s.clash (s.arc_win small hk fm fz t) win (by grind)
  have L := s.book small hk (R := fun m => (Fu G C q m ∧ m ≠ i) ∧ m ≠ j) (fun m h => h.1.1)
    (fun m h => self h.1.1) (fun m h => into m h.1.1 h.1.2 h.2)
    (fun a b ha hb' _ w => s.clash w win (by grind))
    (fun a b c z ha hb' hc ab ac bc x y w => s.clash
      (s.wi3 ha.1.1 hb'.1.1 hc.1.1 (s.at_three ha.1.1 hb'.1.1 hc.1.1 ab ac bc x.1 y.1 w.1)) win (by grind))
  have cnt := s.many hk
  have d1 := sites_drop (G := G) f
  have d2 := sites_drop (G := G) (p := fun v => Fu G C q v ∧ v ≠ i) (a := j) ⟨g,ne.symm⟩
  have mn : sites G (Sp r C q) + k ≤ sites G (fun m => (Fu G C q m ∧ m ≠ i) ∧ m ≠ j) := by omega
  obtain ⟨k0,own⟩ := L.all_owned mn
  -- an owner of a site of `i` or `j` wins with it
  have pay : ∀ {a z}, Fu G C q a → (a = i ∨ a = j) → Tt G C hb a z → Sp r C q z →
      ∃ d, ((Fu G C q d ∧ d ≠ i) ∧ d ≠ j) ∧ Dd G C hb d z ∧ Wp G r C q hb d a := by
    intro a z fa ha t h
    obtain ⟨d,hd,dd⟩ := own z h
    exact ⟨d,hd,dd,s.wi2 hd.1.1 fa (s.at_double hd.1.1 fa (by grind) dd t.1)⟩
  -- if one touches a spare site, so does the other
  have both : ∀ {a b z}, Fu G C q a → Fu G C q b → a ≠ b → (a = i ∨ a = j) → (b = i ∨ b = j) →
      Tt G C hb a z → Sp r C q z → ∃ y, Tt G C hb b y ∧ Sp r C q y := by
    intro a b z fa fb ab ha hb' t h
    apply Classical.byContradiction
    intro no
    obtain ⟨d,hd,dd,wd⟩ := pay fa ha t h
    have fd := s.few_doors small hk fb (a := d) (b := a) fun y ty => by
      have fy := (s.no_half small hk fb ty).resolve_left fun h => no ⟨y,ty,h⟩
      refine ⟨fy,Classical.byContradiction fun n => ?_⟩
      exact s.clash (s.arc_win small hk fb fy ty) wd (by have := ty.2.2; grind)
    have := s.law_one fb (self fb) fd.1 hk
    omega
  have same : ∀ {a b y z}, Fu G C q a → Fu G C q b → a ≠ b → (a = i ∨ a = j) → (b = i ∨ b = j) →
      Tt G C hb a y → Sp r C q y → Tt G C hb b z → Sp r C q z → y = z := by
    intro a b y z fa fb ab ha hb' ta sa tb sb
    obtain ⟨d,hd,dd,wd⟩ := pay fa ha ta sa
    obtain ⟨d',hd',dd',wd'⟩ := pay fb hb' tb sb
    have : d = d' := Classical.byContradiction fun n => s.clash wd wd' (by grind)
    subst this
    exact L.own_unique mn hd dd dd'
  by_cases h : ∃ z, Tt G C hb i z ∧ Sp r C q z
  · obtain ⟨z,ti,sz⟩ := h
    obtain ⟨y,tj,sy⟩ := both f g ne (.inl rfl) (.inr rfl) ti sz
    have e := same f g ne (.inl rfl) (.inr rfl) ti sz tj sy
    subst e
    exact s.two_ex small hk seven f g ne win (z := z)
      (fun y ty sy => same f g ne (.inl rfl) (.inr rfl) ty sy tj sz)
      (fun y ty sy => (same f g ne (.inl rfl) (.inr rfl) ti sz ty sy).symm) (fun _ _ => tj) (fun _ _ => ti)
  · have h' : ¬ ∃ z, Tt G C hb j z ∧ Sp r C q z := fun ⟨z,tj,sz⟩ =>
      h (both g f ne.symm (.inr rfl) (.inl rfl) tj sz)
    exact s.two_ex small hk seven f g ne win (z := i) (fun y ty sy => absurd ⟨y,ty,sy⟩ h)
      (fun y ty sy => absurd ⟨y,ty,sy⟩ h') (fun a b => absurd ⟨_,a,b⟩ h) (fun a b => absurd ⟨_,a,b⟩ h')

/-- **No triangle of wins.** -/
theorem no_triangle {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) {a b c : V} (fa : Fu G C q a) (fb : Fu G C q b) (fc : Fu G C q c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (wab : Wp G r C q hb a b) (wac : Wp G r C q hb a c)
    (wbc : Wp G r C q hb b c) : False := by
  classical
  have self := fun {j} (f : Fu G C q j) => s.no_self small hk f
  have into : ∀ m, Fu G C q m → m ≠ a → m ≠ b → m ≠ c → ∀ z, Tt G C hb m z → Sp r C q z := by
    intro m fm ma mb mc z t
    refine (s.no_half small hk fm t).resolve_right fun fz => ?_
    have w := s.arc_win small hk fm fz t
    by_cases za : z = a
    · exact s.clash w wbc (by grind)
    · by_cases zb : z = b
      · exact s.clash w wac (by grind)
      · exact s.clash w wab (by grind)
  have L := s.book small hk (R := fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (fun m h => h.1.1.1)
    (fun m h => self h.1.1.1) (fun m h => into m h.1.1.1 h.1.1.2 h.1.2 h.2)
    (fun x y hx hy _ w => s.clash w wab (by grind))
    (fun x y w z hx hy hw xy xw yw t1 t2 t3 => s.clash
      (s.wi3 hx.1.1.1 hy.1.1.1 hw.1.1.1 (s.at_three hx.1.1.1 hy.1.1.1 hw.1.1.1 xy xw yw t1.1 t2.1 t3.1)) wab
      (by grind))
  have cnt := s.many hk
  have d1 := sites_drop (G := G) fa
  have d2 := sites_drop (G := G) (p := fun v => Fu G C q v ∧ v ≠ a) (a := b) ⟨fb,ab.symm⟩
  have d3 := sites_drop (G := G) (p := fun v => (Fu G C q v ∧ v ≠ a) ∧ v ≠ b) (a := c) ⟨⟨fc,ac.symm⟩,bc.symm⟩
  obtain ⟨k2,tight,lone',uni,_⟩ := L.one_less (by omega)
  -- the spare sites of the three are free
  have free : ∀ x, x = a ∨ x = b ∨ x = c → ∀ z, Tt G C hb x z →
      ¬ (Ledger.Owned (fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (Dd G C hb) z ∨
        Ledger.Twice (fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (Tt G C hb) (Dd G C hb) z) := by
    intro x hx z t h
    have fx : Fu G C q x := by rcases hx with e | e | e <;> rw [e] <;> assumption
    have w : ∃ Q : V → Prop, Wi G r C q hb Q ∧ ∀ i, Q i → i = x ∨ ((i ≠ a ∧ i ≠ b) ∧ i ≠ c) := by
      rcases h with ⟨d,hd,dd⟩ | ⟨u,v,hu,hv,uv,_,_,tu,tv⟩
      · exact ⟨_,s.wi2 hd.1.1.1 fx (s.at_double hd.1.1.1 fx (by grind) dd t.1),by grind⟩
      · exact ⟨_,s.wi3 hu.1.1.1 hv.1.1.1 fx (s.at_three hu.1.1.1 hv.1.1.1 fx uv (by grind) (by grind)
          tu.1 tv.1 t.1),by grind⟩
    obtain ⟨Q,w,hQ⟩ := w
    rcases hx with e | e | e
    · exact s.clash w wbc (by grind)
    · exact s.clash w wac (by grind)
    · exact s.clash w wab (by grind)
  -- the doors they touch belong to the three
  have inner : ∀ x, x = a ∨ x = b ∨ x = c → ∀ z, Tt G C hb x z → Fu G C q z → z = a ∨ z = b ∨ z = c := by
    intro x hx z t fz
    apply Classical.byContradiction
    intro no
    have fx : Fu G C q x := by rcases hx with e | e | e <;> rw [e] <;> assumption
    have w := s.arc_win small hk fx fz t
    rcases hx with e | e | e
    · exact s.clash w wbc (by grind)
    · exact s.clash w wac (by grind)
    · exact s.clash w wab (by grind)
  have doors : (∀ z, ¬ (Tt G C hb a z ∧ Sp r C q z)) →
      (¬ ∃ z, Dd G C hb a z) ∧ sites G (Tt G C hb a) ≤ 2 := fun h =>
    s.few_doors small hk fa (a := b) (b := c) fun y t => by
      have fy := (s.no_half small hk fa t).resolve_left fun h' => h y ⟨t,h'⟩
      exact ⟨fy,(inner a (.inl rfl) y t fy).resolve_left t.2.2⟩
  by_cases k0 : k = 0
  · -- each of the three touches a free site, and there is only one
    have some : ∀ x p q', x = a ∨ x = b ∨ x = c → p ≠ q' → x ≠ p → x ≠ q' → (p = a ∨ p = b ∨ p = c) →
        (q' = a ∨ q' = b ∨ q' = c) → Fu G C q x → ∃ z, Tt G C hb x z ∧ Sp r C q z := by
      intro x p q' hx pq xp xq hp hq fx
      apply Classical.byContradiction
      intro no
      have fd := s.few_doors small hk fx (a := p) (b := q') fun y t => by
        have fy := (s.no_half small hk fx t).resolve_left fun h' => no ⟨y,t,h'⟩
        have := inner x hx y t fy
        have := t.2.2
        exact ⟨fy,by grind⟩
      have := s.law_one fx (self fx) fd.1 hk
      omega
    obtain ⟨z,ta,sa⟩ := some a b c (.inl rfl) bc ab ac (.inr (.inl rfl)) (.inr (.inr rfl)) fa
    obtain ⟨y,tb,sb⟩ := some b a c (.inr (.inl rfl)) ac ab.symm bc (.inl rfl) (.inr (.inr rfl)) fb
    have one : ∀ {x y z z'}, x = a ∨ x = b ∨ x = c → y = a ∨ y = b ∨ y = c → Tt G C hb x z → Sp r C q z →
        Tt G C hb y z' → Sp r C q z' → z = z' := fun hx hy t1 s1 t2 s2 =>
      Classical.byContradiction fun ne => uni k0 _ _ s1 s2 ne (free _ hx _ t1) (free _ hy _ t2)
    have e := one (.inl rfl) (.inr (.inl rfl)) ta sa tb sb
    subst e
    exact s.two_ex small hk seven fa fb ab wab (z := z) (fun y t h => one (.inl rfl) (.inl rfl) t h ta sa)
      (fun y t h => one (.inr (.inl rfl)) (.inl rfl) t h ta sa) (fun _ _ => tb) (fun _ _ => ta)
  · have off : ∀ x, x = a ∨ x = b ∨ x = c → ∀ z, ¬ (Tt G C hb x z ∧ Sp r C q z) := fun x hx z ⟨t,h⟩ =>
      free x hx z t (tight k0 z h)
    by_cases k1 : k = 1
    · exact s.two_ex small hk seven fa fb ab wab (z := a) (fun y t h => absurd ⟨t,h⟩ (off a (.inl rfl) y))
        (fun y t h => absurd ⟨t,h⟩ (off b (.inr (.inl rfl)) y)) (fun t h => absurd ⟨t,h⟩ (off a (.inl rfl) a))
        (fun t h => absurd ⟨t,h⟩ (off b (.inr (.inl rfl)) a))
    · obtain ⟨u,hu,nu,lu⟩ := lone' (by omega)
      obtain ⟨na,la⟩ := doors (off a (.inl rfl))
      have := s.law_two fa hu.1.1.1 (by grind) (self fa) (self hu.1.1.1) na nu
        (fun z t t' => off a (.inl rfl) z ⟨t,into u hu.1.1.1 hu.1.1.2 hu.1.2 hu.2 z t'⟩)
        (fun t => by have := inner a (.inl rfl) u t hu.1.1.1; grind)
        (fun t => s.sp_ne (into u hu.1.1.1 hu.1.1.2 hu.1.2 hu.2 a t) fa rfl) hk
      omega

/-- **Step C.** No full group touches the door of another full group. -/
theorem no_arc {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) {i j : V} (f : Fu G C q i) (g : Fu G C q j) (t : Tt G C hb i j) : False := by
  have wij := s.arc_win small hk f g t
  have comm : ∀ {a b}, Wp G r C q hb a b → Wp G r C q hb b a := fun w =>
    w.mono (fun v ⟨i,a,b,c⟩ => ⟨i,a,b.symm,c⟩) fun _ => Nat.le_refl _
  -- `m` touches the door `a`
  have main : ∀ {a b m}, Fu G C q a → Fu G C q b → Fu G C q m → a ≠ b → m ≠ a → m ≠ b →
      Wp G r C q hb a b → Tt G C hb m a → False := by
    intro a b m fa fb fm ab ma mb w t
    have wma := s.arc_win small hk fm fa t
    obtain ⟨m',fm',n1,n2,t'⟩ := s.third small hk seven fm fa ma wma
    have door : ∀ {x y}, Fu G C q x → Fu G C q y → x ≠ y → Tt G C hb x a → Tt G C hb y a → Wp G r C q hb x y :=
      fun fx fy ne tx ty => s.wi2 fx fy (s.same_door fx fy ne tx.1 ty.1 (s.full a fa).door.1)
    by_cases e : m' = b
    · subst e
      have wbm : Wp G r C q hb m' m := by
        rcases t' with t' | t'
        · exact s.arc_win small hk fb fm t'
        · exact door fb fm n1 t' t
      exact s.no_triangle small hk seven fa fb fm ab ma.symm n1 w (comm wma) wbm
    · rcases t' with t' | t'
      · exact s.clash (s.arc_win small hk fm' fm t') w (by grind)
      · exact s.clash (door fm' fm n1 t' t) w (by grind)
  have ij : i ≠ j := fun e => t.2.2 e.symm
  obtain ⟨m,fm,mi,mj,h⟩ := s.third small hk seven f g ij wij
  rcases h with h | h
  · exact main f g fm ij mi mj wij h
  · exact main g f fm ij.symm mj mi (comm wij) h

theorem spare {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) {i z : V} (f : Fu G C q i) (t : Tt G C hb i z) : Sp r C q z :=
  (s.no_half small hk f t).resolve_right fun g => s.no_arc small hk seven f g t

/-- **Step D.** No two components contain a win. -/
theorem no_pair {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) {i j : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j) :
    ¬ Wp G r C q hb i j := fun w => by
  obtain ⟨m,fm,_,_,h⟩ := s.third small hk seven f g ne w
  rcases h with h | h
  · exact s.no_arc small hk seven fm f h
  · exact s.no_arc small hk seven fm g h

/-- **Step E.** -/
theorem five {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) : ∃ a b c u v z, Fu G C q a ∧ Fu G C q b ∧ Fu G C q c ∧ Fu G C q u ∧ Fu G C q v ∧
      [a,b,c,u,v].Nodup ∧ Tt G C hb a z ∧ sites G (Tt G C hb a) + k ≤ 3 ∧
      (∀ y, Tt G C hb a y ↔ Tt G C hb b y) ∧ (∀ y, Tt G C hb a y ↔ Tt G C hb c y) ∧
      (∀ y, Tt G C hb a y ↔ Tt G C hb u y) ∧ ∀ y, Tt G C hb a y ↔ Tt G C hb v y := by
  classical
  have self := fun {j} (f : Fu G C q j) => s.no_self small hk f
  have sp := fun {i z} (f : Fu G C q i) (t : Tt G C hb i z) => s.spare small hk seven f t
  have np := fun {i j} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j) => s.no_pair small hk seven f g ne
  have cnt := s.many hk
  -- three groups at one site
  obtain ⟨a,b,c,z,fa,fb,fc,ab,ac,bc,ta,tb,tc⟩ : ∃ a b c z, Fu G C q a ∧ Fu G C q b ∧ Fu G C q c ∧ a ≠ b ∧ a ≠ c ∧
      b ≠ c ∧ Tt G C hb a z ∧ Tt G C hb b z ∧ Tt G C hb c z := by
    apply Classical.byContradiction
    intro no
    have L := s.book small hk (R := Fu G C q) (fun m h => h) (fun m h => self h) (fun m h z t => sp h t)
      (fun x y hx hy ne => np hx hy ne)
      (fun x y w z hx hy hw xy xw yw t1 t2 t3 => no ⟨x,y,w,z,hx,hy,hw,xy,xw,yw,t1,t2,t3⟩)
    have := L.all_owned (by omega)
    have := L.one_less (by omega)
    obtain ⟨sl,bal,_⟩ := L.balance
    have := L.weight
    omega
  have w3 : Wi G r C q hb fun x => x = a ∨ x = b ∨ x = c :=
    s.wi3 fa fb fc (s.at_three fa fb fc ab ac bc ta.1 tb.1 tc.1)
  have L := s.book small hk (R := fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (fun m h => h.1.1.1)
    (fun m h => self h.1.1.1) (fun m h z t => sp h.1.1.1 t)
    (fun x y hx hy ne => np hx.1.1.1 hy.1.1.1 ne)
    (fun x y w z hx hy hw xy xw yw t1 t2 t3 => s.clash
      (s.wi3 hx.1.1.1 hy.1.1.1 hw.1.1.1 (s.at_three hx.1.1.1 hy.1.1.1 hw.1.1.1 xy xw yw t1.1 t2.1 t3.1)) w3
      (by grind))
  have d1 := sites_drop (G := G) fa
  have d2 := sites_drop (G := G) (p := fun v => Fu G C q v ∧ v ≠ a) (a := b) ⟨fb,ab.symm⟩
  have d3 := sites_drop (G := G) (p := fun v => (Fu G C q v ∧ v ≠ a) ∧ v ≠ b) (a := c) ⟨⟨fc,ac.symm⟩,bc.symm⟩
  obtain ⟨k2,tight,_,uni,last⟩ := L.one_less (by omega)
  have unowned : ∀ {x y}, Fu G C q x → (x = a ∨ x = b ∨ x = c) → Tt G C hb x y →
      ¬ Ledger.Owned (fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (Dd G C hb) y := by
    intro x y fx hx t ⟨d,hd,dd⟩
    have ne : d ≠ x := by grind
    exact np hd.1.1.1 fx ne (s.wi2 hd.1.1.1 fx (s.at_double hd.1.1.1 fx ne dd t.1))
  -- two more groups at `z`
  have tw : Ledger.Twice (fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (Tt G C hb) (Dd G C hb) z := by
    apply Classical.byContradiction
    intro no
    have fz : ¬ (Ledger.Owned (fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (Dd G C hb) z ∨
        Ledger.Twice (fun m => ((Fu G C q m ∧ m ≠ a) ∧ m ≠ b) ∧ m ≠ c) (Tt G C hb) (Dd G C hb) z) :=
      fun h => h.elim (unowned fa (.inl rfl) ta) no
    have k0 : k = 0 := Classical.byContradiction fun n => fz (tight n z (sp fa ta))
    have only : ∀ y, Tt G C hb a y → y = z := by
      intro y t
      apply Classical.byContradiction
      intro ne
      refine uni k0 y z (sp fa t) (sp fa ta) ne (fun h => ?_) fz
      rcases h with h | ⟨u,v,hu,hv,uv,nu,nv,tu,tv⟩
      · exact unowned fa (.inl rfl) t h
      · exact fz ((last u v y hu hv uv nu nv tu tv).1 z (sp fa ta))
    have le : sites G (Tt G C hb a) ≤ sites G (fun y => y = z) := sites_mono only
    rw [sites_eq] at le
    by_cases d : ∃ y, Dd G C hb a y
    · obtain ⟨y,d⟩ := d
      have e := only y d.1
      subst e
      exact np fa fb ab (s.wi2 fa fb (s.at_double fa fb ab d tb.1))
    · have := s.law_one fa (self fa) d hk
      omega
  obtain ⟨u,v,hu,hv,uv,nu,nv,tu,tv⟩ := tw
  obtain ⟨all,lu,lv⟩ := last u v z hu hv uv nu nv tu tv
  -- every site of `a`, `b`, `c` is a site of `u` and `v`
  have sub : ∀ x y1 y2, x = a ∨ x = b ∨ x = c → (y1 = a ∨ y1 = b ∨ y1 = c) → (y2 = a ∨ y2 = b ∨ y2 = c) → x ≠ y1 →
      x ≠ y2 → y1 ≠ y2 → Fu G C q x → Fu G C q y1 → Fu G C q y2 → Tt G C hb y1 z → Tt G C hb y2 z →
      ∀ y, Tt G C hb x y → Tt G C hb u y ∧ Tt G C hb v y := by
    intro x y1 y2 hx h1 h2 x1 x2 y12 fx f1 f2 t1 t2 y t
    rcases all y (sp fx t) with h | ⟨p,p',hp,hp',pp,_,_,tp,tp'⟩
    · exact absurd h (unowned fx hx t)
    · have w : Wi G r C q hb fun i => i = x ∨ i = p ∨ i = p' := s.wi3 fx hp.1.1.1 hp'.1.1.1
        (s.at_three fx hp.1.1.1 hp'.1.1.1 (by grind) (by grind) pp t.1 tp.1 tp'.1)
      by_cases eu : u = p ∨ u = p'
      · by_cases ev : v = p ∨ v = p'
        · constructor
          · rcases eu with e | e <;> rw [e] <;> assumption
          · rcases ev with e | e <;> rw [e] <;> assumption
        · exact (s.clash w (s.wi3 f1 f2 hv.1.1.1 (s.at_three f1 f2 hv.1.1.1 y12 (by grind) (by grind)
            t1.1 t2.1 tv.1)) (by grind)).elim
      · exact (s.clash w (s.wi3 f1 f2 hu.1.1.1 (s.at_three f1 f2 hu.1.1.1 y12 (by grind) (by grind)
          t1.1 t2.1 tu.1)) (by grind)).elim
  have subA := sub a b c (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) ab ac bc fa fb fc tb tc
  have subB := sub b a c (.inr (.inl rfl)) (.inl rfl) (.inr (.inr rfl)) ab.symm bc ac fb fa fc ta tc
  have subC := sub c a b (.inr (.inr rfl)) (.inl rfl) (.inr (.inl rfl)) ac.symm bc.symm ab fc fa fb ta tb
  have eq : ∀ {x}, Fu G C q x → (x = a ∨ x = b ∨ x = c) → (∀ y, Tt G C hb x y → Tt G C hb u y ∧ Tt G C hb v y) →
      (∀ y, Tt G C hb x y ↔ Tt G C hb u y) ∧ ∀ y, Tt G C hb x y ↔ Tt G C hb v y := by
    intro x fx hx h
    have nd : ¬ ∃ y, Dd G C hb x y := fun ⟨y,d⟩ => by
      have ne : x ≠ u := by grind
      exact np fx hu.1.1.1 ne (s.wi2 fx hu.1.1.1 (s.at_double fx hu.1.1.1 ne d (h y d.1).1.1))
    have lx := s.law_one fx (self fx) nd hk
    exact ⟨fun y => ⟨fun t => (h y t).1,sites_full (G := G) (fun y t => (h y t).1) (by omega) y⟩,
      fun y => ⟨fun t => (h y t).2,sites_full (G := G) (fun y t => (h y t).2) (by omega) y⟩⟩
  obtain ⟨au,av⟩ := eq fa (.inl rfl) subA
  obtain ⟨bu,_⟩ := eq fb (.inr (.inl rfl)) subB
  obtain ⟨cu,_⟩ := eq fc (.inr (.inr rfl)) subC
  refine ⟨a,b,c,u,v,z,fa,fb,fc,hu.1.1.1,hv.1.1.1,?_,ta,?_,fun y => (au y).trans (bu y).symm,
    fun y => (au y).trans (cu y).symm,au,av⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    grind
  · have : sites G (Tt G C hb a) ≤ sites G (Tt G C hb u) := sites_mono fun y t => (au y).1 t
    omega
end Stage
end Seven
#print axioms Seven.Stage.no_pair
#print axioms Seven.Stage.five
