import SevenOneLeft
import SevenSixDoors

/-! # Rich doors: one count for every number of pairs
    One layer, any graph with all sites within distance three of the root, any board without a win of eight pebbles or fewer. Pairs may be
    stacks. No price, no connectivity.
    A *rich* door is an even neighbour `w` of the root with a neighbour `y` next to which much stands: `y` odd and two pairs, or `y` even, two
    steps from the root, and three pairs (weights `C x / 2`).
    `rich_count`: pairs ≤ (even sites other than the root) + (rich doors).
    So a board with `k` more pairs than even sites, the root included, has at least `k + 1` rich doors. This replaces the split into forks,
    far even neighbours and concentrated sets, and the list of types of the seven-pair leaf. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {C : Board V}

open Classical in
/-- Weight of the pairs next to `y`. -/
noncomputable def around (G : Graph V) (C : Board V) (y : V) : Nat := total G.verts fun x => if G.adj x y then C x / 2 else 0

open Classical in
/-- Weight of the pairs of `T`. -/
noncomputable def loadOn (G : Graph V) (C : Board V) (T : V → Prop) : Nat := total G.verts fun x => if T x then C x / 2 else 0

/-- A door with two pairs behind an odd site, or three pairs behind an even one. -/
def Rich (G : Graph V) (r : V) (C : Board V) (w : V) : Prop :=
  G.adj w r ∧ C w % 2 = 0 ∧ ∃ y, y ≠ r ∧ G.adj y w ∧ ((C y % 2 = 1 ∧ 2 ≤ around G C y) ∨ (C y % 2 = 0 ∧ ¬ G.adj y r ∧ 3 ≤ around G C y))

theorem Costly.cost8 (co : Costly G r C) : Cost8 G r C := fun W le s => by have := co W le s; omega

/-- Two pebbles on a neighbour of the root cost nine at least. -/
theorem Costly.two (co : Costly G r C) {W : Board V} (le : leBoard W C) {w : V} (wr : G.adj w r) (d : Delivers G W w 2)
    (few : mass G W ≤ 8) : False := by
  have := co W le (pass_one wr d); omega

open Classical in
/-- `k` pebbles on `e` from pairs of `T` for `2k`. -/
theorem pull_in {T : V → Prop} {e : V} (hT : ∀ x, T x → G.adj x e) : ∀ k, k ≤ loadOn G C T →
    ∃ W, leBoard W C ∧ mass G W = 2 * k ∧ Delivers G W e k ∧ ∀ v, W v % 2 = 0 ∧ (0 < W v → T v) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_,⟨_,.refl _,Nat.zero_le _⟩,fun v => ⟨rfl,fun h => absurd h (Nat.lt_irrefl 0)⟩⟩
    exact total_zero_of_all_zero fun _ _ => rfl
  | succ k ih =>
    intro h
    obtain ⟨W,le,m,d,s⟩ := ih (by omega)
    have : ∃ v, T v ∧ W v / 2 < C v / 2 := by
      apply Classical.byContradiction; intro no
      have a : loadOn G C T ≤ total G.verts (fun x => W x / 2) := total_le_total fun x _ => by
        by_cases t : T x
        · rw [if_pos t]; exact Nat.le_of_not_lt fun q => no ⟨x,t,q⟩
        · rw [if_neg t]; exact Nat.zero_le _
      have b : total G.verts (fun x => W x / 2) + total G.verts (fun x => W x / 2) = mass G W := by
        rw [← total_add]; exact total_congr fun x _ => by have := (s x).1; omega
      omega
    obtain ⟨v,t,q⟩ := this
    refine ⟨addBoard W (single v 2),fun x => ?_,by rw [mass_add,mass_single,m]; omega,delivers_plus d (pass_one (hT v t) (lone v 2)),fun x => ?_⟩
    · have a := le x; have b := (s x).1
      simp only [addBoard,single]
      by_cases e : x = v
      · subst e; rw [if_pos rfl]; omega
      · rw [if_neg e]; omega
    · have b := s x
      simp only [addBoard,single]
      by_cases e : x = v
      · subst e; rw [if_pos rfl]; exact ⟨by omega,fun _ => t⟩
      · rw [if_neg e]; exact ⟨by omega,fun h => b.2 (by omega)⟩

/-- The even site that pays for the pair `x`. -/
def Key (G : Graph V) (r : V) (C : Board V) (x e : V) : Prop :=
  C e % 2 = 0 ∧ e ≠ r ∧ (Door1 G r C x e ∨ (¬ G.adj e r ∧ G.adj x e ∧ ∃ w, G.adj e w ∧ G.adj w r))

theorem exists_key (d : Within G r) (co : Cost8 G r C) (cr : C r = 0) {x : V} (px : 2 ≤ C x) : ∃ e, Key G r C x e := by
  rcases Within.cases d x with q | q | ⟨w,a,b⟩ | ⟨y,w,a,b,k⟩
  · rw [q,cr] at px; omega
  · exact (co.off px q).elim
  · have D : Door1 G r C x w := ⟨b,.inl a⟩
    exact ⟨w,co.door_even px D,adj_ne b,.inl D⟩
  · by_cases o : C y % 2 = 1
    · have D : Door1 G r C x w := ⟨k,.inr ⟨y,o,a,b⟩⟩
      exact ⟨w,co.door_even px D,adj_ne k,.inl D⟩
    · by_cases yr : G.adj y r
      · exact ⟨y,by omega,adj_ne yr,.inl ⟨yr,.inl a⟩⟩
      · exact ⟨y,by omega,fun q => co.off px (q ▸ a),.inr ⟨yr,a,w,b,k⟩⟩

open Classical in
theorem load_some {T : V → Prop} (h : 1 ≤ loadOn G C T) : ∃ x, T x ∧ 2 ≤ C x := by
  apply Classical.byContradiction; intro no
  have : loadOn G C T = 0 := total_zero_of_all_zero fun x _ => by
    by_cases t : T x
    · rw [if_pos t]; have : ¬ 2 ≤ C x := fun k => no ⟨x,t,k⟩
      omega
    · rw [if_neg t]
  omega

open Classical in
/-- Two pairs with the same door stand next to one odd site in front of it. -/
theorem door_rich (co : Cost8 G r C) {T : V → Prop} {w : V} (hT : ∀ x, T x → 2 ≤ C x ∧ Door1 G r C x w)
    (h : 2 ≤ loadOn G C T) : Rich G r C w := by
  obtain ⟨x,tx,px⟩ := load_some (G:=G) (C:=C) (T:=T) (by omega)
  have dx := (hT x tx).2
  have ew := co.door_even px dx
  by_cases more : ∃ x', x' ≠ x ∧ T x'
  · obtain ⟨x',ne,tx'⟩ := more
    have px' := (hT x' tx').1
    obtain ⟨y,oy,c,c',b,_⟩ := co.door_two ne.symm px px' dx (hT x' tx').2
    refine ⟨dx.1,ew,y,fun q => co.off px (q ▸ c),b,.inl ⟨oy,?_⟩⟩
    have e : total G.verts (fun v => (if v = x then 1 else 0) + if v = x' then 1 else 0) ≤ around G C y := total_le_total fun v _ => by
      by_cases a : v = x
      · subst a; simp only [if_true,if_neg (Ne.symm ne),if_pos c]; omega
      · by_cases a' : v = x'
        · subst a'; simp only [if_true,if_neg a,if_pos c']; omega
        · simp only [if_neg a,if_neg a']; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete x),total_ite_eq G.nodup (G.complete x')] at e
    exact e
  · have four : 4 ≤ C x := by
      have : loadOn G C T ≤ total G.verts (fun v => if v = x then C x / 2 else 0) := total_le_total fun v _ => by
        by_cases t : T v
        · have : v = x := Classical.byContradiction fun q => more ⟨v,q,t⟩
          subst this; simp only [if_pos t,if_true]; exact Nat.le_refl _
        · rw [if_neg t]; exact Nat.zero_le _
      rw [total_ite_eq G.nodup (G.complete x)] at this
      omega
    obtain ⟨wr,a | ⟨y,oy,a,b⟩⟩ := dx
    · exact (co.two (W:=single x 4) (fun v => by unfold single; split <;> simp_all) wr (pass_two a (lone x 4)) (by rw [mass_single]; omega)).elim
    · refine ⟨wr,ew,y,fun q => co.off px (q ▸ a),b,.inl ⟨oy,?_⟩⟩
      have : (if G.adj x y then C x / 2 else 0) ≤ around G C y := le_total_of_mem (f:=fun x => if G.adj x y then C x / 2 else 0) (G.complete x)
      rw [if_pos a] at this; omega

open Classical in
/-- **Rich doors.** -/
theorem rich_count (d : Within G r) (co : Costly G r C) (cr : C r = 0) :
    pairSum G C ≤ sites G (fun v => C v % 2 = 0 ∧ v ≠ r) + sites G (Rich G r C) := by
  have c8 := co.cost8
  obtain ⟨key,hk⟩ : ∃ key : V → V, ∀ x, 2 ≤ C x → Key G r C x (key x) := by
    refine Classical.axiomOfChoice (r:=fun x e => 2 ≤ C x → Key G r C x e) fun x => ?_
    by_cases q : 2 ≤ C x
    · obtain ⟨e,h⟩ := exists_key d c8 cr q; exact ⟨e,fun _ => h⟩
    · exact ⟨x,fun k => (q k).elim⟩
  let T : V → V → Prop := fun e x => 2 ≤ C x ∧ key x = e
  let load : V → Nat := fun e => loadOn G C (T e)
  have key_of : ∀ e, 1 ≤ load e → ∃ x, 2 ≤ C x ∧ key x = e ∧ Key G r C x e := fun e h => by
    obtain ⟨x,t,p⟩ := load_some (T:=T e) h
    exact ⟨x,p,t.2,t.2 ▸ hk x p⟩
  obtain ⟨dl,hd⟩ : ∃ dl : V → V, ∀ e, 1 ≤ load e → ¬ G.adj e r → G.adj e (dl e) ∧ G.adj (dl e) r := by
    refine Classical.axiomOfChoice (r:=fun e w => 1 ≤ load e → ¬ G.adj e r → G.adj e w ∧ G.adj w r) fun e => ?_
    by_cases q : 1 ≤ load e ∧ ¬ G.adj e r
    · obtain ⟨x,_,_,K⟩ := key_of e q.1
      rcases K.2.2 with D | ⟨_,_,w,h⟩
      · exact (q.2 D.1).elim
      · exact ⟨w,fun _ _ => h⟩
    · exact ⟨e,fun a b => (q ⟨a,b⟩).elim⟩
  let exc : V → Nat := fun e => if G.adj e r then 0 else load e - 1
  let sum : V → Nat := fun w => total G.verts fun e => if w = dl e then exc e else 0
  -- all pairs are loaded somewhere
  have h1 : total G.verts load = pairSum G C := by
    have sw := total_swap G.verts G.verts (fun x e => if e = key x then C x / 2 else 0)
    have l : total G.verts load = total G.verts (fun e => total G.verts fun x => if e = key x then C x / 2 else 0) := total_congr fun e _ =>
      total_congr fun x _ => by
        by_cases p : 2 ≤ C x
        · by_cases q : e = key x
          · rw [if_pos (show T e x from ⟨p,q.symm⟩),if_pos q]
          · rw [if_neg (fun t : T e x => q t.2.symm),if_neg q]
        · rw [if_neg (fun t : T e x => p t.1)]; split <;> omega
    rw [l,← sw]
    exact total_congr fun x _ => total_ite_eq G.nodup (G.complete (key x)) _
  have h2 : total G.verts sum = total G.verts exc := by
    have sw := total_swap G.verts G.verts (fun e w => if w = dl e then exc e else 0)
    show total G.verts (fun w => total G.verts fun e => if w = dl e then exc e else 0) = _
    rw [← sw]
    exact total_congr fun e _ => total_ite_eq G.nodup (G.complete (dl e)) _
  -- pairs loaded on a middle site are next to it
  have mid : ∀ {e x}, ¬ G.adj e r → T e x → G.adj x e := fun {e x} n t => by
    rcases (t.2 ▸ hk x t.1 : Key G r C x e).2.2 with D | D
    · exact (n D.1).elim
    · exact D.2.1
  have even_of : ∀ e, 1 ≤ load e → C e % 2 = 0 ∧ e ≠ r := fun e h => by
    obtain ⟨x,_,_,K⟩ := key_of e h; exact ⟨K.1,K.2.1⟩
  -- a middle site with excess empties its door
  have heavy : ∀ e, 1 ≤ exc e → ¬ G.adj e r ∧ G.adj e (dl e) ∧ G.adj (dl e) r ∧ load e ≤ 3 ∧ C (dl e) % 2 = 0 ∧ load (dl e) = 0 ∧
      ∀ e', 1 ≤ exc e' → dl e' = dl e → e' = e := fun e h => by
    have n : ¬ G.adj e r := fun a => by simp only [exc,if_pos a] at h; omega
    have two : 2 ≤ load e := by simp only [exc,if_neg n] at h; omega
    obtain ⟨a,b⟩ := hd e (by omega) n
    obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=T e) (e:=e) (fun x t => mid n t) 2 two
    have one := pass_one a D
    refine ⟨n,a,b,?_,?_,?_,fun e' h' same => ?_⟩
    · apply Classical.byContradiction; intro big
      obtain ⟨W,le,m,D,_⟩ := pull_in (C:=C) (T:=T e) (e:=e) (fun x t => mid n t) 4 (by omega : 4 ≤ load e)
      exact co.two le b (pass_two a D) (by omega)
    · apply Classical.byContradiction; intro o
      refine co.two (W:=addBoard W (single (dl e) 1)) (fun v => ?_) b (plus_two one (lone _ 1)) (by rw [mass_add,mass_single]; omega)
      have l := le v; have p := (s v).1
      simp only [addBoard,single]; split
      · next q => subst q; omega
      · omega
    · apply Nat.eq_zero_of_not_pos; intro k
      obtain ⟨x,px,kx,K⟩ := key_of _ k
      have D' : Door1 G r C x (dl e) := by
        rcases K.2.2 with D | D
        · exact D
        · exact (D.1 b).elim
      have wx : W x = 0 := Nat.eq_zero_of_not_pos fun q => by
        have := ((s x).2 q).2; rw [kx] at this; exact n (this ▸ b)
      obtain ⟨_,c | ⟨y,oy,c,c'⟩⟩ := D'
      · refine co.two (W:=addBoard W (single x 2)) (fun v => ?_) b (plus_two one (pass_one c (lone x 2))) (by rw [mass_add,mass_single]; omega)
        have l := le v
        simp only [addBoard,single]; split
        · next q => subst q; omega
        · omega
      · have xy := adj_ne c
        refine co.two (W:=addBoard W (addBoard (single x 2) (single y 1))) (fun v => ?_) b
          (plus_two one (pass_one c' (plus_two (pass_one c (lone x 2)) (lone y 1)))) (by simp only [mass_add,mass_single]; omega)
        have l := le v; have p := (s v).1
        simp only [addBoard,single]
        by_cases q : v = x
        · subst q; rw [if_pos rfl,if_neg xy]; omega
        · rw [if_neg q]; split
          · next q => subst q; omega
          · omega
    · apply Classical.byContradiction; intro ne
      have n' : ¬ G.adj e' r := fun a => by simp only [exc,if_pos a] at h'; omega
      have two' : 2 ≤ load e' := by simp only [exc,if_neg n'] at h'; omega
      obtain ⟨a',_⟩ := hd e' (by omega) n'
      obtain ⟨W',le',m',D',s'⟩ := pull_in (C:=C) (T:=T e') (e:=e') (fun x t => mid n' t) 2 two'
      refine co.two (W:=addBoard W W') (fun v => ?_) b (plus_two one (same ▸ pass_one a' D')) (by rw [mass_add]; omega)
      have l := le v; have l' := le' v
      have : W v = 0 ∨ W' v = 0 := by
        by_cases q : 0 < W v
        · right; exact Nat.eq_zero_of_not_pos fun q' => ne (((s' v).2 q').2.symm.trans ((s v).2 q).2)
        · left; omega
      simp only [addBoard]; omega
  -- the count at one site
  have point : ∀ v, load v + sum v ≤ ((if C v % 2 = 0 ∧ v ≠ r then 1 else 0) + if Rich G r C v then 1 else 0) + exc v := fun v => by
    by_cases a : G.adj v r
    · have ev : exc v = 0 := by simp only [exc,if_pos a]
      by_cases some : ∃ e, 1 ≤ exc e ∧ dl e = v
      · obtain ⟨e,he,ee⟩ := some
        obtain ⟨n,_,_,l3,cv,lv,uniq⟩ := heavy e he
        rw [ee] at cv lv uniq
        have es : sum v ≤ load e - 1 := by
          have : sum v ≤ total G.verts (fun u => if u = e then load e - 1 else 0) := total_le_total fun u _ => by
            by_cases q : v = dl u
            · rw [if_pos q]
              by_cases z : 1 ≤ exc u
              · have := uniq u z q.symm; subst this
                rw [if_pos rfl]; simp only [exc,if_neg n]; exact Nat.le_refl _
              · have : exc u = 0 := by omega
                rw [this]; exact Nat.zero_le _
            · rw [if_neg q]; exact Nat.zero_le _
          rw [total_ite_eq G.nodup (G.complete e)] at this; exact this
        rw [if_pos ⟨cv,adj_ne a⟩,lv,ev]
        by_cases three : load e = 3
        · have R : Rich G r C v := by
            have h := (hd e (by omega) n).1
            refine ⟨a,cv,e,(even_of e (by omega)).2,ee ▸ h,.inr ⟨(even_of e (by omega)).1,n,?_⟩⟩
            rw [← three]
            refine total_le_total fun x _ => ?_
            by_cases t : T e x
            · rw [if_pos t,if_pos (mid n t)]; exact Nat.le_refl _
            · rw [if_neg t]; exact Nat.zero_le _
          rw [if_pos R]; omega
        · omega
      · have z : sum v = 0 := total_zero_of_all_zero fun u _ => by
          by_cases q : v = dl u
          · rw [if_pos q]; exact Nat.eq_zero_of_not_pos fun h => some ⟨u,h,q.symm⟩
          · rw [if_neg q]
        rw [z,ev]
        have door : ∀ x, T v x → 2 ≤ C x ∧ Door1 G r C x v := fun x t => ⟨t.1,by
          rcases (t.2 ▸ hk x t.1 : Key G r C x v).2.2 with D | D
          · exact D
          · exact (D.1 a).elim⟩
        have le2 : load v ≤ 2 := by
          have := c8.doors_weight (T:=T v) (D:=fun u => u = v) fun x t => ⟨(door x t).1,v,rfl,(door x t).2⟩
          have s1 : sites G (fun u => u = v) = 1 := by
            rw [← total_ite_eq G.nodup (G.complete v) 1]; exact total_congr fun u _ => by by_cases q : u = v <;> simp [q]
          rw [s1] at this
          exact this
        by_cases l0 : load v = 0
        · omega
        · rw [if_pos (even_of v (by omega))]
          by_cases l2 : 2 ≤ load v
          · rw [if_pos (door_rich c8 door l2)]; omega
          · omega
    · have z : sum v = 0 := total_zero_of_all_zero fun u _ => by
        by_cases q : v = dl u
        · rw [if_pos q]
          exact Nat.eq_zero_of_not_pos fun h => a (q ▸ (heavy u h).2.2.1)
        · rw [if_neg q]
      rw [z]
      have ev : exc v = load v - 1 := by simp only [exc,if_neg a]
      by_cases l0 : load v = 0
      · omega
      · rw [if_pos (even_of v (by omega))]; omega
  have all := total_le_total (xs:=G.verts) fun v _ => point v
  rw [total_add,total_add,total_add,h1,h2] at all
  have s1 : sites G (fun v => C v % 2 = 0 ∧ v ≠ r) = total G.verts (fun v => if C v % 2 = 0 ∧ v ≠ r then 1 else 0) :=
    total_congr fun v _ => by by_cases h : C v % 2 = 0 ∧ v ≠ r <;> simp [h]
  have s2 : sites G (Rich G r C) = total G.verts (fun v => if Rich G r C v then 1 else 0) := rfl
  rw [s1,s2]; omega

/-- **At least gap + 1 rich doors.** -/
theorem rich_doors (d : Within G r) (co : Costly G r C) (cr : C r = 0) : pairSum G C + 1 ≤ evenCount G C + sites G (Rich G r C) := by
  have h := rich_count d co cr
  have k := sites_drop (G:=G) (p:=fun v => C v % 2 = 0) (a:=r) (by rw [cr])
  rw [sites_evens] at k
  omega
end Seven
#print axioms Seven.pull_in
#print axioms Seven.rich_count
#print axioms Seven.rich_doors
