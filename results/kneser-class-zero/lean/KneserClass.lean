import KneserCommon
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Charge
set_option maxHeartbeats 2000000
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k : Nat} {x r : V} (K : KneserSets G A k)
def shifted (r : V) (a i : U) := addBoard (dropAt (K.set r) a) (single i 1)

omit [DecidableEq V] in
theorem swap_one {a i : U} (n : 3*k ≤ A.order+1) (large : 2 ≤ k)
    (up : mass A (available K r x) ≤ k)
    (ha : K.set r a=1) (only : ∀ j, j ≠ a → K.set x j=0 ∨ K.set r j=0)
    (hi : available K r x i=1) :
    ∃ y, K.set y=shifted K r a i ∧ G.adj x y ∧ y ≠ r ∧ ¬G.adj r y ∧ Other G r x y := by
  have v : K.set r i=0 ∧ K.set x i=0 := by unfold available at hi;omega
  have l := drop_mass A ha
  rw [K.size] at l
  have m : mass A (shifted K r a i)=k := by
    unfold shifted;rw [mass_add,mass_single];omega
  have d : ∀ j, shifted K r a i j ≤ 1 := by
    intro j; have := K.bit r j
    by_cases p : j=i
    · subst j;simp [shifted,dropAt,addBoard,single,v.1]
    simp [shifted,dropAt,addBoard,single,p];omega
  obtain ⟨y,e⟩ := K.full _ d m
  have s : G.adj x y := by
    apply (K.edge _ _).mpr; intro j
    by_cases h : j=i
    · subst j;exact .inl v.2
    by_cases q : j=a
    · subst j;right;rw [e];simp [shifted,dropAt,addBoard,single,ha,h]
    rw [e];simpa [shifted,dropAt,addBoard,single,h,q] using only j q
  have t : y ≠ r := by
    rintro rfl
    have eq := congrFun e i
    simp [shifted,dropAt,addBoard,single,v.1] at eq
  have big : 1 ≤ mass A (sharedAt K r y) := by
    have cmp : leBoard (dropAt (K.set r) a) (sharedAt K r y) := by
      intro j; unfold sharedAt; rw [e]
      have := K.bit r j
      by_cases p : K.set r j=0
      · simp [dropAt,p]
      simp [shifted,dropAt,addBoard,show K.set r j=1 by omega]
    have := mass_mono A cmp;omega
  have u : ¬G.adj r y := by
    intro h
    have q : mass A (sharedAt K r y)=0 := total_zero_of_all_zero (by
      intro j _;rcases (K.edge _ _).mp h j with a|a <;> simp [sharedAt,a])
    omega
  obtain ⟨j,h,g⟩ := diameter K n r y (Ne.symm t) u
  refine ⟨y,e,s,t,u,j,⟨h,g⟩,?_⟩
  intro bad
  have sub : leBoard (K.set j) (available K r x) := by
    intro b
    have := (K.edge r j).mp h b
    have := (K.edge x j).mp bad b
    have := K.bit j b
    unfold available;omega
  have eq := total_tight (G:=A) sub (by rw [K.size];exact up) i
  have di := (K.edge y j).mp g i
  rw [e] at di
  simp [shifted,addBoard,single,hi,eq] at di

include K in
omit [DecidableEq V] in
theorem alternate (n : 3*k ≤ A.order+1) (pos : 1 ≤ k)
    (r : V) : Bypass G r := by
  intro x nr h weak
  have t := hits K (x:=r) (r:=x) (fun e => h (G.symm e))
  have q := complement_mass K r x
  have upper : mass A (available K r x) ≤ k := Nat.le_of_not_gt (fun m => weak (alternatives K pos m))
  obtain ⟨a,e⟩ := positive_site (A:=A) (B:=sharedAt K r x) t
  have ha : K.set r a=1 := by
    have := K.bit r a
    by_cases s : K.set r a=0
    · simp [sharedAt,s] at e
    omega
  have large : 2 ≤ k := by
    apply Nat.le_of_not_gt; intro no
    have hx : K.set x a=1 := by
      have := K.bit x a; simp only [sharedAt,ha,Nat.one_mul] at e;omega
    have same (v : V) (h : K.set v a=1) : single a 1=K.set v := by
      have l : leBoard (single a 1) (K.set v) := by
        intro i; by_cases q : i=a <;> simp [single,q,h]
      exact funext (total_tight (G:=A) l (by rw [mass_single,K.size];omega))
    exact nr (K.inj x r ((same x hx).symm.trans (same r ha)))
  have only (j : U) (w : j ≠ a) : K.set x j=0 ∨ K.set r j=0 := by
    apply Classical.byContradiction;intro no
    have sub : leBoard (addBoard (single a 1) (single j 1)) (sharedAt K r x) := by
      intro i
      by_cases u : i=a
      · subst i;simp [addBoard,single,Ne.symm w]; omega
      by_cases v : i=j
      · subst i
        have := K.bit r j; have := K.bit x j
        simp [addBoard,single,w,sharedAt,show K.set r j=1 by omega,show K.set x j=1 by omega]
      simp [addBoard,single,u,v]
    have := mass_mono A sub
    rw [mass_add,mass_single,mass_single] at this;omega
  obtain ⟨i,j,ne,p,o⟩ := two_sites (A:=A) (B:=available K r x) (by omega) (bits_avail K)
  obtain ⟨y,b,u,v,l,f⟩ := swap_one K n large upper ha only p
  obtain ⟨z,c,w,g,d,s⟩ := swap_one K n large upper ha only o
  refine ⟨y,z,?_,u,w,v,g,l,d,f,s⟩
  rintro rfl
  have m := congrFun (b.symm.trans c) i
  simp [shifted,addBoard,single,ne] at m

include K in
theorem all_upper (n : 3*k ≤ A.order+1) (pos : 1 ≤ k) :
    HasUpperPrice G G.order := by
  intro r B m; exact win (diameter K n) (alternate K n pos r) m

include K in
theorem all_exact (n : 3*k ≤ A.order+1) (pos : 1 ≤ k)
    (c : Connected G) (r : V) :
    piRooted G c r 1 = G.order ∧ piK G c 1 = G.order := by
  have := piRooted_ge_order G c r
  have := piRooted_le_piK G c r 1
  have := piK_le_of_upper G c 1 (all_upper K n pos)
  omega

omit [DecidableEq V] in
theorem dia_connected (d : Dia G) : Connected G := by
  intro a b
  by_cases t : a=b
  · subst b; exact ⟨0,.refl _⟩
  by_cases e : G.adj a b
  · exact ⟨1,.step e (.refl _)⟩
  obtain ⟨i,u,v⟩ := d a b t e
  exact ⟨2,.step u (.step (G.symm v) (.refl _))⟩

include K in
theorem kneser_order (n : 3*k ≤ A.order+1) (pos : 1 ≤ k) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ r, HasExactRootedPrice G r 1 G.order := by
  have c := dia_connected (diameter K n)
  have o : mass A (fun _ => 1)=A.order := by unfold Graph.order mass;rw [total_const,Nat.mul_one]
  obtain ⟨B,l,s⟩ := trim_board A (fun _ => 1) k (by omega)
  obtain ⟨v,_⟩ := K.full B l s
  refine ⟨c,?_,?_⟩
  · rw [←(all_exact K n pos c v).2];exact piK_spec G c 1
  intro r
  rw [←(all_exact K n pos c r).1];exact piRooted_spec G c r 1
end Prepub.Charge
