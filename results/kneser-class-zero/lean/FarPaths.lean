import FarCosts
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Far
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}
  {x y z g u : V} {a b k : Nat}

omit [DecidableEq V] in
theorem ne (e : G.adj x y) : x ≠ y := fun t => G.irrefl x (t ▸ e)

theorem parcel (e : G.adj x y) (k : Nat) : Delivers G (single x (2*k)) y k :=
  ⟨_,reach_edge_push G e k,by simp [single]⟩

theorem meet {A : Board V} (l : Delivers G A x a) (m : Delivers G B x b) :
    Delivers G (addBoard A B) x (a+b) :=
  (delivers_split G _ _ _ _).mpr ⟨A,B,leBoard_refl _,l,m⟩

theorem send (l : Delivers G B x a) (e : G.adj x y) (h : 2*k ≤ a) :
    Delivers G B y k := by
  obtain ⟨D,t,j⟩ := l
  obtain ⟨E,p,q⟩ := delivers_of_walkLen G (B:=D) (k:=k) (.step e (.refl _))
    (by simp; omega)
  exact ⟨_,reach_trans t p,q⟩

theorem via (l : Delivers G B x a) (e : G.adj x y) (b k : Nat) (h : 2*k ≤ a+b) :
    Delivers G (addBoard B (single x b)) y k :=
  send (meet l (show Delivers G (single x b) x b from ⟨_,.refl _,by simp [single]⟩)) e h

theorem cap2 (d : Minimal G c r B) (p : 2 ≤ B x) (e : G.adj x y) :
    ¬Fast G r B y := by
  rintro ⟨g,v,w,s⟩
  have xy := ne e; have yg := ne v
  have xg : x ≠ g := fun t => (deep d p).1.2 (t ▸ w)
  have yy := filled d p e
  have l := via (via (parcel e 1) v 1 1 (by decide)) w 1 1 (by decide)
  have q : leBoard (addBoard (addBoard (single x 2) (single y 1)) (single g 1)) B := by
    intro i
    by_cases a : i=x
    · subst i; simp [single,addBoard,xy,xg,p]
    by_cases b : i=y
    · subst i; simp [single,addBoard,a,yg,yy]
    by_cases h : i=g
    · subst i; simp [single,addBoard,a,b,s]
    simp [single,addBoard,a,b,h]
  have h := cheap d q l
  simp only [mass_add,mass_single] at h; have := many d; omega

theorem p5 (d : Minimal G c r B) (h : (far G r).length ≤ 4) : 5 ≤ P G B := by
  obtain ⟨x,w⟩ := hot d
  have := eight d w (fun _ => cap2 d w)
  have := Scap G r B
  omega

theorem cap3 (d : Minimal G c r B) (p : 6 ≤ B x) (e : G.adj x y) (f : Exit G r y) :
    P G B ≤ 5 := by
  obtain ⟨g,t,v⟩ := f
  have xy := ne e; have yy := filled d (by exact Nat.le_trans (by decide) p) e
  have l := send (via (parcel e 3) t 1 2 (by decide)) v (k:=1) (by decide)
  have q : leBoard (addBoard (single x 6) (single y 1)) B := by
    intro i; by_cases a : i=x
    · subst i; simp [single,addBoard,xy,p]
    by_cases b : i=y
    · subst i; simp [single,addBoard,a,yy]
    simp [single,addBoard,a,b]
  have h := cheap d q l; simp only [mass_add,mass_single] at h; omega

theorem cap4 (d : Minimal G c r B) (p : 2 ≤ B x) (e : G.adj x y) (f : G.adj y z)
    (t : Fast G r B z) (manyP : 5 ≤ P G B) : B z=0 := by
  obtain ⟨g,t,v,j⟩ := t
  have xy := ne e; have yz := ne f; have zg := ne t
  have yy := filled d p e
  have xz : x ≠ z := fun h => (deep d p).2 ⟨g,h ▸ t,v⟩
  have xg : x ≠ g := fun h => (deep d p).1.2 (h ▸ v)
  have yg : y ≠ g := fun h => (deep d p).2 ⟨g,h ▸ e,v⟩
  by_cases zz : B z=0
  · exact zz
  have l := via (via (via (parcel e 1) f 1 1 (by decide)) t 1 1 (by decide)) v 1 1 (by decide)
  have q : leBoard (addBoard (addBoard (addBoard (single x 2) (single y 1)) (single z 1))
      (single g 1)) B := by
    intro i
    by_cases a : i=x
    · subst i; simp [single,addBoard,xy,xz,xg,p]
    by_cases b : i=y
    · subst i; simp [single,addBoard,a,yz,yg,yy]
    by_cases m : i=z
    · subst i; simp [single,addBoard,a,b,zg]; omega
    by_cases n : i=g
    · subst i; simp [single,addBoard,a,b,m,j]
    simp [single,addBoard,a,b,m,n]
  have h := cheap d q l
  simp only [mass_add,mass_single] at h; omega

theorem cap4b (d : Minimal G c r B) (p : 6 ≤ B x) (e : G.adj x y) (f : G.adj y z)
    (t : Fast G r B z) : P G B ≤ 6 := by
  obtain ⟨g,t,v,j⟩ := t
  have a : 2 ≤ B x := by omega
  have xy := ne e; have yy := filled d a e
  have xg : x ≠ g := fun h => (deep d a).1.2 (h ▸ v)
  have yg : y ≠ g := fun h => (deep d a).2 ⟨g,h ▸ e,v⟩
  have u := via (parcel e 3) f 1 2 (by decide)
  have l := via (send u t (k:=1) (by decide)) v 1 1 (by decide)
  have q : leBoard (addBoard (addBoard (single x 6) (single y 1)) (single g 1)) B := by
    intro i
    by_cases k : i=x
    · subst i; simp [single,addBoard,xy,xg,p]
    by_cases b : i=y
    · subst i; simp [single,addBoard,k,yg,yy]
    by_cases n : i=g
    · subst i; simp [single,addBoard,k,b,j]
    simp [single,addBoard,k,b,n]
  have h := cheap d q l
  simp only [mass_add,mass_single] at h; omega

theorem off_credit (d : Minimal G c r B) (p : 2 ≤ B x) (ay : Away G r y)
    (n : y ≠ x) (tight : P G B+S G r B=9)
    (nf : ¬ Fast G r B y) :
    G.adj x y ∧ (Exit G r y ∨ ∃ u, G.adj y u ∧ Fast G r B u) := by
  apply Classical.byContradiction; intro no
  have aux : G.adj x y → ¬Exit G r y ∧ ∀ u, G.adj y u → ¬Fast G r B u :=
    fun e => ⟨fun q => no ⟨e,.inl q⟩,fun u f t => no ⟨e,.inr ⟨u,f,t⟩⟩⟩
  have := nine d p ay n nf (fun _ => cap2 d p) aux; omega

theorem only_hot (d : Minimal G c r B) (p : 2 ≤ B x) (tight : P G B+S G r B=9) :
    ∀ y, 2 ≤ B y → y=x := by
  intro y t
  by_cases n : y=x
  · exact n
  have u := deep d t
  have nf : ¬ Fast G r B y := by rintro ⟨g,b,c,_⟩; exact u.2 ⟨g,b,c⟩
  have := nine d p u.1 n nf (fun _ => cap2 d p) (fun _ => ⟨u.2,fun _ => cap2 d t⟩)
  omega

theorem unique_sum (d : Minimal G c r B) (p : 2 ≤ B x) (tight : P G B+S G r B=9) :
    P G B=B x/2 := by
  have j : pairs B = single x (B x/2) := by
    funext y; by_cases t : y=x
    · subst y; simp [pairs,single]
    have h : B y ≤ 1 := Nat.le_of_not_gt (fun b => t (only_hot d p tight y b))
    simp [pairs,single,t]; omega
  unfold P; rw [j,mass_single]
end Prepub.Far
