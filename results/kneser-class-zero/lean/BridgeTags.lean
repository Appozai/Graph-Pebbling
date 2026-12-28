import BridgeMean
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

variable (sz : A.order=2*k+s) (lo : 1 ≤ s) (hi : s < k) (two : 2 ≤ s) (odd : k=2*s+1)

theorem meetParts {B : Board U} (m : s < mass A B) (two : 2 ≤ s) (bits : ∀ i,B i ≤ 1) :
    ∃ D E i, D ≠ E ∧ leBoard D B ∧ mass A D=s ∧ leBoard E B ∧ mass A E=s ∧
      D i=1 ∧ E i=1 := by
  obtain ⟨i,t⟩ := positive_site (A:=A) (B:=B) (by omega)
  have a : B i=1 := by have := bits i;omega
  have u := drop_mass A a
  obtain ⟨P,Q,n,p,k,q,l⟩ := two_parts (A:=A) (B:=dropAt B i) (n:=s-1)
    (by omega) (by omega) (fun j => Nat.le_trans (Nat.sub_le _ _) (bits j))
  have add (D) (v : leBoard D (dropAt B i)) :
      leBoard (addBoard D (single i 1)) B ∧ addBoard D (single i 1) i=1 := by
    constructor
    · intro j;have := v j;by_cases e : j=i
      · subst j;simp [dropAt,a,single] at this;simp [addBoard,single,this,a]
      simpa [dropAt,single,addBoard,e] using this
    have := v i;simp [dropAt,single,a] at this;simp [addBoard,single,this]
  refine ⟨_,_,i,?_,(add P p).1,?_,(add Q q).1,?_,(add P p).2,(add Q q).2⟩
  · intro e;apply n;funext j;exact Nat.add_right_cancel (congrFun e j)
  · rw [mass_add,mass_single];omega
  rw [mass_add,mass_single];omega

theorem nongate (l : loose (rooms K sz lo hi r) x) :
    0 < mass A (outer K r x) ∧ mass A (outer K r x) < k ∧ mass A (outer K r x) ≠ s := by
  have t := outside K r x
  have q : mass A (outer K r x) ≤ mass A (K.set x) := mass_mono A (fun i => Nat.sub_le _ _)
  rw [K.size] at q
  have no : ¬ G.adj r x := fun a => l.2 x (.inl ⟨a,rfl⟩)
  rw [gate_iff K] at no
  refine ⟨?_,by omega,?_⟩
  · apply Nat.lt_of_not_ge;intro h
    have b : leBoard (K.set x) (K.set r) := by
      intro i;have u := le_total_of_mem (f:=outer K r x) (A.complete i)
      change outer K r x i ≤ mass A _ at u;have := Nat.le_trans u h;unfold outer at this;omega
    exact l.1 (K.inj _ _ (funext (total_tight (G:=A) b (by rw [K.size,K.size];omega))))
  intro m
  obtain ⟨g,_,b,c⟩ := realize K (x:=r) (r:=x) (B:=available K r x)
    (fun _ => Nat.le_refl _) (by omega)
  exact l.2 g (.inr ⟨b,c,m⟩)

def reachGate (L : Rooms G r) (g x : V) := G.adj r g ∧ ∃ y, inside L g y ∧ G.adj x y

include two odd in
theorem pair_for (l : loose (rooms K sz lo hi r) x) :
    ∃ g h, g ≠ h ∧ ¬together K r g h ∧ reachGate (rooms K sz lo hi r) g x ∧
      reachGate (rooms K sz lo hi r) h x := by
  obtain ⟨p,q,u⟩ := nongate K sz lo hi l
  have t := outside K r x
  by_cases a : mass A (outer K r x)<s
  · obtain ⟨g,h,n,⟨b,c⟩,d,e⟩ := alternatives K (x:=r) (r:=x) (by omega) (by omega)
    refine ⟨g,h,n,?_,⟨b,g,.inl ⟨b,rfl⟩,c⟩,d,h,.inl ⟨d,rfl⟩,e⟩
    intro v;obtain ⟨i,w⟩ := positive_site p
    have := (K.edge _ _).mp c i;have := (K.edge _ _).mp e i;have := K.bit x i
    have := v.2.2 i;unfold outer at w;omega
  have dest (D : Board U) (sub : leBoard D (available K r x)) (m : mass A D=s) :
      ∃ g, available K r g=D ∧ reachGate (rooms K sz lo hi r) g x := by
    obtain ⟨g,b,e⟩ := gate_of K sz (r:=r) (D:=D) (by
      intro i;have z := sub i;unfold available at z;dsimp;omega) m
    have := inner_mass K r x
    obtain ⟨B,j,w⟩ := trim_board A (outer K x r) (k-s) (by omega)
    obtain ⟨y,_,f,o⟩ := destination K sz lo hi b (e.symm ▸ sub : leBoard (available K r g)
      (available K r x)) j w
    exact ⟨g,e,b,y,.inr f,o⟩
  obtain ⟨D,E,i,n,b,c,d,e,j,w⟩ := meetParts (A:=A) (B:=available K r x)
    (by omega) two (bits_avail K)
  obtain ⟨g,v,m⟩ := dest _ b c
  obtain ⟨h,f,o⟩ := dest _ d e
  refine ⟨g,h,fun eq => n (v.symm.trans (eq.symm ▸ f)),?_,m,o⟩
  intro z;have := z.2.2 i
  rw [←v] at j;rw [←f] at w;unfold available at w j;omega

include sz lo in
theorem separated (a : G.adj r g) : ¬together K r g g := by
  intro q
  have := omit_size K sz a
  have : mass A (available K r g)=0 :=
    total_zero_of_all_zero (by intro i _;have := q.2.2 i;unfold available;omega)
  omega

include two odd in
theorem marking (r : V) : ∃ T : Marks (rooms K sz lo hi r),
    ∀ g h, together K r g h → apart T g h := by
  let L := rooms K sz lo hi r
  have f (x) (l : loose L x) := pair_for K sz lo hi two odd l
  let P (x) (l : loose L x) := Classical.choose (f x l)
  let Q (x) (l : loose L x) := Classical.choose (Classical.choose_spec (f x l))
  have e (x) (l : loose L x) :
      P x l ≠ Q x l ∧ ¬together K r (P x l) (Q x l) ∧
        reachGate L (P x l) x ∧ reachGate L (Q x l) x :=
    Classical.choose_spec (Classical.choose_spec (f x l))
  let tag := fun g x => ∃ l : loose L x, g=P x l ∨ g=Q x l
  have val {g x} (a : tag g x) : G.adj r g ∧ loose L x ∧ ∃ y, inside L g y ∧ G.adj x y := by
    obtain ⟨l,rfl|rfl⟩ := a
    · exact ⟨(e x l).2.2.1.1,l,(e x l).2.2.1.2⟩
    exact ⟨(e x l).2.2.2.1,l,(e x l).2.2.2.2⟩
  refine ⟨⟨tag,val,fun x l => ⟨P x l,Q x l,(e x l).1,⟨l,.inl rfl⟩,⟨l,.inr rfl⟩⟩⟩,?_⟩
  intro g h a
  have n : g ≠ h := by rintro rfl;exact separated K sz lo a.1 a
  refine ⟨n,?_⟩
  intro x b c;obtain ⟨l,d⟩ := b;obtain ⟨_,j⟩ := c
  rcases d with rfl|rfl <;> rcases j with rfl|rfl
  · exact n rfl
  · exact (e x l).2.1 a
  · exact (e x l).2.1 (reversePair K a)
  exact n rfl
end Prepub.Paired
