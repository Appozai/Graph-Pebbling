import PairedSets
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

variable (sz : A.order=2*k+s) (lo : 1 ≤ s) (hi : s < k) (wide : k ≤ 2*s)

theorem inner_mass (r x : V) : mass A (outer K x r)=mass A (outer K r x) :=
  diff_eq (by rw [K.size,K.size])

theorem destination {B : Board U} (a : G.adj r g)
    (d : leBoard (available K r g) (available K r x))
    (sub : leBoard B (outer K x r)) (m : mass A B=k-s) :
    ∃ y, K.set y=addBoard (available K r g) B ∧
      (rooms K sz lo hi r).site g y ∧ G.adj x y := by
  have u (i : U) : B i ≤ K.set r i-K.set x i := sub i
  have c : ∀ i, addBoard (available K r g) B i ≤ 1 := by
    intro i;have := u i;have := K.bit r i;unfold addBoard available;omega
  obtain ⟨y,e⟩ := K.full _ c (by rw [mass_add,omit_size K sz a,m];omega)
  refine ⟨y,e,⟨a,(K.edge _ _).mpr ?_,?_⟩,(K.edge _ _).mpr ?_⟩
  · intro i;rw [e];have := (K.edge _ _).mp a i;have := u i
    unfold addBoard available;omega
  · have eq : outer K r y=available K r g := by
      funext i;unfold outer;rw [e];have := u i;unfold addBoard available;omega
    rw [eq,omit_size K sz a]
  intro i;rw [e];have := K.bit r i;have := u i;have := d i;unfold available at this;unfold addBoard available;omega

include wide in
theorem dispatch {D : Board U} (z : loose (rooms K sz lo hi r) x)
    (a : s < mass A (outer K r x)) (sub : leBoard D (available K r x)) (m : mass A D=s) :
    ∃ g, available K r g=D ∧ sends (rooms K sz lo hi r) g x := by
  obtain ⟨g,b,e⟩ := gate_of K sz (r:=r) (D:=D) (by
    intro i;have q := sub i;unfold available at q;dsimp;omega) m
  have d : leBoard (available K r g) (available K r x) := e.symm ▸ sub
  have := inner_mass K r x
  obtain ⟨P,Q,n,l,u,j,w⟩ := two_parts (A:=A) (n:=k-s) (B:=outer K x r)
    (by omega) (by omega) (fun i => Nat.le_trans (Nat.sub_le _ _) (K.bit _ _))
  obtain ⟨y,t,v,o⟩ := destination K sz lo hi b d l u
  obtain ⟨y',t',v',o'⟩ := destination K sz lo hi b d j w
  refine ⟨g,e,b,z,.inr ⟨y,y',?_,v,v',o,o'⟩⟩
  rintro rfl
  apply n;funext i;exact Nat.add_left_cancel (congrFun (t.symm.trans t') i)

include wide in
theorem routes (r : V) : Serving (rooms K sz lo hi r) := by
  intro x n
  by_cases onSite : ∃ g, inside (rooms K sz lo hi r) g x
  · exact .inl onSite
  have z : loose (rooms K sz lo hi r) x := ⟨n,fun g t => onSite ⟨g,t⟩⟩
  have out := outside K r x
  have small : mass A (outer K r x) < k := by
    have q : mass A (outer K r x) ≤ mass A (K.set x) :=
      mass_mono A (fun i => Nat.sub_le _ _)
    rw [K.size] at q
    have no : ¬ G.adj r x := fun a => onSite ⟨x,.inl ⟨a,rfl⟩⟩
    rw [gate_iff K] at no;omega
  by_cases e : mass A (outer K r x)=s
  · obtain ⟨g,_,b,c⟩ := realize K (x:=r) (r:=x) (B:=available K r x)
      (fun _ => Nat.le_refl _) (by omega)
    exact .inl ⟨g,.inr ⟨b,c,e⟩⟩
  right
  by_cases a : mass A (outer K r x)<s
  · obtain ⟨g,h,t,⟨b,c⟩,d,f⟩ := alternatives K (x:=r) (r:=x) (by omega) (by omega)
    exact ⟨g,h,t,⟨b,z,.inl c⟩,d,z,.inl f⟩
  obtain ⟨D,E,t,u,v,j,w⟩ := two_parts (A:=A) (B:=available K r x) lo (by omega) (bits_avail K)
  obtain ⟨g,b,c⟩ := dispatch K sz lo hi wide z (by omega) u v
  obtain ⟨h,d,f⟩ := dispatch K sz lo hi wide z (by omega) j w
  exact ⟨g,h,fun i => t (b.symm.trans (i.symm ▸ d)),c,f⟩

def together (r g h : V) :=
  G.adj r g ∧ G.adj r h ∧ ∀ i, 1 ≤ K.set r i + K.set g i + K.set h i

theorem reversePair (q : together K r g h) : together K r h g :=
  ⟨q.2.1,q.1,fun i => by have := q.2.2 i;omega⟩

include wide in
theorem crossTo (q : together K r g h) (t : (rooms K sz lo hi r).site g x) :
    ∃ y, (rooms K sz lo hi r).site h y ∧ G.adj x y := by
  obtain ⟨_,b,m⟩ := t
  have d : leBoard (available K r h) (available K r x) := by
    intro i;have := q.2.2 i;have := (K.edge _ _).mp b i;unfold available;omega
  have := inner_mass K r x
  obtain ⟨B,a,j⟩ := trim_board A (outer K x r) (k-s) (by omega)
  obtain ⟨y,_,p⟩ := destination K sz lo hi q.2.1 d a j
  exact ⟨y,p⟩

include wide in
theorem link (q : together K r g h) : Linked (rooms K sz lo hi r) g h := by
  refine ⟨?_,fun _ => crossTo K sz lo hi wide q,fun _ => crossTo K sz lo hi wide (reversePair K q)⟩
  rintro rfl
  have := omit_size K sz q.1
  have : mass A (available K r g)=0 :=
    total_zero_of_all_zero (by intro i _;have := q.2.2 i;unfold available;omega)
  omega
end Prepub.Paired
