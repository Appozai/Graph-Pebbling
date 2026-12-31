import CrossResult
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms Prepub.Demand
variable {A C : V → Prop} {m a : Nat}

def N (G : Graph V) (x v : V) := v=x ∨ G.adj x v

theorem regular (tr : TransitiveAt G r) (x : V) : sites G (N G x) = width G r := by
  obtain ⟨e,er⟩ := tr x
  unfold width
  rw [← er]
  have eq : N G x = pre e (fun v => v=e.toFun x ∨ G.adj (e.toFun x) v) := by
    funext v
    apply propext
    refine ⟨fun a => a.imp (congrArg _) e.map_adj,?_⟩
    rintro (a|b)
    · have i := congrArg e.invFun a
      rw [e.left_inv,e.left_inv] at i
      exact .inl i
    have i := e.inv_adj b
    rw [e.left_inv,e.left_inv] at i
    exact .inr i
  rw [eq,pre_sites]

theorem whole {X Y : V → Prop} (f : Best G m a) (s : Atom G m a A C) (t : Atom G m a X Y)
    (ax : A x) (cx : ¬ Y x) : ∀ v, A v → ¬ Y v := by
  by_cases hx : X x
  · exact fun v av => t.dis v (inside f s t.toSep t.sum (f.lower t.toSep.swap (by rw [Nat.add_comm,t.sum])) ax hx v av)
  exact fun v av => (TenAtoms.block f s t ax ⟨hx,cx⟩ v av).2

theorem cloud_size (s : Atom G m a A C) :
    sites G (fun v => ¬ C v) + m = G.order + a := by
  classical
  have eq : sites G (fun v => ¬ C v) + sites G C = G.order := by
    rw [← total_one (G:=G)]
    unfold sites
    rw [← total_add]
    apply total_congr
    intro v _
    by_cases e : C v <;> simp [e]
  have := s.sum
  have := s.small
  omega

theorem frequent (tr : TransitiveAt G r) (f : Best G m a) (s : Atom G m a A C)
    (ax : A x) (ex : G.adj u x) :
    width G r + m ≤ G.order + sites G (fun v => A v ∧ N G u v) := by
  obtain ⟨X,Y,t,hu⟩ := through tr s u
  have cy : ¬ Y x := fun h => (t.apart u x hu h).2 ex
  have cover : sites G (fun v => A v ∨ N G u v) ≤ sites G (fun v => ¬ Y v) := by
    apply sites_mono
    rintro v (e|e|e)
    · exact whole f s t ax cy v e
    · subst v; exact t.dis u hu
    exact fun y => (t.apart u v hu y).2 e
  have h := ie G A (N G u)
  rw [regular tr,s.small] at h
  have := cloud_size t
  omega

theorem narrow (tr : TransitiveAt G r) (thin : ¬ Wide G r) (f : Best G m a) (t : Atom G m a A C) :
    2 * (width G r + m) ≤ 2 * G.order + a + 1 := by
  classical
  obtain ⟨u,j⟩ := Classical.not_forall.mp thin
  have mid : Mid G r u := Classical.byContradiction fun b => j fun h => (b h).elim
  obtain ⟨b,hb⟩ := Classical.not_forall.mp (show ¬ ∀ v, ∃ y, G.adj u y ∧ G.adj y r ∧ y ≠ v from
    fun a => j fun _ => a)
  obtain ⟨w,e,n⟩ := mid.2.2
  obtain ⟨S,T,i,sw⟩ := through tr t w
  have l := frequent tr f i sw e
  have j' := frequent tr f i sw (G.symm n)
  let U := fun v => S v ∧ N G u v
  let Q := fun v => S v ∧ N G r v
  have union : sites G (fun v => U v ∨ Q v) ≤ sites G S :=
    sites_mono fun _ h => h.elim And.left And.left
  have inter : sites G (fun v => U v ∧ Q v) ≤ 1 := by
    rw [← sites_eq (G:=G) b]
    apply sites_mono
    rintro v ⟨⟨_,k⟩,⟨_,z⟩⟩
    rcases k with i | i <;> rcases z with y | y
    · exact (mid.1 (i.symm.trans y)).elim
    · exact (mid.2.1 (i ▸ G.symm y)).elim
    · exact (mid.2.1 (y ▸ i)).elim
    exact Classical.byContradiction fun bad => hb ⟨v,i,G.symm y,bad⟩
  have q := ie G U Q
  change width G r + m ≤ G.order + sites G U at l
  change width G r + m ≤ G.order + sites G Q at j'
  have := i.small
  omega

/-- If a transitive graph has a two-step path with just one common neighbor,
its connectivity is at least (4(d+1)−2)/5. -/
theorem barrier (c : Connected G) (tr : TransitiveAt G r) (thin : ¬ Wide G r) (s : Sep G A C) :
    4 * width G r ≤ 5 * sites G (gap A C) + 2 := by
  obtain ⟨m,a,f,X,Y,t⟩ := choose s
  have := narrow tr thin f t
  have := twice c tr f t
  have := size_gap s
  have := f.upper s
  omega

theorem width_or_wide (c : Connected G) (tr : TransitiveAt G r) (thin : ¬ Wide G r)
    {k : Nat} (n : k+1 ≤ G.order) (l : 5*k ≤ 4*width G r+2) : IsKConnected G k := by
  refine ⟨n,?_⟩
  intro S len u v hu hv
  apply Classical.byContradiction
  intro bad
  let P : V → Prop := fun x => WalkAvoid G S u x
  let Q : V → Prop := fun x => x ∉ S ∧ ¬ P x
  have s : Sep G P Q := by
    refine ⟨⟨u,.refl hu⟩,⟨v,hv,bad⟩,?_⟩
    intro x y hx hy
    exact ⟨fun e => hy.2 (e ▸ hx),fun e =>
      hy.2 (walkAvoid_symm (.step hy.1 (G.symm e) (walkAvoid_symm hx)))⟩
  have h : sites G (gap P Q) ≤ sites G (fun x => x ∈ S) := sites_mono fun x hx =>
    Classical.byContradiction fun j => hx.2 ⟨j,hx.1⟩
  have := sites_list (G:=G) S
  have := barrier c tr thin s
  omega

theorem degree_thirteen (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (degree : 14 ≤ width G r) : HasGlobal2PP G c := by
  by_cases w : Wide G r
  · exact degree_six c tr d w (by omega)
  have j := width_le_order G r
  have k : IsKConnected G 11 := width_or_wide c tr w (by omega) (by omega)
  exact diameter_three c (all_centers tr d) k (by omega)
end TenCross
#print axioms TenCross.barrier
#print axioms TenCross.degree_thirteen
