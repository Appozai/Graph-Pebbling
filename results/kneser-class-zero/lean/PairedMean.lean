import PairedCross
open GraphPebbling.Core Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
variable {V : Type} [DecidableEq V] {G : Graph V} {r g h x y : V} {C D : Board V}

structure Mix {G : Graph V} {r : V} (L : Rooms G r) where
  weight : V → Board V
  d : Nat
  pos : 0 < d
  sym : ∀ i j, weight i j=weight j i
  row : ∀ i, G.adj r i → mass G (weight i)=d
  use : ∀ i j, weight i j ≠ 0 → G.adj r i ∧ G.adj r j ∧ Linked L i j

variable {L : Rooms G r} (M : Mix L)

omit [DecidableEq V] in
theorem weighted (f : Board V) (u : ∀ i, ¬G.adj r i → f i=0) :
    mass G (fun i => mass G (fun j => M.weight i j * (f i+f j))) =
    M.d*mass G f + M.d*mass G f := by
  have row (i : V) : mass G (fun j => M.weight i j * f i) = M.d * f i := by
    by_cases q : G.adj r i
    · rw [←M.row i q]
      unfold mass;rw [Nat.mul_comm (total _ _),←total_scale_left]
      apply total_congr;intro j _;exact Nat.mul_comm _ _
    simp only [u i q,Nat.mul_zero]
    exact total_zero_of_all_zero (fun _ _ => rfl)
  have eq : (fun i => mass G (fun j => M.weight i j * (f i + f j))) =
      addBoard (fun i => M.d*f i) (fun i => mass G (fun j => M.weight j i * f j)) := by
    funext i
    rw [show (fun j => M.weight i j * (f i+f j)) =
        addBoard (fun j => M.weight i j * f i) (fun j => M.weight j i * f j)
        by funext j; simp only [addBoard,Nat.mul_add,M.sym j i],mass_add,row]
    rfl
  rw [eq,mass_add,swap_sums G (fun i j => M.weight j i*f j)]
  simp only [row]; simp only [mass,total_scale_left]

include M in
theorem mean (bad : Miss G C r) : mass G (score L C) ≤ mass G (quota L) := by
  have a (g) (q : ¬G.adj r g) : score L C g = 0 := by
    apply total_zero_of_all_zero;intro x _
    have n : ¬inside L g x := fun v => q (owner L v)
    have b : ¬sends L g x := fun v => q v.1
    simp [point,n,b]
  have b (g) (q : ¬G.adj r g) : quota L g=0 := by
    apply total_zero_of_all_zero;intro x _
    exact ite_eq_right (show ¬inside L g x from fun v => q (owner L v))
  have e : M.d*mass G (score L C) + M.d*mass G (score L C) ≤
      M.d*mass G (quota L) + M.d*mass G (quota L) := by
    rw [←weighted M _ a,←weighted M _ b]
    apply total_le_total;intro i _;apply total_le_total;intro j _
    by_cases z : M.weight i j=0
    · simp [z]
    obtain ⟨s,t,l⟩ := M.use i j z
    exact Nat.mul_le_mul_left _ (cross_bound L bad s t l)
  exact Nat.le_of_mul_le_mul_left (a:=mass G (score L C)) (b:=mass G (quota L))
    (by omega : M.d * mass G (score L C) ≤ M.d * mass G (quota L)) M.pos

noncomputable def freeCount (L : Rooms G r) (x : V) := if loose L x then 1 else 0

omit [DecidableEq V] in
theorem no_root (L : Rooms G r) (g : V) : ¬inside L g r := by
  rintro (⟨b,q⟩|b)
  · subst g;exact G.irrefl _ b
  exact (L.valid b).2.2.1 rfl

theorem account (L : Rooms G r) :
    mass G (quota L) + mass G (freeCount L) + 1 = G.order := by
  rw [←mass_single G r 1]
  unfold quota stock
  rw [swap_sums G (fun g x => if inside L g x then 1 else 0)]
  have t : G.order=mass G (fun _ => 1) := by unfold Graph.order mass;rw [total_const,Nat.mul_one]
  rw [t];unfold mass;rw [←total_add,←total_add]
  apply total_congr;intro x _
  by_cases z : x=r
  · subst x
    have q : total G.verts (fun i => if inside L i r then 1 else 0)=0 :=
      total_zero_of_all_zero (by intro i _;simp [no_root])
    simp [q,freeCount,loose,single]
  by_cases u : ∃ i, inside L i x
  · obtain ⟨i,v⟩ := u
    have eq : (fun j => if inside L j x then 1 else 0) = single i 1 := by
      funext j
      by_cases l : j=i
      · subst j;simp [single,v]
      simp [single,l,show ¬inside L j x from fun b => l (only L b v)]
    have n : ¬loose L x := fun k => k.2 i v
    have a := mass_single G i 1;unfold mass at a
    rw [eq,a];simp [single,z,freeCount,n]
  have v (i) : ¬inside L i x := fun t => u ⟨i,t⟩
  have q : total G.verts (fun i => if inside L i x then 1 else 0)=0 :=
    total_zero_of_all_zero (by intro i _;simp [v i])
  simp [q,freeCount,single,z,show loose L x from ⟨z,v⟩]

theorem dominate (s : Serving L) (bad : Miss G C r) :
    mass G C ≤ mass G (score L C) + mass G (freeCount L) := by
  unfold score;rw [swap_sums G (fun g x => point L g x (C x))]
  rw [←mass_add];apply mass_mono; intro x
  change C x ≤ mass G (fun i => point L i x (C x)) + freeCount L x
  by_cases t : x=r
  · subst x;rw [zero bad];omega
  rcases s x t with ⟨i,u⟩|⟨i,j,n,u,v⟩
  · have l := le_total_of_mem (f:=fun g => point L g x (C x)) (G.complete i)
    change point L i x (C x) ≤ mass G _ at l
    rw [show point L i x (C x)=C x by simp [point,u]] at l;omega
  have p : leBoard (addBoard (single i (C x/2)) (single j (C x/2)))
      (fun g => point L g x (C x)) := by
    intro z;by_cases a : z=i
    · subst z;simp [point,u,u.2.1.2 i,addBoard,single,n]
    by_cases b : z=j
    · subst z;simp [point,v,v.2.1.2 j,addBoard,single,a]
    simp [addBoard,single,a,b]
  have w := mass_mono G p;rw [mass_add,mass_single,mass_single] at w
  rw [show freeCount L x=1 by simp [freeCount,u.2.1]];omega

include M in
theorem paired_price (s : Serving L) : HasRootedUpper G r 1 G.order := by
  intro C m;apply Classical.byContradiction;intro no
  have := dominate s (C:=C) no;have := mean M (C:=C) no;have := account L;omega
end Prepub.Paired
