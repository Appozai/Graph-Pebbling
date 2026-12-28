import BridgeSweep
open GraphPebbling.Core Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r g h x y z : V} {C D : Board V} {L : Rooms G r}

noncomputable def flag (p : Prop) := if p then 1 else 0

structure Bridges {G : Graph V} {r : V} {L : Rooms G r} (T : Marks L) where
  linkAt : V → V → Prop
  d : Nat
  pos : 0 < d
  sym : ∀ {i j}, linkAt i j → linkAt j i
  row : ∀ i, G.adj r i → mass G (fun j => flag (linkAt i j))=d
  valid : ∀ {g h}, linkAt g h → G.adj r g ∧ G.adj r h ∧ apart T g h
  via : V → V → V → Prop
  free : ∀ {g h z}, via g h z → loose L z
  rev : ∀ {g h z}, via g h z → via h g z
  cross : ∀ {g h x}, linkAt g h → L.site g x →
    ∃ y z, L.site h y ∧ via g h z ∧ G.adj x z ∧ G.adj z y
  narrow : ∀ {g h i z}, via g h z → via g i z → h=i
  cover : ∀ {g h z}, via g h z → ∃ i, G.adj r i ∧ ∀ a b, via a b z → linkAt i a

variable {T : Marks L} (M : Bridges T)
noncomputable def missBit (L : Rooms G r) (C : Board V) (z : V) :=
  flag (loose L z ∧ C z%2=0)
noncomputable def fee (C : Board V) (g h : V) :=
  mass G (fun z => flag (M.via g h z)*missBit L C z)

theorem compare_fee (bad : Miss G C r) (a : M.linkAt g h) :
    countAt T C g + countAt T C h ≤ quota L g + quota L h + 2*fee M C g h := by
  obtain ⟨p,q,u⟩ := M.valid a
  obtain ⟨D,d,i,j,m⟩ := sweep_two T bad u
  obtain ⟨b,_⟩ := normal L d p
  obtain ⟨c,_⟩ := normal L d q
  by_cases e : fee M C g h=0
  · have ok (z) (t : M.via g h z) : 1 ≤ D z := by
      have l := M.free t
      have o := m z l
      apply Nat.le_of_not_gt;intro f
      have k := le_total_of_mem (f:=fun z => flag (M.via g h z)*missBit L C z) (G.complete z)
      change flag (M.via g h z)*missBit L C z ≤ fee M C g h at k
      simp [e,missBit,flag,t,l,show C z%2=0 by omega] at k
    have v : way L D g h := by
      intro x t;obtain ⟨y,z,j',w,s,f⟩ := M.cross a t
      exact ⟨y,z,j',M.free w,s,f,ok z w⟩
    have w : way L D h g := by
      intro x t;obtain ⟨y,z,j',w,s,f⟩ := M.cross (M.sym a) t
      exact ⟨y,z,j',M.free w,s,f,ok z (M.rev w)⟩
    have := below d p q u.1 v w;have := below d q p (Ne.symm u.1) w v;omega
  omega

theorem appearances (z : V) :
    mass G (fun g => mass G (fun h => flag (M.via g h z))) ≤ M.d := by
  by_cases t : ∃ g h, M.via g h z
  · obtain ⟨g,h,u⟩ := t
    obtain ⟨i,a,b⟩ := M.cover u
    rw [←M.row i a]
    apply mass_mono;intro x;dsimp only
    by_cases p : ∃ y,M.via x y z
    · obtain ⟨y,w⟩ := p
      rw [show (fun h => flag (M.via x h z))=single y 1 by
        funext j;by_cases q : j=y
        · subst j;simp [flag,w,single]
        simp [flag,single,q,show ¬M.via x j z from fun e => q (M.narrow e w)],mass_single]
      simp [flag,b x y w]
    rw [show mass G (fun h => flag (M.via x h z))=0 from
      total_zero_of_all_zero (by intro h _;simp [flag,show ¬M.via x h z from fun e => p ⟨h,e⟩])]
    omega
  have m (g h) : ¬M.via g h z := fun q => t ⟨g,h,q⟩
  have e : mass G (fun g => mass G (fun h => flag (M.via g h z)))=0 := by
    apply total_zero_of_all_zero;intro g _
    apply total_zero_of_all_zero;intro h _;simp [flag,m g h]
  omega

theorem fees (C : Board V) :
    mass G (fun g => mass G (fee M C g)) ≤ M.d * mass G (missBit L C) := by
  have q (g) : mass G (fee M C g)=
      mass G (fun z => mass G (fun h => flag (M.via g h z)*missBit L C z)) :=
    swap_sums G (fun h z => flag (M.via g h z)*missBit L C z)
  simp only [q]
  rw [swap_sums G (fun g z => mass G (fun h => flag (M.via g h z)*missBit L C z))]
  unfold mass;rw [←total_scale_left]
  apply total_le_total;intro z _
  by_cases f : loose L z ∧ C z%2=0
  · simpa only [missBit,flag,ite_eq_left f,Nat.mul_one,mass] using
      (show mass G (fun g => mass G (fun h => flag (M.via g h z)*missBit L C z)) ≤ M.d*missBit L C z
        by simp only [show missBit L C z=1 by simp [missBit,flag,f],Nat.mul_one];exact appearances M z)
  simp only [missBit,flag,ite_eq_right f,Nat.mul_zero]
  exact Nat.le_of_eq (total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => rfl)))
end Prepub.Paired
