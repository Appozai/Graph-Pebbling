import FixedProducts
open GraphPebbling.Core GraphPebbling.PaperE
namespace Prepub.Demand
variable {V W : Type} {G : Graph V} {H : Graph W} [DecidableEq V] [DecidableEq W]
    {D E : Nat}

def dot : Graph Unit where
  verts := [()]
  nodup := by simp
  complete := by intro x;cases x;simp
  adj := fun _ _ => False
  irrefl := fun _ e => e
  symm := fun e => e

theorem dot_connected : Connected dot := by
  intro x y; cases x; cases y; exact ⟨0,.refl _⟩

theorem dot_diam : HasDiam dot 0 := by
  refine ⟨?_,(),(),.refl _,fun _ _ => Nat.zero_le _⟩
  intro x y; cases x; cases y; exact ⟨0,Nat.zero_le _,.refl _⟩

theorem dot_upper (j : Nat) : piK dot dot_connected j ≤ j*2^0+0 := by
  apply piK_le_of_upper
  intro x C m
  cases x
  exact ⟨C,.refl _,by simpa [mass,dot] using m⟩

theorem interval_sufficient (g : Connected G) (dg : HasDiam G D) (h : Intervals g D) :
    ∃ M, ∀ k, M ≤ k → piK G g k = k*2^D := by
  obtain ⟨M,u⟩ := interval_tail dot_connected g dot_diam dg
    (N:=0) (c:=0) (fun j _ => dot_upper j) h
  have cov : IsWeakCover (Cart dot G) G Prod.snd := by
    refine ⟨fun w => ⟨((),w),rfl⟩,?_⟩
    intro p q a; rcases a with ⟨_,e⟩|⟨e,_⟩
    · exact .inr e
    · exact .inl e
  refine ⟨M,?_⟩
  intro k l
  have w := piK_le_of_upper _ g k (thm_weakCover_global_upper cov
    (piK_spec _ (Cart_connected dot_connected g) k).1)
  exact Nat.le_antisymm (Nat.le_trans w (by simpa using u k l)) (stack_floor g dg k)

theorem tight_iff (g : Connected G) (dg : HasDiam G D) :
    (∃ s, 1 ≤ s ∧ piK G g s = s*2^D) ↔ Intervals g D := by
  constructor
  · rintro ⟨s,p,t⟩
    exact interval_necessary g dg p (Nat.le_of_eq t)
  intro h
  obtain ⟨M,u⟩ := interval_sufficient g dg h
  exact ⟨M+1,by omega,u _ (by omega)⟩

theorem eventually_tight_iff (g : Connected G) (dg : HasDiam G D) :
    (∃ M, ∀ k, M ≤ k → piK G g k = k*2^D) ↔ Intervals g D := by
  refine ⟨?_,interval_sufficient g dg⟩
  rintro ⟨M,u⟩
  exact (tight_iff g dg).mp ⟨M+1,by omega,u _ (by omega)⟩

omit [DecidableEq V] [DecidableEq W] in
theorem product_intervals (g : Connected G) (h : Connected H)
    (dg : HasDiam G D) (dh : HasDiam H E) :
    Intervals (Cart_connected g h) (D+E) ↔ Intervals g D ∧ Intervals h E := by
  constructor
  · intro p
    obtain ⟨x,a,xa⟩ := dg.2
    obtain ⟨z,b,zb⟩ := dh.2
    have i := dist_eq g xa
    have j := dist_eq h zb
    constructor
    · intro y v far u
      have w := p (y,z) (v,b) (by simp only [cart_dist g h,far,j]) (u,z)
      simp only [cart_dist g h,diagonal,Nat.add_zero,j] at w
      omega
    · intro y v far u
      have w := p (x,y) (a,v) (by simp only [cart_dist g h,i,far]) (x,u)
      simp only [cart_dist g h,diagonal,Nat.zero_add,i] at w
      omega
  rintro ⟨p,q⟩ x a far y
  rw [cart_dist g h] at far
  have e := bounded g dg x.1 a.1
  have f := bounded h dh x.2 a.2
  have l := p x.1 a.1 (by omega) y.1
  have r := q x.2 a.2 (by omega) y.2
  rw [cart_dist g h,cart_dist g h];omega

theorem product_tight_iff (g : Connected G) (h : Connected H)
    (dg : HasDiam G D) (dh : HasDiam H E) :
    (∃ s, 1 ≤ s ∧ piK (Cart G H) (Cart_connected g h) s = s*2^(D+E)) ↔
      (∃ s, 1 ≤ s ∧ piK G g s = s*2^D) ∧ (∃ t, 1 ≤ t ∧ piK H h t = t*2^E) := by
  rw [tight_iff (Cart_connected g h) (cart_diam g h dg dh),tight_iff g dg,tight_iff h dh]
  exact product_intervals g h dg dh

end Prepub.Demand
