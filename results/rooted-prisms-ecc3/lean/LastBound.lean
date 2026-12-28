import LastCount
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism Prepub.Ten
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.Last
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B C : Board V} {x y z u v w g : V} {c : Connected G}

theorem terminal (h : Blocked L C) (x u : V) (a : ∀ i, L.d i=3 → C i≤1)
    (b : ∀ i, near L x 2 i → i≠u → C i=0) :
    value L C + count G (near L x 2) ≤
      num L 1+num L 2+4*num L 3+count G (site L C)+fee L x := by
  classical
  have t : value L C + count G (near L x 2) ≤ mass G (layer L C 1)+
      num L 2+4*num L 3+2*count G (site L C)+fee L x := by
    rw [show fee L x=mass G (single u (fee L x)) from (mass_single _ _ _).symm]
    unfold value num count mass; rw [←total_scale_left,←total_scale_left]; simp only [←total_add]
    apply total_le_total; intro i _
    by_cases j : L.d i=2
    · by_cases s : near L x 2 i
      · by_cases t : i=u
        · subst i; have := pilecap h u; rw [j] at this
          simp [tally,mark,layer,j,site,s,single,fee,s.1]; split <;> omega
        simp [tally,mark,layer,j,s,b i s t]; omega
      have := pilecap h i; rw [j] at this
      simp [tally,mark,layer,j,site,s]; split <;> omega
    have z : ¬near L x 2 i := fun t => j t.2.2
    by_cases d : L.d i=3
    · have := a _ d; simp [tally,mark,layer,d,z]; omega
    by_cases k : L.d i=1
    · simp [tally,mark,layer,k,z]; omega
    have v : L.d i=0 := by have := L.bound i; omega
    have := pilecap h i; rw [v] at this
    simp [tally,mark,v,z]; omega
  have w : mass G (layer L C 1)+count G (site L C)≤num L 1 := (caps h).gate_sum
  omega

theorem neighbors (h : Under L B 9) (a : maxed L B x) (t : near L x 3 y) : B y≤1 := by
  apply Nat.le_of_not_gt; intro k
  obtain ⟨D,p,q⟩ := meet (show Delivers G (single x 7) x 7 from ⟨_,.refl _,by simp [single]⟩)
    (parcel (G.symm t.2.1) 1)
  obtain ⟨E,s,j⟩ := delivers_of_walkLen G (B:=D) (k:=1) (L.walks x) (by rw [a.1]; omega)
  apply h (addBoard (single x 7) (single y (2*1))) _
    (by rw [price_add,price_single,price_single]; simp [cost3,a.1,t.2.2]) ⟨_,reach_trans p s,j⟩
  intro i; by_cases v : i=x
  · subst i; simp [addBoard,single,ne t.2.1,a.2]
  by_cases w : i=y
  · subst i; simp [addBoard,single,v]; omega
  simp [addBoard,single,v,w]

theorem bound (l : Lip L) (h : Blocked L B) (c : Connected G) (x : V)
    (dx : L.d x=0 ∨ maxed L B x) (b : ∀ i, near L x 3 i → B i≤1)
    (lo : 10≤piRooted G c r 1) (hi : piRooted G c r 1≤11)
    (m : 2*piRooted G c r 1≤mass G B+2)
    (d : 7+num L 3 ≤ piRooted G c r 1) :
    piRooted G c r 1=11 ∧ 0<count G (maxed L B) ∧ L.d x≠3 := by
  obtain ⟨C,u,s,t,a,k⟩ := clear_last h x dx
  have q := terminal s x u a k
  have j := give h x b
  have f := few l h c lo hi
  have r := piRooted_ge_order G c r
  obtain ⟨z,v,w⟩ := (caps s).room
  have p := SmallPrice.sub (T:=maxed L B) (U:=high L B) G
    (fun i e => ⟨e.1,by rw [e.2]; decide⟩)
  by_cases y : L.d x=3
  · have := border l c y
    simp [fee,y] at q
    omega
  simp [fee,y] at q; omega

theorem donor (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (lo : 10≤piRooted G con r 1) (hi : piRooted G con r 1≤11)
    (B : Board V) (m : 2*piRooted G con r 1≤mass G B+2) : Delivers G B r 2 := by
  apply Classical.byContradiction; intro no
  obtain ⟨L,_,lip⟩ := build r d c
  have l : Lip L := lip
  have h : Under L B (piRooted G con r 1-2) := by
    intro A s p w
    have k := EccTwo.cheap_forbidden con no A s w
    have v : mass G A ≤ price3 L A := by
      apply mass_mono; intro i
      have j : 1≤cost3 L i := Nat.pow_pos (by decide)
      exact Nat.le_mul_of_pos_left _ j
    omega
  have u : Blocked L B := fun A s p => h A s (by omega)
  have t : 7+num L 3 ≤ piRooted G con r 1 := by
    by_cases k : 0<num L 3
    · obtain ⟨x,j⟩ := (positive G (fun i => L.d i=3)).mp k
      exact depth l con j
    omega
  obtain ⟨p,k,_⟩ := bound l u con r (Or.inl L.zero)
    (fun _ j => by have := j.1; have := L.zero; omega) lo hi m t
  obtain ⟨x,b⟩ := (positive _ _).mp k
  have f : Under L B 9 := by rw [p] at h; exact h
  exact (bound l u con x (Or.inr b) (fun _ v => neighbors f b v) lo hi m t).2.2 b.1
end Prepub.Last
