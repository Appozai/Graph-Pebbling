import FarFour
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Far
set_option maxHeartbeats 2200000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}
  {x y z g u : V}

theorem singleton_price (d : Minimal G c r B) (p : 2 ≤ B x)
    (nf : ∀ y, Away G r y → ¬ Fast G r B y)
    (privateG : ∀ g, G.adj g r → ∀ y z, Away G r y → Away G r z →
      G.adj y g → G.adj z g → y=z) :
    mass G (gates G r B) + (far G r).length + 4 < piRooted G c r 1 := by
  classical
  have a := deep d p
  let T : Board V := fun y => if Away G r y then 1 else 0
  let A := addBoard (addBoard (gates G r B) T) (single x 4)
  have z : A r=0 := by simp [A,T,addBoard,single,gates,Ne.symm a.1.1,Away,G.irrefl]
  have val (v : V) (av : Away G r v) : A v = 1 + single x 4 v := by
    simp [A,T,addBoard,gates,av,av.2]
  have f : ¬Solves G A r := by
    apply blocked z; intro v e
    have m : A v=B v := by
      have n : v ≠ x := fun t => a.1.2 (t ▸ e)
      simp [A,T,addBoard,gates,e,away_gate e,single,n]
    by_cases touch : ∃ y, Away G r y ∧ G.adj y v
    · obtain ⟨y,h,t⟩ := touch
      have i : y≠x := fun q => a.2 ⟨_,q ▸ t,e⟩
      have b : B v=0 := by
        have := gate d e
        have : B v≠1 := fun j => nf y h ⟨_,t,e,j⟩
        omega
      let w := fun j => if j=y then lin 2 else round 1
      let F := atGate G r v 4 w
      refine ⟨F,?_,gate_rule e 4 w ?_ ?_⟩
      · have me : (fun j => energy (F j) (A j)) = addBoard (single x 4) (single y 2) := by
          funext j
          by_cases k : j=v
          · subst j; simp [F,atGate,m,b,energy,lin,addBoard,single,ne t |>.symm,
                show v≠x from fun q => a.1.2 (q ▸ e)]
          by_cases l : Away G r j
          · rw [val j l]
            by_cases s : j=x
            · subst j; simp [F,atGate,w,k,l,Ne.symm i,single,energy,round,addBoard]
            by_cases q : j=y
            · subst j; simp [F,atGate,w,k,l,single,energy,lin,addBoard,i]
            simp [F,atGate,w,k,l,single,energy,round,addBoard,s,q]
          have jx : j≠x := fun q => l (q ▸ a.1)
          have jy : j≠y := fun q => l (q ▸ h)
          simp [F,atGate,w,k,l,single,energy,lin,addBoard,jx,jy]
        unfold totalE; rw [me,mass_add,mass_single,mass_single]
        simp [F,atGate,lin]
      · intro j k _ _ _; unfold w; split <;> split <;> decide
      · intro j aj f; simp [w,privateG v e j y aj h f t,lin]
    apply guard_stack A a.1 e 1 (fun _ => lin 0)
    · intros; decide
    · intro j k t; exact False.elim (touch ⟨j,k,t⟩)
    · intros; simp [energy,lin]
    simp [energy,lin,m]; have := gate d e; omega
  have u := piRooted_gt_of_fail G c r 1 f
  have l : mass G T=(far G r).length := by
    unfold T mass far; rw [filter_len_eq_total_prop]
  unfold A at u; rw [mass_add,mass_add,mass_single,l] at u; exact u

theorem not_five (d : Minimal G c r B) (len : (far G r).length ≤ 4)
    (five : P G B=5) : False := by
  obtain ⟨x,p⟩ := hot d
  have ax := (deep d p).1
  have k := eight d p (fun _ => cap2 d p)
  have sc := Scap G r B
  have s : S G r B=4 := by omega
  have tight : P G B+S G r B=9 := by omega
  have q := unique_sum d p tight
  have good (y : V) (a : Away G r y) := all_four len s a
  have nf (y : V) (a : Away G r y) := no_far_fast d p tight (by omega) a (good y a)
  have connected (y : V) (a : Away G r y) (n : y≠x) : G.adj x y ∧ Exit G r y := by
    obtain ⟨e,f⟩ := off_credit d p a n tight (nf y a)
    refine ⟨e,?_⟩
    rcases f with b|⟨u,j,m⟩
    · exact b
    by_cases ex : Exit G r y
    · exact ex
    exact False.elim (nf u (next_far a j ex) m)
  have price' := singleton_price d p nf
  have nonprivate : ∃ g y z, G.adj g r ∧ Away G r y ∧ Away G r z ∧
      G.adj y g ∧ G.adj z g ∧ y≠z := by
    apply Classical.byContradiction; intro no
    have t := price' (fun g e y z a b j l => Classical.byContradiction
      (fun n => no ⟨g,y,z,e,a,b,j,l,n⟩))
    have := budget d; have := score d; omega
  obtain ⟨g,y,z,e,a,b,j,l,n⟩ := nonprivate
  have yx : y≠x := fun t => (deep d p).2 ⟨_,t ▸ j,e⟩
  have zx : z≠x := fun t => (deep d p).2 ⟨_,t ▸ l,e⟩
  obtain ⟨u,au,xu,yu,zu⟩ := fourth (by omega) ax a b (Ne.symm yx) (Ne.symm zx) n
  obtain ⟨xu',v,uv,vr⟩ := connected u au (Ne.symm xu)
  have w1 := via (parcel (connected y a yx).1 1) j 1 1 (by decide)
  have w2 := via (parcel (connected z b zx).1 1) l 1 1 (by decide)
  have w3 := send (meet w1 w2) e (k:=1) (by decide)
  have w4 := send (via (parcel xu' 3) uv 1 2 (by decide)) vr (k:=1) (by decide)
  apply d.fail.1
  apply delivers_mono G _ (meet w3 w4)
  intro v
  by_cases t : v=x
  · subst v; simp [addBoard,single,Ne.symm yx,Ne.symm zx,xu]; omega
  by_cases i : v=y
  · subst v; simp [addBoard,single,t,n,yu,good _ a]
  by_cases o : v=z
  · subst v; simp [addBoard,single,t,i,zu,good _ b]
  by_cases f : v=u
  · subst v; simp [addBoard,single,t,i,o,good _ au]
  simp [addBoard,single,t,i,o,f]
#print axioms not_five
end Prepub.Far
