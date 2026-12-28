import FarGuard
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Far
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}

theorem stack (d : Minimal G c r B) {x : V} (a : Away G r x)
    (L : Board V) (M Q j : Nat) (factor : M=2*Q) (pos : 0<M) (charge : mass G (gates G r B) ≤ mass G L + j)
    (only : ∀ v, ¬ G.adj v r → L v=0) (one : ∀ v, L v ≤ 1)
    (W : V → Nat) (base : W x=1)
    (slope : ∀ u v, Away G r u → Away G r v → G.adj u v → W v ≤ 2*W u)
    (endpt : ∀ u g, Away G r u → G.adj u g → G.adj g r →
      Q ≤ 2*W u ∧ (L g=1 → M ≤ 2*W u)) :
    M+1 ≤ P G B+S G r B+j := by
  apply price d
  let A := addBoard L (single x (M-1))
  have z : A r=0 := by simp [A,addBoard,single,Ne.symm a.1,only r (G.irrefl r)]
  have f : ¬ Solves G A r := by
    apply blocked z
    intro g eg
    let k := if L g=1 then M else Q
    apply guard_stack A a eg k (fun v => lin (W v))
    · exact fun u v i t e => slope _ _ i t e
    · intro u i e; obtain ⟨b,h⟩ := endpt _ _ i e eg
      unfold k; split <;> first | exact b | exact h (by assumption)
    · intro u i n; simp [energy,lin,A,addBoard,single,n,only u i.2]
    have n : g ≠ x := fun t => a.2 (t ▸ eg)
    have := one g
    simp [energy,lin,A,addBoard,single,base,n,only x a.2]
    by_cases h : L g=1
    · simp [k,h]; omega
    simp [k,show L g=0 by omega]; omega
  have k := piRooted_gt_of_fail G c r 1 f
  unfold A at k; rw [mass_add,mass_single] at k; omega

theorem eight (d : Minimal G c r B) {x : V} (big : 2 ≤ B x)
    (no : ∀ y, G.adj x y → ¬Fast G r B y) :
    9 ≤ P G B+S G r B := by
  classical
  let W := fun u => if u=x then 1 else if G.adj x u then 2 else 4
  have a := deep d big
  apply stack d a.1 (gates G r B) 8 4 0 rfl (by decide) (Nat.le_refl _) (W:=W)
  · intro v e; simp [gates,e]
  · intro v; unfold gates; split
    · exact gate d (by assumption)
    · decide
  · simp [W]
  · intro u v _ _ e
    by_cases p : u=x
    · subst u; simp [W,e]; split <;> omega
    simp [W,p]; split <;> (try split) <;> (try split) <;> omega
  intro u g _ f e
  have n : u ≠ x := fun t => a.2 ⟨g,t ▸ f,e⟩
  have h : G.adj x u → B g ≠ 1 := fun q j => no u q ⟨_,f,e,j⟩
  simp [W,n,gates,e]; split <;> simp_all

theorem sixteen (d : Minimal G c r B) {x : V} (big : 2 ≤ B x)
    (no : ∀ y, G.adj x y → ¬Exit G r y)
    (L : Board V) (j : Nat) (charge : mass G (gates G r B) ≤ mass G L + j)
    (only : ∀ v, ¬ G.adj v r → L v=0) (one : ∀ v, L v ≤ 1)
    (slow : ∀ y z, G.adj x y → G.adj y z → ¬Fast G r L z) :
    17 ≤ P G B+S G r B+j := by
  classical
  let W := fun u => if u=x then 1 else if G.adj x u then 2 else if Fast G r L u then 8 else 4
  have a := deep d big
  apply stack d a.1 L 16 8 j rfl (by decide) charge only one W
  · simp [W]
  · intro u v _ _ e
    by_cases p : u=x
    · subst u; simp [W,e]; split <;> omega
    by_cases t : G.adj x u
    · have f := slow _ _ t e
      simp [W,p,t,f]; split <;> (try split) <;> omega
    simp [W,p,t]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  intro u g _ f e
  have n : u ≠ x := fun t => a.2 ⟨g,t ▸ f,e⟩
  have h : ¬ G.adj x u := fun q => no u q ⟨_,f,e⟩
  have l : L g=1 → Fast G r L u := fun i => ⟨_,f,e,i⟩
  simp [W,n,h]; split <;> simp_all

theorem nine (d : Minimal G c r B) {x y : V} (big : 2 ≤ B x) (ay : Away G r y)
    (n : y ≠ x) (nf : ¬Fast G r B y)
    (no : ∀ u, G.adj x u → ¬Fast G r B u)
    (off : G.adj x y → ¬Exit G r y ∧ ∀ u, G.adj y u → ¬Fast G r B u) :
    10 ≤ P G B+S G r B := by
  classical
  have a := deep d big
  let A := addBoard (addBoard (gates G r B) (single x 7)) (single y 1)
  have z : A r=0 := by
    simp [A,gates,G.irrefl,addBoard,single,Ne.symm a.1.1,Ne.symm ay.1]
  have f : ¬ Solves G A r := by
    apply blocked z
    intro g e
    let k := if B g=1 then 8 else 4
    let w (v : V) := if v=x then lin 1 else if v=y then
        (if G.adj x y then round 1 else round 2)
      else if Fast G r B v then lin 4 else lin 2
    apply guard_stack A a.1 e k w
    · intro u v _ _ l
      by_cases i : u=x
      · subst u; have := no v l
        by_cases j : v=y
        · subst v; simp [w,n,l,lin,round,rate]
        simp [w,j,this,rate,lin]; split <;> decide
      by_cases j : u=y ∧ G.adj x y
      · obtain ⟨rfl,h⟩ := j
        have gg := (off h).2 v l
        simp [w,i,h,gg,lin,rate,round]; split <;> (try split) <;> decide
      have lo : 2 ≤ (w u).w := by
        by_cases q : u=y
        · subst u; simp [w,i,show ¬G.adj x y from fun h => j ⟨rfl,h⟩,round]
        simp [w,i,q]; split <;> decide
      have hi : rate (w v) ≤ 4 := by
        unfold w; split <;> (try split) <;> (try split) <;> decide
      omega
    · intro v _ u
      have vx : v ≠ x := fun eq => a.2 ⟨_,eq ▸ u,e⟩
      have b : B g=1 → Fast G r B v := fun q => ⟨g,u,e,q⟩
      by_cases vy : v=y
      · subst v
        have m : ¬G.adj x y := fun j => (off j).1 ⟨_,u,e⟩
        simp [w,k,vx,m,round,show B g≠1 from fun j => nf (b j)]
      simp [w,k,vx,vy]; split <;> (try split) <;> first | decide | solve_by_elim
    · intro v av vx
      by_cases vy : v=y
      · subst v; simp [w,A,addBoard,single,n,gates,ay.2]; split <;> decide
      simp [A,addBoard,single,vy,vx,gates,av.2,energy]
    have i : x≠g := fun h => a.1.2 (h ▸ e)
    have j : y≠g := fun h => ay.2 (h ▸ e)
    have := gate d e
    simp [A,addBoard,single,gates,e,w,Ne.symm i,Ne.symm j,Ne.symm n,a.1.2,energy,lin]
    by_cases b : B g=1
    · simp [k,b]
    simp [k,show B g=0 by omega]
  have u := piRooted_gt_of_fail G c r 1 f
  unfold A at u; rw [mass_add,mass_add,mass_single,mass_single] at u
  have := score d; have := budget d; omega
end Prepub.Far
