import FarFive
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.Far
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}
  {x y z g u : V}

theorem no_exit (d : Minimal G c r B) (h : (far G r).length ≤ 4)
    (p : 6 ≤ B x) (y : V) (e : G.adj x y) : ¬ Exit G r y := by
  intro t; have := p5 d h; have := cap3 d p e t; exact not_five d h (by omega)

theorem big_slow (d : Minimal G c r B) (h : (far G r).length ≤ 4)
    (p : 6 ≤ B x) (e : G.adj x y) (f : G.adj y z) : ¬Fast G r B z := by
  intro fast
  have p' : 2 ≤ B x := by omega
  have ax := deep d p'
  have ay := next_far ax.1 e ax.2
  have az := next_far ay f (no_exit d h p y e)
  have five := p5 d h
  have bz := cap4 d p' e f fast five
  have k := cap4b d p e f fast
  have j := empty_bound az B bz
  have l := eight d p' (fun _ => cap2 d p')
  have s : S G r B=3 := by omega
  have tight : P G B+S G r B=9 := by omega
  have uniq (v : V) (q : Away G r v) (t : Fast G r B v) : v=z := by
    by_cases i : v=z
    · exact i
    exact False.elim (no_far_fast d p' tight five q (full h s az bz q i) t)
  have xz : x≠z := by intro a; subst z; omega
  obtain ⟨u,au,xu,yu,zu⟩ := fourth (by omega) ax.1 ay az (ne e) xz (ne f)
  have bu := full h s az bz au (Ne.symm zu)
  have nf := no_far_fast d p' tight five au bu
  obtain ⟨xu',b⟩ := off_credit d p' au (Ne.symm xu) tight nf
  have u0 := no_exit d h p _ xu'
  have uz : G.adj u z := by
    obtain ⟨w,uw,fw⟩ := b.resolve_left u0
    rwa [← uniq _ (next_far au uw u0) fw]
  obtain ⟨g,eg,gr,bg⟩ := fast
  have alone (v : V) (zv : G.adj z v) (vr : G.adj v r) (bv : B v=1) : v=g := by
    apply Classical.byContradiction; intro ng
    have w1 := via (parcel e 3) f 1 2 (by decide)
    have w2 := via (parcel xu' 3) uz 1 2 (by decide)
    have w3 := via (send w1 eg (k:=1) (by decide)) gr 1 1 (by decide)
    have w4 := via (send w2 zv (k:=1) (by decide)) vr 1 1 (by decide)
    apply d.fail.1; apply delivers_mono G _ (meet w3 w4)
    have xg : x≠g := fun q => ax.1.2 (q ▸ gr)
    have xv : x≠v := fun q => ax.1.2 (q ▸ vr)
    have yg : y≠g := fun q => ay.2 (q ▸ gr)
    have yv : y≠v := fun q => ay.2 (q ▸ vr)
    have ug : u≠g := fun q => au.2 (q ▸ gr)
    have uv : u≠v := fun q => au.2 (q ▸ vr)
    have bp := unique_sum d p' tight
    intro i
    by_cases a : i=x
    · subst i; simp [addBoard,single,ne e,xg,xv,xu]; omega
    by_cases b : i=y
    · subst i; simp [addBoard,single,a,yg,yv,yu,filled d p' e]
    by_cases j : i=u
    · subst i; simp [addBoard,single,a,b,ug,uv,bu]
    by_cases o : i=g
    · subst i; simp [addBoard,single,a,b,j,Ne.symm ng,bg]
    by_cases r : i=v
    · subst i; simp [addBoard,single,a,b,j,o,bv]
    simp [addBoard,single,a,b,j,o,r]
  have gg : 1 ≤ gates G r B g := by simp [gates,gr,bg]
  let L := decAt (gates G r B) g
  have ge : mass G (gates G r B) ≤ mass G L+1 := Nat.le_of_eq (mass_decAt G gg).symm
  have only (i : V) (q : ¬ G.adj i r) : L i=0 := by simp [L,decAt,gates,q,gr,bg]
  have one (i : V) : L i ≤ 1 := by
    by_cases t : G.adj i r
    · have := gate d t; simp [L,decAt,gates,t]; split <;> omega
    rw [only i t]; decide
  have high := sixteen d p' (no_exit d h p) L 1 ge only one
  have slow : ∀ a b, G.adj x a → G.adj a b → ¬Fast G r L b := by
    rintro a b i j ⟨v,vb,vr,hv⟩
    have vv : v≠g := by intro q; subst v; simp [L,decAt,gates,gr,bg] at hv
    have bv : B v=1 := by simpa [L,decAt,vv,gates,vr] using hv
    have ab := next_far (next_far ax.1 i ax.2) j (no_exit d h p _ i)
    have eq := uniq b ab ⟨v,vb,vr,bv⟩
    exact vv (alone v (eq ▸ vb) vr bv)
  have := high slow; omega

theorem slow_score (d : Minimal G c r B) (p : 2 ≤ B x)
    (ne : ∀ y, G.adj x y → ¬Exit G r y)
    (sl : ∀ y z, G.adj x y → G.adj y z → ¬Fast G r B z) :
    17 ≤ P G B+S G r B := by
  classical
  refine sixteen d p ne (gates G r B) 0 (Nat.le_refl _) ?_ ?_ ?_
  · intro v e; simp [gates,e]
  · intro v; unfold gates; split
    · exact gate d (by assumption)
    · decide
  rintro y z f j ⟨g,w,t,u⟩
  exact sl y z f j ⟨g,w,t,by simpa [gates,t] using u⟩

theorem huge (d : Minimal G c r B) (h : (far G r).length ≤ 4) (p : 6 ≤ B x) :
    17 ≤ P G B+S G r B :=
  slow_score d (x:=x) (by omega) (no_exit d h p) (fun _ _ => big_slow d h p)

#print axioms huge
end Prepub.Far
