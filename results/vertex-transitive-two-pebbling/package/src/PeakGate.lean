import BridgeSupport
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenPeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross TenBridge
variable {m a k n : Nat} {A C : V → Prop}

variable {b i j l t s : V}
def High (G : Graph V) (r : V) (B : Board V) :=
  ∀ W, leBoard W B → Solves G W r → 12 ≤ mass G W
def Full (G : Graph V) (r : V) (B : Board V) :=
  ∀ v, v ≠ r → ¬ G.adj v r → 1 ≤ B v
theorem High.exp (h : High G r B) : AtGate.Expensive G r B :=
  fun W l q => Nat.le_trans (by decide) (h W l q)


theorem big_of_hot (h : AtGate.Expensive G r B) (p : Packed G B) (a : Hot F B y) :
    F.Big B y := ⟨a.1,by rw [F.rest_mid _ a.1,(AtGate.info h p a).2.1]; decide⟩

-- The pressure bound forces a hot row with a single exit.
theorem unique_exit (h : AtGate.Expensive G r B) (p : Packed G B)
    (diam : ∀ v, Within G v) (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (F : TokenFrame G r) :
    ∃ y, Hot F B y ∧ ∀ b, G.adj y b → G.adj b r → b = F.z y := by
  classical
  let S := fun b => G.adj b r ∧ B b=0
  have res : sites G (F.Big B) ≤ sites G (F.Res B) := by
    apply inject_sites (fun v w => F.z v=w)
    · exact fun v k => ⟨_,⟨v,k,rfl⟩,rfl⟩
    exact fun _ _ _ k k' e f => F.z_inj h.co k k' (e.trans f.symm)
  apply Classical.byContradiction; intro none
  have more : sites G (Hot F B) ≤ sites G (fun v => S v ∧ ¬ F.Res B v) := by
    apply inject_sites (fun y b => G.adj y b ∧ G.adj b r)
    · intro y a
      have big := big_of_hot h p a
      have ex : ∃ b, G.adj y b ∧ G.adj b r ∧ b ≠ F.z y :=
        Classical.byContradiction fun no => none ⟨y,a,fun b e f => Classical.byContradiction fun d => no ⟨b,e,f,d⟩⟩
      obtain ⟨b,e,f,n⟩ := ex
      refine ⟨b,⟨⟨f,F.big_nbr h.co big e f⟩,?_⟩,e,f⟩
      rintro ⟨u,g,eq⟩
      have q : y=u := F.big_private h.co big g e (eq ▸ (F.mid u g.1).1) f
      exact n (q.symm ▸ eq.symm)
    exact fun _ _ _ a j e f => F.big_private h.co (big_of_hot h p a) (big_of_hot h p j) e.1 f.1 f.2
  have bound : sites G (F.Res B) + sites G (fun v => S v ∧ ¬ F.Res B v) ≤ sites G S := by
    rw [sites_apart (fun _ i j => j.2 i)]
    apply sites_mono
    rintro v (a|b)
    · exact ⟨F.res_adj B a,F.res_empty h.co a⟩
    exact b.1
  have := AtGate.pressure (n:=0) h p diam sc F
  unfold S at *
  omega

theorem lost_one (h : AtGate.Expensive G r B) (p : Packed G B) (a : Hot F B y)
    (l : Lost F B y x) (l' : Lost F B y u) : x=u := by
  classical
  apply Classical.byContradiction; intro ne
  have tax : loadAt F B y + mass G (addBoard (single x 1) (single u 1)) ≤ 2 * F.got B y := by
    unfold mass loadAt TokenFrame.got
    rw [← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    by_cases e : v=x
    · subst v
      have f : Outer G r x ∧ F.a x = y := l.1
      have := l.2.1
      have := l.2.2
      simp only [addBoard,single,ite_true,ite_eq_right ne,ite_eq_left f]; omega
    by_cases i : v=u
    · subst v
      have f : Outer G r u ∧ F.a u = y := l'.1
      have := l'.2.1
      have := l'.2.2
      simp only [addBoard,single,ite_true,ite_eq_right e,ite_eq_left f]; omega
    simp only [addBoard,single,ite_eq_right e,ite_eq_right i]; split <;> omega
  rw [mass_add,mass_single,mass_single] at tax
  have t := a.2
  obtain ⟨b,c,_⟩ := AtGate.info h p a
  rw [ite_eq_left (show 0 < B y from b)] at t
  omega

theorem drain (h : High G r B) (p : Packed G B) (a : Hot F B y)
    {W : Board V} (le : leBoard W (rem F B y)) (price : mass G W ≤ 6)
    (win : Delivers G W y 1) : False := by
  obtain ⟨c,d⟩ := AtGate.shot_win h.exp p a
  obtain ⟨b,e,f⟩ := a.1.2.2
  have j : leBoard (addBoard (shot F B y) W) B := by
    intro v
    have := le v
    have := shot_le F B y v
    unfold rem at *; unfold addBoard; omega
  have := h _ j (near_two f (move_one (k:=2) e (delivers_plus (i:=3) (j:=1) d win)))
  rw [mass_add] at this; omega

theorem spend (h : High G r B) (p : Packed G B) (full : Full G r B)
    (diam : ∀ v, Within G v) (a : Hot F B y) (d : Donor F B y i x) :
    ∃ l, Lost F B y l ∧ Way G (rem F B y) x l := by
  have s := AtGate.wall h.exp p a
  have b := d.free a
  obtain ⟨w,wy,zero,q⟩ := route (by decide : 4 ≤ 5) (diam y) (d.out a) s b (by
    intro u xu m
    have n : u ≠ y := fun e => first s (by decide) (by omega : 2 ≤ rem F B y x) (e ▸ xu)
    by_cases f : Feed F y u
    · exact f.edge
    rw [off n f] at m
    have := p x d.large u xu
    omega)
  have wr : ¬ G.adj w r := by
    intro wr
    obtain ⟨W,l,m,u,_⟩ := q.play b (by intro e; subst w; omega)
    obtain ⟨c,E,t,v⟩ := AtGate.shot_win h.exp p a
    have two : Delivers G (shot F B y) y 2 := ⟨E,t,by omega⟩
    have le : leBoard (addBoard (shot F B y) W) B := by
      intro z
      have := l z; have := shot_le F B y z; unfold rem at *; unfold addBoard; omega
    have := h _ le (near_two wr (delivers_plus (i:=1) (j:=1) (move_one (k:=1) (G.symm wy) two) u))
    rw [mass_add] at this; omega
  have pos := full w (fun e => a.1.2.1 (e ▸ G.symm wy)) wr
  exact ⟨w,Classical.byContradiction (fun no => by have := still a pos (diff wy) no; omega),q⟩

end TenPeak
#print axioms TenPeak.unique_exit
#print axioms TenPeak.spend
