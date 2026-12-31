import PeakFull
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

def Source (F : TokenFrame G r) (B : Board V) (i x : V) :=
  Hot F B i ∧ Feed F i x ∧ 3 ≤ B x

def Free (F : TokenFrame G r) (B : Board V) (i v : V) :=
  ∀ j z, Donor F B i j z → v ≠ z ∧ (G.adj z v → ¬ Mid G r v)

theorem one_middle (h : AtGate.Expensive G r B) (p : Packed G B)
    (s : Source F B i x) (d : Donor F B i j z)
    (xu : G.adj x u) (zu : G.adj z u) (mid : Mid G r u) : False := by
  obtain ⟨b,ub,br⟩ := mid.2.2
  have ne : x≠z := fun e => d.other (d.feed.2.symm.trans (e ▸ s.2.1.2 : F.a z = i))
  have bx := s.2.2
  have bz := d.large
  have pos := p x bx u xu
  have zero : B b=0 := by
    apply Nat.eq_zero_of_not_pos; intro t
    have l : leBoard (addBoard (TenCross.toll x u) (single b 1)) B := by
      have xb : x≠b := fun e => s.2.1.1.2.1 (e ▸ br)
      intro w
      by_cases wx : w=x
      · subst w; simp [TenCross.toll,addBoard,single,diff xu,xb]; omega
      by_cases wu : w=u
      · subst w; simp [TenCross.toll,addBoard,single,wx,diff ub,pos]
      by_cases wb : w=b
      · subst w; simp [TenCross.toll,addBoard,single,wx,wu]; omega
      simp [TenCross.toll,addBoard,single,wx,wu,wb]
    have := h _ l (near_two br (delivers_plus (i:=1) (j:=1) (relay xu ub) (lone b 1)))
    rw [mass_add,TenCross.toll,mass_add,mass_single,mass_single,mass_single] at this; omega
  have reg : ∀ v, G.adj x v → G.adj z v → B v=1 → 4 ≤ B x := by
    intro v xv zv one
    apply Nat.le_of_not_lt; intro small
    exact AtGate.apart h p s.1 s.2.1 d.feed d.other d.large (by omega) zv (G.symm xv) one
  obtain ⟨W,l,m,d'⟩ := joint ne bx bz zero (.inr ⟨u,xu,ub,pos⟩) (.inr ⟨u,zu,ub,pos⟩) reg
  have := h W l (near_two br d'); omega

-- Occupied distance from any heavy donor belonging to a hot row.
inductive Band (F : TokenFrame G r) (B : Board V) : Nat → V → Prop where
  | start {i x : V} (n : Nat) : Source F B i x → Band F B n x
  | step {n : Nat} {v w : V} : Band F B n v → G.adj v w → 1 ≤ B w → Band F B (n+1) w

theorem Band.mono (b : Band F B n v) (le : n ≤ k) : Band F B k v := by
  induction b generalizing k with
  | start _ a => exact .start k a
  | step b e p ih =>
    cases k with
    | zero => omega
    | succ k => exact .step (ih (by omega)) e p

theorem Band.first (b : Band F B 0 v) : ∃ i, Source F B i v := by
  cases b with | start _ a => exact ⟨_,a⟩

theorem Band.stock (h : AtGate.Expensive G r B) (p : Packed G B) (b : Band F B k v) :
    ∃ i W, Hot F B i ∧ leBoard W B ∧ mass G W ≤ k+2 ∧ Delivers G W v 2 ∧
      ∀ t, W t ≠ 0 → Band F B k t ∧ Free F B i t := by
  have all : ∀ n v, Band F B n v →
      ∃ i W, Hot F B i ∧ leBoard W B ∧ mass G W ≤ n+2 ∧ Delivers G W v 2 ∧
        ∀ t, W t ≠ 0 → Band F B n t ∧ Free F B i t := by
    intro n
    induction n with
    | zero =>
      intro w sw
      obtain ⟨i,a⟩ := sw.first
      have big := a.2.2
      refine ⟨i,single w 2,a.1,?_,by rw [mass_single]; decide,lone w 2,?_⟩
      · intro t; by_cases e : t=w <;> simp [single,e] <;> omega
      intro t g
      have eq : t=w := Classical.byContradiction fun f => g (by simp [single,f])
      subst t
      refine ⟨sw,?_⟩
      intro j z d
      exact ⟨fun e => d.other (d.feed.2.symm.trans (e ▸ a.2.1.2 : F.a z = i)),
        fun _ m => TokenFrame.not_outer_of_mid m a.2.1.1⟩
    | succ n ih =>
      intro w sw
      by_cases earlier : Band F B n w
      · obtain ⟨i,W,a,l,m,q,s⟩ := ih w earlier
        exact ⟨i,W,a,l,by omega,q,fun t f => ⟨(s t f).1.mono (by omega),(s t f).2⟩⟩
      cases sw with
      | start _ a => exact (earlier (.start _ a)).elim
      | @step _ u _ sub edge pos =>
        obtain ⟨i,W,a,l,m,q,s⟩ := ih u sub
        have zero : W w = 0 := Classical.byContradiction fun no => earlier (s w no).1
        have safe : Free F B i w := by
          intro j z d
          have dz : Source F B j z := ⟨d.hot,d.feed,d.large⟩
          refine ⟨fun e => earlier (e.symm ▸ Band.start n dz),?_⟩
          intro zw mid
          cases n with
          | succ n => exact earlier (.step (.start n dz) zw pos)
          | zero =>
            obtain ⟨i',a'⟩ := sub.first
            have same : i'=i := by
              apply Classical.byContradiction; intro ne
              have dn : Donor F B i i' u := ⟨a'.1,ne,a'.2.1,a'.2.2⟩
              have one : 1 ≤ W u := by
                obtain ⟨E,play,two⟩ := q
                have x := reach_mass_le G play
                have y : E u ≤ mass G E := le_total_of_mem (G.complete u)
                cases play with
                | refl => omega
                | tail prev move =>
                  have := reach_mass_le G prev
                  have := step_mass G move
                  omega
              exact (s u (by omega)).2 _ _ dn |>.1 rfl
            subst i'
            exact one_middle h p a' d edge zw mid
        refine ⟨i,addBoard W (single w 1),a,?_,by rw [mass_add,mass_single]; omega,
          delivers_plus (i:=1) (j:=1) (move_one (k:=1) edge q) (lone w 1),?_⟩
        · intro t; by_cases e : t=w
          · subst t; simp [single,addBoard,zero,pos]
          simp [single,addBoard,e,l t]
        intro t g
        by_cases e : t=w
        · subst t; exact ⟨.step sub edge pos,safe⟩
        have f : W t ≠ 0 := by simpa [addBoard,single,e] using g
        exact ⟨(s t f).1.mono (by omega),(s t f).2⟩
  exact all _ _ b
end TenPeak
#print axioms TenPeak.one_middle
#print axioms TenPeak.Band.stock
