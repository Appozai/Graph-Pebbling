import SevenLawPrice

/-! # Indecomposable parts and their wins -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem cut_union {C : Board V} {A B : V → Prop} (dis : ∀ v, A v → ¬ B v) :
    cut C (fun v => A v ∨ B v) = addBoard (cut C A) (cut C B) := by
  funext v
  by_cases a : A v
  · have b := dis v a; simp [cut,addBoard,a,b]
  · by_cases b : B v <;> simp [cut,addBoard,a,b]

open Classical in
/-- Number of sites in a set. -/
noncomputable def card (G : Graph V) (A : V → Prop) : Nat := total G.verts fun x => if A x then 1 else 0

theorem card_lt {A B : V → Prop} (h : ∀ x, A x → B x) {v : V} (b : B v) (a : ¬ A v) :
    card G A + 1 ≤ card G B := by
  classical
  have one : total G.verts (single v 1) = 1 := mass_single G v 1
  unfold card
  have s := total_add G.verts (fun x => if A x then 1 else 0) (single v 1)
  rw [one] at s
  rw [← s]
  apply total_le_total
  intro x _
  by_cases e : x = v
  · subst e; simp [a,b,single]
  · by_cases c : A x
    · simp [c,h x c,e,single]
    · simp [c,e,single]

theorem cut_le {C : Board V} {A : V → Prop} : leBoard (cut C A) C := by
  intro v; unfold cut; split <;> omega

theorem cut_mono {C : Board V} {A B : V → Prop} (h : ∀ v, A v → B v) : leBoard (cut C A) (cut C B) := by
  intro v
  by_cases a : A v
  · rw [cut_on a,cut_on (h v a)]; exact Nat.le_refl _
  · rw [cut_off a]; exact Nat.zero_le _

/-- Wins on two disjoint sets are two wins. -/
theorem two_sets {C : Board V} {A B : V → Prop} (dis : ∀ v, A v → ¬ B v)
    (a : Solves G (cut C A) r) (b : Solves G (cut C B) r) : Delivers G C r 2 := by
  have := delivers_plus (G := G) (v := r) (i := 1) (j := 1) a b
  rw [← cut_union dis] at this
  exact TokenFrame.delivers_mono cut_le this

namespace TokenFrame
variable {F : TokenFrame G r} {C : Board V}

/-- A site at distance two with the far sites sent to it. -/
def Own (F : TokenFrame G r) (h v : V) : Prop := v = h ∨ (Outer G r v ∧ F.a v = h)

theorem own_token {h : V} (b : F.Big C h) : Delivers G (cut C (F.Own h)) (F.z h) 1 := by
  obtain ⟨W,le,_,sup,E,w,g⟩ := F.gather C b.1 (k := 2) b.2
  refine delivers_mono (A := W) ?_ (move_one (k := 1) (F.mid h b.1).1 ⟨E,w,g⟩)
  intro v
  by_cases z : W v = 0
  · rw [z]; exact Nat.zero_le _
  · rw [cut_on (show F.Own h v from sup v z)]; exact le v

theorem own_out {N : V → Prop} (cl : F.Closed C N) {h : V} (no : ¬ N h) :
    ∀ v, F.Own h v → ¬ N v := by
  rintro v (e | ⟨o,e⟩) n
  · exact no (e ▸ n)
  · exact no (e ▸ (cl.target o).1 n)

theorem own_apart {h h' : V} (b : F.Big C h) (b' : F.Big C h') (ne : h ≠ h') :
    ∀ v, F.Own h v → ¬ F.Own h' v := by
  rintro v (e | ⟨o,e⟩) (e' | ⟨o',e'⟩)
  · exact ne (e.symm.trans e')
  · exact not_outer_of_mid b.1 (e ▸ o')
  · exact not_outer_of_mid b'.1 (e' ▸ o)
  · exact ne (e.symm.trans e')

/-- `N` puts a pebble on the reserved site of `h`, which lies outside `N`. -/
structure Arc (F : TokenFrame G r) (C : Board V) (N : V → Prop) (h : V) : Prop where
  big : F.Big C h
  out : ¬ N h
  hit : Delivers G (cut C N) (F.z h) 1

theorem arc_win {N : V → Prop} (cl : F.Closed C N) {h : V} (a : F.Arc C N h) :
    Solves G (cut C fun v => N v ∨ F.Own h v) r := by
  rw [cut_union fun v n o => own_out cl a.out v o n]
  exact join (F.mid h a.big.1).2 a.hit (own_token a.big)

theorem arcs_win {N M : V → Prop} (dis : ∀ v, N v → ¬ M v) {h : V} (a : F.Arc C N h)
    (b : F.Arc C M h) : Solves G (cut C fun v => N v ∨ M v) r := by
  rw [cut_union dis]
  exact join (F.mid h a.big.1).2 a.hit b.hit

/-- What an indecomposable closed set can do. -/
structure Piece (F : TokenFrame G r) (C : Board V) (N : V → Prop) : Prop where
  closed : F.Closed C N
  wins : 2 ≤ F.weight C N → Solves G (cut C N) r
  twice : 5 ≤ F.weight C N → Delivers G (cut C N) r 2
  spare : ∀ h, F.Big C h → N h → 3 ≤ F.weight C N → ∃ A B : Board V,
    Reach G (cut C N) (addBoard A B) ∧ Delivers G A (F.z h) 1 ∧ Solves G B r

theorem piece_at {O : V → Prop} (co : Costly G r C) (cO : F.Closed C O) {v : V} (ov : O v) (nv : ¬ F.Res C v) :
    ∃ N : V → Prop, F.Piece C N ∧ (∀ x, N x → O x) ∧ N v := by
  classical
  have vr : v ≠ r := fun e => cO.root (e ▸ ov)
  obtain ⟨T,fit,tv,inP,full,least,ld,wo⟩ := Net.span (G := G) (r := r) (fun x => x ≠ r ∧ ¬ F.Res C x)
    (fun h => h.1 rfl) (v := v) ⟨vr,nv⟩
  let N : V → Prop := fun x => T.has x ∨ ∃ y, F.Big C y ∧ T.has y ∧ F.z y = x
  have sub : ∀ x, T.has x → O x := least O ov fun x y ox px py e => cO.step x y ox px.2 e py.1 py.2
  have onT : ∀ x, ¬ F.Res C x → (N x ↔ T.has x) := by
    intro x nx
    refine ⟨fun h => h.elim id ?_,Or.inl⟩
    rintro ⟨y,b,_,e⟩
    exact absurd ⟨y,b,e⟩ nx
  have cl : F.Closed C N := by
    refine ⟨?_,?_,?_⟩
    · rintro (h | ⟨y,b,_,e⟩)
      · exact (inP r h).1 rfl
      · have a := (F.mid y b.1).2
        rw [e] at a; exact G.irrefl _ a
    · intro y b
      rw [onT y (mid_not_res b.1)]
      constructor
      · exact fun h => Or.inr ⟨y,b,h,rfl⟩
      · rintro (h | ⟨y',b',h,e⟩)
        · exact absurd ⟨y,b,rfl⟩ (inP _ h).2
        · exact F.z_inj co b' b e ▸ h
    · intro u w hu ru e wr rw
      exact Or.inl (full u w ((onT u ru).1 hu) ⟨wr,rw⟩ e)
  have we : T.worth (F.rate C) = F.weight C N := by
    rw [wo]
    apply zsum_congr
    intro x _
    by_cases s : F.Res C x
    · have : ¬ T.has x := fun h => (inP x h).2 s
      simp [s,this]
    · simp [s,onT x s]
  have lo : leBoard (T.load (F.rest C)) (cut (F.rest C) N) := by
    intro x
    rw [ld]
    by_cases h : T.has x
    · rw [if_pos h,cut_on (show N x from Or.inl h)]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _
  have se := settle cl
  refine ⟨N,⟨cl,fun k => ?_,fun k => ?_,?_⟩,?_,Or.inl tv⟩
  · exact delivers_after se (delivers_mono (k := 1) lo (Net.wins (F.rated C) fit (by omega)))
  · exact delivers_after se (delivers_mono lo (Net.wins_twice (F.rated C) fit (by omega)))
  · intro h b nh k
    have th : T.has h := (onT h (mid_not_res b.1)).1 nh
    let D : Board V := fun x => if x = h then F.rest C x - 2 else F.rest C x
    let g : V → Int := fun x => F.rate C x + if x = h then -1 else 0
    have two := b.2
    have three := F.rest_le co b.1
    have rh : F.rate C h = if F.rest C h = 3 ∧ 2 ≤ F.got C h then 1 else
        if 1 ≤ F.rest C h then 0 else -1 := by
      unfold rate; rw [if_neg (not_outer_of_mid b.1),if_pos b.1]
    have rat : Rated G r D g := by
      have R := F.rated C
      refine ⟨?_,?_,?_⟩
      · intro x; have := R.le_one x; simp only [g]; split <;> omega
      · intro x q
        by_cases e : x = h
        · have := R.le_one x; simp only [g,if_pos e] at q; omega
        · simp only [g,if_neg e] at q; simp only [D,if_neg e]; exact R.high x (by omega)
      · intro x q
        by_cases e : x = h
        · subst e
          simp only [g,if_true] at q
          simp only [D,if_true]
          rw [rh] at q
          by_cases c : F.rest C x = 3 ∧ 2 ≤ F.got C x
          · omega
          · rw [if_neg c] at q; split at q <;> omega
        · simp only [g,if_neg e] at q; simp only [D,if_neg e]; exact R.occupied x (by omega)
    have wg : T.worth g = F.weight C N - 1 := by
      have s1 : T.worth g = zsum G.verts fun x => (if T.has x then F.rate C x else 0) +
          if x = h then (-1 : Int) else 0 := by
        rw [wo]
        apply zsum_congr
        intro x _
        by_cases e : x = h
        · subst e; simp [g,th]
        · by_cases t : T.has x <;> simp [g,e,t]
      rw [s1,zsum_add,zsum_at G.nodup (G.complete h),← wo,we]; rfl
    refine ⟨single h 2,fun x => cut (F.rest C) N x - single h 2 x,?_,
      move_one (k := 1) (F.mid h b.1).1 (lone h 2),?_⟩
    · have e : addBoard (single h 2) (fun x => cut (F.rest C) N x - single h 2 x) = cut (F.rest C) N := by
        funext x
        by_cases e : x = h
        · subst e
          have : cut (F.rest C) N x = F.rest C x := cut_on nh
          simp only [addBoard,single,if_true]; omega
        · simp only [addBoard,single,if_neg e]; omega
      rw [e]; exact se
    · refine delivers_mono (A := T.load D) (k := 1) ?_ (Net.wins rat fit (by omega))
      intro x
      rw [ld]
      by_cases t : T.has x
      · have c : cut (F.rest C) N x = F.rest C x := cut_on (show N x from Or.inl t)
        simp only [if_pos t,c,D,single]; split <;> omega
      · rw [if_neg t]; exact Nat.zero_le _
  · rintro x (t | ⟨y,b,t,e⟩)
    · exact sub x t
    · exact e ▸ (cO.pair y b).1 (sub y t)

/-- Every closed set of positive weight has a piece of positive weight. -/
theorem piece_in (co : Costly G r C) {O : V → Prop} (cO : F.Closed C O) (pos : 1 ≤ F.weight C O) :
    ∃ N : V → Prop, F.Piece C N ∧ (∀ x, N x → O x) ∧ 1 ≤ F.weight C N := by
  classical
  have go : ∀ (m : Nat) (O : V → Prop), card G O = m →
      F.Closed C O → 1 ≤ F.weight C O →
      ∃ N : V → Prop, F.Piece C N ∧ (∀ x, N x → O x) ∧ 1 ≤ F.weight C N := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro O size cO pos
      by_cases ex : ∃ v, O v ∧ ¬ F.Res C v
      · obtain ⟨v,ov,nv⟩ := ex
        obtain ⟨N,pc,sub,hv⟩ := piece_at co cO ov nv
        by_cases w : 1 ≤ F.weight C N
        · exact ⟨N,pc,sub,w⟩
        · have sp := weight_diff (F := F) (C := C) sub
          have sm : card G (fun x => O x ∧ ¬ N x) + 1 ≤ card G O :=
            card_lt (fun x h => h.1) ov fun h => h.2 hv
          obtain ⟨M,pm,sm',wm⟩ := ih _ (by omega) (fun x => O x ∧ ¬ N x) rfl
            (cO.diff pc.closed) (by omega)
          exact ⟨M,pm,fun x h => (sm' x h).1,wm⟩
      · exfalso
        have : F.weight C O = 0 := by
          have e : F.weight C O = zsum G.verts fun _ => 0 := by
            unfold weight
            apply zsum_congr
            intro x _
            exact if_neg fun h => ex ⟨x,h⟩
          rw [e,zsum_zero]
        omega
  exact go _ O rfl cO pos

/-- A maximal sealed closed set: no nonempty closed set outside it is sealed. -/
theorem exists_core : ∃ Q : V → Prop, F.Closed C Q ∧ Sealed G C Q ∧
    ∀ N : V → Prop, F.Closed C N → (∀ v, Q v → ¬ N v) → (∃ v, N v) → ¬ Sealed G C N := by
  classical
  have go : ∀ (m : Nat) (Q : V → Prop), card G (fun x => ¬ Q x) = m →
      F.Closed C Q → Sealed G C Q → ∃ Q : V → Prop, F.Closed C Q ∧ Sealed G C Q ∧
        ∀ N : V → Prop, F.Closed C N → (∀ v, Q v → ¬ N v) → (∃ v, N v) → ¬ Sealed G C N := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro Q size cl se
      by_cases ok : ∀ N : V → Prop, F.Closed C N → (∀ v, Q v → ¬ N v) → (∃ v, N v) → ¬ Sealed G C N
      · exact ⟨Q,cl,se,ok⟩
      · have ex : ∃ N : V → Prop, F.Closed C N ∧ (∀ v, Q v → ¬ N v) ∧ (∃ v, N v) ∧ Sealed G C N := by
          apply Classical.byContradiction
          intro no
          exact ok fun N a b c d => no ⟨N,a,b,c,d⟩
        obtain ⟨N,cn,dis,⟨v,nv⟩,sn⟩ := ex
        refine ih _ ?_ (fun x => Q x ∨ N x) rfl (cl.union cn) (sealed_union dis se sn)
        have := card_lt (G := G) (A := fun x => ¬ (Q x ∨ N x)) (B := fun x => ¬ Q x)
          (fun x h q => h (Or.inl q)) (v := v) (fun q => dis v q nv) fun h => h (Or.inr nv)
        omega
  refine go _ (fun _ => False) rfl closed_empty ?_
  intro E w v _
  have z : cut C (fun _ => False) = fun _ => 0 := by funext v; exact cut_off id
  rw [z] at w
  have key : ∀ E, Reach G (fun _ => 0) E → ∀ v, E v = 0 := by
    intro E w
    induction w with
    | refl => intro v; rfl
    | tail _ st ih => obtain ⟨u,_,_,two,_⟩ := st; have := ih u; omega
  exact key E w v
end TokenFrame
end Seven
#print axioms Seven.TokenFrame.exists_core
#print axioms Seven.TokenFrame.piece_in
