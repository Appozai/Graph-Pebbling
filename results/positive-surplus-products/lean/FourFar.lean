import FarChain
import KneserTargets
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.Far
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}
  {x y z t : V}

theorem finish_chain (d : Minimal G c r B) (K : Chain G r x y z t)
    (amt : 17 ≤ P G B+S G r B) : False := by
  classical
  let A := stock B x y z t
  have base (k : Nat) (h : 4*k+1 ≤ P G B+S G r B) : CoversDist G A (single t k) := by
    obtain ⟨E,w,l⟩ := make K B
    exact delivers_iff_coversDist_single.mp ⟨_,w,Nat.le_trans (count_chain d K k h) l⟩
  have one (v : V) : gates G r B v ≤ 1 := by
    unfold gates; split
    · exact gate d (by assumption)
    · decide
  have plus (g : V) (gr : G.adj g r) (bg : B g=1) :
      leBoard (addBoard A (single g 1)) B := by
    intro i; by_cases a : i=g
    · subst i; simp [A,addBoard,single,off_stock K B gr,bg]
    simpa [addBoard,single,a,A] using sub_stock K B i
  apply d.fail.1
  by_cases f : Fast G r B t
  · obtain ⟨g,tg,gr,bg⟩ := f
    by_cases e : ∃ v, v≠g ∧ G.adj t v ∧ G.adj v r ∧ B v=1
    · obtain ⟨v,n,tv,vr,bv⟩ := e
      have s : leBoard (addBoard (addBoard A (single g 1)) (single v 1)) B := by
        intro i; by_cases k : i=v
        · subst i; simp [A,addBoard,single,n,off_stock K B vr,bv]
        simpa [addBoard,single,k] using plus g gr bg i
      have l := coversDist_add G (coversDist_add G (base 4 amt)
        (show CoversDist G (single g 1) (single g 1) from ⟨_,.refl _,leBoard_refl _⟩)) (show CoversDist G (single v 1) (single v 1) from ⟨_,.refl _,leBoard_refl _⟩)
      obtain ⟨C,w,q⟩ := coversDist_mono G s l
      have win := meet (via (parcel tg 1) gr 1 1 (by decide)) (via (parcel tv 1) vr 1 1 (by decide))
      have m : leBoard (addBoard (addBoard (single t (2*1)) (single g 1))
          (addBoard (single t (2*1)) (single v 1))) C := by
        intro i
        have k := q i
        have ii : single t 4 i = single t (2*1) i + single t (2*1) i := by
          unfold single
          split <;> decide
        unfold addBoard at k ⊢
        omega
      obtain ⟨E,u,h⟩ := delivers_mono G m win
      exact ⟨_,reach_trans w u,h⟩
    let L := decAt (gates G r B) g
    have gg : 1 ≤ gates G r B g := by simp [gates,gr,bg]
    have ge : mass G (gates G r B) ≤ mass G L+1 := Nat.le_of_eq (mass_decAt G gg).symm
    have only (i : V) (q : ¬ G.adj i r) : L i=0 := by simp [L,decAt,gates,q,gr,bg]
    have cap (i : V) : L i ≤ 1 := by have := one i; have := one g; unfold L decAt; split <;> omega
    have slow : ¬Fast G r L t := by
      rintro ⟨v,tv,vr,hv⟩
      have vv : v≠g := by intro q; subst v; simp [L,decAt,gates,gr,bg] at hv
      exact e ⟨v,vv,tv,vr,by simpa [L,decAt,vv,gates,vr] using hv⟩
    have big := thirtytwo d K L 1 ge only cap slow
    have p := coversDist_add G (base 6 (by omega)) (show CoversDist G (single g 1) (single g 1) from ⟨_,.refl _,leBoard_refl _⟩)
    obtain ⟨C,w,q⟩ := coversDist_mono G (plus g gr bg) p
    obtain ⟨E,u,h⟩ := delivers_mono G q (via (parcel tg 3) gr 1 2 (by decide))
    exact ⟨_,reach_trans w u,h⟩
  have slow : ¬Fast G r (gates G r B) t := by
    rintro ⟨v,e,h,l⟩; exact f ⟨v,e,h,by simpa [gates,h] using l⟩
  have big := thirtytwo d K (gates G r B) 0 (Nat.le_refl _)
    (fun v n => by simp [gates,n]) one slow
  obtain ⟨g,e,h⟩ := K.out
  have w := delivers_iff_coversDist_single.mpr (base 8 big)
  exact delivers_mono G (sub_stock K B) (send (send w e (k:=4) (by decide)) h (by decide))

/-- A local bound, with no assumptions on the other vertices' missing edges. -/
theorem four_far (c : Connected G) (r : V) (missing : (far G r).length ≤ 4) :
    HasRootedOdd2PP G c r := by
  intro C h
  apply Classical.byContradiction; intro loss
  let F := IsOdd2PPFailure G r (piRooted G c r 1)
  obtain ⟨_,⟨B,f,rfl⟩,least⟩ := nat_least (fun n => ∃ A, F A ∧ mass G A=n)
    ⟨_,C,⟨loss,h⟩,rfl⟩
  have d : Minimal G c r B := ⟨f,fun A q => Nat.le_of_not_gt (fun v => least _ v ⟨A,q,rfl⟩)⟩
  obtain ⟨x,i,m⟩ := peak d
  have k := large_peak d missing i m
  obtain ⟨y,z,t,w⟩ := chain_exists d missing k m
  exact finish_chain d w (huge d missing k)

theorem degree_four (c : Connected G) (m : sparseComplement G 4) :
    (∀ r, HasRootedOdd2PP G c r) ∧ HasGlobalOdd2PP G c := by
  classical
  have all (r : V) : HasRootedOdd2PP G c r := by
    apply four_far c
    obtain ⟨f,b,a⟩ := m r
    apply Nat.le_trans _ b
    unfold far mass; rw [filter_len_eq_total_prop]
    apply total_le_total; intro v _
    split
    · rename_i h
      exact a v (Ne.symm h.1) (fun e => h.2 (G.symm e))
    exact Nat.zero_le _
  refine ⟨all,?_⟩
  intro r B h
  have := piRooted_le_piK G c r 1
  exact all r B (by omega)

#print axioms four_far
#print axioms degree_four
end Prepub.Far
