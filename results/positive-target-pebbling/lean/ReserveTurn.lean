import ReserveExtract
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {M Q L : Board V} {w : V}

theorem pivot (f : Free G x y C A Q U M t) (gap : ¬ Near G x y)
    (none : ¬ Together G y x x) (zero : U y = 0) (cl : M y = 0)
    (few : ∀ i, i ≠ x → addBoard U M i ≤ 1)
    (change : ∀ v, v ≠ x → ¬ Near G v y → Near G v w) :
    Solves G U w := by
  apply Classical.byContradiction; intro bad
  have sep (v : V) (e : G.adj x v) : ¬ Near G v y := by
    rintro (rfl|a)
    · exact gap (.inr e)
    exact none ⟨v,G.symm a,e,e⟩
  have inv (B : Board V) (r : Reach G (addBoard U M) B) :
      (∃ T, Reach G U T ∧ B = addBoard T M) ∧
      ∀ i, ¬ Near G x i → B i = addBoard U M i := by
    induction r with
    | refl => exact ⟨⟨_,.refl _,rfl⟩,fun _ _ => rfl⟩
    | @tail X Y _ step ih =>
      obtain ⟨⟨T,play,rfl⟩,fixed⟩ := ih
      obtain ⟨u,v,e,p,s,d,o⟩ := step
      have n : Near G x u := by
        apply Classical.byContradiction; intro a
        rw [fixed _ a] at p
        have := few u (fun j => a (.inl j.symm)); omega
      have mu := f.remote u n
      have q : 2 ≤ T u := by simpa [addBoard,mu] using p
      have ux : u = x := by
        apply Classical.byContradiction; intro j
        have b := change _ j (sep _ (n.resolve_left (Ne.symm j)))
        have hit := solves_mono G (B:=T) (by
          intro i; by_cases eq : i=u <;> simp [single,eq,q])
          (delivers_iff_coversDist_single.mpr (one_pair b))
        obtain ⟨K,r,w⟩ := hit
        exact bad ⟨K,reach_trans play r,w⟩
      subst u
      have mv := f.remote v (.inr e)
      let S := minus Y M
      have st : Step G T S := by
        refine ⟨x,v,e,q,?_,?_,?_⟩
        · simp [S,minus,mu]; simpa [addBoard,mu] using s
        · simp [S,minus,mv]; simpa [addBoard,mv] using d
        intro i a b; simp [S,minus,o i a b,addBoard]
      refine ⟨⟨S,.tail play st,?_⟩,?_⟩
      · funext i
        by_cases h : i=x
        · simp [S,h,minus,addBoard,mu]
        by_cases j : i=v
        · simp [S,j,minus,addBoard,mv]
        simp [S,minus,addBoard,o i h j]
      intro i g
      rw [o i (fun a => g (.inl a.symm)) (fun a => g (.inr (a.symm ▸ e))),fixed i g]
  obtain ⟨B,r,j⟩ := f.hit
  rw [(inv B r).2 y gap] at j
  simp [addBoard,zero,cl] at j

omit [DecidableEq V] in
/-- The first real hit either pays the pivot or consumes a remote mark. -/
theorem first_payment (f : Free G x y C A Q U M t) (cl : A y = 0)
    (extra : Extra D A) :
    Solves G U y ∨ ∃ i, 0 < M i ∧ Solves G U i := by
  obtain ⟨B,r,p⟩ := f.hit
  have a : Extra M M := fun i => ⟨Nat.le_trans (f.marks i) (extra i).1,fun u => u⟩
  rcases first_hit a r with hit|⟨T,q,rfl⟩
  · exact .inr hit
  have z : M y = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (f.marks _) (Nat.le_of_eq cl))
  exact .inl ⟨T,q,by simpa [addBoard,z] using p⟩

end Prepub.Reserve
