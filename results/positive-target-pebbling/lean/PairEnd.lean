import PairExchange
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

/-- Any two pairs plus the untouched singletons can hit some request.
    Their locations may be prescribed entirely independently of C. -/
theorem any_hit (h : Connected G) (pos : 0 < mass G D)
    (cash : piK G h (mass G D)+1 ≤ 4*mass G D + mass G S + supportSize G D)
    (x z : V) : ∃ w, 0 < D w ∧ Pays G S x z w := by
  obtain ⟨y,hy⟩ := TargetSaving.positive G D pos
  let T := decAt (marks D) y
  have a : Extra D T := by
    intro i
    by_cases e : i = y
    · simp [T,decAt,e,marks,hy]
    simp [T,decAt,e,marks]; split <;> omega
  have m := mass_decAt G (B:=marks D) (v:=y) (by simp [marks,hy])
  rw [marks_count] at m
  let R := addBoard (addBoard (scale 2 (tokens x z)) S) T
  have rich : 2 ≤ R x := by simp [R,addBoard,scale,tokens,single]; omega
  have b : piK G h (mass G D - 1 + 1) ≤ mass G R + (mass G D - 1)*4 := by
    rw [Nat.sub_add_cancel pos]
    unfold R T tokens
    rw [mass_add,mass_add,scale_mass,mass_add,mass_single,mass_single]; omega
  obtain ⟨i,hi,t⟩ := hit a hy (by simp [T,decAt,marks,hy]) (last_hit h rich b y)
  exact ⟨i,hi,delivers_iff_coversDist_single.mp t⟩

omit [DecidableEq V] in
theorem assemble (C : Board V) : addBoard (scale 2 (pairs C)) (spare C) = C := by
  funext i; simp only [scale,pairs,spare,addBoard]; omega

theorem Zone.play (p : Zone h C D c) : CoversDist G C D := by
  have eq := p.balance
  obtain ⟨x,z,_,_,_,_,_,_,r⟩ := p.reserve (leBoard_refl _) (leBoard_refl _) p.pos (by omega)
  obtain ⟨w,hw,k⟩ := any_hit (S:=spare C) h p.pos (by
    have := p.cash; have := decomp G C; omega) x z
  have play := r w hw k
  rw [assemble] at play
  exact play

theorem Balance.play (p : Balance h C D c f) (pos : 0 < f)
    (sel : SelectsFor G D 1) (two : ∀ i, 0 < D i → ReachTwo G i)
    (valid : Valid G (pairs C) (spare C) D f) (small : f < mass G D) :
    CoversDist G C D := by
  have balance := p.balance
  obtain ⟨B,sub,mB,g⟩ := retain_sources valid (by omega)
  obtain ⟨Y,sy,my,r⟩ := retain_targets g (by omega)
  have := minus_mass G sub
  have := minus_mass G sy
  have s : leBoard (minus D Y) D := fun _ => Nat.sub_le ..
  obtain ⟨x,z,y,W,L,a,b,j⟩ := greedy_leave (A:=minus (pairs C) B)
    (restricted sel s) (by omega) (by omega)
  have ep : pairs C = addBoard W (addBoard (addBoard B (single z 1)) (single x 1)) := by
    have k := subtract sub
    rw [a] at k
    rw [←k]; funext i; simp only [addBoard]; omega
  have ed : D = addBoard L (addBoard Y (single y 1)) := by
    have k := subtract sy
    rw [b] at k
    rw [←k]; funext i; simp only [addBoard]; omega
  have es : leBoard (addBoard Y (single y 1)) D := by
    rw [ed]; exact fun _ => Nat.le_add_left ..
  have val := valid_more r (D:=addBoard Y (single y 1)) (fun _ => Nat.le_add_right ..)
  have k := pair_rescue (x:=x) (z:=z) p pos two val es
    (by rw [mass_add,mass_single,my])
    (by rw [ep]; intro i; unfold addBoard; omega)
    (by rw [ep]; intro i; unfold addBoard; omega)
  rw [ed]; refine coversDist_mono G ?_ (coversDist_add G j k)
  intro i; have q := congrFun ep i
  simp only [stock,addBoard,scale,pairs,spare] at q ⊢; omega

end Prepub.Payment
