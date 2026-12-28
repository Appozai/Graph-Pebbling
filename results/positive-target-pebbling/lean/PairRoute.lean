import StrongTarget
import PairGrowth
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand
variable {V : Type} [DecidableEq V] {G : Graph V} {P S D : Board V} {r : Nat}
set_option maxHeartbeats 1500000

/-- As in Play.routeAux, route through the spare singletons using the tight
    cuts. The continuation may now use any theorem on the residual pairs. -/
theorem with_reserve (F : Board V) (val : Valid G P S D r)
    (done : ∀ A E : Board V, leBoard E D → mass G E + r = mass G D →
      mass G A + r = mass G P + mass G F → CoversDist G (scale 2 A) E) :
    CoversDist G (pile P S F) D := by
  induction hn : mass G P + mass G S using Nat.strongRecOn generalizing P S D F r with
  | ind n ih =>
    by_cases a : r = 0
    · subst r
      exact coversDist_mono G (fun z => Nat.le_add_right _ _) (done
        (addBoard P F) D (leBoard_refl _) rfl (by rw [mass_add,Nat.add_zero]))
    have lb : r ≤ mass G P := by
      have c := val ⟨fun _ => false,fun _ => false,by simp⟩
      have e : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
      simpa [cap,part,outside,mid,e] using c
    obtain ⟨x,hx⟩ := remove_one G P (by omega)
    have dx := mass_decAt G hx
    by_cases tight : ∃ c, cap G P S D c = r ∧ c.a x = false
    · obtain ⟨c,hc,cx,largestB⟩ := largest val x tight
      obtain ⟨y,cy,xy,good⟩ := useful val hx c hc cx
      have safe (d : Cut G) : r ≤ cap G P S D d ∧
          (cap G P S D d = r → d.a x = false → d.b y = false) :=
        ⟨val d,fun h k => largestB d h k y cy⟩
      rcases good with hd | ⟨ne,hs⟩
      · have v : Valid G (decAt P x) S (decAt D y) (r-1) := by
          intro d
          have h := safe d
          have hh : d.a x = false → d.b y = true → r < cap G P S D d := by
            intro u w
            have ne : cap G P S D d ≠ r := fun k => by have := h.2 k u; simp [w] at this
            omega
          have l := part_dec G (outside G d) hx
          have m := part_dec G d.b hd
          unfold cap at h hh ⊢
          unfold outside at l h hh ⊢
          cases u : d.a x <;> cases w : d.b y <;>
            simp [u,w] at l m h hh <;> omega
        have k := mass_decAt G hd
        have h := ih _ (show mass G (decAt P x)+mass G S < n by omega) F v (by
          intro A E es l g
          apply done A E (leBoard_trans es (by intro i; by_cases q : i=y <;> simp [decAt,q]))
          · omega
          · omega) rfl
        have b := coversDist_add G h (one_pair (show Near G x y from xy))
        rw [restore hd] at b
        apply coversDist_mono G _ b
        intro z
        have q := refund hx z
        unfold addBoard pile
        by_cases e : z = x <;> simp [single,e] at q ⊢ <;> omega
      · let P' := addBoard (decAt P x) (single y 1)
        have v : Valid G P' (decAt S y) D r := by
          intro d
          have h := safe d
          have hh : d.a x = false → d.b y = true → r < cap G P S D d := by
            intro u w
            have ne : cap G P S D d ≠ r := fun k => by have := h.2 k u; simp [w] at this
            omega
          have l := part_dec G (outside G d) hx
          have m := part_dec G (mid G d) hs
          have t := part_inc G (outside G d) (decAt P x) y
          have z := d.closed y y
          unfold cap at h hh ⊢
          unfold P'
          rw [t,show outside G d y = (!d.a y) by rfl]
          simp only [outside,mid] at l m h hh ⊢
          have cond : (if !(d.a y) then 1 else 0) + (if d.b y then 1 else 0) =
              (if d.b y && !(d.a y) then 1 else 0) + 1 := by
            cases i : d.a y
            · simp [Nat.add_comm]
            · simp [z i (.inl rfl)]
          cases u : d.a x <;> cases w : d.b y <;>
            simp [u,w] at l m h hh cond ⊢ <;> try omega
          simp only [cond,↓reduceIte]; omega
        have m : mass G P' = mass G P := by unfold P'; rw [mass_add,mass_single]; omega
        have l := mass_decAt G hs
        have h := ih _ (show mass G P'+mass G (decAt S y) < n by omega) F v (by rwa [m]) rfl
        have e : G.adj x y := xy.resolve_left ne
        have t : Step G (pile P S F) (pile P' (decAt S y) F) := by
          refine ⟨x,y,e,by unfold pile; omega,?_,?_,?_⟩
          · simp [pile,P',decAt,addBoard,single,ne]; omega
          · simp [pile,P',decAt,addBoard,single,Ne.symm ne]; omega
          · intro z u w; simp [pile,P',decAt,addBoard,single,u,w]
        obtain ⟨E,g,k⟩ := h
        exact ⟨E,reach_head t g,k⟩
    · have v : Valid G (decAt P x) S D r := by
        intro d
        have h := val d
        have k : cap G P S D d = r → d.a x ≠ false := fun l m => tight ⟨d,l,m⟩
        have l := part_dec G (outside G d) hx
        unfold cap at h k ⊢
        unfold outside at l h k ⊢
        cases u : d.a x <;> simp [u] at l k <;> omega
      have k := ih _ (show mass G (decAt P x)+mass G S < n by omega)
        (addBoard F (single x 1)) v (by
          intro A E es l g
          rw [mass_add,mass_single] at g
          exact done A E es l (by omega)) rfl
      apply coversDist_mono G _ k
      intro z
      have := refund hx z
      unfold pile addBoard; omega

end Prepub.Payment
