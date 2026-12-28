import Routing
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub
variable {V : Type} [DecidableEq V] {G : Graph V} {P S D : Board V} {r : Nat}
set_option maxHeartbeats 1500000

def Near (G : Graph V) (x y : V) := x = y ∨ G.adj x y
def Shared (G : Graph V) := ∀ t x y, ¬ Near G x t → ¬ Near G y t →
  ∃ z, G.adj x z ∧ G.adj y z ∧ G.adj z t

omit [DecidableEq V] in
theorem remove_one (G : Graph V) (C : Board V) (h : 1 ≤ mass G C) :
    ∃ x, 1 ≤ C x := by
  apply Classical.byContradiction
  intro no
  have z : mass G C = 0 := total_zero_of_all_zero (by
    intro x _
    by_cases a : 1 ≤ C x
    · exact False.elim (no ⟨x,a⟩)
    omega)
  omega

theorem one_pair {x t : V} (h : Near G x t) :
    CoversDist G (single x 2) (single t 1) := by
  rcases h with rfl|h
  · exact ⟨_,.refl _,fun v => by unfold single; split <;> omega⟩
  exact ⟨_,reach_edge_push G h 1,leBoard_refl _⟩

theorem two_pairs (sh : Shared G) (x y t : V) :
    CoversDist G (addBoard (single x 2) (single y 2)) (single t 1) := by
  by_cases a : Near G x t
  · exact coversDist_mono G (fun z => Nat.le_add_right _ _) (one_pair a)
  by_cases b : Near G y t
  · exact coversDist_mono G (fun z => Nat.le_add_left _ _) (one_pair b)
  obtain ⟨z,u,v,w⟩ := sh t x y a b
  have l := reach_add G (reach_edge_push G u 1) (reach_edge_push G v 1)
  rw [show addBoard (single z 1) (single z 1) = single z 2 by
    funext i; unfold addBoard single; split <;> rfl] at l
  exact ⟨_,reach_trans l (reach_edge_push G w 1),leBoard_refl _⟩

theorem refund {C : Board V} {x : V} (h : 1 ≤ C x) (z : V) :
    decAt C x z + single x 1 z = C z := by
  by_cases a : z = x
  · subst z; simp [decAt,single]; omega
  simp [decAt,single,a]

theorem restore {C : Board V} {x : V} (h : 1 ≤ C x) :
    addBoard (decAt C x) (single x 1) = C := funext (refund h)

omit [DecidableEq V] in
theorem noDemand (G : Graph V) (C : Board V) (h : mass G D = 0) : CoversDist G C D :=
  ⟨_,.refl _,fun v => by
    have := le_total_of_mem (f:=D) (G.complete v)
    unfold mass at h; omega⟩

theorem reserve_play (sh : Shared G) (h : 2 * mass G D ≤ mass G P) :
    CoversDist G (fun z => 2*P z) D := by
  induction hn : mass G D using Nat.strongRecOn generalizing P D with
  | ind n ih =>
    by_cases e : n = 0
    · exact noDemand G _ (by omega)
    obtain ⟨t,ht⟩ := remove_one G D (by omega)
    obtain ⟨x,hx⟩ := remove_one G P (by omega)
    have m := mass_decAt G hx
    obtain ⟨y,hy⟩ := remove_one G (decAt P x) (by omega)
    have l := mass_decAt G hy
    have k := mass_decAt G ht
    have a := ih (mass G (decAt D t)) (by omega) (P:=decAt (decAt P x) y)
      (D:=decAt D t) (by omega) rfl
    have b := coversDist_add G a (two_pairs sh x y t)
    rw [restore ht] at b
    apply coversDist_mono G _ b
    intro z
    have hx' := refund hx z
    have hy' := refund hy z
    unfold addBoard
    have q : ∀ i, single i 2 z = 2 * single i 1 z := by
      intro i; unfold single; split <;> omega
    rw [q x,q y]; dsimp; omega

def pile (P S F : Board V) : Board V := fun z => 2*(P z+F z)+S z

theorem routeAux (sh : Shared G ∨ mass G D ≤ r) (F : Board V) (val : Valid G P S D r)
    (budget : 2 * mass G D ≤ mass G P + mass G F + r) :
    CoversDist G (pile P S F) D := by
  induction hn : mass G P + mass G S using Nat.strongRecOn generalizing P S D F r with
  | ind n ih =>
    by_cases a : r = 0
    · have b : 2 * mass G D ≤ mass G (addBoard P F) := by rw [mass_add]; omega
      rcases sh with sh|full
      · exact coversDist_mono G (fun z => Nat.le_add_right _ _) (reserve_play sh b)
      exact noDemand G _ (by omega)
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
        have h := ih _ (show mass G (decAt P x)+mass G S < n by omega) (sh.imp_right (fun h => by omega)) F v (by omega) rfl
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
        have h := ih _ (show mass G P'+mass G (decAt S y) < n by omega) (sh.imp_right (fun h => by omega)) F v (by omega) rfl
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
        sh (addBoard F (single x 1)) v (by rw [mass_add,mass_single]; omega) rfl
      apply coversDist_mono G _ k
      intro z
      have := refund hx z
      unfold pile addBoard; omega

theorem route (sh : Shared G) (F : Board V) (val : Valid G P S D r)
    (budget : 2 * mass G D ≤ mass G P + mass G F + r) :
    CoversDist G (pile P S F) D := routeAux (.inl sh) F val budget
end Prepub
