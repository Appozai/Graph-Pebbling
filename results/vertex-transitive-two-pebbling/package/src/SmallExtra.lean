import SmallPeak
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.SmallPrice
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v g : V}
  {B : Board V} {c : Connected G} {T U : V → Prop}

def heavy (G : Graph V) (r : V) (B : Board V) (i : V) := distant G r i ∧ 4≤B i
def busy (G : Graph V) (r : V) (B : Board V) (i : V) := middle G r i ∧ 2≤B i

theorem Stock.no_pair (h : Stock G c r B) (d : heavy G r B x)
    (k : middle G r u) (e : G.adj x u) : B u≤1 := by
  apply Nat.le_of_not_gt; intro t
  obtain ⟨g,a,f⟩ := k.2
  have w := send (send (meet (parcel e 2)
    (show Delivers G (single u 2) u 2 from ⟨_,.refl _,by simp [single]⟩)) a (k:=2) (by decide)) f (k:=1) (by decide)
  apply h.ban _ (by rw [mass_add,mass_single,mass_single]; have := high_price c d.1; omega) w
  intro i
  by_cases j : i=x
  · subst i; simp [addBoard,single,ne e,d.2]
  by_cases s : i=u
  · subst i; simp [addBoard,single,j]; omega
  simp [addBoard,single,j,s]

theorem Stock.off {i : V} (h : Stock G c r B) (d : distant G r x) (b : 6≤B x)
    (l : piRooted G c r 1+7 ≤ mass G B) (s : SmallPrice.helpers B x i) (t : ¬distant G r i) :
    remote G B x i := by
  refine ⟨s,?_⟩; intro e
  have k : Exit G r i := Classical.byContradiction
    (fun no => t ⟨⟨fun z => d.1.2 (z ▸ e),fun a => d.2 ⟨_,e,a⟩⟩,no⟩)
  obtain ⟨g,a,f⟩ := k
  have w := send (send (meet (parcel e 3)
    (show Delivers G (single i 1) i 1 from ⟨_,.refl _,by simp [single]⟩)) a (k:=2) (by decide)) f (k:=1) (by decide)
  have z := EccTwo.cheap_forbidden c h.fail.1 _ (by
    intro y; by_cases j : y=x
    · subst y; simp [addBoard,single,ne e]; omega
    by_cases q : y=i
    · subst y; simp [addBoard,single,j,s.2]
    simp [addBoard,single,j,q]) w
  rw [mass_add,mass_single,mass_single] at z; omega

theorem Stock.seven (h : Stock G c r B) (w : Prism.Within G r)
    (l : piRooted G c r 1+8 ≤ mass G B) (x : V) : B x≤7 := by
  apply Nat.le_of_not_gt; intro t
  obtain ⟨k,j,a⟩ := w x
  have z : (2:Nat)^k ≤ 8 := Nat.pow_le_pow_right (by decide) j
  have m : leBoard (single x 8) B := by
    intro i; by_cases b : i=x <;> simp [single,b] <;> omega
  have := EccTwo.cheap_forbidden c h.fail.1 _ m
    (delivers_of_walkLen G a (by simp [single]; omega))
  rw [mass_single] at this; omega

theorem Stock.extra (h : Stock G c r B) (w : Prism.Within G r) (d : distant G r x)
    (p : piRooted G c r 1≤9) (l : 2*piRooted G c r 1 ≤ mass G B+1) : B x≤5 := by
  classical
  apply Nat.le_of_not_gt; intro b
  have m := high_price c d
  have j := h.remotes d (by omega) p
  have q := deep_size c d
  have rmt (i) (t : 1≤B i) (s : ¬distant G r i) : remote G B x i :=
    h.off d b (by omega) ⟨fun a => s (a ▸ d),t⟩ s
  have l8 : piRooted G c r 1+8 ≤ mass G B := by
    by_cases k : piRooted G c r 1=8
    · have z : oddCount G B ≤ count G (distant G r) + count G (remote G B x) := by
        unfold oddCount count mass; rw [filter_len_eq_total_prop,←total_add]
        apply total_le_total; intro i _
        by_cases a : distant G r i
        · simp [mark,a]; split <;> omega
        by_cases t : 1≤B i
        · simp [mark,rmt _ t a]; split <;> omega
        simp [show B i=0 by omega]
      have := h.fail.2; omega
    omega
  have bound : mass G B ≤ 3*count G (distant G r) + 4*count G (heavy G r B) +
      3*count G (remote G B x) := by
    unfold count mass; rw [←total_scale_left,←total_scale_left,←total_scale_left,←total_add,←total_add]
    apply total_le_total; intro i _
    by_cases a : distant G r i
    · have := h.seven w l8 i
      by_cases v : 4≤B i <;> simp [mark,heavy,a,v] <;> omega
    by_cases t : 1≤B i
    · have k : B i≤3 := by
        by_cases e : G.adj i r
        · have := h.gate e; omega
        have z : Exit G r i := Classical.byContradiction
          (fun no => a ⟨⟨fun s => by subst i; have := h.zero; omega,e⟩,no⟩)
        obtain ⟨g,u,v⟩ := z
        exact (thm_odd2pp_failure_structure_part4 G c r _ (Nat.le_refl _) B h.fail).1 i g u v
      simp [mark,rmt i t a]; omega
    omega
  have inc := sub (T:=heavy G r B) (U:=distant G r) G (fun _ s => s.1)
  have many : 2≤count G (heavy G r B) := by omega
  have same (i) (t : distant G r i) : heavy G r B i := by
    apply Classical.byContradiction; intro n
    obtain ⟨y,z,u,s,k⟩ := two_sel G _ many
    have := Zero.many_sites (T:=distant G r) G [y,z,i]
      (by simp [u,show y≠i from fun p => n (p ▸ s), show z≠i from fun p => n (p ▸ k)]) (by
        intro v a; simp only [List.mem_cons,List.not_mem_nil,or_false] at a
        rcases a with rfl|rfl|rfl
        · exact s.1
        · exact k.1
        exact t)
    simp at this; omega
  have low : mass G B ≤ 7*count G (distant G r) + count G (remote G B x) := by
    unfold count mass; rw [←total_scale_left,←total_add]
    apply total_le_total; intro i _
    by_cases a : distant G r i
    · have := h.seven w l8 i; simp [mark,a]; omega
    by_cases t : 1≤B i
    · have k : B i≤1 := by
        by_cases e : G.adj i r
        · exact h.gate e
        have z : middle G r i := by
          have f : Away G r i := ⟨fun s => by subst i; have := h.zero; omega,e⟩
          exact ⟨f,Classical.byContradiction (fun no => a ⟨f,no⟩)⟩
        obtain ⟨v,b,u⟩ := hit_all c d (by omega) z
        exact h.no_pair (same _ b) z u
      simp [mark,rmt i t a]; omega
    omega
  omega
end Prepub.SmallPrice
