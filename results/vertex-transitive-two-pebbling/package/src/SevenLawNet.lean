import SevenLawTree

/-! # Spanning trees and integer weights -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Integer sum over a list. -/
def zsum : List V → (V → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + zsum l f

theorem zsum_le {l : List V} {f g : V → Int} (h : ∀ v, v ∈ l → f v ≤ g v) : zsum l f ≤ zsum l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    have := h a (List.mem_cons_self ..)
    have := ih fun v m => h v (List.mem_cons_of_mem _ m)
    simp only [zsum]; omega
theorem zsum_congr {l : List V} {f g : V → Int} (h : ∀ v, v ∈ l → f v = g v) : zsum l f = zsum l g :=
  Int.le_antisymm (zsum_le fun v m => by rw [h v m]; exact Int.le_refl _)
    (zsum_le fun v m => by rw [h v m]; exact Int.le_refl _)
theorem zsum_add (l : List V) (f g : V → Int) : zsum l (fun v => f v + g v) = zsum l f + zsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [zsum,ih]; omega
theorem zsum_mul (l : List V) (k : Int) (f : V → Int) : zsum l (fun v => k * f v) = k * zsum l f := by
  induction l with
  | nil => simp [zsum]
  | cons a l ih => simp only [zsum,ih,Int.mul_add]
theorem zsum_nat (l : List V) (f : V → Nat) : zsum l (fun v => (f v : Int)) = (total l f : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [zsum,total,ih]; omega
theorem zsum_zero (l : List V) : zsum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [zsum,ih]; rfl
theorem zsum_at {l : List V} (nd : l.Nodup) {w : V} (m : w ∈ l) (k : Int) :
    zsum l (fun v => if v = w then k else 0) = k := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.1 nd
    simp only [zsum]
    by_cases e : a = w
    · subst e
      have z : zsum l (fun v => if v = a then k else 0) = zsum l (fun _ => 0) :=
        zsum_congr fun v mv => if_neg fun (h : v = a) => na (h ▸ mv)
      rw [if_pos rfl,z,zsum_zero]
      omega
    · rw [if_neg e]
      cases m with
      | head => exact absurd rfl e
      | tail _ m => rw [ih nl m]; omega

namespace Net
/-- The sites of the tree. -/
def has : Net V → V → Prop
  | site v, x => x = v
  | graft T S, x => T.has x ∨ S.has x

theorem has_root (T : Net V) : T.has T.root := by
  induction T with
  | site v => exact rfl
  | graft T S ih _ => exact Or.inl ih

/-- A new site can be hung from any site of the tree. -/
theorem grow (T : Net V) {u w : V} : T.Fits G r → T.has u → G.adj w u → w ≠ r →
    ∃ T' : Net V, T'.root = T.root ∧ T'.Fits G r ∧ (∀ x, T'.has x ↔ T.has x ∨ x = w) ∧
      (∀ (C : Board V) x, T'.load C x = T.load C x + single w (C w) x) ∧
      ∀ f : V → Int, T'.worth f = T.worth f + f w := by
  induction T with
  | site v =>
    intro fit h e ne
    have h : u = v := h
    subst h
    exact ⟨graft (site u) (site w),rfl,⟨fit,ne,e⟩,fun x => Iff.rfl,fun C x => rfl,fun f => rfl⟩
  | graft T S ih ik =>
    intro fit h e ne
    obtain ⟨a,b,c⟩ := fit
    rcases h with h | h
    · obtain ⟨T',p,q,s,t,k⟩ := ih a h e ne
      refine ⟨graft T' S,p,⟨q,b,by rw [p]; exact c⟩,?_,?_,?_⟩
      · intro x; simp only [has,s]; constructor
        · rintro ((h|h)|h) <;> simp [h]
        · rintro ((h|h)|h) <;> simp [h]
      · intro C x; simp only [load,addBoard,t]; omega
      · intro f; simp only [worth,k]; omega
    · obtain ⟨S',p,q,s,t,k⟩ := ik b h e ne
      refine ⟨graft T S',rfl,⟨a,q,by rw [p]; exact c⟩,?_,?_,?_⟩
      · intro x; simp only [has,s]; constructor
        · rintro (h|(h|h)) <;> simp [h]
        · rintro ((h|h)|h) <;> simp [h]
      · intro C x; simp only [load,addBoard,t]; omega
      · intro f; simp only [worth,k]; omega

open Classical in
/-- **Spanning tree.** The component of `v` in the subgraph on `P` is the site set of a tree. -/
theorem span (P : V → Prop) (Pr : ¬ P r) {v : V} (Pv : P v) :
    ∃ T : Net V, T.Fits G r ∧ T.has v ∧ (∀ x, T.has x → P x) ∧
      (∀ x y, T.has x → P y → G.adj x y → T.has y) ∧
      (∀ Q : V → Prop, Q v → (∀ x y, Q x → P x → P y → G.adj x y → Q y) → ∀ x, T.has x → Q x) ∧
      (∀ (C : Board V) x, T.load C x = if T.has x then C x else 0) ∧
      (∀ f : V → Int, T.worth f = zsum G.verts (fun x => if T.has x then f x else 0)) := by
  have go : ∀ (m : Nat) (T : Net V),
      total G.verts (fun x => if T.has x then 0 else 1) = m → T.Fits G r → T.has v →
      (∀ x, T.has x → P x) →
      (∀ Q : V → Prop, Q v → (∀ x y, Q x → P x → P y → G.adj x y → Q y) → ∀ x, T.has x → Q x) →
      (∀ (C : Board V) x, T.load C x = if T.has x then C x else 0) →
      (∀ f : V → Int, T.worth f = zsum G.verts (fun x => if T.has x then f x else 0)) →
      ∃ T : Net V, T.Fits G r ∧ T.has v ∧ (∀ x, T.has x → P x) ∧
        (∀ x y, T.has x → P y → G.adj x y → T.has y) ∧
        (∀ Q : V → Prop, Q v → (∀ x y, Q x → P x → P y → G.adj x y → Q y) → ∀ x, T.has x → Q x) ∧
        (∀ (C : Board V) x, T.load C x = if T.has x then C x else 0) ∧
        (∀ f : V → Int, T.worth f = zsum G.verts (fun x => if T.has x then f x else 0)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro T size fit hv inP least ld wo
      by_cases done : ∀ x y, T.has x → P y → G.adj x y → T.has y
      · exact ⟨T,fit,hv,inP,done,least,ld,wo⟩
      · have ex : ∃ x y, T.has x ∧ P y ∧ G.adj x y ∧ ¬ T.has y := by
          apply Classical.byContradiction
          intro no
          exact done fun x y a b c => Classical.byContradiction fun d => no ⟨x,y,a,b,c,d⟩
        obtain ⟨x,y,hx,py,e,ny⟩ := ex
        obtain ⟨T',_,fit',has',ld',wo'⟩ := grow (G := G) (r := r) T fit hx (G.symm e)
          (fun h => Pr (h ▸ py))
        have count : total G.verts (fun x => if T'.has x then 0 else 1) + 1 =
            total G.verts (fun x => if T.has x then 0 else 1) := by
          have one : total G.verts (single y 1) = 1 := mass_single G y 1
          have sum := total_add G.verts (fun x => if T'.has x then 0 else 1) (single y 1)
          have same : total G.verts (fun x => (if T'.has x then 0 else 1) + single y 1 x) =
              total G.verts (fun x => if T.has x then 0 else 1) := by
            apply total_congr
            intro z _
            by_cases zy : z = y
            · subst zy; simp [has',ny,single]
            · simp [has',zy,single]
          omega
        refine ih _ (by omega) T' rfl fit' ((has' v).2 (Or.inl hv)) ?_ ?_ ?_ ?_
        · intro z h
          rcases (has' z).1 h with h | h
          · exact inP z h
          · exact h ▸ py
        · intro Q Qv cl z h
          rcases (has' z).1 h with h | h
          · exact least Q Qv cl z h
          · exact h ▸ cl x y (least Q Qv cl x hx) (inP x hx) py e
        · intro C z
          rw [ld',ld]
          by_cases zy : z = y
          · subst zy; simp [has',ny,single]
          · simp [has',zy,single]
        · intro f
          rw [wo',wo,← zsum_at G.nodup (G.complete y) (f y),← zsum_add]
          apply zsum_congr
          intro z _
          by_cases zy : z = y
          · subst zy; simp [has',ny]
          · simp [has',zy]
  refine go _ (site v) rfl (fun h => Pr (h ▸ Pv)) rfl (fun x h => ?_) (fun Q q _ x h => ?_) ?_ ?_
  · have h : x = v := h
    exact h ▸ Pv
  · have h : x = v := h
    exact h ▸ q
  · intro C x
    by_cases e : x = v
    · subst e; simp [load,single,has]
    · simp [load,single,has,e]
  · intro f
    show f v = _
    rw [← zsum_at G.nodup (G.complete v) (f v)]
    apply zsum_congr
    intro x _
    by_cases e : x = v
    · subst e; simp [has]
    · simp [has,e]
end Net
end Seven
#print axioms Seven.Net.span
