import SevenBalance
import SevenPass

/-! # Smallest wins and where their lines come from
    `strict_flow`: a win has a flow without cycles and without detours between adjacent sites.
    `dry`: a site with no gaining site before it receives nothing.
    `one_line`: if only one site before `u` and `w` gains, and by one line, then `u` and `w` do not both receive, unless one is
    before the other. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- **No detours.** A smallest win never sends a line the long way round between two adjacent sites. -/
theorem strict_flow {C : Board V} (h : Solves G C r) :
    ∃ m, Flow G r C m ∧ Sourced G m ∧ ∀ a c b, G.adj a b → 0 < m a c → ¬ PathTo m c b := by
  obtain ⟨m,f⟩ := flow_of_win h
  have all : ∀ (k : Nat) (m : Arcs V), size G m = k → Flow G r C m →
      ∃ m, Flow G r C m ∧ Sourced G m ∧ ∀ a c b, G.adj a b → 0 < m a c → ¬ PathTo m c b := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m e f
      by_cases src : Sourced G m
      · by_cases ok : ∀ a c b, G.adj a b → 0 < m a c → ¬ PathTo m c b
        · exact ⟨m,f,src,ok⟩
        · have : ∃ a w b, G.adj a b ∧ 0 < m a w ∧ PathTo m w b := by
            apply Classical.byContradiction; intro no
            exact ok fun a c b x y z => no ⟨a,c,b,x,y,z⟩
          obtain ⟨a,w,b,adj,mw,q⟩ := this
          have ar : a ≠ r := fun q => by have := f.stop w; rw [q] at mw; omega
          have wb : w ≠ b := fun e => PathTo.irrefl src (e ▸ q)
          have wr : w ≠ r := fun e => by rw [e] at q; exact path_not_root f.stop q
          have aw : a ≠ w := fun e => by rw [← e] at mw; exact PathTo.irrefl src (.edge mw)
          have ab : a ≠ b := adj_ne adj
          have nwa : ¬ PathTo m w a := fun p => PathTo.irrefl src (.step mw p)
          obtain ⟨m1,c⟩ := cut_path src q
          have arc : 0 < m1 a w := by rw [c.same a w aw nwa]; exact mw
          have small : size G m1 < size G m := total_lt (fun x _ => c.out_le x) (G.complete w) (by have := c.out; omega)
          have sz : size G (put (take m1 a w) a b) = size G m1 := by
            have h1 := size_put (G:=G) (take m1 a w) a w
            rw [put_take arc] at h1; rw [size_put]; omega
          refine ih _ (by rw [sz]; omega) (put (take m1 a w) a b) rfl ⟨fun x y h => ?_,fun y => ?_,?_,fun v vr => ?_⟩
          · unfold put at h
            by_cases k : x = a ∧ y = b
            · rw [k.1,k.2]; exact adj
            · rw [if_neg k] at h
              have := take_le m1 a w x y; have := c.le x y
              exact f.adj x y (by omega)
          · have := f.stop y; have := c.le r y; have := take_le m1 a w r y
            unfold put; rw [if_neg fun k => ar k.1.symm]; omega
          · have h1 := f.hit
            have h2 := c.keep r
            have z : ∀ {n : Arcs V}, (∀ y, n r y = 0) → outOf G n r = 0 := fun h => total_zero_of_all_zero fun y _ => h y
            rw [z f.stop,z fun y => by have := f.stop y; have := c.le r y; omega,if_neg wr.symm] at h2
            have h3 := take_into (G:=G) arc r
            rw [if_neg wr.symm] at h3
            rw [into_put]; omega
          · have h1 := f.bal v vr
            have h2 := c.keep v
            have h3 := take_into (G:=G) arc v
            have h4 := take_out (G:=G) arc v
            have h5 := c.out_le v
            have h6 := c.out
            rw [into_put,out_put]
            by_cases e1 : v = a
            · subst e1; rw [if_neg aw] at h2 h3; rw [if_pos rfl] at h4; rw [if_neg ab] at h2 ⊢; rw [if_pos rfl]; omega
            · by_cases e2 : v = w
              · subst e2; rw [if_pos rfl] at h2 h3; rw [if_neg e1] at h4 ⊢; rw [if_neg wb] at h2 ⊢; omega
              · rw [if_neg e2] at h2 h3; rw [if_neg e1] at h4 ⊢; omega
      · obtain ⟨m',f',lt⟩ := f.shrink src
        exact ih _ (by omega) m' rfl f'
  exact all _ m rfl f

variable {m : Arcs V}

theorem before_dry (src : Sourced G m) {R : V → Prop} (dis : ∀ v, R v → ∀ t, R t → ¬ PathTo m v t)
    (gain : ∀ v t, R t → PathTo m v t → outOf G m v ≤ into G m v) {t : V} (ht : R t) : into G m t = 0 := by
  classical
  have h := lines (G:=G) (m:=m) (Y:=fun v => ∃ t, R t ∧ PathTo m v t) (R:=R) (g:=fun _ => 0) (l:=fun _ => 0)
    (fun a b ab h => by
      rcases h with ⟨t,k,p⟩ | k
      · exact ⟨t,k,.step ab p⟩
      · exact ⟨b,k,.edge ab⟩)
    (fun v k ⟨t,k',p⟩ => dis v k t k' p) (fun v ⟨t,k,p⟩ => by have := gain v t k p; omega)
  have z : total G.verts (fun v => if (∃ t, R t ∧ PathTo m v t) then 0 else 0) = 0 :=
    total_zero_of_all_zero fun v _ => by split <;> rfl
  rw [z] at h
  have one : (if R t then into G m t else 0) ≤ total G.verts (fun v => if R v then into G m v else 0) := by
    refine Nat.le_trans (Nat.le_of_eq (total_ite_eq G.nodup (G.complete t) (if R t then into G m t else 0)).symm) (total_le_total fun v _ => ?_)
    by_cases e : v = t
    · subst e; rw [if_pos rfl]; exact Nat.le_refl _
    · rw [if_neg e]; exact Nat.zero_le _
  rw [if_pos ht] at one; omega

theorem dry (src : Sourced G m) {t : V} (gain : ∀ v, PathTo m v t → outOf G m v ≤ into G m v) : into G m t = 0 :=
  before_dry src (R:=fun v => v = t) (fun v h t' h' p => by rw [h,h'] at p; exact PathTo.irrefl src p)
    (fun v t' h p => gain v (h ▸ p)) rfl

/-- One gaining site `s`, good for one line. -/
theorem one_line (src : Sourced G m) {s u w : V} (ne : u ≠ w) (uw : ¬ PathTo m u w) (wu : ¬ PathTo m w u)
    (gain : ∀ v, PathTo m v u ∨ PathTo m v w → outOf G m v ≤ into G m v + if v = s then 1 else 0) :
    into G m u + into G m w ≤ 1 := by
  classical
  have h := lines (G:=G) (m:=m) (Y:=fun v => PathTo m v u ∨ PathTo m v w) (R:=fun v => v = u ∨ v = w)
    (g:=fun v => if v = s then 1 else 0) (l:=fun _ => 0)
    (fun a b ab h => by
      rcases h with (p | p) | (p | p)
      · exact .inl (.step ab p)
      · exact .inr (.step ab p)
      · exact .inl (.edge (p ▸ ab))
      · exact .inr (.edge (p ▸ ab)))
    (fun v k p => by
      rcases k with k | k <;> rw [k] at p <;> rcases p with p | p
      · exact PathTo.irrefl src p
      · exact uw p
      · exact wu p
      · exact PathTo.irrefl src p)
    (fun v p => by have := gain v p; omega)
  have a : total G.verts (fun v => if PathTo m v u ∨ PathTo m v w then (if v = s then 1 else 0) else 0) ≤ 1 := by
    refine Nat.le_trans (total_le_total fun v _ => ?_) (Nat.le_of_eq (total_ite_eq G.nodup (G.complete s) 1))
    split <;> omega
  have b : into G m u + into G m w ≤ total G.verts (fun v => if v = u ∨ v = w then into G m v else 0) := by
    rw [← total_ite_eq G.nodup (G.complete u) (into G m u),← total_ite_eq G.nodup (G.complete w) (into G m w),← total_add]
    refine total_le_total fun v _ => ?_
    by_cases e : v = u
    · subst e; simp only [if_true,true_or,if_neg ne]; omega
    · by_cases e' : v = w
      · subst e'; simp only [if_true,or_true,if_neg e]; omega
      · simp only [if_neg e,if_neg e']; omega
  omega

/-- With one gaining site before `u`, at most one arc enters `u`. -/
theorem one_enters (src : Sourced G m) {s u : V}
    (gain : ∀ v, PathTo m v u → outOf G m v ≤ into G m v + if v = s then 1 else 0) : into G m u ≤ 1 := by
  classical
  have h := lines (G:=G) (m:=m) (Y:=fun v => PathTo m v u) (R:=fun v => v = u)
    (g:=fun v => if v = s then 1 else 0) (l:=fun _ => 0)
    (fun a b ab h => by
      rcases h with p | p
      · exact .step ab p
      · exact .edge (p ▸ ab))
    (fun v k p => by rw [k] at p; exact PathTo.irrefl src p) (fun v p => by have := gain v p; omega)
  have a : total G.verts (fun v => if PathTo m v u then (if v = s then 1 else 0) else 0) ≤ 1 := by
    refine Nat.le_trans (total_le_total fun v _ => ?_) (Nat.le_of_eq (total_ite_eq G.nodup (G.complete s) 1))
    split <;> omega
  have b : into G m u ≤ total G.verts (fun v => if v = u then into G m v else 0) := by
    refine Nat.le_trans (Nat.le_of_eq (total_ite_eq G.nodup (G.complete u) (into G m u)).symm) (total_le_total fun v _ => ?_)
    by_cases e : v = u
    · subst e; simp only [if_true]; omega
    · simp only [if_neg e]; omega
  omega
end Seven
#print axioms Seven.strict_flow
#print axioms Seven.one_line
