import PaperF_Universal
import LocalTools

open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub
set_option maxHeartbeats 800000
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Left outputs, left inputs. Staying at a site is allowed. -/
structure Cut (G : Graph V) where
  a : V → Bool
  b : V → Bool
  closed : ∀ x y, a x = true → x = y ∨ G.adj x y → b y = true

def part (p : V → Bool) (C : Board V) := mass G (fun x => if p x then C x else 0)
def outside (c : Cut G) (x : V) := !(c.a x)
def mid (c : Cut G) (x : V) := c.b x && !(c.a x)
def cap (P S D : Board V) (c : Cut G) :=
  part G (outside G c) P + part G (mid G c) S + part G c.b D
def Valid (P S D : Board V) (r : Nat) := ∀ c, r ≤ cap G P S D c

theorem part_dec (p : V → Bool) {C : Board V} {x : V} (h : 1 ≤ C x) :
    part G p (decAt C x) + (if p x then 1 else 0) = part G p C := by
  let f := fun z => if p z then C z else 0
  have a : f = addBoard (fun z => if p z then decAt C x z else 0) (single x (if p x then 1 else 0)) := by
    funext z
    by_cases e : z = x
    · subst z; cases q : p x <;> simp [f,addBoard,decAt,single,q]; omega
    simp [f,addBoard,decAt,single,e]
  change _ = mass G f
  rw [a,mass_add,mass_single]; rfl

theorem part_inc (p : V → Bool) (C : Board V) (x : V) :
    part G p (addBoard C (single x 1)) = part G p C + (if p x then 1 else 0) := by
  have h : 1 ≤ addBoard C (single x 1) x := by simp [addBoard,single]
  have k := part_dec G p h
  have a : decAt (addBoard C (single x 1)) x = C := by
    funext z; by_cases e : z = x <;> simp [decAt,addBoard,single,e]
  rw [a] at k
  exact k.symm

def unionCut (c d : Cut G) : Cut G where
  a x := c.a x || d.a x
  b x := c.b x || d.b x
  closed x y h e := by
    simp only [Bool.or_eq_true] at h ⊢
    exact h.imp (fun a => c.closed x y a e) (fun a => d.closed x y a e)

def interCut (c d : Cut G) : Cut G where
  a x := c.a x && d.a x
  b x := c.b x && d.b x
  closed x y h e := by
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨c.closed x y h.1 e,d.closed x y h.2 e⟩

omit [DecidableEq V] in
theorem submod (P S D : Board V) (c d : Cut G) :
    cap G P S D (unionCut G c d) + cap G P S D (interCut G c d) ≤
    cap G P S D c + cap G P S D d := by
  unfold cap part mass
  simp only [← total_add]
  apply total_le_total
  intro x _
  cases h : c.a x <;> cases i : c.b x <;> cases j : d.a x <;> cases k : d.b x <;>
    simp [outside,mid,unionCut,interCut,h,i,j,k] <;> omega

variable {G} {P S D : Board V} {r : Nat}

theorem largest (val : Valid G P S D r) (x : V)
    (ht : ∃ c, cap G P S D c = r ∧ c.a x = false) :
    ∃ c, cap G P S D c = r ∧ c.a x = false ∧
      ∀ d, cap G P S D d = r → d.a x = false → ∀ y, c.b y = false → d.b y = false := by
  let w := fun c : Cut G => mass G (fun z => if c.b z then 0 else 1)
  obtain ⟨d,hd⟩ := ht
  obtain ⟨_,⟨c,hc,hx,rfl⟩,low⟩ := nat_least
    (fun n => ∃ c, cap G P S D c = r ∧ c.a x = false ∧ w c = n)
    ⟨w d,d,hd.1,hd.2,rfl⟩
  refine ⟨c,hc,hx,?_⟩
  intro f hf hfx y hy
  cases e : f.b y with
  | false => rfl
  | true =>
    exfalso
    have a := submod G P S D c f
    have b := val (interCut G c f)
    have u := val (unionCut G c f)
    have l : w (unionCut G c f) + 1 ≤ w c := by
      have m : leBoard (addBoard (fun z => if (unionCut G c f).b z then 0 else 1) (single y 1))
          (fun z => if c.b z then 0 else 1) := by
        intro z
        by_cases q : z = y
        · subst z; simp [addBoard,single,unionCut,hy,e]
        cases k : c.b z <;> simp [addBoard,single,unionCut,q,k] <;> split <;> omega
      have k := mass_mono G m
      rw [mass_add,mass_single] at k
      exact k
    exact low _ l ⟨unionCut G c f,by omega,by simp [unionCut,hx,hfx],rfl⟩

/-- Adding the excluded output to a tight cut must open a useful arc. -/
theorem useful (val : Valid G P S D r) {x : V} (hp : 1 ≤ P x)
    (c : Cut G) (hc : cap G P S D c = r) (hx : c.a x = false) :
    ∃ y, c.b y = false ∧ (x = y ∨ G.adj x y) ∧
       (1 ≤ D y ∨ (x ≠ y ∧ 1 ≤ S y)) := by
  classical
  apply Classical.byContradiction
  intro no
  let d : Cut G := {
    a := fun z => c.a z || decide (x = z)
    b := fun z => c.b z || decide (x = z ∨ G.adj x z)
    closed := by
      intro z y h e
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h ⊢
      rcases h with h|rfl
      · exact .inl (c.closed _ _ h e)
      · exact .inr e }
  have a : part G (outside G d) P ≤ part G (outside G c) (decAt P x) := by
    apply mass_mono
    intro z
    by_cases q : x = z
    · subst z; simp [outside,d]
    simp [outside,d,q,decAt,Ne.symm q]
  have b : part G (mid G d) S + part G d.b D ≤ part G (mid G c) S + part G c.b D := by
    unfold part mass; rw [← total_add,← total_add]
    apply total_le_total
    intro y _
    by_cases e : x = y ∨ G.adj x y
    · cases m : c.b y with
      | true => cases n : c.a y <;> simp [mid,d,m,n] <;> split <;> omega
      | false =>
        have hd : D y = 0 := by
          by_cases l : 1 ≤ D y
          · exact False.elim (no ⟨y,m,e,.inl l⟩)
          omega
        by_cases q : x = y
        · simp [mid,d,m,q,hd]
        have hs : S y = 0 := by
          by_cases l : 1 ≤ S y
          · exact False.elim (no ⟨y,m,e,.inr ⟨q,l⟩⟩)
          omega
        simp [mid,hs,hd]
    · have q : x ≠ y := fun h => e (.inl h)
      simp [mid,d,q,show ¬ G.adj x y from fun h => e (.inr h)]
  have k := part_dec G (outside G c) hp
  rw [show outside G c x = true by simp [outside,hx]] at k
  have l := val d
  unfold cap at hc l
  simp only [↓reduceIte] at k
  omega
end Prepub
