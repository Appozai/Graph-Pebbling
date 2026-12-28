import PairGates
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
variable {V : Type} {G : Graph V} {P D S : Board V} {f : Nat}

theorem meet_tight (ok : Valid G P S D f) {c d : Cut G}
    (a : cap G P S D c = f) (b : cap G P S D d = f) :
    cap G P S D (interCut G c d) = f ∧ cap G P S D (unionCut G c d) = f := by
  have := submod G P S D c d
  have := ok (interCut G c d)
  have := ok (unionCut G c d)
  omega

theorem part_sub (G : Graph V) (b : V → Bool) {A B : Board V} (s : leBoard A B) :
    part G b A ≤ part G b B := by
  apply mass_mono; intro i
  cases d : b i <;> simp [d,s i]

variable [DecidableEq V]

/-- Trim either endpoint of a valid routing, keeping the same rank. -/
theorem retain_sources (ok : Valid G P S D f) (enough : f ≤ mass G P) :
    ∃ B, leBoard B P ∧ mass G B = f ∧ Valid G B S D f := by
  induction n : mass G P using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases done : mass G P = f
    · exact ⟨_,leBoard_refl P,done,ok⟩
    have spare : ∃ x, 1 ≤ P x ∧ ∀ c : Cut G, cap G P S D c = f → c.a x = true := by
      by_cases any : ∃ c, cap G P S D c = f
      · obtain ⟨c,hc⟩ := any
        obtain ⟨_,⟨d,hd,rfl⟩,least⟩ := nat_least
          (fun k => ∃ d, cap G P S D d = f ∧ part G d.a P = k) ⟨_,c,hc,rfl⟩
        have dec : part G d.a P + part G (outside G d) P = mass G P := by
          unfold part mass; rw [←total_add]
          apply total_congr; intro i _
          cases q : d.a i <;> simp [outside,q]
        have h : 1 ≤ part G d.a P := by unfold cap at hd; omega
        obtain ⟨x,hx⟩ := remove_one G _ h
        cases u : d.a x with
        | false => simp [u] at hx
        | true =>
          simp [u] at hx
          refine ⟨x,hx,fun t ht => ?_⟩
          cases v : t.a x with
          | true => rfl
          | false =>
            have m : part G (interCut G d t).a P ≤ part G d.a (decAt P x) := by
              apply mass_mono; intro i
              by_cases q : i=x
              · subst i; simp [interCut,v]
              cases j : d.a i <;> cases k : t.a i <;> simp [interCut,j,k,decAt,q]
            have := part_dec G d.a hx
            rw [u] at this
            exact False.elim (least _ (show part G (interCut G d t).a P < part G d.a P by
              simp only [↓reduceIte] at this; omega) ⟨_,(meet_tight ok hd ht).1,rfl⟩)
      obtain ⟨x,hx⟩ := remove_one G P (by omega)
      exact ⟨x,hx,fun c hc => False.elim (any ⟨c,hc⟩)⟩
    obtain ⟨x,hx,sp⟩ := spare
    have val : Valid G (decAt P x) S D f := by
      intro c
      have k := ok c
      have z := sp c
      have g := part_dec G (outside G c) hx
      unfold cap at *
      cases q : c.a x <;> simp [outside,q] at g z <;> omega
    have := mass_decAt G hx
    obtain ⟨B,s,b,v⟩ := ih _ (by omega) val (by omega) rfl
    exact ⟨B,leBoard_trans s (by intro i; by_cases q : i=x <;> simp [decAt,q]),b,v⟩

theorem retain_targets (ok : Valid G P S D f) (enough : f ≤ mass G D) :
    ∃ B, leBoard B D ∧ mass G B = f ∧ Valid G P S B f := by
  induction n : mass G D using Nat.strongRecOn generalizing D with
  | ind n ih =>
    by_cases done : mass G D = f
    · exact ⟨_,leBoard_refl D,done,ok⟩
    have spare : ∃ x, 1 ≤ D x ∧ ∀ c : Cut G, cap G P S D c = f → c.b x = false := by
      by_cases any : ∃ c, cap G P S D c = f
      · obtain ⟨c,hc⟩ := any
        let rem := fun (c : Cut G) (i : V) => !c.b i
        obtain ⟨_,⟨d,hd,rfl⟩,least⟩ := nat_least
          (fun k => ∃ d, cap G P S D d = f ∧ part G (rem d) D = k) ⟨_,c,hc,rfl⟩
        have dec : part G d.b D + part G (rem d) D = mass G D := by
          unfold part mass; rw [←total_add]
          apply total_congr; intro i _
          cases q : d.b i <;> simp [rem,q]
        have h : 1 ≤ part G (rem d) D := by unfold cap at hd; omega
        obtain ⟨x,hx⟩ := remove_one G _ h
        cases u : d.b x with
        | true => simp [rem,u] at hx
        | false =>
          simp [rem,u] at hx
          refine ⟨x,hx,fun t ht => ?_⟩
          cases v : t.b x with
          | false => rfl
          | true =>
            have m : part G (rem (unionCut G d t)) D ≤ part G (rem d) (decAt D x) := by
              apply mass_mono; intro i
              by_cases q : i=x
              · subst i; simp [unionCut,rem,v]
              cases j : d.b i <;> cases k : t.b i <;> simp [unionCut,rem,j,k,decAt,q]
            have := part_dec G (rem d) hx
            rw [show rem d x = true by simp [rem,u]] at this
            exact False.elim (least _ (show part G (rem (unionCut G d t)) D < part G (rem d) D by
              simp only [↓reduceIte] at this; omega) ⟨_,(meet_tight ok hd ht).2,rfl⟩)
      obtain ⟨x,hx⟩ := remove_one G D (by omega)
      exact ⟨x,hx,fun c hc => False.elim (any ⟨c,hc⟩)⟩
    obtain ⟨x,hx,sp⟩ := spare
    have val : Valid G P S (decAt D x) f := by
      intro c
      have k := ok c
      have z := sp c
      have g := part_dec G c.b hx
      unfold cap at *
      cases q : c.b x <;> simp [q] at g z <;> omega
    have := mass_decAt G hx
    obtain ⟨B,s,b,v⟩ := ih _ (by omega) val (by omega) rfl
    exact ⟨B,leBoard_trans s (by intro i; by_cases q : i=x <;> simp [decAt,q]),b,v⟩
end Prepub.Payment
