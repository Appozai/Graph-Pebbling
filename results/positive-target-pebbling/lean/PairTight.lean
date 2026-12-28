import PairTrim
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
variable {V : Type} {G : Graph V} {S D B P E C : Board V} {f : Nat}
    {x y z u v : V} {c d : Cut G}

theorem same_side (s : leBoard B P) (e : leBoard E D)
    (orig : cap G P S D c = f) (val : Valid G B S E f) :
    cap G B S E c = f ∧ part G c.b E = part G c.b D ∧
    part G (outside G c) B = part G (outside G c) P := by
  have l := part_sub G (outside G c) s
  have m := part_sub G c.b e
  have r := val c
  unfold cap at *; omega

theorem same_sub (e : leBoard E D)
    (eq : part G c.b E = part G c.b D) (sub : ∀ i, d.b i = true → c.b i = true) :
    part G d.b D ≤ part G d.b E := by
  have l : part G d.b D + part G c.b E ≤ part G d.b E + part G c.b D := by
    unfold part mass; rw [←total_add,←total_add]
    apply total_le_total; intro i _
    cases a : d.b i
    · cases b : c.b i <;> simp [e i]
    simp [sub i a,Nat.add_comm]
  omega

variable [DecidableEq V]

theorem live_source (eq : part G (outside G c) B = part G (outside G c) P)
    (s : leBoard (addBoard B (single x 1)) P) : c.a x = true := by
  have := part_sub G (outside G c) s
  rw [part_inc] at this
  cases q : c.a x
  · simp [outside,q] at this; omega
  rfl

omit [DecidableEq V] in
theorem missing_site (e : mass G E = f+1) (q : cap G B S E c = f) :
    ∃ y, 0 < E y ∧ c.b y = false := by
  apply Classical.byContradiction; intro none
  have k : part G c.b E = mass G E := by
    apply total_congr; intro i _
    cases a : c.b i
    · have z := Nat.eq_zero_of_not_pos (show ¬0 < E i from fun l => none ⟨i,l,a⟩)
      simp [z]
    simp
  unfold cap at q; omega

theorem fixed_missing (e : mass G E = f+1) (val : Valid G B S E f)
    (q : cap G B S E c = f) :
    ∃ y, 0 < E y ∧ ∀ d, cap G B S E d = f → d.b y = false := by
  let rem := fun (d : Cut G) (i : V) => !d.b i
  obtain ⟨_,⟨d,hd,rfl⟩,least⟩ := nat_least
    (fun k => ∃ d, cap G B S E d = f ∧ part G (rem d) E = k) ⟨_,c,q,rfl⟩
  obtain ⟨x,hx,u⟩ := missing_site e hd
  refine ⟨x,hx,fun t ht => ?_⟩
  cases v : t.b x with
  | false => rfl
  | true =>
    have m : part G (rem (unionCut G d t)) E ≤ part G (rem d) (decAt E x) := by
      apply mass_mono; intro i
      by_cases p : i=x
      · subst i; simp [unionCut,rem,v]
      cases j : d.b i <;> cases k : t.b i <;> simp [unionCut,rem,j,k,decAt,p]
    have := part_dec G (rem d) (show 1 ≤ E x from hx)
    rw [show rem d x = true by simp [rem,u]] at this
    exact False.elim (least _ (show part G (rem (unionCut G d t)) E < part G (rem d) E by
      simp only [↓reduceIte] at this; omega) ⟨_,(meet_tight val hd ht).2,rfl⟩)

/-- A failed activation gives a cut that still keeps z on the supply
    side but does not use the newly offered relay. -/
theorem no_relay (val : Valid G B S E f)
    (no : ¬ Valid G (addBoard B (single z 1)) (addBoard S (single u 1)) E (f+1)) :
    ∃ d, cap G B S E d = f ∧ d.a z = true ∧ mid G d u = false := by
  apply Classical.byContradiction
  intro bad; apply no; intro d
  have a := val d
  have b : ¬ (cap G B S E d = f ∧ d.a z = true ∧ mid G d u = false) :=
    fun h => bad ⟨d,h⟩
  unfold cap at *
  rw [part_inc,part_inc]
  cases r : d.a z <;> cases s : mid G d u <;> simp [outside,r,s] at b ⊢ <;> omega

/-- The old cut sees both gates. The intersection omits both while
    remaining tight for the retained flow. -/
theorem double_block (val : Valid G B S E f)
    (base : cap G B S E c = f) (az : c.a z = true)
    (miss : ∀ d, cap G B S E d = f → d.b y = false) (m : G.adj u y) (n : G.adj v y)
    (left : ¬ Valid G (addBoard B (single z 1)) (addBoard S (single u 1)) E (f+1))
    (right : ¬ Valid G (addBoard B (single z 1)) (addBoard S (single v 1)) E (f+1)) :
    ∃ d, cap G B S E d = f ∧ d.a z = true ∧ d.b u = false ∧ d.b v = false ∧
      ∀ i, d.b i = true → c.b i = true := by
  obtain ⟨p,hp,zp,up⟩ := no_relay val left
  obtain ⟨q,hq,zq,vq⟩ := no_relay val right
  have l := meet_tight val hp hq
  refine ⟨interCut G c (interCut G p q),(meet_tight val base l.1).1,
     by simp [interCut,az,zp,zq],?_,?_,?_⟩
  · have w : p.a u = false := by
      cases e : p.a u
      · rfl
      have := p.closed _ _ e (.inr m)
      simp [miss _ hp] at this
    cases r : p.b u <;> simp [mid,w,r] at up <;> simp [interCut,r]
  · have w : q.a v = false := by
      cases e : q.a v
      · rfl
      have := q.closed _ _ e (.inr n)
      simp [miss _ hq] at this
    cases r : q.b v <;> simp [mid,w,r] at vq <;> simp [interCut,r]
  intro i s; simp [interCut] at s; exact s.1

end Prepub.Payment
