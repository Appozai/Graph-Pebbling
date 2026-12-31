import SevenRegion

/-! # Two ports
    A port at `v` is a board `A` that can put a pebble on `v`, and that wins when two pebbles lie on `v`.
    A full group next to `v` is a port, and a port can be moved along any path of single pebbles.
    `two_ports`: if a win needs a pebble on `s` and a pebble on `t`, ports at `s` and `t` give two wins.
    `two_pairs`: let `K` lose and have at most two pairs. If one more pebble on `s` wins and one more on
    `t` wins, then ports at `s` and `t` give two wins. With three pairs this is false (order 11 plus the
    two ports). Any graph, any distance. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

namespace Ports

theorem dmono {A B : Board V} {v : V} {k : Nat} (le : leBoard A B) (h : Delivers G A v k) :
    Delivers G B v k := by
  obtain ⟨E,w,g⟩ := h
  obtain ⟨F,x,l⟩ := reach_mono G le w
  exact ⟨F,x,Nat.le_trans g (l v)⟩

theorem dafter {A B : Board V} {v : V} {k : Nat} (w : Reach G A B) (h : Delivers G B v k) :
    Delivers G A v k := by obtain ⟨E,p,q⟩ := h; exact ⟨E,reach_trans w p,q⟩

/-- Replace settled pebbles on `v` by a board that brings them there. -/
theorem feed {A X : Board V} {v g : V} {k j : Nat} (x : Delivers G X v k)
    (h : Delivers G (addBoard A (single v k)) g j) : Delivers G (addBoard A X) g j := by
  obtain ⟨E,w,l⟩ := x
  refine dafter (reach_add_left G A w) (dmono (fun y => ?_) h)
  by_cases e : y = v
  · subst e; simp only [addBoard,single,if_true]; omega
  · simp only [addBoard,single,if_neg e]; omega

theorem two_of {X Y T : Board V} (x : Solves G X r) (y : Solves G Y r) (le : leBoard (addBoard X Y) T) :
    Delivers G T r 2 := dmono le (delivers_plus (i := 1) (j := 1) x y)

/-- Induction on the first move. -/
theorem head_ind {E : Board V} {P : Board V → Prop} (base : P E)
    (step : ∀ B B', Step G B B' → Reach G B' E → P B' → P B) {B : Board V} (w : Reach G B E) : P B := by
  induction w with
  | refl => exact base
  | @tail C D w s ih => exact ih (step C D s (.refl _) base) (fun B B' a b c => step B B' a (.tail b s) c)

/-- Undo one move on a board split into two parts. -/
theorem pull {K K' X Y : Board V} (s : Step G K K') (le : leBoard (addBoard X Y) K') :
    ∃ X0 Y0, leBoard (addBoard X0 Y0) K ∧ Reach G X0 X ∧ Reach G Y0 Y := by
  obtain ⟨u,v,a,two,h1,h2,h3⟩ := s
  have ne : u ≠ v := fun e => G.irrefl _ (e ▸ a)
  have back : ∀ Z : Board V, 1 ≤ Z v →
      Step G (fun x => if x = u then Z u + 2 else if x = v then Z v - 1 else Z x) Z := by
    intro Z p
    refine ⟨u,v,a,by simp,by simp,by simp [ne.symm]; omega,fun x xu xv => by simp [xu,xv]⟩
  by_cases h : X v + Y v ≤ K v
  · refine ⟨X,Y,fun x => ?_,.refl _,.refl _⟩
    have := le x
    simp only [addBoard] at this ⊢
    by_cases xu : x = u
    · subst xu; omega
    · by_cases xv : x = v
      · subst xv; omega
      · rw [h3 x xu xv] at this; omega
  · by_cases p : 1 ≤ X v
    · refine ⟨_,Y,fun x => ?_,reach_step (back X p),.refl _⟩
      have := le x
      simp only [addBoard] at this ⊢
      by_cases xu : x = u
      · subst xu; simp; omega
      · by_cases xv : x = v
        · subst xv; simp [xu]; omega
        · rw [h3 x xu xv] at this; simp [xu,xv]; omega
    · refine ⟨X,_,fun x => ?_,.refl _,reach_step (back Y (by omega))⟩
      have := le x
      simp only [addBoard] at this ⊢
      by_cases xu : x = u
      · subst xu; simp; omega
      · by_cases xv : x = v
        · subst xv; simp [xu]; omega
        · rw [h3 x xu xv] at this; simp [xu,xv]; omega

/-- **What a needed pebble does.** If `K` does not reach `g` but does with one more pebble on `s`, then
    `K` contains two separate parts: `U` puts a pebble on `s`, and `D` reaches `g` once the pair on `s`
    has moved to a neighbour `y`. -/
theorem split {K : Board V} {s g : V} (sg : s ≠ g) (lose : ¬ Delivers G K g 1)
    (win : Delivers G (addBoard K (single s 1)) g 1) :
    ∃ U D y, leBoard (addBoard U D) K ∧ Delivers G U s 1 ∧ G.adj s y ∧
      Delivers G (addBoard D (single y 1)) g 1 := by
  obtain ⟨E,w,l⟩ := win
  have main : ∀ K : Board V, addBoard K (single s 1) = addBoard K (single s 1) → ¬ Delivers G K g 1 →
      Reach G (addBoard K (single s 1)) E → ∃ U D y, leBoard (addBoard U D) K ∧ Delivers G U s 1 ∧
        G.adj s y ∧ Delivers G (addBoard D (single y 1)) g 1 := by
    intro K _ lose w
    refine head_ind (G := G) (E := E) (P := fun B => ∀ K : Board V, B = addBoard K (single s 1) →
      ¬ Delivers G K g 1 → ∃ U D y, leBoard (addBoard U D) K ∧ Delivers G U s 1 ∧ G.adj s y ∧
        Delivers G (addBoard D (single y 1)) g 1) ?_ ?_ w K rfl lose
    · intro K e no
      refine absurd ⟨K,.refl _,?_⟩ no
      rw [e] at l
      simpa [addBoard,single,sg.symm] using l
    · intro B B' st w' ih K e no
      subst e
      obtain ⟨u,v,a,two,h1,h2,h3⟩ := st
      have ne : u ≠ v := fun e => G.irrefl _ (e ▸ a)
      by_cases k : 2 ≤ K u
      · let K' : Board V := fun x => if x = u then K u - 2 else if x = v then K v + 1 else K x
        have sk : Step G K K' :=
          ⟨u,v,a,k,by simp [K']; omega,by simp [K',ne.symm],fun x xu xv => by simp [K',xu,xv]⟩
        have eq : B' = addBoard K' (single s 1) := by
          funext x
          by_cases xu : x = u
          · subst xu; simp only [addBoard,K',if_true] at h1 ⊢; omega
          · by_cases xv : x = v
            · subst xv; simp only [addBoard,K',if_neg xu,if_true] at h2 ⊢; omega
            · rw [h3 x xu xv]; simp only [addBoard,K',if_neg xu,if_neg xv]
        obtain ⟨U,D,y,le,x1,x2,x3⟩ := ih K' eq (fun h => no (dafter (reach_step sk) h))
        obtain ⟨U0,D0,le0,p,q⟩ := pull sk le
        exact ⟨U0,D0,y,le0,dafter p x1,x2,dafter (reach_add_right G _ q) x3⟩
      · have us : u = s := by
          apply Classical.byContradiction
          intro n
          simp only [addBoard,single,if_neg n] at two; omega
        subst us
        simp only [addBoard,single,if_true] at two h1
        refine ⟨single u 1,fun x => if x = u then 0 else K x,v,fun x => ?_,lone u 1,a,E,?_,l⟩
        · by_cases xu : x = u
          · subst xu; simp only [addBoard,single,if_true]; omega
          · simp only [addBoard,single,if_neg xu]; omega
        · have eq : B' = addBoard (fun x => if x = u then 0 else K x) (single v 1) := by
            funext x
            by_cases xu : x = u
            · subst xu; simp only [addBoard,single,if_true,if_neg ne]; omega
            · by_cases xv : x = v
              · subst xv; rw [h2]; simp only [addBoard,single,if_neg xu,if_true]
              · rw [h3 x xu xv]; simp only [addBoard,single,if_neg xu,if_neg xv]
          rw [← eq]; exact w'
  exact main K rfl lose w

/-- The converse of `split`. -/
theorem glue {U D : Board V} {s y g : V} (u : Delivers G U s 1) (a : G.adj s y)
    (d : Delivers G (addBoard D (single y 1)) g 1) :
    Delivers G (addBoard D (addBoard U (single s 1))) g 1 :=
  feed (move_one (k := 1) a (delivers_plus (i := 1) (j := 1) u (lone s 1))) d

end Ports

/-- `A` can put a pebble on `v`, and wins if two pebbles lie on `v`. -/
def Port (G : Graph V) (r : V) (A : Board V) (v : V) : Prop :=
  Delivers G A v 1 ∧ Solves G (addBoard A (single v 2)) r

namespace Port
open Ports

/-- An arrival at a port with its own pebble wins. -/
theorem absorb {A U : Board V} {v : V} (p : Port G r A v) (u : Delivers G U v 1) :
    Solves G (addBoard A (addBoard U (single v 1))) r :=
  feed (delivers_plus (i := 1) (j := 1) u (lone v 1)) p.2

/-- A port moves along single pebbles. -/
theorem walk {A : Board V} {v y : V} (p : Port G r A v) (a : G.adj v y) :
    Port G r (addBoard A (single v 1)) y := by
  refine ⟨move_one (k := 1) a (delivers_plus (i := 1) (j := 1) p.1 (lone v 1)),?_⟩
  have h : Delivers G (single y 2) v 1 := move_one (k := 1) (G.symm a) (lone y 2)
  refine dmono (fun x => ?_) (p.absorb h)
  simp only [addBoard]; omega
end Port

open Ports in
/-- **Two needed pebbles.** If a win needs the pebble on `s` and the pebble on `t`, two ports give two
    wins. -/
theorem two_ports {K A B : Board V} {s t : V} (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (ls : ¬ Solves G (addBoard K (single s 1)) r) (lt : ¬ Solves G (addBoard K (single t 1)) r)
    (win : Solves G (addBoard (addBoard K (single t 1)) (single s 1)) r)
    (a : Port G r A s) (b : Port G r B t) :
    Delivers G (addBoard (addBoard (addBoard K (single t 1)) (single s 1)) (addBoard A B)) r 2 := by
  obtain ⟨U,D,y,le,u,sy,d⟩ := split sr lt win
  have stop : ∀ X Y : Board V, leBoard (addBoard X Y) K → Delivers G X s 1 →
      Delivers G (addBoard Y (single y 1)) r 1 → False := by
    intro X Y l x e
    refine ls (dmono (fun v => ?_) (glue x sy e))
    have := l v; simp only [addBoard] at this ⊢; omega
  have lt' := le t
  simp only [addBoard,single,if_true] at lt'
  have off : ∀ x, x ≠ t → U x + D x ≤ K x := by
    intro x n; have := le x; simp only [addBoard,single,if_neg n] at this; omega
  by_cases h : U t + D t ≤ K t
  · exact absurd d (fun d => stop U D (fun x => by
      by_cases n : x = t
      · subst n; exact h
      · exact off x n) u d)
  by_cases ut : 1 ≤ U t
  · -- the pebble on `t` lies on the way to `s`
    let U0 : Board V := fun x => if x = t then U t - 1 else U x
    have eU : addBoard U0 (single t 1) = U := by
      funext x
      by_cases n : x = t
      · subst n; simp only [addBoard,single,U0,if_true]; omega
      · simp only [addBoard,single,U0,if_neg n]; omega
    have l0 : leBoard (addBoard U0 D) K := fun x => by
      by_cases n : x = t
      · subst n; simp only [addBoard,U0,if_true]; omega
      · simp only [addBoard,U0,if_neg n]; exact off x n
    obtain ⟨X,_,z,lx,x,_,_⟩ := split st.symm (fun h => stop U0 D l0 h d) (by rw [eU]; exact u)
    refine two_of (b.absorb x) (glue a.1 sy d) (fun v => ?_)
    have := lx v; have := l0 v
    simp only [addBoard] at *; omega
  · -- the pebble on `t` lies after `s`
    let D0 : Board V := fun x => if x = t then D t - 1 else D x
    have eD : addBoard (addBoard D0 (single y 1)) (single t 1) = addBoard D (single y 1) := by
      funext x
      by_cases n : x = t
      · subst n; simp only [addBoard,D0,if_true]
        have : single x 1 x = 1 := by simp [single]
        omega
      · have : single t 1 x = 0 := by simp [single,n]
        simp only [addBoard,D0,if_neg n]; omega
    have l0 : leBoard (addBoard U D0) K := fun x => by
      by_cases n : x = t
      · subst n; simp only [addBoard,D0,if_true]; omega
      · simp only [addBoard,D0,if_neg n]; exact off x n
    obtain ⟨X,Y,z,lx,x,tz,e⟩ := split tr (fun h => stop U D0 l0 u h) (by rw [eD]; exact d)
    by_cases c : X y ≤ D0 y
    · refine two_of (a.absorb u) (b.absorb x) (fun v => ?_)
      have l := lx v; have := l0 v
      have : X v ≤ D0 v := by
        by_cases n : v = y
        · subst n; exact c
        · simp only [addBoard,single,if_neg n] at l; omega
      simp only [addBoard] at *; omega
    · refine two_of (a.absorb u) (glue b.1 tz e) (fun v => ?_)
      have l := lx v; have := l0 v
      have : Y v ≤ D0 v := by
        by_cases n : v = y
        · subst n; simp only [addBoard,single,if_true] at l; omega
        · simp only [addBoard,single,if_neg n] at l; omega
      simp only [addBoard] at *; omega
end Seven
#print axioms Seven.two_ports
