import TransferLimit
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.CrossingCut
variable {V : Type} [DecidableEq V] {G : Graph V} {B E T : Board V} {x y : V} {k : Nat}
set_option maxHeartbeats 1600000

def Tight (B T : Board V) (k : Nat) (c : Cut G) :=
  load c T = bound c B + k

theorem common (h : Fits G B T k)
    (ht : ∃ c : Cut G, Tight B T k c ∧ c.a x = false) :
    ∃ c : Cut G, Tight B T k c ∧ c.a x = false ∧
      ∀ d : Cut G, Tight B T k d → d.a x = false → ∀ y, c.b y = false → d.b y = false := by
  let w (c : Cut G) := mass G (fun z => if c.b z then 0 else 1)
  obtain ⟨d,hd⟩ := ht
  obtain ⟨_,⟨c,hc,hx,rfl⟩,low⟩ := nat_least
    (fun n => ∃ c : Cut G, Tight B T k c ∧ c.a x = false ∧ w c = n)
    ⟨w d,d,hd.1,hd.2,rfl⟩
  refine ⟨c,hc,hx,?_⟩
  intro f hf hfx y hy
  cases e : f.b y with
  | false => rfl
  | true =>
    exfalso
    have a := diminish c f B
    have b := h (interCut G c f)
    have u := h (unionCut G c f)
    have r := merge c f T
    have l : w (unionCut G c f) + 1 ≤ w c := by
      have m : leBoard (addBoard (fun z => if (unionCut G c f).b z then 0 else 1) (single y 1))
          (fun z => if c.b z then 0 else 1) := by
        intro z
        by_cases q : z = y
        · subst z; simp [addBoard,single,unionCut,hy,e]
        cases p : c.b z <;> simp [addBoard,single,unionCut,q,p] <;> split <;> omega
      have p := mass_mono G m
      rw [mass_add,mass_single] at p
      exact p
    unfold Tight at hc hf
    exact low _ l ⟨unionCut G c f,by unfold Tight; omega,by simp [unionCut,hx,hfx],rfl⟩

/-- Excluding a surplus location from a tight set must expose an odd
    neighbour in the old interior. -/
theorem expose (h : Fits G B T k) (p : T x < halfFloor B x) (c : Cut G)
    (tight : Tight B T k c) (hx : c.a x = false) :
    ∃ y, c.b y = false ∧ G.adj x y ∧ B y % 2 = 1 := by
  classical
  apply Classical.byContradiction
  intro no
  let d : Cut G := {
    a := fun z => c.a z || decide (x = z)
    b := fun z => c.b z || decide (x = z ∨ G.adj x z)
    closed := by
      intro z y l e
      simp only [Bool.or_eq_true,decide_eq_true_eq] at l ⊢
      rcases l with l|rfl
      · exact .inl (c.closed _ _ l e)
      · exact .inr e }
  have eq (F : Board V) : load d F + F x = load c F := by
    have w : addBoard (fun z => if outside G d z then F z else 0) (single x (F x)) =
        (fun z => if outside G c z then F z else 0) := by
      funext z
      by_cases j : z=x
      · subst z; simp [d,addBoard,single,outside,hx]
      simp [d,addBoard,single,outside,j,Ne.symm j]
    have m := congrArg (mass G) w
    rw [mass_add,mass_single] at m
    exact m
  have s : part G (mid G d) (rems B) ≤ part G (mid G c) (rems B) := by
    apply mass_mono
    intro i
    by_cases e : x=i
    · simp [mid,d,e]
    by_cases j : G.adj x i
    · cases t : c.b i with
      | true => simp [mid,d,e,t]
      | false =>
        have r : B i % 2 ≠ 1 := fun o => no ⟨i,t,j,o⟩
        have z : rems B i = 0 := by unfold rems; omega
        simp [z]
    simp [mid,d,e,j]
  have a := eq T
  have b := eq (halfFloor B)
  have u := h d
  unfold Tight bound at tight
  unfold bound at u
  omega

theorem advance (h : Fits G B T k) (p : T x < halfFloor B x)
    (ht : ∃ c : Cut G, Tight B T k c ∧ c.a x = false) :
    ∃ E, ZeroLossStep G B E ∧ Fits G E T k := by
  obtain ⟨c,t,a,w⟩ := common h ht
  obtain ⟨y,l,e,o⟩ := expose h p c t a
  have ne : y ≠ x := fun b => G.irrefl x (b ▸ e)
  have px : 2 ≤ B x := by unfold halfFloor at p; omega
  let E := fun z => if z=x then B x-2 else if z=y then B y+1 else B z
  have u : E x + 2 = B x := by simp [E]; omega
  have v : E y = B y+1 := by simp [E,ne]
  have q : ∀ i, i≠x → i≠y → E i = B i := fun i f g => by simp [E,f,g]
  refine ⟨E,⟨x,y,e,px,o,u,v,q⟩,?_⟩
  intro d
  have i := h d
  have j := flux d e px o u v q
  split at j
  · next f =>
      have z : load d T ≠ bound d B + k := fun t => by
        have m := w d t f.1 y l
        simp [f.2] at m
      omega
  · omega

theorem discard (h : Fits G B T k) (p : T x < halfFloor B x)
    (ht : ¬ ∃ c : Cut G, Tight B T k c ∧ c.a x = false) :
    ∃ E, leBoard E B ∧ mass G E < mass G B ∧ Fits G E T k := by
  let E := fun z => if z=x then B x-2 else B z
  have px : 2 ≤ B x := by unfold halfFloor at p; omega
  have l : addBoard E (single x 2) = B := by
    funext z
    by_cases j : z=x
    · subst z; simp [addBoard,single,E]; omega
    simp [addBoard,single,E,j]
  have u := mass_add G E (single x 2)
  rw [l,mass_single] at u
  refine ⟨E,fun z => by by_cases j : z=x <;> simp [E,j],by omega,?_⟩
  have r : rems E = rems B := by
    funext z; by_cases j : z=x
    · subst z; simp [E,rems]; omega
    simp [E,rems,j]
  have b : halfFloor E = decAt (halfFloor B) x := by
    funext z; by_cases j : z=x
    · subst z; simp [E,halfFloor,decAt]; omega
    simp [E,halfFloor,decAt,j]
  intro d
  have m := part_dec G (outside G d) (x:=x) (C:=halfFloor B) (by omega)
  have a := h d
  have i : load d T = bound d B + k → d.a x ≠ false := fun j f => ht ⟨d,j,f⟩
  unfold bound at a i ⊢
  rw [r,b]
  unfold load at a i ⊢
  cases j : d.a x <;> simp [outside,j] at m i <;> omega

end Prepub.CrossingCut
