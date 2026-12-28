import Play
import StrongProduct
import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

def Meet (G : Graph V) (r : V) :=
  ∀ x y, ∃ z, Near G x z ∧ Near G y z ∧ Near G z r

theorem reverse (e : Near G x y) : Near G y x := e.imp Eq.symm G.symm

theorem shared (h : Shared G) (r : V) : Meet G r := by
  intro x y
  by_cases a : Near G x r
  · by_cases b : Near G y r
    · exact ⟨r,a,b,.inl rfl⟩
    by_cases d : Near G y x
    · exact ⟨x,.inl rfl,d,a⟩
    obtain ⟨z,u,v,w⟩ := h y x r (fun e => d (reverse e)) (fun e => b (reverse e))
    exact ⟨z,.inr u,.inr (G.symm w),.inr (G.symm v)⟩
  by_cases b : Near G y r
  · by_cases d : Near G x y
    · exact ⟨y,d,.inl rfl,b⟩
    obtain ⟨z,u,v,w⟩ := h x y r (fun e => d (reverse e)) (fun e => a (reverse e))
    exact ⟨z,.inr (G.symm w),.inr u,.inr (G.symm v)⟩
  obtain ⟨z,u,v,w⟩ := h r x y a b
  exact ⟨z,.inr u,.inr v,.inr w⟩

theorem lift_near (a : Near G x y) (b : Near H i j) :
    Near (Strong G H) (x,i) (y,j) := by
  rcases a with rfl|a <;> rcases b with rfl|b
  · exact .inl rfl
  · exact .inr (.inl (.inl ⟨rfl,b⟩))
  · exact .inr (.inl (.inr ⟨rfl,a⟩))
  exact .inr (.inr ⟨a,b⟩)

def Free (G : Graph V) (H : Graph W) (i : W) (A : Board (V × W)) (x : V) :=
  ∀ z, Near G x z → Solves (Strong G H) A (z,i)

def Flex (G : Graph V) (H : Graph W) (r : V) (s i : W) (A : Board (V × W)) :=
  ∃ x, (i=s → Near G x r) ∧ Free G H i A x

def Ticket (G : Graph V) (H : Graph W) (r : V) (s i : W) (A : Board (V × W)) :=
  ∀ j, Near H i j → Flex G H r s j A

theorem raw (b : Near H i j) (x : V) : Free G H j (single (x,i) 2) x := by
  intro z e
  exact delivers_iff_coversDist_single.mpr (one_pair (lift_near e b))

theorem combine (h : Meet G r) (a : Free G H i A x) (b : Free G H i B y) :
    Ticket G H r s i (addBoard A B) := by
  obtain ⟨z,p,q,u⟩ := h x y
  obtain ⟨E,m,l⟩ := a z p
  obtain ⟨F,n,k⟩ := b z q
  have sub : leBoard (single (z,i) 2) (addBoard E F) := by
    intro v
    by_cases e : v=(z,i)
    · subst v; simp only [single,addBoard,↓reduceIte]; omega
    simp [single,e]
  intro j e
  refine ⟨z,fun _ => u,?_⟩
  intro w adj
  obtain ⟨D,d,c⟩ := solves_mono _ sub (raw e z w adj)
  exact ⟨D,reach_trans (reach_add _ m n) d,c⟩

theorem flex_hit (a : Flex G H r s s A) : Solves (Strong G H) A (r,s) := by
  obtain ⟨x,u,f⟩ := a; exact f r (u rfl)

/-- A pair may be spent together. Only an unmatched unit needs to be flexible. -/
inductive Pool (G : Graph V) (H : Graph W) (r : V) (s i : W) :
    Nat → Board (V × W) → Prop
  | zero (A : Board (V × W)) : Pool G H r s i 0 A
  | one {A : Board (V × W)} : Flex G H r s i A → Pool G H r s i 1 A
  | done {k : Nat} {A : Board (V × W)} : i=s → Delivers (Strong G H) A (r,s) k → Pool G H r s i k A
  | push {k : Nat} {A B : Board (V × W)} : i≠s → Ticket G H r s i A → Pool G H r s i k B →
      Pool G H r s i (k+2) (addBoard A B)

theorem insert (h : Meet G r) (t : Pool G H r s i k A) (u : Flex G H r s i B) :
    Pool G H r s i (k+1) (addBoard A B) := by
  induction t with
  | zero A =>
    obtain ⟨x,a,f⟩ := u
    exact .one ⟨x,a,fun z e => solves_mono _ (fun w => Nat.le_add_left _ (A w)) (f z e)⟩
  | @one C f =>
    by_cases e : i=s
    · subst i
      exact .done rfl ((delivers_split _ _ _ 1 1).mpr
        ⟨_,_,leBoard_refl _,flex_hit f,flex_hit u⟩)
    obtain ⟨x,_,p⟩ := f
    obtain ⟨y,_,q⟩ := u
    have eq : addBoard C B = addBoard (addBoard C B) (fun _ => 0) := rfl
    rw [eq]
    exact .push e (combine h p q) (.zero _)
  | @done k A eq d =>
    subst i
    exact .done rfl ((delivers_split _ _ _ k 1).mpr ⟨_,_,leBoard_refl _,d,flex_hit u⟩)
  | @push k C D e a _ ih =>
    have eq : addBoard (addBoard C D) B = addBoard C (addBoard D B) :=
      funext fun _ => Nat.add_assoc ..
    rw [eq]; exact .push e a ih

theorem pop (t : Pool G H r s i k A) (n : 2 ≤ k) (e : H.adj i j) :
    ∃ B C, A = addBoard B C ∧ Pool G H r s i (k-2) B ∧ Flex G H r s j C := by
  cases t with
  | zero => omega
  | one => omega
  | done eq d =>
    subst i
    have w : Delivers (Strong G H) A (r,s) (k-2+2) := by rwa [Nat.sub_add_cancel n]
    obtain ⟨B,C,l,b,c⟩ := (delivers_split _ _ _ (k-2) 2).mp w
    let D := fun v => A v-C v
    have sub : leBoard B D := by intro v;have := l v;unfold addBoard at this;unfold D;omega
    have a : A = addBoard D C := by
      funext v; have := l v;unfold addBoard at *;unfold D;omega
    refine ⟨D,C,a,.done rfl (delivers_mono _ sub b),r,fun _ => .inl rfl,?_⟩
    intro z adj
    obtain ⟨F,p,q⟩ := delivers_iff_coversDist_single.mp c
    obtain ⟨T,t,u⟩ := solves_mono _ q (raw (.inr e) r z adj)
    exact ⟨T,reach_trans p t,u⟩
  | push _ a t => exact ⟨_,_,funext fun _ => Nat.add_comm ..,t,a j (.inr e)⟩

theorem hit (t : Pool G H r s s k A) : Delivers (Strong G H) A (r,s) k := by
  cases t with
  | zero => exact ⟨_,.refl _,Nat.zero_le _⟩
  | one a => exact flex_hit a
  | done _ b => exact b
  | push e _ _ => exact False.elim (e rfl)

end Prepub.Diagonal
