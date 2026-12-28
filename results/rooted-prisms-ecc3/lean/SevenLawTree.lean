import SevenSaturate

/-! # Token networks

A tree of sites of one graph. A site counts `+1` if it holds three pebbles and four pebbles there
win, `0` if it is occupied, `-1` if it is empty. A tree of value two wins, and a tree of value five
wins twice. No distance, price or connectivity hypothesis is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- From `B` one play brings `w` pebbles to `r` and leaves `o` pebbles on `y`. -/
def Get (G : Graph V) (r : V) (B : Board V) (w : Nat) (y : V) (o : Nat) : Prop :=
  ∃ E, Reach G B E ∧ w ≤ E r ∧ o ≤ E y

theorem Get.weaken {B : Board V} {w w' o o' : Nat} {y : V} (h : Get G r B w y o)
    (a : w' ≤ w) (b : o' ≤ o) : Get G r B w' y o' := by
  obtain ⟨E,p,q,s⟩ := h; exact ⟨E,p,by omega,by omega⟩

theorem Get.mono {B B' : Board V} {w o : Nat} {y : V} (le : leBoard B B')
    (h : Get G r B w y o) : Get G r B' w y o := by
  obtain ⟨E,p,q,s⟩ := h
  have e : addBoard B (fun v => B' v - B v) = B' := by
    funext v; have := le v; simp only [addBoard]; omega
  refine ⟨addBoard E (fun v => B' v - B v),?_,?_,?_⟩
  · have := reach_add_right G (D := fun v => B' v - B v) p
    rw [e] at this; exact this
  · simp only [addBoard]; omega
  · simp only [addBoard]; omega

theorem Get.add {B B' : Board V} {w w' o o' : Nat} {y : V} (h : Get G r B w y o)
    (k : Get G r B' w' y o') : Get G r (addBoard B B') (w+w') y (o+o') := by
  obtain ⟨E,p,q,s⟩ := h
  obtain ⟨F,p',q',s'⟩ := k
  exact ⟨addBoard E F,reach_add G p p',by simp only [addBoard]; omega,by simp only [addBoard]; omega⟩

theorem Get.delivers {B : Board V} {w o : Nat} {y : V} (h : Get G r B w y o) :
    Delivers G B r w := by
  obtain ⟨E,p,q,_⟩ := h; exact ⟨E,p,q⟩

theorem get_of_delivers {B : Board V} {w : Nat} (y : V) (h : Delivers G B r w) :
    Get G r B w y 0 := by
  obtain ⟨E,p,q⟩ := h; exact ⟨E,p,q,Nat.zero_le _⟩

/-- A pair left on `u` is sent to the neighbour `v`, where the second play uses it. -/
theorem Get.pass {B B' : Board V} {u v y : V} {w w' o : Nat} (a : G.adj u v) (ur : u ≠ r)
    (h : Get G r B w u 2) (k : Get G r (addBoard B' (single v 1)) w' y o) :
    Get G r (addBoard B B') (w+w') y o := by
  obtain ⟨E,p,q,s⟩ := h
  obtain ⟨F,p',q',s'⟩ := k
  have uv : u ≠ v := fun e => G.irrefl _ (e ▸ a)
  let D : Board V := fun x => if x = u then E x - 2 else E x
  have st : Step G (addBoard E B') (addBoard D (addBoard B' (single v 1))) := by
    refine ⟨u,v,a,?_,?_,?_,?_⟩
    · simp only [addBoard]; omega
    · simp only [addBoard,D,single,if_neg uv]; simp only [if_true]; omega
    · simp only [addBoard,D,single,if_neg (Ne.symm uv)]; simp only [if_true]; omega
    · intro x h1 h2; simp only [addBoard,D,single,if_neg h1,if_neg h2]; omega
  refine ⟨addBoard D F,reach_trans (reach_add_right G (D := B') p)
    (reach_trans (.tail (.refl _) st) (reach_add_left G (D := D) p')),?_,?_⟩
  · have : D r = E r := by simp only [D,if_neg (Ne.symm ur)]
    simp only [addBoard]; omega
  · simp only [addBoard]; omega

/-- A tree of sites: `graft T S` hangs `S` from the root of `T`. -/
inductive Net (V : Type) where
  | site (v : V) : Net V
  | graft (T S : Net V) : Net V

namespace Net
def root : Net V → V
  | site v => v
  | graft T _ => T.root

/-- The pebbles of `C` on the tree. -/
def load (C : Board V) : Net V → Board V
  | site v => single v (C v)
  | graft T S => addBoard (T.load C) (S.load C)

/-- Every grafting edge is an edge of `G`, and `r` is not used. -/
def Fits (G : Graph V) (r : V) : Net V → Prop
  | site v => v ≠ r
  | graft T S => T.Fits G r ∧ S.Fits G r ∧ G.adj S.root T.root

/-- Sum of the site values. -/
def worth (f : V → Int) : Net V → Int
  | site v => f v
  | graft T S => T.worth f + S.worth f

theorem root_ne {T : Net V} : T.Fits G r → T.root ≠ r := by
  induction T with
  | site v => exact fun h => h
  | graft T S ih _ => exact fun h => ih h.1
end Net

/-- `f` is an admissible value: positive only where a fourth pebble wins, zero only if occupied. -/
structure Rated (G : Graph V) (r : V) (C : Board V) (f : V → Int) : Prop where
  le_one : ∀ v, f v ≤ 1
  high : ∀ v, 1 ≤ f v → 3 ≤ C v ∧ Solves G (single v 4) r
  occupied : ∀ v, 0 ≤ f v → 1 ≤ C v

/-- What a rooted tree of the given value can do. Tokens arrive at and leave from its root. -/
structure Able (G : Graph V) (r : V) (B : Board V) (v : V) (k : Int) : Prop where
  a0 : 0 ≤ k → Delivers G B r 1 ∨ Get G r (addBoard B (single v 1)) 0 v 2
  a1 : 1 ≤ k → Delivers G B r 1 ∨
    (Get G r B 0 v 2 ∧ Get G r (addBoard B (single v 1)) 1 v 0)
  a2 : 2 ≤ k → Delivers G B r 1
  a3 : 3 ≤ k → Delivers G B r 2 ∨ Get G r (addBoard B (single v 1)) 1 v 2
  a4 : 4 ≤ k → Delivers G B r 2 ∨
    (Get G r B 1 v 2 ∧ Get G r (addBoard B (single v 1)) 2 v 0)
  a5 : 5 ≤ k → Delivers G B r 2

theorem able_site {C : Board V} {f : V → Int} (h : Rated G r C f) {v : V} (ne : v ≠ r) :
    Able G r (single v (C v)) v (f v) := by
  have one := h.le_one v
  have self : ∀ k, single v k v = k := fun k => by simp [single]
  refine ⟨?_,?_,by omega,by omega,by omega,by omega⟩
  · intro z
    have c := h.occupied v z
    exact Or.inr ⟨_,.refl _,Nat.zero_le _,by simp only [addBoard,self]; omega⟩
  · intro z
    obtain ⟨c,w⟩ := h.high v z
    refine Or.inr ⟨⟨_,.refl _,Nat.zero_le _,by rw [self]; omega⟩,?_⟩
    apply (get_of_delivers v w).mono
    intro x
    by_cases e : x = v
    · subst e; simp only [addBoard,self]; omega
    · simp [addBoard,single,e]

theorem add_comm_board (A B : Board V) : addBoard A B = addBoard B A := by
  funext v; simp only [addBoard]; omega

theorem able_graft {A B : Board V} {v u : V} {k l : Int} (vr : v ≠ r) (ur : u ≠ r)
    (e : G.adj u v) (T : Able G r A v k) (S : Able G r B u l) :
    Able G r (addBoard A B) v (k + l) := by
  have leA : leBoard A (addBoard A B) := fun x => Nat.le_add_right _ _
  have leB : leBoard B (addBoard A B) := fun x => Nat.le_add_left _ _
  have leAt : leBoard (addBoard A (single v 1)) (addBoard (addBoard A B) (single v 1)) := by
    intro x; simp only [addBoard]; omega
  -- wins of a part are wins of the whole
  have wA : ∀ {n}, Delivers G A r n → Delivers G (addBoard A B) r n :=
    fun h => ((get_of_delivers v h).mono leA).delivers
  have wB : ∀ {n}, Delivers G B r n → Delivers G (addBoard A B) r n :=
    fun h => ((get_of_delivers v h).mono leB).delivers
  have wAB : Delivers G A r 1 → Delivers G B r 1 → Delivers G (addBoard A B) r 2 :=
    fun a b => ((get_of_delivers v a).add (get_of_delivers v b)).delivers
  have gA : ∀ {w o}, Get G r A w v o → Get G r (addBoard A B) w v o := fun h => h.mono leA
  have tA : ∀ {w o}, Get G r (addBoard A (single v 1)) w v o →
      Get G r (addBoard (addBoard A B) (single v 1)) w v o := fun h => h.mono leAt
  -- the hanging tree sends a token to the root
  have up : ∀ {w w' o}, Get G r B w u 2 → Get G r (addBoard A (single v 1)) w' v o →
      Get G r (addBoard A B) (w+w') v o := by
    intro w w' o h k
    rw [add_comm_board A B]; exact h.pass e ur k
  -- the same while the root also receives a token from outside
  have upt : ∀ {w}, Get G r B w u 2 → Get G r (addBoard (addBoard A B) (single v 1)) w v 2 := by
    intro w h
    have k : Get G r (addBoard (single v 1) (single v 1)) 0 v 2 :=
      ⟨_,.refl _,Nat.zero_le _,by simp [addBoard,single]⟩
    exact (h.pass e ur k).mono fun x => by simp only [addBoard]; omega
  -- the root sends a token into the hanging tree
  have down : ∀ {w w'}, Get G r (addBoard A (single v 1)) w v 2 →
      Get G r (addBoard B (single u 1)) w' u 0 →
      Get G r (addBoard (addBoard A B) (single v 1)) (w+w') v 0 := by
    intro w w' h k
    have := (h.pass (G.symm e) vr k).delivers
    exact (get_of_delivers v this).mono fun x => by simp only [addBoard]; omega
  -- a win of the hanging tree beside a play of the root tree
  have side : ∀ {n w o}, Delivers G B r n → Get G r A w v o → Get G r (addBoard A B) (w+n) v o := by
    intro n w o b h
    exact (h.add (get_of_delivers v b)).weaken (Nat.le_refl _) (Nat.le_refl _)
  have sidet : ∀ {n w o}, Delivers G B r n → Get G r (addBoard A (single v 1)) w v o →
      Get G r (addBoard (addBoard A B) (single v 1)) (w+n) v o := by
    intro n w o b h
    exact ((h.add (get_of_delivers v b)).weaken (Nat.le_refl _) (Nat.le_refl _)).mono
      fun x => by simp only [addBoard]; omega
  have sideAt : ∀ {w}, Delivers G A r 1 → Get G r B w u 2 →
      Get G r (addBoard (addBoard A B) (single v 1)) (w+1) v 2 := by
    intro w a h
    have k : Get G r (addBoard (addBoard A (single v 1)) (single v 1)) 1 v 2 := by
      have z : Get G r (addBoard (single v 1) (single v 1)) 0 v 2 :=
        ⟨_,.refl _,Nat.zero_le _,by simp [addBoard,single]⟩
      exact (((get_of_delivers v a).add z).weaken (Nat.le_refl _) (Nat.le_refl _)).mono
        fun x => by simp only [addBoard]; omega
    exact (h.pass e ur k).mono fun x => by simp only [addBoard]; omega
  have one_of_two : ∀ {D : Board V}, Delivers G D r 2 → Delivers G D r 1 := by
    intro D ⟨E,p,q⟩; exact ⟨E,p,by omega⟩
  have b1 : 2 ≤ l → Delivers G B r 1 := S.a2
  have a1' : 2 ≤ k → Delivers G A r 1 := T.a2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro m
    by_cases c : 0 ≤ k
    · exact (T.a0 c).imp wA tA
    · exact (S.a1 (by omega)).imp wB fun h => upt h.1
  · intro m
    by_cases c : 1 ≤ k
    · exact (T.a1 c).imp wA fun h => ⟨gA h.1,tA h.2⟩
    · by_cases c0 : 0 ≤ k
      · rcases S.a1 (by omega) with b | ⟨em,ab⟩
        · exact Or.inl (wB b)
        · exact (T.a0 c0).imp wA fun t => ⟨up em t,down t ab⟩
      · exact Or.inl (wB (b1 (by omega)))
  · intro m
    by_cases c : 2 ≤ k
    · exact wA (a1' c)
    · by_cases d : 2 ≤ l
      · exact wB (b1 d)
      · rcases S.a1 (by omega) with b | ⟨em,_⟩
        · exact wB b
        · rcases T.a1 (by omega) with a | ⟨_,t⟩
          · exact wA a
          · exact (up em t).delivers
  · intro m
    by_cases c3 : 3 ≤ k
    · exact (T.a3 c3).imp wA tA
    by_cases c2 : 2 ≤ k
    · rcases S.a1 (by omega) with b | ⟨em,_⟩
      · exact Or.inl (wAB (a1' c2) b)
      · exact Or.inr (sideAt (a1' c2) em)
    by_cases c1 : 1 ≤ k
    · have b := b1 (by omega)
      rcases T.a1 c1 with a | ⟨g,_⟩
      · exact Or.inl (wAB a b)
      · exact Or.inr ((side b g).mono fun x => Nat.le_add_right _ _)
    by_cases c0 : 0 ≤ k
    · have b := b1 (by omega)
      exact (T.a0 c0).imp (fun a => wAB a b) fun t => sidet b t
    · exact (S.a4 (by omega)).imp wB fun h => upt h.1
  · intro m
    by_cases c4 : 4 ≤ k
    · exact (T.a4 c4).imp wA fun h => ⟨gA h.1,tA h.2⟩
    by_cases c3 : 3 ≤ k
    · rcases S.a1 (by omega) with b | ⟨em,ab⟩
      · exact Or.inl (wAB (a1' (by omega)) b)
      · exact (T.a3 c3).imp wA fun t => ⟨up em t,down t ab⟩
    by_cases c2 : 2 ≤ k
    · exact Or.inl (wAB (a1' c2) (b1 (by omega)))
    by_cases c1 : 1 ≤ k
    · have b := b1 (by omega)
      exact (T.a1 c1).imp (fun a => wAB a b) fun h => ⟨side b h.1,sidet b h.2⟩
    by_cases c0 : 0 ≤ k
    · have b := b1 (by omega)
      rcases S.a4 (by omega) with b2 | ⟨g,ab⟩
      · exact Or.inl (wB b2)
      · exact (T.a0 c0).imp (fun a => wAB a b) fun t => ⟨up g t,down t ab⟩
    · exact Or.inl (wB (S.a5 (by omega)))
  · intro m
    by_cases c5 : 5 ≤ k
    · exact wA (T.a5 c5)
    by_cases c4 : 4 ≤ k
    · rcases S.a1 (by omega) with b | ⟨em,_⟩
      · exact wAB (a1' (by omega)) b
      · rcases T.a4 c4 with a | ⟨_,t⟩
        · exact wA a
        · exact (up em t).delivers
    by_cases c2 : 2 ≤ k
    · exact wAB (a1' c2) (b1 (by omega))
    by_cases c1 : 1 ≤ k
    · rcases S.a4 (by omega) with b | ⟨g,_⟩
      · exact wB b
      · rcases T.a1 c1 with a | ⟨_,t⟩
        · exact wAB a (b1 (by omega))
        · exact (up g t).delivers
    · exact wB (S.a5 (by omega))

/-- Every rooted tree can do what its value says. -/
theorem Net.able {C : Board V} {f : V → Int} (h : Rated G r C f) (T : Net V) :
    T.Fits G r → Able G r (T.load C) T.root (T.worth f) := by
  induction T with
  | site v => exact fun n => able_site h n
  | graft T S ih ik =>
    intro fit
    obtain ⟨a,b,e⟩ := fit
    have ne : T.root ≠ r := root_ne (T := T) a
    exact able_graft (v := T.root) ne (root_ne (T := S) b) e (ih a) (ik b)

/-- **A tree of value two wins.** -/
theorem Net.wins {C : Board V} {f : V → Int} (h : Rated G r C f) {T : Net V}
    (fit : T.Fits G r) (k : 2 ≤ T.worth f) : Solves G (T.load C) r := (T.able h fit).a2 k

/-- **A tree of value five wins twice.** -/
theorem Net.wins_twice {C : Board V} {f : V → Int} (h : Rated G r C f) {T : Net V}
    (fit : T.Fits G r) (k : 5 ≤ T.worth f) : Delivers G (T.load C) r 2 := (T.able h fit).a5 k

end Seven
#print axioms Seven.Net.wins_twice
