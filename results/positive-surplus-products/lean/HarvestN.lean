import PebblingCore
open GraphPebbling.Core
namespace PaperN
open scoped Classical
variable {V : Type} {G : Graph V} {r x y w : V} {C E : Board V} {t : Nat}

def Far (G : Graph V) (r x : V) := x ≠ r ∧ ¬ G.adj x r
def Radius (G : Graph V) (r : V) :=
  ∀ x, Far G r x → ∃ w, G.adj x w ∧ G.adj w r

/-- Simple path through far vertices to a gate different from w. -/
inductive Bypass (G : Graph V) (r w : V) : (V → Prop) → V → Prop
| finish {S x y} : G.adj x y → G.adj y r → y ≠ w → Bypass G r w S x
| next {S x y} : G.adj x y → Far G r y → S y →
    Bypass G r w (fun z => S z ∧ z ≠ y) y → Bypass G r w S x

def Clear (G : Graph V) (r : V) :=
  ∀ x, Far G r x → ∀ w, G.adj x w → G.adj w r →
    Bypass G r w (fun z => z ≠ x) x

noncomputable def pot (G : Graph V) (r : V) (C : Board V) : Board V :=
  fun i => if i=r then 2*C i else if G.adj i r then C i else 1+C i/2
def score (C : Board V) : Board V := fun i => (C i+1)/2
def Bounds (G : Graph V) (r : V) (C : Board V) (t : Nat) :=
  ∀ E, Reach G C E → E r ≤ t

theorem Bounds.after (h : Bounds G r C t) (s : Step G C E) : Bounds G r E t :=
  fun _ u => h _ (reach_head s u)

theorem fire (e : G.adj x y) (b : 2 ≤ C x) (u : Nat)
    (src : ∀ n, n+2=C x → pot G r C x =
      (if x=r then 2*n else if G.adj x r then n else 1+n/2) + u)
    (dst : pot G r C y + u =
      (if y=r then 2*(C y+1) else if G.adj y r then C y+1 else 1+(C y+1)/2)) :
    ∃ E, Step G C E ∧ mass G (pot G r C)=mass G (pot G r E) ∧
      E x+2=C x ∧ E y=C y+1 ∧ ∀ i, i ≠ x → i ≠ y → E i=C i := by
  classical
  have n : y ≠ x := by intro h; subst y; exact G.irrefl _ e
  let E i := if i=x then C x-2 else if i=y then C y+1 else C i
  have a : E x+2=C x := by simp [E];omega
  have d : E y=C y+1 := by simp [E,n]
  have o : ∀ i, i ≠ x → i ≠ y → E i=C i := by intros; simp_all only [E, ↓reduceIte]
  refine ⟨E,⟨x,y,e,b,a,d,o⟩,?_,a,d,o⟩
  have eq : addBoard (pot G r C) (single y u) = addBoard (pot G r E) (single x u) := by
    funext i
    by_cases k : i=x
    · subst i; simp only [addBoard,single,Ne.symm n,↓reduceIte,Nat.add_zero]
      exact src _ a
    by_cases l : i=y
    · subst i; simp only [addBoard,single,n,↓reduceIte,Nat.add_zero]
      unfold pot at dst ⊢; rw [d]; exact dst
    simp [addBoard,single,k,l,pot,o i k l]
  have v := congrArg (mass G) eq
  rw [mass_add,mass_add,mass_single,mass_single] at v; omega

theorem inward (rad : Radius G r) (h : Bounds G r C t) :
    ∃ E, Reach G C E ∧ mass G (pot G r C)=mass G (pot G r E) ∧
      (∀ i, i ≠ r → E i ≤ 1) ∧
      (∀ i, G.adj i r → (∀ x, Far G r x → C x ≤ 1) → E i%2=C i%2) := by
  classical
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases j : ∃ x, x ≠ r ∧ 2 ≤ C x
    · obtain ⟨x,b,l⟩ := j
      by_cases g : G.adj x r
      · obtain ⟨D,s,p,a,_,o⟩ := fire (r:=r) g l 2
          (by intro i hi; simp [pot,b,g]; omega) (by simp [pot];omega)
        have m := step_mass G s
        obtain ⟨E,f,k,z,v⟩ := ih _ (show mass G D < n by omega) (h.after s) rfl
        refine ⟨E,reach_head s f,p.trans k,z,?_⟩
        intro i w u
        rw [v i w (fun y t => by rw [o y (by rintro rfl; exact t.2 g) t.1];exact u y t)]
        by_cases d : i=x
        · subst i;omega
        rw [o i d (by rintro rfl; exact G.irrefl _ w)]
      obtain ⟨w,e,f⟩ := rad x ⟨b,g⟩
      have ne : w≠r := by rintro rfl;exact G.irrefl _ f
      obtain ⟨D,s,p,_⟩ := fire (r:=r) e l 1
        (by intro i hi; simp [pot,b,g]; omega) (by simp [pot,ne,f])
      have m := step_mass G s
      obtain ⟨E,a,k,z,_⟩ := ih _ (show mass G D < n by omega) (h.after s) rfl
      exact ⟨E,reach_head s a,p.trans k,z,fun i _ u => by have := u x ⟨b,g⟩; omega⟩
    exact ⟨C,.refl _,rfl,fun i a => Nat.le_of_not_gt (fun p => j ⟨i,a,p⟩),fun _ _ _ => rfl⟩

/-- Rounded half score at radius two, under a cap on every legal harvest. -/
theorem harvest (rad : Radius G r) (h : Bounds G r C t) :
    mass G (score C) + 1 ≤ G.order + 2*t := by
  classical
  obtain ⟨E,u,p,z,_⟩ := inward rad h
  have m := h E u
  have a : leBoard (score C) (pot G r C) := by
    intro i; unfold score pot; split <;> (try split) <;> omega
  have b : leBoard (addBoard (pot G r E) (single r 1))
      (addBoard (fun _ => 1) (single r (2*t))) := by
    intro i
    by_cases v : i=r
    · subst i; simp [addBoard,single,pot];omega
    have := z i v
    simp only [addBoard,single,pot,v,↓reduceIte]; split <;> omega
  have k := mass_mono G b
  rw [mass_add,mass_add,mass_single,mass_single] at k
  have y : mass G (fun _ => 1) = G.order := by simp [mass,total_const,Graph.order]
  have := mass_mono G a
  omega

#print axioms PaperN.harvest
end PaperN
