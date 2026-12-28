import TwoFarCapacity
open GraphPebbling.Core Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1400000
variable {V : Type} {G : Graph V} {r x y g : V} {m n : Nat}

noncomputable def mark (T : V → Prop) : Board V := by
  classical
  exact fun i => if T i then 1 else 0
noncomputable def count (G : Graph V) (T : V → Prop) := mass G (mark T)
def solo (G : Graph V) (r x y g : V) := G.adj g r ∧ G.adj x g ∧ ¬ G.adj y g
def both (G : Graph V) (r x y g : V) := G.adj g r ∧ G.adj x g ∧ G.adj y g
noncomputable def A (G : Graph V) (r x y : V) := count G (solo G r x y)
noncomputable def J (G : Graph V) (r x y : V) := count G (both G r x y)
local notation "aX" => A G r x y
local notation "aY" => A G r y x
local notation "aJ" => J G r x y
local notation "E" => edge G x y

theorem positive (G : Graph V) (T : V → Prop) : 0 < count G T ↔ ∃ i, T i := by
  classical
  constructor
  · intro k; apply Classical.byContradiction; intro no
    have h : count G T=0 := total_zero_of_all_zero (fun i _ => by
      simp [mark,show ¬T i from fun p => no ⟨_,p⟩])
    omega
  rintro ⟨i,l⟩
  have q := le_total_of_mem (f:=mark T) (G.complete i)
  change 1 ≤ total G.verts (mark T)
  simpa [mark,l] using q

theorem linked_graph (p : Pair G r x y) (con : Connected G) : linked E aX aY aJ := by
  classical
  have one {u v : V} (k : Pair G r u v) : Exit G r u ∨ (G.adj u v ∧ Exit G r v) := by
    by_cases h : Exit G r u
    · exact .inl h
    obtain ⟨z,az,ex⟩ := boundary con k.first
    have i := (k.full _ az).resolve_left (fun t => h (t ▸ ex))
    subst z
    obtain ⟨w,d,hw,hd,e⟩ := cross (r:=r) con (fun w => w=u) rfl (Ne.symm k.first.1)
    change w=u at hw; subst w
    have j := (k.full d (next_far k.first e h)).resolve_left hd
    exact .inr ⟨j ▸ e,ex⟩
  have left (q : Exit G r x) : 0<aX+aJ := by
    obtain ⟨g,h,t⟩ := q
    by_cases l : G.adj y g
    · have i : 0<aJ := (positive _ _).2 ⟨g,t,h,l⟩; omega
    have i : 0<aX := (positive _ _).2 ⟨g,t,h,l⟩; omega
  have right (q : Exit G r y) : 0<aY+aJ := by
    obtain ⟨g,h,t⟩ := q
    by_cases l : G.adj x g
    · have i : 0<aJ := (positive _ _).2 ⟨g,t,l,h⟩; omega
    have i : 0<aY := (positive _ _).2 ⟨g,t,h,l⟩; omega
  constructor
  · rcases one p with t|⟨k,z⟩
    · exact .inl (left t)
    have := right z; simp [edge,k]; omega
  rcases one p.swap with t|⟨k,z⟩
  · exact .inl (right t)
  have := left z; simp [edge,G.symm k]; omega

theorem allowed : legal E aX aY aJ m n ↔
    ∀ g, G.adj g r → cap G x y g m n ≤ 1 := by
  classical
  unfold legal A J; simp only [positive]
  constructor
  · rintro ⟨s,t,u⟩ g e
    by_cases h : G.adj x g
    · by_cases l : G.adj y g
      · simpa [cap,h,l] using u ⟨g,e,h,l⟩
      simpa [cap,h,l] using s ⟨g,e,h,l⟩
    by_cases l : G.adj y g
    · simpa [cap,h,l] using t ⟨g,e,l,h⟩
    simp [cap,h,l]
  intro k
  refine ⟨?_,?_,?_⟩
  · rintro ⟨g,e,l,h⟩; simpa [cap,l,h] using k g e
  · rintro ⟨g,e,l,h⟩; simpa [cap,l,h] using k g e
  rintro ⟨g,e,l,h⟩; simpa [cap,l,h] using k g e

noncomputable def free (G : Graph V) (r x y : V) (m n : Nat) : Board V :=
  mark (fun g => G.adj g r ∧ cap G x y g m n=0)

theorem pay_count (G : Graph V) (T : V → Prop) (k : Nat) :
    pay (count G T) k = mass G (fun v => pay (mark T v) k) := by
  by_cases z : k=0
  · simp [pay,z,mass,total_const]
  simp [pay,z,count]

theorem balance (p : Pair G r x y) (m n : Nat) :
    mass G (free G r x y m n)+cost E aX aY aJ m n+3=G.order := by
  classical
  have f : mass G (fun _ => 1) = G.order := by simp [mass,total_const,Graph.order]
  rw [← f,show 3=mass G (single r 1)+mass G (single x 1)+mass G (single y 1) by
    rw [mass_single,mass_single,mass_single]]
  unfold cost A J
  rw [pay_count,pay_count,pay_count]
  unfold mass; simp only [← total_add]
  apply total_congr
  intro g _
  by_cases e : G.adj g r
  · have gx : g≠x := fun i => p.first.2 (i ▸ e)
    have gy : g≠y := fun i => p.second.2 (i ▸ e)
    have gr := ne e
    by_cases i : G.adj x g <;> by_cases j : G.adj y g <;>
      simp [single,free,mark,cap,solo,both,pay,e,gx,gy,gr,i,j] <;>
      split <;> (try split) <;> (try split) <;> omega
  by_cases t : g=r
  · subst g; simp [free,mark,e,pay,solo,both,single,Ne.symm p.first.1,Ne.symm p.second.1]
  rcases p.full g ⟨t,e⟩ with j|j
  · subst g; simp [free,mark,e,pay,solo,both,single,t,p.distinct]
  subst g; simp [free,mark,e,pay,solo,both,single,t,Ne.symm p.distinct]
end Prepub.TwoFar
