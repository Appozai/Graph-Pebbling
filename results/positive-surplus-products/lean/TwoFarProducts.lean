import Pentagonal
import TwoFarCores
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1700000
variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {r x y : V}
    {H : Graph W} {b : W} {p q : Nat}
local notation "aX" => A G r x y
local notation "aY" => A G r y x
local notation "aJ" => J G r x y
local notation "E" => edge G x y

omit [DecidableEq V] in
theorem Fits.from_pent (f : Fits G r p) : FromPent G r p := by
  intro W _ H b q t _
  exact f t

omit [DecidableEq V] in
theorem joint (G : Graph V) (r x y : V) : J G r y x = J G r x y := by
  have s : both G r y x = both G r x y := by
    funext i; simp [both,and_comm]
  simp [J,s]

theorem sorted (con : Connected G) (s : Pair G r x y) (ab : aX≤aY) :
    FromPent G r (piRooted G con r 1) := by
  classical
  have le := piRooted_ge_order G con r
  have link := linked_graph s con
  have formula := price s con
  by_cases z : aX+aJ=0
  · obtain ⟨ee,j⟩ := link.1.resolve_left (by omega)
    have adj : G.adj x y := by simpa [edge] using ee
    have eq : piRooted G con r 1 = G.order + max 1 (5-aY) := by
      rw [formula]; simp [excess,ee,show aJ=0 by omega,show aX=0 by omega]
    rw [eq]; exact (leaf s adj j).from_pent
  by_cases u : 2≤aX+aJ
  · have v : Twice G r y := two_gates (y:=x) (by rw [joint]; omega)
    have c : IsC2P G r := by
      intro i
      by_cases h : i=r
      · exact .inl h
      by_cases d : G.adj i r
      · exact .inr (.inl d)
      right; right
      rcases s.full i ⟨h,d⟩ with rfl|rfl
      · exact two_gates u
      exact v
    exact ((fits_c2p c).weaken le).from_pent
  by_cases common : 0<aJ
  · obtain ⟨g,gr,gx,gy⟩ := (positive _ (both G r x y)).mp common
    by_cases t : E=true ∧ 0<aY
    · obtain ⟨h,hr,hy,hx⟩ := (positive _ (solo G r y x)).mp t.2
      exact use_pent s (by simpa [edge] using t.1) gr gx hr hy (fun i => hx (i ▸ gx)) le
    have low : G.order+1 ≤ piRooted G con r 1 := by
      rw [formula]; cases k : E <;> simp [excess,k] at t ⊢ <;>
        (try split) <;> (try split) <;> omega
    have f : Fits G r (G.order+1) := by
      apply one_copy gr
      intro i h; right
      rcases s.full i h with rfl|rfl <;> assumption
    exact (f.weaken low).from_pent
  obtain ⟨g,gr,gx,gy⟩ := (positive _ (solo G r x y)).mp (show 0<aX by omega)
  obtain ⟨h,hr,hy,hx⟩ := (positive _ (solo G r y x)).mp (show 0<aY by omega)
  by_cases t : E=true
  · exact use_pent s (by simpa [edge] using t) gr gx hr hy (fun i => hx (i ▸ gx)) le
  have eq : piRooted G con r 1 = G.order+((2-aX)+(2-aY)) := by
    rw [formula]; simp [excess,t,show aJ=0 by omega]
  by_cases j : 2≤aY
  · have f : Fits G r (G.order+1) := by
      apply one_copy gr
      intro i l
      rcases s.full i l with d|d
      · subst i; exact .inr gx
      subst i; left
      exact two_gates (y:=x) (by omega)
    exact (f.weaken (by omega)).from_pent
  let f (i : Fin 2) := if i=0 then g else h
  have gate (i) : G.adj (f i) r := by unfold f; split <;> assumption
  have hit : Fits G r (G.order+2) := by
    apply copies f gate
    intro i l; right
    rcases s.full i l with d|d
    · subst i; exact ⟨0,gx⟩
    subst i; exact ⟨1,hy⟩
  exact (hit.weaken (by omega)).from_pent

theorem reduction (con : Connected G) (r : V) (k : (far G r).length ≤ 2) :
    FromPent G r (piRooted G con r 1) := by
  classical
  by_cases m : ∃ x y, Away G r x ∧ Away G r y ∧ x≠y
  · obtain ⟨x,y,a,d,i⟩ := m
    have s : Pair G r x y := by
      refine ⟨a,d,i,?_⟩
      intro v l
      apply Classical.byContradiction; intro no
      have n : [x,y,v].Nodup := by
        simp [i,show x≠v from fun t => no (.inl t.symm),show y≠v from fun t => no (.inr t.symm)]
      have h : [x,y,v].length ≤ (far G r).length := by
        apply nodup_sub_length_le n
        intro w u; apply (Far.mem w).mpr; simp at u
        rcases u with rfl|rfl|rfl <;> assumption
      simp at h; omega
    rcases Nat.le_total (A G r x y) (A G r y x) with t|t
    · exact sorted con s t
    exact sorted con s.swap t
  exact (singleton con r (fun x y a d => Classical.byContradiction
    (fun i => m ⟨x,y,a,d,i⟩))).from_pent

def Square25 := HasRootedUpper (Cart pent pent) (0,0) 1 25

def SmallProducts : Prop :=
  ∀ {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}
    (con : Connected G) (conn : Connected H) (r : V) (b : W),
    (far G r).length ≤ 2 → (far H b).length ≤ 2 →
    HasRootedUpper (Cart G H) (r,b) 1 (piRooted G con r 1 * piRooted H conn b 1)

theorem iff_square : SmallProducts ↔ Square25 := by
  constructor
  · intro t
    have upper := t pent_con pent_con 0 0 pent_pair.small pent_pair.small
    rw [pent_price] at upper
    exact upper
  intro sq V W _ _ G H con conn r b a d
  have h : Partner H b (piRooted H conn b 1) :=
    ⟨conn,(piRooted_spec _ _ _ _).1,four_far conn b (by omega)⟩
  refine reduction con r a h ?_
  have w := reduction conn b d pent_partner sq
  rw [Nat.mul_comm] at w
  exact hasRootedUpper_cart_symm _ _ _ _ _ _ w

#print axioms reduction
#print axioms iff_square
end Prepub.TwoFar
