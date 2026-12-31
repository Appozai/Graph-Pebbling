import PeakLocal
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenPeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross TenBridge
variable {m a k n : Nat} {A C : V → Prop}

variable {b i j l t s : V}


-- Three distinct neighbors of one vertex, each pair having that vertex
-- as its sole common closed neighbor, obstruct every transported Close.
theorem incompatible (pin : Pin G l x z u) (other : Pin G x l z v)
    (xl : x≠l) (xz : x≠z) (lz : l≠z) (h : Close G u t) : False := by
  have vu : v=u := pin.left v (.inr other.xl) (.inr other.xx)
  subst v
  obtain ⟨ne,b,g⟩ := h
  by_cases lb : l=b
  · subst b
    exact ne (other.right t (g z (.inr pin.xz) lz.symm) (g x (.inr pin.xx) xl)).symm
  have tl := g l (.inr pin.xl) lb
  by_cases xb : x=b
  · subst b
    exact ne (pin.right t (g z (.inr pin.xz) xz.symm) tl).symm
  exact ne (pin.left t (g x (.inr pin.xx) xb) tl).symm

theorem full_contradiction (tr : TransitiveAt G r) (diam : ∀ v, Within G v)
    (h : High G r B) (p : Packed G B) (full : Full G r B)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) : False := by
  obtain ⟨F⟩ := exists_frame (diam r)
  obtain ⟨y,a,one⟩ := unique_exit h.exp p diam sc F
  have enough : 2 ≤ sites G (fun v => Hot F B v ∧ v≠y) := by
    have := AtGate.pressure (n:=0) h.exp p diam sc F
    have := sites_drop (G:=G) a
    omega
  obtain ⟨i,ai,iy⟩ := sites_some (Nat.le_trans (by decide : 1 ≤ 2) enough)
  obtain ⟨j,⟨aj,jy⟩,ji⟩ := sites_two enough i
  obtain ⟨l,fl,bl⟩ := (AtGate.info h.exp p a).2.2.1
  obtain ⟨x,fx,bx⟩ := (AtGate.info h.exp p ai).2.2.1
  obtain ⟨z,fz,bz⟩ := (AtGate.info h.exp p aj).2.2.1
  have dx : Donor F B y i x := ⟨ai,iy,fx,bx⟩
  have dz : Donor F B y j z := ⟨aj,jy,fz,bz⟩
  obtain ⟨l',u,kl',pin,kx⟩ := common h p full diam a dx dz ji.symm
  obtain ⟨x',v,kx',other,kl⟩ := common h p full diam ai
    (show Donor F B i y l from ⟨a,iy.symm,fl,bl⟩)
    (show Donor F B i j z from ⟨aj,ji,fz,bz⟩) jy.symm
  have el := lost_one h.exp p a kl' kl
  have ex := lost_one h.exp p ai kx' kx
  subst l'; subst x'
  obtain ⟨t,H⟩ := close_everywhere tr (close_at h p full diam a dx kl pin one) u
  apply incompatible pin other _ _ _ H
  · intro eq; subst x; exact iy (fx.2.symm.trans fl.2)
  · intro eq; subst x; exact ji (fz.2.symm.trans fx.2)
  intro eq; subst l; exact jy (fz.2.symm.trans fl.2)

-- A packed failure above the indicated surplus must have an empty
-- vertex beyond the closed neighborhood, in every degree.
theorem outside_empty (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (p : Packed G B) (m : piRooted G c r 1 + 11 ≤ mass G B) :
    ∃ v, v ≠ r ∧ ¬ G.adj v r ∧ B v = 0 := by
  have h : High G r B := fun W le win => by have := cheap_forbidden c bad W le win; omega
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  apply Classical.byContradiction; intro none
  apply full_contradiction tr (all_centers tr d) h p _ (by omega)
  intro v ne far
  apply Nat.le_of_not_lt; intro lo
  exact none ⟨v,ne,far,by omega⟩

-- If all neighbors were empty, their number plus the root would
-- already use the entire allowance in the remaining degree-nine branch.
theorem occupied_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (p : Packed G B) :
    ∃ b, G.adj b r ∧ 1 ≤ B b := by
  classical
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  have z : sites G (fun v => B v=0) = zeroCount G B := by
    unfold zeroCount sites
    rw [filter_len_eq_total_prop]
    apply total_congr; intro v _
    by_cases h : B v = 0 <;> simp [h]
  apply Classical.byContradiction; intro none
  have low : ∀ v, N G r v → B v=0 := by
    rintro v (e|e)
    · subst v; exact root_empty c sc bad
    exact Nat.eq_zero_of_not_pos fun f => none ⟨v,G.symm e,f⟩
  have l := sites_mono (G:=G) (p:=N G r) (q:=fun v => B v=0) low
  rw [regular tr,z] at l
  obtain ⟨v,ne,far,bv⟩ := outside_empty c tr d sc bad p (by omega)
  have drop := sites_drop (G:=G) (p:=fun v => B v=0) (a:=v) bv
  have inc : sites G (N G r) ≤ sites G (fun u => B u=0 ∧ u≠v) := by
    apply sites_mono
    intro u n
    exact ⟨low u n,fun e => by subst u; exact far (G.symm (n.resolve_left ne))⟩
  rw [regular tr] at inc
  have hard : Hard G r B := fun W le w => by have := cheap_forbidden c bad W le w; omega
  have := TenCross.ceiling hard p (all_centers tr d)
  omega
end TenPeak
#print axioms TenPeak.full_contradiction
#print axioms TenPeak.outside_empty
#print axioms TenPeak.occupied_nine
