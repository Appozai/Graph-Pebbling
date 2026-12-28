import GateHoles
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Road := Pt × List Pt
def visits (a : Road) := a.1 :: a.2
def outgoing (i : Idx) (v : Pt) := if chart i v=4 then 1 else 0
def route (i : Idx) (y : Pt) (x : Pt) : List Pt → Bool
  | [] => decide (∀ j, elements x j=true → elements y j=false)
  | z::zs => decide (∀ j, elements x j=true → elements z j=false) &&
      decide (chart i z < 4) && route i y z zs

def usable (i : Idx) (x : Pt) (r : Road) :=
  route i r.1 x r.2 && decide (chart i r.1=4 ∧ (chart i x=4 → parent i x ≠ parent i r.1)) &&
    (visits r).all tagged

def check (i : Idx) (x : Pt) (rs : List Road) :=
  rs.all (usable i x) &&
  decide ((x::rs.flatMap visits).Nodup ∧ (rs.map (fun a => parent i a.1)).Nodup ∧
    rs.length = if net x=7 then 4 else 3)

def eligible (i : Idx) (x : Pt) :=
  chart i x ≤ 4 ∧ (tagged x=true ∨ ∃ j, chart j x=8)

instance (i : Idx) (x : Pt) : Decidable (eligible i x) := by unfold eligible; infer_instance

variable {i : Idx} {C D : Board Pt} {x y : Pt}

def Delta (i : Idx) (C D : Board Pt) (x y : Pt) (p q : Nat) :=
  sideScore i D + p = sideScore i C + q ∧
    ∀ z, view i D z + single (parent i x) p z = view i C z + single (parent i y) q z

theorem delta_step (g : x ≠ y) (a : D x+2=C x) (b : D y=C y+1)
    (m : ∀ z, z ≠ x → z ≠ y → D z=C z)
    (sx : chart i x ≤ 4) (sy : chart i y ≤ 4) (odd : C y%2=1) :
    Delta i C D x y (outgoing i x) (outgoing i y) := by
  constructor
  · apply score_step g a b m _ _ (by omega) (by omega)
    · unfold pts outgoing; split <;> (try simp [show chart i x ≠ 8 by omega,show chart i x ≠ 16 by omega]) <;> omega
    unfold pts outgoing; split <;> (try simp [show chart i y ≠ 8 by omega,show chart i y ≠ 16 by omega]) <;> omega
  intro z
  let unit (v : Pt) (n : Nat) := packet i (fun _ => n) v z
  have idem (B : Board Pt) : view i B z = mass graph (fun v => unit v (B v)) := rfl
  rw [idem,idem]
  apply ledger_step g a b m unit
  · simp only [unit,packet,outgoing,single]
    by_cases t : chart i x=4
    · simp only [t,↓reduceIte,single]; split <;> omega
    simp [t,show chart i x ≠ 8 by omega,show chart i x ≠ 16 by omega]
  simp only [unit,packet,outgoing,single]
  by_cases t : chart i y=4
  · simp only [t,↓reduceIte,single]; split <;> omega
  simp [t,show chart i y ≠ 8 by omega,show chart i y ≠ 16 by omega]

theorem ride (h : Losing C) (s : chart i x ≤ 4) (t : chart i y=4) (xs : List Pt)
    (path : route i y x xs=true) (big : 2 ≤ C x) (n : (x::y::xs).Nodup)
    (odd : ∀ z ∈ y::xs, C z%2=1) :
    ∃ D, Losing D ∧ Delta i C D x y (outgoing i x) 1 := by
  induction xs generalizing C x with
  | nil =>
    have e : graph.adj x y := by simp [route] at path; exact path
    obtain ⟨D,k,a,b,m⟩ := step h e big
    have v := delta_step (show x ≠ y by intro j; subst y; exact graph.irrefl x e) a b m s (Nat.le_of_eq t) (odd y (by simp))
    rw [show outgoing i y=1 by simp [outgoing,t]] at v
    exact ⟨D,k,v⟩
  | cons z zs ih =>
    simp only [route,Bool.and_eq_true,decide_eq_true_eq] at path
    obtain ⟨⟨e,r⟩,p⟩ := path
    have adj : graph.adj x z := e
    obtain ⟨A,k,a,b,m⟩ := step h adj big
    have v := delta_step (show x ≠ z by intro j; subst z; exact graph.irrefl x adj) a b m s (Nat.le_of_lt r) (odd z (by simp))
    have no := List.nodup_cons.mp n
    obtain ⟨ny,l⟩ := List.nodup_cons.mp no.2
    obtain ⟨nz,u⟩ := List.nodup_cons.mp l
    simp only [List.mem_cons,not_or] at ny no
    have nd : (z::y::zs).Nodup := List.nodup_cons.mpr
      ⟨by simp [Ne.symm ny.1,nz],List.nodup_cons.mpr ⟨ny.2,u⟩⟩
    have rest : ∀ w ∈ y::zs, A w%2=1 := by
      intro w g
      have i0 : w ≠ x := by rintro rfl; simp only [List.mem_cons] at g; exact g.elim no.1.1 no.1.2.2
      have i1 : w ≠ z := by rintro rfl; simp only [List.mem_cons] at g; exact g.elim (Ne.symm ny.1) nz
      rw [m w i0 i1]; exact odd w (by simp only [List.mem_cons] at g ⊢; exact g.imp_right Or.inr)
    have := odd z (by simp)
    obtain ⟨D,d,l1,l2⟩ := ih k (Nat.le_of_lt r) p (by omega) nd rest
    have f : outgoing i z=0 := by simp [outgoing,show chart i z ≠ 4 by omega]
    obtain ⟨q,both⟩ := v
    rw [f] at q l1
    refine ⟨D,d,by omega,?_⟩
    intro w
    have v1 := both w; have v2 := l2 w
    have eq : single (parent i z) (outgoing i z) w=0 := by simp [single,f]
    omega
end Prepub.K94.Packing
