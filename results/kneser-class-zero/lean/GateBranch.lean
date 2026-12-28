import GateCut
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000
def along (x : Pt) : List Pt → Bool
  | [] => true
  | y::ys => decide (net y=7) && decide (∀ j, elements x j=true → elements y j=false) && along y ys

def line (i : Idx) (x : Pt) (l : List Pt) :=
  along x l && decide (2 ≤ (l.filter (fun v => chart i v==2)).length)
def trident (i : Idx) (x : Pt) (ls : List (List Pt)) :=
  ls.all (line i x) && decide (ls.length=3 ∧ (x::ls.flatten).Nodup)
def yLoss (C : Board Pt) (i : Idx) (x : Pt) := if chart i x=4 then 1-C x%2 else 0
def costY (C : Board Pt) (i : Idx) := mass graph (yLoss C i)
def need (C : Board Pt) (i : Idx) := sideScore i C-4

def sister (i : Idx) (x : Pt) : Pt :=
  match i with
  | 0 => (data0 x).2.2
  | 1 => (data1 x).2.2
  | 2 => (data2 x).2.2
  | 3 => (data3 x).2.2
  | 4 => (data4 x).2.2

def into (i : Idx) (x : Pt) := [parent i x,sister i x]
def onSites (i : Idx) (l : List Pt) := l.filter (fun v => chart i v==2)
def distinct (i : Idx) (ls : List (List Pt)) :=
  decide ((ls.flatten.flatMap (fun x => if chart i x=2 then into i x else [])).Nodup)
def checked (i : Idx) (x : Pt) (ls : List (List Pt)) := trident i x ls && distinct i ls

variable {C : Board Pt} {x y : Pt} {i : Idx}

theorem arms : ∀ i x, chart i x=2 →
    let a := parent i x
    let b := sister i x
    disj x a ∧ disj x b ∧ chart i a=4 ∧ chart i b=4 ∧
      parent i a ≠ parent i b := by
  unfold disj; decide

theorem branches (h : Losing C) (b : 2 ≤ C x) (on : chart i x=2) :
    need C i ≤ total (into i x) (yLoss C i) := by
  obtain ⟨u,v,w,t,neq⟩ := arms i x on
  have z {y} (e : graph.adj x y) (a : chart i y=4) (r : C y%2=1) :
      sideScore i C ≤ 5 ∧ (sideScore i C=5 →
        ∀ k, chart i k=8 → (view i C k+single (parent i y) 1 k)%2=1) := by
    obtain ⟨D,d,p,q,m⟩ := step h e b
    obtain ⟨l,j⟩ := delta_step (i:=i) (by rintro rfl; omega) p q m (by omega) (by omega) r
    rw [show outgoing i x=0 by simp [outgoing,on],show outgoing i y=1 by simp [outgoing,a]] at l j
    obtain ⟨g,f⟩ := side_bound i d
    refine ⟨by omega,fun r k s => ?_⟩
    rw [←j]; simp [single,f (by omega) k s]
  have j := (side_bound i h).1
  unfold need into
  simp only [total_cons,total_nil,yLoss,w,t,↓reduceIte]
  by_cases a : C (parent i x)%2=1
  · obtain ⟨m,n⟩ := z u w a
    by_cases r : C (sister i x)%2=1
    · have k := ((levels i _).1 w).2
      have q : sideScore i C ≠ 5 := by
        intro g
        have c := n g _ k
        have d := (z v t r).2 g _ k
        simp [single,neq] at c d; omega
      omega
    omega
  by_cases r : C (sister i x)%2=1
  · have := (z v t r).1; omega
  omega

theorem outside (i : Idx) (s : net x=7) (r : net y=7) (C : Board Pt) {D : Board Pt}
    (m : ∀ z, z ≠ x → z ≠ y → D z=C z) :
    sideScore i D=sideScore i C ∧ yLoss D i=yLoss C i := by
  have a := low_far x s i; have b := low_far y r i
  have e : (fun z => pts (chart i z) (D z)) = (fun z => pts (chart i z) (C z)) := by
    funext z
    by_cases t : chart i z ≤ 2
    · simp [pts,show chart i z ≠ 4 by omega,show chart i z ≠ 8 by omega,show chart i z ≠ 16 by omega]
    rw [m z (by rintro rfl;omega) (by rintro rfl;omega)]
  constructor
  · have := (sizes i).1
    unfold sideScore; rw [projected_total,projected_total,e,m _ (by rintro rfl;omega) (by rintro rfl;omega)]
  funext z; unfold yLoss; split
  · rw [m z (by rintro rfl;omega) (by rintro rfl;omega)]
  rfl

def debit (C : Board Pt) (i : Idx) (x : Pt) :=
  if chart i x=2 then total (into i x) (yLoss C i) else 0

theorem follow (h : Losing C) (s : net x=7) (b : 2 ≤ C x) (l : List Pt)
    (nd : (x::l).Nodup) (a : along x l=true) (m : total l (zEven C)=0) :
    (onSites i l).length*need C i ≤ total l (debit C i) := by
  induction l generalizing C x with
  | nil => simp [onSites]
  | cons y ys ih =>
    simp only [along,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨v,e⟩,p⟩ := a
    obtain ⟨D,d,_,q,t⟩ := step h (x:=x) (y:=y) e b
    obtain ⟨f,g⟩ := outside i s v C t
    have j : debit D i = debit C i := by unfold debit;rw [g]
    have k : need D i=need C i := by unfold need;rw [f]
    rw [total_cons] at m
    have l : 2 ≤ D y := by
      have u : zEven C y = 0 := by omega
      unfold zEven at u;rw [ite_eq_left v] at u; omega
    obtain ⟨r,n⟩ := List.nodup_cons.mp nd
    have u : total ys (zEven D)=0 := total_zero_of_all_zero (by
      intro z w
      have a : z ≠ x := by rintro rfl; exact r (.tail _ w)
      have b : z ≠ y := by rintro rfl; exact (List.nodup_cons.mp n).1 w
      have o := total_eq_zero_iff.mp (show total ys (zEven C)=0 by omega) z w
      unfold zEven at *; rw [t z a b]; exact o)
    have z := ih d v l n p u
    rw [k,j] at z
    by_cases on : chart i y=2
    · have a := branches d l on
      rw [k,g] at a
      rw [total_cons,show debit C i y=total (into i y) (yLoss C i) by simp [debit,on]]
      simp only [onSites,List.filter_cons,beq_iff_eq,on,↓reduceIte,List.length_cons,Nat.succ_mul] at *
      omega
    simp [onSites,on,debit] at z ⊢;exact z
end Prepub.K94.Packing
