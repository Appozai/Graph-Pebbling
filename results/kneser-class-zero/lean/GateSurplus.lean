import GateBands
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {w C : Board Pt}

theorem last {fs : List (Fork Pt)} (ord : Ordered graph w fs)
    (lim : ∀ f ∈ fs, w f.left ≤ 4) (e : Fork Pt)
    (use : Usable graph w e) (top : w e.left=8) :
    Ordered graph w (fs++[e]) := by
  induction fs with
  | nil => simp [Ordered,use]
  | cons f fs ih =>
    obtain ⟨u,l,r⟩ := ord
    refine ⟨u,?_,ih r (fun g m => lim g (.tail _ m))⟩
    intro g t
    rcases List.mem_append.mp t with a|a
    · exact l g a
    have eq := List.mem_singleton.mp a
    subst g
    have low := lim f (by simp)
    have := use.2.2.1
    exact ⟨by omega,by rintro q; rw [q] at low; omega,by rintro q; rw [q] at low; omega⟩

def room (w C : Board Pt) := 196 - (tally w C + base w C)
def credit (w C : Board Pt) := room w C - excessPairs w C

theorem baseline (p : Band w) (h : ¬ Solves graph C 0) : tally w C + base w C ≤ 196 := by
  obtain ⟨fs,v,_,e⟩ := split p.toPacking C
  have := gate_loss p.cert h v; omega

theorem upgrade (p : Band w) (h : ¬ Solves graph C 0)
    {x u v : Pt} {d loss : Nat} (nd : u ≠ v) (a : w u=8) (b : w v=8)
    (pa : WalkLen graph x u d) (pb : WalkLen graph x v d)
    (pos : 0<d) (rate : w x * 2^d=8) (size : 2^d ≤ C x)
    (fee : C x < 2^d+2 → w x ≤ loss) : 8 ≤ room w C + loss := by
  let B y := C y-single x (2^d) y
  have diff : base w C ≤ base w B + loss := by
    by_cases j : x ∈ sources
    · have l := total_le_total (xs:=sources) (f:=value w C)
        (g:=fun y => value w B y + (if y=x then loss else 0)) (by
          intro y _
          by_cases t : y=x
          · subst y
            simp only [value,B,single,↓reduceIte]
            split <;> split <;> omega
          simp [B,single,t,value])
      rw [total_add,total_ite_eq (show sources.Nodup from graph.nodup.filter _) j] at l
      exact l
    have eq : base w C=base w B := by
      apply total_congr; intro y m
      have t : y ≠ x := fun e => j (e ▸ m)
      simp [B,value,single,t]
    omega
  obtain ⟨fs,⟨o,paid⟩,lim,e⟩ := split p.toPacking B
  let g : Fork Pt := ⟨u,v,single x (2^d)⟩
  have good : Usable graph w g := fork_walk nd (by omega) (by omega) (by omega) pos pa pb
  have f : Valid w C (fs++[g]) := by
    refine ⟨last o lim g good a,?_⟩
    intro y
    have l := paid y
    unfold funds at *
    rw [total_append,total_cons,total_nil]
    change _ + (single x (2^d) y+0) ≤ C y
    unfold B at l
    by_cases i : y=x
    · subst y; simp only [single,↓reduceIte] at *; omega
    simp only [single,i,↓reduceIte] at *; omega
  have v := gate_loss p.cert h f
  unfold gain at v e
  rw [total_append,total_cons,total_nil,show w g.left=8 from a] at v
  unfold room; omega

theorem on_bonus (p : Band w) (h : ¬ Solves graph C 0) {x : Pt} (on : w x=2) (big : 4 ≤ C x) :
    6 ≤ room w C ∧ (6 ≤ C x → 8 ≤ room w C) := by
  obtain ⟨u,v,ne,l,r,a,b⟩ := (p.path x on).1
  have := upgrade (d:=2) (loss:=2) p h ne a b l r (by decide) (by omega) big (by omega)
  refine ⟨by omega,?_⟩
  intro hi
  have full := upgrade (d:=2) (loss:=0) p h ne a b l r (by decide) (by omega) big (by omega)
  omega

theorem off_bonus (p : Band w) (h : ¬ Solves graph C 0) {x : Pt} (off : w x=1) (big : 8 ≤ C x) :
    7 ≤ room w C := by
  obtain ⟨y,z,_,adj,_,on,_⟩ := p.cert.strategy.choice x off
  obtain ⟨u,v,ne,l,r,a,b⟩ := (p.path y on).1
  have := upgrade (loss:=1) (d:=3) p h ne a b (.step adj l) (.step adj r) (by decide) (by omega) big (by omega)
  omega

theorem charged (p : Band w) (h : ¬ Solves graph C 0) :
    tally w C + base w C + credit w C + excessPairs w C ≤ 196 ∧
    (excessPairs w C > 0 → 4 ≤ credit w C) := by
  obtain ⟨cap,get⟩ := over_cap p h
  have l := baseline p h
  have k : 0 < excessPairs w C → 8 ≤ room w C := by
    intro t; obtain ⟨x,a,b⟩ := get t
    exact (on_bonus p h a (by omega)).2 (by omega)
  unfold credit room at *; omega

theorem big_credit (p : Band w) (h : ¬ Solves graph C 0) {x : Pt}
    (low : w x=1 ∨ w x=2) (big : 8 ≤ C x) : 4 ≤ credit w C := by
  by_cases v : excessPairs w C>0
  · exact (charged p h).2 v
  unfold credit
  rcases low with a|a
  · have := off_bonus p h a big; omega
  have := on_bonus p h a (by omega); omega

theorem bonus (p : Band w) (h : ¬ Solves graph C 0)
    (small : ∀ x, net x=7 → C x < 8) {x : Pt} (on : w x=2) (big : 4 ≤ C x) :
    6 ≤ credit w C ∧ (6 ≤ C x → 8 ≤ credit w C) := by
  have z : excessPairs w C=0 := total_zero_of_all_zero (by
    intro y j
    have := small y (of_decide_eq_true (List.mem_filter.mp j).2)
    unfold over; split <;> omega)
  unfold credit; rw [z,Nat.sub_zero]; exact on_bonus p h on big
end Prepub.K94.Packing
