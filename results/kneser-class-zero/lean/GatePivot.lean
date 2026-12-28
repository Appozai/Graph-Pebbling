import GateUpdate
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {C : Board Pt} {i j k : Idx}

theorem triangle_top {u v : Board Pt} (h : Losing C) (l : sideScore i C=6)
    (emp : C (hub i)=0) (pair : Divide (chart i) u v)
    (one : Shut (chart i) u C) (two : Shut (chart i) v C) : False := by
  let w := chart i
  let g := hub i
  have p : Shape w g := ⟨(sizes i).1,fun x => ((sizes i).2 x).1⟩
  have s : Certified w := ok i
  have replay (U A : Board Pt) (y x : Pt) (e : graph.adj y x) (a : U y=0) (b : U x=0)
      (f : Fixed U C A) (bad : Losing A) (s : 2 ≤ A y) :
      ∃ T, Losing T ∧ Fixed U C T ∧ T x=A x+1 ∧ T y+2=A y ∧
        ∀ z, z ≠ y → z ≠ x → T z=A z := by
    obtain ⟨T,t,r,j,m⟩ := step bad e s
    refine ⟨T,t,?_,j,r,m⟩
    intro z q
    rw [m z (by rintro rfl; omega) (by rintro rfl; omega),f z q]
  have run (B A D : Board Pt)
      (fail : Losing B) (near : sideScore i B=6) (empty : B g=0)
      (ha : Losing A) (hd : Losing D) (fa : Fixed u C A) (fd : Fixed v C D)
      (xsum : ∀ x, w x=8 → B x ≤ A x+D x)
      (ysum : ∀ y, w y=4 → (u y=0 ∧ B y ≤ A y) ∨ (v y=0 ∧ B y ≤ D y)) : False := by
    induction hn : mass graph B using Nat.strongRecOn generalizing B A D with
    | ind n ih =>
      by_cases act : ∃ y, w y=4 ∧ 2 ≤ B y
      · obtain ⟨y,wy,big⟩ := act
        obtain ⟨x,e,b⟩ := s.strategy.parent y (by omega)
        obtain ⟨T,t,r,j,m⟩ := step fail e big
        have wx : w x=8 := by
          rcases b with b|b
          · exact False.elim (t ⟨_,.refl _,by rw [←b,j]; omega⟩)
          omega
        have ne : y ≠ x := by rintro rfl; omega
        have st := step_mass graph (show Step graph B T from ⟨y,x,e,big,r,j,m⟩)
        have cl : sideScore i T=6 := by
          have wy' : chart i y=4 := wy
          have wx' : chart i x=8 := wx
          have eq := score_step (i:=i) ne r j m 1 1 (by omega) (by omega)
            (by simp [pts,wy'];omega) (by simp [pts,wx',j])
          omega
        have em : T g=0 := by
          have := p.1
          rw [m g (by rintro rfl;omega) (by rintro rfl;omega),empty]
        have next := ih _ (show mass graph T < n by omega) T
        rcases ysum y wy with ⟨u0,k⟩|⟨v0,k⟩
        · obtain ⟨A',a',f',j',r',m'⟩ := replay u A y x e u0 (pair.1 x wx).1 fa ha (by omega)
          refine next A' D t cl em a' hd f' fd ?_ ?_ rfl
          · intro z q
            have := xsum z q
            by_cases z0 : z=x
            · subst z; omega
            rw [m z (by rintro rfl;omega) z0,m' z (by rintro rfl;omega) z0]; exact this
          intro z q
          by_cases z0 : z=y
          · subst z; exact .inl ⟨u0,by omega⟩
          rw [m z z0 (by rintro rfl;omega),m' z z0 (by rintro rfl;omega)]
          exact ysum z q
        · obtain ⟨D',d',f',j',r',m'⟩ := replay v D y x e v0 (pair.1 x wx).2 fd hd (by omega)
          refine next A D' t cl em ha d' fa f' ?_ ?_ rfl
          · intro z q
            have := xsum z q
            by_cases z0 : z=x
            · subst z; omega
            rw [m z (by rintro rfl;omega) z0,m' z (by rintro rfl;omega) z0]; exact this
          intro z q
          by_cases z0 : z=y
          · subst z; exact .inr ⟨v0,by omega⟩
          rw [m z z0 (by rintro rfl;omega),m' z z0 (by rintro rfl;omega)]
          exact ysum z q
      apply even_end fail near empty
      · intro x q; exact Nat.le_of_not_gt (fun gt => act ⟨x,q,gt⟩)
      intro x q
      have := one A ha fa x q
      have := two D hd fd x q
      have := xsum x q
      omega
  refine run C C C h l emp h h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by omega) ?_
  intro y r
  exact (pair.2 y r).elim (fun a => .inl ⟨a,Nat.le_refl _⟩) (fun b => .inr ⟨b,Nat.le_refl _⟩)
theorem pivot_top (h : Losing C) (p : slack C i=0) (q : slack C j=0) (r : slack C k=0)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (m : ¬ Meeting C i j) (n : ¬ Meeting C i k) : False := by
  have pair : Divide (chart i) (chart j) (chart k) := by
    constructor
    · intro x wx; exact ⟨(cross i j ij x wx).1,(cross i k ik x wx).1⟩
    intro y t
    by_cases a : chart j y=0
    · exact .inl a
    have b : chart j y=4 := by
      have g : ∀ x, ∀ i j : Idx, i ≠ j → chart i x=4 → chart j x=0 ∨ chart j x=4 := by decide
      exact (g y i j ij t).resolve_left a
    exact .inr (no_three y i t j ij b k ik jk)
  have a := (side_bound i h).1
  have b := (side_bound j h).1
  have c := (side_bound k h).1
  unfold slack at p q r
  exact triangle_top (i:=i) h (by omega) (by omega) pair
    (lock_top ij (by omega) m) (lock_top ik (by omega) n)
end Prepub.K94.Packing
