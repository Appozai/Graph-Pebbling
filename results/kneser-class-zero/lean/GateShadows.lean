import GateVacancy
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 1800000
variable {w u v C : Board Pt}

def Shape (w : Board Pt) (g : Pt) :=
  w g=16 ∧ ∀ x, w x < 4 ∨ w x=4 ∨ w x=8 ∨ (w x=16 ∧ x=g)

def Shut (w u C : Board Pt) :=
  ∀ A, Losing A → Fixed u C A → ∀ x, w x=8 → A x ≤ 1

def Divide (w u v : Board Pt) :=
  (∀ x, w x=8 → u x=0 ∧ v x=0) ∧ (∀ y, w y=4 → u y=0 ∨ v y=0)

theorem saturated (s : Certified w) {g : Pt} (p : Shape w g)
    (h : Losing C) (c : Calm w C) (l : Close w C) (emp : C g=0)
    (idle : ∀ x, w x=4 → C x ≤ 1) (low : ∀ x, w x=8 → C x ≤ 2) : False := by
  have stop (x) (e : w x=8) : C x ≤ 1 := by
    have q : Below w C x := by
      intro y a b
      rcases p.2 y with r|r|r|r
      · exact c y a r
      · exact idle y r
      · omega
      omega
    have := low x e
    apply Nat.le_of_not_gt; intro b
    have := one_hole s h (x:=x) (by omega) q (by omega)
    unfold Close at l; omega
  have q : Below w C g := by
    intro y a b
    have := p.1
    rcases p.2 y with r|r|r|r
    · exact c y a r
    · exact idle y r
    · exact stop y r
    omega
  have := p.1
  have := one_hole s h (x:=g) (by omega) q (by rw [emp])
  unfold Close at l; omega

theorem triangle (s : Certified w) {g : Pt} (p : Shape w g)
    (h : Losing C) (c : Calm w C) (l : Close w C) (emp : C g=0)
    (pair : Divide w u v) (one : Shut w u C) (two : Shut w v C) : False := by
  have replay (U A : Board Pt) (y x : Pt) (e : graph.adj y x) (a : U y=0) (b : U x=0)
      (f : Fixed U C A) (bad : Losing A) (s : 2 ≤ A y) :
      ∃ T, Losing T ∧ Fixed U C T ∧ T x=A x+1 ∧ T y+2=A y ∧
        ∀ z, z ≠ y → z ≠ x → T z=A z := by
    obtain ⟨T,t,r,j,m⟩ := step bad e s
    refine ⟨T,t,?_,j,r,m⟩
    intro z q
    rw [m z (by rintro rfl; omega) (by rintro rfl; omega),f z q]
  have run (B A D : Board Pt)
      (fail : Losing B) (cold : Calm w B) (near : Close w B) (empty : B g=0)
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
        have eq := weight_step (G:=graph) (w:=w) r j m ne (by omega)
        have same : holes w T=holes w B := by
          funext z; unfold holes; split
          · rw [m z (by rintro rfl; omega) (by rintro rfl; omega)]
          rfl
        have co : Calm w T := by
          intro z a b; rw [m z (by rintro rfl;omega) (by rintro rfl;omega)]; exact cold z a b
        have cl : Close w T := by unfold Close tally at *; rwa [eq,same]
        have em : T g=0 := by
          have := p.1
          rw [m g (by rintro rfl;omega) (by rintro rfl;omega),empty]
        have next := ih _ (show mass graph T < n by omega) T
        rcases ysum y wy with ⟨u0,k⟩|⟨v0,k⟩
        · obtain ⟨A',a',f',j',r',m'⟩ := replay u A y x e u0 (pair.1 x wx).1 fa ha (by omega)
          refine next A' D t co cl em a' hd f' fd ?_ ?_ rfl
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
          refine next A D' t co cl em ha d' fa f' ?_ ?_ rfl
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
      apply saturated s p fail cold near empty
      · intro x q; exact Nat.le_of_not_gt (fun gt => act ⟨x,q,gt⟩)
      intro x q
      have := one A ha fa x q
      have := two D hd fd x q
      have := xsum x q
      omega
  refine run C C C h c l emp h h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by omega) ?_
  intro y r
  exact (pair.2 y r).elim (fun a => .inl ⟨a,Nat.le_refl _⟩) (fun b => .inr ⟨b,Nat.le_refl _⟩)
end Prepub.K94.Packing
