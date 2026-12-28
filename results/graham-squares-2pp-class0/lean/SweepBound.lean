import LegalSweep
open GraphPebbling.Core ArmCount
namespace LayerMoves

/-- Discrete convexity in the useful form. The ratio 2^d / d is
nondecreasing starting at d = 1. -/
theorem pow_back {c n d p : Nat} (hd : 0 < d) (hn : d ≤ n)
    (h : 2^(n+p) ≤ n*c) : 2^(d+p) ≤ d*c := by
  induction hn with
  | refl => exact h
  | @step n hn ih =>
    apply ih
    rw [Nat.succ_add,Nat.pow_succ,Nat.succ_mul] at h
    have hc := Nat.mul_le_mul_right c (show 1 ≤ n from Nat.le_trans hd hn)
    rw [Nat.one_mul] at hc
    omega

/-- D is the full spine length, w is the minimum internal width, and
S is a margin per halving step. It suffices to test just one exponent. -/
structure Wide (D w S : Nat) : Prop where
  long : 6 ≤ D
  space : S ≤ w
  fit : 2^(D-1) ≤ (D-5)*(w-S)

theorem Wide.fit_step {D w S : Nat} (a : Wide D w S) {d p : Nat}
    (hd : 0 < d) (hp : p ≤ 4) (h : d+p < D) : 2^(d+p) + S ≤ d*w := by
  have hl := a.long
  have hle : 2^(d+p) ≤ d*(w-S) := by
    by_cases hi : d ≤ D-5
    · exact pow_back hd hi (Nat.le_trans
        (Nat.pow_le_pow_right (by decide) (show D-5+p ≤ D-1 by omega)) a.fit)
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show d+p ≤ D-1 by omega))
        (Nat.le_trans a.fit (Nat.mul_le_mul_right _ (by omega)))
  have he := Nat.mul_le_mul_right S (show 1 ≤ d by omega)
  rw [Nat.one_mul] at he
  have hf : d*(w-S)+d*S = d*w := by rw [← Nat.mul_add,Nat.sub_add_cancel a.space]
  omega

variable {V : Type} [DecidableEq V] {G : Graph V}
  {w S D : Nat} {l : List V} {A : Board V} {O i W M P y d s e : Nat}

theorem Trace.loss (T : Trace G w l A O i W M P y d s e) (a : Wide D w S)
    (hd : 0 < d) {p : Nat} (hp : p ≤ 2) (hy : y < 2^p)
    (short : d+1+p < D) (len : i+1+p ≤ D) :
    M + 1 + S ≤ W := by
  have hm := arm_bound T.run hy
  have hs := T.saved
  rw [← Nat.pow_add] at hm
  by_cases h : e = 0
  · rw [ite_eq_left h, Nat.one_mul] at hm
    have hf := a.fit_step hd (show 1+p ≤ 4 by omega) (by omega)
    rw [← Nat.add_assoc] at hf
    omega
  · rw [ite_eq_right h,Nat.mul_comm,← Nat.pow_succ] at hm
    have hi := T.delay h
    have hf := a.fit_step hd (show 1+p+1 ≤ 4 by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at hf
    simp only [Nat.succ_eq_add_one] at hm
    omega

theorem Trace.short_bound (T : Trace G w l A O i W M P y d s e) (a : Wide D w S)
    {p : Nat} (hp : p ≤ 2) (hy : y < 2^p) (short : i+1+p < D) :
    M ≤ W+1+4*y := by
  by_cases hd : d = 0
  · rw [T.intact hd]
    exact T.loose hd
  have := T.steps
  have := T.loss a (by omega) hp hy (by omega) (by omega)
  omega

/-- A failed endpoint on an entire arm forces a large opposite pile.
r covers the residual off-arm mass and T counts the off-spine vertices.
The second budget makes the no-halving case impossible. -/
theorem endpoint_obstruction (arm : Arm G w l A O i W M P)
    (a : Wide D w S) (len : i+1 = D) {z : V} (hz : z ∈ l)
    {C : Board V} (useA : leBoard A C) (fail : ¬ Solves G C z)
    {r T : Nat} (n : W+2+T = 2^D) (mass : 2^D ≤ M+r)
    (res : r ≤ T) : 2^D < O + 2*r := by
  obtain ⟨y,d,s,e,t⟩ := legal_sweep arm
  have hy : y < 1 := by
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨B,hb,hz'⟩ := delivers_mono G useA (aim_deliver t.play hz)
    exact fail ⟨B,hb,Nat.le_trans h hz'⟩
  by_cases hd : d = 0
  · have := t.loose hd
    have := t.intact hd
    omega
  by_cases he : d = i
  · have h := t.tight he
    rw [len, show y = 0 by omega,Nat.zero_add,Nat.mul_one] at h
    omega
  have := t.steps
  have := t.loss a (by omega) (show 0 ≤ 2 by decide) hy (by omega) (by omega)
  omega

/-- Use a stock once for a prescribed number of units, possibly weakening. -/
theorem aim_lower {k : Nat} {z : V} (ha : Aim G A l y) (hz : z ∈ l)
    (hk : k ≤ y) : Delivers G A z k := by
  obtain ⟨B,hb,ht⟩ := aim_deliver ha hz
  exact ⟨B,hb,Nat.le_trans hk ht⟩

/-- Two arms stopping at a spine target layer. Each arm can be used
separately. No pair is available on the target layer in a failed play. -/
theorem spine_target (a : Wide D w S)
    {A' : Board V} {O' j W' M' P' : Nat}
    (left : Arm G w l A O i W M P) (right : Arm G w l A' O' j W' M' P')
    (len : i+j+2 = D) {z : V} (hz : z ∈ l)
    {C : Board V} (useA : leBoard A C) (useB : leBoard A' C)
    (f : Feed G l) (useF : leBoard f.stock C)
    (clique : ∀ u ∈ l, u ≠ z → G.adj u z)
    (mass : W+W'+l.length+2 ≤ M+M'+total l C+2*f.u+4*f.v) :
    Solves G C z := by
  apply Classical.byContradiction
  intro fail
  have hno : ∀ {X n}, leBoard X C → Aim G X l n → n < 1 := by
    intro X n hx ha
    exact Nat.lt_of_not_ge fun h => fail (delivers_mono G hx (aim_lower ha hz h))
  have hf := hno useF f.legal
  obtain ⟨y,d,s,e,t⟩ := legal_sweep left
  obtain ⟨y',d',s',e',t'⟩ := legal_sweep right
  have hm := t.short_bound a (show 0 ≤ 2 by decide) (hno useA t.play) (by omega)
  have hn := t'.short_bound a (show 0 ≤ 2 by decide) (hno useB t'.play) (by omega)
  have hz0 : C z = 0 := Nat.eq_zero_of_not_pos (fun h => fail ⟨C,.refl _,h⟩)
  have h1 : total l C + 1 ≤ l.length := by
    have h := total_le_total (xs:=l) (f:=fun v => C v + single z 1 v) (g:=fun _ => 1) (by
      intro u hu
      by_cases h : u = z
      · simp [h,hz0,single]
      simp only [single,h,ite_false,Nat.add_zero]
      apply Nat.le_of_not_gt
      intro h2
      have hr := reach_edge_push G (clique u hu h) 1
      have hle : leBoard (single u (2*1)) C := by
        intro v; by_cases hv : v = u <;> simp [single,hv] <;> omega
      obtain ⟨E,hr',he⟩ := reach_mono G hle hr
      exact fail ⟨E,hr',by simpa [single] using he z⟩)
    rw [total_add,total_const,Nat.mul_one] at h
    have hv := le_total_of_mem (f:=single z 1) hz
    simp [single] at hv
    omega
  have := hno useA t.play
  have := hno useB t'.play
  omega

/-- A word target requires k=1 or k=2 units from a common layer.
For k=1 one missing site pays the deficit. For k=2 five suffice.
Here both arms and the feed must fit together with the centre load. -/
theorem side_target (a : Wide D w S)
    {A' : Board V} {O' j W' M' P' : Nat}
    (left : Arm G w l A O i W M P) (right : Arm G w l A' O' j W' M' P')
    {k p : Nat} (cost : (k = 1 ∧ p = 1) ∨ (k = 2 ∧ p = 2))
    (hlen : i+1+p < D) (hrlen : j+1+p < D)
    (wide : 16 ≤ l.length) {z : V} (join : ∀ u ∈ l, G.adj u z)
    {C : Board V} (f : Feed G l)
    (budget : leBoard (addBoard (load C l) (addBoard (addBoard A A') f.stock)) C)
    (mass : W+W'+l.length+2+(4*(k-1)+1) ≤ M+M'+total l C+2*f.u+4*f.v) :
    Delivers G C z k := by
  obtain ⟨y,d,s,e,t⟩ := legal_sweep left
  obtain ⟨y',d',s',e',t'⟩ := legal_sweep right
  have hne : l ≠ [] := by intro h; simp [h] at wide
  have h := dispatch_layer C (t:=[z]) hne (by
    intro u hu v hv; simp at hv; rw [hv]; exact join u hu)
    (aim_add (aim_add t.play t'.play) f.legal)
  apply delivers_mono G budget
  apply aim_lower h (by simp)
  have hp : p ≤ 2 := by omega
  have hk : 2*k = 2^p := by rcases cost with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  unfold sends
  apply Nat.le_of_not_gt
  intro hf
  have hm := t.short_bound a hp (by rw [← hk]; omega) hlen
  have hn := t'.short_bound a hp (by rw [← hk]; omega) hrlen
  have := odds_le C l
  rw [count C l] at mass
  omega

end LayerMoves
