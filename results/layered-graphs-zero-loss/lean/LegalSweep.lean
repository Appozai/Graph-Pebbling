import LayerMoves
open GraphPebbling.Core ArmCount
namespace LayerMoves
variable {V : Type} [DecidableEq V] {G : Graph V}

/-- At most u ordinary and v expensive arrivals are charged to this step.
The board pays for the arrivals. The scalar account is allowed to overcharge,
for example when three tokens suffice for an arrival costed at four. -/
structure Feed (G : Graph V) (l : List V) where
  stock : Board V
  u : Nat
  v : Nat
  legal : Aim G stock l (u + v)

/-- A physical arm from one endpoint. Indices are the current destination,
the stock in use, the origin stock, the number of internal layers, the sum of
their widths, charged mass, and the sum of pairs and external arrivals.
Cheap arrivals start at distance two. Expensive arrivals start at three. -/
inductive Arm (G : Graph V) (w : Nat) :
    List V → Board V → Nat → Nat → Nat → Nat → Nat → Prop where
  | start (o : V) (m : Nat) (l : List V) (edge : ∀ z ∈ l, G.adj o z) :
      Arm G w l (single o m) m 0 0 m (m/2)
  | extend {l A O i W M P} (prev : Arm G w l A O i W M P)
      (B : Board V) (f : Feed G l) (t : List V) (hne : l ≠ [])
      (hw : w ≤ l.length) (join : ∀ x ∈ l, ∀ z ∈ t, G.adj x z)
      (cheap : i = 0 → f.u = 0) (dear : i ≤ 1 → f.v = 0) :
      Arm G w t (addBoard (load B l) (addBoard A f.stock)) O (i+1) (W+l.length)
        (M + total l B + 2*f.u + 4*f.v) (P + pairs B l + f.u + f.v)

omit [DecidableEq V] in
theorem odds_le (B : Board V) (l : List V) : odds B l ≤ l.length := by
  unfold odds
  induction l with
  | nil => simp
  | cons v vs ih => simp only [List.length_cons,total_cons]; omega

/-- One induction connects legal plays and accounting. At zero doublings
all the pairs and arrivals survive. At zero holds each unit outside the
origin was worth at least twice its charged cost in the endpoint budget. -/
structure Trace (G : Graph V) (w : Nat) (l : List V) (A : Board V)
    (O i W M P y d s e : Nat) : Prop where
  play : Aim G A l y
  run : Run M y d s e
  steps : d ≤ i
  saved : s + d*w ≤ W
  delay : e ≠ 0 → d+2 ≤ i
  intact : d = 0 → y = P
  loose : d = 0 → M ≤ W+1+4*P
  tight : d = i → 2*M+1 ≤ O+2^(i+1)*(y+1)

theorem tight_step {M O i y a b u v : Nat}
    (old : 2*M+1 ≤ O+2^(i+1)*(y+1))
    (h : a < y+u+v) (cheap : i = 0 → u = 0) (dear : i ≤ 1 → v = 0) :
    2*(M+(2*b+a)+2*u+4*v)+1 ≤ O+2^(i+1+1)*(sends a b (y+u+v)+1) := by
  have hp : 2 ≤ 2^(i+1) := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ i+1 by omega)
  have hb := Nat.mul_le_mul_right (2*b+a) hp
  have hu : 4*u ≤ 2^(i+1)*u := by
    by_cases hi : i = 0
    · simp [cheap hi]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ i+1 by omega))
  have hv : 8*v ≤ 2^(i+1)*v := by
    by_cases hi : i ≤ 1
    · simp [dear hi]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=2) (by decide) (show 3 ≤ i+1 by omega))
  have hh : (y+1)+(2*b+a)+u+v ≤ 2*(sends a b (y+u+v)+1) := by unfold sends; omega
  have hh' := Nat.mul_le_mul_left (2^(i+1)) hh
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ] at hh'
  simp only [Nat.succ_eq_add_one] at hh'
  omega

theorem legal_sweep {w : Nat} {l : List V} {A : Board V} {O i W M P : Nat}
    (arm : Arm G w l A O i W M P) :
    ∃ y d s e, Trace G w l A O i W M P y d s e := by
  induction arm with
  | start o m l edge =>
    exact ⟨m/2,0,0,0,aim_site o edge m,.start _,by omega,by simp,by simp,by simp,
      by simp; omega,by simp; omega⟩
  | @extend l A O i W M P prev B f t hne hw join cheap dear ih =>
    obtain ⟨y,d,s,e,T⟩ := ih
    let a := odds B l
    let b := pairs B l
    have ha : a ≤ l.length := odds_le B l
    have hm : total l B = 2*b+a := count B l
    have play := dispatch_layer B hne join (aim_add T.play f.legal)
    rw [← Nat.add_assoc] at play
    have hd := T.steps
    have hs := T.saved
    have he := T.delay
    let e' := e + if d = 0 then f.v else 0
    have late : e' ≠ 0 → d+2 ≤ i := by
      intro hn
      by_cases h : e = 0
      · unfold e' at hn
        by_cases h0 : d = 0
        · have hv : f.v ≠ 0 := by simp [h,h0] at hn; exact hn
          have hi : ¬ i ≤ 1 := fun h1 => hv (dear h1)
          omega
        · simp [h,h0] at hn
      exact he h
    rw [hm]
    change ∃ y' d' s' e'', Trace _ _ _ _ _ _ _ _ (P+b+f.u+f.v) y' d' s' e''
    rcases sends_cases a b (y+f.u+f.v) with ⟨h,hy⟩|⟨h,hy⟩
    · refine ⟨_,d,s+a,e',play,.keep T.run a b f.u f.v h,by omega,by omega,
        fun h' => by have := late h'; omega,?_,?_,by omega⟩
      · intro h0
        have := T.intact h0
        exact hy.trans (by omega)
      · intro h0
        have := T.loose h0
        omega
    · refine ⟨_,d+1,s,e',play,.double T.run a b f.u f.v h,by omega,?_,
        fun h' => by have := late h'; omega,by omega,by omega,?_⟩
      · rw [Nat.succ_mul]; omega
      · intro hi
        exact tight_step (T.tight (by omega)) h cheap dear

end LayerMoves
