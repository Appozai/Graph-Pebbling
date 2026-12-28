import WideBlock
open GraphPebbling.Core GraphPebbling.PaperD Separator
namespace WideAll
set_option maxHeartbeats 1300000
variable {D : Nat} {spec : Profile D} {i j : I D} {x z r q : V spec} {C : Board (V spec)} {y : Nat}
abbrev Fail (C : Board (V spec)) (r : V spec) := ¬ Solves (G spec) C r

theorem empty (h : Fail C r) : C r = 0 :=
  Nat.eq_zero_of_not_pos fun p => h ⟨_,.refl _,p⟩

theorem spent (h : Fail C r) (p : 2 ≤ C x) (e : (G spec).adj x q) :
    ∃ A, Fail A r ∧ A q = C q + 1 ∧ ∀ w, w ≠ x → C w ≤ A w := by
  have ne : q ≠ x := fun a => (G spec).irrefl x (a ▸ e)
  let A := fun w => if w=x then C x-2 else if w=q then C q+1 else C w
  have st : Step (G spec) C A := ⟨x,q,e,p,by simp [A]; omega,by simp [A,ne],
    by intro w a b; simp [A,a,b]⟩
  refine ⟨A,remains h (reach_step st),by simp [A,ne],?_⟩
  intro w a; by_cases b : w=q
  · subst w; simp [A,ne]
  simp [A,a,b]

theorem gate_zero (h : Fail C r) (p : 2 ≤ C x)
    (e : (G spec).adj x q) (a : (G spec).adj q r) : C q = 0 := by
  obtain ⟨A,f,hq,_⟩ := spent h p e
  have := pair_forbidden f a
  omega

theorem cap (h : Fail C r) (e : (G spec).adj x q) (a : (G spec).adj q r) : C x ≤ 3 := by
  apply Nat.le_of_not_gt
  intro ge
  exact h (delivers_of_walkLen _ (.step e (.step a (.refl _))) (by omega))

theorem base_limit (h : Fail C r) (br : Base r) (all : ∀ x, Base x → C x ≤ 1) :
    low C ≤ 6*m D := by
  have hle : low (addBoard C (single r 1)) ≤ low (fun _ : V spec => 1) := by
    apply low_mono
    intro x hx
    by_cases a : x=r
    · subst x; simp [addBoard,single,empty h]
    simpa [addBoard,single,a] using all x hx
  rw [low_add,low_single br,size_low] at hle
  omega

/-- A common neighbour catches any two pairs. One pair needs two empty
sites besides the target to offset its possible third pebble. -/
theorem gate_limit (h : Fail C r) (br : Base r) (bq : Base q) (a : (G spec).adj q r)
    (meet : ∀ x, Base x → 2 ≤ C x → (G spec).adj x q)
    (extra : ∀ x, Base x → 2 ≤ C x → ∃ z, Base z ∧ z ≠ r ∧ z ≠ q ∧ C z = 0) :
    low C ≤ 6*m D := by
  by_cases hp : ∃ x, Base x ∧ 2 ≤ C x
  case neg => exact base_limit h br fun x hx => Nat.le_of_not_gt fun p => hp ⟨x,hx,p⟩
  obtain ⟨x,bx,p⟩ := hp
  obtain ⟨z,bz,zr,zq,hz⟩ := extra x bx p
  have e := meet x bx p
  have hq := gate_zero h p e a
  have hr := empty h
  have qr : q ≠ r := by intro g; subst r; exact (G spec).irrefl _ a
  have one (w : V spec) (hw : Base w) (ne : w ≠ x) : C w ≤ 1 := by
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨A,fa,aq,le⟩ := spent h p e
    have := gate_zero fa (Nat.le_trans big (le w ne)) (meet w hw big) a
    omega
  have hle : low (addBoard (addBoard (addBoard C (single r 1)) (single q 1)) (single z 1)) ≤
      low (addBoard (fun _ => 1) (single x 2)) := by
    apply low_mono
    intro w hw
    by_cases g : w=r
    · subst w; simp [addBoard,single,hr,Ne.symm qr,Ne.symm zr]
    by_cases k : w=q
    · subst w; simp [addBoard,single,hq,qr,Ne.symm zq]
    by_cases j : w=z
    · subst w; simp [addBoard,single,hz,zr,zq]
    by_cases l : w=x
    · subst w; simpa [addBoard,single,g,k,j] using cap h e a
    simpa [addBoard,single,g,k,j,l] using one w hw l
  rw [low_add,low_add,low_add,low_add,low_single br,low_single bq,low_single bz,low_single bx,
    size_low] at hle
  omega

theorem mid_price (hD : 4 ≤ D) (i : I D) : HasRootedUpper (G spec) (.mid i) 1 (G spec).order := by
  apply lift_price hD
  intro B y blocked
  have h := plain hD blocked
  have zero := empty (blocked i)
  simp [bonus,addBoard,single] at zero
  rw [zero.2,Nat.mul_zero,Nat.add_zero]
  obtain ⟨q,hq⟩ := group_some (spec:=spec) i
  have far (x) (hx : Base (spec:=spec) x) (p : 2 ≤ B x) :
      x = .vx ∨ ∃ j, j ≠ i ∧ x ∈ groups spec j := by
    rcases hx with rfl | ⟨j,rfl⟩ | ⟨j,hj⟩
    · exact .inl rfl
    · by_cases eq : j=i
      · subst j; omega
      have := pair_forbidden h (mid_adj (spec:=spec) eq); omega
    · by_cases eq : j=i
      · subst j; have := pair_forbidden h (match_adj hj); omega
      exact .inr ⟨_,eq,hj⟩
  apply gate_limit h (middle i) (bot hq) (match_adj hq)
  · intro x hx p
    rcases far x hx p with rfl | ⟨j,ne,hj⟩
    · exact vx_adj hq
    exact across ne hj hq
  intro x hx p
  rcases far x hx p with rfl | ⟨j,ne,hj⟩
  · obtain ⟨j,ne⟩ := other hD i
    obtain ⟨z,hz⟩ := group_some (spec:=spec) j
    by_cases a : B z = 0
    · exact ⟨z,bot hz,(kinds hz).1 _,fun e => by subst z; exact (G spec).irrefl _ (across ne hz hq),a⟩
    obtain ⟨A,f,v,l⟩ := spent h p (vx_adj hz)
    have t := gate_zero f (show 2 ≤ A z by omega) (match_adj hz) (mid_adj (spec:=spec) ne)
    have := l (.mid j) (by simp)
    exact ⟨_,middle j,by simp [ne],Ne.symm ((kinds hq).1 _),by omega⟩
  exact ⟨_,middle j,by simp [ne],Ne.symm ((kinds hq).1 _),gate_zero h p (match_adj hj) (mid_adj (spec:=spec) ne)⟩

theorem bot_gate (hD : 4 ≤ D) (hr : r ∈ groups spec i) (h : Fail C r) : low C ≤ 6*m D := by
  have far (x) (hx : Base (spec:=spec) x) (p : 2 ≤ C x) :
      x ∈ groups spec i ∨ ∃ j, j ≠ i ∧ x = .mid j := by
    rcases hx with rfl | ⟨j,rfl⟩ | ⟨j,hj⟩
    · have := pair_forbidden h (vx_adj hr); omega
    · by_cases eq : j=i
      · subst j; have := pair_forbidden h ((G spec).symm (match_adj hr)); omega
      exact .inr ⟨j,eq,rfl⟩
    · by_cases eq : j=i
      · subst j; exact .inl hj
      have := pair_forbidden h (across eq hj hr); omega
  apply gate_limit h (bot hr) (middle i) ((G spec).symm (match_adj hr))
  · intro x hx p
    rcases far x hx p with hi | ⟨j,ne,rfl⟩
    · exact match_adj hi
    exact mid_adj (spec:=spec) ne
  intro x hx p
  have mk (j : I D) (ne : j ≠ i) (edge : ∀ z ∈ groups spec j, (G spec).adj x z) :
      ∃ z, Base z ∧ z ≠ r ∧ z ≠ .mid i ∧ C z = 0 := by
    obtain ⟨z,hz⟩ := group_some (spec:=spec) j
    have a := across ne hz hr
    exact ⟨_,bot hz,fun eq => by subst z; exact (G spec).irrefl _ a,(kinds hz).1 _,
      gate_zero h p (edge z hz) a⟩
  rcases far x hx p with hi | ⟨j,ne,rfl⟩
  · obtain ⟨j,ne⟩ := other hD i
    exact mk j ne fun _ hz => across (Ne.symm ne) hi hz
  exact mk j ne fun _ hz => (G spec).symm (match_adj hz)
end WideAll
