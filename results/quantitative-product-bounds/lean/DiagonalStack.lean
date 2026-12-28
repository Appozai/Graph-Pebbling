import DiagonalBound
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

theorem many (g : Connected G) (b : Connected H) (h : Meet G r) (s : W)
    (ord : 2 ≤ H.order) (pos : 1 ≤ k) :
    piRooted (Strong G H) (sc g b) (r,s) k + G.order + H.order + 2 ≤
      G.order*H.order + piRooted G g r 1 + piRooted H b s k + 2*k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k; simp only [Nat.zero_add]; have := rooted g b h s;omega
    have old := ih (by omega)
    have gap := piRooted_add_two_gap H b ord s k (by omega)
    apply Nat.le_of_not_gt;intro bad
    obtain ⟨C,m,l⟩ := (piRooted_spec _ (sc g b) (r,s) (k+1)).2 (by omega)
    have hard : Hard G H r s C := by
      intro A a small win
      let B := fun v => C v - A v
      have e : addBoard B A = C := funext fun v => Nat.sub_add_cancel (a v)
      have t := mass_add (Strong G H) B A
      rw [e] at t
      exact l ((delivers_split _ _ _ k 1).mpr
        ⟨B,A,by rw [e];exact leBoard_refl _,(piRooted_spec _ (sc g b) (r,s) k).1 B (by omega),win⟩)
    obtain ⟨Y,u,q⟩ := compress g h hard l
    have := piRooted_gt_of_fail _ b s (k+1) u
    omega

theorem times (g : Connected G) (r : V) (a b : Nat) :
    piRooted G g r (a*b) ≤ a*piRooted G g r b := by
  induction a with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact piRooted_le_of_upper G g r 0 (fun B _ => ⟨B,.refl B,Nat.zero_le _⟩)
  | succ a ih =>
    have eq : single r (a*b+b) = addBoard (single r (a*b)) (single r b) := by
      funext v;unfold addBoard single;split <;> omega
    have u := piDist_add_le G g (single r (a*b)) (single r b)
    rw [←eq,piDist_single_eq_piRooted,piDist_single_eq_piRooted,piDist_single_eq_piRooted] at u
    rw [Nat.succ_mul,Nat.succ_mul];omega

theorem gap (g : Connected G) (ord : 2 ≤ G.order) (r : V) (a : Nat) :
    piRooted G g r 1 + 2*a ≤ piRooted G g r (a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have := piRooted_add_two_gap G g ord r (a+1) (by omega);omega

theorem ledger {a b n m p q t w : Nat} (ng : 2 ≤ n) (mh : 2 ≤ m) (p₁ : n ≤ p)
    (pg : p+2*a ≤ t) (qh : m+2*b ≤ q)
    (price : w+n+m+2 ≤ n*m+p+(a+1)*q+2*((a+1)*(b+1))) :
    w ≤ t*q := by
  have h1 := Nat.mul_le_mul_right (m-1) p₁
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at h1
  have h2 := Nat.mul_le_mul_left (p-1+a) qh
  rw [Nat.add_mul,Nat.add_mul,Nat.sub_mul,Nat.one_mul,Nat.sub_mul,Nat.one_mul,
      Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p 2 b,Nat.mul_left_comm a 2 b] at h2
  have h3 := Nat.mul_le_mul_right q pg
  rw [Nat.add_mul,Nat.mul_assoc] at h3
  have h4 := Nat.mul_le_mul_left a mh
  have h5 := Nat.mul_le_mul_right b (show 2 ≤ p by omega)
  have h6 := Nat.mul_le_mul_left n (show 1 ≤ m by omega)
  have h7 := Nat.mul_le_mul_left p (show 1 ≤ m by omega)
  have h8 := Nat.mul_le_mul_right m (show 1 ≤ p by omega)
  have h9 := Nat.mul_le_mul_right q (show 1 ≤ p by omega)
  rw [Nat.mul_one] at h6 h7
  rw [Nat.one_mul] at h8 h9
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul,Nat.mul_add a b 1,Nat.mul_one] at price
  omega

theorem stacked (g : Connected G) (b : Connected H) (h : Meet G r) (s : W)
    (ng : 2 ≤ G.order) (mh : 2 ≤ H.order) {u v : Nat} (a : 1 ≤ u) (c : 1 ≤ v) :
    piRooted (Strong G H) (sc g b) (r,s) (u*v) ≤ piRooted G g r u * piRooted H b s v := by
  cases u with
  | zero => omega
  | succ u =>
    cases v with
    | zero => omega
    | succ v =>
      have t := times b s (u+1) (v+1)
      have k := many g b h s mh (Nat.mul_le_mul a c)
      have m := piRooted_ge_n_add_2t_sub_2 H b mh s (v+1) c
      apply ledger (a:=u) (b:=v) ng mh (piRooted_ge_order G g r) (gap g ng r u) (by omega)
      omega

theorem global_stacked (g : Connected G) (b : Connected H) (h : ∀ r, Meet G r)
    (ng : 2 ≤ G.order) (mh : 2 ≤ H.order) {u v : Nat} (a : 1 ≤ u) (c : 1 ≤ v) :
    piK (Strong G H) (sc g b) (u*v) ≤ piK G g u * piK H b v := by
  apply piK_le_of_upper
  rintro ⟨r,s⟩ C n
  have k := stacked g b (h r) s ng mh a c
  have t := Nat.mul_le_mul (piRooted_le_piK G g r u) (piRooted_le_piK H b s v)
  exact (piRooted_spec _ (sc g b) (r,s) _).1 C (Nat.le_trans k (Nat.le_trans t n))

end Prepub.Diagonal
