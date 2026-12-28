import PairSwitch
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

variable {a b : V}

theorem Zone.switch (p : Zone h C D c)
    (hx : 0 < pairs C x) (hz : 0 < pairs C z) (ha : 0 < pairs C a) (hb : 0 < pairs C b)
    (hy : 0 < D y) (hw : 0 < D w)
    (old : CoversDist G (scale 2 (tokens a b)) (single w 1))
    (new : Pays G (spare C) x z w) :
    CoversDist G (four (spare C) x z a b) (addBoard (single y 1) (single w 1)) := by
  by_cases t : Pays G (spare C) x z y
  · refine coversDist_mono G ?_ (coversDist_add G t old)
    intro i; simp only [four,addBoard,scale]; omega
  by_cases k : Together G y a b
  · refine coversDist_mono G ?_ (coversDist_add G (direct k) new)
    intro i; simp only [four,addBoard,scale]; omega
  have l : ¬ Together G y x z :=
    fun q => t (coversDist_mono G (fun _ => Nat.le_add_right ..) (direct q))
  have tr := p.three y hy
  have X := p.far hx hy
  have Z := p.far hz hy
  have A := p.far ha hy
  have B := p.far hb hy
  have swap (xb : Together G y x b) (za : Together G y z a) :
      CoversDist G (four (spare C) x z a b) (addBoard (single y 1) (single w 1)) := by
    refine coversDist_mono G ?_ (p.aligned hx hz hb hy hw t xb za)
    intro i; simp only [four,addBoard,tokens,scale]; omega
  by_cases xa : Together G y x a
  · by_cases zb : Together G y z b
    · exact p.aligned hx hz ha hy hw t xa zb
    exact swap (((tr x z b X Z B).resolve_left l).resolve_right zb)
      ((tr z a b Z A B).resolve_right (fun d => d.elim zb k))
  exact swap (((tr x a b X A B).resolve_left xa).resolve_right k)
    (((tr x z a X Z A).resolve_left l).resolve_left xa)

theorem unpack (amount : mass G A = 2) : ∃ x z, A = tokens x z := by
  obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=A) (by omega)
  obtain ⟨R,r,_,m⟩ := take_pile G (B:=A) (x:=x) (a:=1) hx
  obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=R) (by omega)
  obtain ⟨W,w,_,k⟩ := take_pile G (B:=R) (x:=z) (a:=1) hz
  refine ⟨z,x,?_⟩
  rw [r,w]; funext i
  have zero := total_eq_zero_iff.mp (show mass G W = 0 by omega) i (G.complete i)
  simp [tokens,addBoard,zero]

omit [DecidableEq V] in
theorem to_pos {L : Board V} (e : E = addBoard L A) (s : leBoard E D) (m : 0 < A x) :
    0 < D x := by
  have := s x; rw [e] at this; unfold addBoard at this; omega

theorem token_pos (s : leBoard (tokens x z) A) : 0 < A x ∧ 0 < A z := by
  have l := s x
  have r := s z
  simp [tokens,addBoard,single] at l r; omega

/-- Reserve two tokens. Any hit by them, even at an already paid request,
    converts the partial assignment into a complete one. -/
theorem Zone.reserve (p : Zone h C D c)
    (asub : leBoard A (pairs C)) (es : leBoard E D)
    (pos : 0 < mass G E) (amount : mass G A = 2*mass G E) :
    ∃ (x z y : V) (W L : Board V),
      A = addBoard W (tokens x z) ∧ E = addBoard L (single y 1) ∧
      CoversDist G (scale 2 W) L ∧
      (∀ w, 0 < E w → Pays G (spare C) x z w →
        CoversDist G (addBoard (scale 2 A) (spare C)) E) := by
  induction n : mass G E using Nat.strongRecOn generalizing A E with
  | ind n ih =>
    obtain ⟨w,hw⟩ := positive_site (G:=G) (B:=E) pos
    obtain ⟨K,e,s,b⟩ := take_pile G (B:=E) (x:=w) (a:=1) hw
    have dw := Nat.lt_of_lt_of_le hw (es w)
    by_cases zero : mass G K = 0
    · obtain ⟨x,z,r⟩ := unpack (G:=G) (A:=A) (by omega)
      have j : E = single w 1 := by
        rw [e]; funext i
        have k := total_eq_zero_iff.mp zero i (G.complete i)
        simp [addBoard,k]
      refine ⟨x,z,w,fun _ => 0,K,?_,e,noDemand _ _ zero,?_⟩
      · rw [r]; funext i; simp [addBoard]
      intro y m t
      rw [j] at m
      have : y=w := by
        by_cases q : y=w
        · exact q
        simp [single,q] at m
      subst y; rw [r,j]; exact t
    obtain ⟨U,sub,num,sol⟩ := three_select (p.three w dw) A (by omega)
    obtain ⟨a,b',rfl⟩ := unpack num
    have ab := token_pos (A:=pairs C) (x:=a) (z:=b')
      (fun i => Nat.le_trans (sub i) (asub i))
    have r := minus_mass G sub
    have g : leBoard (minus A (tokens a b')) (pairs C) :=
      fun i => Nat.le_trans (Nat.sub_le ..) (asub i)
    have k : leBoard K D := fun i => Nat.le_trans (s i) (es i)
    obtain ⟨x,z,y,W,L,q,d,j,m⟩ := ih (mass G K) (by omega)
      g k (by omega) (by omega) rfl
    have xz := token_pos (A:=pairs C) (x:=x) (z:=z) (by
      rw [q] at g; exact fun i => Nat.le_trans (Nat.le_add_left ..) (g i))
    have dy := to_pos d k (x:=y) (by simp [single])
    have old := delivers_iff_coversDist_single.mp sol
    have pa := subtract sub
    rw [q] at pa
    refine ⟨x,z,y,addBoard W (tokens a b'),addBoard L (single w 1),?_,?_,?_,?_⟩
    · rw [←pa]; funext i; simp only [addBoard]; omega
    · rw [e,d]; funext i; simp only [addBoard]; omega
    · rw [double_join]; exact coversDist_add G j old
    intro i hi pay
    by_cases eq : i=w
    · subst i
      have win := p.switch xz.1 xz.2 ab.1 ab.2 dy dw old pay
      rw [show E = addBoard L (addBoard (single y 1) (single w 1)) by
        rw [e,d]; funext i; simp [addBoard,Nat.add_assoc]]
      refine coversDist_mono G ?_ (coversDist_add G j win)
      rw [←pa]; intro v; simp only [addBoard,four,scale]; omega
    have a' : 0 < K i := by simpa [e,addBoard,single,eq] using hi
    have win := m i a' pay
    rw [e]; refine coversDist_mono G ?_ (coversDist_add G win old)
    intro v; have l := congrFun (subtract sub) v
    simp only [scale,addBoard] at l ⊢; omega

end Prepub.Payment
