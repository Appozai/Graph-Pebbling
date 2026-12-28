import Ports
open GraphPebbling.Core
namespace LayerMoves.Chain
variable {V : Type} [DecidableEq V] {G : Graph V} {D w : Nat}
  {H : Chain G D w} {ps : List (Port H)}

/-- The decomposition is checked on all test functions. In particular
the indicator of each vertex enforces disjointness including multiplicity. -/
structure Layout (H : Chain G D w) (ps : List (Port H)) : Prop where
  partition : ∀ C, mass G C = H.baseMass C + tailMass ps C
  order : G.order = 2^D

namespace Layout
variable (h : Layout H ps)
include h

omit [DecidableEq V] in
theorem size : H.W + 2 + tailSize ps = 2^D := by
  have e := h.partition (fun _ => 1)
  unfold baseMass base at e
  simp only [mass,total_const,Nat.mul_one,tailMass] at e
  rw [← h.order]
  unfold Graph.order W width tailSize
  omega

theorem stock (C : Board V) (x : V) :
    C x = H.baseBoard C x + tailMass ps (fun y => single y (C y) x) := by
  have e := h.partition (fun y => single y (C y) x)
  have hx : (fun y => single y (C y) x) = single x (C x) := by
    funext y; by_cases eq : x = y <;> simp [single,Ne.symm, *]
  rw [hx,mass_single] at e
  rw [← hx] at e
  unfold baseMass base at e
  simp only [baseBoard,load_eq]
  exact e

theorem inputs (C : Board V) :
    ∃ F : Inputs H, F.budget C ∧ mass G C ≤ F.upper C + tailLoss ps C := by
  obtain ⟨F,hs,hc⟩ := collect ps C
  refine ⟨F,?_,?_⟩
  · intro x
    unfold addBoard
    rw [hs]; exact Nat.le_of_eq (h.stock C x).symm
  · rw [h.partition]; unfold Inputs.upper; omega

theorem covers (x : V) (ho : x ≠ H.o) (hz : x ≠ H.z)
    (hn : ∀ i, i < D-1 → x ∉ H.row i) : ∃ p ∈ ps, x ∈ p.sites := by
  apply Classical.byContradiction
  intro none
  have h0 : ∀ l : List V, x ∉ l → total l (single x 1) = 0 := by
    intro l h'
    exact total_zero_of_all_zero fun y hy => by
      have : y ≠ x := by intro e; exact h' (e ▸ hy)
      simp [single,this]
  have e := h.partition (single x 1)
  have a : tailMass ps (single x 1) = 0 :=
    total_zero_of_all_zero fun p hp => h0 _ (fun hx => none ⟨p,hp,hx⟩)
  have b : sum (D-1) (H.base (single x 1)) = 0 :=
    total_zero_of_all_zero fun i hi => h0 _ (hn i (List.mem_range.mp hi))
  rw [mass_single,a,baseMass,b] at e
  simp [single,Ne.symm ho,Ne.symm hz] at e

omit h in
theorem slack (C : Board V) {p : Port H} (hp : p ∈ ps) :
    tailLoss ps C + p.sites.length ≤ tailSize ps + p.loss C := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    simp only [tailLoss,tailSize,total_cons] at *
    rcases List.mem_cons.mp hp with he|hm
    · subst q
      have he : total qs (fun u => u.loss C) ≤ total qs (fun u => u.sites.length) :=
        total_le_total fun u _ => (u.loss_le C).1
      omega
    · have := ih hm
      have := (q.loss_le C).1
      omega

theorem send (C : Board V) {p : Port H} (hp : p ∈ ps) {i k : Nat}
    (cost : k=1 ∨ k=2) (hi : k ≤ i) (hj : i+1+k < D)
    (gap : 2^D + (4*(k-1)+1) + p.loss C ≤ mass G C + p.sites.length)
    {z : V} (join : ∀ u ∈ H.row i, G.adj u z) : Delivers G C z k := by
  obtain ⟨F,hb,hm⟩ := h.inputs C
  have := h.size
  have := slack C hp
  exact F.side hb cost hi hj (by omega) join

omit h in
theorem send_pair {C : Board V} {x z : V} (edge : G.adj x z) (hx : 2 ≤ C x) :
    Solves G C z := by
  have le : leBoard (single x (2*1)) C := by
    intro y; by_cases e : y = x <;> simp [single,e] <;> omega
  obtain ⟨B,hr,hb⟩ := reach_mono G le (reach_edge_push G edge 1)
  exact ⟨B,hr,by simpa [single] using hb z⟩

theorem ports (C : Board V) (hm : 2^D ≤ mass G C)
    {p : Port H} (hp : p ∈ ps) {x : V} (hx : x ∈ p.sites) : Solves G C x := by
  apply Classical.byContradiction
  intro fail
  have h0 : C x = 0 := Nat.eq_zero_of_not_pos fun h1 => fail ⟨C,.refl _,h1⟩
  cases p with
  | one i lo hi z edge =>
    have : x = z := List.mem_singleton.mp hx
    subst x
    exact fail (h.send C hp (Or.inl rfl) lo (by omega)
      (by simp [Port.sites,Port.loss,h0]; omega) edge)
  | five i lo hi z l len edge link =>
    rcases List.mem_cons.mp hx with he | he
    · subst x
      have small (y) (hy : y ∈ l) : C y ≤ 1 :=
        Nat.le_of_not_gt (fun h2 => fail (send_pair (G.symm (link y hy)) h2))
      by_cases occ : ∃ y ∈ l, C y = 1
      · obtain ⟨y,hy,hy1⟩ := occ
        let B : Board V := fun u => C u - single y 1 u
        have eq : addBoard B (single y 1) = C := by
          funext u
          by_cases e : u = y <;> simp [addBoard,B,single,e,hy1]
        have mb := mass_add G B (single y 1)
        rw [eq,mass_single] at mb
        have a : odds B l + 1 ≤ 4 := by
          have e : total l (fun u => B u % 2 + single y 1 u) ≤ total l (fun _ => 1) := by
            apply total_le_total
            intro u _
            by_cases he : u = y <;> simp [B,single,he,hy1] <;> omega
          rw [total_add,total_const,len] at e
          have := le_total_of_mem (f:=single y 1) hy
          simp [single] at this
          unfold odds; omega
        have b : B z = 0 := by simp [B,h0]
        have sent : Delivers G B y 1 := h.send B hp (Or.inl rfl) (by omega) (by omega)
          (by simp only [Port.loss,Port.sites,List.length_cons,len,total_cons,count B l,b]; omega)
          (fun u hu => edge u hu y hy)
        obtain ⟨A,hr,hA⟩ := sent
        have r := reach_add_right G (single y 1) hr
        rw [eq] at r
        obtain ⟨E,r',he⟩ := send_pair (C:=addBoard A (single y 1)) (G.symm (link y hy))
          (by simp [addBoard,single]; omega)
        exact fail ⟨E,reach_trans r r',he⟩
      · have none : total l C = 0 := total_zero_of_all_zero (fun y hy => by
          have := small y hy
          have : C y ≠ 1 := fun e => occ ⟨y,hy,e⟩
          omega)
        obtain ⟨y,hy⟩ : ∃ y, y ∈ l := by
          cases l with
          | nil => simp at len
          | cons u us => exact ⟨u,by simp⟩
        obtain ⟨A,hr,hA⟩ := h.send C hp (k:=2) (.inr rfl) lo (by omega)
          (by simp only [Port.loss,Port.sites,List.length_cons,len,total_cons,none,h0]; omega)
          (fun u hu => edge u hu y hy)
        obtain ⟨E,r',he⟩ := send_pair (G.symm (link y hy)) hA
        exact fail ⟨E,reach_trans hr r',he⟩
    · have h1 : C z ≤ 1 := Nat.le_of_not_gt (fun h2 => fail (send_pair (link x he) h2))
      have a : odds C l + 1 ≤ 4 := by
        have e : total l (fun u => C u % 2 + single x 1 u) ≤ total l (fun _ => 1) := by
          apply total_le_total
          intro u _
          by_cases he : u = x <;> simp [single,he,h0] <;> omega
        rw [total_add,total_const,len] at e
        have := le_total_of_mem (f:=single x 1) he
        simp [single] at this
        unfold odds; omega
      exact fail (h.send C hp (k:=1) (.inl rfl) (by omega) (by omega)
        (by simp only [Port.loss,Port.sites,List.length_cons,len,total_cons,count C l]; omega)
        (fun u hu => edge u hu x he))

theorem upper
    (forward : ∀ C : Board V, 2^D < C H.o + 2*tailLoss ps C → Solves G C H.z)
    (back : ∀ C : Board V, 2^D < C H.z + 2*tailLoss ps C → Solves G C H.o) :
    HasUpperPrice G G.order := by
  rw [h.order]
  apply H.upper_price h.size
  · intro C hc
    obtain ⟨F,hb,hm⟩ := h.inputs C
    exact ⟨F,tailLoss ps C,hb,by omega,
      total_le_total fun p _ => (p.loss_le C).1,forward C,back C⟩
  · intro C hc z ho hz hn
    obtain ⟨p,hp,he⟩ := h.covers z ho hz hn
    exact h.ports C hc hp he

/- No side vertices. The two endpoint escape clauses disappear altogether. -/
omit h in
theorem chain_class_zero (plain : Layout H []) (hc : Connected G) :
    piK G hc 1 = G.order ∧ ∀ x, piRooted G hc x 1 = G.order := by
  have hu : HasUpperPrice G G.order := by
    intro x C hC
    obtain ⟨B,le,hm⟩ := trim_board G C G.order hC
    apply delivers_mono G le
    rw [plain.order] at hm
    obtain ⟨F,hb,up⟩ := plain.inputs B
    have s := plain.size
    change _ + 0 = _ at s
    change _ ≤ _ + 0 at up
    apply Classical.byContradiction
    intro fail
    by_cases ho : x = H.o
    · subst x
      have := F.end_left hb s (r:=0) (by omega) (by decide) fail
      have he : B H.z ≤ mass G B := le_total_of_mem (G.complete _)
      omega
    by_cases hz : x = H.z
    · subst x
      have := F.end_right hb s (r:=0) (by omega) (by decide) fail
      have he : B H.o ≤ mass G B := le_total_of_mem (G.complete _)
      omega
    obtain ⟨p,hp,_⟩ := plain.covers x ho hz
      (fun i hi hin => fail (F.internal hb (by omega) hi hin))
    contradiction
  have ha := piK_le_of_upper G hc 1 hu
  have hel (x : V) := GraphPebbling.PaperD.piRooted_ge_order G hc x
  exact ⟨Nat.le_antisymm ha (Nat.le_trans (hel H.o) (piRooted_le_piK _ _ _ _)),
    fun x => Nat.le_antisymm (Nat.le_trans (piRooted_le_piK G hc x 1) ha) (hel x)⟩

end Layout
end LayerMoves.Chain
