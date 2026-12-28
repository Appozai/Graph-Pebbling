import ChainPrice
import PaperD_TwoPebbling
open GraphPebbling.Core ArmCount
namespace LayerMoves
variable {V : Type} [DecidableEq V] {G : Graph V} {D w : Nat}

theorem load_eq (C : Board V) (l : List V) (x : V) :
    load C l x = total l (fun y => single y (C y) x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [load,addBoard,ih]

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := total_add _ _ _

namespace Chain
variable {H : Chain G D w}

def augment (F : Inputs H) (i : Nat) (_hi : i < D-1) (b : Feed G (H.row i))
    (hu : 1 ≤ i ∧ i+3 ≤ D) (hv : b.v ≠ 0 → 2 ≤ i ∧ i+4 ≤ D) : Inputs H where
  feed j := if h : i = j then
    ⟨addBoard (F.feed j).stock b.stock,(F.feed j).u+b.u,(F.feed j).v+b.v,by
      subst j
      rw [show (F.feed i).u+b.u+((F.feed i).v+b.v) =
        (F.feed i).u+(F.feed i).v+(b.u+b.v) by omega]
      exact aim_add (F.feed i).legal b.legal⟩
    else F.feed j
  cheap j hj h := by
    split
    · omega
    exact F.cheap j hj h
  dear j hj h := by
    split
    · simp only
      have hv0 : b.v = 0 := by
        apply Classical.byContradiction
        intro hn
        have := hv hn
        omega
      rw [F.dear j hj h,hv0]
    exact F.dear j hj h

theorem sum_plus {i n : Nat} (hi : i < n) (f g : Nat → Nat) (m : Nat)
    (h : ∀ j, g j = f j + if j = i then m else 0) : sum n g = sum n f + m := by
  have he : g = fun j => f j + if j = i then m else 0 := funext h
  rw [he,sum_add]
  exact congrArg (sum n f + ·) (total_ite_eq List.nodup_range (List.mem_range.mpr hi) m)

theorem augmented (F : Inputs H) (i : Nat) (hi : i < D-1) (b : Feed G (H.row i))
    (hu : 1 ≤ i ∧ i+3 ≤ D) (hv : b.v ≠ 0 → 2 ≤ i ∧ i+4 ≤ D) :
    let Z := augment F i hi b hu hv
    Z.cost = F.cost + (2*b.u+4*b.v) ∧
    ∀ x, Z.stock x = F.stock x + b.stock x := by
  constructor
  · apply sum_plus hi
    intro j
    by_cases e : i = j
    · subst j; simp [augment,Inputs.charge]; omega
    simp [augment,Inputs.charge,e,Ne.symm e]
  · intro x
    apply sum_plus hi
    intro j
    by_cases e : i = j
    · subst j; simp [augment,addBoard]
    simp [augment,e,Ne.symm e]

/-- A single adjacent site or four adjacent sites with a common fifth
site two steps from the spine. Edges beyond these are unrestricted. -/
inductive Port (H : Chain G D w) where
  | one (i : Nat) (lo : 1 ≤ i) (hi : i+3 ≤ D)
      (z : V) (edge : ∀ x ∈ H.row i, G.adj x z)
  | five (i : Nat) (lo : 2 ≤ i) (hi : i+4 ≤ D)
      (z : V) (l : List V) (len : l.length = 4)
      (edge : ∀ x ∈ H.row i, ∀ y ∈ l, G.adj x y) (link : ∀ y ∈ l, G.adj z y)

namespace Port

def sites : Port H → List V
  | .one _ _ _ z _ => [z]
  | .five _ _ _ z l _ _ _ => z :: l

/-- The account reserves all local pairs. Charge four for each additional
pair made using arrivals from the central site. -/
def loss (C : Board V) : Port H → Nat
  | .one _ _ _ z _ => C z % 2
  | .five _ _ _ z l _ _ _ =>
    total (z::l) C - (2*pairs C l + 4*min (C z/2) ((C z/2+odds C l)/2))

theorem loss_le (p : Port H) (C : Board V) :
    p.loss C ≤ p.sites.length ∧ p.loss C ≤ total p.sites C := by
  cases p with
  | one => simp [loss,sites]; omega
  | five i lo hi z l len edge link =>
    have := odds_le C l
    simp only [loss,sites,total_cons,List.length_cons,count C l]
    omega

theorem add (C : Board V) (p : Port H) (F : Inputs H) :
    ∃ Z : Inputs H, (∀ x, Z.stock x = F.stock x + load C p.sites x) ∧
      F.cost + total p.sites C ≤ Z.cost + p.loss C := by
  cases p with
  | one i lo hi z edge =>
    let b : Feed G (H.row i) := ⟨single z (C z),C z/2,0,
      aim_site z (fun x hx => G.symm (edge x hx)) _⟩
    obtain ⟨hc,hs⟩ := augmented F i (by omega) b ⟨lo,hi⟩ (by simp [b])
    refine ⟨augment F i (by omega) b ⟨lo,hi⟩ (by simp [b]),?_,?_⟩
    · intro x; simpa [load,sites,addBoard,b] using hs x
    · rw [hc]; simp [sites,loss,b]; omega
  | five i lo hi z l len edge link =>
    have he := dispatch_layer C (t:=H.row i) (by intro e; simp [e] at len)
      (fun y hy x hx => G.symm (edge x hx y hy)) (aim_site z link (C z))
    let b : Feed G (H.row i) := ⟨addBoard (load C l) (single z (C z)),pairs C l,
      min (C z/2) ((C z/2+odds C l)/2),he⟩
    obtain ⟨hc,hs⟩ := augmented F i (by omega) b ⟨by omega,by omega⟩ (fun _ => ⟨lo,hi⟩)
    refine ⟨augment F i (by omega) b ⟨by omega,by omega⟩ (fun _ => ⟨lo,hi⟩),?_,?_⟩
    · intro x
      rw [hs]
      simp only [sites,load,b,addBoard]; omega
    · rw [hc]; simp only [sites,loss,b]; omega

end Port

def tailMass (ps : List (Port H)) (C : Board V) := total ps (fun p => total p.sites C)
def tailSize (ps : List (Port H)) := total ps (fun p => p.sites.length)
def tailLoss (ps : List (Port H)) (C : Board V) := total ps (fun p => p.loss C)

theorem collect (ps : List (Port H)) (C : Board V) :
    ∃ F : Inputs H, (∀ x, F.stock x = tailMass ps (fun y => single y (C y) x)) ∧
      tailMass ps C ≤ F.cost + tailLoss ps C := by
  induction ps with
  | nil =>
    refine ⟨H.empty,fun x => zero_sum (D-1),Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨F,hs,hc⟩ := ih
    obtain ⟨Z,hz,ht⟩ := p.add C F
    refine ⟨Z,?_,?_⟩
    · intro x; rw [hz,hs,load_eq]; simp [tailMass,Nat.add_comm]
    · simp only [tailMass,tailLoss,total_cons] at *; omega

end Chain
end LayerMoves
