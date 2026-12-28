import SwitchLoss
import K94Price
open GraphPebbling.Core Prepub.Weight
namespace Prepub.Weight
variable {V : Type} [DecidableEq V] {G : Graph V} {w : Board V} {a b x : V}

/-- A block of 2^d original pebbles can choose between two d-step destinations.
This includes a quartet replacing two ordinary pairs, with no traffic charged
to intermediate sites. -/
theorem fork_walk {d : Nat} (dist : a ≠ b) (lo : 1 < w a) (eq : w b = w a)
    (h : w x * 2^d = w a) (pos : 0 < d)
    (p : WalkLen G x a d) (q : WalkLen G x b d) :
    Usable G w ⟨a,b,single x (2^d)⟩ := by
  refine ⟨dist,lo,eq,?_,?_,?_,?_⟩
  · have k : (fun z => w z * single x (2^d) z) = single x (w a) := by
      funext z; by_cases i : z=x <;> simp [single,i,h]
    change mass G (fun z => w z * single x (2^d) z) = w a
    rw [k,mass_single]
  · intro v _
    cases d with
    | zero => omega
    | succ n =>
      change single x (2^(n+1)) v % 2 = 0
      unfold single; split <;> simp [Nat.pow_succ]
  · simpa using reach_walk_push G p 1
  · simpa using reach_walk_push G q 1

end Prepub.Weight

namespace Prepub.K94
set_option maxHeartbeats 1600000
variable {C w : Board Pt}
def gain (w : Board Pt) (fs : List (Fork Pt)) := total fs (fun f => w f.left)
def Valid (w C : Board Pt) (fs : List (Fork Pt)) :=
  Ordered graph w fs ∧ leBoard (funds fs) C

theorem gate_loss (s : Certified w) (h : ¬ Solves graph C 0)
    {fs : List (Fork Pt)} (p : Valid w C fs) : tally w C + gain w fs ≤ 196 := by
  have := forest_loss s.strategy h p.1 p.2
  rw [s.cost] at this
  exact this

theorem five_loss (h : ¬ Solves graph C 0)
    {a b c d e : List (Fork Pt)}
    (A : Valid w0 C a) (B : Valid w1 C b) (D : Valid w2 C c)
    (E : Valid w3 C d) (F : Valid w4 C e) :
    bill C + gain w0 a + gain w1 b + gain w2 c + gain w3 d + gain w4 e ≤ 980 := by
  have := gate_loss ok0 h A
  have := gate_loss ok1 h B
  have := gate_loss ok2 h D
  have := gate_loss ok3 h E
  have := gate_loss ok4 h F
  unfold bill; omega

def zPairs (C : Board Pt) (v : Pt) := if net v=7 then C v/2 else 0
def zEven (C : Board Pt) (v : Pt) := if net v=7 then 1-C v%2 else 0
def excess (C : Board Pt) (v : Pt) := (net v-8)*C v

theorem accounting (h : ¬ Solves graph C 0) :
    8*mass graph C + 4*mass graph (zEven C) + mass graph (excess C) =
    bill C + 60 + 2*mass graph (zPairs C) := by
  rw [bill_eq,← sixty]
  unfold mass
  simp only [← total_scale_left,← total_add]
  apply total_congr
  intro v _
  have eq : lossAt C v = if net v=7 then 3*(1-C v%2) else 0 := by
    by_cases q : net v=7
    · by_cases e : C v%2=0
      · rw [hole_at q e]; simp [q,e]
      have a : C v%2=1 := by omega
      simp [lossAt,holes,q,a]
    have z : w0 v ≠ 1 ∧ w1 v ≠ 1 ∧ w2 v ≠ 1 ∧ w3 v ≠ 1 ∧ w4 v ≠ 1 := by
      have aux : ∀ x, net x ≠ 7 → w0 x ≠ 1 ∧ w1 x ≠ 1 ∧ w2 x ≠ 1 ∧ w3 x ≠ 1 ∧ w4 x ≠ 1 := by decide
      exact aux v q
    simp [lossAt,holes,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,q]
  simp only [zEven,zPairs,excess,eq]
  rcases net_check v with i|i|i
  · rw [i,root_zero h]; simp; split <;> decide
  · have q : net v ≠ 7 := by omega
    have k := Nat.sub_add_cancel i
    have := congrArg (fun n => n*C v) k
    simp only [Nat.add_mul] at this
    simp only [q,↓reduceIte]; omega
  rw [i.1]; simp; omega

theorem central_realized (h : ¬ Solves graph C 0) (m : 126 ≤ mass graph C)
    {a b c d e : List (Fork Pt)}
    (A : Valid w0 C a) (B : Valid w1 C b) (D : Valid w2 C c)
    (E : Valid w3 C d) (F : Valid w4 C e) :
    mass graph (excess C) + 4*mass graph (zEven C) +
      gain w0 a + gain w1 b + gain w2 c + gain w3 d + gain w4 e ≤
        32 + 2*mass graph (zPairs C) := by
  have := accounting h
  have := five_loss h A B D E F
  omega
end Prepub.K94
