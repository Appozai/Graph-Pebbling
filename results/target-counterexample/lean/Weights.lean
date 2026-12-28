import Boards
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def cost (i : I) : Board V
  | line j l => (if i=j then 32 else 1) * 2^l.val
  | spur j => (if i=j then 16 else 2) * 2^24
  | hub j => (if i=j then 8 else 4) * 2^24
  | gate _ => K
  | mid _ | dest _ => 2*K
def val (c : I → Nat) : Board V
  | gate g => fee c g
  | mid g => 2*fee c g
  | dest _ => 2
  | _ => 0
def toll : Nat := 31*K
def Good (c : I → Nat) := ∀ i, c i = 1 ∨ c i = 2
theorem fee_cases (c : I → Nat) (g : J) : fee c g = 1 ∨ fee c g = 2 := by
  unfold fee; split <;> simp
theorem fee_bound {c : I → Nat} (h : Good c) {g : J} {j : I} (e : inc g j) :
    fee c g ≤ c j ∧ c j ≤ 2*fee c g := by
  have a := h j
  unfold fee; split
  · next p => have := p j e; omega
  · omega

def Safe (c : I → Nat) (x y : V) :=
  (∀ i, cost i y ≤ 2*cost i x) ∧ val c y ≤ 2*val c x
def Cross (x y : V) := ∃ (j : I) (g : J), inc g j ∧ x = line j 59 ∧ y = gate g

theorem classify (c : I → Nat) {x y : V} (e : Edge x y) :
    (Safe c x y ∧ Safe c y x) ∨ Cross x y := by
  cases e with
  | port j g p => exact .inr ⟨j,g,p,rfl,rfl⟩
  | along j a b e =>
    left
    have t (i : I) : cost i (line j b) = 2*cost i (line j a) := by
      simp only [cost,e,Nat.pow_succ]
      rw [←Nat.mul_assoc,Nat.mul_comm _ 2]
    exact ⟨⟨fun i => Nat.le_of_eq (t i),Nat.le_refl _⟩,
      ⟨fun i => by rw [t]; omega,Nat.le_refl _⟩⟩
  | entry j =>
    left; simp only [Safe,cost,val]
    constructor <;> constructor <;> first | decide | intro i; by_cases e : i=j <;> simp [e] <;> decide
  | center j =>
    left; simp only [Safe,cost,val]
    constructor <;> constructor <;> first | decide | intro i; by_cases e : i=j <;> simp [e] <;> decide
  | clique j k ne =>
    left; simp only [Safe,cost,val]
    constructor <;> constructor <;> first | decide | intro i; split <;> split <;> decide
  | links g h _ | across g h _ =>
    have a := fee_cases c g; have b := fee_cases c h
    left; simp only [Safe,cost,val]; constructor <;> constructor <;> first | omega | intro; decide
  | up g | last g =>
    have a := fee_cases c g
    left; simp only [Safe,cost,val]; constructor <;> constructor <;> first | omega | intro; decide

theorem crossing (i j : I) (g : J) :
    cost i (gate g) + (if i=j then toll else 0) ≤ 2*cost i (line j 59) ∧
    cost i (line j 59) ≤ 2*cost i (gate g) + (if i=j then toll else 0) := by
  by_cases e : i=j <;> simp only [cost,e,ite_true,ite_false] <;> decide

noncomputable def load (w C : Board V) := mass G (fun x => w x * C x)
theorem load_add (w C D : Board V) :
    load w (addBoard C D) = load w C + load w D := by
  simp only [load,mass,addBoard,Nat.mul_add,total_add]
theorem load_single (w : Board V) (x : V) (n : Nat) :
    load w (single x n) = w x * n := by
  unfold load
  have u : (fun i => w i * single x n i) = single x (w x * n) := by
    funext i; by_cases e : i=x <;> simp [single,e]
  rw [u,mass_single]
theorem load_mono (w : Board V) {C D : Board V} (e : leBoard C D) :
    load w C ≤ load w D := mass_mono G (fun i => Nat.mul_le_mul_left _ (e i))

theorem move {C D : Board V} (u v : V) (e : G.adj u v)
    (spend : D u + 2 = C u) (gain : D v = C v + 1)
    (stay : ∀ i, i ≠ u → i ≠ v → D i = C i) (w : Board V) :
    load w D + 2*w u = load w C + w v := by
  have ne : u ≠ v := by rintro rfl; exact G.irrefl _ e
  have a : addBoard D (single u 2) = addBoard C (single v 1) := by
    funext i
    by_cases b : i=u
    · subst i; simp [addBoard,single,ne,spend]
    by_cases d : i=v
    · subst i; simp [addBoard,single,Ne.symm ne,gain]
    simp [addBoard,single,b,d,stay i b d]
  have j := congrArg (load w) a
  rw [load_add,load_add,load_single,load_single,Nat.mul_one,Nat.mul_comm (w u)] at j
  exact j

def stock := pack fun i => single (line i 0) ((32*quota i+27)*2^55)
def demand := addBoard (single (dest false) 1) (single (dest true) 1)
theorem stock_mass : mass G stock = lower := by
  simp only [stock,pack,mass_add,mass_single]; decide
theorem stock_cost (i : I) :
    load (cost i) stock < 8*K + (quota i+1)*toll := by
  simp only [stock,pack,load_add,load_single]
  rcases five_cases i with rfl|rfl|rfl|rfl|rfl <;> decide
theorem stock_val (c : I → Nat) : load (val c) stock = 0 := by
  simp [stock,pack,load_add,load_single,val]
end Five
