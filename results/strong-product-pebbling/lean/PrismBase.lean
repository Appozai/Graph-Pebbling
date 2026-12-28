import Growth3
import FarPaths
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

def Within (G : Graph V) (r : V) := ∀ x, ∃ k, k≤3 ∧ WalkLen G x r k
def Bypass (L : Levels G r) := ∀ x, L.d x=3 → ∀ y, G.adj x y →
  ∃ z, G.adj x z ∧ z≠y ∧ 2≤L.d z

omit [DecidableEq V] in
theorem build (r : V) (diam : Within G r) (conn : IsKConnected G 2) :
    ∃ L : Levels G r, Bypass L ∧ ∀ x y, G.adj x y → L.d x ≤ L.d y+1 := by
  have h : ∀ x, ∃ n, HasDist G x r n := by
    intro x
    obtain ⟨d,_,a⟩ := diam x
    obtain ⟨n,p,q⟩ := nat_least (WalkLen G x r) ⟨d,a⟩
    exact ⟨n,p,fun i k => Nat.le_of_not_gt (fun z => q _ z k)⟩
  let d := fun x => Classical.choose (h x)
  have ds : ∀ x, HasDist G x r (d x) := fun x => Classical.choose_spec (h x)
  have down : ∀ x, 1 ≤ d x → ∃ y, G.adj x y ∧ d x = d y + 1 := by
    intro x p
    have w := (ds x).1
    generalize e : d x = n at w p ⊢
    cases w with
    | refl => omega
    | @step _ y _ k a b =>
      have q := (ds y).2 _ b
      have l := (ds x).2 _ (.step a (ds y).1)
      exact ⟨y,a,by omega⟩
  have dr : d r=0 := Nat.eq_zero_of_le_zero ((ds r).2 _ (.refl _))
  refine ⟨⟨d,?_,fun x => (ds x).1,dr,down⟩,?_,fun x y a => (ds x).2 _ (.step a (ds y).1)⟩
  · intro x; obtain ⟨_,a,b⟩ := diam x
    exact Nat.le_trans ((ds x).2 _ b) a
  change ∀ x, d x=3 → ∀ y, G.adj x y → ∃ z, G.adj x z ∧ z≠y ∧ 2≤d z
  intro x l y e
  have a : x≠r := fun i => by subst x; omega
  have k (v) (f : G.adj x v) : 2≤d v := by
    have := (ds x).2 _ (.step f (ds v).1); omega
  have b : r≠y := fun i => by subst y; have := k _ e; omega
  have w := conn.2 [y] (by simp) x r (by simp [ne e]) (by simp [b])
  cases w with
  | refl => exact (a rfl).elim
  | @step _ z _ _ f u =>
    have t : z ∉ [y] := by cases u with | refl j => exact j | step j _ _ => exact j
    exact ⟨z,f,by simpa using t,k _ f⟩

def Under (L : Levels G r) (C : Board V) (cost : Nat) :=
  ∀ A, leBoard A C → price3 L A ≤ cost → ¬ Solves G A r

def Apart (L : Levels G r) (C : Board V) :=
  ∀ x y z, L.d x=3 → C x=7 → G.adj x z → L.d y=3 → C y=7 → G.adj y z → x=y

def Denied (L : Levels G r) (C : Board V) :=
  Under L C 11 ∨ (Under L C 10 ∧ Apart L C)

variable {L : Levels G r} {C : Board V} {x y z : V}

omit [DecidableEq V] in
theorem Denied.ten (h : Denied L C) : Under L C 10 := by
  rcases h with m|m
  · exact fun A s k => m A s (by omega)
  exact m.1

theorem Denied.cap (h : Denied L C) (x : V) : C x < 2^L.d x :=
  pilecap (L:=L) (C:=C) (fun A l p => h.ten A l (by omega)) x

theorem under_step {cost : Nat} {L : Levels G r} {C B : Board V} (h : Under L C cost)
    {x y : V} (e : G.adj x y) (lev : L.d x = L.d y + 1)
    (src : B x + 2 = C x) (dst : B y = C y + 1)
    (oth : ∀ z, z ≠ x → z ≠ y → B z = C z) : Under L B cost := by
  intro A sub p win
  by_cases a : A y ≤ C y
  · apply h A _ p win
    intro z; have := sub z
    by_cases zx : z = x
    · subst z; omega
    by_cases zy : z = y
    · subst z; omega
    rw [← oth z zx zy]; assumption
  have ne : x ≠ y := fun k => G.irrefl x (k ▸ e)
  let F := addBoard (decAt A y) (single x 2)
  have s : leBoard F C := by
    intro z; have := sub z
    by_cases zx : z = x
    · subst z; simp [F,addBoard,single,decAt,ne]; omega
    by_cases zy : z = y
    · subst z; simp [F,addBoard,single,decAt,Ne.symm ne]; omega
    simp [F,addBoard,single,decAt,zx,zy]; rw [← oth z zx zy]; assumption
  have b : cost3 L y = cost3 L x * 2 := by
    unfold cost3
    have := L.bound x
    rw [show 3-L.d y = 3-L.d x + 1 by omega,Nat.pow_succ]
  have t : price3 L F = price3 L A := by
    have aux (i : V) (m : Nat) :
        price3 L (addBoard (decAt A y) (single i m)) = price3 L (decAt A y) + cost3 L i * m := by
      unfold price3
      have q : (fun v => cost3 L v * addBoard (decAt A y) (single i m) v) =
          addBoard (fun v => cost3 L v * decAt A y v) (single i (cost3 L i * m)) := by
        funext v; by_cases j : v = i <;> simp [addBoard,single,j,Nat.mul_add]
      rw [q,mass_add,mass_single]
    have k := aux y 1
    rw [restore (show 1 ≤ A y by omega),Nat.mul_one,b] at k
    exact (aux x 2).trans k.symm
  have m := reach_add_left G (decAt A y) (reach_edge_push G e 1)
  rw [restore (show 1 ≤ A y by omega)] at m
  obtain ⟨E,j,k⟩ := win
  exact h F s (by omega) ⟨E,reach_trans m j,k⟩

theorem under_sweep {cost : Nat} {L : Levels G r} {C : Board V} (h : Under L C cost)
    {x y : V} (e : G.adj x y) (lev : L.d x = L.d y + 1) :
    Under L (sweep C x y) cost := by
  have ne : x ≠ y := fun k => G.irrefl x (k ▸ e)
  have aux (k : Nat) (hk : 2*k ≤ C x) : Under L (afterBatch C x y k) cost := by
    induction k with
    | zero =>
      have a : afterBatch C x y 0 = C := by
        funext v; by_cases i : v = x <;> by_cases j : v = y <;> simp [afterBatch,i,j] <;> exact fun eq => False.elim (ne eq.symm)
      rw [a]; assumption
    | succ k ih =>
      apply under_step (ih (by omega)) e lev
      · simp [afterBatch]; omega
      · simp [afterBatch,Ne.symm ne]; omega
      intro z u v; simp [afterBatch,u,v]
  have a : sweep C x y = afterBatch C x y (C x / 2) := by
    funext z; unfold sweep afterBatch; split <;> first | rfl | omega
  rw [a]; exact aux _ (by omega)

theorem denied_sweep {L : Levels G r} {C : Board V} (h : Denied L C)
    {x y : V} (e : G.adj x y) (lev : L.d x = L.d y + 1) :
    Denied L (sweep C x y) := by
  rcases h with b|⟨m,q⟩
  · exact Or.inl (under_sweep b e lev)
  refine Or.inr ⟨under_sweep m e lev,?_⟩
  have eq (v) (d : L.d v=3) (s : sweep C x y v=7) : C v=7 := by
    have n : v≠y := fun t => by subst v; have := L.bound x; omega
    by_cases a : v=x
    · subst v; simp [sweep] at s; omega
    simpa [sweep,a,n] using s
  exact fun i j z di a p dj b r => q i j z di (eq i di a) p dj (eq j dj b) r

theorem reverse_fire (h : Denied L C) (d : L.d x=3) (s : C x=7)
    (e : G.adj x y) (l : 2≤L.d y) : C y≤1 := by
  apply Nat.le_of_not_gt; intro k
  by_cases a : L.d y=2
  · have t := (denied_sweep h e (by omega)).cap y
    simp [sweep,Ne.symm (ne e),a,s] at t; omega
  have w : price3 L (addBoard (single x 7) (single y 2)) ≤10 := by
    have eq : (fun v => cost3 L v * addBoard (single x 7) (single y 2) v) =
        addBoard (single x (cost3 L x*7)) (single y (cost3 L y*2)) := by
      funext v
      by_cases j : v=x
      · subst v; simp [addBoard,single,ne e]
      by_cases i : v=y
      · subst v; simp [addBoard,single,j]
      simp [addBoard,single,i,j]
    unfold price3; rw [eq,mass_add,mass_single,mass_single]
    have t := L.bound y
    simp [cost3,d,show L.d y=3 by omega]
  have p := meet (show Delivers G (single x 7) x 7 from ⟨_,.refl _,by simp [single]⟩)
    (parcel (G.symm e) 1)
  obtain ⟨B,a,t⟩ := p
  obtain ⟨D,b,i⟩ := delivers_of_walkLen G (B:=B) (k:=1) (L.walks x) (by rw [d]; omega)
  apply h.ten _ _ w ⟨D,reach_trans a b,i⟩
  intro v
  by_cases a : v=x
  · subst v; simp [addBoard,single,ne e,s]
  by_cases b : v=y
  · subst v; simp [addBoard,single,a]; omega
  simp [addBoard,single,a,b]

theorem separate (h : Denied L C) (d : L.d x=3) (s : C x=7) (e : G.adj x y)
    (u : L.d z=3) (a : C z=7) (f : G.adj z y) : x=z := by
  rcases h with h|h
  case inr => exact h.2 x z y d s e u a f
  apply Classical.byContradiction; intro k
  have w : price3 L (addBoard (single x 7) (single z 4)) ≤11 := by
    have eq : (fun v => cost3 L v * addBoard (single x 7) (single z 4) v) =
        addBoard (single x (cost3 L x*7)) (single z (cost3 L z*4)) := by
      funext v
      by_cases j : v=x
      · subst v; simp [addBoard,single,k]
      by_cases i : v=z
      · subst v; simp [addBoard,single,j]
      simp [addBoard,single,i,j]
    unfold price3; rw [eq,mass_add,mass_single,mass_single]
    simp [cost3,d,u]
  have p := meet (show Delivers G (single x 7) x 7 from ⟨_,.refl _,by simp [single]⟩)
    (send (parcel f 2) (G.symm e) (k:=1) (by decide))
  obtain ⟨B,j,t⟩ := p
  obtain ⟨D,b,i⟩ := delivers_of_walkLen G (B:=B) (k:=1) (L.walks x) (by rw [d]; omega)
  apply h _ _ w ⟨D,reach_trans j b,i⟩
  intro v
  by_cases q : v=x
  · subst v; simp [addBoard,single,k,s]
  by_cases b : v=z
  · subst v; simp [addBoard,single,q,a]
  simp [addBoard,single,q,b]

end Prepub.Prism
