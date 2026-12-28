import Play
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub
set_option maxHeartbeats 900000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

structure Levels (G : Graph V) (r : V) where
  d : V → Nat
  bound : ∀ x, d x ≤ 3
  walks : ∀ x, WalkLen G x r (d x)
  zero : d r = 0
  down : ∀ x, 1 ≤ d x → ∃ y, G.adj x y ∧ d x = d y + 1

omit [DecidableEq V] in
theorem levels_exist (r : V) (diam : HasDiam G 3) : Nonempty (Levels G r) := by
  have h : ∀ x, ∃ n, HasDist G x r n := by
    intro x
    obtain ⟨d,_,a⟩ := diam.1 x r
    obtain ⟨n,p,q⟩ := nat_least (WalkLen G x r) ⟨d,a⟩
    exact ⟨n,p,fun i k => Nat.le_of_not_gt (fun z => q _ z k)⟩
  let d := fun x => Classical.choose (h x)
  have ds : ∀ x, HasDist G x r (d x) := fun x => Classical.choose_spec (h x)
  refine ⟨d,?_,fun x => (ds x).1,Nat.eq_zero_of_le_zero ((ds r).2 _ (.refl _)),?_⟩
  · intro x; obtain ⟨_,a,b⟩ := diam.1 x r
    exact Nat.le_trans ((ds x).2 _ b) a
  intro x p
  have w := (ds x).1
  generalize e : d x = n at w p ⊢
  cases w with
  | refl => omega
  | @step _ y _ k a b =>
    have q := (ds y).2 _ b
    have l := (ds x).2 _ (.step a (ds y).1)
    exact ⟨y,a,by omega⟩

def cost3 (L : Levels G r) (x : V) := 2 ^ (3 - L.d x)
def price3 (L : Levels G r) (C : Board V) := mass G (fun v => cost3 L v * C v)
def Blocked (L : Levels G r) (C : Board V) :=
  ∀ A, leBoard A C → price3 L A ≤ 8 → ¬ Solves G A r

theorem pilecap {L : Levels G r} {C : Board V} (h : Blocked L C) (x : V) :
    C x < 2 ^ L.d x := by
  apply Nat.lt_of_not_ge
  intro k
  have p : price3 L (single x (2 ^ L.d x)) = 8 := by
    have m : cost3 L x * 2 ^ L.d x = 8 := by
      unfold cost3; rw [← Nat.pow_add,Nat.sub_add_cancel (L.bound x)]
    have b : (fun z => cost3 L z * single x (2 ^ L.d x) z) = single x 8 := by
      funext z; by_cases e : z = x <;> simp [single,e,m]
    unfold price3; rw [b,mass_single]
  apply h (single x (2 ^ L.d x)) _ (by omega)
  · exact delivers_of_walkLen G (L.walks x) (by simp [single])
  intro z
  by_cases a : z = x <;> simp [single,a,k]

theorem blocked_step {L : Levels G r} {C B : Board V} (h : Blocked L C)
    {x y : V} (e : G.adj x y) (lev : L.d x = L.d y + 1)
    (src : B x + 2 = C x) (dst : B y = C y + 1)
    (oth : ∀ z, z ≠ x → z ≠ y → B z = C z) : Blocked L B := by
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

theorem blocked_sweep {L : Levels G r} {C : Board V} (h : Blocked L C)
    {x y : V} (e : G.adj x y) (lev : L.d x = L.d y + 1) :
    Blocked L (sweep C x y) := by
  have ne : x ≠ y := fun k => G.irrefl x (k ▸ e)
  have aux (k : Nat) (hk : 2*k ≤ C x) : Blocked L (afterBatch C x y k) := by
    induction k with
    | zero =>
      have a : afterBatch C x y 0 = C := by
        funext v; by_cases i : v = x <;> by_cases j : v = y <;> simp [afterBatch,i,j] <;> exact fun eq => False.elim (ne eq.symm)
      rw [a]; assumption
    | succ k ih =>
      apply blocked_step (ih (by omega)) e lev
      · simp [afterBatch]; omega
      · simp [afterBatch,Ne.symm ne]; omega
      intro z u v; simp [afterBatch,u,v]
  have a : sweep C x y = afterBatch C x y (C x / 2) := by
    funext z; unfold sweep afterBatch; split <;> first | rfl | omega
  rw [a]; exact aux _ (by omega)

def charge (i : Nat) := if i = 3 then 9 else if i = 2 then 14 else 21

/-- Remove a deepest active site. Its entire excess fits in the increase at its parent. -/
theorem packing (L : Levels G r) (xs : List V) (nd : xs.Nodup)
    (closed : ∀ x ∈ xs, ∀ y, 1 ≤ L.d y → L.d y < L.d x → y ∈ xs)
    (C : Board V) (h : Blocked L C) :
    total xs (fun v => charge (L.d v)*C v) ≤ 21 * xs.length := by
  induction n : xs.length using Nat.strongRecOn generalizing xs C with
  | ind n ih =>
    by_cases a : ∀ x ∈ xs, L.d x ≤ 1
    · have u : ∀ x ∈ xs, charge (L.d x)*C x ≤ 21 := by
        intro x m
        have := pilecap h x
        have q : L.d x = 0 ∨ L.d x = 1 := by have := a x m; omega
        rcases q with q|q <;> rw [q] at this ⊢ <;> simp [charge] at * <;> omega
      rw [← n,Nat.mul_comm,← total_const]
      exact total_le_total u
    have deep : ∃ x ∈ xs, 2 ≤ L.d x ∧ ∀ v ∈ xs, L.d v ≤ L.d x := by
      by_cases e : ∃ x ∈ xs, L.d x = 3
      · obtain ⟨x,m,k⟩ := e
        exact ⟨x,m,by omega,fun v _ => by rw [k]; exact L.bound v⟩
      have ex : ∃ x ∈ xs, 2 ≤ L.d x := by
        apply Classical.byContradiction; intro z; apply a; intro x m
        exact Nat.le_of_not_gt (fun p => z ⟨x,m,p⟩)
      obtain ⟨x,m,k⟩ := ex
      exact ⟨x,m,k,fun v b => by
        have q : L.d v ≠ 3 := fun t => e ⟨v,b,t⟩
        have := L.bound v; omega⟩
    obtain ⟨x,m,p,large⟩ := deep
    obtain ⟨y,e,l⟩ := L.down x (by omega)
    have ne : y ≠ x := fun t => G.irrefl x (t ▸ e)
    let ys := xs.erase x
    have mem (v : V) : v ∈ ys ↔ v ≠ x ∧ v ∈ xs := List.Nodup.mem_erase_iff nd
    have mn : y ∈ ys := (mem _).mpr ⟨ne,closed x m y (by omega) (by omega)⟩
    have len : ys.length+1 = xs.length := by
      unfold ys; rw [List.length_erase_of_mem m]; have := List.length_pos_of_mem m; omega
    have ny : ys.Nodup := nd.erase x
    have cl : ∀ u ∈ ys, ∀ v, 1 ≤ L.d v → L.d v < L.d u → v ∈ ys := by
      intro u b v z j; have k := ((mem _).mp b).2
      exact (mem _).mpr ⟨fun eq => by subst v; have := large _ k; omega,closed u k _ z j⟩
    have hi := ih _ (show ys.length < _ by omega) ys ny cl _ (blocked_sweep h e l) rfl
    let f := fun v => charge (L.d v) * C v
    have split_sum : total xs f = f x + total ys f := by
      apply total_nodup_perm_eq xs (x::ys) nd
      · exact List.nodup_cons.mpr ⟨fun q => ((mem _).mp q).1 rfl,ny⟩
      intro v; rw [List.mem_cons,mem]; by_cases hv : v = x <;> simp [hv,m]
    have add : total ys (fun v => charge (L.d v) * sweep C x y v) =
        total ys f + charge (L.d y) * (C x / 2) := by
      rw [← total_ite_eq ny mn (charge (L.d y) * (C x / 2)),← total_add]
      apply total_congr
      intro z q
      have i := ((mem _).mp q).1
      by_cases j : z = y
      · subst z; simp [sweep,ne,f,Nat.mul_add]
      simp [sweep,i,j,f]
    have u : f x ≤ 21 + charge (L.d y)*(C x/2) := by
      have k := pilecap h x
      have d : L.d x = 2 ∨ L.d x = 3 := by have := L.bound x; omega
      unfold f; rcases d with d|d
      · rw [d] at k ⊢; rw [show L.d y = 1 by omega]; simp [charge] at k ⊢; omega
      · rw [d] at k ⊢; rw [show L.d y = 2 by omega]; simp [charge] at k ⊢; omega
    change total xs f ≤ _
    rw [split_sum]; rw [add] at hi; omega

theorem cheap3 (diam : HasDiam G 3) (r : V) (C : Board V)
    (h : 7 * (G.order-1) < 3 * mass G C) :
    ∃ A, leBoard A C ∧ mass G A ≤ 8 ∧ Solves G A r := by
  obtain ⟨L⟩ := levels_exist r diam
  apply Classical.byContradiction
  intro no
  have b : Blocked L C := by
    intro A sub p sol
    have m : mass G A ≤ price3 L A := by
      apply mass_mono; intro z
      have k : 1 ≤ cost3 L z := Nat.pow_pos (by decide)
      exact Nat.le_mul_of_pos_left _ k
    exact no ⟨A,sub,by omega,sol⟩
  let ys := G.verts.erase r
  have hr := pilecap b r
  rw [L.zero,Nat.pow_zero] at hr
  have nd : ys.Nodup := G.nodup.erase r
  have cl : ∀ x ∈ ys, ∀ y, 1 ≤ L.d y → L.d y < L.d x → y ∈ ys := by
    intro x _ y a _
    exact (List.Nodup.mem_erase_iff G.nodup).mpr ⟨fun eq => by subst y; rw [L.zero] at a; omega,G.complete _⟩
  have pack := packing L ys nd cl C b
  have s : mass G C = C r + total ys C := by
    apply total_nodup_perm_eq G.verts (r::ys) G.nodup
    · exact List.nodup_cons.mpr ⟨fun q => ((List.Nodup.mem_erase_iff G.nodup).mp q).1 rfl,nd⟩
    intro v
    rw [List.mem_cons,List.Nodup.mem_erase_iff G.nodup]
    by_cases a : v = r <;> simp [a,G.complete]
  have lo : 9 * total ys C ≤ total ys (fun v => charge (L.d v)*C v) := by
    rw [← total_scale_left]
    apply total_le_total; intro v _
    apply Nat.mul_le_mul_right; unfold charge; split <;> (try split) <;> decide
  have len : ys.length = G.order-1 := List.length_erase_of_mem (G.complete r)
  omega

theorem increment3 (conn : Connected G) (diam : HasDiam G 3) (t : Nat)
    (large : 7*(G.order-1) < 3*(piK G conn t + 8)) :
    piK G conn (t+1) ≤ piK G conn t + 8 := by
  apply piK_le_of_upper
  intro v C m
  obtain ⟨A,a,k,sol⟩ := cheap3 diam v C (by omega)
  let B := fun i => C i - A i
  have q : addBoard A B = C := by
    funext i; have := a i; simp only [B,addBoard]; omega
  have e := mass_add G A B
  rw [q] at e
  exact (delivers_split G C v t 1).mpr
    ⟨B,A,fun i => by have := a i; simp only [B,addBoard]; omega,
      (piK_spec G conn t).1 v B (by omega),sol⟩

#print axioms cheap3
#print axioms increment3
end Prepub
