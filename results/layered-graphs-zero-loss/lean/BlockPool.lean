import BlockBounds
import BlockRoute
open GraphPebbling.Core GraphPebbling.PaperD BlockCost
namespace Blocks
set_option maxHeartbeats 1200000
variable {D m l : Nat} {s : Fin (D-3) → Nat}
variable {α β : Type}

theorem take_nd {xs : List α} (n : xs.Nodup) (k : Nat) : (xs.take k).Nodup := by
  have a := List.nodup_append.mp (show (xs.take k ++ xs.drop k).Nodup by simpa using n)
  exact a.1

theorem map_nd {xs : List α} (n : xs.Nodup) {f : α → β}
    (inj : ∀ i j, f i = f j → i=j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.nodup_cons] at n
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih n.2⟩
    intro e
    obtain ⟨j,h,eq⟩ := List.mem_map.mp e
    exact n.1 (inj _ _ eq ▸ h)

theorem select {xs : List α} (nd : xs.Nodup) (f : α → Nat) (b : ∀ i, f i ≤ 1) :
    ∃ ys : List α, ys.Nodup ∧ ys.length = total xs f ∧ ∀ i ∈ ys, f i = 1 := by
  refine ⟨xs.filter (fun i => decide (f i=1)),?_,?_,fun i hi => by simpa using (List.mem_filter.mp hi).2⟩
  · induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.nodup_cons] at nd
      rw [List.filter_cons]
      split
      · exact List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_filter.mp h).1,ih nd.2⟩
      exact ih nd.2
  · clear nd
    induction xs with
    | nil => simp
    | cons i xs ih =>
      by_cases h : f i=1
      · simp [h,ih,Nat.add_comm]
      have z : f i=0 := by have := b i; omega
      simp [z,ih]

theorem length_le (xs : List (Fin m)) (nd : xs.Nodup) (f : Fin m → Nat) (g : ∀ i ∈ xs, f i=1) :
    xs.length ≤ total (ids m) f := by
  have t : total (ids m) (fun i => xs.count i) = xs.length := by
    clear nd g
    induction xs with
    | nil => simp [total_const]
    | cons a xs ih =>
      have e : (fun i => (a::xs).count i) = fun i => xs.count i + if i=a then 1 else 0 := by
        funext i; by_cases h : a=i
        · subst a; simp
        rw [List.count_cons_of_ne h]; simp [Ne.symm h]
      rw [e,total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange _),ih,List.length_cons]
  rw [←t]; apply total_le_total
  intro i _
  by_cases h : i ∈ xs
  · rw [g i h]; exact distinct_counts xs nd i
  rw [List.count_eq_zero.mpr h]; exact Nat.zero_le _

def color : V s m l → Option (Fin m)
  | .bot3 i _ => some i
  | _ => none

def tokens (B : Board (V s m l)) (x : V s m l) :=
  match x with
  | .bot3 _ _ | .bot1 _ | .vx => B x/2
  | _ => 0

def pool (B : Board (V s m l)) :=
  (G s m l).verts.flatMap (fun x => List.replicate (tokens B x) x)

theorem tokens_le (B : Board (V s m l)) (x : V s m l) : tokens B x ≤ B x/2 := by
  cases x <;> simp [tokens]

theorem count_pool (B : Board (V s m l)) (x : V s m l) : (pool B).count x = tokens B x := by
  have aux (ys : List (V s m l)) :
      (ys.flatMap (fun v => List.replicate (tokens B v) v)).count x =
        total ys (fun v => if v=x then tokens B x else 0) := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      rw [List.flatMap_cons,List.count_append,List.count_replicate,ih,total_cons]
      by_cases h : a=x <;> simp [h]
  exact (aux _).trans (total_ite_eq (G s m l).nodup ((G s m l).complete x) _)

theorem pool_size (B : Board (V s m l)) : (pool B).length = botPool B := by
  have aux (ys : List (V s m l)) :
      (ys.flatMap (fun v => List.replicate (tokens B v) v)).length = total ys (tokens B) := by
    induction ys <;> simp_all
  unfold pool
  rw [aux]
  change mass (G s m l) (tokens B) = _
  rw [raw]
  have e : upMass (tokens B) = fun _ => 0 := by
    funext i; apply total_zero_of_all_zero; intro j _; rfl
  have k : (fun i : Fin (m+l) => total (groupVerts i) (tokens B)) = grpPairs B := by
    funext i; apply total_congr; intro x hx
    unfold groupVerts at hx
    split at hx
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx; rfl
    obtain rfl := List.mem_singleton.mp hx; rfl
  rw [e,k]
  simp [tokens,botPool,ids,total_const,Nat.add_comm]

theorem count_triple (ys : List (V s m l)) (i : Fin m) :
    (ys.map color).count (some i) =
    ys.count (.bot3 i 0) + ys.count (.bot3 i 1) + ys.count (.bot3 i 2) := by
  induction ys with
  | nil => simp
  | cons v ys ih =>
    rw [List.map_cons,List.count_cons,ih,List.count_cons,List.count_cons,List.count_cons]
    cases v with
    | bot3 j t =>
      by_cases h : j=i
      · subst j
        have : t=0 ∨ t=1 ∨ t=2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [beq_iff_eq,color] <;> omega
      simp [beq_iff_eq,color,h]
    | _ => simp [beq_iff_eq,color]

theorem external (B : Board (V s m l)) {x : V s m l} (hx : x ∈ pool B)
    (i : Fin m) (t : Fin 3) (ne : some i ≠ color x) : (G s m l).adj x (.bot3 i t) := by
  have h := List.count_pos_iff.mpr hx
  rw [count_pool] at h
  cases x <;> simp [G,LambdaTTF,lambdaAdjBool,tokens,color] at h ne ⊢
  exact Ne.symm ne
end Blocks
