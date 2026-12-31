import Shell
/- **The wall.** Every failing board shows a small vertex cut of the graph: a set `X` around the root whose rim is no larger than
the number of empty sites, that holds about half of the root's neighbours, and that has many pairs beyond it. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Prepub.Prism TenNext TenCross TenPeak Seven Spare Chain Sym Carry Orbit Law Grow Pile
namespace Wall
open Shell
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {D : Nat}

/-- Vertices outside `X` with a neighbour in `X`. -/
def Rim (G : Graph V) (X : V → Prop) (v : V) : Prop := ¬ X v ∧ ∃ u, X u ∧ G.adj v u
/-- Vertices beyond the rim. -/
def Far (G : Graph V) (X : V → Prop) (v : V) : Prop := ¬ X v ∧ ¬ Rim G X v

/-- Vertices joined to the root by a path of unblocked vertices. -/
inductive Rch (G : Graph V) (r : V) (Blk : V → Prop) : V → Prop
  | root : Rch G r Blk r
  | step {v u : V} : ¬ Blk v → G.adj v u → Rch G r Blk u → Rch G r Blk v

theorem mass_support (r : V) (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) :
    2 * G.order + 2 * (piK G c 1 - G.order) + 1 ≤ mass G B + supportSize G B := by
  have := Chain.order_le G c r; omega

theorem sites_total (P : V → Prop) [DecidablePred P] : sites G P = total G.verts fun v => if P v then 1 else 0 := by
  unfold sites; exact total_congr fun v _ => by congr

theorem zeros (B : Board V) : zeroCount G B = sites G fun v => B v = 0 := by
  rw [sites_total, Flow.count_eq (fun v => B v = 0)]; rfl

theorem low_gates (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    ∀ v, G.adj v r → B v ≤ 1 := by
  intro v a
  apply Nat.le_of_not_lt; intro two
  have p := Sparse.zero_pos c sc bad
  have := Cheap.dear c sc bad (W := single v 2) (fun x => by
    by_cases k : x = v
    · subst k; simp only [single, ite_true]; omega
    · simp [single, k]) (delivers_of_walkLen G (k := 1) (.step a (.refl r)) (by simp [single]))
  rw [mass_single] at this; omega

/-- **The wall of a failing board.** -/
theorem board (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    ∃ X : V → Prop, X r ∧
      sites G (Rim G X) ≤ 1 + sites G (fun v => X v ∧ G.adj v r ∧ B v = 0) + sites G (fun v => Rim G X v ∧ ¬ G.adj v r ∧ B v = 0) ∧
      sites G (Rim G X) + 2 * (piK G c 1 - G.order) + 1 ≤ 2 * total G.verts fun v => open Classical in if Far G X v then B v / 2 else 0 := by
  classical
  have low := low_gates c sc bad
  have r0 : B r = 0 := root_empty c sc bad
  obtain ⟨S, sep, small⟩ : ∃ S, Cut.Sep (arcs G r B) (Tok B) (End G r B) S ∧ S.length ≤ holes G r B + 1 := by
    apply Classical.byContradiction; intro no
    refine bad (flow (m := 2) low fun S sep => Nat.le_of_not_lt fun l => no ⟨S, sep, by omega⟩)
  obtain ⟨S', nd, mem⟩ := Cut.dedupe S
  have small' : S'.length ≤ holes G r B + 1 := Nat.le_trans (Cut.length_le nd fun v m => (mem v).mp m) small
  let Blk : V → Prop := fun v => (B v % 2 = 1 ∧ (Sum.inl v : Node V) ∈ S) ∨
    (B v = 0 ∧ v ≠ r ∧ (G.adj v r → ∀ j, j < 2 → (Sum.inr (v, j) : Node V) ∈ S)) ∨
    (2 ≤ B v ∧ B v % 2 = 0 ∧ ∀ s, s < B v / 2 → (Sum.inr (v, s) : Node V) ∈ S)
  let X := Rch G r Blk
  have rimblk : ∀ v, Rim G X v → Blk v := fun v ⟨n, u, xu, a⟩ => Classical.byContradiction fun k => n (.step k a xu)
  -- from a reached vertex the root's side can be entered without meeting `S`
  have entry : ∀ u, X u → u = r ∨ (B u % 2 = 1 ∧ ∃ t, End G r B t ∧ Cut.Walk (arcs G r B) (· ∈ S) (.inl u) t) ∨
      (G.adj u r ∧ B u = 0 ∧ ∃ j, j < 2 ∧ (Sum.inr (u, j) : Node V) ∉ S) := by
    intro u h
    induction h with
    | root => exact .inl rfl
    | @step v u nb a _ ih =>
      by_cases vr : v = r
      · exact .inl vr
      have nb1 : ¬ (B v % 2 = 1 ∧ (Sum.inl v : Node V) ∈ S) := fun k => nb (.inl k)
      by_cases z : B v = 0
      · have k : ¬ (G.adj v r → ∀ j, j < 2 → (Sum.inr (v, j) : Node V) ∈ S) := fun k => nb (.inr (.inl ⟨z, vr, k⟩))
        obtain ⟨g, k⟩ := Classical.not_imp.mp k
        obtain ⟨j, k⟩ := Classical.not_forall.mp k
        obtain ⟨j2, k⟩ := Classical.not_imp.mp k
        exact .inr (.inr ⟨g, z, j, j2, k⟩)
      by_cases odd : B v % 2 = 1
      · have nv : (Sum.inl v : Node V) ∉ S := fun k => nb1 ⟨odd, k⟩
        refine .inr (.inl ⟨odd, ?_⟩)
        by_cases g : G.adj v r
        · exact ⟨.inl v, ⟨g, odd⟩, .nil nv⟩
        rcases ih with e | ⟨ou, t, et, w⟩ | ⟨gu, zu, j, j2, nj⟩
        · exact (g (e ▸ a)).elim
        · exact ⟨t, et, .cons nv ((mem_arcs (.inl v) (.inl u)).mpr ⟨a, odd, g, ou⟩) w⟩
        · exact ⟨.inr (u, j), ⟨gu, zu, j2⟩, .cons nv ((mem_arcs (.inl v) (.inr (u, j))).mpr ⟨a, odd, g, gu, zu, j2⟩) (.nil nj)⟩
      · exfalso
        have k : ¬ ∀ s, s < B v / 2 → (Sum.inr (v, s) : Node V) ∈ S := fun k => nb (.inr (.inr ⟨by omega, by omega, k⟩))
        obtain ⟨s, k⟩ := Classical.not_forall.mp k
        obtain ⟨sl, k⟩ := Classical.not_imp.mp k
        have g : ¬ G.adj v r := fun g => by have := low v g; omega
        rcases ih with e | ⟨ou, t, et, w⟩ | ⟨gu, zu, j, j2, nj⟩
        · exact g (e ▸ a)
        · exact sep (.inr (v, s)) t sl et (.cons k ((mem_arcs (.inr (v, s)) (.inl u)).mpr ⟨sl, a, ou⟩) w)
        · exact sep (.inr (v, s)) (.inr (u, j)) sl ⟨gu, zu, j2⟩ (.cons k ((mem_arcs (.inr (v, s)) (.inr (u, j))).mpr ⟨sl, a, gu, zu, j2⟩) (.nil nj))
  -- every pair on `X` and its rim is cut
  have cut : ∀ v, X v ∨ Rim G X v → ∀ s, s < B v / 2 → (Sum.inr (v, s) : Node V) ∈ S' := by
    intro v h s sl
    refine (mem _).mpr (Classical.byContradiction fun k => ?_)
    have g : ¬ G.adj v r := fun g => by have := low v g; omega
    obtain ⟨u, xu, a⟩ : ∃ u, X u ∧ G.adj v u := by
      rcases h with h | h
      · cases h with
        | root => omega
        | step _ a xu => exact ⟨_, xu, a⟩
      · exact h.2
    rcases entry u xu with e | ⟨ou, t, et, w⟩ | ⟨gu, zu, j, j2, nj⟩
    · exact g (e ▸ a)
    · exact sep (.inr (v, s)) t sl et (.cons k ((mem_arcs (.inr (v, s)) (.inl u)).mpr ⟨sl, a, ou⟩) w)
    · exact sep (.inr (v, s)) (.inr (u, j)) sl ⟨gu, zu, j2⟩ (.cons k ((mem_arcs (.inr (v, s)) (.inr (u, j))).mpr ⟨sl, a, gu, zu, j2⟩) (.nil nj))
  let cnt : V → Nat := fun v => total S' fun e => if site e = v then 1 else 0
  have cntsum : total G.verts cnt = S'.length := by
    show (total G.verts fun v => total S' fun e => if site e = v then 1 else 0) = _
    rw [Sym.swap (fun (v : V) (e : Node V) => if site e = v then 1 else 0), total_congr (g := fun _ => 1) fun e m => ?_, total_const, Nat.mul_one]
    refine Eq.trans (total_congr fun x _ => ?_) (total_ite_eq G.nodup (G.complete (site e)) 1)
    by_cases k : x = site e
    · rw [ite_eq_left k, ite_eq_left k.symm]
    · rw [ite_eq_right k, ite_eq_right fun j => k j.symm]
  have atleast : ∀ (v : V) (l : List (Node V)), l.Nodup → (∀ e, e ∈ l → e ∈ S' ∧ site e = v) → l.length ≤ cnt v := by
    intro v l n h
    show _ ≤ total S' fun e => if site e = v then 1 else 0
    rw [Flow.count_eq (fun e => site e = v)]
    exact Cut.length_le n fun e m => List.mem_filter.mpr ⟨(h e m).1, by simpa using (h e m).2⟩
  have pairs : ∀ v, ((List.range (B v / 2)).map fun s => (Sum.inr (v, s) : Node V)).Nodup := fun v =>
    Flow.map_nodup (fun a b e => (Prod.mk.inj (Sum.inr.inj e)).2) List.nodup_range
  have k1 : ∀ v, X v ∨ Rim G X v → B v / 2 ≤ cnt v := fun v h => by
    have := atleast v _ (pairs v) fun e m => by
      obtain ⟨s, sm, e'⟩ := List.mem_map.mp m
      subst e'; exact ⟨cut v h s (List.mem_range.mp sm), rfl⟩
    simpa using this
  have k2 : ∀ v, Rim G X v → B v % 2 = 1 → B v / 2 + 1 ≤ cnt v := fun v h odd => by
    have iv : (Sum.inl v : Node V) ∈ S := by
      rcases rimblk v h with k | k | k
      · exact k.2
      · have := k.1; omega
      · have := k.2.1; omega
    have := atleast v (.inl v :: (List.range (B v / 2)).map fun s => (Sum.inr (v, s) : Node V))
      (List.nodup_cons.mpr ⟨(fun m => by obtain ⟨_, _, e⟩ := List.mem_map.mp m; exact nomatch e), pairs v⟩) fun e m => by
      rcases List.mem_cons.mp m with k | k
      · subst k; exact ⟨(mem _).mpr iv, rfl⟩
      · obtain ⟨s, sm, e'⟩ := List.mem_map.mp k
        subst e'; exact ⟨cut v (.inr h) s (List.mem_range.mp sm), rfl⟩
    simpa using this
  have xr : X r := .root
  have k3 : ∀ v, Rim G X v → G.adj v r → B v = 0 → 2 ≤ cnt v := fun v h g z => by
    have all : ∀ j, j < 2 → (Sum.inr (v, j) : Node V) ∈ S := by
      rcases rimblk v h with k | k | k
      · have := k.1; omega
      · exact k.2.2 g
      · have := k.1; omega
    exact atleast v [.inr (v, 0), .inr (v, 1)] (by simp) fun e m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with k | k <;> subst k
      · exact ⟨(mem _).mpr (all 0 (by omega)), rfl⟩
      · exact ⟨(mem _).mpr (all 1 (by omega)), rfl⟩
  refine ⟨X, xr, ?_, ?_⟩
  · have p : ∀ v, (if Rim G X v then 1 else 0) + (if G.adj v r ∧ B v = 0 then 1 else 0) ≤
        cnt v + (if X v ∧ G.adj v r ∧ B v = 0 then 1 else 0) + (if Rim G X v ∧ ¬ G.adj v r ∧ B v = 0 then 1 else 0) := by
      intro v
      by_cases h : Rim G X v
      · have nx := h.1
        rw [ite_eq_left h]
        by_cases z : B v = 0
        · by_cases g : G.adj v r
          · have := k3 v h g z; rw [ite_eq_left ⟨g, z⟩]; omega
          · rw [ite_eq_right fun k => g k.1, ite_eq_left (c := Rim G X v ∧ ¬ G.adj v r ∧ B v = 0) ⟨h, g, z⟩]; omega
        · rw [ite_eq_right (c := G.adj v r ∧ B v = 0) fun k => z k.2]
          by_cases odd : B v % 2 = 1
          · have := k2 v h odd; omega
          · have := k1 v (.inr h); omega
      · rw [ite_eq_right h]
        by_cases k : G.adj v r ∧ B v = 0
        · have x : X v := Classical.byContradiction fun n => h ⟨n, r, xr, k.1⟩
          rw [ite_eq_left k, ite_eq_left (c := X v ∧ G.adj v r ∧ B v = 0) ⟨x, k⟩]; omega
        · rw [ite_eq_right k]; exact Nat.zero_le _
    have q := total_le_total (xs := G.verts) fun v _ => p v
    simp only [total_add] at q
    rw [cntsum] at q
    have h0 : holes G r B = _ := sites_total fun v => G.adj v r ∧ B v = 0
    have h1 := sites_total (G := G) (Rim G X)
    have h2 := sites_total (G := G) fun v => X v ∧ G.adj v r ∧ B v = 0
    have h3 := sites_total (G := G) fun v => Rim G X v ∧ ¬ G.adj v r ∧ B v = 0
    omega
  · have ms := mass_support r c sc
    have p : ∀ v, (if Rim G X v then 1 else 0) + (B v + (if 0 < B v then 1 else 0)) + ((if G.adj v r ∧ B v = 0 then 1 else 0) + (if v = r then 1 else 0)) + ((if G.adj v r ∧ B v = 0 then 1 else 0) + (if v = r then 1 else 0)) ≤
        (if Far G X v then B v / 2 else 0) + (if Far G X v then B v / 2 else 0) + cnt v + cnt v + 2 := by
      intro v
      by_cases vr : v = r
      · subst vr
        rw [ite_eq_right fun h : Rim G X v => h.1 xr, ite_eq_right fun h : G.adj v v ∧ B v = 0 => G.irrefl v h.1, ite_eq_left (c := v = v) rfl, r0]
        simp
      rw [ite_eq_right vr]
      by_cases h : Rim G X v
      · rw [ite_eq_left h]
        by_cases z : B v = 0
        · by_cases g : G.adj v r
          · have := k3 v h g z; rw [ite_eq_left (c := G.adj v r ∧ B v = 0) ⟨g, z⟩, ite_eq_right (by omega)]; omega
          · rw [ite_eq_right (c := G.adj v r ∧ B v = 0) fun k => g k.1, ite_eq_right (c := 0 < B v) (by omega)]; omega
        · rw [ite_eq_right (c := G.adj v r ∧ B v = 0) fun k => z k.2, ite_eq_left (by omega)]
          by_cases odd : B v % 2 = 1
          · have := k2 v h odd; omega
          · have := k1 v (.inr h); omega
      · rw [ite_eq_right h]
        by_cases x : X v
        · have := k1 v (.inl x)
          by_cases z : B v = 0
          · rw [ite_eq_right (c := 0 < B v) (by omega)]; split <;> omega
          · rw [ite_eq_right (c := G.adj v r ∧ B v = 0) fun k => z k.2, ite_eq_left (by omega)]; omega
        · have g : ¬ G.adj v r := fun g => h ⟨x, r, xr, g⟩
          rw [ite_eq_right (c := G.adj v r ∧ B v = 0) fun k => g k.1, ite_eq_left (c := Far G X v) ⟨x, h⟩]
          split <;> omega
    have q := total_le_total (xs := G.verts) fun v _ => p v
    simp only [total_add, total_const, total_ite_eq G.nodup (G.complete r)] at q
    have h0 : holes G r B = _ := sites_total fun v => G.adj v r ∧ B v = 0
    have h1 := sites_total (G := G) (Rim G X)
    have h2 : supportSize G B = total G.verts fun v => if 0 < B v then 1 else 0 := support_count G B
    have h3 : G.order = G.verts.length := rfl
    have h4 : mass G B = total G.verts B := rfl
    rw [cntsum] at q
    have h5 : (total G.verts fun v => if Far G X v then B v / 2 else 0) = total G.verts fun v => open Classical in if Far G X v then B v / 2 else 0 :=
      total_congr fun v _ => by congr
    omega
end Wall
#print axioms Wall.board
