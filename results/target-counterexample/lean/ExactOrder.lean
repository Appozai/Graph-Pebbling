import Five

open GraphPebbling.Core

namespace Five
open V

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
    exact hnd.1 (hf b a hba ▸ hb)

private theorem nodup_flatMap {α β : Type} {f : α → List β} {l : List α}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.Mem.head rest),
      ih hnd.2 (fun b hb => hf b (List.Mem.tail a hb))
        (fun x hx y hy hne => hdisj x (List.Mem.tail a hx) y (List.Mem.tail a hy) hne), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
    exact hdisj a (List.Mem.head rest) b (List.Mem.tail a hb) (fun h => hnd.1 (h ▸ hb)) x hx hxb

private theorem raw_nodup : raw.Nodup := by
  unfold raw
  have h1 : ((List.finRange 5).flatMap (fun i => spur i :: hub i :: (List.finRange 60).map (line i))).Nodup := by
    apply nodup_flatMap (List.nodup_finRange 5)
    · intro i _
      have hm : ((List.finRange 60).map (line i)).Nodup :=
        nodup_map_inj (fun _ _ h => by cases h; rfl) (List.nodup_finRange 60)
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hm⟩
      · intro h
        rcases List.mem_cons.mp h with h | h
        · cases h
        · rcases List.mem_map.mp h with ⟨_, _, h⟩; cases h
      · intro h
        rcases List.mem_map.mp h with ⟨_, _, h⟩; cases h
    · intro i _ j _ hij x hxi hxj
      rcases List.mem_cons.mp hxi with rfl | hxi
      · rcases List.mem_cons.mp hxj with h | hxj
        · cases h; exact hij rfl
        · rcases List.mem_cons.mp hxj with h | hxj
          · cases h
          · rcases List.mem_map.mp hxj with ⟨_, _, h⟩; cases h
      · rcases List.mem_cons.mp hxi with rfl | hxi
        · rcases List.mem_cons.mp hxj with h | hxj
          · cases h
          · rcases List.mem_cons.mp hxj with h | hxj
            · cases h; exact hij rfl
            · rcases List.mem_map.mp hxj with ⟨_, _, h⟩; cases h
        · rcases List.mem_map.mp hxi with ⟨l1, _, rfl⟩
          rcases List.mem_cons.mp hxj with h | hxj
          · cases h
          · rcases List.mem_cons.mp hxj with h | hxj
            · cases h
            · rcases List.mem_map.mp hxj with ⟨l2, _, h⟩; cases h; exact hij rfl
  have h2 : ((List.finRange 14).flatMap (fun j => [gate j, mid j])).Nodup := by
    apply nodup_flatMap (List.nodup_finRange 14)
    · intro j _; simp
    · intro i _ j _ hij x hxi hxj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h | h <;> cases h
      · exact hij rfl
      · exact hij rfl
  have h3 : ([dest false, dest true] : List V).Nodup := by simp
  have h12 : (((List.finRange 5).flatMap (fun i => spur i :: hub i :: (List.finRange 60).map (line i))) ++
      ((List.finRange 14).flatMap (fun j => [gate j, mid j]))).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_flatMap.mp hx with ⟨i, _, hxi⟩
    rcases List.mem_flatMap.mp hy with ⟨j, _, hxj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
    rcases List.mem_cons.mp hxi with rfl | hxi
    · rcases hxj with h | h <;> cases h
    · rcases List.mem_cons.mp hxi with rfl | hxi
      · rcases hxj with h | h <;> cases h
      · rcases List.mem_map.mp hxi with ⟨_, _, rfl⟩
        rcases hxj with h | h <;> cases h
  rw [List.nodup_append]
  refine ⟨h12, h3, ?_⟩
  intro x hx y hy hxy
  subst hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_flatMap.mp hx with ⟨i, _, hxi⟩
    rcases List.mem_cons.mp hxi with rfl | hxi
    · rcases hy with h | h <;> cases h
    · rcases List.mem_cons.mp hxi with rfl | hxi
      · rcases hy with h | h <;> cases h
      · rcases List.mem_map.mp hxi with ⟨_, _, rfl⟩
        rcases hy with h | h <;> cases h
  · rcases List.mem_flatMap.mp hx with ⟨j, _, hxj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
    rcases hxj with rfl | rfl <;> rcases hy with h | h <;> cases h

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hc : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc a (List.Mem.head rest), ih (fun b hb => hc b (List.Mem.tail a hb)),
      Nat.add_mul, Nat.one_mul]
    omega

private theorem raw_length : raw.length = 340 := by
  unfold raw
  rw [List.length_append, List.length_append]
  have h1 : ((List.finRange 5).flatMap (fun i => spur i :: hub i :: (List.finRange 60).map (line i))).length = 5 * 62 := by
    rw [length_flatMap_const _ _ 62]
    · simp
    · intro i _; simp
  have h2 : ((List.finRange 14).flatMap (fun j => [gate j, mid j])).length = 14 * 2 := by
    rw [length_flatMap_const _ _ 2]
    · simp
    · intro j _; simp
  rw [h1, h2]; simp

/-- Exact vertex count of `Five.G`: the 340 constructed vertices are pairwise distinct. -/
theorem exact_order : G.order = 340 := by
  have hraw_mem : ∀ v : V, v ∈ raw := by
    intro v
    cases v with
    | line i l =>
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, List.mem_finRange _, rfl⟩))⟩
    | spur i =>
      apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by simp⟩
    | hub i =>
      apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by simp⟩
    | gate j =>
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩
    | mid j =>
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩
    | dest b => cases b <;> simp [raw]
  have hperm : G.verts.Perm raw :=
    (List.perm_ext_iff_of_nodup G.nodup raw_nodup).mpr (fun v => ⟨fun _ => hraw_mem v, fun _ => G.complete v⟩)
  unfold Graph.order
  rw [hperm.length_eq, raw_length]

#check @exact_order
#print axioms exact_order

end Five
