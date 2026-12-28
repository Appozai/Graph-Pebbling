import PebblingCore
import ThreeCost
open GraphPebbling.Core
namespace TriGrowth
set_option maxHeartbeats 1800000
/- Vertex enumeration and stock mass adapted from Paper C. The private
neighbours w form a clique. The hub z only meets the u vertices. -/
inductive TkVert (k : Nat) where
  | a : TkVert k
  | z : TkVert k
  | g : Fin k → TkVert k
  | u : Fin k → TkVert k
  | w : Fin k → TkVert k
  | x : Fin k → TkVert k
deriving DecidableEq

def allTkVerts (k : Nat) : List (TkVert k) :=
  [.a, .z] ++
  (List.finRange k).map TkVert.g ++
  (List.finRange k).map TkVert.u ++
  (List.finRange k).map TkVert.w ++
  (List.finRange k).map TkVert.x

private theorem nodup_map_inj_c {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
    exact hnd.1 (hf b a hba ▸ hb)

theorem allTkVerts_nodup (k : Nat) : (allTkVerts k).Nodup := by
  unfold allTkVerts
  have h1 : ([TkVert.a, TkVert.z] : List (TkVert k)).Nodup := by simp
  have hg : ((List.finRange k).map TkVert.g).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hu : ((List.finRange k).map TkVert.u).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hw : ((List.finRange k).map TkVert.w).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hx : ((List.finRange k).map TkVert.x).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hd : ∀ (l₁ l₂ : List (TkVert k)), l₁.Nodup → l₂.Nodup →
      (∀ p ∈ l₁, ∀ q ∈ l₂, p ≠ q) → (l₁ ++ l₂).Nodup := fun l₁ l₂ h₁ h₂ hdisj =>
    List.nodup_append.mpr ⟨h₁, h₂, hdisj⟩
  refine hd _ _ (hd _ _ (hd _ _ (hd _ _ h1 hg ?_) hu ?_) hw ?_) hx ?_
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    simp only [List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h

theorem allTkVerts_complete (k : Nat) (v : TkVert k) : v ∈ allTkVerts k := by
  unfold allTkVerts
  cases v with
  | a => simp
  | z => simp
  | g i => simp [List.mem_finRange]
  | u i => simp [List.mem_finRange]
  | w i => simp [List.mem_finRange]
  | x i => simp [List.mem_finRange]

theorem allTkVerts_length (k : Nat) : (allTkVerts k).length = 4 * k + 2 := by
  unfold allTkVerts
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_cons, List.length_nil]
  omega

def tkAdj {k : Nat} : TkVert k → TkVert k → Prop
  | .a, .g _ | .g _, .a | .z, .u _ | .u _, .z => True
  | .g i, .g j | .w i, .w j => i ≠ j
  | .g i, .u j | .u i, .g j | .u i, .w j | .w i, .u j
  | .w i, .x j | .x i, .w j | .u i, .x j | .x i, .u j => i = j
  | _, _ => False

def TkGraph (k : Nat) : Graph (TkVert k) where
  verts := allTkVerts k
  nodup := allTkVerts_nodup k
  complete := allTkVerts_complete k
  adj := tkAdj
  irrefl := by
    intro v; cases v <;> simp [tkAdj]
  symm := by
    intro u v h
    cases u <;> cases v <;> simp [tkAdj] at h ⊢
    all_goals first | exact h.symm | exact fun heq => h heq.symm

theorem TkGraph_order (k : Nat) : (TkGraph k).order = 4 * k + 2 :=
  allTkVerts_length k

def tkLevel {k : Nat} : TkVert k → Nat
  | .a => 0
  | .g _ => 1
  | .u _ => 2
  | .w _ => 3
  | .x _ => 3
  | .z => 3

theorem tkAdj_level_step {k : Nat} {p q : TkVert k} (h : (TkGraph k).adj p q) :
    tkLevel p ≤ tkLevel q + 1 ∧ tkLevel q ≤ tkLevel p + 1 := by
  cases p <;> cases q <;> simp [TkGraph, tkAdj, tkLevel] at h ⊢

theorem tkWalk_level_diff {k : Nat} {p q : TkVert k} {d : Nat}
    (hw : WalkLen (TkGraph k) p q d) :
    tkLevel p ≤ tkLevel q + d ∧ tkLevel q ≤ tkLevel p + d := by
  induction hw with
  | refl _ => omega
  | step hadj _ ih =>
    have hs := tkAdj_level_step hadj
    omega

theorem walk {k : Nat} (hk : 1 ≤ k) (p q : TkVert k) :
    ∃ d, d ≤ 3 ∧ WalkLen (TkGraph k) p q d := by
  let f : Fin k := ⟨0,hk⟩
  cases p with
  | a =>
    cases q with
    | a =>
      exact ⟨0,by decide,(WalkLen.refl (G:=TkGraph k) .a)⟩
    | z =>
      exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=.a) (v:=(.g f)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.g f)) (v:=(.u f)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u f)) (v:=.z) True.intro (WalkLen.refl (G:=TkGraph k) .z))))⟩
    | g j =>
      exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=.a) (v:=(.g j)) True.intro (WalkLen.refl (G:=TkGraph k) (.g j)))⟩
    | u j =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=.a) (v:=(.g j)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.g j)) (v:=(.u j)) rfl (WalkLen.refl (G:=TkGraph k) (.u j))))⟩
    | w j =>
      exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=.a) (v:=(.g j)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.g j)) (v:=(.u j)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.w j)) rfl (WalkLen.refl (G:=TkGraph k) (.w j)))))⟩
    | x j =>
      exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=.a) (v:=(.g j)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.g j)) (v:=(.u j)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.x j)) rfl (WalkLen.refl (G:=TkGraph k) (.x j)))))⟩
  | z =>
    cases q with
    | a =>
      exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u f)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.u f)) (v:=(.g f)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.g f)) (v:=.a) True.intro (WalkLen.refl (G:=TkGraph k) .a))))⟩
    | z =>
      exact ⟨0,by decide,(WalkLen.refl (G:=TkGraph k) .z)⟩
    | g j =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u j)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.g j)) rfl (WalkLen.refl (G:=TkGraph k) (.g j))))⟩
    | u j =>
      exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u j)) True.intro (WalkLen.refl (G:=TkGraph k) (.u j)))⟩
    | w j =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u j)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.w j)) rfl (WalkLen.refl (G:=TkGraph k) (.w j))))⟩
    | x j =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u j)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.x j)) rfl (WalkLen.refl (G:=TkGraph k) (.x j))))⟩
  | g i =>
    cases q with
    | a =>
      exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=.a) True.intro (WalkLen.refl (G:=TkGraph k) .a))⟩
    | z =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=.z) True.intro (WalkLen.refl (G:=TkGraph k) .z)))⟩
    | g j =>
      by_cases ne : i = j
      · subst j; exact ⟨0,by decide,(WalkLen.refl (G:=TkGraph k) (.g i))⟩
      · exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.g j)) ne (WalkLen.refl (G:=TkGraph k) (.g j)))⟩
    | u j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.u i)) rfl (WalkLen.refl (G:=TkGraph k) (.u i)))⟩
      · exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.g j)) ne (WalkLen.step (G:=TkGraph k) (u:=(.g j)) (v:=(.u j)) rfl (WalkLen.refl (G:=TkGraph k) (.u j))))⟩
    | w j =>
      by_cases ne : i = j
      · subst j; exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.w i)) rfl (WalkLen.refl (G:=TkGraph k) (.w i))))⟩
      · exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.g j)) ne (WalkLen.step (G:=TkGraph k) (u:=(.g j)) (v:=(.u j)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.w j)) rfl (WalkLen.refl (G:=TkGraph k) (.w j)))))⟩
    | x j =>
      by_cases ne : i = j
      · subst j; exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.x i)) rfl (WalkLen.refl (G:=TkGraph k) (.x i))))⟩
      · exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.g j)) ne (WalkLen.step (G:=TkGraph k) (u:=(.g j)) (v:=(.u j)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.x j)) rfl (WalkLen.refl (G:=TkGraph k) (.x j)))))⟩
  | u i =>
    cases q with
    | a =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=.a) True.intro (WalkLen.refl (G:=TkGraph k) .a)))⟩
    | z =>
      exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=.z) True.intro (WalkLen.refl (G:=TkGraph k) .z))⟩
    | g j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.refl (G:=TkGraph k) (.g i)))⟩
      · exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.g j)) ne (WalkLen.refl (G:=TkGraph k) (.g j))))⟩
    | u j =>
      by_cases ne : i = j
      · subst j; exact ⟨0,by decide,(WalkLen.refl (G:=TkGraph k) (.u i))⟩
      · exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=.z) True.intro (WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u j)) True.intro (WalkLen.refl (G:=TkGraph k) (.u j))))⟩
    | w j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.w i)) rfl (WalkLen.refl (G:=TkGraph k) (.w i)))⟩
      · exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.w i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.w j)) ne (WalkLen.refl (G:=TkGraph k) (.w j))))⟩
    | x j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.x i)) rfl (WalkLen.refl (G:=TkGraph k) (.x i)))⟩
      · exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=.z) True.intro (WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u j)) True.intro (WalkLen.step (G:=TkGraph k) (u:=(.u j)) (v:=(.x j)) rfl (WalkLen.refl (G:=TkGraph k) (.x j)))))⟩
  | w i =>
    cases q with
    | a =>
      exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=.a) True.intro (WalkLen.refl (G:=TkGraph k) .a))))⟩
    | z =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=.z) True.intro (WalkLen.refl (G:=TkGraph k) .z)))⟩
    | g j =>
      by_cases ne : i = j
      · subst j; exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.refl (G:=TkGraph k) (.g i))))⟩
      · exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.g j)) ne (WalkLen.refl (G:=TkGraph k) (.g j)))))⟩
    | u j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.u i)) rfl (WalkLen.refl (G:=TkGraph k) (.u i)))⟩
      · exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.w j)) ne (WalkLen.step (G:=TkGraph k) (u:=(.w j)) (v:=(.u j)) rfl (WalkLen.refl (G:=TkGraph k) (.u j))))⟩
    | w j =>
      by_cases ne : i = j
      · subst j; exact ⟨0,by decide,(WalkLen.refl (G:=TkGraph k) (.w i))⟩
      · exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.w j)) ne (WalkLen.refl (G:=TkGraph k) (.w j)))⟩
    | x j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.x i)) rfl (WalkLen.refl (G:=TkGraph k) (.x i)))⟩
      · exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.w j)) ne (WalkLen.step (G:=TkGraph k) (u:=(.w j)) (v:=(.x j)) rfl (WalkLen.refl (G:=TkGraph k) (.x j))))⟩
  | x i =>
    cases q with
    | a =>
      exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=.a) True.intro (WalkLen.refl (G:=TkGraph k) .a))))⟩
    | z =>
      exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=.z) True.intro (WalkLen.refl (G:=TkGraph k) .z)))⟩
    | g j =>
      by_cases ne : i = j
      · subst j; exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.refl (G:=TkGraph k) (.g i))))⟩
      · exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=(.g i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.g i)) (v:=(.g j)) ne (WalkLen.refl (G:=TkGraph k) (.g j)))))⟩
    | u j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.u i)) rfl (WalkLen.refl (G:=TkGraph k) (.u i)))⟩
      · exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.u i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.u i)) (v:=.z) True.intro (WalkLen.step (G:=TkGraph k) (u:=.z) (v:=(.u j)) True.intro (WalkLen.refl (G:=TkGraph k) (.u j)))))⟩
    | w j =>
      by_cases ne : i = j
      · subst j; exact ⟨1,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.w i)) rfl (WalkLen.refl (G:=TkGraph k) (.w i)))⟩
      · exact ⟨2,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.w i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.w j)) ne (WalkLen.refl (G:=TkGraph k) (.w j))))⟩
    | x j =>
      by_cases ne : i = j
      · subst j; exact ⟨0,by decide,(WalkLen.refl (G:=TkGraph k) (.x i))⟩
      · exact ⟨3,by decide,(WalkLen.step (G:=TkGraph k) (u:=(.x i)) (v:=(.w i)) rfl (WalkLen.step (G:=TkGraph k) (u:=(.w i)) (v:=(.w j)) ne (WalkLen.step (G:=TkGraph k) (u:=(.w j)) (v:=(.x j)) rfl (WalkLen.refl (G:=TkGraph k) (.x j)))))⟩

theorem connected {k : Nat} (hk : 1 ≤ k) : Connected (TkGraph k) := by
  intro u v
  obtain ⟨d,_,h⟩ := walk hk u v
  exact ⟨d,h⟩

theorem diameter {k : Nat} (hk : 1 ≤ k) : HasDiam (TkGraph k) 3 := by
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨d,le,h⟩ := walk hk .a (.x i)
  have lo : 3 ≤ d := by simpa [tkLevel] using (tkWalk_level_diff h).2
  have : d = 3 := by omega
  subst d
  refine ⟨walk hk,.a,.x i,h,?_⟩
  · intro d h
    have := (tkWalk_level_diff h).2
    simpa [tkLevel] using this

def tkInitBoard (k : Nat) : Board (TkVert k)
  | .x _ => 7
  | _ => 0

theorem tkInitBoard_mass (k : Nat) : mass (TkGraph k) (tkInitBoard k) = 7 * k := by
  unfold mass TkGraph allTkVerts
  have hmap : ∀ (f : Fin k → TkVert k),
      total ((List.finRange k).map f) (tkInitBoard k) = total (List.finRange k) (fun i => tkInitBoard k (f i)) := by
    intro f; have haux : ∀ l : List (Fin k), total (l.map f) (tkInitBoard k) = total l (fun i => tkInitBoard k (f i)) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [total_cons, ih]
    exact haux (List.finRange k)
  simp only [total_append, total_cons, total_nil, hmap, tkInitBoard, total_const, List.length_finRange]
  omega

end TriGrowth
