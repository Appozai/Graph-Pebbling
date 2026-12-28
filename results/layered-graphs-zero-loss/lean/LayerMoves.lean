import PebblingCore
import ArmCount

open GraphPebbling.Core
namespace LayerMoves

variable {V : Type} [DecidableEq V] {G : Graph V}

def dots : List V → Board V
  | [] => fun _ => 0
  | x :: xs => addBoard (single x 1) (dots xs)

def load (B : Board V) : List V → Board V
  | [] => fun _ => 0
  | v :: vs => addBoard (single v (B v)) (load B vs)

/-- A stock can send to any requested list of n sites, repetitions allowed. -/
def Aim (G : Graph V) (B : Board V) (l : List V) (n : Nat) : Prop :=
  ∀ t : List V, t.length = n → (∀ v ∈ t, v ∈ l) → CoversDist G B (dots t)

theorem dots_append (x y : List V) : dots (x ++ y) = addBoard (dots x) (dots y) := by
  induction x with
  | nil => funext v; simp [dots,addBoard]
  | cons a xs ih =>
    simp only [List.cons_append,dots,ih]
    funext v
    simp [addBoard,Nat.add_assoc]

theorem dots_repeat (x : V) (m : Nat) : dots (List.replicate m x) = single x m := by
  induction m with
  | zero => funext v; simp [dots,single]
  | succ m ih =>
    rw [List.replicate_succ,dots,ih]
    funext v
    by_cases h : v = x <;> simp [single,h,addBoard,Nat.add_comm]

theorem chain {A B D : Board V} (hab : CoversDist G A B) (hbd : CoversDist G B D) :
    CoversDist G A D := by
  obtain ⟨E,hE,he⟩ := hab
  obtain ⟨F,hF,hf⟩ := coversDist_mono G he hbd
  exact ⟨F,reach_trans hE hF,hf⟩

theorem covers_id (G : Graph V) (A : Board V) : CoversDist G A A :=
  ⟨A,.refl A,fun _ => Nat.le_refl _⟩

theorem aim_add {l : List V} {A B : Board V} {a b : Nat} (ha : Aim G A l a)
    (hb : Aim G B l b) : Aim G (addBoard A B) l (a+b) := by
  intro t ht hs
  have h1 := ha (t.take a) (by simp [ht]) (fun v h => hs v (List.mem_of_mem_take h))
  have h2 := hb (t.drop a) (by simp [ht]) (fun v h => hs v (List.mem_of_mem_drop h))
  have h := coversDist_add G h1 h2
  rw [← dots_append, List.take_append_drop] at h
  exact h

theorem aim_site {l : List V} (v : V) (h : ∀ z ∈ l, G.adj v z) (m : Nat) :
    Aim G (single v m) l (m / 2) := by
  intro t ht hs
  suffices hpush : Reach G (single v (2*t.length)) (dots t) by
    apply coversDist_mono G _ (show CoversDist G (single v (2*t.length)) (dots t) from
      ⟨_,hpush,fun _ => Nat.le_refl _⟩)
    intro u; unfold single; split <;> omega
  clear ht
  induction t with
  | nil =>
    have he : single v (2 * ([] : List V).length) = dots [] := by funext u; simp [single,dots]
    rw [he]; exact .refl _
  | cons a t ih =>
    have h1 := reach_edge_push G (h a (hs a (by simp))) 1
    have h2 := ih (fun z hz => hs z (by simp [hz]))
    have he : single v (2*(a::t).length) =
        addBoard (single v (2*1)) (single v (2*t.length)) := by
      funext u
      by_cases hu : u = v <;> simp [addBoard,single,hu] <;> omega
    rw [he]
    exact reach_add G h1 h2

def odds (B : Board V) (l : List V) := total l (fun v => B v % 2)
def pairs (B : Board V) (l : List V) := total l (fun v => B v / 2)

theorem count (B : Board V) (l : List V) :
    total l B = 2 * pairs B l + odds B l := by
  unfold pairs odds
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [total_cons]; omega

open ArmCount

/-- Choose how the incoming stock will be distributed before performing the
outgoing moves. Each recursion splits the stock into two disjoint budgets. -/
theorem allocate (B : Board V) (l t : List V) (hne : l ≠ [])
    (hedge : ∀ u ∈ l, ∀ v ∈ t, G.adj u v) (x : Nat) :
    ∃ ins : List V, ins.length = x ∧ (∀ v ∈ ins, v ∈ l) ∧
      Aim G (addBoard (load B l) (dots ins)) t (sends (odds B l) (pairs B l) x) := by
  induction l generalizing x with
  | nil => contradiction
  | cons u us ih =>
    have hu := hedge u (by simp)
    by_cases hnil : us = []
    · subst us
      refine ⟨List.replicate x u, by simp, by intro v hv; simp at hv; simp [hv], ?_⟩
      rw [dots_repeat]
      have h1 : addBoard (load B [u]) (single u x) = single u (B u + x) := by
        funext v
        by_cases h : v = u <;> simp [addBoard,load,single,h]
      have h2 : sends (odds B [u]) (pairs B [u]) x = (B u + x) / 2 := by
        simp [odds,pairs,sends]; omega
      rw [h1,h2]
      exact aim_site u hu _
    · let k := min x (B u % 2)
      obtain ⟨ins,hl,hm,hs⟩ := ih hnil (fun v hv => hedge v (by simp [hv])) (x-k)
      refine ⟨(List.replicate k u) ++ ins, ?_, ?_, ?_⟩
      · rw [List.length_append,List.length_replicate,hl]; unfold k; omega
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · have he := (List.mem_replicate.mp hv).2
          simp [he]
        · exact List.Mem.tail _ (hm v hv)
      rw [dots_append, dots_repeat]
      have he : addBoard (load B (u :: us)) (addBoard (single u k) (dots ins)) =
          addBoard (single u (B u+k)) (addBoard (load B us) (dots ins)) := by
        funext v
        by_cases hv : v = u <;> simp [load, addBoard, single, hv] <;> omega
      have hn : sends (odds B (u::us)) (pairs B (u::us)) x =
          (B u+k)/2 + sends (odds B us) (pairs B us) (x-k) := by
        simp only [odds,pairs,total_cons,sends,k]; omega
      rw [he,hn]
      exact aim_add (aim_site u hu _) hs

theorem dispatch_layer (B : Board V) {l t : List V} (hne : l ≠ [])
    (hedge : ∀ u ∈ l, ∀ v ∈ t, G.adj u v) {A : Board V} {x : Nat}
    (hx : Aim G A l x) :
    Aim G (addBoard (load B l) A) t (sends (odds B l) (pairs B l) x) := by
  obtain ⟨ins,hl,hm,hs⟩ := allocate B l t hne hedge x
  intro out hlen hsub
  exact chain (coversDist_add G (covers_id G _) (hx ins hl hm)) (hs out hlen hsub)

theorem aim_deliver {A : Board V} {l : List V} {k : Nat} {v : V}
    (ha : Aim G A l k) (hv : v ∈ l) : Delivers G A v k := by
  apply delivers_iff_coversDist_single.mpr
  rw [← dots_repeat]
  apply ha _ (by simp)
  intro w hw
  rw [(List.mem_replicate.mp hw).2]
  exact hv

end LayerMoves
