import BlockMatch
import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD
namespace BlockCost
variable {X : Type} [DecidableEq X] {H : Graph X}
set_option maxHeartbeats 1200000

/-- Execute the reserved transfers in order. A recipient can also be
a source. The source counts refer only to pairs present at the outset. -/
theorem route (B : Board X) (edges : List (X × X))
    (adj : ∀ e ∈ edges, H.adj e.1 e.2)
    (stock : ∀ x, (edges.map Prod.fst).count x ≤ B x / 2)
    (targets : (edges.map Prod.snd).Nodup)
    (odd : ∀ x ∈ edges.map Prod.snd, B x % 2 = 1) :
    ∃ C, ZeroLossReachN H edges.length B C ∧
      ∀ x, C x/2 + (edges.map Prod.fst).count x = B x/2 + (edges.map Prod.snd).count x ∧
        C x%2 + (edges.map Prod.snd).count x = B x%2 := by
  induction edges generalizing B with
  | nil => exact ⟨_,.zero _,by simp⟩
  | cons e edges ih =>
    obtain ⟨s,t⟩ := e
    have a : H.adj s t := adj _ (.head _)
    have ne : t ≠ s := fun z => by subst t; exact H.irrefl _ a
    simp only [List.map_cons,List.nodup_cons] at stock targets odd
    have p := stock s
    rw [List.count_cons_self] at p
    let F := fun x => if x=s then B x-2 else if x=t then B x+1 else B x
    have ot := odd t (.head _)
    have step : ZeroLossStep H B F := ⟨s,t,a,by omega,ot,by simp [F]; omega,
      by simp [F,ne],by intro x h k; simp [F,h,k]⟩
    have eq (x) : F x/2 + (if s=x then 1 else 0) = B x/2 + (if t=x then 1 else 0) := by
      by_cases h : x=s
      · subst x; simp [F,ne]; omega
      by_cases k : x=t
      · subst x; simp [F,ne,Ne.symm ne]; omega
      simp [F,h,k,Ne.symm h,Ne.symm k]
    have parity (x) : F x%2 + (if t=x then 1 else 0) = B x%2 := by
      by_cases h : x=s
      · subst x; simp [F,ne]; omega
      by_cases k : x=t
      · subst x; simp [F,ne]; omega
      simp [F,h,k,Ne.symm k]
    have enough (x) : (edges.map Prod.fst).count x ≤ F x/2 := by
      have v := stock x; rw [List.count_cons] at v; simp only [beq_iff_eq] at v
      have := eq x; omega
    have odd' (x) (hx : x ∈ edges.map Prod.snd) : F x % 2 = 1 := by
      have h := odd x (.tail _ hx)
      have k : x ≠ t := fun r => targets.1 (r ▸ hx)
      by_cases z : x=s
      · subst x; simp [F]; omega
      simp [F,z,k,h]
    obtain ⟨C,hc,fin⟩ := ih F (fun x hx => adj x (.tail _ hx)) enough targets.2 odd'
    have pre {A U V : Board X} {n : Nat} (s : ZeroLossStep H A U)
        (r : ZeroLossReachN H n U V) : ZeroLossReachN H (n+1) A V := by
      induction r with
      | zero => exact .succ (.zero _) s
      | succ _ b ih => exact .succ (ih s) b
    refine ⟨C,pre step hc,?_⟩
    intro x
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    have := eq x; have := parity x; have := fin x; omega
end BlockCost
