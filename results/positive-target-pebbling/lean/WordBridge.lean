import WordTPP
import Main
import FixedDemands
import PaperD_TwoPebbling

/- The graph, play and price conventions in Paper A and the shared Core. -/
namespace WordBridge
open GraphPebbling GraphPebbling.Core

variable {V W : Type}

def graph (G : BipartiteSquare.Graph V) : Graph V :=
  ⟨G.verts, G.nodup, G.complete, G.adj, G.irrefl, G.symm⟩

theorem product (G : BipartiteSquare.Graph V) (H : BipartiteSquare.Graph W) :
    graph (BipartiteSquare.Cart G H) = Cart (graph G) (graph H) := rfl

variable {G : BipartiteSquare.Graph V} {B D : Board V}

theorem connected (h : BipartiteSquare.Connected G) : Connected (graph G) := by
  intro u v
  induction h u v with
  | refl a => exact ⟨0, .refl a⟩
  | step he _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨_, .step he hd⟩

theorem mass_eq (G : BipartiteSquare.Graph V) (B : Board V) :
    mass (graph G) B = BipartiteSquare.mass G B := by
  change total G.verts B = BipartiteBalance.total G.verts B
  induction G.verts with
  | nil => rfl
  | cons a xs ih => rw [total_cons, BipartiteBalance.total_cons, ih]

theorem support_eq (G : BipartiteSquare.Graph V) (B : Board V) :
    supportSize (graph G) B = BipartiteSquare.occupied G B := by
  change (G.verts.filter (fun v => decide (0 < B v))).length =
    BipartiteBalance.total G.verts (fun v => min (B v) 1)
  induction G.verts with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons, BipartiteBalance.total_cons]
    by_cases ha : 0 < B a
    · simp [ha,ih]; omega
    · simp [ha,ih]; omega

theorem step_iff : Step (graph G) B D ↔ BipartiteSquare.Step G B D := by
  constructor
  · rintro ⟨u,v,he,hu,hv,hz,hw⟩
    exact .move u v he hu (by omega) hz hw
  · rintro ⟨u,v,he,hu,hv,hz,hw⟩
    exact ⟨u,v,he,hu,by omega,hz,hw⟩

theorem reach_iff : Reach (graph G) B D ↔ BipartiteSquare.Reach G B D := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ he ih => exact ih.trans (.single (step_iff.mp he))
  · intro h
    induction h with
    | refl a => exact .refl a
    | step he _ ih => exact reach_trans (reach_step (step_iff.mpr he)) ih

theorem delivers_iff {r : V} {k : Nat} :
    Delivers (graph G) B r k ↔ BipartiteSquare.Many.Delivers G B r k := by
  unfold Delivers BipartiteSquare.Many.Delivers
  simp only [reach_iff]

theorem price [DecidableEq V] (hc : Connected (graph G)) {r : V} {k P : Nat}
    (h : BipartiteSquare.Many.ExactAtWorst G r k P) :
    piK (graph G) hc k = P := by
  apply Nat.le_antisymm
  · apply piK_le_of_upper
    intro t A ha
    rw [mass_eq] at ha
    exact delivers_iff.mpr (h.1 A t ha)
  · obtain ⟨A,hm,hf⟩ := h.2
    have hgt := piK_gt_of_fail (graph G) hc k (r := r) (B := A)
      (fun hd => hf (delivers_iff.mp hd))
    rw [mass_eq] at hgt
    omega

open BipartiteSquare (JGraph FParam JVert pD)

theorem exact_global {L : Nat} (hL : 4 ≤ L) (hc : Connected (graph (JGraph L hL)))
    {k : Nat} (hk : 1 ≤ k) : piK (graph (JGraph L hL)) hc k = k * FParam L :=
  price hc (BipartiteSquare.Many.price_all hL k hk)

theorem exact_one {L : Nat} (hL : 4 ≤ L) (hc : Connected (graph (JGraph L hL))) :
    piK (graph (JGraph L hL)) hc 1 = FParam L := by
  rw [exact_global hL hc (Nat.le_refl 1), Nat.one_mul]

theorem standard {L : Nat} (hL : 4 ≤ L) (hc : Connected (graph (JGraph L hL)))
    {k : Nat} (hk : 2 ≤ k) (r : JVert L) :
    PaperD.HasRootedStdTPP (graph (JGraph L hL)) r (piK (graph (JGraph L hL)) hc 1) k := by
  intro B hb
  rw [exact_one hL hc, mass_eq, support_eq] at hb
  exact delivers_iff.mpr (BipartiteSquare.word_all_demands hL hk r B hb)

theorem global_two {L : Nat} (hL : 4 ≤ L) (hc : Connected (graph (JGraph L hL))) :
    PaperD.HasGlobal2PP (graph (JGraph L hL)) hc :=
  standard hL hc (Nat.le_refl 2)

end WordBridge
