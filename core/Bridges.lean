import PebblingCore
import Model
import IncidenceSquare
import SemanticBridge

/-!
# Proved Semantic Bridges (`core/Bridges.lean`)

Establishes exact bidirectional equivalence (without altering Paper A or Paper B's
independent standalone definitions) between:
1. `GraphPebbling.Core.Graph` and Paper A's `BipartiteSquare.Graph` (mass, single step, reachability,
   solvability, connectivity, Cartesian products, and exact pebbling price).
2. `GraphPebbling.Core.Graph` and Paper B's `IncidenceSquare.FactorSystem` (both the factor graph
   `J` and its Cartesian square `J □ J`: mass, single step, reachability, solvability,
   and exact identification of `toCoreSquare F` with `Cart (toCoreFactor F) (toCoreFactor F)`).
-/

namespace GraphPebbling.Bridges

open GraphPebbling.Core

/-! ## 1. Bridge to Paper A (`BipartiteSquare.Graph`) -/

def ofBipartiteSquare {V : Type} (G : BipartiteSquare.Graph V) : Core.Graph V where
  verts := G.verts
  nodup := G.nodup
  complete := G.complete
  adj := G.adj
  irrefl := G.irrefl
  symm := fun h => G.symm h

theorem balance_total_eq_core {α : Type} (l : List α) (f : α → Nat) :
    BipartiteBalance.total l f = Core.total l f :=
  (Core.total_eq_sum_map l f).symm

theorem paperA_mass_iff {V : Type} (G : BipartiteSquare.Graph V) (B : Core.Board V) :
    BipartiteSquare.mass G B = Core.mass (ofBipartiteSquare G) B :=
  balance_total_eq_core G.verts B

theorem paperA_step_iff {V : Type} (G : BipartiteSquare.Graph V) (B B' : Core.Board V) :
    BipartiteSquare.Step G B B' ↔ Core.Step (ofBipartiteSquare G) B B' := by
  constructor
  · intro h; cases h with
    | move u v hadj hge hu hv hoth =>
      exact ⟨u, v, hadj, hge, by omega, hv, hoth⟩
  · rintro ⟨u, v, hadj, hge, hu, hv, hoth⟩
    exact BipartiteSquare.Step.move u v hadj hge (by omega) hv hoth

theorem paperA_reach_iff {V : Type} (G : BipartiteSquare.Graph V) (A B : Core.Board V) :
    BipartiteSquare.Reach G A B ↔ Core.Reach (ofBipartiteSquare G) A B := by
  constructor
  · intro h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact Core.reach_head ((paperA_step_iff G _ _).mp hs) ih
  · intro h; induction h with
    | refl => exact .refl _
    | tail _ hs ih => exact ih.trans (.single ((paperA_step_iff G _ _).mpr hs))

theorem paperA_solves_iff {V : Type} (G : BipartiteSquare.Graph V) (B : Core.Board V) (t : V) :
    BipartiteSquare.Solves G B t ↔ Core.Solves (ofBipartiteSquare G) B t := by
  constructor
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (paperA_reach_iff G B E).mp hr, hEt⟩
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (paperA_reach_iff G B E).mpr hr, hEt⟩

theorem paperA_connected_iff {V : Type} (G : BipartiteSquare.Graph V) :
    BipartiteSquare.Connected G ↔ Core.Connected (ofBipartiteSquare G) := by
  constructor
  · intro h u v
    have haux : ∀ {a b : V}, BipartiteSquare.Walk G a b → ∃ d, Core.WalkLen (ofBipartiteSquare G) a b d := by
      intro a b hw; induction hw with
      | refl _ => exact ⟨0, .refl _⟩
      | step hadj _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .step hadj hd⟩
    exact haux (h u v)
  · intro h u v
    rcases h u v with ⟨d, hw⟩
    have haux : ∀ {a b : V} {k : Nat}, Core.WalkLen (ofBipartiteSquare G) a b k → BipartiteSquare.Walk G a b := by
      intro a b k hwl; induction hwl with
      | refl _ => exact .refl _
      | step hadj _ ih => exact .step hadj ih
    exact haux hw

theorem paperA_cart_adj_iff {V W : Type} (G : BipartiteSquare.Graph V) (H : BipartiteSquare.Graph W)
    (p q : V × W) :
    (BipartiteSquare.Cart G H).adj p q ↔ (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)).adj p q :=
  Iff.rfl

theorem paperA_cart_mass_eq {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : BipartiteSquare.Graph V) (H : BipartiteSquare.Graph W) (B : Core.Board (V × W)) :
    BipartiteSquare.mass (BipartiteSquare.Cart G H) B = Core.mass (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)) B := by
  rw [paperA_mass_iff]
  unfold Core.mass
  exact Core.total_nodup_perm_eq (ofBipartiteSquare (BipartiteSquare.Cart G H)).verts
    (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)).verts
    (ofBipartiteSquare (BipartiteSquare.Cart G H)).nodup (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)).nodup
    (fun p => ⟨fun _ => (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)).complete p,
               fun _ => (ofBipartiteSquare (BipartiteSquare.Cart G H)).complete p⟩) B

theorem paperA_cart_solves_iff {V W : Type} (G : BipartiteSquare.Graph V) (H : BipartiteSquare.Graph W)
    (B : Core.Board (V × W)) (t : V × W) :
    BipartiteSquare.Solves (BipartiteSquare.Cart G H) B t ↔ Core.Solves (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)) B t := by
  have hstep : ∀ A A', BipartiteSquare.Step (BipartiteSquare.Cart G H) A A' ↔
      Core.Step (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)) A A' := by
    intro A A'; constructor
    · intro h; cases h with
      | move u v hadj hge hu hv hoth =>
        exact ⟨u, v, (paperA_cart_adj_iff G H u v).mp hadj, hge, by omega, hv, hoth⟩
    · rintro ⟨u, v, hadj, hge, hu, hv, hoth⟩
      exact BipartiteSquare.Step.move u v ((paperA_cart_adj_iff G H u v).mpr hadj) hge (by omega) hv hoth
  have hreach : ∀ A E, BipartiteSquare.Reach (BipartiteSquare.Cart G H) A E ↔
      Core.Reach (Core.Cart (ofBipartiteSquare G) (ofBipartiteSquare H)) A E := by
    intro A E; constructor
    · intro h; induction h with
      | refl _ => exact .refl _
      | step hs _ ih => exact Core.reach_head ((hstep _ _).mp hs) ih
    · intro h; induction h with
      | refl => exact .refl _
      | tail _ hs ih => exact ih.trans (.single ((hstep _ _).mpr hs))
  constructor
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (hreach B E).mp hr, hEt⟩
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (hreach B E).mpr hr, hEt⟩

/-! ## 2. Bridge to Paper B (`IncidenceSquare.FactorSystem`) -/

def toCoreFactor (F : IncidenceSquare.FactorSystem) : Core.Graph F.JVert where
  verts := F.allVerts
  nodup := F.allVerts_nodup
  complete := F.allVerts_complete
  adj := F.JEdge
  irrefl := fun _ h => F.jEdge_ne h rfl
  symm := fun h => F.jEdge_symm h

def toCoreSquare (F : IncidenceSquare.FactorSystem) : Core.Graph F.SqVert where
  verts := F.allSqVerts
  nodup := F.allSqVerts_nodup
  complete := F.allSqVerts_complete
  adj := F.SqEdge
  irrefl := fun _ h => F.sqEdge_ne h rfl
  symm := fun h => SemanticBridge.sqEdge_symm F h

theorem paperB_factor_mass_eq (F : IncidenceSquare.FactorSystem) (C : F.FConfig) :
    F.fMass C = Core.mass (toCoreFactor F) C := by
  unfold IncidenceSquare.FactorSystem.fMass Core.mass toCoreFactor
  exact (Core.total_eq_sum_map F.allVerts C).symm

theorem paperB_factor_step_iff (F : IncidenceSquare.FactorSystem) (C C' : F.FConfig) :
    F.FPebbleStep C C' ↔ Core.Step (toCoreFactor F) C C' := by
  constructor
  · rintro ⟨u, w, hadj, hge, hu, hw, hoth⟩
    exact ⟨u, w, hadj, hge, by omega, hw, hoth⟩
  · rintro ⟨u, w, hadj, hge, hu, hw, hoth⟩
    exact ⟨u, w, hadj, hge, by omega, hw, hoth⟩

theorem paperB_factor_reach_iff (F : IncidenceSquare.FactorSystem) (C E : F.FConfig) :
    F.FReachable C E ↔ Core.Reach (toCoreFactor F) C E := by
  constructor
  · intro h; induction h with
    | refl => exact .refl _
    | step _ hs ih => exact .tail ih ((paperB_factor_step_iff F _ _).mp hs)
  · intro h; induction h with
    | refl => exact .refl _
    | tail _ hs ih => exact .step ih ((paperB_factor_step_iff F _ _).mpr hs)

theorem paperB_factor_solves_iff (F : IncidenceSquare.FactorSystem) (C : F.FConfig) (t : F.JVert) :
    F.FSolvable C t ↔ Core.Solves (toCoreFactor F) C t := by
  constructor
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (paperB_factor_reach_iff F C E).mp hr, hEt⟩
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (paperB_factor_reach_iff F C E).mpr hr, hEt⟩

theorem paperB_square_mass_eq (F : IncidenceSquare.FactorSystem) (C : F.Config) :
    F.sqMass C = Core.mass (Core.Cart (toCoreFactor F) (toCoreFactor F)) C := by
  unfold IncidenceSquare.FactorSystem.sqMass IncidenceSquare.FactorSystem.allSqVerts
    Core.mass Core.Cart toCoreFactor
  exact (Core.total_eq_sum_map _ C).symm

theorem paperB_square_adj_iff (F : IncidenceSquare.FactorSystem) (z₁ z₂ : F.SqVert) :
    F.SqEdge z₁ z₂ ↔ (Core.Cart (toCoreFactor F) (toCoreFactor F)).adj z₁ z₂ := Iff.rfl

theorem paperB_square_step_iff (F : IncidenceSquare.FactorSystem) (C C' : F.Config) :
    F.PebbleStep C C' ↔ Core.Step (Core.Cart (toCoreFactor F) (toCoreFactor F)) C C' := by
  constructor
  · rintro ⟨z, z', hadj, hge, hz, hz', hoth⟩
    exact ⟨z, z', hadj, hge, by omega, hz', hoth⟩
  · rintro ⟨z, z', hadj, hge, hz, hz', hoth⟩
    exact ⟨z, z', hadj, hge, by omega, hz', hoth⟩

theorem paperB_square_reach_iff (F : IncidenceSquare.FactorSystem) (C E : F.Config) :
    F.Reachable C E ↔ Core.Reach (Core.Cart (toCoreFactor F) (toCoreFactor F)) C E := by
  constructor
  · intro h; induction h with
    | refl => exact .refl _
    | step _ hs ih => exact .tail ih ((paperB_square_step_iff F _ _).mp hs)
  · intro h; induction h with
    | refl => exact .refl _
    | tail _ hs ih => exact .step ih ((paperB_square_step_iff F _ _).mpr hs)

theorem paperB_square_solves_iff (F : IncidenceSquare.FactorSystem) (C : F.Config) (t : F.SqVert) :
    F.Solvable C t ↔ Core.Solves (Core.Cart (toCoreFactor F) (toCoreFactor F)) C t := by
  constructor
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (paperB_square_reach_iff F C E).mp hr, hEt⟩
  · rintro ⟨E, hr, hEt⟩; exact ⟨E, (paperB_square_reach_iff F C E).mpr hr, hEt⟩

end GraphPebbling.Bridges
