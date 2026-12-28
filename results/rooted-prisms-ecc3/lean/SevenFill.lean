import SevenVoid

/-! The sharper count behind the full-fibre theorem: the price plus the order is enough. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- With a pebble over every site other than the root, `p` plus the order suffices. -/
theorem full_order {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (over : ∀ v, v ≠ r → 1 ≤ A v + B v) (big : p + G.order ≤ mass G A + mass G B) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨C,_,m,lose⟩ := hub bad
  obtain ⟨E,w,e⟩ := up C (by omega)
  have none : ∀ v, ¬ Void r A B v := fun v h => by
    have := over v h.1; have := h.2.1; have := h.2.2; omega
  exact lose ⟨E,reach_sub (K := off G (Void r A B)) (fun a b h => ⟨h,none a,none b⟩) w,e⟩

/-- So a play that occupies every doubly empty site while keeping `p` plus the order wins. -/
theorem fill_wins {p : Nat} {X Y : Board (V × Fin 2)} (up : HasRootedUpper G r 1 p)
    (w : Reach (Cart G K2Graph) X Y) (over : ∀ v, v ≠ r → 1 ≤ Y (v,0) + Y (v,1))
    (big : p + G.order ≤ mass (Cart G K2Graph) Y) : Solves (Cart G K2Graph) X (r,0) := by
  have h := full_order (A := fibre Y 0) (B := fibre Y 1) up over
    (by rwa [mass_layers] at big)
  rw [layers] at h
  obtain ⟨E,u,e⟩ := h
  exact ⟨E,reach_trans w u,e⟩
end Seven
