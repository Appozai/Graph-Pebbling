import LastBound
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism
namespace Prepub.Last
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem two_price (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (lo : 10≤piRooted G con r 1) :
    piRooted G con r 2 + 2 ≤ 2*piRooted G con r 1 := by
  have n := piRooted_ge_order G con r
  by_cases hi : 13≤piRooted G con r 1
  · have := Prism.two_price con d c; omega
  by_cases q : piRooted G con r 1≤11
  · have m : piRooted G con r 2 ≤ 2*piRooted G con r 1-2 := by
      apply piRooted_le_of_upper
      intro B a; exact donor con d c lo q B (by omega)
    omega
  have := Ten.two_price con d c (by omega); omega

theorem four_odd (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (B : Board V) (l : 2*piRooted G con r 1≤mass G B+2) (o : 4≤oddCount G B) :
    Delivers G B r 2 := by
  by_cases p : piRooted G con r 1≤9
  · exact SmallPrice.donor con d p B l o
  have := two_price con d c (by omega)
  exact (piRooted_spec G con r 2).1 B (by omega)

/-- The two-pebble target-layer prism case, including all lower masses. -/
theorem prism (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (C : Board (V × Fin 2)) (full : 2*piRooted G con r 1 ≤ mass (Cart G K2Graph) C)
    (a : mass G (fibre C 0)≤2) : Solves (Cart G K2Graph) C (r,0) := by
  by_cases p : piRooted G con r 1≤9
  · exact SmallPrice.receiver con d p C full a
  have := two_price con d c (by omega)
  rw [mass_cart_K2] at full
  exact SmallPrice.cross C ((piRooted_spec G con r 2).1 _ (by omega))
end Prepub.Last
