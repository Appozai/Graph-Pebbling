namespace Inventory
-- Inbound and outbound clique counts are kept separate. D is total g exits to a or to the g clique.
theorem arm (D c p q s r : Nat)
    (weight : 16*D + 4*s + 8*p ≤ 15 + 2*r + 4*q + 8*c) :
    5*D + s + 2*p ≤ 3 + 2*r + 2*q + 4*c := by omega

theorem sumOverArms (k A E M U S R : Nat)
    (sumBound : 5*(A+M) + S + 2*U ≤ 3*k + 2*R + 2*U + 4*(E+M))
    (atZ : 2*R ≤ S) (atA : 2*E ≤ A) : 5*(A-2*E) ≤ 3*k := by omega

theorem mass (k X W U G a z : Nat)
    (xw : X + 2*W ≤ 3*k + 60)
    (hu : U ≤ k + 30) (hg : G ≤ k + 30)
    (ha : a ≤ 15) (hz : z ≤ 15) : X+W+U+G+a+z ≤ 5*k + 150 := by omega

theorem conflict (pi pi241 : Nat) (h : pi ≤ 5*400+151) (l : 15*400+1 ≤ pi241) :
    ¬ pi241 ≤ pi + 2^4*(241-1) := by omega

#print axioms arm
#print axioms sumOverArms
#print axioms mass
#print axioms conflict
end Inventory
