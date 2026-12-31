/- Integer arithmetic for the rounding-aware join in Odd.lean. No graph theory here. -/
namespace Odd
set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### Arithmetic. `aX`: empty sites of `X`, `bX`: its nonzero even piles, `eX`: its pairs. -/
/-- Enough pairs in `X` to finish the root part. -/
theorem caseC {k g M eX eY aX bX aY bY mP uP mQ uQ : Nat}
    (h1 : eX + 2*mQ + 2*eY + 2 ≤ k + 4*g + aY + bY) (h2 : 2*eX + eY + 2 ≤ 4*k + 2*mP + aX + bX)
    (S : 2*M + 1 + 2*aX + bX + 2*aY + bY ≤ mP + uP + mQ + uQ + 2*eX + 2*eY)
    (hM : 4*mP + 4*k + 8*g ≤ 3*M + 7) (pu : uP ≤ mP) (qu : uQ ≤ mQ) (yb : bY ≤ eY) : False := by
  have key : 3*eY + 2*mQ + 5*aX + 2*bX + 2*aY + 3*mP ≤ 1 + bY + 3*uP := by omega
  have e1 : eY = 0 := by clear h1 h2 S hM; omega
  have e2 : bY = 0 := by clear h1 h2 S hM key; omega
  subst e1; subst e2
  have e3 : mQ = 0 := by clear h1 h2 S hM; omega
  have e4 : aX = 0 := by clear h1 h2 S hM; omega
  have e5 : bX = 0 := by clear h1 h2 S hM; omega
  have e6 : aY = 0 := by clear h1 h2 S hM; omega
  have e7 : uP = mP := by clear h1 h2 S hM; omega
  subst e3; subst e4; subst e5; subst e6; subst e7
  omega
/-- Enough pairs in `X`, and the root's part already holds its price. -/
theorem caseC0 {f g M eX eY aX bX aY bY mP uP mQ uQ : Nat} (gp : 0 < g) (z : f ≤ mP)
    (h1 : eX + 2*mQ + 2*eY + 2 ≤ 4*g + aY + bY) (h2 : 2*eX + eY + 2 + 2*mP ≤ 4*f + aX + bX)
    (h3 : mP + uP + eX ≤ 2*f)
    (S : 2*M + 1 + 2*aX + bX + 2*aY + bY ≤ mP + uP + mQ + uQ + 2*eX + 2*eY)
    (hM : 4*f + 8*g ≤ 3*M + 7) (pf : uP ≤ f) (qu : uQ ≤ mQ) (yb : bY ≤ eY) : False := by
  have key : 4*f + 3*eY + 2*mQ + 5*aX + 2*bX + 2*aY ≤ 1 + bY + mP + 3*uP := by omega
  have k2 : 2*f + eX + 2*eY + 2*mQ + 5*aX + 2*bX + 2*aY ≤ 1 + 2*uP := by clear h1 h2 S hM; omega
  have e1 : eY = 0 := by clear h1 h2 S hM key h3; omega
  have e2 : mQ = 0 := by clear h1 h2 S hM key h3; omega
  have e3 : uP = f := by clear h1 h2 S hM key h3; omega
  subst e1; subst e2; subst e3
  have e4 : eX = 0 := by clear h1 h2 S hM key; omega
  have e5 : mP = uP := by clear h1 h2 S hM key; omega
  subst e4; subst e5
  clear h1 h2 key k2; omega
/-- Too few pairs in `X`; `Y` helps out. -/
theorem caseD {k g M eX eY aX bX aY bY mP uP mQ uQ : Nat}
    (h1 : 2*eX + eY + 2 + mQ ≤ 2*k + 2*g + aX + bX)
    (h2 : eX + 2*eY + 2 + 2*mQ ≤ 8*g + aY + bY)
    (S : 2*M + 1 + 2*aX + bX + 2*aY + bY ≤ mP + uP + mQ + uQ + 2*eX + 2*eY)
    (hM : 4*mP + 4*k + 8*g ≤ 3*M + 7) (pu : uP ≤ mP) (qu : uQ ≤ mQ) (xb : bX ≤ eX) : False := by
  have key : 2*mP + 2*eX + 2*aX + 5*aY + 2*bY + 3*mQ ≤ 1 + 3*uQ := by omega
  have e1 : mP = 0 := by clear h1 h2 S hM; omega
  have e2 : eX = 0 := by clear h1 h2 S hM; omega
  have e3 : aX = 0 := by clear h1 h2 S hM; omega
  have e4 : aY = 0 := by clear h1 h2 S hM; omega
  have e5 : bY = 0 := by clear h1 h2 S hM; omega
  have e6 : uQ = mQ := by clear h1 h2 S hM; omega
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
  omega
theorem caseE {k g M eX eY aX bX aY bY mP uP mQ uQ : Nat} (big : 2*g + 1 ≤ mQ + uQ) (gp : 0 < g)
    (K : 2*eX + eY + 2 ≤ 2*k + aX + bX) (h2 : eX + 2*eY + 2*(mQ + uQ) ≤ 8*g + aY + bY)
    (S : 2*M + 1 + 2*aX + bX + 2*aY + bY ≤ mP + uP + mQ + uQ + 2*eX + 2*eY)
    (hM : 4*mP + 4*k + 8*g ≤ 3*M + 7) (pu : uP ≤ mP) (xb : bX ≤ eX) : False := by
  have key : 2*mP + 3*eX + 2*eY + (mQ + uQ) + 2*aX + 4*aY + bY ≤ 3 := by omega
  have e1 : mP = 0 := by clear h2 S hM K; omega
  have e2 : eX = 0 := by clear h2 S hM K; omega
  have e3 : eY = 0 := by clear h2 S hM K; omega
  have e4 : g = 1 := by clear h2 S hM K; omega
  subst e1; subst e2; subst e3; subst e4
  omega

theorem one_arith {f g a b F mP mQ mX uX eX mY uY eY p q : Nat}
    (hF : 4 * (f + 2 * g - 2) < 3 * (F - a - b)) (ha : a + b < F)
    (x1 : mX ≤ 2 * eX + uX) (x2 : uX ≤ a) (y1 : mY ≤ 2 * eY + uY) (y2 : uY ≤ b)
    (hp : mX + eY ≤ 2 * p + a) (hq : mY + eX ≤ 2 * q + b) (m : F ≤ mP + mQ + mX + mY) :
    f ≤ mP + p ∨ 2 * g ≤ mQ + q := by omega

theorem s_M {f g a b F : Nat} (gp : 0 < g) (hF : 4 * (f + 2 * g - 2) < 3 * (F - a - b)) (ha : a + b < F) :
    ∃ M, F = M + a + b ∧ 4 * f + 8 * g ≤ 3 * M + 7 := ⟨F - a - b, by omega, by omega⟩

theorem s_hat {m e u a : Nat} (x1 : m ≤ 2 * e + u) (x2 : u ≤ a) (x3 : e + u ≤ m) :
    ∃ c d, a = u + c ∧ m + d = 2 * e + u ∧ d ≤ e := ⟨a - u, 2 * e + u - m, by omega, by omega, by omega⟩

theorem s_S {M mP uP mQ uQ mX uX eX mY uY eY aX bX aY bY : Nat} (kx : mX + bX = 2 * eX + uX) (ky : mY + bY = 2 * eY + uY)
    (m : 2 * (M + (uX + aX) + (uY + aY)) + 1 ≤ (mP + uP) + (mQ + uQ) + (mX + uX) + (mY + uY)) :
    2*M + 1 + 2*aX + bX + 2*aY + bY ≤ mP + uP + mQ + uQ + 2*eX + 2*eY := by omega

/-- A part of mass `m` with cost `F` fails even after everything reaches it. -/
theorem s_lose {m c p mX uX eX aX bX t : Nat} (kx : mX + bX = 2 * eX + uX) (hp : mX + t ≤ 2 * p + (uX + aX))
    (n : m + p < c) : 2*eX + t + 2 + 2*m ≤ 2*c + aX + bX := by omega

theorem s_lose' {s c p mX uX eX aX bX t : Nat} (kx : mX + bX = 2 * eX + uX) (hp : mX + t ≤ 2 * p + (uX + aX))
    (n : s + p ≤ c) : 2*eX + t + 2*s ≤ 2*c + aX + bX := by omega

theorem two_arith {f g a b F mP uP mQ uQ mX uX eX mY uY eY p q : Nat} (gp : 0 < g)
    (hF : 4 * (f + 2 * g - 2) < 3 * (F - a - b)) (ha : a + b < F)
    (x1 : mX ≤ 2 * eX + uX) (x2 : uX ≤ a) (x3 : eX + uX ≤ mX)
    (y1 : mY ≤ 2 * eY + uY) (y2 : uY ≤ b) (y3 : eY + uY ≤ mY)
    (pu : uP ≤ mP) (qu : uQ ≤ mQ) (pf : uP ≤ f)
    (hp : mX + eY ≤ 2 * p + a) (hp' : eX ≤ p) (hq : mY + eX ≤ 2 * q + b)
    (m : 2 * F + 1 ≤ (mP + uP) + (mQ + uQ) + (mX + uX) + (mY + uY))
    (n1 : mP + uP + p ≤ 2 * f) (n2 : mP + p < 2 * f) (n3 : mQ + uQ + q ≤ 4 * g) (n4 : mQ + q < 4 * g)
    (s1 : f - mP ≤ eX → ∃ q1, mY + (eX - (f - mP)) ≤ 2 * q1 + b ∧ mQ + q1 < 2 * g)
    (s2 : ∀ j, j ≤ eY → 2 * (f - mP) + a ≤ mX + j + 1 → mQ + (eY - j) < 2 * g) : False := by
  obtain ⟨M, hM, hF'⟩ := s_M gp hF ha
  obtain ⟨aX, bX, hx, kx, xb⟩ := s_hat x1 x2 x3
  obtain ⟨aY, bY, hy, ky, yb⟩ := s_hat y1 y2 y3
  subst hM; subst hx; subst hy
  have S := s_S kx ky m
  have H0 := s_lose kx hp n2
  have H2 := s_lose ky hq n4
  have H3 := s_lose' ky hq n3
  clear hF ha x1 x2 x3 y1 y2 y3 hp hq m n2 n3 n4
  by_cases z : f ≤ mP
  · obtain ⟨q1, h1, h2⟩ := s1 (Nat.le_trans (Nat.le_of_eq (Nat.sub_eq_zero_of_le z)) (Nat.zero_le _))
    rw [Nat.sub_eq_zero_of_le z] at h1
    have h3 := s_lose ky h1 h2
    clear s1 s2 h1 h2 H2 H3 kx ky
    exact caseC0 gp z (by clear S H0 hF'; omega) (by clear S h3 hF'; omega) (by clear S H0 h3 hF'; omega) S hF' pf qu yb
  obtain ⟨k, hk⟩ : ∃ k, f = mP + k := ⟨f - mP, by clear s1 s2 S H0 H2 H3 hF'; omega⟩
  subst hk
  rw [Nat.add_sub_cancel_left] at s1 s2
  have hF2 : 4*mP + 4*k + 8*g ≤ 3*M + 7 := by clear s1 s2 S H0 H2 H3; omega
  by_cases c : k ≤ eX
  · obtain ⟨q1, h1, h2⟩ := s1 c
    have h3 := s_lose ky h1 h2
    clear s1 s2 h1 h2 H2 H3 kx ky
    exact caseC (k := k) (g := g) (by clear S H0 hF' hF2; omega) (by clear S h3 hF' hF2; omega) S hF2 pu qu yb
  clear s1
  by_cases d : 2*k + aX + bX ≤ 2*eX + 1 + eY
  · have t := s2 (2*k + aX + bX - 2*eX - 1) (by clear s2 S H0 H2 H3 hF' hF2; omega) (by clear s2 S H0 H2 H3 hF' hF2; omega)
    exact caseD (k := k) (g := g) (by clear s2 S H0 H2 H3 hF' hF2; omega) (by clear s2 S H0 H3 hF' hF2 t; omega) S hF2 pu qu xb
  clear s2
  by_cases big : 2*g + 1 ≤ mQ + uQ
  · exact caseE (k := k) big gp (by clear S H0 H2 H3 hF' hF2; omega) (by clear S H0 H2 hF' hF2; omega) S hF2 pu xb
  · exact caseD (k := k) (g := g) (by clear S H0 H2 H3 hF' hF2; omega) (by clear S H0 H3 hF' hF2; omega) S hF2 pu qu xb
end Odd
