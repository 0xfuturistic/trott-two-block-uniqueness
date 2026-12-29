import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent real inequalities for the manuscript's choice q = 0.96.
These lemmas begin after the elementary logarithm comparisons in §§5.2–5.3.
The full proof of Theorem 5 in DoubleGap uses a different degree choice. -/

namespace PaperBounds

/-- The worst-case upper bound in §5.2. -/
theorem perturbation (B m : ℝ) (hb : 9.5 ≤ B) (hm : 96 ≤ m) :
    0.278*m + B*(1-0.04*m) ≤ -0.292 := by
  have t := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hm)
  linarith

/-- After taking the lower bound on N, express the difference from
the final upper bound as a sum of three nonnegative products. -/
theorem decomposition (X h m : ℝ) :
    7.03 + (9-2*h)*X + m*(17.16-0.96*((3-h)*(h*X)+4.25*h)) =
    31.33 - 0.3312*m - ((2+0.96*m)*h-9)*(X-4.86) -
      (0.39*0.96*m-9.72)*(2-h) - 0.96*m*(2-h)*(h*X-9.5) := by
  ring

/-- The strict logarithmic inequality in §5.3 for every allowed
choice of parameters. E = 2m+ℓ, w = m−ℓ−1 and B = hX. -/
theorem scaled_value (B X h m N ℓ : ℝ)
    (hb : 9.5 ≤ B) (hx : 4.86 ≤ X) (hm : 96 ≤ m)
    (h₁ : 1 ≤ h) (h₂ : h ≤ 2) (hB : B = h*X)
    (hn : 0.96*h*m-3 < N) (hl : ℓ = (N-2)/3) :
    3*(B+2.81*(2*m+ℓ)-2.32*N+B*ℓ-N*X+0.10*(m-ℓ-1)) < -0.4652 := by
  subst B ℓ
  have hx' : 0 ≤ X := by linarith
  have hm' : 0 ≤ m := by linarith
  have h₂' := sub_nonneg.mpr h₂
  have factor : 0 < 3*X-h*X+4.25 := by
    linarith only [mul_nonneg h₂' hx', hx]
  have first : 0 ≤ (2+0.96*m)*h-9 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) hm', h₁, hm]
  have second : 0 ≤ 0.39*0.96*m-9.72 := by linarith only [hm]
  have third : 0 ≤ 0.96*m*(2-h) :=
    mul_nonneg (mul_nonneg (by norm_num) hm') h₂'
  calc
    _ < 7.03 + (9-2*h)*X + m*(17.16-0.96*((3-h)*(h*X)+4.25*h)) := by
      linarith only [mul_pos (sub_pos.mpr hn) factor]
    _ ≤ -0.4652 := by
      rw [decomposition]
      linarith only [hm, mul_nonneg first (sub_nonneg.mpr hx),
        mul_nonneg second h₂', mul_nonneg third (sub_nonneg.mpr hb)]

end PaperBounds
