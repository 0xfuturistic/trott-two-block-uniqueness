import PadeBlocks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

namespace Pade

open Finset

/-- The beta integral at natural exponents. The recurrence follows by
expanding one factor of (1-x). -/
theorem integral_moment (i l : ℕ) :
    (∫ x in (0:ℝ)..1, x^i * (1-x)^l) = moment i l := by
  induction l generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero i),
      sub_zero, moment, Nat.factorial_zero, Nat.cast_one, Nat.add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ l ih =>
    have integ (k : ℕ) :
        IntervalIntegrable (fun x : ℝ => x^k * (1-x)^l) MeasureTheory.volume 0 1 :=
      (show Continuous (fun x : ℝ => x^k * (1-x)^l) by fun_prop).intervalIntegrable 0 1
    have hsplit (x : ℝ) :
        x^i * (1-x)^(l+1) = x^i * (1-x)^l - x^(i+1) * (1-x)^l := by
      rw [pow_succ, pow_succ]
      ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (integ i) (integ (i+1)), ih i, ih (i+1)]
    unfold moment
    rw [show i+1+l = i+l+1 by omega, show i+l.succ = i+l+1 by omega,
      Nat.factorial_succ l, Nat.factorial_succ i, Nat.factorial_succ (i+l+1)]
    push_cast
    have hfac : ((i+l+1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem integral_moment_sum (s : Finset ℕ) (w l : ℕ) (c : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, ∑ j ∈ s, c j * (x^(w+j) * (1-x)^l)) =
      ∑ j ∈ s, c j * moment (w+j) l := by
  have hi (j : ℕ) (_ : j ∈ s) :
      IntervalIntegrable (fun x : ℝ => c j * (x^(w+j) * (1-x)^l))
        MeasureTheory.volume 0 1 :=
    (show Continuous (fun x : ℝ => c j * (x^(w+j) * (1-x)^l)) by
      fun_prop).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hi]
  simp_rw [intervalIntegral.integral_const_mul, integral_moment]

/-- A common signed integral representation for either outer block. -/
theorem betaBlock_integral (m l : ℕ) (a b : ℝ) :
    betaBlock m l a b =
      ∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
        u^(m-l-1) * v^(m+(m-l-1)) * (1-u)^l * (1-v)^l * (a-b*(u*v))^l := by
  let w := m-l-1
  let c (j : ℕ) := (l.choose j : ℝ) * a^(l-j) * (-b)^j
  change (∑ j ∈ range (l+1), c j * moment (w+j) l * moment (m+w+j) l) = _
  rw [← integral_moment_sum (range (l+1)) (m+w) l (fun j => c j * moment (w+j) l)]
  apply intervalIntegral.integral_congr
  intro v _
  trans ∑ j ∈ range (l+1), c j * (v^(m+w+j) * (1-v)^l) * moment (w+j) l
  · apply sum_congr rfl
    intro j _
    ring
  rw [← integral_moment_sum (range (l+1)) w l (fun j => c j * (v^(m+w+j) * (1-v)^l))]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show a - b*(u*v) = -b*(u*v) + a by ring, add_pow, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only [c, w]
  simp only [pow_add, mul_pow]
  ring

private theorem unit_integral_abs_le (f : ℝ → ℝ) (r D : ℝ) (hr : 0 ≤ r)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → r * |f x| ≤ D) :
    r * |∫ x in (0:ℝ)..1, f x| ≤ D := by
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖r * f x‖ ≤ D := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    exact h x hx.1.le hx.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => r * f x) hb
  simpa only [intervalIntegral.integral_const_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hr, sub_zero, abs_one, mul_one] using hi

/-- A uniform integrand estimate bounds the signed block without taking
absolute values of its individual coefficients. -/
theorem beta_bound (m l : ℕ) (a b D : ℝ)
    (h : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      (27:ℝ)^l * (u^(m-l-1) * v^(m+(m-l-1)) * (1-u)^l * (1-v)^l *
        |a-b*(u*v)|^l) ≤ D) :
    (27:ℝ)^l * |betaBlock m l a b| ≤ D := by
  rw [betaBlock_integral]
  apply unit_integral_abs_le _ _ _ (by positivity)
  intro v hv hv'
  apply unit_integral_abs_le _ _ _ (by positivity)
  intro u hu hu'
  rw [abs_mul, abs_of_nonneg (show
    0 ≤ u^(m-l-1) * v^(m+(m-l-1)) * (1-u)^l * (1-v)^l from by
      have := sub_nonneg.mpr hu'
      have := sub_nonneg.mpr hv'
      positivity), abs_pow]
  exact h u v hu hu' hv hv'

end Pade
end
