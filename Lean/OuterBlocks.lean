import Coefficients
import BetaIntegral
import DensityBound

/-!
The left and right blocks come from the same beta moments. Their integrands
differ only in the last factor, which is bounded by (t-uv)^l in both cases.
-/
noncomputable section
namespace Pade
open Finset

private theorem outer_left (m l : ℕ) (t : ℝ) (hl : l+1 ≤ m) :
    exponentBlock m l 0 t =
    ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 * betaBlock m l t 1 := by
  unfold exponentBlock betaBlock
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.zero_add, mul_assoc (t^(l-j) * _), left_coeff m l j hl h,
    show 2*m+l-(l-j)=2*m+j by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

private theorem outer_right (m l : ℕ) (t : ℝ) (hl : l+1 ≤ m) :
    exponentBlock m l (2*m) t =
    ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 * betaBlock m l (-1) (-t) := by
  unfold exponentBlock betaBlock
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_assoc (t^j * _), right_coeff m l j hl h, show 2*m+l-(2*m+j)=l-j by omega, neg_neg]
  ring

private theorem outer_bound (m l : ℕ) (t a b : ℝ) (hm : 96 ≤ m)
    (hl : 100*l ≤ 64*(m-1)) (ht : 1 ≤ t) (ht' : t ≤ 30/29)
    (fac : ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*27^l))
    (h : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → |a-b*z| ≤ t-z) :
    |((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 * betaBlock m l a b| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) := by
  have hb : (27:ℝ)^l * |betaBlock m l a b| ≤ (2:ℝ)^((0.095:ℝ)*m)*t^l := by
    refine beta_bound m l a b _ ?_
    intro u v hu hu' hv hv'
    have hlast := h (u*v) (by positivity) (mul_le_one₀ hu' hv hv')
    have hup := sub_nonneg.mpr hu'
    have hvp := sub_nonneg.mpr hv'
    refine le_trans ?_ (density_bound m l u v t hm hl hu hu' hv hv' ht ht')
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hlast l) (by positivity)) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3)]
  refine le_trans (mul_le_mul_of_nonneg_right fac (abs_nonneg _)) ?_
  let D := ((2*m+l).descFactorial (2*(m-l-1)):ℝ)
  calc
    _ = D*(3*(m:ℝ)) * ((27:ℝ)^l * |betaBlock m l a b|) := by unfold D; ring
    _ ≤ D*(3*(m:ℝ)) * ((2:ℝ)^((0.095:ℝ)*m)*t^l) :=
        mul_le_mul_of_nonneg_left hb (by unfold D; positivity)
    _ = _ := by unfold D; ring

/-- Uniform outer-block bounds by integration of a single majorant. -/
theorem outer_block_bounds (m l : ℕ) (t : ℝ) (hm : 96 ≤ m) (hl : 100*l ≤ 64*(m-1))
    (ht : 1 ≤ t) (ht' : t ≤ 30/29)
    (fac : ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*27^l)) :
    |exponentBlock m l 0 t| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) ∧
    |exponentBlock m l (2*m) t| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) := by
  have h : l+1 ≤ m := by omega
  rw [outer_left m l t h, outer_right m l t h]
  constructor
  · apply outer_bound m l t _ _ hm hl ht ht' fac
    intro z _ hz
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (hz.trans ht))]
  · apply outer_bound m l t _ _ hm hl ht ht' fac
    intro z hz hz'
    rw [abs_le]
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+z by linarith)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1+t by linarith)]

end Pade
end
