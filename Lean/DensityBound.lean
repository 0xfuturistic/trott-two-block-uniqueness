import Interpolation

/-!
Pointwise upper bound for the outer-block beta integrand. Three weighted
log inequalities reduce the endpoint estimate to a comparison of integers.
-/
noncomputable section
namespace Pade
open Real

private theorem density_tangent (a x z : ℝ) (ha : 0 < a) (hx : 0 < x) (hz : 0 < z) :
    a * (log x + log z - log a) ≤ x*z - a := by
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (by positivity : 0 < x*z/a)) ha.le
  rw [log_div (by positivity) ha.ne', log_mul hx.ne' hz.ne', sub_mul _ (1:ℝ) a,
    div_mul_cancel₀ _ ha.ne', one_mul, mul_comm _ a] at h
  exact h

private theorem density_max (a b x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (h : x+y=1) :
    a * log x + b * log y ≤ a * log a + b * log b - (a+b)*log (a+b) := by
  have h₁ := density_tangent a x (a+b) ha hx (by positivity)
  have h₂ := density_tangent b y (a+b) hb hy (by positivity)
  linarith only [h₁,h₂,congrArg (· * (a+b)) h]

/-- At the endpoint l/(m-1) = 16/25, raise the required constant
comparison to the 200th power. -/
private theorem density_constant :
    128*(log 27 + log 16 + log 8 + log 4) + 240*log 15 + 32*log 30 ≤
    19*log 2 + 120*log 5 + 168*log 21 + 368*log 23 + 32*log 29 := by
  have h : ((27:ℝ)*16*8*4)^128 * 15^240 * 30^32 ≤
      2^19 * 5^120 * 21^168 * (23^2)^184 * 29^32 := by norm_num
  have k := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at k
  simp only [log_pow] at k
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at k
  push_cast at k
  linarith only [k]

private theorem density_endpoint (u v t : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (ht : 1 ≤ t) (ht' : t ≤ 30/29) :
    25 * (log u + 2*log v) +
      16 * (log 27 + log (1-u) + log (1-v) + log (t-u*v) - log t - log u - log v) ≤
    25 * 0.095 * log 2 := by
  have tp : 0 < t := by linarith
  have tup : 0 < t-u*v :=
    sub_pos.mpr ((mul_lt_one_of_nonneg_of_lt_one_left hu.le hu' hv'.le).trans_le ht)
  have hu₁ := density_max 5 16 u (1-u) (by norm_num) (by norm_num)
    hu (sub_pos.mpr hu') (by ring)
  have hv₁ := density_max 15 8 v (1-v) (by norm_num) (by norm_num)
    hv (sub_pos.mpr hv') (by ring)
  have hz := density_max 1 4 (u*v/t) ((t-u*v)/t) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by rw [← add_div, add_sub_cancel, div_self tp.ne'])
  have ht₁ := log_le_log tp ht'
  rw [log_div (by positivity) (by positivity)] at ht₁
  rw [show (5:ℝ)+16=21 by norm_num] at hu₁
  rw [show (15:ℝ)+8=23 by norm_num] at hv₁
  rw [show (1:ℝ)+4=5 by norm_num, log_one, log_div (by positivity) tp.ne',
    log_div tup.ne' tp.ne', log_mul hu.ne' hv.ne'] at hz
  linarith only [density_constant,hu₁,hv₁,hz,ht₁]

/-- For fixed u, v, t the logarithm is affine in l. The two endpoints
are 0 and 16(m-1)/25. -/
private theorem density_linear (m l x y p : ℝ)
    (hl : 0 ≤ l) (hl' : 25*l ≤ 16*(m-1)) (hx : x ≤ 0) (hy : y ≤ 0)
    (h : 25*(x+2*y)+16*(p-x-y) ≤ 25*0.095*log 2) :
    l*p+(m-l-1)*x+(m+(m-l-1))*y ≤ 0.095*m*log 2 := by
  have ht : 0 ≤ log 2 := log_nonneg (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h hl,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl') (show x+2*y ≤ 0 by linarith),
    mul_le_mul_of_nonneg_right hl' ht, hy, ht]

/-- Pointwise majorant of the two outer blocks, over the whole range
1 ≤ t ≤ 30/29 needed for the uniform approximation theorem. -/
theorem density_bound (m l : ℕ) (u v t : ℝ) (hm : 96 ≤ m)
    (hl : 100*l ≤ 64*(m-1)) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 1 ≤ t) (ht' : t ≤ 30/29) :
    (27:ℝ)^l * (u^(m-l-1)*v^(m+(m-l-1))*(1-u)^l*(1-v)^l*(t-u*v)^l) ≤
      (2:ℝ)^((0.095:ℝ)*m)*t^l := by
  have tp : 0 < t := by linarith
  by_cases hl0 : l = 0
  · subst l
    simp only [pow_zero,mul_one,one_mul]
    exact (mul_le_one₀ (pow_le_one₀ hu hu') (by positivity) (pow_le_one₀ hv hv')).trans
      (one_le_rpow (by norm_num) (by positivity))
  have hw : m-l-1 ≠ 0 := by omega
  have hmw : m+(m-l-1) ≠ 0 := by omega
  have hr : 0 ≤ (2:ℝ)^((0.095:ℝ)*m)*t^l := by positivity
  rcases hu.eq_or_lt with rfl | hu
  · simpa only [zero_pow hw,zero_mul,mul_zero] using hr
  rcases hv.eq_or_lt with rfl | hv
  · simpa only [zero_pow hmw,zero_mul,mul_zero] using hr
  rcases hu'.eq_or_lt with rfl | hu'
  · simpa only [sub_self,zero_pow hl0,zero_mul,mul_zero] using hr
  rcases hv'.eq_or_lt with rfl | hv'
  · simpa only [sub_self,zero_pow hl0,zero_mul,mul_zero] using hr
  have up : 0 < 1-u := sub_pos.mpr hu'
  have vp : 0 < 1-v := sub_pos.mpr hv'
  have tup : 0 < t-u*v :=
    sub_pos.mpr ((mul_lt_one_of_nonneg_of_lt_one_left hu.le hu' hv'.le).trans_le ht)
  have hl' : 25*(l:ℝ) ≤ 16*((m:ℝ)-1) := by
    have h : 25*l ≤ 16*(m-1) := by omega
    have h' := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at h'
    exact h'
  have h := density_linear m l _ _ _ (by positivity) hl'
    (log_nonpos hu.le hu'.le) (log_nonpos hv.le hv'.le)
    (density_endpoint u v t hu hu' hv hv' ht ht')
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity)]
  simp only [log_pow]
  push_cast [Nat.cast_sub (show 1 ≤ m-l by omega), Nat.cast_sub (show l ≤ m by omega)]
  linarith only [h]

end Pade
end
