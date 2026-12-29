import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The frequency in §2. Reindex a = i + 1. The combinatorial count in the
paper is the sum of binomial coefficients below. Its first-order error
comes entirely from replacing integer interval lengths by real lengths.
-/
namespace Trott.Frequency
open Filter Real Finset Topology
open scoped Asymptotics

/-- Number of offsets in (k/(i+2), k/(i+1)]. -/
def D (k i : ℕ) : ℕ := k / (i+1) - k / (i+2)

/-- The number of unordered pairs in the same quotient class.
    Entries above k contribute zero. -/
def count (k : ℕ) : ℕ := ∑ i ∈ range k, (D k i).choose 2

private noncomputable def width (i : ℕ) : ℝ :=
  1 / ((i:ℝ)+1) - 1 / ((i:ℝ)+2)

private theorem width_pos (i : ℕ) : 0 ≤ width i := by
  apply sub_nonneg.mpr
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

private theorem sum_width : HasSum width 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg width_pos]
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  let f (i : ℕ) := 1 / ((i:ℝ)+1)
  have he (i : ℕ) : width i = f i - f (i+1) := by
    unfold width f
    push_cast
    ring
  simp_rw [he, sum_range_sub']
  simp [f]

private theorem sum_sq : HasSum (fun i => (width i)^2) (π^2 / 3 - 3) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have h2 := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have h := (h1.add h2).sub (sum_width.mul_left 2)
  have he : π^2 / 6 - ∑ i ∈ range 1, (1:ℝ) / (i:ℝ)^2 +
      (π^2 / 6 - ∑ i ∈ range 2, (1:ℝ) / (i:ℝ)^2) - 2*1 = π^2/3 - 3 := by
    norm_num [sum_range_succ]
    ring
  rw [he] at h
  apply h.congr_fun
  intro i
  unfold width
  push_cast
  field_simp
  ring

private theorem sum_D (k : ℕ) : HasSum (fun i => (D k i:ℝ)) (k:ℝ) := by
  let f (i : ℕ) := (↑(k / (i+1)):ℝ)
  have he (i : ℕ) : (D k i:ℝ) = f i - f (i+1) :=
    Nat.cast_sub (Nat.div_le_div_left (by omega) (by omega))
  have hz : Tendsto f atTop (𝓝 0) := by
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop k] with i hi
    simp [f, Nat.div_eq_of_lt (by omega : k < i+1)]
  rw [hasSum_iff_tendsto_nat_of_nonneg (by intro i; positivity)]
  have h := (tendsto_const_nhds (x := (k:ℝ))).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  simp_rw [he, sum_range_sub']
  simp [f]

private theorem upper (k i : ℕ) (hi : 0 < i) :
    (k:ℝ) / i < (↑(k/i):ℝ) + 1 := by
  apply (div_lt_iff₀ (by exact_mod_cast hi : (0:ℝ) < i)).mpr
  exact_mod_cast (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self (k/i))

private theorem deviation (k i : ℕ) : |(D k i:ℝ) - (k:ℝ)*width i| ≤ 1 := by
  have h1 : (↑(k / (i+1)):ℝ) ≤ (k:ℝ) / (↑(i+1):ℝ) := Nat.cast_div_le
  have h2 : (↑(k / (i+2)):ℝ) ≤ (k:ℝ) / (↑(i+2):ℝ) := Nat.cast_div_le
  have h3 := upper k (i+1) (by omega)
  have h4 := upper k (i+2) (by omega)
  unfold D width
  rw [Nat.cast_sub (Nat.div_le_div_left (by omega : i+1 ≤ i+2) (by omega)),
    mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  push_cast at h1 h2 h3 h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem twice_choose (n : ℕ) :
    2 * (↑(n.choose 2) : ℝ) = (n:ℝ)^2 - n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    push_cast
    linarith

private theorem sq_deviation (k i : ℕ) :
    |(D k i:ℝ)^2 - (k:ℝ)^2 * width i ^2| ≤ (D k i:ℝ) + (k:ℝ)*width i := by
  rw [← mul_pow, sq_sub_sq, abs_mul]
  have hw := width_pos i
  rw [abs_of_nonneg (by positivity : 0 ≤ (D k i:ℝ) + (k:ℝ)*width i)]
  exact mul_le_of_le_one_right (by positivity) (deviation k i)

private theorem sum_D_sq (k : ℕ) :
    HasSum (fun i => (D k i:ℝ)^2) (2 * (count k:ℝ) + k) := by
  have hc : HasSum (fun i => (↑((D k i).choose 2):ℝ)) (count k:ℝ) := by
    unfold count
    rw [Nat.cast_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hik : k ≤ i := le_of_not_gt (fun h => hi (mem_range.mpr h))
    simp [D, Nat.div_eq_of_lt (by omega : k < i+1)]
  apply ((hc.mul_left 2).add (sum_D k)).congr_fun
  intro i
  rw [twice_choose]
  ring

/-- A uniform error bound for the unordered-pair count, valid even for k = 0. -/
theorem count_error (k : ℕ) :
    |(count k:ℝ) - (π^2/6 - 3/2)*(k:ℝ)^2| ≤ (3/2)*(k:ℝ) := by
  have hn := (sum_D k).add (sum_width.mul_left (k:ℝ))
  have hd := (sum_D_sq k).sub (sum_sq.mul_left ((k:ℝ)^2))
  have hu := hasSum_le (fun i => (abs_le.mp (sq_deviation k i)).2) hd hn
  have hl := hasSum_le (fun i => (abs_le.mp (sq_deviation k i)).1) hn.neg hd
  have h0 : (0:ℝ) ≤ k := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The order term of the formula in §2. -/
theorem count_asymptotic :
    (fun k : ℕ => (count k:ℝ) - (π^2/6 - 3/2)*(k:ℝ)^2)
      =O[atTop] (fun k : ℕ => (k:ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3/2, ?_⟩
  filter_upwards with k
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ))]
  exact count_error k

private theorem normalized :
    Tendsto (fun k : ℕ => 2 * (count k:ℝ)/(k:ℝ)^2) atTop (𝓝 (π^2/3 - 3)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 3
  have hl := (tendsto_const_nhds (x := π^2/3 - 3)).sub ht
  have hu := (tendsto_const_nhds (x := π^2/3 - 3)).add ht
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    have h := (abs_le.mp (count_error k)).1
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    have h := (abs_le.mp (count_error k)).2
    field_simp
    linarith

/-- Limiting share among all unordered pairs in the k-base interval. -/
theorem limiting_proportion :
    Tendsto (fun k : ℕ => (count k:ℝ) / (↑(k.choose 2):ℝ)) atTop (𝓝 (π^2/3 - 3)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hd := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hd
  have h := normalized.div hd one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  simp only [Pi.div_apply]
  rw [div_div]
  have he : (k:ℝ)^2 * (1 - 1/(k:ℝ)) = 2 * (↑(k.choose 2):ℝ) := by
    rw [twice_choose]
    field_simp
  rw [he, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end Trott.Frequency
