import Interpolation

/-!
Degree choice for the three-block approximation with b ≥ 730.
Write B = log₂ b and X = −log₂ x. The degree l is the largest integer
with (3l+2)X ≤ 0.958 Bm. The two bounds below control the denominator
after substitution and the error from the two outer groups.
-/

namespace Pade
open Real

/-- At the least exponent, a quadratic in B and X is already negative.
Products of the four domain inequalities certify this uniformly. -/
private theorem degree_endpoint (B X m : ℝ) (hb : 9.5 ≤ B) (hx : 4.86 ≤ X)
    (hl : X ≤ B) (hu : B ≤ 2*X) (hm : 96 ≤ m) :
    X*(1.04 - 2*B + 9*X) + m*(17.148*X - 0.958*B*(3*X-B+4.252)) < 0 := by
  let R := X*(1.04 - 2*B + 9*X)
  let K := 17.148*X - 0.958*B*(3*X-B+4.252)
  have hr : 0 ≤ R := mul_nonneg (by linarith) (by linarith)
  have he : R + 96*K < 0 := by
    unfold R K
    linarith only [hx, hu, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hx)]
  have hk : K < 0 := by linarith only [he,hr]
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonpos_right hm hk.le) R) he

private theorem choose_degree (m B X : ℝ) (hm : 96 ≤ m) (hb : 9.5 ≤ B)
    (hx : 4.86 ≤ X) (hl : X ≤ B) (hu : B ≤ 2*X) :
    ∃ l : ℕ, (l:ℝ)+1 ≤ m ∧ 100*(l:ℝ) ≤ 64*(m-1) ∧ 21 ≤ m-l-1 ∧
      1 + (2*m+l)*2.808 - 3 - (3*(l:ℝ)+2)*2.32 + (m-l-1)/10 +
        ((l:ℝ)+1)*B - (3*(l:ℝ)+2)*X < 0 ∧
      0.115*m + (m+l)*0.05 + 0.095*m - (m-1)*B + (3*(l:ℝ)+2)*X < 0 := by
  let y := (0.958*B*m-2*X)/(3*X)
  let l := ⌊y⌋₊
  have hp : 0 < 3*X := by linarith
  have mp : 0 ≤ m := by linarith
  have hpos : 0 ≤ y := div_nonneg
    (by linarith only [hl,hb,mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ B)]) hp.le
  have lo : (3*(l:ℝ)+2)*X ≤ 0.958*B*m := by
    have e := (le_div_iff₀ hp).mp (Nat.floor_le hpos)
    unfold l y
    linarith only [e]
  have hi : 0.958*B*m < (3*(l:ℝ)+5)*X := by
    have e := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one y)
    unfold l
    linarith only [e]
  have cap : 3*(l:ℝ)+2 ≤ 1.916*m := by
    apply le_of_mul_le_mul_right _ (show 0 < X by linarith)
    linarith only [lo,mul_le_mul_of_nonneg_right hu mp]
  refine ⟨l, by linarith, by linarith, by linarith, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ hp.le
    have gap := mul_lt_mul_of_pos_right hi (show 0 < 3*X-B+4.252 by linarith)
    linarith only [gap, degree_endpoint B X m hb hx hl hu hm]
  · linarith only [lo,cap,hb,hm,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hm)]

/-- Bound log₂(18m) by the tangent line at m = 96. -/
private theorem log18_bound (m : ℝ) (hm : 96 ≤ m) :
    log (18*m) ≤ 0.115*m*log 2 := by
  have mp : 0 < m := by linarith
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (18*m)/1728)
  rw [log_div (by positivity) (by positivity)] at ht
  have h := log_le_log (by norm_num : (0:ℝ) < 1728) (by norm_num : (1728:ℝ) ≤ 2^11)
  rw [log_pow, Nat.cast_ofNat] at h
  linarith only [h,ht,hm,log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_gt_d9.le mp.le]

private theorem log_constants :
    log 7 ≤ 2.808*log 2 ∧ 2.32*log 2 ≤ log 5 ∧ log 8 = 3*log 2 := by
  have h₁ := log_le_log (by positivity : 0 < (7:ℝ)^52)
    (by norm_num : (7:ℝ)^52 ≤ 2^146)
  have h₂ := log_le_log (by positivity : (0:ℝ) < 2^58)
    (by norm_num : (2:ℝ)^58 ≤ 5^25)
  rw [log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h₁ h₂
  refine ⟨by linarith only [h₁, log_two_gt_d9], by linarith only [h₂], ?_⟩
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow, Nat.cast_ofNat]

private theorem log_lower_bounds {b x : ℝ} (hb : 730 ≤ b) (hx : 0 < x)
    (hx' : x ≤ 25/729) :
    9.5 * log 2 ≤ log b ∧ 4.86 * log 2 ≤ -log x ∧ log (1+x) ≤ 0.05 * log 2 := by
  have bp : 0 < b := by linarith
  have b2 : (2:ℝ)^19 ≤ b^2 := by nlinarith only [hb]
  have h := log_le_log (by positivity) b2
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  have hs := log_le_log hx hx'
  rw [log_div (by positivity) (by positivity)] at hs
  have hw := log_le_log (by positivity : 0 < (2:ℝ)^243 * 25^50)
    (by norm_num : (2:ℝ)^243 * 25^50 ≤ 729^50)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_ofNat,Nat.cast_ofNat] at hw
  refine ⟨by linarith only [h], by linarith only [hw,hs], ?_⟩
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+x), hx', log_two_gt_d9]

/-- Choose a degree controlling the denominator and the two outer blocks. -/
theorem degree_estimates (m : ℕ) (b x s : ℝ) (hm : 96 ≤ m) (hb : 730 ≤ b)
    (hs : 1 ≤ s) (hsb : s^2 ≤ b) (hx : 0 < x) (hxb : b*x^2 ≤ 1) (hl : 1 ≤ b*x)
    (hx' : x ≤ 25/729) :
    ∃ l : ℕ, l+1 ≤ m ∧ 100*l ≤ 64*(m-1) ∧ 21 ≤ m-l-1 ∧
      ((7:ℝ)^(2*m+l)/(8*5^(3*l+2))) * x^(3*l+2) * (1+x)^(2*(m-l-1)) * (b^l*s^2) < 1/2 ∧
      18*(m:ℝ)*(1/b^(m-1))*(1+x)^(m+l)*(2:ℝ)^((0.095:ℝ)*m) < x^(3*l+2) := by
  have bp : 0 < b := by linarith
  have sp : 0 < s := by linarith
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have lp : 0 < log 2 := by linarith only [log_two_gt_d9]
  obtain ⟨hb',hx₀,ht⟩ := log_lower_bounds hb hx hx'
  have lh : log b + 2*log x ≤ 0 := by
    have h := log_le_log (by positivity : 0 < b*x^2) hxb
    rwa [log_mul bp.ne' (by positivity), log_pow, Nat.cast_ofNat, log_one] at h
  have ll : 0 ≤ log b + log x := by rwa [← log_mul bp.ne' hx.ne', log_nonneg_iff (by positivity)]
  let B := log b / log 2
  let X := -log x / log 2
  have eb : B * log 2 = log b := div_mul_cancel₀ _ lp.ne'
  have ex : X * log 2 = -log x := div_mul_cancel₀ _ lp.ne'
  obtain ⟨l,hlt,hcap,hw,hu,hd⟩ := choose_degree m B X (by exact_mod_cast hm)
    (by apply le_of_mul_le_mul_right _ lp; linarith only [hb',eb])
    (by apply le_of_mul_le_mul_right _ lp; linarith only [hx₀,ex])
    (by apply le_of_mul_le_mul_right _ lp; linarith only [ll,eb,ex])
    (by apply le_of_mul_le_mul_right _ lp; linarith only [lh,eb,ex])
  have hm' : l+1 ≤ m := by exact_mod_cast hlt
  have hw' : 21 ≤ m-l-1 := by
    have h : 21 + l + 1 ≤ m := by
      exact_mod_cast (show 21 + (l:ℝ) + 1 ≤ m by linarith only [hw])
    omega
  have hc : 100*l ≤ 64*(m-1) := by
    have h : 100*l+64 ≤ 64*m := by
      exact_mod_cast (show 100*(l:ℝ)+64 ≤ 64*m by linarith only [hcap])
    omega
  refine ⟨l,hm',hc,hw',?_,?_⟩
  · have hup := mul_neg_of_neg_of_pos hu lp
    rw [sub_mul _ _ (log 2), add_mul _ _ (log 2),mul_assoc _ B,mul_assoc _ X,eb,ex] at hup
    have hsb' := log_le_log (by positivity : 0 < s^2) hsb
    rw [log_pow, Nat.cast_ofNat] at hsb'
    obtain ⟨h7,h5,h8⟩ := log_constants
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_one,h8,
      log_pow,log_pow,log_pow,log_pow,log_pow,log_pow]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ m-l),Nat.cast_sub (by omega : l ≤ m),Nat.cast_one]
    linarith only [hup,hsb',
      mul_le_mul_of_nonneg_left h7 (by positivity : (0:ℝ) ≤ 2*(m:ℝ)+l),
      mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 3*(l:ℝ)+2),
      mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2*((m:ℝ)-l-1) by linarith only [hw])]
  · have hlo := mul_neg_of_neg_of_pos hd lp
    rw [add_mul _ _ (log 2),sub_mul _ _ (log 2),mul_assoc _ B,mul_assoc _ X,eb,ex] at hlo
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_one,log_pow,log_pow,log_pow, Real.log_rpow (by positivity)]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    linarith only [hlo,log18_bound m (by exact_mod_cast hm),
      mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (m:ℝ)+l)]

end Pade
