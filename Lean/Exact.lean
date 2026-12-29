import DoubleGap
import FiniteLink

/-! Theorem 4. A single bound on the signed difference treats the
unshifted case in the digit argument, the exact minimum for real shifts,
and the extended range when k ≥ 3. -/

namespace Trott

/-- If the left exponent is no larger, the first powers give the
closest approach on the negative side. This includes L = 0. -/
private theorem smaller_exponent {r s b c L m : ℕ} (hrs : r ≤ s)
    (bp : 1 ≤ b) (hbc : b ≤ c) (hm : 1 ≤ m) (hL : L ≤ m) :
    r*b^L+(s*c-r*b) ≤ s*c^m := by
  have hbase := Nat.mul_le_mul hrs hbc
  let z := b^(m-1)
  have hz : 1 ≤ z := Nat.one_le_pow _ _ bp
  calc
    _ ≤ r*b^m+(s*c-r*b)*z := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp hL))
        (Nat.le_mul_of_pos_right _ hz)
    _ = (r*b+(s*c-r*b))*z := by
        rw [add_mul, mul_assoc r b, show b*z = b^m by
          unfold z
          rw [← pow_succ', Nat.sub_add_cancel hm]]
    _ ≤ (s*c)*c^(m-1) := by
        rw [Nat.add_sub_of_le hbase]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbc _)
    _ = s*c^m := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]

/-- Below exponent 96, the ratio raised to the exponent is at most 27. -/
private theorem short_powers {m b c : ℕ} (hm : m < 96) (hx : 729*(c-b) ≤ 25*b) :
    c^m ≤ 27*b^m := by
  have hratio : 754^m ≤ 27*729^m := by
    have hp := Nat.pow_le_pow_left (by decide : 729 ≤ 754) (95-m)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 729^(95-m) by positivity)
    rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : m ≤ 95)]
    refine le_trans (Nat.mul_le_mul_left _ hp) ?_
    rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ 95)]
    decide +kernel
  have hpow := Nat.pow_le_pow_left (show 729*c ≤ 754*b by omega) m
  rw [mul_pow, mul_pow] at hpow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 729^m by positivity)
  exact hpow.trans ((Nat.mul_le_mul_right _ hratio).trans (by ring_nf; exact le_rfl))

private theorem clear_denominator {m b c s p : ℕ} (hm : 2 ≤ m) (hb : 0 < b) (hs : 0 < s)
    (h : (2:ℝ)/(b:ℝ)^(m-1) < |((c:ℝ)/b)^m-(p:ℝ)/s|) :
    2*((s:ℝ)*b) < |(s:ℝ)*c^m-(p:ℝ)*b^m| := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have sp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have eb : (b:ℝ)^m = (b:ℝ)^(m-1)*b := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  calc
    _ = (2:ℝ)/(b:ℝ)^(m-1) * ((b:ℝ)^m*s) := by
      rw [eb]
      field_simp
    _ < _ := by
      apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right h (by positivity : 0 < (b:ℝ)^m*(s:ℝ)))
      rw [← abs_of_pos (by positivity : 0 < (b:ℝ)^m*(s:ℝ)), ← abs_mul, sub_mul, div_pow]
      congr 1
      field_simp

/-- For k ≥ 29 and L > m, the weighted difference has magnitude at
least 2sb. The non-strict version is enough for the minimum. -/
private theorem large_exponents {k r s b c L m : ℕ}
    (hk : 29 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (hm : 1 ≤ m) (hL : m < L) :
    r*b^L+2*(s*b) ≤ s*c^m ∨ s*c^m+2*(s*b) ≤ r*b^L := by
  have hsize : 730 ≤ b := by
    have := Nat.pow_le_pow_left hk 2
    omega
  have hratio : 729*(c-b) ≤ 25*b := by
    by_cases h : k = 29
    · subst k
      omega
    · have hp := Nat.mul_le_mul_right k (show 30 ≤ k by omega)
      rw [← pow_two] at hp
      omega
  let p := r*b^(L-m)
  have he : p*b^m = r*b^L := by
    unfold p
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hL.le]
  rw [← he]
  by_cases hm' : 96 ≤ m
  · have hsb : s^2 ≤ b := (Nat.pow_le_pow_left hs 2).trans (by omega)
    have hd : (c-b)^2 ≤ b :=
      (Nat.pow_le_pow_left (show c-b ≤ s by omega) 2).trans hsb
    have hg := Pade.double_gap m b c s p hm' hsize (by omega) (by omega) hsb hd hratio
    rw [Int.cast_natCast] at hg
    have hw := clear_denominator (by omega : 2 ≤ m) (by omega) (by omega) hg
    by_contra! h
    apply (not_le.mpr hw)
    have h₁ : (s:ℝ)*c^m ≤ (p:ℝ)*b^m+2*(s*b) := by exact_mod_cast h.1.le
    have h₂ : (p:ℝ)*b^m ≤ (s:ℝ)*c^m+2*(s*b) := by exact_mod_cast h.2.le
    exact abs_sub_le_iff.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · right
    have hp : b ≤ p := (Nat.le_self_pow (by omega : L-m ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hr)
    have hmul : 29*s ≤ p := by
      have hsk := Nat.mul_le_mul hk hs
      rw [← pow_two] at hsk
      omega
    calc
      _ ≤ s*(27*b^m)+2*(s*b^m) := Nat.add_le_add
          (Nat.mul_le_mul_left _ (short_powers (by omega : m < 96) hratio))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.le_self_pow (by omega : m ≠ 0) _)))
      _ = 29*s*b^m := by ring
      _ ≤ p*b^m := Nat.mul_le_mul_right _ hmul

/-- The excluded open interval for all exponents, including L = 0. -/
theorem directed_spacing
    {k r s b c L m : ℕ} (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (hm : 1 ≤ m) :
    r*b^L+(s*c-r*b) ≤ s*c^m ∨ s*c^m+(s*c-r*b)+2*(k^2-(if k=2 then 1 else 0)) ≤ r*b^L := by
  by_cases hL : L ≤ m
  · exact Or.inl (smaller_exponent hrs.le (by omega) (by omega) hm hL)
  by_cases hk : k ≤ 28
  · exact Sharp.small_spacing k r s b c L m (by omega) hk hr hrs hs hb hc (by omega) hm
  have hbase : s*c-r*b ≤ s*b := by
    have h₁ := Nat.mul_le_mul hs (show c-b ≤ k by omega)
    rw [Nat.mul_sub, ← pow_two] at h₁
    have h₂ : b ≤ r*b := Nat.le_mul_of_pos_left _ hr
    omega
  have hscale : 2*(k^2-(if k=2 then 1 else 0)) ≤ s*b := by
    have := Nat.mul_le_mul_right b (show 2 ≤ s by omega)
    omega
  rcases large_exponents (by omega) hr hrs hs hb hc hm (by omega : m < L)
    with h | h
  · left; omega
  · right; omega

/-- Theorem 4 as an attained minimum on the set of shifted distances.
The proof of membership explicitly uses the exponent pair (1,1). -/
private theorem exact_spacing_at
    {k r s b c : ℕ} (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s)
    (D : ℝ) (hd : 0 ≤ D) (hD : D ≤ ((k^2-(if k=2 then 1 else 0) : ℕ) : ℝ)) :
    IsLeast {x : ℝ | ∃ L m : ℕ, 1 ≤ m ∧ x = |(r:ℝ)*b^L-s*c^m-D|}
      ((s:ℝ)*c-r*b+D) := by
  have hbase : r*b ≤ s*c := Nat.mul_le_mul hrs.le (by omega)
  constructor
  · refine ⟨1,1,le_rfl,?_⟩
    have hreal : (r:ℝ)*b ≤ s*c := by exact_mod_cast hbase
    rw [pow_one, pow_one, abs_of_nonpos (by linarith only [hreal,hd])]
    ring
  · rintro _ ⟨L,m,hm,rfl⟩
    have hdelt : ((s*c-r*b : ℕ) : ℝ) = (s:ℝ)*c-r*b := by
      rw [Nat.cast_sub hbase, Nat.cast_mul, Nat.cast_mul]
    rcases directed_spacing hr hrs hs hb hc hm (L := L) with h | h
    · have hreal : (r:ℝ)*b^L+((s*c-r*b : ℕ) : ℝ) ≤ s*c^m := by exact_mod_cast h
      rw [hdelt] at hreal
      exact le_trans (by linarith only [hreal]) (neg_le_abs _)
    · have hreal : (s:ℝ)*c^m+((s*c-r*b : ℕ) : ℝ)+2*((k^2-(if k=2 then 1 else 0) : ℕ) : ℝ) ≤ r*b^L := by
        exact_mod_cast h
      rw [hdelt] at hreal
      exact le_trans (by linarith only [hreal,hD]) (le_abs_self _)

/-- The uniform version of Theorem 4, valid including k = 2. -/
theorem exact_minimum
    {k r s b c : ℕ} (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s)
    (D : ℝ) (hd : 0 ≤ D) (hD : D ≤ (k:ℝ)^2-1) :
    IsLeast {x : ℝ | ∃ L m : ℕ, 1 ≤ m ∧ x = |(r:ℝ)*b^L-s*c^m-D|}
      ((s:ℝ)*c-r*b+D) := by
  apply exact_spacing_at hr hrs hs hb hc D hd
  have hk : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub hk] at hD
  refine le_trans hD (Nat.cast_le.mpr ?_)
  split_ifs <;> omega

/-- At every k ≥ 3 the same minimum persists up to D = k². -/
theorem exact_minimum_extended
    {k r s b c : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s)
    (D : ℝ) (hd : 0 ≤ D) (hD : D ≤ (k:ℝ)^2) :
    IsLeast {x : ℝ | ∃ L m : ℕ, 1 ≤ m ∧ x = |(r:ℝ)*b^L-s*c^m-D|}
      ((s:ℝ)*c-r*b+D) := by
  apply exact_spacing_at hr hrs hs hb hc D hd
  rw [if_neg (by omega : k ≠ 2), Nat.sub_zero, Nat.cast_pow]
  exact hD

/-- At every shift above 3 the (2,1) value beats (1,1) for bases 5,6. -/
theorem shift_obstruction (D : ℝ) (hd : 3 < D) :
    |(5:ℝ)^2 - 2*6 - D| < |(5:ℝ) - 2*6 - D| := by
  rw [abs_of_neg (by linarith : (5:ℝ) - 2*6 - D < 0)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Trott
