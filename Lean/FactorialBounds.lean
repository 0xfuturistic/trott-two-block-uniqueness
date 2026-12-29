import Interpolation
import Mathlib.Data.Nat.Choose.Central

/-!
Two factorial estimates for the three-block polynomial. Both inductions
take place in the natural numbers, before passing to the real coefficients.
-/
namespace Pade

/-- After w = 21 the ratio of successive central binomial coefficients
is bounded by four, so the factor of eight persists. -/
private theorem central_choose_bound (w : ℕ) (hw : 21 ≤ w) :
    8 * Nat.centralBinom w ≤ 4^w := by
  induction w, hw using Nat.le_induction with
  | base =>
    rw [Nat.centralBinom, Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  | succ w _ ih =>
    have step : Nat.centralBinom (w+1) ≤ 4 * Nat.centralBinom w := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos w)
      rw [Nat.succ_mul_centralBinom_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]
    omega

theorem factorial_bound (E w : ℕ) (h : 2*w ≤ E) (hw : 21 ≤ w) :
    (E.descFactorial (2*w):ℝ) ≤ ((7:ℝ)^E / (8*5^(E-2*w))) * (Nat.factorial w:ℝ)^2 := by
  have hc : 8 * ((2*w).choose w : ℝ) ≤ (2:ℝ)^(2*w) := by
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    have hn := central_choose_bound w hw
    rw [Nat.centralBinom] at hn
    exact_mod_cast hn
  have hid : ((2*w).choose w:ℝ) * (w.factorial:ℝ)^2 = ((2*w).factorial:ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (show w ≤ 2*w by omega)
    rw [show 2*w-w=w by omega, mul_assoc, ← pow_two] at hh
    exact_mod_cast hh
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← hid, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 8 * ((2*w).choose w:ℝ) * (5^(E-2*w) * (E.choose (2*w):ℝ)) := by ring
    _ ≤ 2^(2*w) * (5^(E-2*w) * (E.choose (2*w):ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (7:ℝ)^E := by
      rw [← mul_assoc, show (7:ℝ) = 2+5 by norm_num]
      exact weighted_choose E (2*w) h 2 5 (by norm_num) (by norm_num)

/-- A bound for the central trinomial term of (x+y+z)^(3l). -/
private theorem trinomial (l : ℕ) :
    (3*l).factorial * (2*l+1) ≤ 27^l * l.factorial^3 := by
  induction l with
  | zero => decide
  | succ l ih =>
    have step : (3*l+1)*(3*l+2)*(2*l+3) ≤ 9*(l+1)^2*(2*l+1) := by nlinarith
    calc
      _ = (3*l).factorial * (3*(l+1)) * ((3*l+1)*(3*l+2)*(2*l+3)) := by
        rw [show 3*l.succ = 3*l+2+1 by omega, Nat.factorial_succ,
          Nat.factorial_succ (3*l+1), Nat.factorial_succ (3*l)]
        ring
      _ ≤ (3*l).factorial * (3*(l+1)) * (9*(l+1)^2*(2*l+1)) :=
        Nat.mul_le_mul_left _ step
      _ = ((3*l).factorial * (2*l+1)) * (27*(l+1)^3) := by ring
      _ ≤ 27^l * l.factorial^3 * (27*(l+1)^3) := Nat.mul_le_mul_right _ ih
      _ = 27^l.succ * l.succ.factorial^3 := by rw [pow_succ 27 l, Nat.factorial_succ]; ring

private theorem outer_nat (m l : ℕ) (h : 3*l+2 ≤ 2*m) :
    (3*l+2).factorial ≤ 3*m*27^l * l.factorial^3 := by
  have edge : (3*l+1)*(3*l+2) ≤ 3*m*(2*l+1) :=
    (Nat.mul_le_mul_left (3*l+1) h).trans (by nlinarith)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*l+1 by omega)
  calc
    _ = ((3*l).factorial * (2*l+1)) * ((3*l+1)*(3*l+2)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ (3*l)]
      ring
    _ ≤ (27^l * l.factorial^3) * (3*m*(2*l+1)) := Nat.mul_le_mul (trinomial l) edge
    _ = _ := by ring

theorem outer_factor (m l : ℕ) (hm : 96 ≤ m) (hl : 100*l ≤ 64*(m-1)) :
    ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*27^l) := by
  apply (div_le_iff₀ (by positivity)).mpr
  suffices (2*m+l).factorial ≤ (2*m+l).descFactorial (2*(m-l-1)) * (3*m*27^l) *
      l.factorial^3 by exact_mod_cast this
  rw [← Nat.factorial_mul_descFactorial (by omega : 2*(m-l-1) ≤ 2*m+l),
    show 2*m+l-2*(m-l-1) = 3*l+2 by omega, Nat.mul_comm, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (outer_nat m l (by omega))

end Pade
