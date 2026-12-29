import PadeBlocks

/-!
The two outer coefficient blocks are mirror images. Their signs agree:
to the left, each of the two omitted segments contributes (-1)^w.
The factorial ratios common to the blocks give two beta moments.
-/

namespace Pade

private lemma segment_step (a w i : ℕ) :
    (wt (seg a (w+1)) i : ℝ) = ((i:ℝ) - a) * wt (seg (a-1) w) i := by
  simp [seg_succ, wt]

private lemma left_segment (a w i : ℕ) (h : i+w ≤ a) :
    (wt (seg a w) i : ℝ) = (-1:ℝ)^w * (a-i).descFactorial w := by
  induction w generalizing a with
  | zero => simp [seg, wt]
  | succ w ih =>
    rw [segment_step, ih (a-1) (by omega), show a-i = (a-1-i)+1 by omega,
      desc_id, Nat.cast_mul, show a-1-i+1 = a-i by omega, Nat.cast_sub (by omega), pow_succ]
    ring

private lemma right_segment (a w i : ℕ) (ha : w ≤ a) (hi : a < i) :
    (wt (seg a w) i : ℝ) = ((i+w-a-1).descFactorial w : ℝ) := by
  induction w generalizing a with
  | zero => simp [seg, wt]
  | succ w ih =>
    rw [segment_step, ih (a-1) (by omega) (by omega), Nat.descFactorial_succ,
      show i+w.succ-a-1-w = i-a by omega, show i+w.succ-a-1 = i+w-(a-1)-1 by omega,
      Nat.cast_mul, Nat.cast_sub hi.le]

private lemma holes_prod (m l i : ℕ) :
    (wt (holes m l) i : ℝ) =
      (wt (seg (2*m-1) (m-l-1)) i : ℝ) * wt (seg (m-1) (m-l-1)) i := by
  simp [holes, wt]

private lemma choose_real {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / (b.factorial * ((a-b).factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma falling_real {a w : ℕ} (h : w ≤ a) :
    (a.descFactorial w : ℝ) = (a.factorial : ℝ) / (a-w).factorial := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

private lemma outer_coeff (m l j : ℕ) (hl : l+1 ≤ m) (hj : j ≤ l) :
    ((2*m+l).choose (l-j) : ℝ) * ((m-l-1+j).descFactorial (m-l-1) : ℝ) *
      (m+(m-l-1)+j).descFactorial (m-l-1) =
    ((2*m+l).factorial : ℝ) / (l.factorial : ℝ)^3 * (l.choose j : ℝ) *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l := by
  rw [choose_real (by omega : l-j ≤ 2*m+l), choose_real hj, falling_real (by omega),
    falling_real (by omega), moment, moment,
    show 2*m+l-(l-j) = 2*m+j by omega, show m-l-1+j-(m-l-1) = j by omega,
    show m+(m-l-1)+j-(m-l-1) = m+j by omega, show m-l-1+j+l+1 = m+j by omega,
    show m+(m-l-1)+j+l+1 = 2*m+j by omega]
  field_simp

theorem left_coeff (m l j : ℕ) (hl : l+1 ≤ m) (hj : j ≤ l) :
    ((2*m+l).choose (l-j) : ℝ) * (wt (holes m l) (l-j) : ℝ) =
    ((2*m+l).factorial : ℝ) / (l.factorial : ℝ)^3 * (l.choose j : ℝ) *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l := by
  rw [← outer_coeff m l j hl hj, holes_prod, left_segment _ _ _ (by omega),
    left_segment _ _ _ (by omega), show 2*m-1-(l-j) = m+(m-l-1)+j by omega,
    show m-1-(l-j) = m-l-1+j by omega, mul_mul_mul_comm ((-1:ℝ)^(m-l-1)),
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_comm _ (↑((m-l-1+j).descFactorial (m-l-1)):ℝ),
    ← mul_assoc]

theorem right_coeff (m l j : ℕ) (hl : l+1 ≤ m) (hj : j ≤ l) :
    ((2*m+l).choose (2*m+j) : ℝ) * (wt (holes m l) (2*m+j) : ℝ) =
    ((2*m+l).factorial : ℝ) / (l.factorial : ℝ)^3 * (l.choose j : ℝ) *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l := by
  rw [← outer_coeff m l j hl hj, holes_prod, right_segment _ _ _ (by omega) (by omega),
    right_segment _ _ _ (by omega) (by omega),
    show 2*m+j+(m-l-1)-(2*m-1)-1 = m-l-1+j by omega,
    show 2*m+j+(m-l-1)-(m-1)-1 = m+(m-l-1)+j by omega,
    Nat.choose_symm_of_eq_add (by omega : 2*m+l = 2*m+j + (l-j)), ← mul_assoc]

end Pade
