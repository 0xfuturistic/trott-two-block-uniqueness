import PadeBlocks

/-!
Group the retained exponents by their quotient on division by m.
After substitution each block has degree at most l in c/b and uses
at most two powers of p/s. The same multiplier clears all three.
-/
namespace Pade
open Finset

theorem group_blocks (m l : ℕ) (x : ℝ) (hl : l+1 ≤ m) :
    F (holes m l) (2*m+l) x =
      exponentBlock m l 0 (1+x) + (1+x)^m * exponentBlock m l m (1+x) +
        ((1+x)^m)^2 * exponentBlock m l (2*m) (1+x) := by
  let f := fun i => term (2*m+l) i x * wt (holes m l) i
  have block (q : ℕ) :
      ∑ j ∈ range (l+1), f (q+j) = (1+x)^q * exponentBlock m l q (1+x) := by
    rw [exponentBlock, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [f, term, pow_add, mul_assoc]
  have trim (q : ℕ) (hq : q = 0 ∨ q = m) :
      ∑ j ∈ range m, f (q+j) = (1+x)^q * exponentBlock m l q (1+x) := by
    rw [← block q]
    symm
    apply sum_subset (range_mono hl)
    intro j hj hj'
    have hlt := mem_range.mp hj
    have hg : l < j := by rw [mem_range] at hj'; omega
    have rem : (q+j)%m = j := by
      rcases hq with rfl | rfl <;> simp [Nat.mod_eq_of_lt hlt]
    simp only [f, wt_zero m l (q+j) hl (by omega) (by rwa [rem]), Int.cast_zero, mul_zero]
  have lo := trim 0 (Or.inl rfl)
  simp only [zero_add, pow_zero, one_mul] at lo
  have first : ∑ i ∈ range (2*m), f i =
      exponentBlock m l 0 (1+x) + (1+x)^m * exponentBlock m l m (1+x) := by
    rw [two_mul, sum_range_add, lo, trim m (Or.inr rfl)]
  change ∑ i ∈ range (2*m+l+1), f i = _
  rw [Nat.add_assoc, sum_range_add, first, block (2*m), Nat.mul_comm 2 m, pow_mul]

private theorem clear_block (m l b c s q a : ℕ) (p : ℤ) (x : ℝ)
    (hl : l+1 ≤ m) (hs : 1 ≤ s) (hcx : (c:ℝ) = b*(1+x)) (ha : a ≤ 2) :
    ∃ z : ℤ, ((p:ℝ)/s)^a * exponentBlock m l q (1+x) * ((b:ℝ)^l*s^2) =
      ((m-l-1).factorial:ℝ)^2 * z := by
  have coeff : ∀ i : ℕ, ∃ d : ℤ, wt (holes m l) i = ((m-l-1).factorial:ℤ)^2 * d :=
    fun i => wt_div m l i hl
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice coeff
  refine ⟨∑ j ∈ range (l+1), p^a * (s:ℤ)^(2-a) * (c:ℤ)^j * (b:ℤ)^(l-j) *
    (-1:ℤ)^(2*m+l-(q+j)) * ((2*m+l).choose (q+j):ℤ) * d (q+j), ?_⟩
  rw [exponentBlock, mul_sum, sum_mul, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  have bp : (b:ℝ)^l = (b:ℝ)^j * (b:ℝ)^(l-j) := by rw [← pow_add, Nat.add_sub_of_le hj']
  have sp : (s:ℝ)^2 = (s:ℝ)^a * (s:ℝ)^(2-a) := by rw [← pow_add, Nat.add_sub_of_le ha]
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [hd]
  push_cast
  rw [hcx, mul_pow, div_pow, bp, sp]
  field_simp

theorem clear_denominators (m l b c s : ℕ) (p : ℤ) (x : ℝ) (hl : l+1 ≤ m) (hs : 1 ≤ s)
    (hcx : (c:ℝ) = b*(1+x)) :
    ∃ z : ℤ, (exponentBlock m l 0 (1+x) + ((p:ℝ)/s) * exponentBlock m l m (1+x) +
      ((p:ℝ)/s)^2 * exponentBlock m l (2*m) (1+x)) * ((b:ℝ)^l*s^2) =
        ((m-l-1).factorial:ℝ)^2 * z := by
  obtain ⟨z₀, h₀⟩ := clear_block m l b c s 0 0 p x hl hs hcx (by omega)
  obtain ⟨z₁, h₁⟩ := clear_block m l b c s m 1 p x hl hs hcx (by omega)
  obtain ⟨z₂, h₂⟩ := clear_block m l b c s (2*m) 2 p x hl hs hcx le_rfl
  rw [pow_zero, one_mul] at h₀
  rw [pow_one] at h₁
  exact ⟨z₀+z₁+z₂, by rw [add_mul, add_mul, h₀, h₁, h₂, Int.cast_add, Int.cast_add,
    mul_add, mul_add]⟩

end Pade
