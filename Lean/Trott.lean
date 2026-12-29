import Uniqueness

/-!
Sharpness of the number of continued-fraction blocks in Trott.two_blocks_unique.
In bases 2 and 3, every irrational in (1/2, 2/3) passes the first-block test.
-/

namespace Trott
open OMA.S_arxiv_2108_03664

/-- The domain of Two, with agreement required only at the first block. -/
def OneBlock (b : ℕ) (x : ℝ) : Prop :=
  2 ≤ b ∧ 0 < x ∧ x < 1 ∧ Irrational x ∧ agrees b x 1

/-- The first partial quotient and both leading positional digits are 1. -/
theorem one_block_overlap {x : ℝ} (hi : Irrational x)
    (hl : 1 / 2 < x) (hu : x < 2 / 3) : OneBlock 2 x ∧ OneBlock 3 x := by
  have hx : 0 < x := by linarith
  have hx' : x < 1 := by linarith
  have hz : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.le, hx'⟩
  have hi₁ : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hx'
  have hi₂ : x⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ hx).mpr (by linarith)
  have hfloor : ⌊x⁻¹⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hf : first x = 1 := by
    simp [first, continuedDigit, completeQuotientStep, hz, hfloor]
  have aux (b : ℕ) (hb : 2 ≤ b) (h : ⌊x * b⌋ = 1) : OneBlock b x := by
    refine ⟨hb, hx, hx', hi, ?_⟩
    have hp : positionalDigit b x 0 = 1 := by simp [positionalDigit, hz, h]
    have he : concatenatedPrefix b x 1 = [1] := by
      rw [first_list, hf, Nat.digits_of_lt b 1 one_ne_zero hb, List.reverse_singleton]
    simp [agrees, he, List.ofFn_succ, hp]
  exact ⟨aux 2 le_rfl (Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)),
    aux 3 (by decide) (Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith))⟩

/-- An explicit witness shared by the two first-block tests. -/
theorem one_block_example : OneBlock 2 (2 - √2) ∧ OneBlock 3 (2 - √2) := by
  have hi : Irrational (2 - √2) := by simpa using irrational_sqrt_two.natCast_sub 2
  have hs : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg 2
  apply one_block_overlap hi <;> nlinarith

theorem one_block_not_unique : ∃ x : ℝ, OneBlock 2 x ∧ OneBlock 3 x :=
  ⟨2 - √2, one_block_example⟩

end Trott

-- Match the exact quantifiers and hypotheses of the upstream question.
theorem Trott.original_solution : OMA.S_arxiv_2108_03664.OriginalQuestion := Trott.disjoint
