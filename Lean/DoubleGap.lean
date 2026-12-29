import DegreeChoice
import OuterBlocks
import Grouping
import FactorialBounds

/-!
Theorem 5 of “Two-block uniqueness for Trott numbers”.

The same degree and coefficient estimates as in the original Lean
development suffice. A substitution with ε ≤ 1/4 and U ≥ 1 satisfies
|V| ≤ 5U/4. Thus the two outer groups cost at most 9/4 in units of
U times the coefficient bound, while the error from the full remainder
costs at most one quarter of that remainder. This changes the sufficient
condition on the product εUK from 6εUK < X to 3εUK < X.

The earlier bound with numerator 1 follows immediately from this estimate.
-/

noncomputable section
namespace Pade

/-- Eliminate the middle coefficient G before estimating the substitution error.
A perturbation of size less than the positive value P cannot move P*T to an
integer multiple of W when P*T lies strictly below W/2. -/
private theorem substitution_error (A G C U V ε D X W T K : ℝ) (z : ℤ)
    (hU : 1 ≤ U) (hv : |U-V| ≤ ε) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hd : 0 < D) (hx : 0 < X) (hw : 0 < W) (ht : 0 < T) (hk : 0 ≤ K)
    (ha : |A| ≤ D*K) (hc : |C| ≤ D*K)
    (hl : D*X ≤ A+U*G+U^2*C) (hh : (A+U*G+U^2*C)*T < W/2)
    (err : 3*ε*U*K < X) (hz : (A+V*G+V^2*C)*T = W*z) : False := by
  let P := A+U*G+U^2*C
  let Q := A+V*G+V^2*C
  change D*X ≤ P at hl
  change P*T < W/2 at hh
  change Q*T = W*z at hz
  have hp : 0 < P := (mul_pos hd hx).trans_le hl
  have hu : 0 < U := by linarith only [hU]
  have hV : |V| ≤ 5*U/4 := by
    obtain ⟨hl',hu'⟩ := abs_le.mp hv
    exact abs_le.mpr ⟨by linarith only [hu',hU,he'], by linarith only [hl',hU,he']⟩
  have elimG : U*(Q-P) = (V-U)*(P-A+U*V*C) := by
    unfold P Q
    ring
  have bound : |P-A+U*V*C| ≤ P + (9/4)*U^2*(D*K) := by
    calc
      _ ≤ |P-A| + |U*V*C| := abs_add_le _ _
      _ ≤ |P| + |A| + |U*V*C| := add_le_add_left (abs_sub _ _) _
      _ ≤ P + D*K + U*(5*U/4)*(D*K) := by
        rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hu]
        gcongr
      _ ≤ _ := by
        have hsq : 1 ≤ U^2 := one_le_pow₀ hU
        linarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg hd.le hk)]
  have loss : ε*(P + (9/4)*U^2*(D*K)) < U*P := by
    linarith only [mul_lt_mul_of_pos_left err (mul_pos hu hd),
      mul_le_mul_of_nonneg_right he' hp.le, mul_le_mul_of_nonneg_right hU hp.le,
      mul_le_mul_of_nonneg_left hl hu.le]
  have close : |Q-P| < P := by
    apply lt_of_mul_lt_mul_left _ hu.le
    calc
      U*|Q-P| = |U*(Q-P)| := by rw [abs_mul,abs_of_pos hu]
      _ = |U-V| * |P-A+U*V*C| := by rw [elimG,abs_mul,abs_sub_comm V U]
      _ ≤ ε*(P + (9/4)*U^2*(D*K)) := mul_le_mul hv bound (abs_nonneg _) he.le
      _ < U*P := loss
  obtain ⟨hlo,hhi⟩ := abs_lt.mp close
  have hq : 0 < Q := by linarith only [hlo]
  have hq' := mul_lt_mul_of_pos_right (show Q < 2*P by linarith only [hhi]) ht
  have hz0 : (0:ℝ) < z := pos_of_mul_pos_right (hz ▸ mul_pos hq ht) hw.le
  have hz1 : (z:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith only [hz,hq',hh]
  have : 0 < z := by exact_mod_cast hz0
  have : z < 1 := by exact_mod_cast hz1
  omega

private theorem ratio_bounds (b c : ℕ) (hb : 730 ≤ b) (hbc : b < c)
    (hd : (c-b)^2 ≤ b) (hx : 729*(c-b) ≤ 25*b) :
    ∃ x : ℝ, (c:ℝ)=b*(1+x) ∧ 0 < x ∧ (b:ℝ)*x^2 ≤ 1 ∧ x ≤ 25/729 ∧ 1 ≤ (b:ℝ)*x := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  let d := ((c-b:ℕ):ℝ)
  have dp : 0 < d := Nat.cast_pos.mpr (by omega)
  have ds : d^2 ≤ (b:ℝ) := by
    unfold d
    exact_mod_cast hd
  refine ⟨d/b,?_,div_pos dp bp,?_,?_,?_⟩
  · rw [mul_add,mul_one,mul_div_cancel₀ _ bp.ne',show d = (c:ℝ)-b from Nat.cast_sub hbc.le]
    ring
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul,pow_two (b:ℝ)]
    exact mul_le_mul_of_nonneg_left ds bp.le
  · rw [div_le_div_iff₀ bp (by norm_num : (0:ℝ) < 729),mul_comm d]
    unfold d
    exact_mod_cast hx
  · rw [mul_div_cancel₀ _ bp.ne']
    unfold d
    exact_mod_cast (show 1 ≤ c-b by omega)

private theorem error_le_quarter (m b : ℕ) (hm : 96 ≤ m) (hb : 730 ≤ b) :
    (2:ℝ)/(b:ℝ)^(m-1) ≤ 1/4 := by
  have h : 8 ≤ b^(m-1) :=
    (show 8 ≤ b by omega).trans (Nat.le_self_pow (by omega : m-1 ≠ 0) _)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num
  exact_mod_cast h

set_option maxHeartbeats 1200000 in
/-- The increment and denominator can range independently up to √b. -/
theorem double_gap :
    ∀ (m b c s : ℕ) (p : ℤ), 96 ≤ m → 730 ≤ b → b < c → 1 ≤ s →
      s^2 ≤ b → (c-b)^2 ≤ b → 729*(c-b) ≤ 25*b →
      (2:ℝ)/(b:ℝ)^(m-1) < |((c:ℝ)/b)^m-(p:ℝ)/s| := by
  intro m b c s p hm hb hbc hs hsb hd hx
  obtain ⟨x,hcx,hxp,hxb,hx',hl⟩ := ratio_bounds b c hb hbc hd hx
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have sp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨l,hlt,hdeg,hw,hsize,herr⟩ := degree_estimates m b x s hm (by exact_mod_cast hb)
    (by exact_mod_cast hs) (by exact_mod_cast hsb) hxp hxb hl hx'
  have hc := factorial_bound (2*m+l) (m-l-1) (by omega) hw
  rw [show 2*m+l-2*(m-l-1)=3*l+2 by omega] at hc
  have ht : 1 ≤ 1+x := by linarith
  obtain ⟨left,right⟩ := outer_block_bounds m l (1+x) hm hdeg ht (by linarith)
    (outer_factor m l hm hdeg)
  have hF := holes_estimate m l x hxp hlt
  rw [group_blocks m l x hlt] at hF
  obtain ⟨z,hz⟩ := clear_denominators m l b c s p x hlt hs hcx
  by_contra! h
  rw [hcx, mul_div_cancel_left₀ _ bp.ne'] at h
  let D := ((2*m+l).descFactorial (2*(m-l-1)):ℝ)
  let W := (Nat.factorial (m-l-1):ℝ)^2
  let T := (b:ℝ)^l * (s:ℝ)^2
  let R := (7:ℝ)^(2*m+l)/(8*5^(3*l+2))
  have Dp : 0 < D := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have Wp : 0 < W := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 2
  have Tp : 0 < T := by unfold T; positivity
  refine substitution_error _ _ _ _ _ _ D _ W T _ z (one_le_pow₀ ht) h
    (by positivity) (error_le_quarter m b hm hb) Dp (by positivity) Wp Tp
    (by positivity) left right hF.1 ?_ ?_ hz
  · calc
      _ ≤ D * x^(3*l+2) * (1+x)^(2*(m-l-1)) * T :=
        mul_le_mul_of_nonneg_right hF.2 Tp.le
      _ ≤ R * W * x^(3*l+2) * (1+x)^(2*(m-l-1)) * T := by
        have hdc : D ≤ R * W := hc
        gcongr
      _ = W * (R * x^(3*l+2) * (1+x)^(2*(m-l-1)) * T) := by ring
      _ < W / 2 := by rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left hsize Wp
  · rw [pow_add] at herr
    convert herr using 1
    ring


/-- The factor-one result of the earlier companion, now a corollary. -/
theorem uniform_gap (m b c s : ℕ) (p : ℤ)
    (hm : 96 ≤ m) (hb : 730 ≤ b) (hbc : b < c) (hs : 1 ≤ s)
    (hsb : s^2 ≤ b) (hd : (c-b)^2 ≤ b) (hx : 729*(c-b) ≤ 25*b) :
    (1:ℝ)/(b:ℝ)^(m-1) < |((c:ℝ)/b)^m-(p:ℝ)/s| :=
  lt_of_le_of_lt (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (double_gap m b c s p hm hb hbc hs hsb hd hx)

end Pade
end
