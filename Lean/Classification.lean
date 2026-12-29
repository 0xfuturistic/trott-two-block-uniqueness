import Shared

/-!
For a one-digit second block, the two open intervals overlap precisely when
their opposite endpoints are in the correct order. The following arithmetic
classification permits the two bases to use different points of overlap.
-/

namespace Trott

/-- Cross-multiplied tests for the continued-fraction cylinder (k,a) to meet
the positional cylinder with digits k,a in base b. -/
def SingleDigit (k a b : ℕ) : Prop :=
  a*b^2 < (k*b+a+1)*(k*a+1) ∧ (k*b+a)*(k*(a+1)+1) < (a+1)*b^2

variable {k a b c r s : ℕ}

private def cut (k a : ℕ) : ℕ := k*a*(a+1)+a

/-- Both endpoint tests use the same integer cut, since the original
numerators differ by exactly one after collecting terms. -/
private theorem at_cut (hb : b = k^2+r) :
    SingleDigit k a b ↔ b*(a*r) ≤ b*k + cut k a ∧ b*k + cut k a < b*((a+1)*r) := by
  subst b
  unfold SingleDigit cut
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> nlinarith only [hl,hu]

/-- When k is large enough the cut is less than a single step of size b. -/
private theorem at_small_cut (hb : b = k^2+r) (hk : a*(a+1) < k) :
    SingleDigit k a b ↔ a*r ≤ k ∧ k < (a+1)*r := by
  have hn : cut k a < b := by
    have ha : a < k := by nlinarith only [hk, Nat.zero_le (a^2)]
    have hw := Nat.mul_le_mul_left k (show a*(a+1)+1 ≤ k from hk)
    unfold cut
    nlinarith only [ha,hw,hb,Nat.zero_le r]
  have step (i : ℕ) : b*i ≤ b*k + cut k a ↔ i ≤ k := by
    constructor
    · intro hi
      by_contra! h
      have hh := Nat.mul_le_mul_left b (show k+1 ≤ i from h)
      rw [Nat.mul_succ] at hh
      omega
    · intro hi
      exact (Nat.mul_le_mul_left b hi).trans (Nat.le_add_right _ _)
  rw [at_cut hb, step, ← not_le, step, not_le]

/-- Comparing the two cuts forces (a+1)r > as, hence r > a.
This in turn forces the cut below the common lower bound k² for the bases. -/
private theorem small_cut_of_pair (ha : 1 ≤ a) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (h : SingleDigit k a b) (g : SingleDigit k a c) :
    a*(a+1) < k := by
  have h₁ := ((at_cut hb).mp h).2
  have h₂ := ((at_cut hc).mp g).1
  have hcmp : a*s < (a+1)*r := by
    by_contra! h'
    have h₃ := (Nat.mul_le_mul_left c h').trans h₂
    have h₄ := Nat.mul_lt_mul_of_pos_left h₁ (show 0 < c by omega)
    have h₅ := Nat.mul_le_mul_left b h₃
    have h₆ := Nat.mul_le_mul_right (cut k a) (show b ≤ c by omega)
    nlinarith only [h₄,h₅,h₆]
  have gap := Nat.mul_le_mul_left a (show r+1 ≤ s from hrs)
  have hr : a < r := by nlinarith only [gap,hcmp]
  have hn : cut k a < c*a := by
    have hu := Nat.mul_le_mul_left (k*a) (show a+1 ≤ k by omega)
    have hv := Nat.mul_lt_mul_of_pos_left (show 1 < s by omega) ha
    unfold cut
    rw [hc]
    nlinarith only [hu,hv]
  have hl : a*s < k+a := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [Nat.mul_add]
    omega
  nlinarith only [hl, Nat.mul_le_mul_left a (show a+2 ≤ s by omega)]

/-- Exactly the pairs with the same integer quotient k/r = k/s = a admit
one-digit overlap in both bases. -/
theorem single_digit_pair (ha : 1 ≤ a) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) :
    SingleDigit k a b ∧ SingleDigit k a c ↔ a*s ≤ k ∧ k < (a+1)*r := by
  constructor
  · rintro ⟨h,g⟩
    have hk := small_cut_of_pair ha hrs hs hb hc h g
    exact ⟨((at_small_cut hc hk).mp g).1, ((at_small_cut hb hk).mp h).2⟩
  · rintro ⟨hl,hu⟩
    have hr : a < r := by
      nlinarith only [hl,hu, Nat.mul_le_mul_left a (show r+1 ≤ s from hrs)]
    have hk : a*(a+1) < k :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) ha) hl
    rw [at_small_cut hb hk, at_small_cut hc hk]
    exact ⟨⟨(Nat.mul_le_mul_left a hrs.le).trans hl, hu⟩,
      ⟨hl, hu.trans_le (Nat.mul_le_mul_left _ hrs.le)⟩⟩

/-- A pair of different bases requires k ≥ (a+1)²−1. -/
theorem single_digit_lower (ha : 1 ≤ a) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (h : SingleDigit k a b) (g : SingleDigit k a c) :
    a*(a+2) ≤ k := by
  obtain ⟨hl,hu⟩ := (single_digit_pair ha hrs hs hb hc).mp ⟨h,g⟩
  have hr : a < r := by
    nlinarith only [hl,hu, Nat.mul_le_mul_left a (show r+1 ≤ s from hrs)]
  exact (Nat.mul_le_mul_left a (show a+2 ≤ s by omega)).trans hl

/-- The lower bound is attained by consecutive bases for each a ≥ 1. -/
theorem single_digit_sharp (ha : 1 ≤ a) :
    let k := a*(a+2)
    SingleDigit k a (k^2+(a+1)) ∧ SingleDigit k a (k^2+(a+2)) := by
  have hs : a+2 ≤ a*(a+2) := Nat.le_mul_of_pos_left _ ha
  exact (single_digit_pair ha (by omega : a+1 < a+2) hs rfl rfl).mpr
    ⟨le_rfl, by nlinarith⟩

end Trott

/-!
For a one-digit second quotient, the integer test is equivalent to the
existence of a point with the prescribed two continued-fraction entries
and the prescribed positional prefix. The witness can depend on the base.
-/

namespace Trott
open OMA.S_arxiv_2108_03664

variable {k a b : ℕ} {x : ℝ}

/-- The two cross comparisons mean exactly that the two open intervals
overlap. Choose an irrational point strictly inside both. -/
private theorem point_in_both (hb : 0 < b) (h : SingleDigit k a b) :
    ∃ x : ℝ, Irrational x ∧
      a < x*((k:ℝ)*a+1) ∧ x*((k:ℝ)*(a+1)+1) < a+1 ∧
      k*(b:ℝ)+a < x*b^2 ∧ x*(b:ℝ)^2 < k*b+a+1 := by
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hoverlap :
      max ((a:ℝ)/(k*a+1)) ((k*(b:ℝ)+a)/b^2) <
      min (((a:ℝ)+1)/(k*(a+1)+1)) ((k*(b:ℝ)+a+1)/b^2) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h.1
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h.2
    · exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)
  obtain ⟨x,hi,hl,hu⟩ := exists_irrational_btwn hoverlap
  rw [max_lt_iff,div_lt_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at hl
  rw [lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)] at hu
  exact ⟨x,hi,hl.1,hu.1,hl.2,hu.2⟩

/-- Inverting the continued-fraction cylinder recovers the first two floors. -/
private theorem recover_cf (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hl : (a:ℝ) < x*(k*a+1)) (hu : x*((k:ℝ)*(a+1)+1) < a+1) :
    0 < x ∧ x < 1 ∧ first x = k ∧ second x = a := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 < x := pos_of_mul_pos_left (by linarith only [ha',hl] :
    0 < x*((k:ℝ)*a+1)) (by positivity)
  have hlo : (k:ℝ)*x < 1 := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ a+1 by positivity)
    linarith only [hu,hx]
  have hhi : 1 < ((k:ℝ)+1)*x := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg a)
    linarith only [hl,mul_le_mul_of_nonneg_right ha' hx.le]
  have h1 : x < 1 := by linarith only [hlo,mul_le_mul_of_nonneg_right hk' hx.le]
  have hf : ⌊x⁻¹⌋ = (k:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [← one_div,le_div_iff₀ hx,div_lt_iff₀ hx]
    exact ⟨hlo.le,hhi⟩
  have he : (x⁻¹-k)*x = 1-(k:ℝ)*x := by rw [sub_mul,inv_mul_cancel₀ hx.ne']
  have hp : 0 < x⁻¹-(k:ℝ) := pos_of_mul_pos_left (he.symm ▸ sub_pos.mpr hlo) hx.le
  have hs : ⌊(x⁻¹-(k:ℝ))⁻¹⌋ = (a:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [← one_div,le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor
    · rw [← mul_le_mul_iff_of_pos_right hx,mul_assoc,he]
      linarith only [hl]
    · rw [← mul_lt_mul_iff_of_pos_right hx,mul_assoc,he]
      linarith only [hu]
  have hz : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.le,h1⟩
  have hstep : completeQuotientStep x = x⁻¹ := by simp [completeQuotientStep,hz]
  refine ⟨hx,h1,?_,?_⟩
  · simp [first,continuedDigit,hstep,hf]
  · change ⌊completeQuotientStep (completeQuotientStep x)⌋.toNat = _
    rw [hstep,completeQuotientStep,hf,Int.cast_natCast,hs]
    simp

/-- The arithmetic test is necessary and sufficient for an irrational witness. -/
theorem single_digit_real (hk : 1 ≤ k) (ha : 1 ≤ a) (hkb : k < b) (hab : a < b) :
    SingleDigit k a b ↔ ∃ x : ℝ, Two b x ∧ first x = k ∧ second x = a := by
  have hb : 0 < b := by omega
  constructor
  · intro h
    obtain ⟨x,hi,hl,hu,hp,hq⟩ := point_in_both hb h
    obtain ⟨hx,h1,hf,hs⟩ := recover_cf hk ha hl hu
    have hz : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.le,h1⟩
    have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have h₁ : ⌊x*b⌋ = (k:ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      rw [← mul_le_mul_iff_of_pos_right hb', ← mul_lt_mul_iff_of_pos_right hb']
      constructor <;> linarith only [hp,hq,hab', Nat.cast_nonneg (α := ℝ) a]
    have h₂ : ⌊x*(b:ℝ)^2⌋ = (b:ℤ)*k+a := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith only [hp,hq]
    have p : positionalDigit b x 0 = k := by simp [positionalDigit,hz,h₁]
    have q : positionalDigit b x 1 = a := by
      simp [positionalDigit,h₁,h₂,add_comm]
    refine ⟨x,⟨by omega,hx,h1,hi,?_,?_⟩,hf,hs⟩
    · simp [agrees,first_list,hf,Nat.digits_of_lt b k (by omega) hkb,List.ofFn_succ,p]
    · simp [agrees,second_list,hf,hs,Nat.digits_of_lt b k (by omega) hkb,
        Nat.digits_of_lt b a (by omega) hab,List.ofFn_succ,p,q]
  · rintro ⟨x,h,hf,hs⟩
    have w : Window b k a 1 x := by
      simpa [len,hf,hs,Nat.digits_of_lt b a (by omega) hab] using h.window
    have hpair := And.intro w.inner_ineq w.outer_ineq
    rw [show (1:ℕ)+1 = 2 from rfl, pow_one, add_comm a (b*k), mul_comm b k,
      mul_comm (b^2) a, mul_comm (b^2) (a+1)] at hpair
    exact hpair

end Trott

namespace Trott
variable {b c a k r s L m : ℕ} {x y : ℝ}

/-- The witnesses for different bases may be different real numbers. -/
def Admissible (k a b : ℕ) : Prop :=
  ∃ x : ℝ, Two b x ∧ first x = k ∧ second x = a

private theorem to_window (h : Admissible k a b) :
    ∃ (x : ℝ) (L : ℕ), Window b k a L x := by
  obtain ⟨x,h,rfl,rfl⟩ := h
  exact ⟨x, _, h.window⟩

/-- Classify simultaneous realizability without assuming the same witness. -/
theorem admissible_pair (hk : 1 ≤ k)
    (ha : 1 ≤ a) (hbc : b < c) :
    Admissible k a b ∧ Admissible k a c ↔
      2 ≤ k ∧ ∃ r s, b = k^2+r ∧ c = k^2+s ∧ 1 ≤ r ∧ r < s ∧ s ≤ k ∧
        k/r = a ∧ k/s = a := by
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨x,L,h⟩ := to_window h₁
    obtain ⟨y,m,g⟩ := to_window h₂
    obtain ⟨hk',hL,r,s,hb,hc,hr,hrs,hs⟩ := shared_shape hk hbc h g
    have hab := h.upper_power
    rw [hL,pow_one] at hab
    have hk2 : k < k^2 := by nlinarith
    have p := (single_digit_real hk ha (by omega : k < b) hab).mpr h₁
    have q := (single_digit_real hk ha (by omega : k < c) (hab.trans hbc)).mpr h₂
    obtain ⟨hl,hu⟩ := (single_digit_pair ha hrs hs hb hc).mp ⟨p,q⟩
    refine ⟨hk',r,s,hb,hc,hr,hrs,hs,?_,?_⟩
    · exact Nat.div_eq_of_lt_le ((Nat.mul_le_mul_left a hrs.le).trans hl) hu
    · exact Nat.div_eq_of_lt_le hl (hu.trans_le (Nat.mul_le_mul_left _ hrs.le))
  · rintro ⟨hk',r,s,hb,hc,hr,hrs,hs,er,es⟩
    have hl := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mp es.ge
    have hu := (Nat.div_lt_iff_lt_mul hr).mp (by omega : k/r < a+1)
    have hak : a ≤ k := (Nat.le_mul_of_pos_right _ (by omega : 0 < s)).trans hl
    have hk2 : k < k^2 := by nlinarith
    obtain ⟨p,q⟩ := (single_digit_pair ha hrs hs hb hc).mpr ⟨hl,hu⟩
    exact ⟨(single_digit_real hk ha (by omega : k < b) (by omega)).mp p,
      (single_digit_real hk ha (by omega : k < c) (by omega)).mp q⟩

/-- The offset interval shared by the multiplicity and frequency proofs. -/
theorem quotient_window {k a r : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r) :
    k / r = a ↔ k / (a+1) < r ∧ r ≤ k / a := by
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.le_div_iff_mul_le ha,
    Nat.mul_comm r (a+1), Nat.mul_comm r a]
  constructor
  · intro eq
    exact ⟨(Nat.div_lt_iff_lt_mul hr).mp (by omega),
      (Nat.le_div_iff_mul_le hr).mp eq.ge⟩
  · rintro ⟨u,l⟩
    exact Nat.div_eq_of_lt_le l u

end Trott
