import Exact
import Digits

/-!
The common second entry must be a single digit. The two window tests
place both weighted powers in a band of width k²+1, whereas Theorem 4
separates them by at least k²+3. This uses exactly the unshifted
inequality from the proof of the minimum.
-/

namespace Trott
variable {b c a k r s L m : ℕ} {x y : ℝ}

/-- The two inequalities in the window test, with denominators cleared. -/
private theorem window_test (h : Window b k a L x) (hb : b = k^2+r) :
    a*r*b^L ≤ a*(k*(a+1)+1) + k*b^L ∧
    a*(k*(a+1)+1) + k*b^L < (a+1)*r*b^L := by
  have he : b^(L+1) = b^L*k^2+r*b^L := by
    rw [pow_succ,Nat.mul_comm r,← Nat.mul_add,← hb]
  have hi := h.inner_ineq
  have ho := h.outer_ineq
  rw [he] at hi ho
  constructor <;> nlinarith only [hi,ho]

private theorem compare_products {A B C D : ℕ} (h : A ≤ B) (g : C ≤ D) :
    A*D + B*C ≤ B*D + A*C := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le g
  nlinarith only [Nat.mul_le_mul_right t h]

/-- A multi-digit entry already reaches the largest admissible base. -/
private theorem large_entry (h : Window b k a L x) (hb : b = k^2+r)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hl : 2 ≤ L) : k^2+k ≤ a := by
  have ha : b ≤ a := by
    by_contra! hsmall
    have := h.short hsmall
    omega
  have hp := Nat.pow_le_pow_right h.base_pos hl
  have hk' : 2*k+1 ≤ b := by nlinarith only [hb,hk,hr]
  have hi : b^2 ≤ k*(a+1)+1 + b*k := by
    apply Nat.le_of_mul_le_mul_left _ h.cf.ap
    have ht := Nat.le_mul_of_pos_right a hr
    have he := compare_products hp (show k ≤ a*r by omega)
    nlinarith only [(window_test h hb).1,he,Nat.mul_le_mul_right (b^2) ht,
      Nat.mul_le_mul_right (b*k) ha]
  by_contra! hbad
  nlinarith only [hi,Nat.mul_le_mul_left b hk',Nat.mul_le_mul_right (k+1) h.sq_lt,
    Nat.mul_le_mul_left k (show a+1 ≤ k^2+k from hbad),hk]

private theorem residual_band (h : Window b k a L x) (hb : b = k^2+r)
    (hr : 1 ≤ r) (ht : r ≤ k) (ha : k*(k^2+k+2) < a) :
    k*a + (k+1) < r*b^L ∧ r*b^L < k*a + (k^2+k+2) := by
  obtain ⟨hi,ho⟩ := window_test h hb
  have hak : k ≤ a*r := by
    nlinarith only [ha,Nat.le_mul_of_pos_right a hr,Nat.zero_le (k^3),Nat.zero_le (k^2)]
  constructor
  · by_contra! hbad
    have e := compare_products hbad (show k ≤ (a+1)*r by nlinarith only [hak,Nat.zero_le r])
    nlinarith only [e,Nat.mul_lt_mul_of_pos_left ho hr,
      Nat.mul_le_mul_left (a*k) ht,Nat.mul_le_mul_left (k+1) ht]
  · by_contra! hbad
    have e := compare_products hbad hak
    nlinarith only [e,Nat.mul_le_mul_left r hi,ha,Nat.mul_le_mul_left (a*(k^2+1)) hr]

/-- Unshifted lower bound for use with either sign of the difference. -/
theorem power_separation (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (hm : 1 ≤ m) :
    r*b^L+(k^2+3) ≤ s*c^m ∨ s*c^m+(k^2+3) ≤ r*b^L := by
  have hd : k^2+3 ≤ s*c-r*b := by
    have hu := Nat.mul_le_mul_right b (show r+1 ≤ s from hrs)
    have hv := Nat.mul_le_mul_left s (show b+1 ≤ c by omega)
    rw [Nat.add_mul,one_mul] at hu
    rw [Nat.mul_add,mul_one] at hv
    omega
  have sep := directed_spacing (L:=L) hr hrs hs hb hc hm
  omega

/-- The corrected powers for distinct offsets are k-separated.
Cross-add the floor terms to avoid subtraction in the natural numbers. -/
theorem corrected_spacing {k r s b c L m : ℕ} (_hk : 2 ≤ k)
    (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (hm : 1 ≤ m) :
    r*b^L+c/s+k ≤ s*c^m+b/r ∨ s*c^m+b/r+k ≤ r*b^L+c/s := by
  have bounds {B t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ k) (hB : B = k^2+t) :
      k+1 ≤ B/t ∧ B/t ≤ k^2+1 := by
    rw [show B = k^2+1*t by rwa [one_mul],Nat.add_mul_div_right _ _ ht]
    exact ⟨Nat.add_le_add_right ((Nat.le_div_iff_mul_le ht).mpr
      (by rw [pow_two]; exact Nat.mul_le_mul_left k ht')) _, Nat.add_le_add_right (Nat.div_le_self _ _) _⟩
  have := bounds hr (by omega) hb
  have := bounds (by omega) hs hc
  have := power_separation (L:=L) hr hrs hs hb hc hm
  omega

/-- Common reduction for the classification and the original question.
The inputs x and y need not coincide. In the smaller base, the second
entry must fit into one digit. Its offsets identify both bases. -/
theorem shared_shape (hk : 1 ≤ k)
    (hbc : b < c) (h : Window b k a L x) (g : Window c k a m y) :
    2 ≤ k ∧ L = 1 ∧ ∃ r s, b = k^2+r ∧ c = k^2+s ∧ 1 ≤ r ∧ r < s ∧ s ≤ k := by
  have hk' : 2 ≤ k := by
    by_contra! bad
    obtain rfl : k = 1 := by omega
    have hb := h.base
    have hc := g.lt_sq
    norm_num at hc
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 3 := by omega
    have hi := g.first_ineq
    have ha := h.cf.ap
    simp at hi
    obtain rfl : a = 1 := by omega
    have he := h.outer_ineq
    rw [h.short (by decide)] at he
    norm_num at he
  have h0 := h.sq_lt
  have hmax := g.base_upper hk'
  obtain ⟨r,hb⟩ := Nat.exists_eq_add_of_le h0.le
  obtain ⟨s,hc⟩ := Nat.exists_eq_add_of_le g.sq_lt.le
  have hr : 1 ≤ r := by omega
  have hs : s ≤ k := by omega
  have hrs : r < s := by omega
  have hL : L = 1 := by
    have := h.positive
    by_contra! bad
    have ha := large_entry h hb hk' hr (by omega)
    have hm : 2 ≤ m := by
      have := g.positive
      by_contra! hm
      have hu := g.upper_power
      rw [show m=1 by omega,pow_one] at hu
      omega
    have hord : m < L := by
      by_contra! hle
      have hp := (Nat.pow_le_pow_left hbc.le L).trans (Nat.pow_le_pow_right g.base_pos hle)
      have hd : (a+1)*r ≤ a*s := by
        nlinarith only [Nat.mul_le_mul_left a (show r+1 ≤ s from hrs),show r ≤ a by omega]
      have he := compare_products hp (show k ≤ a*s from
        le_trans (by omega : k ≤ a) (Nat.le_mul_of_pos_right _ (by omega)))
      nlinarith only [(window_test h hb).2,(window_test g hc).1,he,Nat.mul_le_mul_right (b^L) hd]
    have hbig : k*(k^2+k+2) < a := by
      have hp := Nat.pow_le_pow_right h.base_pos (show 2+1 ≤ L by omega)
      rw [pow_succ'] at hp
      have ha' := Nat.le_of_mul_le_mul_left (hp.trans h.lower_power) h.base_pos
      refine lt_of_lt_of_le ?_ ((Nat.pow_le_pow_left (show k^2+1 ≤ b from h0) 2).trans ha')
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk'
      ring_nf
      omega
    have := residual_band h hb hr (by omega) hbig
    have := residual_band g hc (by omega) hs hbig
    have := power_separation (L:=L) hr hrs hs hb hc (by omega : 1 ≤ m)
    omega
  exact ⟨hk',hL,r,s,hb,hc,hr,hrs,hs⟩

end Trott
