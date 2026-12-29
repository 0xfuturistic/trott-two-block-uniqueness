import TrottSpec

/-!
Convert the exact list predicate into the two real intervals used below.
Only lengths one and two of the sequence of partial quotients are tested.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b n : ℕ} {x : ℝ}

def agrees (b : ℕ) (x : ℝ) (n : ℕ) : Prop :=
  let digits := concatenatedPrefix b x n
  digits = List.ofFn (fun j : Fin digits.length => positionalDigit b x j.val)

def Two (b : ℕ) (x : ℝ) : Prop :=
  2 ≤ b ∧ 0 < x ∧ x < 1 ∧ Irrational x ∧ agrees b x 1 ∧ agrees b x 2

theorem two_of_trott (h : IsTrott b x) : Two b x :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2 1,h.2.2.2.2 2⟩

def word (b : ℕ) (x : ℝ) (n : ℕ) :=
  List.ofFn (fun i : Fin n => positionalDigit b x i.val)

theorem word_more (b : ℕ) (x : ℝ) (n : ℕ) :
    word b x (n+1) = word b x n ++ [positionalDigit b x n] := by
  unfold word
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem floor_mono_digits (b : ℕ) (x : ℝ) (n : ℕ) :
    (b : ℤ)*⌊x*(b:ℝ)^n⌋ ≤ ⌊x*(b:ℝ)^(n+1)⌋ := by
  rw [Int.le_floor,Int.cast_mul,Int.cast_natCast,pow_succ,mul_comm (b:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg _)

theorem read (b : ℕ) (hx : 0 < x) (h1 : x < 1) (n : ℕ) :
    ((Nat.ofDigits b (word b x n).reverse : ℕ) : ℤ) = ⌊x*(b:ℝ)^n⌋ := by
  induction n with
  | zero =>
    simp [word,Int.floor_eq_zero_iff.mpr (show x ∈ Set.Ico (0:ℝ) 1 from ⟨hx.le,h1⟩)]
  | succ n ih =>
    rw [word_more,List.reverse_append,List.reverse_singleton,List.singleton_append,
      Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,ih,positionalDigit,
      Int.toNat_of_nonneg (sub_nonneg.mpr (floor_mono_digits b x n))]
    ring

theorem value (hx : 0 < x) (h1 : x < 1) (h : agrees b x n) :
    ((Nat.ofDigits b (concatenatedPrefix b x n).reverse : ℕ) : ℤ) =
      ⌊x*(b:ℝ)^(concatenatedPrefix b x n).length⌋ := by
  rw [← read b hx h1]
  have e : word b x (concatenatedPrefix b x n).length = concatenatedPrefix b x n := h.symm
  rw [e]

def first (x : ℝ) := continuedDigit x 0
def second (x : ℝ) := continuedDigit x 1
def len (b : ℕ) (x : ℝ) := (Nat.digits b (second x)).length

theorem first_list (b : ℕ) (x : ℝ) :
    concatenatedPrefix b x 1 = (Nat.digits b (first x)).reverse := by
  simp [concatenatedPrefix,first,List.ofFn_succ]

theorem second_list (b : ℕ) (x : ℝ) :
    concatenatedPrefix b x 2 =
      (Nat.digits b (first x)).reverse ++ (Nat.digits b (second x)).reverse := by
  simp [concatenatedPrefix,first,second,List.ofFn_succ]

theorem first_floor (h : Two b x) :
    (first x : ℤ) = ⌊x*(b:ℝ)^(Nat.digits b (first x)).length⌋ := by
  have he := value h.2.1 h.2.2.1 h.2.2.2.2.1
  rwa [first_list,List.reverse_reverse,Nat.ofDigits_digits,List.length_reverse] at he

theorem second_floor (h : Two b x) (hk : 0 < first x) (hb : first x < b) :
    ((second x + b^len b x * first x : ℕ) : ℤ) = ⌊x*(b:ℝ)^(len b x+1)⌋ := by
  have he := value h.2.1 h.2.2.1 h.2.2.2.2.2
  rw [second_list,List.reverse_append,List.reverse_reverse,List.reverse_reverse,
    Nat.ofDigits_append,Nat.ofDigits_digits,Nat.ofDigits_digits,List.length_append,
    List.length_reverse,List.length_reverse,Nat.digits_of_lt b (first x) hk.ne' hb,
    Nat.add_comm (List.length _)] at he
  exact he

end Trott
end

/-!
The first two continued-fraction intervals. All endpoints are strict
because the source is irrational.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L : ℕ} {x : ℝ}

structure CF (x : ℝ) (k a : ℕ) : Prop where
  pos : 0 < x
  one : x < 1
  kp : 0 < k
  ap : 0 < a
  lo : k*x < 1
  hi : 1 < (k+1:ℝ)*x
  inner : (a:ℝ) < x*(k*(a:ℝ)+1)
  outer : x*(k*((a:ℝ)+1)+1) < (a:ℝ)+1

theorem floor_interval {y : ℝ} (hy : 1 < y) (hi : Irrational y) :
    let i := ⌊y⌋.toNat
    0 < i ∧ (i:ℝ) < y ∧ y < (i:ℝ)+1 := by
  have hp : (1:ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hy.le)
  have he : (⌊y⌋.toNat:ℝ) = (⌊y⌋:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ⌊y⌋ by omega)
  dsimp only
  rw [he]
  exact ⟨by omega, lt_of_le_of_ne (Int.floor_le _) (hi.ne_int _).symm,Int.lt_floor_add_one _⟩

theorem Two.cf (h : Two b x) : CF x (first x) (second x) := by
  have hx := h.2.1
  have h1 := h.2.2.1
  have hi := h.2.2.2.1
  have hz : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.le,h1⟩
  have e : completeQuotientStep x = x⁻¹ := by simp [completeQuotientStep,hz]
  have fk : first x = ⌊x⁻¹⌋.toNat := by simp [first,continuedDigit,e]
  have k1 : (first x : ℝ) = (⌊x⁻¹⌋:ℝ) := by
    rw [fk]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity : 0 ≤ x⁻¹))
  have fa : second x = ⌊(x⁻¹ - (first x:ℝ))⁻¹⌋.toNat := by
    change ⌊completeQuotientStep (completeQuotientStep x)⌋.toNat = _
    rw [e,k1]
    rfl
  have hk : 0 < first x ∧ (first x:ℝ) < x⁻¹ ∧ x⁻¹ < (first x:ℝ)+1 := by
    rw [fk]
    exact floor_interval ((one_lt_inv₀ hx).mpr h1) hi.inv
  have hp := sub_pos.mpr hk.2.1
  have ha : 0 < second x ∧ (second x:ℝ) < (x⁻¹ - (first x:ℝ))⁻¹ ∧
      (x⁻¹ - (first x:ℝ))⁻¹ < (second x:ℝ)+1 := by
    rw [fa]
    exact floor_interval ((one_lt_inv₀ hp).mpr (by linarith [hk.2.2]))
      (hi.inv.sub_natCast _).inv
  refine ⟨hx,h1,hk.1,ha.1,?_,(inv_lt_iff_one_lt_mul₀ hx).mp hk.2.2,?_,?_⟩
  · have hh := mul_lt_mul_of_pos_right hk.2.1 hx
    rwa [inv_mul_cancel₀ hx.ne'] at hh
  · have hh := mul_lt_mul_of_pos_right ha.2.1 hp
    rw [inv_mul_cancel₀ hp.ne'] at hh
    have hu := mul_lt_mul_of_pos_right hh hx
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ hx.ne'] at hu
    linarith only [hu]
  · have hh := (inv_lt_iff_one_lt_mul₀ hp).mp ha.2.2
    have hu := mul_lt_mul_of_pos_right hh hx
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ hx.ne'] at hu
    linarith only [hu]

end Trott
end

/-!
Both positional digits and their integer length constraints, including
the reduction to one initial digit.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L m r s : ℕ} {x : ℝ}

theorem extract {y : ℝ} {a : ℕ} (h : (a:ℤ) = ⌊y⌋) : (a:ℝ) ≤ y ∧ y < (a:ℝ)+1 := by
  simpa only [Int.cast_natCast] using Int.floor_eq_iff.mp h.symm

theorem limit_first (h : Two b x) : first x < b := by
  let k := first x
  let p := (Nat.digits b k).length
  have hk : 0 < k := h.cf.kp
  have hu : b^p ≤ b*k := Nat.base_pow_length_digits_le b k h.1 hk.ne'
  have hl : (k:ℝ) ≤ x*(b:ℝ)^p := (extract (first_floor h)).1
  have hv : (k:ℝ)*k < (b:ℝ)^p := calc
    _ ≤ k * (x*(b:ℝ)^p) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ < (b:ℝ)^p := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (by have := h.1; positivity) h.cf.lo
  have hs : k*k < b^p := by exact_mod_cast hv
  exact Nat.lt_of_mul_lt_mul_right (hs.trans_le hu)

structure Window (b k a L : ℕ) (x : ℝ) : Prop where
  base : 2 ≤ b
  cf : CF x k a
  start : (k:ℝ) ≤ x*b
  stop : x*b < (k:ℝ)+1
  low : (a:ℝ)+(b:ℝ)^L*k ≤ x*(b:ℝ)^(L+1)
  high : x*(b:ℝ)^(L+1) < (a:ℝ)+(b:ℝ)^L*k+1
  size : L = (Nat.digits b a).length

theorem Two.window (h : Two b x) : Window b (first x) (second x) (len b x) x := by
  have hkb := limit_first h
  have hi := extract (first_floor h)
  rw [Nat.digits_of_lt _ _ h.cf.kp.ne' hkb,List.length_singleton,pow_one] at hi
  have he := extract (second_floor h h.cf.kp hkb)
  push_cast at he
  exact ⟨h.1,h.cf,hi.1,hi.2,he.1,he.2,rfl⟩

namespace Window
variable (h : Window b k a L x)
include h

theorem base_pos : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) h.base

theorem sq_lt : k^2 < b := by
  have hu := mul_lt_of_lt_one_left (Nat.cast_pos.mpr h.base_pos : (0:ℝ)<b) h.cf.lo
  have hl := mul_le_mul_of_nonneg_left h.start (Nat.cast_nonneg k)
  have he : (k:ℝ)^2 < b := by linarith only [hu,hl]
  exact_mod_cast he

theorem lt_sq : b < (k+1)^2 := by
  have hu := mul_lt_mul_of_pos_right h.cf.hi (Nat.cast_pos.mpr h.base_pos : (0:ℝ)<b)
  have hl := mul_lt_mul_of_pos_left h.stop (show 0 < (k:ℝ)+1 by positivity)
  have he : (b:ℝ) < ((k:ℝ)+1)^2 := by linarith only [hu,hl]
  exact_mod_cast he

theorem upper_power : a < b^L := by
  rw [h.size]
  exact Nat.lt_base_pow_length_digits h.base

theorem lower_power : b^L ≤ b*a := by
  rw [h.size]
  exact Nat.base_pow_length_digits_le b a h.base h.cf.ap.ne'

theorem short (ha : a < b) : L = 1 := by
  rw [h.size,Nat.digits_of_lt _ _ h.cf.ap.ne' ha]
  rfl

theorem positive : 0 < L := by
  by_contra! hz
  have h1 := h.upper_power
  rw [show L = 0 by omega,pow_zero] at h1
  exact (not_lt_of_ge h.cf.ap) h1

theorem first_ineq : b*a < (k+1)*(k*a+1) := by
  have hu := mul_lt_mul_of_pos_left h.cf.inner (Nat.cast_pos.mpr h.base_pos : (0:ℝ)<b)
  have hl := mul_lt_mul_of_pos_right h.stop (show 0 < k*(a:ℝ)+1 by positivity)
  have he : (b:ℝ)*a < (k+1:ℝ)*(k*(a:ℝ)+1) := by linarith only [hu,hl]
  exact_mod_cast he

theorem inner_ineq : b^(L+1)*a < (a+b^L*k+1)*(k*a+1) := by
  have hu := mul_lt_mul_of_pos_left h.cf.inner
    (show 0 < (b:ℝ)^(L+1) by have := h.base_pos; positivity)
  have hl := mul_lt_mul_of_pos_right h.high (show 0 < k*(a:ℝ)+1 by positivity)
  have he : (b:ℝ)^(L+1)*a < (a+(b:ℝ)^L*k+1)*(k*(a:ℝ)+1) := by
    linarith only [hu,hl]
  exact_mod_cast he

theorem outer_ineq :
    (a+b^L*k)*(k*(a+1)+1) < b^(L+1)*(a+1) := by
  have hu := mul_lt_mul_of_pos_left h.cf.outer
    (show 0 < (b:ℝ)^(L+1) by have := h.base_pos; positivity)
  have hl := mul_le_mul_of_nonneg_right h.low
    (show 0 ≤ k*((a:ℝ)+1)+1 by positivity)
  have he : (a+(b:ℝ)^L*k)*(k*((a:ℝ)+1)+1) < (b:ℝ)^(L+1)*(a+1) := by
    linarith only [hu,hl]
  exact_mod_cast he

end Window
end Trott
end

/-!
Exclude a shared leading 1 and bound the offset from a square.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L m r s : ℕ} {x : ℝ}

theorem beyond (hk : 2 ≤ k) (ha : 1 ≤ a) (hak : a ≤ k) (hb : k^2+k+1 ≤ b) :
    (a+b*k+1)*(k*a+1) ≤ b^2*a := by
  have hb' : (a+1)*(k*a+1) ≤ b*a + b*k*(a-1) := by
    rcases eq_or_lt_of_le ha with e|hl
    · subst a
      simp
      nlinarith
    · have h1 := Nat.mul_le_mul_right a hb
      have h2 := Nat.mul_le_mul_left (k*a) hak
      have h3 : 1 ≤ b*k*(a-1) := Nat.succ_le_of_lt (by
        have := Nat.sub_pos_of_lt hl
        have hbp : 0 < b := by omega
        positivity)
      nlinarith only [h1,h2,h3]
  have h4 := Nat.mul_le_mul_left (b*a) hb
  have h5 : b*k*(a-1) + b*k = b*k*a := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha]
  nlinarith only [hb',h4,h5]

theorem Window.base_upper (h : Window b k a L x) (hk : 2 ≤ k) : b ≤ k^2+k := by
  by_contra! hbig
  have hi := h.first_ineq
  have hak : a ≤ k := by
    have hu := Nat.mul_le_mul_right a (show k^2+k+1 ≤ b from hbig)
    nlinarith only [hu,hi]
  have ha : a < b := by omega
  have he := h.inner_ineq
  rw [h.short ha,pow_one] at he
  exact (not_lt_of_ge (beyond hk h.cf.ap hak hbig)) he

/-- For one real number, L ≤ m would put both scaled tails in
[a,a+1) despite a difference of at least c^m x ≥ 1. -/
theorem length_strict (h : Window b k a L x) (g : Window c k a m x) (hbc : b < c) :
    m < L := by
  by_contra! hle
  have hm := g.positive
  have hk := h.cf.kp
  have h1 : (b:ℝ)^L ≤ (c:ℝ)^m := by
    exact_mod_cast (Nat.pow_le_pow_right h.base_pos hle).trans (Nat.pow_le_pow_left hbc.le m)
  have hl := h.low
  have hu := g.high
  have hd : (a:ℝ)+(c:ℝ)^m*k+1 ≤ x*(c:ℝ)^(m+1) := by
    have hw : (b:ℝ)+1 ≤ c := by exact_mod_cast hbc
    have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hp := mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ c^m by positivity)
    rw [pow_succ] at hl ⊢
    have hq : (1:ℝ) ≤ (c:ℝ)^m*x := by
      have w : (b:ℝ) ≤ (c:ℝ)^m := by
        exact_mod_cast (hbc.le.trans (Nat.le_self_pow (by omega) c))
      exact hx.trans (h.start.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_right w h.cf.pos.le))
    have hj : (a:ℝ) ≤ (b:ℝ)^L*(x*b-k) := by linarith only [hl]
    have hr := mul_le_mul_of_nonneg_right
      h1 (sub_nonneg.mpr h.start)
    have hs := mul_le_mul_of_nonneg_right hp h.cf.pos.le
    linarith only [hj,hr,hs,hq]
  exact (not_le_of_gt hu) hd

end Trott
end
