import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

noncomputable section

/-!
Elementary Hermite–Padé auxiliary polynomial for close powers.
The coefficients come from applying (t d/dt − h) for a list of omitted powers h
to (t − 1)^E. Everything below is finite algebra, including the recurrence
which replaces differentiation.
-/
namespace Pade
open Finset Nat

def wt (hs : List ℕ) (i : ℕ) : ℤ := (hs.map fun h => (i:ℤ)-h).prod

def term (E i : ℕ) (x : ℝ) : ℝ :=
  (1+x)^i * (-1:ℝ)^(E-i) * (E.choose i:ℝ)

def F (hs : List ℕ) (E : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (E+1), term E i x * wt hs i

/-- At each step the removed exponent lies below the current degree and has
enough room below it for all subsequent removals. Descending distinct holes suffice. -/
def Good : ℕ → List ℕ → Prop
  | _, [] => True
  | E, h::hs => h ≤ E ∧ hs.length ≤ h ∧ Good (E-1) hs

end Pade

namespace Pade

def seg (a w : ℕ) : List ℕ := (List.range w).map (fun i => a-i)

def holes (m l : ℕ) : List ℕ :=
  seg (2*m-1) (m-l-1) ++ seg (m-1) (m-l-1)

end Pade

namespace Pade
open Finset Nat

theorem Good.mono {E E' : ℕ} (hE : E ≤ E') {hs : List ℕ} (hg : Good E hs) :
    Good E' hs := by
  induction hs generalizing E E' with
  | nil => trivial
  | cons h hs ih =>
    rw [Good] at hg ⊢
    exact ⟨le_trans hg.1 hE, hg.2.1, ih (by omega) hg.2.2⟩

theorem F_nil (E : ℕ) (x : ℝ) : F [] E x = x^E := by
  have h := add_pow (1+x) (-1) E
  rw [show (1+x+ -1:ℝ)=x by ring] at h
  simp [F, wt, term, h]

theorem term_eq (E i : ℕ) (hi : i ≤ E) (x : ℝ) :
    term (E+1) i x * ((i:ℝ)-(E+1)) = (E+1:ℝ) * term E i x := by
  have hw : (E.choose i:ℝ) * (E+1:ℝ) =
      ((E+1).choose i:ℝ) * (E+1-(i:ℝ)) := by
    have hu := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq E i)
    push_cast [Nat.cast_sub (show i ≤ E+1 by omega)] at hu
    exact hu
  unfold term
  rw [show E+1-i=E-i+1 by omega,pow_succ]
  linear_combination - ((1+x)^i * (-1:ℝ)^(E-i)) * hw

theorem F_cons (E h : ℕ) (hs : List ℕ) (x : ℝ) :
    F (h::hs) (E+1) x = (E+1:ℝ)*F hs E x + (E+1-(h:ℝ))*F hs (E+1) x := by
  rw [← sub_eq_iff_eq_add]
  unfold F
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.mul_sum]
  have hw (i : ℕ) : wt (h::hs) i = ((i:ℤ)-h) * wt hs i := by simp [wt]
  rw [hw (E+1), Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add,
    Nat.cast_one, show term (E+1) (E+1) x * (((E:ℝ)+1-h) * wt hs (E+1)) -
    (E+1-(h:ℝ)) * (term (E+1) (E+1) x * wt hs (E+1)) = 0 by ring, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hw, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  linear_combination (wt hs i : ℝ) * term_eq E i (by have := Finset.mem_range.mp hi; omega) x

theorem desc_id (E d : ℕ) :
    (E+1).descFactorial (d+1) = (E+1)*E.descFactorial d := by
  rw [Nat.descFactorial_eq_prod_range,Finset.prod_range_succ',Nat.descFactorial_eq_prod_range]
  simp [mul_comm]

/-- The factor 1+x for each omitted exponent follows from the lower
bound on that exponent in Good, with no restriction on E/(E−hs.length). -/
theorem estimate (hs : List ℕ) (E : ℕ) (x : ℝ) (hx : 0 < x)
    (hg : Good E hs) (hn : hs.length ≤ E) :
    (E.descFactorial hs.length:ℝ) * x^(E-hs.length) ≤ F hs E x ∧
    F hs E x ≤ (E.descFactorial hs.length:ℝ) * x^(E-hs.length) * (1+x)^hs.length := by
  induction hs generalizing E with
  | nil => simp [F_nil]
  | cons h hs ih =>
    cases E with
    | zero => simp at hn
    | succ E =>
      rw [Good] at hg
      simp only [List.length_cons, Nat.add_sub_add_right] at hn ⊢
      have hh := hg.1
      have ge : Good E hs := hg.2.2
      have h₁ := ih E ge (by omega)
      have h₂ := ih (E+1) (Good.mono (by omega) ge) (by omega)
      have h₃ : (0:ℝ) ≤ E+1-(h:ℝ) := sub_nonneg.mpr (by exact_mod_cast hh)
      rw [F_cons]
      constructor
      · rw [desc_id,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁.1 (by positivity))
          (mul_nonneg h₃ (le_trans (by positivity) h₂.1))
      · have hb : ((E:ℝ)+1-h)*((E+1).descFactorial hs.length) ≤
            (((E+1).descFactorial (hs.length+1)):ℝ) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show hs.length ≤ E+1 by omega),
            Nat.cast_add, Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hg.2.1) _) (by positivity)
        have hbase : ((E:ℝ)+1)*(E.descFactorial hs.length:ℝ) =
            ((E+1).descFactorial (hs.length+1):ℝ) := by
          rw [desc_id]
          push_cast
          rfl
        rw [show E+1-hs.length=E-hs.length+1 by omega,pow_succ x] at h₂
        rw [pow_succ (1+x)]
        apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by positivity))
          (mul_le_mul_of_nonneg_left h₂.2 h₃))
        have hmul := mul_le_mul_of_nonneg_right hb
          (show 0 ≤ x^(E-hs.length) * x * (1+x)^hs.length by positivity)
        linear_combination hmul + (x^(E-hs.length) * (1+x)^hs.length) * hbase

end Pade

namespace Pade
theorem seg_succ (a w : ℕ) : seg a (w+1) = a :: seg (a-1) w := by
  rw [seg,seg,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.sub_zero]
  congr 1
  apply congrArg (fun f => List.map f (List.range w))
  funext i
  simp only [Function.comp_apply]
  omega

theorem good_seg (hs : List ℕ) (E a w : ℕ) (hle : a ≤ E) (hw : hs.length+w ≤ a+1)
    (ht : Good (E-w) hs) : Good E (seg a w ++ hs) := by
  induction w generalizing E a with
  | zero => exact ht
  | succ w ih =>
    rw [seg_succ,List.cons_append,Good]
    have hlen : (seg (a-1) w ++ hs).length = w + hs.length := by simp [seg]
    exact ⟨hle, by omega, ih (E-1) (a-1) (by omega) (by omega)
      (by rwa [show E-1-w=E-(w+1) by omega])⟩

theorem good_holes (m l : ℕ) : Good (2*m+l) (holes m l) := by
  unfold holes
  apply good_seg _ _ _ _ (by omega) (by simp only [seg,List.length_map,List.length_range]; omega)
  rw [← List.append_nil (seg (m-1) (m-l-1))]
  apply good_seg _ _ _ _ (by omega) (by simp only [List.length_nil]; omega)
  trivial

theorem holes_estimate (m l : ℕ) (x : ℝ) (hx : 0 < x)
    (hl : l+1 ≤ m) :
    ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * x^(3*l+2) ≤ F (holes m l) (2*m+l) x ∧
    F (holes m l) (2*m+l) x ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * x^(3*l+2) * (1+x)^(2*(m-l-1)) := by
  have he : (holes m l).length = 2*(m-l-1) := by simp [holes,seg,two_mul]
  have hw := estimate (holes m l) (2*m+l) x hx (good_holes m l) (by omega)
  rw [he,show 2*m+l-2*(m-l-1)=3*l+2 by omega] at hw
  exact hw
end Pade

namespace Pade
open Finset Nat
lemma weighted_choose (E w : ℕ) (h : w ≤ E) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^w * y^(E-w) * (E.choose w:ℝ) ≤ (x+y)^E := by
  rw [add_pow]
  exact Finset.single_le_sum (f:=fun i => x^i * y^(E-i) * (E.choose i:ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : w < E+1))

end Pade

/-!
The omitted exponents form two intervals of consecutive integers.  Each interval
contributes a factorial dividing every coefficient.  Outside the three retained
blocks one of the factors in the product vanishes.
-/
namespace Pade

private theorem wt_segment (a w i : ℕ) (ha : w ≤ a) :
    wt (seg a w) i = ∏ j ∈ Finset.range w, ((i:ℤ)-a + j) := by
  have hw (hs : List ℕ) : wt hs i = (hs.map fun h : ℕ => (i:ℤ)-(h:ℤ)).prod := by
    induction hs with
    | nil => rfl
    | cons h hs ih =>
      unfold wt at *
      simp only [List.map_cons, List.prod_cons]
      rw [← ih]
      rfl
  rw [hw,seg]
  rw [List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.prod_congr rfl
  intro j hj
  have hja : j ≤ a := (Finset.mem_range.mp hj).le.trans ha
  change (i:ℤ) - ↑(a-j) = _
  rw [Nat.cast_sub hja]
  ring

private theorem wt_append (u v : List ℕ) (i : ℕ) :
    wt (u++v) i = wt u i * wt v i := by
  simp [wt]

theorem wt_div (m l i : ℕ) (hl : l+1 ≤ m) :
    (Nat.factorial (m-l-1):ℤ)^2 ∣ wt (holes m l) i := by
  rw [holes, wt_append, wt_segment _ _ _ (by omega), wt_segment _ _ _ (by omega), sq]
  exact mul_dvd_mul (Nat.factorial_coe_dvd_prod _ _) (Nat.factorial_coe_dvd_prod _ _)

private theorem wt_segment_zero (a w i : ℕ) (ha : w ≤ a) (hi : i ≤ a) (hw : a-i < w) :
    wt (seg a w) i = 0 := by
  rw [wt_segment a w i ha]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hw)
  rw [Nat.cast_sub hi]
  ring

theorem wt_zero (m l i : ℕ) (hl : l+1 ≤ m) (hi : i ≤ 2*m+l) (hr : l < i%m) :
    wt (holes m l) i = 0 := by
  rw [holes, wt_append]
  have hdiv : i/m ≤ 2 := by rw [Nat.div_le_iff_le_mul (by omega)]; omega
  have e := Nat.div_add_mod i m
  have lt := Nat.mod_lt i (by omega : 0 < m)
  have hnn := Nat.zero_le (i/m)
  rcases (show i/m = 0 ∨ i/m = 1 ∨ i/m = 2 by omega) with hz|ho|ht
  · rw [hz, mul_zero] at e
    rw [wt_segment_zero (m-1) _ i (by omega) (by omega) (by omega), mul_zero]
  · rw [ho, mul_one] at e
    rw [wt_segment_zero (2*m-1) _ i (by omega) (by omega) (by omega), zero_mul]
  · rw [ht, mul_comm m 2] at e
    omega

end Pade

end
