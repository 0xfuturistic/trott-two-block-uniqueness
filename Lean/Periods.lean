import Mathlib.Data.Nat.ModEq

/-! The finite sieve checks the period identity for each base before
reducing exponents. The check covers powers 4 and above. -/
namespace Close

def M : ℕ := 6814407600

def period (k : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 =>
    let b := k*k + (r+1)
    Nat.beq (b^4 % M) (b^64 % M) && period k r

variable {k r b L : ℕ}

theorem period_sound {n : ℕ} (h : period k n = true) (hr : 1 ≤ r) (ht : r ≤ n) :
    (k*k+r)^4 ≡ (k*k+r)^64 [MOD M] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [period, Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.eq_or_lt_of_le ht with he|he
    · subst r
      exact h.1
    · exact ih h.2 (by omega)

/-- The stored exponent is always 60 + the phase. The period already
starts at 4, so the same table applies to every block of length at least 4. -/
theorem power_residue (hb : b^4 ≡ b^64 [MOD M]) (hl : 4 ≤ L) :
    b^(60+L%60) ≡ b^L [MOD M] := by
  have step (n : ℕ) (hn : 4 ≤ n) : b^n ≡ b^(n+60) [MOD M] := by
    have e := hb.mul_right (b^(n-4))
    rwa [← pow_add, ← pow_add, show 4+(n-4)=n by omega,
      show 64+(n-4)=n+60 by omega] at e
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases small : L < 60
    · rw [Nat.mod_eq_of_lt small, Nat.add_comm]
      exact (step L hl).symm
    by_cases mid : L < 64
    · rw [show 60+L%60=L by omega]
    have prev := ih (L-60) (by omega) (by omega)
    rw [show (L-60)%60=L%60 by omega] at prev
    have nxt := step (L-60) (by omega)
    rw [Nat.sub_add_cancel (by omega : 60 ≤ L)] at nxt
    exact prev.trans nxt

end Close
