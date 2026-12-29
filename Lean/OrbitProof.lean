import OrbitDefs

/-!
Each block verifies all exponents in one pair of arithmetic progressions.
The bit index may fold residues modulo an arbitrary H. This can only
introduce collisions. An empty intersection remains conclusive.
-/
namespace Sharp

private theorem bits_mem {p t d H n x i : ℕ} (hi : i < n) :
    (bits p t d H n x).testBit (((x*t^i+d)%p)%H) = true := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true]
    cases i with
    | zero =>
      left
      simp only [pow_zero,mul_one,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_iff]
    | succ i =>
      right
      rw [pow_succ', ← mul_assoc]
      have h := ((Nat.mod_modEq (x*t) p).mul_right (t^i)).add_right d
      change ((x*t)%p * t^i+d)%p = (x*t*t^i+d)%p at h
      rw [← h]
      exact ih (by omega)

private theorem full_period {p t x n : ℕ} (h : closes p t x n = true) (i : ℕ) :
    ∃ j < n+1, x*t^j ≡ x*t^i [MOD p] := by
  rw [closes, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  have stepEq : x*t ≡ x*t*t^n [MOD p] :=
    Nat.ModEq.trans h.2 ((Nat.mod_modEq (x*t) p).mul_right _)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < n+1
    · exact ⟨i,small,Nat.ModEq.refl _⟩
    obtain ⟨j,hj,hj'⟩ := ih (i-n) (by omega)
    refine ⟨j,hj,hj'.trans ?_⟩
    have eq := stepEq.mul_right (t^(i-n-1))
    rw [mul_assoc (x*t) (t^n), mul_assoc x t, ← pow_add, ← pow_succ',
        mul_assoc x t, ← pow_succ',
        show i-n-1+1=i-n by omega, show n+(i-n-1)+1=i by omega] at eq
    exact eq

private theorem progression_mem {r b i a p u H : ℕ}
    (h : closes p (b^(step i) % p) (r*b^i % p) u = true) (l : ℕ) :
    (bits p (b^(step i)%p) a H (u+1) (r*b^i%p)).testBit
      (((r*b^(i+step i*l)+a)%p)%H) = true := by
  obtain ⟨j,hj,hj'⟩ := full_period h l
  have hpow := (Nat.mod_modEq (b^(step i)) p).pow l
  have eq := (hj'.trans ((Nat.mod_modEq (r*b^i) p).mul hpow)).add_right a
  rw [pow_add, pow_mul, ← mul_assoc]
  unfold Nat.ModEq at eq
  rw [← eq]
  exact bits_mem hj

theorem block_sound {r b i s c j a d p u v H : ℕ}
    (h : block r b i s c j a d p u v H = true) (l m : ℕ) :
    r*b^(i+step i*l)+a ≠ s*c^(j+step j*m)+d := by
  simp only [block, Bool.and_eq_true, Nat.beq_eq] at h
  intro eq
  have left := progression_mem (H:=H) (a:=a) h.1.1 l
  have right := progression_mem (H:=H) (a:=d) h.1.2 m
  rw [eq] at left
  have both := congrArg (fun z : ℕ => z.testBit (((s*c^(j+step j*m)+d)%p)%H)) h.2
  simp [Nat.testBit_and, left, right] at both

end Sharp
