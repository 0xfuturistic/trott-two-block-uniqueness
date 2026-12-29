import SharpCensus
import OrbitProof

namespace Sharp
open Close (M period period_sound power_residue)

variable {k r s b c L m : ℕ}

/-- The first three exponents are distinct transient states. The rest
reduce to representatives 4 through 63 with period 60. -/
private theorem reduce_exp (hL : 1 ≤ L) (hp : b^4 ≡ b^64 [MOD M]) :
    ∃ i z : ℕ, 1 ≤ i ∧ i ≤ 63 ∧ L = i + step i * z ∧ b^i ≡ b^L [MOD M] := by
  by_cases h : 4 ≤ L
  · let i := 4 + (L-4)%60
    have hi : 4 ≤ i := by unfold i; omega
    have hmod : i%60 = L%60 := by unfold i; omega
    refine ⟨i,(L-4)/60,by omega,by unfold i; omega,?_,?_⟩
    · rw [step, Nat.ble_eq.mpr hi]
      change L = i + 60*((L-4)/60)
      unfold i
      omega
    · have hrep := power_residue hp hi
      rw [hmod] at hrep
      exact hrep.symm.trans (power_residue hp h)
  · exact ⟨L,0,hL,by omega,by rw [mul_zero,add_zero],Nat.ModEq.refl _⟩

/-- A raw difference in (−a,d) has a unique residue after addition of a.
Folding at half the modulus preserves a bound for the scan distance. -/
private theorem folded {u v x y a d K : ℕ}
    (hu : u < M) (hv : v < M) (hu' : u ≡ x [MOD M]) (hv' : v ≡ y [MOD M])
    (h₁ : y < x+a) (h₂ : x < y+d) (ha : a ≤ K) (hd : d ≤ K) (hi : 2*K < M) :
    Nat.dist (Nat.min u (M-u)) (Nat.min v (M-v)) ≤ K ∧
    (u+M+a-v)%M = x+a-y := by
  have he : (u+M+a-v)%M = x+a-y := by
    refine Nat.ModEq.eq_of_lt_of_lt ?_ (Nat.mod_lt _ (by decide)) (by omega)
    apply (Nat.mod_modEq _ M).trans
    apply Nat.ModEq.add_right_cancel' v
    rw [Nat.sub_add_cancel (by omega : v ≤ u+M+a)]
    apply (((hu'.add_right M).add_right a)).trans
    apply Nat.ModEq.trans _ (((hv'.symm).add_left (x+a-y)))
    rw [Nat.sub_add_cancel h₁.le,add_right_comm]
    exact Nat.modEq_iff_dvd.mpr (by simp)
  refine ⟨?_,he⟩
  have ez := Nat.mod_add_div (u+M+a-v) M
  rw [he] at ez
  unfold Nat.dist
  dsimp only [Nat.min_def]
  unfold M at *
  split_ifs <;> omega

/-- Each actual exponent is represented by a table index. Both its
residue and the original exponent progression are retained. -/
private theorem mapped (hp : period k k = true) (hr : 1 ≤ r) (ht : r ≤ k)
    (hb : b = k^2+r) (hL : 1 ≤ L) :
    ∃ I t : ℕ, I < 63*k ∧ off I = r ∧ base k I = b ∧
      L = expn I + step (expn I)*t ∧ residue k I ≡ r*b^L [MOD M] := by
  have hper := period_sound hp hr ht
  rw [← pow_two,← hb] at hper
  obtain ⟨i,t,hi,hmax,hE,hres⟩ := reduce_exp hL hper
  let I := (r-1)*63+(i-1)
  have ho : off I = r := by
    change I/63 + 1 = r
    unfold I
    omega
  have hb' : base k I = b := by rw [base,ho,← pow_two,hb]
  have hi' : expn I = i := by
    change I%63 + 1 = i
    unfold I
    omega
  refine ⟨I,t,by unfold I; omega,ho,hb',by rw [hi',hE],?_⟩
  rw [residue,ho,hb',hi']
  exact (Nat.mod_modEq _ M).trans (hres.mul_left r)

/-- The finite check covers every strictly forbidden integer. In
particular, the two inequalities of the conclusion retain equality
at their boundary values. -/
theorem small_spacing :
    ∀ (k r s b c L m : ℕ), 2 ≤ k → k ≤ 28 → 1 ≤ r → r < s → s ≤ k →
      b = k^2+r → c = k^2+s → 1 ≤ L → 1 ≤ m →
      r*b^L+(s*c-r*b) ≤ s*c^m ∨ s*c^m+(s*c-r*b)+2*(k^2-(if k=2 then 1 else 0)) ≤ r*b^L := by
  intro k r s b c L m hk hk' hr hrs hs hb hc hL hm
  by_contra! h
  have hrow := certified k hk (by omega)
  rw [result,Bool.and_eq_true] at hrow
  obtain ⟨I,l,hi,ho,hb',hL',hu⟩ := mapped hrow.1 hr (hrs.le.trans hs) hb hL
  obtain ⟨J,n,hj,hp,hc',hm',hv⟩ := mapped hrow.1 (by omega) hs hc hm
  have hlt : off I < off J := by rw [ho,hp]; exact hrs
  have hne : I ≠ J := by intro he; rw [he] at hlt; omega
  have hth : threshold k I J = s*c-r*b := by rw [threshold,ho,hp,hb',hc']
  have hbnd : (s*c-r*b)+2*(k^2-(if k=2 then 1 else 0)) ≤ radius k := by
    have hsize := Nat.mul_le_mul hs (show c ≤ k^2+k by omega)
    rw [radius, ← pow_two]
    omega
  have hlim : 2*radius k < M := by
    have hsq := Nat.mul_le_mul hk' hk'
    have hmax := Nat.mul_le_mul hk' (Nat.add_le_add hsq hk')
    unfold radius M
    omega
  have hd : r*b^L < s*c^m + ((s*c-r*b)+2*(k^2-(if k=2 then 1 else 0))) := by omega
  obtain ⟨hnears,hed⟩ := folded (Nat.mod_lt _ (by decide : 0 < M))
    (Nat.mod_lt _ (by decide : 0 < M)) hu hv h.1 hd (by omega) hbnd hlim
  have he : delta k I J = r*b^L+(s*c-r*b)-s*c^m := by rw [delta,hth]; exact hed
  have hd0 : 0 < delta k I J := by omega
  have hd1 : delta k I J < 2*threshold k I J+2*(k*k-(if k=2 then 1 else 0)) := by
    rw [← pow_two]
    omega
  have ht := Sieve.verifyPlain_sound hrow.2 hi hj hne hnears
  rw [test,Nat.blt_eq.mpr hlt,Nat.blt_eq.mpr hd0,Nat.blt_eq.mpr hd1] at ht
  have ha := block_sound ht l n
  apply ha
  rw [ho,hp,hb',hc',← hL',← hm',hth,he]
  omega

end Sharp
