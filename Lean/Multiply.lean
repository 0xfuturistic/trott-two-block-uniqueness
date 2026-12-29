import Classification

/-!
Sharp multiplicity for a fixed pair of continued fraction entries.
This companion file builds on Trott.admissible_pair and is separate from the
original submitted proof of two-base disjointness.
-/
namespace Trott

/-- Each of the h bases may use its own irrational witness. -/
def ManyBases (k a h : ℕ) : Prop :=
  ∃ f : Fin h → ℕ, StrictMono f ∧ ∀ i, Admissible k a (f i)

/-- For at least two bases the number of offsets controls realizability. -/
theorem manyBases_iff {k a h : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hh : 2 ≤ h) :
    ManyBases k a h ↔ h ≤ k / a - k / (a+1) := by
  let z : Fin h := ⟨0,by omega⟩
  constructor
  · rintro ⟨f,mono,w⟩
    have grow (i : ℕ) (hi : i < h) : f z + i ≤ f ⟨i,hi⟩ := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have hi' : i < h := by omega
        have h1 := ih hi'
        have h2 := mono (show (⟨i,hi'⟩ : Fin h) < ⟨i+1,hi⟩ from Fin.mk_lt_mk.mpr (by omega))
        omega
    let e : Fin h := ⟨h-1,by omega⟩
    have ends : f z + (h-1) ≤ f e := grow (h-1) (by omega)
    have hlt : f z < f e := by omega
    obtain ⟨_,r,s,br,cs,hr,hrs,_,qr,qs⟩ :=
      (admissible_pair hk ha hlt).mp ⟨w z,w e⟩
    have lo := ((quotient_window ha hr).mp qr).1
    have hi := ((quotient_window ha (by omega : 1 ≤ s)).mp qs).2
    omega
  · intro bound
    let r (i : Fin h) := k / (a+1) + 1 + i.val
    have loc (i : Fin h) : k / (a+1) < r i ∧ r i ≤ k / a := by
      have := i.isLt
      unfold r
      omega
    have pos (i : Fin h) : 1 ≤ r i := Nat.lt_of_le_of_lt (Nat.zero_le _) (loc i).1
    have eq (i : Fin h) : k / r i = a := (quotient_window ha (pos i)).mpr (loc i)
    have up (i : Fin h) : r i ≤ k := (loc i).2.trans (Nat.div_le_self _ _)
    have inc : StrictMono r := by
      intro i j lt
      exact Nat.add_lt_add_left (Fin.lt_def.mp lt) _
    let f (i : Fin h) := k^2 + r i
    have fm : StrictMono f := by
      intro i j lt
      exact Nat.add_lt_add_left (inc lt) _
    have pair (i j : Fin h) (lt : i < j) : Admissible k a (f i) ∧ Admissible k a (f j) := by
      have h2 : 2 ≤ k := by have := pos i; have := inc lt; have := up j; omega
      exact (admissible_pair hk ha (fm lt)).mpr
        ⟨h2,r i,r j,rfl,rfl,pos i,inc lt,up j,eq i,eq j⟩
    refine ⟨f,fm,?_⟩
    intro i
    by_cases hz : 0 < i.val
    · exact (pair z i (Fin.lt_def.mpr hz)).2
    · exact (pair i ⟨1,by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).1

/-- The least first entry for a fixed second entry and multiplicity. -/
theorem manyBases_least {a h : ℕ} (ha : 1 ≤ a) (hh : 2 ≤ h) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ManyBases k a h} (a*((a+1)*(h-1)+1)) := by
  let K := a*((a+1)*(h-1)+1)
  have he : h-1+1 = h := by omega
  have e : (a+1)*(h-1)+1 = a*(h-1)+h := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, he]
  constructor
  · have kp : 1 ≤ K := Nat.mul_pos ha (by omega)
    refine ⟨kp,(manyBases_iff kp ha hh).mpr ?_⟩
    have upper : K/(a+1) < a*(h-1)+1 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      unfold K
      nlinarith
    have lower : K/a = a*(h-1)+h := by unfold K; rw [Nat.mul_div_cancel_left _ ha,e]
    omega
  · intro k mem
    obtain ⟨hk, hmany⟩ := mem
    have b := (manyBases_iff hk ha hh).mp hmany
    have l := (Nat.le_div_iff_mul_le ha).mp (show k/(a+1)+h ≤ k/a by omega)
    have u := (Nat.div_lt_iff_lt_mul (by omega : 0 < a+1)).mp
      (show k/(a+1) < k/(a+1)+1 by omega)
    have k1 : a*(h-1) ≤ k/(a+1) := by
      have q := congrArg (fun n : ℕ => a*n) he
      nlinarith
    rw [e,Nat.mul_comm]
    exact (Nat.mul_le_mul_right a (Nat.add_le_add_right k1 h)).trans l

end Trott
