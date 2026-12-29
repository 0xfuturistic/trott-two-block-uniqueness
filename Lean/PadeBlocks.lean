import Interpolation

noncomputable section
namespace Pade

/-- A retained group of exponents with its common power of t factored out. -/
def exponentBlock (m l offset : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l+1), t^j * (-1:ℝ)^(2*m+l-(offset+j)) *
    ((2*m+l).choose (offset+j):ℝ) * (wt (holes m l) (offset+j):ℝ)

/-- The integral of x^i (1-x)^l on the unit interval. -/
def moment (i l : ℕ) : ℝ :=
  (i.factorial : ℝ) * l.factorial / (i+l+1).factorial

/-- Coefficients obtained by integrating the expansion of (a-buv)^l. -/
def betaBlock (m l : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l+1),
    (l.choose j : ℝ) * a^(l-j) * (-b)^j *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l

end Pade
end
