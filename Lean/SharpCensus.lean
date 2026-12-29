import Hints

namespace Sharp
private theorem start (W : Witness) : Complete W 2 := by
  intro k hk he
  omega
private theorem add_row (W : Witness) {k : ℕ} (h : Complete W k) (e : result W k = true) :
    Complete W (k+1) := by
  intro i hi hl
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with he|he
  · exact he.symm ▸ e
  · exact h i hi he

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16384 in
theorem certified : Complete hints 29 := by
  iterate 27
    refine add_row hints ?_ (by decide +kernel)
  exact start hints
end Sharp
