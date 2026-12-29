import Classification

/-! Theorem 1 follows from the classification with the same witness in both bases. -/
namespace Trott
open OMA.S_arxiv_2108_03664

/-- The smaller base needs a longer second block, but has length one. -/
theorem disjoint_lt {b c : ℕ} {x : ℝ} (hbc : b < c) (hb : Two b x) (hc : Two c x) : False := by
  have pair := (admissible_pair hb.cf.kp hb.cf.ap hbc).mp
    ⟨⟨x,hb,rfl,rfl⟩, ⟨x,hc,rfl,rfl⟩⟩
  obtain ⟨_,r,_,_,_,_,_,_,ha,_⟩ := pair
  have ha' : second x < b := by
    rw [← ha]
    exact (Nat.div_le_self _ _).trans_lt (limit_first hb)
  have one := hb.window.short ha'
  have pos := hc.window.positive
  have ord := length_strict hb.window hc.window hbc
  omega

theorem two_blocks_unique {b c : ℕ} {x : ℝ}
    (hb : Two b x) (hc : Two c x) : b = c := by
  rcases lt_trichotomy b c with h|h|h
  · exact (disjoint_lt h hb hc).elim
  · exact h
  · exact (disjoint_lt h hc hb).elim

theorem disjoint (b c : ℕ) (x : ℝ) :
    b ≠ c → IsTrott b x → IsTrott c x → False := by
  intro h hx hy
  exact h (two_blocks_unique (two_of_trott hx) (two_of_trott hy))
end Trott

/-!
The single endpoint condition at n = 2 suffices for uniqueness.
The comparison through the first block follows by taking a prefix.
-/
namespace Trott
open OMA.S_arxiv_2108_03664

theorem agrees_first_of_second {b : ℕ} {x : ℝ} (h : agrees b x 2) :
    agrees b x 1 := by
  change concatenatedPrefix b x 2 = word b x (concatenatedPrefix b x 2).length at h
  change concatenatedPrefix b x 1 = word b x (concatenatedPrefix b x 1).length
  rw [first_list]
  rw [second_list,List.length_append,word,List.ofFn_add] at h
  have he := congrArg (List.take (Nat.digits b (first x)).reverse.length) h
  rw [List.take_left, List.take_left' List.length_ofFn] at he
  exact he

theorem single_endpoint_unique {x : ℝ} {b c : ℕ} (hx : 0 < x) (h1 : x < 1)
    (hi : Irrational x) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : agrees b x 2)
    (g : agrees c x 2) : b = c :=
  two_blocks_unique
    ⟨hb,hx,h1,hi,agrees_first_of_second h,h⟩
    ⟨hc,hx,h1,hi,agrees_first_of_second g,g⟩

end Trott
