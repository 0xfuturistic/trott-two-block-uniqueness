import Frequency
import Classification
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

/-!
Count the unordered pairs of distinct offsets whose bases admit the
same two entries with possibly different real witnesses. The matching
bases are k² + r for r in the chosen pair of offsets.
-/
namespace Trott.Frequency
open Filter Real Finset Topology
open scoped Asymptotics

/-- All two-element subsets of {1, ..., k}, indexing unordered base pairs. -/
def allPairs (k : ℕ) : Finset (Finset ℕ) := (Ioc 0 k).powersetCard 2

/-- Each of the two bases admits the same second entry. -/
noncomputable def sharedPairs (k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (allPairs k).filter (fun t => ∃ a : ℕ, 1 ≤ a ∧
    ∀ r ∈ t, Admissible k a (k^2+r))

private def fiber (k i : ℕ) : Finset ℕ := Ioc (k / (i+2)) (k / (i+1))

private theorem mem_fiber {k i r : ℕ} (hr : 0 < r) :
    r ∈ fiber k i ↔ k / r = i+1 := by
  rw [fiber, mem_Ioc]
  exact (quotient_window (k := k) (a := i+1) (by omega) hr).symm

private theorem ordered {t : Finset ℕ} (ht : t.card = 2) :
    ∃ r s, r < s ∧ t = {r,s} := by
  obtain ⟨r,s,h,he⟩ := card_eq_two.mp ht
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨r,s,h,he⟩
  · exact ⟨s,r,h,he.trans (pair_comm r s)⟩

private theorem pair_in_fiber {k i : ℕ} {t : Finset ℕ} (ht : t.card = 2)
    (ht' : t ⊆ Ioc 0 k) :
    t ⊆ fiber k i ↔ ∀ r ∈ t, Admissible k (i+1) (k^2+r) := by
  obtain ⟨r,s,hrs,rfl⟩ := ordered ht
  have hr : 0 < r := (mem_Ioc.mp (ht' (by simp : r ∈ ({r,s} : Finset ℕ)))).1
  have hs : s ≤ k := (mem_Ioc.mp (ht' (by simp : s ∈ ({r,s} : Finset ℕ)))).2
  have hp := admissible_pair (k := k) (a := i+1) (by omega) (by omega)
    (show k^2+r < k^2+s by omega)
  simp only [insert_subset_iff, singleton_subset_iff, mem_fiber hr,
    mem_fiber (lt_trans hr hrs), forall_mem_insert, mem_singleton, forall_eq]
  rw [hp]
  constructor
  · rintro ⟨er,es⟩
    exact ⟨by omega,r,s,rfl,rfl,hr,hrs,hs,er,es⟩
  · rintro ⟨_,u,v,hu,hv,_,_,_,eu,ev⟩
    rw [show r = u by omega, show s = v by omega, eu, ev, and_self]

private theorem split (k : ℕ) :
    sharedPairs k = (range k).biUnion (fun i => (fiber k i).powersetCard 2) := by
  classical
  ext t
  rw [sharedPairs, mem_filter, allPairs, mem_powersetCard, mem_biUnion]
  constructor
  · rintro ⟨⟨hs,hc⟩,a,ha,h⟩
    obtain _ | i := a
    · omega
    have ht := (pair_in_fiber (i := i) hc hs).mpr h
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < t.card by omega)
    have er := (mem_fiber (mem_Ioc.mp (hs hr)).1).mp (ht hr)
    exact ⟨i,mem_range.mpr (by have := Nat.div_le_self k r; omega),
      mem_powersetCard.mpr ⟨ht,hc⟩⟩
  · rintro ⟨i,_,h⟩
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp h
    have hs : t ⊆ Ioc 0 k := by
      intro r hr
      have hh := mem_Ioc.mp (ht hr)
      exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hh.1,hh.2.trans (Nat.div_le_self _ _)⟩
    exact ⟨⟨hs,hc⟩,i+1,by omega,(pair_in_fiber hc hs).mp ht⟩

theorem sharedPairs_card (k : ℕ) : (sharedPairs k).card = count k := by
  rw [split, card_biUnion]
  · simp [card_powersetCard, fiber, Nat.card_Ioc, count, D]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro t hi hj
  obtain ⟨hi,hc⟩ := mem_powersetCard.mp hi
  obtain ⟨hj,_⟩ := mem_powersetCard.mp hj
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < t.card by omega)
  have rp : 0 < r := Nat.zero_lt_of_lt (mem_Ioc.mp (hi hr)).1
  have e := (mem_fiber rp).mp (hi hr)
  have f := (mem_fiber rp).mp (hj hr)
  omega

theorem sharedPairs_error (k : ℕ) :
    |((sharedPairs k).card:ℝ) - (π^2/6 - 3/2)*(k:ℝ)^2| ≤ (3/2)*(k:ℝ) := by
  rw [sharedPairs_card]
  exact count_error k

theorem sharedPairs_limit :
    Tendsto (fun k : ℕ => ((sharedPairs k).card:ℝ) / ((allPairs k).card:ℝ))
      atTop (𝓝 (π^2/3 - 3)) := by
  simpa only [sharedPairs_card, allPairs, card_powersetCard, Nat.card_Ioc,
    Nat.sub_zero] using limiting_proportion

end Trott.Frequency
