import Trott
import Multiply
import FrequencyPairs
import PaperBounds

/-! The companion's entry point. The statements below follow manuscript order.
The proof of Theorem 1 goes through Theorem 2, the directed inequality of
Theorem 4, and Theorem 5. All imported proofs are checked again by Replay. -/

-- Theorem 1 and the original question
#check Trott.single_endpoint_unique
#check Trott.original_solution
#check Trott.one_block_example

-- Theorem 2 and its counting consequences
#check Trott.admissible_pair
#check Trott.manyBases_iff
#check Trott.manyBases_least
#check Trott.Frequency.sharedPairs_error
#check Trott.Frequency.sharedPairs_limit

-- Theorems 4 and 5
#check Trott.exact_minimum
#check Trott.exact_minimum_extended
#check Trott.shift_obstruction
#check Pade.double_gap
