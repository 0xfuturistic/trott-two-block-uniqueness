# Verification guide

[Two-block uniqueness for Trott numbers (PDF download)](https://raw.githubusercontent.com/0xfuturistic/trott-two-block-uniqueness/v1.0/Two_Block_Uniqueness_Trott_Numbers.pdf) by Diego Estevez, Divine Research.

## Verification

Run the following commands from this directory. The first two need only Python 3.9 or later and its standard library.

| Command | Checks |
| --- | --- |
| `python3 -B verify.py --quick` | File hashes, original proposition, regeneration of all modular hints, rational bounds and small tests |
| `python3 -B verify.py` | All the above, plus both full orbit calculations, the complete trace and additional analytic tests |
| `python3 -B verify.py --lean` | All the above, then strict compilation and fresh Lean kernel replay of the paper companion |
| `bash Export/verify.sh` | Separate verification of the original public submission |

The Lean commands use Git, [Elan](https://lean-lang.org/install/) and Lake. The first run downloads Mathlib and the cache for the required modules, which can occupy several gigabytes. The companion uses the committed [Lake manifest](Lean/lake-manifest.json). Both projects pin Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Append `--jobs 2` to the companion command to build two independent modules concurrently.

For an existing installation with the pinned Lean executable on `PATH` and compiled Mathlib and dependencies on `LEAN_PATH`, use `python3 -B verify.py --lean --local --jobs 2` or `bash Export/verify.sh --local`. The [companion log](Checked/lean.log) and [original log](Checked/export.log) use preinstalled libraries. Network installation was not tested.

## Reading the proof

Start in [Results.lean](Lean/Results.lean). Two different bases may admit the same pair of partial quotients with different irrational witnesses. Theorem 2 classifies those pairs. Theorem 1 rules out a common witness.

| Result | Declaration | Source |
| --- | --- | --- |
| Theorem 1 and the original question | `Trott.single_endpoint_unique`, `Trott.original_solution` | [Uniqueness](Lean/Uniqueness.lean), [Trott](Lean/Trott.lean) |
| One block can agree in both bases | `Trott.one_block_overlap`, `Trott.one_block_example` | [Trott](Lean/Trott.lean) |
| Theorem 2 | `Trott.admissible_pair` | [Shared entries](Lean/Shared.lean), [Classification](Lean/Classification.lean) |
| Multiplicity and its sharp minimum | `Trott.manyBases_iff`, `Trott.manyBases_least` | [Multiply](Lean/Multiply.lean) |
| Error at most 3k/2 and limiting frequency π²/3 − 3 | `Trott.Frequency.sharedPairs_error`, `Trott.Frequency.sharedPairs_limit` | [Pairs](Lean/FrequencyPairs.lean), [Asymptotic](Lean/Frequency.lean) |
| Theorem 4, its extension and sharpness at k = 2 | `Trott.exact_minimum`, `Trott.exact_minimum_extended`, `Trott.shift_obstruction` | [Exact](Lean/Exact.lean) |
| Theorem 5, with the factor 2 | `Pade.double_gap` | [DoubleGap](Lean/DoubleGap.lean) |

Both the exact minimum and the classification use `Trott.directed_spacing`. For k up to 28 it invokes [the finite proof](Lean/FiniteLink.lean). For larger k it uses the rational separation bound for large exponents. The exact minimum is attained at (1,1) with L ≥ 0 and m ≥ 1. The proof covers shifts through k² for k ≥ 3 and through 3 for k = 2. The two counting results reuse the same integer interval in `Trott.quotient_window`.

## Arithmetic

- [spacing.py](Arithmetic/spacing.py) enumerates residues until repetition and sweeps the two sorted orbits. [periods.py](Arithmetic/periods.py) proves a period identity for each orbit by modular exponentiation and uses binary search. [compare_spacing.py](Arithmetic/compare_spacing.py) compares both results row by row with [the trace](Checked/spacing.tsv). Its columns give k, r, s, modulus, two orbit sizes and the two directed gaps in the order g₋, g₊.
- Of 3,654 triples, 3,650 pass at A, three more at 16A and the last at 29A. The 3,659 rows include the five failed trials. For (11,7,10), g₊ rises from 482 at A and 16A to 5,858 at 29A, above the required 656.
- Lean handles the finite range independently. Exponents past the first three split into 60 residue classes. [hints.py](Arithmetic/hints.py) groups 1,020 phase pairs under 309 hints. [The finite check](Lean/SharpCensus.lean) verifies the proposed periods and disjointness by kernel reduction. No Lean proof invokes Python.
- Run `python3 -B Arithmetic/bounds.py` alone to check the fixed comparisons in §§5.1–5.3 with exact rational arithmetic. The interval tests in §2 and the extra [analytic tests](Arithmetic/analytic_tests.py) are samples. See [the recorded output](Checked/arithmetic.log).
- The complete Lean proof of Theorem 5 uses an omitted-node recurrence and q = 0.958. The paper uses divided differences and q = 0.96. [PaperBounds.lean](Lean/PaperBounds.lean) verifies the final inequalities of §§5.2–5.3 for the latter choice.

## What the verifier trusts

[build.py](Lean/build.py) compiles the modules reachable from Results in a clean directory, with warnings treated as errors. [Replay.lean](Lean/Replay.lean) imports only library dependencies and submits the project's logical declarations to a fresh kernel. It rejects added axioms, checks 30 named theorems and permits only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies. The log separately counts unsafe or partial compiler declarations omitted from replay. The trust base includes Lean, its kernel and the imported libraries. The checksums detect changes relative to this distribution.

## Public submission and credit

The proof was submitted by the author ([@0xfuturistic](https://github.com/0xfuturistic)) in [PR 329341](https://github.com/lefttosolve2/open-math-agents/pull/329341), merged on 22 December 2026.

The original [statement](https://github.com/lefttosolve2/open-math-agents/blob/cf14c42587ae66ebff248bb2244ca0a4827f6593/statements/arxiv-2108.03664.lean) and [proof](https://github.com/lefttosolve2/open-math-agents/blob/cf14c42587ae66ebff248bb2244ca0a4827f6593/proofs/arxiv-2108.03664.lean) are unchanged in [Export](Export/). The original template contains an unfinished theorem. Its verifier omits that placeholder during replay and checks the target of `OMA.solution`. The [original checker report](Checked/original-checker.json) concerns that submission alone.

The companion reorganizes and extends the public proof. [TrottSpec.lean](Lean/TrottSpec.lean) narrows the imports and turns the original target into a proposition. The verifier compares every definition and quantifier against the archived statement. Both developments used extensive AI assistance, as described in the paper. The upstream [license](LICENSE) and [notice](NOTICE) are included.
