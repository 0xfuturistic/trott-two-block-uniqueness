# Two-block uniqueness for Trott numbers

[Download the paper (PDF)](https://raw.githubusercontent.com/0xfuturistic/trott-two-block-uniqueness/v1.0/Two_Block_Uniqueness_Trott_Numbers.pdf) · [Lean statements](Lean/Results.lean) · [Verification guide](VERIFICATION.md)

An irrational number in (0, 1) is a Trott number in base *b* if its base-*b* digits
are obtained by concatenating its continued fraction entries, each written in base *b*.
For a fixed irrational number, agreement through the first two blocks determines
the base. The first block alone can match in two bases.

This repository contains the paper and its companion, **Online Resource 1**.
The repository root corresponds to the `Supplement` directory on page 9.

## Verify the results

Install Python 3.9 or later, Git and [Elan](https://lean-lang.org/install/) with Lake.
The project pins [Lean 4.33.1](Lean/lean-toolchain) and [Mathlib with its dependencies](Lean/lake-manifest.json).
Run this command from the repository root.

```sh
python3 -B verify.py --lean
```

The first run needs internet access and several gigabytes of free disk space.
The command checks the arithmetic, compiles the Lean proofs in a clean directory
and replays the logical declarations in a fresh kernel. For the arithmetic checks
alone, run `python3 -B verify.py`. No Python packages are required.

## Inspect the evidence

- [Lean verification log](Checked/lean.log) covers 30 named theorems, including the original conjecture.
- [Residue trace](Checked/spacing.tsv) records all 3,659 modulus trials for 3,654 triples. [Two independent calculations](Arithmetic/compare_spacing.py) check every row.
- [The bounds script](Arithmetic/bounds.py) verifies the numerical estimates in §§5.1–5.3. See the [arithmetic log](Checked/arithmetic.log).

The proof was submitted by the author ([@0xfuturistic](https://github.com/0xfuturistic)) in
[PR 329341](https://github.com/lefttosolve2/open-math-agents/pull/329341), merged on 22 December 2026.
The [verification guide](VERIFICATION.md) distinguishes that proof from the extended companion.
The paper describes the use of AI and the author's responsibility for the work.

The code is available under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
