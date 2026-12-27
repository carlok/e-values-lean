# Factorisation in the ring of values of E-functions, in Lean 4

The Lean files behind the paper [*Factorisation in the ring of values of E-functions: a proof checked in Lean*](paper/verified.pdf) (source in `paper/verified.tex`).

**The mathematics, the Lean files and the paper were written by Claude (Anthropic), an AI system, in sessions directed by Carlo Perassi.
No human referee has read them.** Lean checks the proofs. Whether the statements say what they should is for the reader to judge;
the two files to read are [EValues/Paper.lean](EValues/Paper.lean) and [EValues/PaperUnits.lean](EValues/PaperUnits.lean).

## What is proved

𝐄 is the ring of values, at algebraic points, of E-functions in the strict sense.

| Statement | Lean |
|---|---|
| 𝐄 is a directed union of coordinate rings of connected linear algebraic groups, along surjective homomorphisms | `EValues.Paper.tower` |
| 𝐄 is integrally closed and coherent | `Paper.isIntegrallyClosed`, `Paper.coherent` |
| The units of 𝐄 are the numbers α·exp(β), with α ≠ 0 and β algebraic (theorem of Hatsuwr's library) | `Paper.isUnit_iff` |
| Every non-zero element is, uniquely up to units, an exponential sum times an element that no exponential sum divides, except the units | `Paper.exists_decomposition`, `Paper.decomposition_unique` |
| An element of the second kind has finitely many divisors up to units | `Paper.finite_divisors` |
| a·J₀(α) + b·J₀′(α) + ξ is a prime element of 𝐄, for algebraic α ≠ 0, (a, b) ≠ (0, 0) and every exponential sum ξ | `Paper.prime_J0_deriv_add_exp` |
| J₀(1) is a prime element of 𝐄 | `Paper.prime_J0_one` |

No theorem has an unproved hypothesis. Each uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Build and check

```bash
lake exe cache get
```

```bash
lake build
```

```bash
sh tools/check.sh
```

The last command prints the axioms of every theorem that the paper cites. With `sh tools/check.sh nanoda` it also exports them, with
everything they depend on, and has them checked by [nanoda](https://github.com/ammkrn/nanoda_lib), which is independent of Lean's kernel.
The script takes `leanexport` and `nanoda_bin` from the toolchain folder, where the 4.37.0 toolchain used here has them;
this takes a few minutes, 4 GB of memory and 2 GB of disk.

## The two parts

- `EValues/`: 99 files written for this project.
- `StrictEUnit/`: 983 files of [strict-e-unit-classification](https://github.com/Hatsuwr/strict-e-unit-classification) by Hatsuwr, version 1.0.2,
  developed with an AI assistant powered by OpenAI. They contain Lean proofs of the theorems of André and of Beukers that are needed here, and of
  the description of the units of 𝐄. The library was written for Lean 4.19 and is carried over here to Lean 4.37. In 557 files the code
  is changed, in 103 more only the imports; the first line of each says so. The other 323 are as published. Files that are not needed here are left out.

The library uses Mathlib, [TauCeti](https://github.com/TauCetiProject/TauCeti) and
[formal-papers](https://github.com/google-deepmind/formal-papers).

## Licence

Apache License 2.0, see [LICENSE](LICENSE). The notice of Hatsuwr's library is in [StrictEUnit/NOTICE](StrictEUnit/NOTICE).
