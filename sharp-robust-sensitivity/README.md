# Sharp robust sensitivity and a reverse inequality for Boolean functions

This directory contains the Lean proofs for the uniform Boolean cube.
The paper describes their scope and constants in Section 9.

## Reproducing the checks

Start in the directory containing this file and `lean-toolchain`.
Use [elan](https://lean-lang.org/install/) with `lake` on your path and Git
installed. The first run may download Lean, Mathlib and its cache.
Lean 4.34.1 and the Mathlib revision are pinned in the project.

```sh
lake exe cache get
lake build Positioning
lake env lean Positioning.lean
lake env leanchecker --fresh Positioning
```

[Positioning.lean](Positioning.lean) imports the results and prints the
axiom dependencies of 12 declarations. Each list should contain only
`propext`, `Classical.choice` and `Quot.sound`. The last command asks the
Lean kernel to replay the declarations in a fresh environment. It can
finish successfully without printing anything.

To verify the files included here, run `shasum -a 256 -c SHA256SUMS`
in this directory.

## Reading the statements

At a uniform input to a Boolean function, let s count individual bit
flips that change the answer. Draw a Fourier set with probabilities
given by the squared Fourier coefficients and let Z count its coordinates.
The code uses `Strip.Word n` for functions from `Fin n` to `Bool`.
The statements below are in the namespace `Pulse`.

| Source | What to inspect |
|---|---|
| [PulseBase](Positioning/PulseBase.lean) and [PulseWal](Positioning/PulseWal.lean) | Signs, sensitivity, Fourier coefficients and normalization |
| [PulseForward](Positioning/PulseForward.lean) | `factorial_moment` and `forward_moment` give the forward comparison with multiplier 104976 k/log k for integers k ≥ 2. |
| [PulseLowMoment](Positioning/PulseLowMoment.lean) | `moment_lower` and `factorial_lower` give lower examples for k ≥ 6. |
| [PulseTail](Positioning/PulseTail.lean) | `fourier_decay` gives the upper tail bound starting at d ≥ 419904 aD for a ≥ 4, with D the sensitivity bound. |
| [PulseLowTail](Positioning/PulseLowTail.lean) | `fourier_lower` gives lower examples for 0 < d ≤ min(n,D²). |
| [PulseReverseAll](Positioning/PulseReverseAll.lean) | `first_moment`, `second_moment` and `reverse_all` include the reverse comparison with multiplier 32k. |

The smaller forward constant, the asymptotic reverse upper multiplier,
the approximation corollary and the extensions beyond the uniform cube
have written proofs in the paper. These include the permutation argument
in Proposition 6. The optimal order of the reverse multiplier remains open.
