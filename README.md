# Lean proofs for papers by Riad Darwish

Each folder holds the Lean 4 project posted with one paper. Its files are identical to those in the paper's Zenodo record. To check them against the manifest posted there, run `shasum -a 256 -c SHA256SUMS` inside the folder.

| Paper | Record | Lean project | What the Lean proves |
| --- | --- | --- | --- |
| *Exposing a whole generator in a random Cayley graph* | [10.5281/zenodo.25776339](https://doi.org/10.5281/zenodo.25776339) | [exposing-a-whole-generator](exposing-a-whole-generator/) | Theorem 1, end to end. Fix a sufficiently large k. The random Cayley graph of SL₂(𝔽_p) on k uniform generators has every nontrivial eigenvalue of absolute value at most 2√(2k−1) + 2k^(−1/2−1/4000), with probability tending to 1 as p → ∞. |
| *Sharp robust sensitivity and a reverse inequality for Boolean functions* | [10.5281/zenodo.25791860](https://doi.org/10.5281/zenodo.25791860) | [sharp-robust-sensitivity](sharp-robust-sensitivity/) | On the uniform Boolean cube: the forward comparison of sensitivity and Fourier moments (multiplier 104976 k/log k), the reverse comparison (multiplier 32k), the Fourier tail bound, and lower examples for each. The paper's sharper constants and extensions have written proofs only (Section 9). |

## Checking a proof

Install [elan](https://lean-lang.org/install/). Then, in a project folder, run:

```sh
lake exe cache get   # downloads the pinned Mathlib build
lake build           # compiles the proofs
```

Each folder's README gives the full sequence. That includes the axiom report, which should list only `propext`, `Classical.choice` and `Quot.sound`. It also includes a kernel replay in a fresh environment with `leanchecker`. The build and the axiom report also run automatically on every push; see [the workflow](.github/workflows/build.yml).

A kernel-checked proof is only as good as its statement, so read the statements first. For the Cayley graph paper, [Check.lean](exposing-a-whole-generator/Check.lean) restates Theorem 1 using only Lean and Mathlib definitions, and proves it by applying the main theorem.

## How these were made

These projects were produced with the author's own multi-agent research harness, in which the author managed the AI agents and directed the project. AI agents from the Astra, Opus and Neon families contributed to the research behind these papers, their Lean formalizations and their review. Before each paper was posted, its project was compiled from scratch and its axioms were checked. The Lean kernel then replayed it in a fresh environment. The author takes full responsibility for the content of this repository.

## License

The code is released under the [Apache License 2.0](LICENSE), the usual license for Lean projects. The same files are also available under CC BY 4.0 in the Zenodo records.
