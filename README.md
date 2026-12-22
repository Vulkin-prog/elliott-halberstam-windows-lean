# Dirichlet zeros in a common window

Lean formalization of [Brice Pouly, *A criterion for the Elliott–Halberstam conjecture using Dirichlet zeros in a common window*](https://doi.org/10.5281/zenodo.25484619)
([Hexagon 2612.05418v1](https://hexagonmath.org/2612.05418v1)).

All 14 numbered results have Lean proofs. Work on the independent statement comparison is in progress. The paper characterizes the Elliott–Halberstam conjecture by an estimate for a signed sum of zeros. The estimate itself is open.

## Build

Use Lean and Mathlib **4.37.1**. The manifest pins the library and the
[prime variance development](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce).
From the project directory, run

~~~sh
lake exe cache get
lake build
~~~

[Statement and proof map](docs/proof-map.md) · [Proof changes and difficulties](docs/changes.md)

The project is intended for a single Palomar comparison. The source of the
mathematical statements is the first edition of the paper. New Lean code is
licensed under Apache 2.0. See [NOTICE](NOTICE) for attribution.
