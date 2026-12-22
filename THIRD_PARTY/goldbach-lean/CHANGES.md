# Bombieri–Vinogradov in the second proof

## Origin

* [Steve Hubbard, GoldbachLean](https://github.com/sthubbar/goldbach-lean/tree/4d87394fed5e86a866ec2335621dc1b57f2e0c9d/entries/bombierivinogradov1965), `entries/bombierivinogradov1965`. The cited revision is the one for [Palomar 2026-10-22-000026, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-22-000026&version=1), on Lean and Mathlib 4.35.0-rc3. The [upstream disclosure](https://github.com/sthubbar/goldbach-lean/blob/4d87394fed5e86a866ec2335621dc1b57f2e0c9d/entries/bombierivinogradov1965/formalization.yaml) identifies the lab's own Lean code as AI-written (Claude, Anthropic), under the direction of Steve Hubbard.
* The selected files include work of the PrimeNumberTheoremAnd contributors. The upstream [NOTICE](NOTICE) and [PORTING.md](PORTING.md) are preserved verbatim. Their file paths and counts refer to the upstream repository. The upstream licence is identical to [Apache 2.0](../../LICENSE) at this repository's root.
* This port to Lean and Mathlib 4.37.1 was prepared and checked by OpenAI Codex (GPT-6) as part of Brice Pouly's formalization project. [source.json](source.json) records the source Git object and the local SHA-256 digest for every file under [LeanLab](../../LeanLab). Upstream authors and registry reviewers have no responsibility for this adaptation.

## Scope of the port

The 67 modules are the dependencies of `PNTPort.BV.FromSW`, `PNTPort.PsiChi.SiegelWalfisz` and `PNTPort.BVMax.Grid` within `LeanLab` after deduplication. The argument uses the classical result for von Mangoldt sums, including the maximum over the sharp cutoff. The reductions to prime counting and some applications from other upstream files are omitted. Each included file has a modification notice. Whitespace at line ends and at the end of files is normalized. Seven files have further changes.

| File under `LeanLab/PNTPort` | Changes |
| --- | --- |
| `BV/Hyperbolic.lean` | Rename the interval integral of a finite sum to `integral_finsetSum`. |
| `BV/Vaughan.lean` | Qualify `ArithmeticFunction.one_apply` and `ArithmeticFunction.mul_apply`. The product is Dirichlet convolution. |
| `DirichletZF/ZeroFreeAll.lean` | Expand the compact set as an intersection for the closedness proof and remove one redundant simplifier argument. |
| `StrongPNT/MellinCalculus.lean` | Import `Auxiliary` through Zeta23. Use null-measurability for the piecewise integral and monotonicity of restriction under set inclusion. |
| `StrongPNT/MediumPNT.lean` | Reuse the Zeta23 versions of `ZetaBounds` and `ZetaConj` together with the file below. Adjust neighbourhood membership and the almost-everywhere subset proof. |
| `StrongPNT/StrongPNT.lean` | Use `Zeta23.FromPNTPlus.StrongPNTPrefix` through `ZerosBound`. Resume the upstream development at `JBlaschke`, open `Classical` locally in the file and adjust a division identity after simplification. |
| `StrongPNT/ZetaBoundsExtra.lean` | Extract the extra statements and general holomorphy argument from `StrongPNT/ZetaBounds.lean`. Use the proved exponent-nine estimates in Zeta23 by converting real powers with integral exponent. |

The shared Zeta23 files are from the pinned [prime variance project](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce/Zeta23/FromPNTPlus). [Level.lean](../../Direct/Level.lean) composes the ported results. [Sharp.lean](../../Direct/Sharp.lean) handles the choice of a residue and endpoint separately for every modulus. The [audit](../../scripts/direct.py) follows references into both developments.
