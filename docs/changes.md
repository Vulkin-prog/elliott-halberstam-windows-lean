# Changes of proof and scope

The reference is [version 1](https://doi.org/10.5281/zenodo.25484619). This file records mathematical changes and identifies inputs still needed.

## Scales

The finite grid is a finset of real numbers obtained from an integer interval. The lemma `mem_grid` recovers the definition in §1. The proof of positivity of the shift uses the elementary lower bound h ≥ b/2. The exact budget Q Xᵇ = X exp(−L^(1/3)) separates the savings in the modulus sum from the transform estimates.

## Scope of the main assertions

The same height must be used for every modulus. Moving a supremum in the residue class sum past this height is not assumed. The estimate for the sum with signs in Theorem 2.1 remains a conjecture.

## Proposition 13.1

The proof in [Strip](../Windows/Strip.lean) obtains a finite majorization for independent logarithmic bounds on the two edges. In the half-plane, a displacement η > 0 of two logarithms makes the analytic majorant regular on the closed strip. Phragmén–Lindelöf applies for each η. We take η to zero before shrinking the enlarged boundary interval to its original length. The argument works when the transform vanishes.

[Width](../Windows/Width.lean) gives an interpolation between the two conclusions. A left tail bound with exponent b − a + ε, a ≥ 0, and the original right tail imply

    (1 + a) · (2/π) arctan(exp(−πT)) ≤ b/2 + 2ε.

Thus the lower limit is at least log cot(πb/(4(1+a)))/π. Taking a = 0 and a = b+1 gives exactly the two published bounds. The lower limit is written using eventual lower bounds and includes widths tending to infinity. The interpolation is a consequence of the same harmonic measure calculation.
