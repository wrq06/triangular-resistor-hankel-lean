# A Lean proof of the corrected Evans–Hendel Hankel determinant

This is a self-contained source package, apart from Lean and Mathlib, for
the corrected all-orders formula in §13 of Evans and Hendel,
[*An Infinite 2-Dimensional Array Associated With Electric Circuits* (2022)](https://www.fq.math.ca/Papers1/60-5/evans.pdf).
The finite-network reduction rules are from §4, Figures 5–8 of the
[companion paper](https://arxiv.org/pdf/2207.11207).

Let L_s be the paper's left diagonal, obtained from triangle (row 2s−1,
diagonal 1) after s Δ–Y/Y–Δ reductions of a unit triangular grid. Set
u_k = 2 · 16^k · L_{k+2}. For a j-by-j matrix,

    det [u_(a+b)]_(0 ≤ a,b < j) = 9^(j(j−1)/2).

The displayed matrix in Conjecture 13.1 has j+1 rows and columns, but
its right-hand side uses the exponent for j rows and columns.
As printed, its j=2 case predicts 9 for a 3-by-3 determinant; the exact
value is 729. These are proved as separate theorems.

## Formal scope

- `CircuitArray.original_grid_Hankel_det` starts with a finite unit
  triangular grid of any size n ≥ 8j. The statement refers to the actual
  finite coordinate labels, not an assumed moment sequence. Lean represents
  the grid by the local update formulas in the companion paper; it does
  not formalize the physical derivation of Δ–Y/Y–Δ itself.
- `CircuitArray.printed_conjecture_at_two` gives the counterexample
  to the literal printed formula directly on the finite grid.
- `CircuitArray.paper_left_eq` proves the correspondence with the
  half-plane strip by induction within the finite dependency region.
  The strip generates coefficients using exact finite impedance expansions
  and continuous remainders. The normalized series is uniquely determined
  by (1−16t)(M+3tM²)=1. Weighted walks on a half-line give the
  same series; restricting to a finite Jacobi matrix preserves every
  coefficient needed for a given determinant. The determinant is then the
  square of the product of the diagonal entries of a triangular Gram factor.

This package concerns the corrected determinant identity only; it makes
no claim about publication priority, peer review, or other conjectures.

## Reproduce

Install Lean v4.19.0. Use Mathlib v4.19.0, commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
From a checkout of that Mathlib commit, with the correct Lean on PATH:

```sh
lake exe cache get Mathlib/Tactic.lean Mathlib/Data/Real/Sqrt.lean \
  Mathlib/LinearAlgebra/Matrix/Block.lean Mathlib/RingTheory/PowerSeries/Trunc.lean \
  Mathlib/Topology/Algebra/Polynomial.lean
bash /absolute/path/to/this/package/check.sh
```

The script checks all ten source files in dependency order, rejects
proof placeholders, and checks the axiom report for both main results.
