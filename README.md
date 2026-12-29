# A field of u-invariant 15

**Lean 4.33.1 · [@tsukasachandesu](https://github.com/tsukasachandesu) · Independent review requested**

This repository presents a Lean proof that there is a field $F$ of characteristic different
from two with $u(F)=15$. Over the same field there is an anisotropic quadratic form in
15 variables and every quadratic form in more than 15 variables is isotropic.
The result concerns the value 15 alone.

The entry point in [Solution.lean](src/Solution.lean#L13) takes its type from the
[pinned Formal Conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/KaplanskyUInvariant.lean#L241).
The proof body uses two theorems from this development.

```lean
theorem OMA.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen := by
  exact of_last H4.Stacks433.TowerDelta.h4_closed
```

The entry point compiled in the original environment. A clean build of this extracted
repository is still pending. See [reproduction instructions](#reproduction-for-an-independent-reviewer).

## Reading the proof

1. [Tower.lean](src/Tower.lean#L648) constructs a tower of field extensions. The construction
   makes the 16-variable forms isotropic while retaining an anisotropic 15-variable form.
2. [Split15.lean](src/Split15.lean#L114) reduces the problem to four statements.
   [ThreeVerified.lean](src/ThreeVerified.lean#L31) combines the first three, leaving
   [the last obstruction, H4](src/Split15.lean#L73).
3. [The geometric reduction](src/H4TowerDeltaOrdinary.lean#L56) turns a failure of H4 into
   a failure at the initial field or at one extension step.
   [The initial value](src/H4Eq8Initial.lean#L80) rules out the first possibility.
   [Preservation](src/H4Closed.lean#L40) uses the [flag calculation](src/H4Eq9FlagClosed.lean#L47)
   and the [comparison at a tower step](src/H4Eq10FromEight.lean#L93) to rule out the second.
4. [H4Closed.lean](src/H4Closed.lean#L56) concludes `h4_closed` without extra hypotheses.
   Its final commands print the type of the composite proof and the axioms of the two theorems.

## Reproduction for an independent reviewer

The source directory contains 2,388 Lean files, selected by following imports from `Solution`.
Lean is pinned to 4.33.1. The manifest pins Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures to
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. No build products are included.

The original build log for `H4Closed.lean` reports

```text
h4_closed : H4
of_last h4_closed : KaplanskyUInvariant.IsUInvariant 15
```

It lists only `propext`, `Classical.choice` and `Quot.sound` for both `of_last` and `h4_closed`.

From the directory containing `lakefile.toml`, a reviewer with Git, elan and a POSIX shell can use

```sh
lake exe cache get
lake build +Solution
printf 'import Solution\n#print OMA.solution\n#print axioms OMA.solution\n' | lake env lean --stdin
```

Please report the exit status of the build and the full output of the last command.
The expected axiom set is exactly the three standard axioms above. The imported upstream
collection includes unfinished statements. The dependency check concerns `OMA.solution`.

## Source notes

The original development had two modules named `PairSpan`. The branch in the `Kap15.Hilbert`
namespace now uses [HilbertPairSpan.lean](src/HilbertPairSpan.lean) through
[PairDetect.lean](src/PairDetect.lean). The other branch keeps
[PairSpan.lean](src/PairSpan.lean) through [PairDim.lean](src/PairDim.lean).
The rename changes one import line and leaves the proof bodies intact.

The snapshot includes selected resolution sources from the
[IAS distribution](https://www.math.ias.edu/~bhatt/resolutions/index.html)
([mirror](https://github.com/CBirkbeck/resolutionOfSingularities/tree/a3b7fb2d5c8451b026ddd92aa40477c26adc55db))
and selected [AxiomMath Stacks](https://github.com/AxiomMath/Stacks/tree/f8e70c5dd04bfabcb423d5e325461f527c85a5d6)
sources, including local adaptations for Lean 4.33.1. Files reusing Left to Solve proofs retain
their source and credit comments. See [notices](notices/) for the associated notices.

The [Left to Solve problem](https://lefttosolve.com/p/KaplanskyUInvariant.u_invariant_values.variants.fifteen)
has a [single-file submission format](https://lefttosolve.com/join.txt). This repository
provides the multi-file development for external review.
