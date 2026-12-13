# Taxicab stability and distinct positive-power representations

This repository contains two independent studies of Ramanujan-type taxicab
representations, together with their papers and Lean sources.

## Repetition: positive roots, repetitions allowed

`papers/repetition/taxicab-stability.pdf` studies the number `R(k,j,n)` of unordered
multisets of `j` positive `k`-th powers summing to `n`.  It proves eventual stability
of the solution offsets, identifies the sharp uniform threshold in terms of
`(log M)^(k+1)`, and gives the cube-specific result that 97 is the first row length
that permanently excludes exactly 90 unordered positive-cube representations.  The
Lean development is in `repetition/lean/`.

The original paper's detailed verification notes are not part of this public archive;
the source, lock files, and third-party notices are included.

## Distinct: strictly distinct positive roots

`papers/distinct/distinct-guide.pdf` studies the distinct-positive-root version.  For
each integer `k >= 2` and multiplicity `m >= 1`, it gives a fixed coefficient vector
and threshold such that, for every sufficiently large row `j`, exactly `m` unordered
`j`-element sets of positive `k`-th powers represent the least integer, with an
explicit polynomial offset.  The Lean sources are in `distinct/lean/`.

The distinct project was originally checked with Lean 4.29.0 and a signed Nix closure;
the source snapshot and the referee instructions are preserved in
`distinct/verification-direct-powers/`.  It is not interchangeable with the
repetition project: the two use different toolchain locks and different counting
conventions.

## Cube97 review

`papers/cube97/Taxicab-Review-ZH.pdf` is a Chinese review note on the cube case.

## Build

Repetition (Lean 4.29.0, Mathlib `8a178386ffc0f5fef0b77738bb5449d50efeea95`):

```bash
cd repetition/lean
lake exe cache get
lake build
```

The distinct source is a frozen Lean 4.29.0 snapshot; use the instructions in
`distinct/verification-direct-powers/README.md` with the original signed Nix closure.
Do not merge the two projects into one Lake workspace.

## Provenance and scope

The papers state their own scope and limitations.  In particular, the general
taxicab stability theorem is asymptotic in the row length; the finite tables and
individual small cases are evidence, not a replacement for the unbounded theorem.
No claim of external peer review or journal acceptance is made here.  See
`NOTICE.md` for third-party attribution.
