[![](logo.svg)](https://axiommath.ai/)

# Stanley, Enumerative Combinatorics, Vols. 1 and 2

This is a Lean formalization of the numbered results of Richard P. Stanley's *Enumerative Combinatorics*, Volume 1 (second edition, Chapters 1-4) and Volume 2 (Chapters 5-7 and the two appendices to Chapter 7).

## Main Results

* Chapter 1, What is enumerative combinatorics? (84 results): permutation statistics, multisets, partitions and the twelvefold way.
* Chapter 2, Sieve methods (22 results): inclusion-exclusion, permutations with restricted position and the involution principle.
* Chapter 3, Partially ordered sets (183 results): lattices, Möbius inversion, incidence algebras, Eulerian posets and P-partitions.
* Chapter 4, Rational generating functions (106 results): quasipolynomials, linear Diophantine equations and the transfer-matrix method.
* Chapter 5, Trees and the composition of generating functions (83 results): the exponential formula, tree enumeration and Lagrange inversion.
* Chapter 6, Algebraic, D-finite and noncommutative generating functions (85 results): algebraic and D-finite series and Catalan numbers.
* Chapter 7, Symmetric functions (256 results): Schur functions, the RSK algorithm, the hook length formula and the characters of the symmetric group.
* Appendix 1 to Chapter 7 (50 results): Knuth equivalence, jeu de taquin and the Littlewood-Richardson rule.
* Appendix 2 to Chapter 7 (41 results): the polynomial characters of the general linear group.

See [§Formal Challenge](#formal-challenge) for a formal certificate.

The website https://enumerativecombinatorics.axiommath.ai has an interactive blueprint of every definition and result, with its dependencies and its Lean declarations, and a dependency graph.

## Dependencies

This depends on [Mathlib](https://github.com/leanprover-community/mathlib4).

## Formal Challenge

A formal challenge file certifying that this repository does formalize the results claimed above is located at [Challenge/Basic.lean](Challenge/Basic.lean). This file only depends on Mathlib. It contains formal statements of [§Main Results](#main-results) with `sorry` as proof.

This repository can be verified against the formal challenge with the Lean comparator on a Linux machine. First, follow the instructions in https://github.com/leanprover/comparator to install `comparator`. Then, run the following command:
```
lake env comparator Comparator/comparator.json
```

This repository has been verified with the comparator (Lean kernel only).
