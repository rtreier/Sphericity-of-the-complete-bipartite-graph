# Sphericity of the Complete Bipartite Graph

[![DOI](https://zenodo.org/badge/github/1517355133.svg)](https://doi.org/10.5281/zenodo.25775784)

**RT · 30 December 2026**

[Paper (PDF)](Sphericity_of_the_complete_bipartite_graph.pdf) · [LaTeX source](Sphericity_of_the_complete_bipartite_graph.tex) · [Lean proof](Sphericity_of_the_complete_bipartite_graph.lean)

This project presents a proof of Maehara's conjecture (1991) on the Euclidean sphericity of complete bipartite graphs, together with a formal verification in Lean 4 using Mathlib.

## What is sphericity?

The sphericity of a graph is the minimum Euclidean dimension in which its vertices can be represented by distinct points such that two distinct vertices are adjacent if and only if their distance is at most one.

## Results

### Theorem A — Balanced case

For every positive integer *n*,

```math
\mathrm{sph}(K_{n,n}) = n-1+\left\lceil\frac{n}{2}\right\rceil = \left\lceil\frac{3n}{2}\right\rceil-1
```

### Theorem B — General case

For all positive integers satisfying 1 ≤ *m* ≤ *n*,

```math
\mathrm{sph}(K_{m,n}) = m-1+\min\left\{k\geq 1 \mid N(k,m)\geq n\right\}
```

Here *N(k,m)* denotes the maximum number of points on a sphere in *k*-dimensional Euclidean space of radius

```math
s(m)=\sqrt{\frac{m+1}{2m}}
```

such that every pair of distinct points has distance strictly greater than one.

This establishes Maehara's conjecture in full.

## Proof idea

The upper bound follows from placing a regular simplex and a spherical code in orthogonal subspaces.

The main contribution is a matching lower bound obtained through a projection argument involving a signed symmetric bilinear form. This allows us to recover a spherical code from an arbitrary realization of the graph.

For the balanced case, a partition into two linearly independent families yields the explicit dimension formula.

## Formal verification

The proof has been formalized in Lean 4 using Mathlib.

- **Lean:** `v4.38.0-rc2`
- **Mathlib:** `v4.38.0-rc2`
- **No `sorry`**
- **No additional axioms**

To check the proof, run the following command from a Lake project with Mathlib installed.

```bash
lake env lean Sphericity_of_the_complete_bipartite_graph.lean
```

### Main theorems

| Lean declaration | Result |
|---|---|
| `Biclique.theoremA` | Balanced case |
| `Biclique.theoremB` | General case |
| `Biclique.conjecture` | Maehara's original conjecture |
| `Biclique.paper_statement` | Fully expanded mathematical statement |

### Axiom dependencies

The verified proofs depend only on the three standard foundational axioms of classical Lean mathematics.

```lean
[propext, Classical.choice, Quot.sound]
```

The inline `#print axioms` commands may additionally display `dist_nonneg'✝`. This is a private, already proved Mathlib theorem establishing the nonnegativity of distance.

## Reference

Hiroshi Maehara (1991).

*Dispersed Points and Geometric Embedding of Complete Bipartite Graphs.*

Discrete & Computational Geometry, **6**, 57–67.

[DOI: 10.1007/BF02574674](https://doi.org/10.1007/BF02574674)

## Acknowledgments

This work was developed by RT in collaboration with ChatGPT (OpenAI).

ChatGPT contributed to the development and simplification of the mathematical proof, the Lean formalization, the verification of the arguments, and the preparation of the accompanying paper.
