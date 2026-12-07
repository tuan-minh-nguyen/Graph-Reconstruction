# Graph reconstruction from the colours observed along a random walk

Lean 4.33.1 formalisation of Theorem 1.1 of the manuscript
*[Graph reconstruction from the colours observed along a random walk](paper/main.pdf)*
by [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).
This work answers an open question posed by Itai Benjamini, Gady Kozma,
László Lovász, Dan Romik and Gábor Tardos (2006).

## Model

Let $G=(V,E)$ be a connected simple graph with $n\ge3$ vertices, and fix a
starting vertex $\rho\in V$. The simple random walk $X=(X_j)_{j\ge0}$ on $G$,
started at $\rho$, has transition probabilities

```math
P(x,y)=\frac{\mathbf 1_{\{x\sim y\}}}{\deg(x)},\qquad x,y\in V.
```

Independently of the walk, each vertex $x$ receives a colour $\xi(x)$ drawn
independently and uniformly from $[m]=\{1,\ldots,m\}$. We observe only the
colour record

```math
Y_j=\xi(X_j),\qquad j\ge0,
```

and aim to recover $G$ up to graph isomorphism.

## Definition 1 — Minimax reconstruction error

Write $[G]$ for the isomorphism class of $G$. Let $m\ge1$ and let $U$ be
uniformly distributed on $[0,1]$, independently of $\xi$ and $X$. A
**reconstruction rule** is $\widehat G=g(Y,U)$, where $g$ is a measurable map
from $[m]^{\mathbb Z_{\ge0}}\times[0,1]$ to the isomorphism classes of
connected simple $n$-vertex graphs. Write $\mathbb P_{G,\rho}$ for the joint
law of $(\xi,X,U)$. The minimax reconstruction error is

```math
\mathcal R_{n,m}
:=\inf_g\sup_{G,\rho}
\mathbb P_{G,\rho}\!\left(g(Y,U)\ne[G]\right),
```

where $g$ ranges over all such reconstruction rules, $G$ over all connected
simple $n$-vertex graphs, and $\rho$ over all vertices of $G$.

[Risk.lean](GraphReconstruction/Risk.lean) instead permits an arbitrary
probability space $(\Omega,\nu)$ of auxiliary noise and evaluates an error
using the product of the colour-record law and $\nu$. This explicitly models
independence, but is broader than the manuscript's fixed $U$ above. The
current code has no fixed $[0,1]$-uniform `ReconstructionRule` and no theorem
showing that this generalisation gives the same infimum. Thus the two models
should not be identified as literally equivalent without that missing proof.
The actual independent-colouring and simple-random-walk law is constructed in
[ObservationLaw.lean](GraphReconstruction/ObservationLaw.lean).

## Theorem 1.1

For every sequence of positive integers $m=m(n)$,

```math
\mathcal R_{n,m(n)}\longrightarrow0
\quad\Longleftrightarrow\quad
\frac{m(n)}{n^{4/3}}\longrightarrow\infty.
```

Moreover, if $m(n)/n^{4/3}\to0$, then $\mathcal R_{n,m(n)}\to1$.

Both assertions are proved in
[`GraphReconstruction.colourThreshold`](GraphReconstruction/MainTheorem.lean)
for the actual coloured-walk observation law under the independent-noise
model described above. The auxiliary `graphReconstructionRiskAt` extends this
risk by zero for $n<2$; this does not affect either limit or the manuscript's
domain $n\ge3$.

## Verification

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/Graph-Reconstruction/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Graph-Reconstruction/actions/workflows/lean.yml)

Lean 4.33.1; dependencies are pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
Mathlib is pinned at
[0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

### Verification status

- Theorem 1.1 (colour threshold): **verified**.
- Lemma 2.1 (good-colouring bound): **verified**.
- Proposition 2.2 (deterministic reconstruction): **verified**.
- Manuscript axiom audit: **9/9 declarations verified**.

The theorem is [`GraphReconstruction.colourThreshold`](GraphReconstruction/MainTheorem.lean).
The default `import GraphReconstruction` exports it through
[GraphReconstruction.lean](GraphReconstruction.lean).
All checked results use only `propext`, `Classical.choice`, and `Quot.sound`;
there are no `sorry`, `admit`, custom axioms, or native-computation shortcuts.

An independent clean build compiled all 34 modules in the main theorem DAG,
the default library entrypoint, and the
[manuscript axiom audit](GraphReconstruction/ManuscriptAudit.lean).
A separate recovery audit checked another 21 central declarations; see
[statement correspondence](docs/STATEMENT-REVIEW.md).

The audit checks Lean statements and proofs, not a line-by-line translation of
the manuscript.

### Reproducing the checks

After installing [Elan](https://github.com/leanprover/elan), restore the
dependency cache and build the library:

```bash
lake exe cache get
lake build
lake env lean GraphReconstruction/ManuscriptAudit.lean
```

The first two commands restore dependencies and check the default library target.
The audit prints the transitive axioms of the principal manuscript declarations;
the CI workflow rejects any entry outside the allowed logical axioms.

To recompile the manuscript:

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Contributors

- [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/)
- [Open Math OS](https://www.openmathmodel.org/)

## License

This project is licensed under the [Apache License 2.0](LICENSE).
Third-party components retain their respective licenses.
