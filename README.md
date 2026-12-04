# Graph reconstruction from the colours observed by a random walk

Lean 4.33.1 formalisation of Theorem 1.1 of the manuscript
*[The colour threshold for graph reconstruction from a random walk](paper/main.pdf)*
by [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).
This work answers an open question posed by Itai Benjamini, Gady Kozma,
László Lovász, Dan Romik and Gábor Tardos (2006).
The formalisation is in progress.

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

The observation space, isomorphism classes, reconstruction rules with
independent auxiliary randomness, and minimax error are defined in
[Risk.lean](GraphReconstruction/Risk.lean). Uniform vertex colourings and
monochromatic events are developed in
[Colouring.lean](GraphReconstruction/Colouring.lean).

## Theorem 1.1 — The colour threshold

Let $\mathcal R_{n,m}$ be the infimum over all measurable reconstruction rules
of the worst-case probability of returning an incorrect isomorphism class,
where the worst case ranges over all connected simple $n$-vertex graphs and
all starting vertices. Then, for every sequence of positive integers $m=m(n)$,

```math
\mathcal R_{n,m(n)}\longrightarrow0
\quad\Longleftrightarrow\quad
\frac{m(n)}{n^{4/3}}\longrightarrow\infty.
```

Moreover, if $m(n)/n^{4/3}\to0$, then $\mathcal R_{n,m(n)}\to1$.

The full theorem has been assembled in candidate source form in
[MainTheorem.lean](GraphReconstruction/MainTheorem.lean), including both
limit statements. It has not yet passed compilation or the axiom audit.

## Verification

Lean 4.33.1; dependencies are pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
Mathlib is pinned at
[0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

### Verification status

| Manuscript component | Formalised supporting results |
| --- | --- |
| Definition 1 | Isomorphism classes, measurable reconstruction rules with independent auxiliary randomness, minimax error, and a two-observation lower bound in [Risk.lean](GraphReconstruction/Risk.lean) |
| Lemma 2.1(i) | Exact monochromatic probabilities and the bound for colour classes with at least four vertices in [Colouring.lean](GraphReconstruction/Colouring.lean) |
| Proposition 2.2 | The weighted Gram-matrix rank test and uniqueness from weighted matrix pairings in [ReconstructionAlgebra.lean](GraphReconstruction/ReconstructionAlgebra.lean) |
| Section 3.2 | Equality of finite colour-word probabilities under an abstract monochromatic four-vertex switch in [Switching.lean](GraphReconstruction/Switching.lean), and the joint probability for intersecting four-element sets in [Colouring.lean](GraphReconstruction/Colouring.lean) |
| Sections 3.2–3.3 | The scalar rate bounds and their limits above and below the threshold in [Rates.lean](GraphReconstruction/Rates.lean) |

See [remaining obligations](REMAINING_OBLIGATIONS.md) for the manuscript-aligned work list and candidate source status. The new candidate modules are checked separately by CI and are not yet certified.

The candidate sources cover the actual observation law, colouring lemma,
finite-word ergodic theorem, deterministic graph reconstruction, lower-bound
family and final theorem. They are intentionally outside the default library
until the candidate build and [transitive axiom audit](GraphReconstruction/ManuscriptAudit.lean)
succeed. Source-level completeness is not a certification of the proofs.

### Reproducing the checks

After installing [Elan](https://github.com/leanprover/elan), restore the
dependency cache and build the library:

```bash
lake exe cache get
lake build
```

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
