# Graph reconstruction from a random walk

Lean 4.33.1 formalization of parts of the proof of Theorem 1.1 of *The colour threshold for graph reconstruction from a random walk*. The proof of the threshold theorem is in progress.

| Manuscript | Verified results |
| --- | --- |
| Definition 1 | Isomorphism classes, measurable reconstruction rules with independent auxiliary randomness, and the minimax error for a family of observation laws |
| Lemma 2.1(i) | The exact monochromatic probability and the bound for colour classes with at least four vertices |
| Proposition 2.2 | The Gram matrix rank test and uniqueness from the weighted matrix pairings |
| Section 3.2 | Equality of finite colour-word probabilities under a monochromatic switch, and the joint probability for intersecting sets of four vertices |
| Section 3.3 | Two-observation minimax bound and the limits of the scalar rate estimates |

Mathlib is pinned at [0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). To build after installing Elan, run

```sh
lake exe cache get
lake build
```
