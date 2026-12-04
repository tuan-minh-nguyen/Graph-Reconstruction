# Remaining obligations for Theorem 1.1

This document follows the current manuscript in `paper/main.tex`.
The original five proof modules remain unchanged. The newly added modules
are candidate sources: they are not imported by the default library until a
compiler check and axiom audit succeed. No successful check of these candidates
is claimed.

| Manuscript component | Existing support | Remaining work |
| --- | --- | --- |
| Definition 1 | Risk.lean; ObservationLaw.lean (candidate) | Check the construction of the actual walk and colour-record measures; check the finite word matrix identity and infinite-law comparison in WordLaw.lean (candidate), and check the stationary-frequency theorem in ErgodicWords.lean (candidate), based on FiniteHistoryErgodic.lean and ErgodicOccupation.lean. Candidate proofs now include the fixed-colouring prefix law, mixture identity, uniqueness from finite prefixes, path probability recursion, and summation over compatible paths. |
| Lemma 2.1(i) | Colouring.lean | Already has the monochromatic quadruple bound. |
| Lemma 2.1(ii)–(iv) | ColouringWitnesses.lean (candidate) | Check the disjoint-event estimates and the two global bounds for condition (iv); check the fresh-colour equality counts, unconditional two-witness estimate and common-neighbour leaf bound in ColouringConditions.lean (candidate); check the assembled quantitative good-colouring theorem and connect its failure event to the conditions used by Proposition 2.2. |
| Proposition 2.2, Steps 1–3 | ReconstructionAlgebra.lean; SmallClassRecovery.lean (candidate) | Check the rank-one gcd test, simultaneous recovery theorem for three-vertex subsets, and uniqueness of group weights; connect these to actual graph word probabilities and complete the two-vertex and multiplicity cases. |
| Proposition 2.2, Steps 4–5 | ReconstructionAlgebra.lean; SmallClassRecovery.lean (candidate) | Connect the weighted pairings to stationary word probabilities and prove the full graph isomorphism statement. |
| Section 3.1 | LowerBoundFamily.lean (candidate) | Check the explicit graph and connectedness proof; check the cardinality and degree formulas and nonisomorphism proof; check the transport to Fin n and the distinct graph-class theorem in FamilySwitchLaw.lean. |
| Section 3.2 | Switching.lean; Colouring.lean; LowerBoundFamily.lean (candidate) | Check the conditional and weighted record-law equalities in FamilySwitchLaw.lean; check the relative variance theorem for the four-type selections in LowerBoundEstimates.lean (candidate), then specialize to the plus and minus sets of the explicit family. |
| Section 3.3 | Rates.lean; Risk.lean | Check the actual minimax comparison and event-distance estimates in LowerBoundRisk.lean (candidate); check the finite many-graph and explicit-family minimax lower bounds; check the balanced parameters and both asymptotic lower implications in LowerThreshold.lean (candidate). The upper implication still depends on the deterministic reconstruction theorem and ergodic theorem. |

The workflow separates the previously committed library from the candidate
proof check. The pinned Lean and Mathlib revisions are unchanged. The intended
axiom allowlist is propext, Classical.choice, Quot.sound. Once the candidates
compile, they must be imported and included in the transitive axiom audit before
being described as certified.

The previous temporary workspace and original build logs were not recovered.
These candidates reconstruct specific missing arguments from the manuscript;
they are not represented as recovered unpublished files.

The latest candidate batch constructs the simple random walk by the Ionescu–Tulcea theorem and its independent product with the uniform colouring law. It also defines the full bipartite graph family on an explicit vertex type and proves connectedness at source level. These are candidate proofs until CI succeeds. The preceding two workflow runs failed without any recorded steps or retrievable logs; a runner diagnostic is now included.

The next batch adds source proofs of the finite-prefix pushforward identity, mixture over independent colourings, uniqueness of infinite observation measures from finite prefixes, and the size and degree formulas for the explicit graph family. The finite-word matrix formula for the actual iterated law is not yet proved. Candidate files still require compilation and an axiom audit.

The additional candidate developments prove the recursion for the probability of an initial path of the actual walk and the sum over compatible paths for each finite colour word. The finite three-vertex subset-family permutation theorem directly addresses Step 2 of Proposition 2.2; the finite checks use `decide`, not `native_decide`. They require compiler verification before certification.

New direct algebraic proofs in SmallClassRecovery.lean cover the manuscript's rank-one gcd test and the uniqueness of group weights using at most two singleton-neighbour witnesses. These do not replace the remaining end-to-end graph reconstruction theorem.

The explicit lower-bound family now has candidate proofs of the cardinalities of plus and minus identical-neighbourhood classes, their isomorphism invariance, and pairwise nonisomorphism under the manuscript's parameter inequalities. This still needs to be checked and transported to the actual rooted graph type in the risk definition.

ColouringWitnesses.lean now contains candidate proofs for both assertions of condition (iv), with a harmless constant eight in the second assertion rather than seven. The estimates for conditions (ii) and (iii) still require formalisation.

LowerBoundEstimates.lean develops the exact finite first and second moment identities for the count of monochromatic selections, the size-biased expectation formula, the Cauchy–Schwarz event bounds, the four-type overlap count for a prescribed subset, and the numerical two-graph error bound. The graph-specific covariance summation and switching identification of the two biased measures are still open in Lean. All new results remain uncompiled candidates.

The candidate theorem `fourSelection_countDensity_variance_le` derives the relative variance bound directly from the uniform colouring probability and the explicit four-type overlap count, with coefficients 6, 4 and 1 at minimum type size K. It does not assume the variance estimate. CI now attempts to emit candidate module object files in dependency order, so subsequent candidate imports can be checked. This is still a source-level result, not a verified declaration.

ColouringConditions.lean adds the unconditional two-witness bound and the common-neighbour leaf-collision bound n²/m^(3/2). The latter uses the two elementary probability estimates and the disjointness of the degree-one neighbour sets. The new declarations are source-level candidates. A single fresh-colour counting equivalence supplies the two- and three-equality probabilities, avoiding a separate conditional probability argument.

The latest additions cover both assertions of condition (ii), the three-nonsingleton estimate, a uniform union bound for deterministic sets of at least two outside witnesses, and the monochromatic low-degree edge case in condition (iii). The final structural decomposition of (iii) and assembly of the good-colouring event still need to be written and checked.

The candidate theorem `colouringProbability_badReconstructionColouring_le` assembles the complete quantitative bound of Lemma 2.1 with constant 12, after proving that the only small outside-neighbour cases are the low-degree edge and common-neighbour leaves. The failure event is explicitly defined as all seven failures from (i)–(iv). Its elaboration has not been checked.

WordLaw.lean develops the direct bridge between the finite-path probabilities of the actual trajectory and the matrix expressions in Switching.lean. The candidate `fixedColourRecordLaw_eq_of_word_matrix_eq` concludes equality of the actual infinite conditional laws from equality of all initial word expressions. Relabelling and application to the two explicit graphs, and verification of all these declarations, remain necessary.

LowerBoundRisk.lean develops the weighted law on the actual infinite colour records, its probability normalization, and the finite expectation identity for measurable events with independent auxiliary randomness. The candidate theorem `minimaxErrorFor_ge_of_equal_weightedRecordMeasures` proves the lower bound 1/(4B) for the actual minimax error when two distinct graph classes have equal weighted record laws and second moments bounded by B. The event-wise comparison is also written. The equal weighted-law premise still has to be discharged by the explicit switches.

FamilySwitchLaw.lean develops the relabelling of actual transition matrices, the infinite-record switch theorem, the explicit equivalences putting arbitrary selected plus and minus sets first in the two consecutive graphs, and the adjacency-block identities on that common vertex set. It also transports the graph family to Fin n and proves distinctness in the minimax quotient. Application of the switch theorem to these blocks, the averaging over selected sets and the ensuing equality of weighted laws are the remaining steps of this part. All new declarations are uncompiled.

The candidate `familyBiasedRecordMeasure_eq` now derives the equality of the actual weighted observation laws, by relabelling the uniform colouring for every pair of chosen sets and averaging the resulting test-function identities. It invokes the word-law switch comparison and the explicit common-representation adjacency blocks, rather than assuming equality of the biased laws. The final specialization of the variance bound and minimax theorem and compiler verification remain necessary.

The candidate theorems `graphReconstructionRisk_ge_family` and `graphReconstructionRisk_ge_family_interval` combine the explicit family, biased-law equality, relative variance and actual risk comparison. The latter uses a proved finite many-graph estimate for arbitrary randomized rules. Both statements concern the actual minimax error and have no remaining assumption of an equality of observation laws. Choosing the balanced type sizes and parameter intervals as functions of n, and proving the final limit statements, remain to be done. Compilation and the axiom audit remain outstanding.

LowerThreshold.lean assembles the finite bounds into both asymptotic lower implications of Theorem 1.1. It chooses balanced type sizes and the first parameter explicitly. The limit-one proof fixes L before taking n to infinity, then uses arbitrarily large L; this is mathematically equivalent to the manuscript's choice of L_n. It defines the risk for the finitely many smaller n by zero, without changing any asymptotic statement. These are uncompiled candidate proofs, not certified main theorems.

## Ergodic theorem: external source audit and finite-history approach

MathFin's `tendsto_integral_sq_timeAverage` ([source](https://github.com/formal-applied-math/formal-mathfin/blob/main/MathFin/Probability/Discrete/MarkovErgodic.lean), Raphael Coelho, Apache-2.0) proves the mean-square result for aperiodic irreducible finite chains. The general `tendsto_birkhoffAverage_ae_integral` in [ErgodicTheory/Ergodic/Birkhoff.lean](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Ergodic/Birkhoff.lean) requires a measure-preserving ergodic map. Both external repositories currently use Lean 4.36.0, not the project's pinned 4.33.1. We do not add either dependency or assume aperiodicity.

`FiniteHistoryErgodic.lean` develops the expectation identity for finite histories using the actual path law, zero mean of centered next-step indicators against every history function, orthogonality of the residuals, and a second-moment bound of 1/N for their empirical average. These are candidate proofs, not compiler-verified. Remaining steps: Borel–Cantelli along squares and interpolation, stationarity of limiting occupation frequencies and uniqueness on a connected graph, induction for word frequencies, and the measurable reconstruction rule. These are the prerequisites for applying Proposition 2.2 to the observed path.

The candidate `historyResidual_ae_tendsto_zero` now proves the strong law for all bounded history residuals, using the Chebyshev bound, Borel–Cantelli on square sample sizes and deterministic interpolation. The remaining ergodic step is to identify limiting occupation frequencies and induct on word lengths. This proof is not dependent on the external Birkhoff theorem and has not been compiler-verified.

ErgodicOccupation.lean develops the stationary degree law and the energy identity for connected finite graphs. It identifies any asymptotically stationary sequence of probability vectors with the degree law, then uses the residual strong law and the endpoint discrepancy to obtain `empiricalVertexMass_ae_tendsto`. This candidate covers arbitrary initial vertices and periodic graphs. The induction extending the result to finite words is the remaining part of the ergodic theorem. Compilation remains necessary.

ErgodicWords.lean now contains the end-to-end source-level ergodic theorem for the actual colour-record law (`empiricalColourWordFrequency_ae_record`). It extends occupation frequencies by the centered next-step residual, sums over compatible vertex words, proves measurability of the convergence events, and identifies the limiting probabilities with the mixture over the actual paths from the stationary degree distribution. There is no aperiodicity hypothesis. The candidate proof requires successful elaboration and transitive axiom audit; it does not yet constitute certification. Proposition 2.2 and the measurable estimator assembly are still outstanding.

A source review corrected the finite-history sum reindexing, the partial-sum interpolation identity, and the occupation-residual algebra. These are source corrections only; the runner still does not report execution steps.

UpperBoundRisk.lean develops the measurable short-word decoder and its zero conditional error for each good colouring. It bounds the actual minimax risk by the colouring failure probability, and hence by the full quantitative bound of Lemma 2.1. The theorem `graphReconstructionRisk_le_of_shortWordData` has one explicit mathematical premise `ShortWordDataDeterminesGraph`, which is the exact deterministic graph-isomorphism assertion of Proposition 2.2 for the stationary word masses. This premise remains to be proved, and all new candidate declarations still require verification. No final upper-bound certification is claimed.

StationaryShortWords.lean connects the actual stationary word masses to the scaled adjacent-pair counts, the neighbour-colour Gram matrix and the four-colour pairing formula. It also proves the neighbour-count normalization and the existence of a unit count under condition (ii). This is the source-level bridge required by Steps 1–4 of Proposition 2.2; compiler verification and the graph-isomorphism conclusion remain outstanding.

SingletonRecovery.lean develops the complete source-level recovery of total degree, ordered edge counts, and singleton colours from the actual stationary word data. We use a direct unit-adjacent-pair test instead of the manuscript's rank/gcd test: e_ab=1 selects a unique vertex of colour a, and the scaled diagonal Gram entry is its reciprocal degree. The degree sum times this entry equals one exactly for a singleton class. This is an equivalent argument under condition (ii). Compilation and Steps 2–5 remain outstanding.

SmallFamilyMatching.lean extends the three-element subset family result to different ground sets of size two or three, proves their size equality under the triple coverage hypothesis, and constructs an equivalence preserving all the subsets by adding the entire ground sets. It also extracts the triple coverage and pattern-witness properties and the pair singleton-neighbour property from the good-colouring event. The weighted Gram comparison for actual singleton-neighbour families is the next graph-specific connection.

SingletonNeighbourRecovery.lean connects the abstract subset comparison to actual stationary probabilities. The candidate `colourClass_equiv_preserving_singletons` proves a bijection for every corresponding colour class, preserving each singleton-colour neighbourhood, including empty classes and singleton classes. It uses the equality/disjointness tests for positive weighted intersections and the triple coverage from (iv). Step 3 must still recover the weights of the parts and handle the pair with identical singleton-neighbour sets; Steps 4–5 and the final isomorphism remain to be assembled. All these declarations remain uncompiled.

PairDegreeRecovery.lean develops the degree-matching theorem for two-element classes on a common vertex set, preserving the entire family of singleton-neighbour subsets. It also proves that equal-degree vertices with equal singleton neighbours in a good-coloured pair have identical outside neighbours, by comparing the two sides of their symmetric difference. The class-specific matching and the cross-adjacency argument remain to be combined with these lemmas.
