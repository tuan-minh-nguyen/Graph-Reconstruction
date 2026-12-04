# Formalisation map for Theorem 1.1

This document follows the current manuscript in `paper/main.tex`.

## Status: complete

There are no remaining mathematical proof obligations for Theorem 1.1. The
actual coloured simple-random-walk observation law and both asymptotic
assertions are formalised, compiled, and included in the default library.

| Manuscript component | Principal formal declarations and modules |
| --- | --- |
| Definition 1 | `graphReconstructionRisk` and the actual observation law in `Risk.lean` and `ObservationLaw.lean` |
| Lemma 2.1 | `colouringProbability_badReconstructionColouring_le` in `ColouringConditions.lean` |
| Stationary colour-word frequencies | `empiricalColourWordFrequency_ae_record` in `ErgodicWords.lean`, with `FiniteHistoryErgodic.lean` and `ErgodicOccupation.lean` |
| Proposition 2.2 | `shortWordDataDeterminesGraph` in `DeterministicReconstruction.lean` |
| Upper risk bound | `graphReconstructionRisk_le_of_shortWordData` in `UpperBoundRisk.lean` |
| Section 3.1 graph family | `lowerBoundGraph_connected` and `lowerBoundGraph_nonisomorphic_of_lt` in `LowerBoundFamily.lean` |
| Section 3.2 biased laws | `familyBiasedRecordMeasure_eq` in `FamilySwitchLaw.lean` |
| Section 3.2 variance | `fourSelection_countDensity_variance_le` in `LowerBoundEstimates.lean` |
| Section 3.3 lower implications | `scale_tendsto_atTop_of_risk_tendsto_zero` and `graphReconstructionRiskAt_tendsto_one` in `LowerThreshold.lean` |
| Theorem 1.1 | `colourThreshold` and `colourThreshold_iff` in `MainTheorem.lean` |

The auxiliary `graphReconstructionRiskAt` agrees with the actual minimax risk
for $n\ge2$ and is zero for smaller $n$. This finite extension is outside the
manuscript's $n\ge3$ domain and does not change either limit.

## Module architecture

The main dependency graph has 34 modules and is acyclic. Four small interface
modules avoid duplicate declarations and accidental transitive dependencies:

- `ReconstructionTypes.lean` owns `VertexColouring`.
- `RecordRisk.lean` owns the shared weighted-record and conditional-error interface.
- `WalkDegree.lean` owns the elementary walk degree and adjacency definitions.
- `PairDegreeAlgebra.lean` owns the abstract two-vertex degree-alignment theorem.

`GraphReconstruction.lean` publicly imports `MainTheorem`, so ordinary
`import GraphReconstruction` exposes `colourThreshold` directly.

## Verification evidence

An independent fresh-output check compiled all 34 modules, the default library
entrypoint, and `ManuscriptAudit.lean`. The nine principal manuscript results
and 21 additional recovery results were checked with `#print axioms`; every
report contains only `propext`, `Classical.choice`, and `Quot.sound`.

The source has no `sorry`, `admit`, custom/project axioms, `native_decide`,
`unsafe`, `implemented_by`, or `extern` declarations. No theorem statement was
weakened to obtain the final assembly. The deterministic reconstruction and
ergodic theorem are proved rather than introduced as premises.

The matching 34-module CI update is preserved in
[lean-workflow-update.patch](../results/lean-workflow-update.patch); applying it
updates the existing workflow to compile in DAG order and retain the proof logs.
The existing default CI target still builds and audits `GraphReconstruction`,
checks the manuscript axiom list, and rejects toolchain or dependency-pin changes.
