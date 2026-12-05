# Hard squares and Yang–Baxter families of face weights: Lean formalization

A Lean 4 formalization, built on Mathlib, of results of

> Gabriel Ortega and Eliecer Peña-Ancavil, *Hard hexagons, hard squares and Yang–Baxter
> families of face weights*, [arXiv:2611.06780](https://arxiv.org/abs/2611.06780).

The two main results are formalized as stated in the paper. Theorem 1: on the binary
occupation alphabet and on the four-height path A₄, no analytic family of face weights that
satisfies the face Yang–Baxter equation up to a nonzero scalar passes through a presentation
of hard squares at nonzero activity. Theorem 2 classifies the height encodings of hard
squares without hidden heights. Most of the finite statements around them are also
formalized. Some computer-assisted statements are formalized only in part; they are listed
in [What is not formalized](#what-is-not-formalized-or-is-formalized-in-a-weaker-form).

Statement numbers follow the revised version of the paper. The first arXiv version, titled *A local Yang–Baxter obstruction for the hard-square model*, numbers some of
them differently; see [Numbering in arXiv v1](#numbering-in-arxiv-v1).

## What is formalized

All declarations are in the namespace `Paper`. The file in the third column is under
`Paper/Sections/`.

### Definitions

| Paper | Lean | File |
|---|---|---|
| Definition 2.1, face Yang–Baxter equation (2.1) and its scalar form (2.2) | `FaceEquation.FYB`, `HeightModel.ScalarFYB`, `HeightModel.fyb_exact` | `FaceEquation`, `HeightDefinitions`, `HeightModel` |
| Definition 2.2, analytic Yang–Baxter family through a face weight | `HeightModel.AnalyticYBFamily`, `HeightModel.PassesThrough` | `HeightDefinitions` |
| Definition 2.4, presentation of hard squares | `HeightModel.Presents` (fibre-sum version: `HeightModel.FibrePresents`) | `HeightModel` |
| Definition 2.5, pure hard-square face | `HeightModel.PureHardSquareFace`, `HeightModel.binary_pure_entries` | `HeightDefinitions`, `HeightModel` |
| Definition 5.1, encoding without hidden heights; reduced; connected | `HeightModel.Encodes`, `HeightModel.Reduced`, `HeightModel.Connected` | `HeightModel` |

### Main results

| Paper | Lean |
|---|---|
| Theorem 1 and Theorem 3.4 (local obstruction), binary alphabet | `HeightModel.no_binary_analytic_presentation` |
| Theorem 1 and Theorem 3.4, A₄, including staggered weights with two sublattice activities and the fibre-sum version | `HeightModel.no_four_analytic_presentation` |
| Corollary 5.2 (reduced encodings) | `HeightModel.no_reduced_analytic_presentation` |
| Theorem 2 (classification of height encodings), connected case | `HeightModel.connected_classification_full` |
| Theorem 2, every reduced encoding is a disjoint union of binary and A₄ components | `HeightModel.reduced_component_partition` |

### Section 2, Section 3 and Appendices B–D

| Paper | Lean |
|---|---|
| Lemma 2.6 (staggered form) | `FaceEquation.staggered_from_fyb_iff` |
| Example 2.7 (critical RSOS model): the face equation for real spectral parameters, and the values at the hard-hexagon point | `OriginalChecks.rsos_raw_fyb`, `OriginalChecks.rsos_critical_specialization` |
| Theorem 3.1 (binary certificate), identity (3.8) | `Certificates.binary_certificate` |
| Remark 3.2 (orientations and scalar factors) | `Support.scalar_identity`, `Support.scalar_auxiliary_from_fyb`, `Support.rho_eq_one`, `Support.rotate_fyb`, `Support.rotate_pure`, `Support.no_full_auxiliaries_middle`, `Support.no_full_auxiliaries_first`, `Support.no_full_auxiliaries_last` |
| Theorem 3.3 (certificate on A₄), identity (3.17) | `Certificates.a4_certificate` |
| Remark 3.5 (Baxter's surface meets the pure line only at zero activity; limit statement) | `BaxterSurface.pure_line`, `BaxterSurface.activity_tendsto_zero` |
| Proposition B.1 (presentations) | `HeightModel.binary_presentations_iff`, `HeightModel.four_presentations_iff`, `HeightModel.pure_binary_presents`, `HeightModel.pure_four_presents` |
| Proposition B.2 (fibre sums) | `HeightModel.fibre_sums_pure` |
| Remark B.3 (inversions on A₄): return map, rescaling of the sublattice activities, an infinite orbit | `InversionA4.lifted_blocks_BC`, `InversionA4.lifted_blocks_AD`, `InversionA4.type_coordinates_BC`, `InversionA4.type_coordinates_AD`, `InversionA4.subActivity_BC`, `InversionA4.subActivity_AD`, `InversionA4.complement_product`, `InversionA4.cycle_product`, `InversionA4.state_return`, `InversionA4.actual_reciprocal`, `InversionA4.return_unstaggered`, `InversionA4.actual_orbit_injective` |
| Theorem C.1 (one-equation obstruction for the blocked face) | `Blocked.blocked_singleton` |
| Corollary C.2 (no analytic blocked Yang–Baxter family) | `Blocked.no_analytic_family` |
| Proposition C.3 (binary alphabet with 1 ~ 1) | `FullBinary.obstruction`, `FullBinary.no_analytic_family` |
| Theorem D.1 (near-full support), including the converse: (D.1) and (D.2) satisfy the face equation | `NearFullSupport.near_full_support_complete`, `NearFullSupport.branchR_unique`, `NearFullSupport.branchP_unique`, `NearFullSupport.branchR_satisfies_fyb`, `NearFullSupport.branchP_satisfies_fyb` |
| Proposition D.2 (rigidity of the intertwiner), with the pure face in any of the three positions | `Rigidity.rigidity`, `Rigidity.rigidity_of_full_P`, `Rigidity.rigidity_of_full_R`, `Rigidity.rigidity_first`, `Rigidity.rigidity_last` |

### Section 4: transfer matrices and inversion relations

| Paper | Lean |
|---|---|
| Proposition 4.1, classification over ℂ: for every pure face Q of activity z ≠ 0 and 4 ≤ N ≤ 7, a binary face weight W with T_N(W) ≠ 0 commutes with Q if and only if T_N(W) is a multiple of T_N(Q), of the shift or of its inverse | `Transfer.binary_classification_pure` with `Transfer.binaryCommutation_four`, `_five`, `_six`, `_seven` |
| Proposition 4.1, multiplicity at the canonical face: reduced point for N = 5, 6, 7 and double point for N = 4. These are stated over commutative rings (z and the chart coordinate a units; for N = 5, 6, 7 also nonzero integers), so nilpotent directions are excluded too | `Transfer.binaryScheme5_reduced`, `Transfer.binaryScheme6_reduced`, `Transfer.binaryScheme7_reduced`, `Transfer.binaryScheme4_double` |
| Paragraph after Proposition 4.1, hard-hexagon control at z = 2 and N = 4, 5, 6: a curve of commuting partners, on Baxter's surface, along which the activity varies | `Transfer.hhCommute4_curve_iff`, `Transfer.hhCommute5_curve_iff`, `Transfer.hhCommute6_curve_iff`, `Transfer.hhCurve_baxter`, `Transfer.hhCurve_full_support`, `Transfer.hhCurve_activity_varies`, `Transfer.hhCurve_activity_of_proportional4`, `…5`, `…6` |
| The six symmetries before Proposition 4.2 on A₄ | `Transfer.staggeredGauge_entry`, `Transfer.a4GaugeOrbit_commutes`, `Transfer.a4LogGauge_injective` |
| Proposition 4.2 at the canonical presentation, M = 6 for every z ≠ 0: tangent space and local orbit | `Transfer.a4LogKernel6_iff`, `Transfer.a4GaugeOrbit_local6` |
| Proposition 4.2 at the canonical presentation, M = 8 and z ∈ {2, −1, 1/3, −1/4, 7/5} | `Transfer.a4LogKernel8_2_1_iff`, …, `Transfer.a4LogKernel8_7_5_iff`; `Transfer.a4GaugeOrbit_local8_2_1`, …, `Transfer.a4GaugeOrbit_local8_7_5` |
| Proposition 4.2, consequences at every presentation Q: near Q, commutation forces T_M(W) proportional to T_M(Q); an analytic one-parameter family through Q that commutes with T_M(Q) has T_M(W) proportional to T_M(Q) throughout | `Transfer.a4LocalOrbit_pure6`, `Transfer.a4AnalyticOrbit_pure6`, and the same names with `8_2_1`, `8_neg1_1`, `8_1_3`, `8_neg1_4`, `8_7_5` |
| Paragraph after Proposition 4.2, hard hexagons on both types at z = 2, M = 6, 8: the tangent space has exactly one more direction, the same on both types | `Transfer.hhFullKernel6_iff`, `Transfer.hhFullKernel8_iff`, `Transfer.hhFullParam_injective`, `Transfer.hhExtra_unstaggered` |
| Remark 4.3 (inversion relations of the hard-square face) | `InversionDegeneracy.degenerate_iff_pure`, `InversionDegeneracy.blockBC_entries`, `InversionDegeneracy.blockAD_entries`, `InversionDegeneracy.singleton_BC`, `InversionDegeneracy.singleton_AD`, `InversionDegeneracy.det_blockBC`, `InversionDegeneracy.det_blockAD`, `InversionDegeneracy.degeneracy_coordinates`, `InversionDegeneracy.hard_hexagon_degeneracy`, `InversionDegeneracy.hard_hexagon_coordinates`, `InversionDegeneracy.baxter_degenerate` |
| Proposition 4.4 (inversion group) on the reduced coordinates (z, ξ, η): the maps I₁, I₂ derived from the block inverses, involutions, (I₂I₁)⁵ = id, the dihedral group of order 10, and F∘I₁, F∘I₂ | `InversionGroup.inverseBC_block`, `InversionGroup.inverseAD_block`, `InversionGroup.inverseBC_singletons`, `InversionGroup.inverseAD_singletons`, `InversionGroup.inverseBC_coordinates`, `InversionGroup.inverseAD_coordinates`, `InversionGroup.corner_form`, `InversionGroup.activity_corner_product`, `InversionGroup.I1_involutive`, `InversionGroup.I2_involutive`, `InversionGroup.T_period_five`, `InversionGroup.rotation_order`, `InversionGroup.inversion_group_card`, `InversionGroup.baxter_I1`, `InversionGroup.baxter_I2` |

The modules `OriginalChecks`, `OriginalChecksExact`, `OriginalChecksBridges` and
`OriginalChecksRSOS` restate, as exact Lean theorems, part of the checks of the script
`verify_certificates.py` that accompanies the paper.

## What is not formalized, or is formalized in a weaker form

- **Proposition 4.1, multiplicity.** The reduced point (N = 5, 6, 7) and the double point
  (N = 4) are proved at the canonical face Q₀ = (1, 1, 1, 1, 1, z, z), in the chart
  (1, 1, a, 1, b, c, d). The paper states them for every pure face. The classification
  itself is proved for every pure face.
- **Proposition 4.1, the rest of the paragraph after it.** The free parameters at N = 2, 3,
  the tangent space at Q for 5 ≤ N ≤ 12, the two faces with the shifts as transfer matrices
  at N = 4, and the consequence for analytic families of binary face weights are not
  formalized. The hard-hexagon control is formalized only at z = 2, N = 4, 5, 6, in the
  normalized chart.
- **Proposition 4.2 at a general presentation.** The tangent space and the local orbit are
  proved at the canonical presentation (Q₀, Q₀). At an arbitrary presentation Q, Lean proves
  the two consequences: near Q commutation implies T_M(W) proportional to T_M(Q), and the
  statement on analytic families. That near an arbitrary Q the solution set is the orbit is
  not formalized. For M = 8 only the five listed activities are covered, as in the paper.
- **The extra direction at hard hexagons.** Lean proves that the tangent space at hard
  hexagons on both types (z = 2, M = 6, 8) has dimension 7, with one extra direction that is
  the same on the two types. That this direction is the tangent of the binary curve of
  commuting partners is not formalized.
- **Proposition 4.4 on the seven weights.** The statement that (I₂I₁)⁵W is W times a scalar
  and corner factors of product one is not a single Lean theorem. Lean proves the action on
  the reduced coordinates and the normal form of a face weight by a scalar, corner factors
  and its reduced coordinates (`InversionGroup.corner_form`).
- **Remark 3.5.** The algebraic facts are formalized. The identification of {F = 0} with
  Baxter's solvable diagonal model is cited, not formalized, and so is the integrability of
  hard hexagons and of the RSOS models used in Section 3.4.
- **Remark 5.4** (transfer matrices of the lift) and **Remark A.1** (uniformity) are not
  formalized as stated. Theorem 2 is formalized with the uniformity hypothesis of
  Definition 5.1, as stated in the paper.
- **Definition 2.1** is formalized for scalar face weights, which is the setting of every
  theorem of the paper.
- **The script `verify_certificates.py`.** Its checks are not all restated in Lean; the
  `OriginalChecks*` modules cover part of them. The transfer-matrix and inversion
  computations of the paper are also in the
  [computation repository](https://github.com/gabrielortegaproyectos/hard-square-yang-baxter-obstruction).
- **The discussion (Section 6)**, the conjectures and expectations, and the comparisons with
  the literature are not formalized.

## Assumptions and external dependencies

The formalization assumes nothing beyond Lean and Mathlib. `Paper/External.lean`, the place
for results taken from the literature without proof, is empty, and no `axiom` is declared in
`Paper`. Continuous integration builds every module with `--wfail` (warnings, including
`declaration uses 'sorry'`, are errors) and runs `scripts/PrintAxioms.lean`, which prints the
axioms of the declarations listed above. Each depends at most on `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib; the check fails
on any other axiom, `sorryAx` included. For the 148 declarations listed there, 136 depend on
all three, 11 on `propext` and `Quot.sound` only, and one on none. No `native_decide` is used.

From Mathlib the proofs use, among others, the identity theorem for analytic functions
(Theorem 1, Corollary C.2, Proposition C.3 and Proposition 4.2) and the inverse function
theorem (Proposition 4.2).

## Conventions

- Binary face weights are vectors (w₀, …, w₆) in the order of the paper, so the canonical
  pure face of activity z is `pureFace z 1 1 1` = (1, 1, 1, 1, 1, z, z).
- `Torus n` has side n + 1, and `transfer (n := n)` and `staggeredTransfer (n := n)` are row
  transfer matrices on circumference N = n + 1. For example `binaryCommutation 3` is the
  statement of Proposition 4.1 for N = 4.
- On A₄, `fourAlphabet` encodes a height as the pair (parity, occupation); the face weights
  of the two parity types are `Types K = Bit → BinaryWeights K`.
- The second torus coordinate grows downwards.

## Building

You need [elan](https://github.com/leanprover/elan). The toolchain is fixed by
`lean-toolchain` (Lean `v4.32.2`) and Mathlib by `lake-manifest.json` (commit
`905b95818eb32af7874a58b427f50c1711a5e96c`, tagged `v4.32.2`).

```sh
git clone https://github.com/gabrielortegaproyectos/hard-square-yang-baxter-lean
cd hard-square-yang-baxter-lean
lake exe cache get           # download the compiled Mathlib
lake build --wfail           # build every module under Paper/
lake env lean scripts/PrintAxioms.lean
```

The Mathlib cache takes several gigabytes of disk. Building this package from scratch takes
one to two hours on a four-core GitHub runner.

## How to cite

Please cite the paper:

```bibtex
@misc{OrtegaPenaAncavil2026,
  author        = {Ortega, Gabriel and Pe{\~n}a-Ancavil, Eliecer},
  title         = {Hard hexagons, hard squares and {Yang--Baxter} families of face weights},
  year          = {2026},
  eprint        = {2611.06780},
  archivePrefix = {arXiv},
  primaryClass  = {math-ph}
}
```

To cite this formalization, use [`CITATION.cff`](CITATION.cff) (GitHub shows it under
*Cite this repository*). Each release is archived on Zenodo, with a DOI.

## Numbering in arXiv v1

| This repository (revised version of the paper) | arXiv v1 |
|---|---|
| Theorem 1 | Theorem 2 |
| Theorem 2 (classification of height encodings) | Theorem 1 and Proposition 2.5 |
| Example 2.3, Definitions 2.4, 2.5 | Example 2.4, Definitions 2.7, 2.8 |
| Lemma 2.6, Example 2.7 | Lemma 2.12, Example 2.13 |
| Remark 3.5 | Remark 3.6 |
| Definition 5.1, Corollary 5.2, Remarks 5.3, 5.4 | Definition 2.3, Corollary 3.5, Remarks 2.6, 2.11 |
| Propositions B.1, B.2 | Propositions 2.9, 2.10 |
| Appendix C: Theorem C.1, Corollary C.2, Proposition C.3, equations (C.1), (C.2) | Section 4: Theorem 4.1, Corollary 4.2, Proposition 4.3, equations (4.1), (4.2) |
| Appendix D: Theorem D.1, Proposition D.2, equations (D.1)–(D.3) | Theorem 3.7, Proposition 3.8, equations (3.19)–(3.21) |

Definitions 2.1 and 2.2, Theorems 3.1, 3.3 and 3.4, Remark 3.2 and equations (2.1)–(2.6)
and (3.1)–(3.18) have the same numbers in both versions. Section 4 (Propositions 4.1, 4.2
and 4.4, Remark 4.3) and Remarks A.1 and B.3 are not in arXiv v1.

## AI assistance

As stated in the paper, the authors used Anthropic Claude Fable 5.2 to assist with this
formalization. The authors checked the Lean statements against the paper.

## License

MIT; see [LICENSE](LICENSE).
