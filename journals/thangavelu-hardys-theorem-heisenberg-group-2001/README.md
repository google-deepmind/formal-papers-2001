# Formalization of `thangavelu-hardys-theorem-heisenberg-group-2001`

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An analogue of Hardy's theorem for the Heisenberg group*
- **Author(s)**: Sundaram Thangavelu
- **Copyright**: Copyright (c) 2001 Sundaram Thangavelu (retained under CC BY 4.0).
- **Source**: *Colloquium Mathematicum* 87 (2001), no. 1, 137–145, <https://doi.org/10.4064/cm87-1-9> (`thangavelu-hardys-theorem-heisenberg-group-2001`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 files and companion `README.md` are an AI-generated mathematical formalization adapted from the source article (Lean 4 formalization licensed under Apache-2.0). No endorsement by or affiliation with the original author or copyright holders is implied.

## Status

Complete Lean 4 formalization across 17 modules in `Papers/thangavelu_hardys_theorem_heisenberg_group_2001/`, compiling with zero `sorry`s and zero warnings under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- `Defs.lean`: Heisenberg group $H^n = \mathbb{C}^n \times \mathbb{R}$, Lebesgue Haar measure, group convolution `heisenbergConv`, central Fourier transform `centralFourier`, twisted convolution `twistedConv`, Schrödinger representations `schrodingerRep`, Weyl/group Fourier transforms `weylTransform` and `groupFourierTransform`, normalized/rescaled Hermite functions `hermiteFun1D`, `hermiteFun`, `hermiteFunScaled`, `hermiteFunLp`, Hilbert–Schmidt operators `IsHilbertSchmidt` and `IsHilbertSchmidtExpWeighted`, and the Gaveau–Hulanicki sublaplacian heat kernel `heatKernel`.
- `ClassicalHardy.lean`: 1D and $n$-dimensional classical Hardy uncertainty principles via Phragmén–Lindelöf (`hardy_fin_gt`).
- `HermiteFunctions.lean`: Orthonormal completeness of Hermite functions (`hermiteBasis`).
- `HeatKernel.lean`: Complex contour shift, Gaveau–Hulanicki exponential decay (`heatKernel_bound` with $A = \pi / 96$), $L^1$/$L^2$ integrability, and positivity at the identity.
- `SchrodingerRep.lean`: Coherent-state totality and unitary invariance of Hilbert–Schmidt norms.
- `HeatKernelWeyl.lean`: Central Fourier formula (`centralFourier_heatKernel`) and semigroup identity $\pi_\lambda(p_t^\lambda) = e^{-t H(\lambda)}$.
- `WeylHardy.lean`: Proof of **Theorem 2.1** (`theorem_2_1`, Hardy's theorem for the Weyl transform $\pi_\lambda(g)$).
- `MehlerHardy.lean`: Proof of **Theorem 2.2** (`theorem_2_2`, Hardy's theorem for Hermite expansions via the Bargmann transform).
- `WeylPlancherel.lean`: Plancherel theorem for the Weyl transform (`weylTransform_plancherel`).
- `HeisenbergConv.lean`: $L^1$/$L^2$ convolution bounds and the Heisenberg Plancherel theorem.
- `HeisenbergUniqueness.lean`: $L^2$ convolution factorization (`l2_conv_factorization`) and strip analyticity of the central Fourier transform.
- `HeisenbergHardy.lean`: Proofs of **Theorem 1.1** (`theorem_1_1`) and **Theorem 1.2** (`theorem_1_2`).
- `OperatorAction.lean`: Left-invariant homogeneous degree-2 operator representation `LeftInvariantHomog2Op`, pointwise differential actions `dPiFun` and `euclideanSecondOrderApply`, Hermite harmonic-oscillator differential identity (`hermiteFun_harmonic_eq`), and Schwartz-space integration-by-parts injectivity (`schrodinger_injective_follandStein`, `schrodinger_injective_linearCombPartial`).
- `RocklandElliptic.lean`: Left-invariant homogeneous degree-2 Rockland operators (`IsRocklandOp` with Schwartz-vector injectivity, `RocklandHeatKernelData`, `RocklandHeatSystem`), second-order uniformly elliptic operators commuting with $H$ (`EuclideanSecondOrderOp` with `principal_symm` and `onHermiteSpan_eq`, `EllipticHermiteSystem`), and proofs of **Theorem 1.3** (`theorem_1_3_eq_zero`, `theorem_1_3`) and **Theorem 1.4** (`theorem_1_4_eq_zero`, `theorem_1_4`).
- `Section3Examples.lean`: Section 3 operators and invariance results—Folland–Stein operators (`follandSteinOp`, `follandStein_theorem_1_3`), $U(n)$ action and heat-kernel invariance (`unitaryAction`, `heatKernel_unitary_invariant`), $T(n)$-invariant partial sublaplacians (`partialSublaplacianOp`, `linearCombPartialSublaplacianOp`, `linearCombPartialSublaplacianOp_theorem_1_3`), and kernel transfer (`transferredKernel`, `transferredKernel_gaussian_decay`, `pi1_kernel_transfer`).
- `NonVacuity.lean`: Unconditional inhabitants `sublaplacianRocklandSystem` and `hermiteEllipticSystem` together with joint non-vacuity witnesses (`nonvacuity_theorem_1_1`, `nonvacuity_theorem_1_2`, `nonvacuity_theorem_1_3`, `nonvacuity_follandStein_theorem_1_3`, `nonvacuity_linearCombPartialSublaplacianOp_theorem_1_3`, `nonvacuity_theorem_1_4`).
- `Main.lean`: Convenience entry-point module re-exporting all 16 component modules.

## Theorem Correspondence

| Paper Result | `.source/main.tex` | Lean 4 Declaration | File |
| :--- | :--- | :--- | :--- |
| Heat kernel decay bound | `main.tex:109-111`, `main.tex:206-209` | `heatKernel_bound` | `HeatKernel.lean` |
| Central Fourier heat kernel formula | `main.tex:198-200` | `centralFourier_heatKernel` | `HeatKernelWeyl.lean` |
| **Theorem 1.1** (Sublaplacian heat kernel Hardy) | `main.tex:121-123` | `theorem_1_1` | `HeisenbergHardy.lean` |
| **Theorem 1.2** (Group Fourier Hardy) | `main.tex:137-141` | `theorem_1_2` | `HeisenbergHardy.lean` |
| **Theorem 1.3** (Rockland heat kernel Hardy) | `main.tex:163-167` | `theorem_1_3`, `theorem_1_3_eq_zero` | `RocklandElliptic.lean` |
| **Theorem 1.4** (Elliptic–Hermite heat kernel Hardy) | `main.tex:179-186` | `theorem_1_4`, `theorem_1_4_eq_zero` | `RocklandElliptic.lean` |
| **Theorem 2.1** (Weyl transform Hardy) | `main.tex:249-252` | `theorem_2_1` | `WeylHardy.lean` |
| **Theorem 2.2** (Hermite expansion Hardy) | `main.tex:317-321` | `theorem_2_2` | `MehlerHardy.lean` |
| Folland–Stein Rockland & coercivity | `main.tex:339-342` | `follandSteinOp_isRocklandOp`, `follandSteinOp_coercive`, `follandStein_theorem_1_3` | `Section3Examples.lean` |
| $U(n)$-invariance of group law & $p_t$ | `main.tex:344-354` | `unitaryAction_mul`, `heatKernel_unitary_invariant` | `Section3Examples.lean` |
| $T(n)$-invariant partial sublaplacians | `main.tex:359-363` | `linearCombPartialSublaplacianOp_isRocklandOp`, `linearCombPartialSublaplacianOp_coercive`, `linearCombPartialSublaplacianOp_theorem_1_3` | `Section3Examples.lean` |
| Kernel transfer $\pi_1(p)$ & Gaussian decay | `main.tex:370-389` | `transferredKernel`, `transferredKernel_gaussian_decay`, `pi1_kernel_transfer` | `Section3Examples.lean` |
| Unconditional non-vacuity witnesses | — | `sublaplacianRocklandSystem`, `hermiteEllipticSystem`, `nonvacuity_theorem_1_1`–`nonvacuity_theorem_1_4` | `NonVacuity.lean` |

## Formalization Notes

- **Explicit Gaveau–Hulanicki decay constant**: `heatKernel_bound` establishes $|p_t(z, s)| \le C_n t^{-(n+1)} e^{-A(|z|^2 + |s|)/t}$ with the concrete constant $A = \pi / 96 > 0$ via complex contour shifting, rather than treating the decay rate as an unproved black box.
- **Unbounded operator, Schwartz $C^\infty$ vectors, and semigroup interfaces**: In `Defs.lean`, `IsHilbertSchmidtExpWeighted n lam b A` characterizes when $A e^{b H(\lambda)}$ (defined initially on the dense span of rescaled Hermite functions $\Phi_\alpha^{|\lambda|}$) extends to a Hilbert–Schmidt operator on $L^2(\mathbb{R}^n)$ via bounded extension on the orthonormal basis. In `RocklandElliptic.lean`, `IsRocklandOp` requires injectivity of the differential operator $d\pi_\lambda(L)$ (`dPiFun`) on the Schwartz space `SchwartzMap (Fin n → ℝ) ℂ` of $C^\infty$ vectors of $\pi_\lambda$, `EuclideanSecondOrderOp` couples the symbolic coefficients `(principal, firstOrder, zeroOrder)` to `onHermiteSpan` via `onHermiteSpan_eq` and `principal_symm`, and `RocklandHeatKernelData` / `RocklandHeatSystem` / `EllipticHermiteSystem` capture the coercivity, spectral-commutativity, Dziubański–Hebisch–Zienkiewicz / Davies heat-kernel decay, and finite-dimensional eigenspace ODE semigroup properties; `NonVacuity.lean` unconditionally instantiates these structures for the sublaplacian $\mathcal{L}$, $\mathcal{L}_0$, $\sum_{j=1}^n \mathcal{L}_j$, and harmonic oscillator $H$.
- **Dimension convention ($n \ge 1$)**: Theorems 1.1–1.4, 2.1–2.2, and the Section 3 Rockland/coercivity results include the standing hypothesis `hn : 0 < n`, matching the paper's setting on $H^n = \mathbb{C}^n \times \mathbb{R}$ and $\mathbb{R}^n$ with $n \ge 1$ (at $n = 0$, the sublaplacian vanishes and cannot satisfy the Rockland or $P \ge c H$ conditions).
- **"Added in proof" remark (`main.tex:392-393`)**: The paper closes with an unproved note stating sharper thresholds ($0 < t' < t$ in Theorem 1.1 and $ab > 1/4$ in Theorem 1.2); this formalization covers the results proved in Sections 1–3 ($0 < t' < t/2$ in `theorem_1_1` and $ab > 1/2$ in `theorem_1_2`).

