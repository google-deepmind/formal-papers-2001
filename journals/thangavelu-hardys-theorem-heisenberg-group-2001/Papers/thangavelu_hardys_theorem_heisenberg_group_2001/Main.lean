module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundaram Thangavelu, "An analogue of
   Hardy's theorem for the Heisenberg group", Colloquium Mathematicum 87 (2001), no. 1,
   137-145, https://doi.org/10.4064/cm87-1-9 (thangavelu-hardys-theorem-heisenberg-group-2001).
   Original paper copyright (c) 2001 Sundaram Thangavelu / Institute of Mathematics, Polish
   Academy of Sciences, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: adapted toward Lean 4 formalization; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernelWeyl
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.WeylHardy
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.MehlerHardy
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.WeylPlancherel
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergConv
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergUniqueness
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergHardy
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.OperatorAction
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.RocklandElliptic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Section3Examples
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.NonVacuity

import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.ClassicalHardy

/-!
# An Analogue of Hardy's Theorem for the Heisenberg Group (Thangavelu 2001)

Entry-point module re-exporting all components of the formalization of
S. Thangavelu, *An analogue of Hardy's theorem for the Heisenberg group*,
*Colloquium Mathematicum* 87 (2001), no. 1, 137–145 (`https://doi.org/10.4064/cm87-1-9`):

* `Defs`: Heisenberg group $H^n$, Haar measure, convolution, Schrödinger representations
  $\pi_\lambda$, Weyl and group Fourier transforms, Hermite functions, Hilbert–Schmidt operators,
  and $p_t$.
* `ClassicalHardy`: 1D and $n$D classical Hardy uncertainty principle.
* `HermiteFunctions`: Orthonormal completeness of Hermite functions (`hermiteBasis`).
* `HeatKernel`: Complex contour shift and Gaveau–Hulanicki decay `heatKernel_bound`.
* `SchrodingerRep`: Coherent state totality and unitary invariance of Hilbert–Schmidt norms.
* `HeatKernelWeyl`: Central Fourier transform `centralFourier_heatKernel` and
  $\pi_\lambda(p_t^\lambda) = e^{-t H(\lambda)}$.
* `WeylHardy`: **Theorem 2.1** (`theorem_2_1`, Hardy's theorem for the Weyl transform
  $\pi_\lambda(g)$).
* `MehlerHardy`: **Theorem 2.2** (`theorem_2_2`, Hardy's theorem for Hermite expansions).
* `WeylPlancherel`: Plancherel theorem for the Weyl transform (`weylTransform_plancherel`).
* `HeisenbergConv`: $L^1$/$L^2$ convolution bounds and the Heisenberg Plancherel theorem.
* `HeisenbergUniqueness`: $L^2$ convolution factorization and central Fourier strip analyticity.
* `HeisenbergHardy`: **Theorem 1.1** (`theorem_1_1`) and **Theorem 1.2** (`theorem_1_2`).
* `OperatorAction`: Genuine differential actions $d\pi_\lambda(L)$ and $P(x, D)$ on
  functions / Schwartz vectors and Hermite integration-by-parts injectivity lemmas.
* `RocklandElliptic`: **Theorem 1.3** (`theorem_1_3`) and **Theorem 1.4** (`theorem_1_4`).
* `Section3Examples`: Folland–Stein operators, $U(n)$/$T(n)$ partial sublaplacians, and kernel
  transfer.
* `NonVacuity`: Unconditional non-vacuity witnesses for Theorems 1.1–1.4 and Section 3.
-/

public section

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
