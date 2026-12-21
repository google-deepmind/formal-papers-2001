/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, "Classifying Spinor
   Structures", arXiv:math-ph/0106007 (v2), https://arxiv.org/abs/math-ph/0106007. Original
   paper copyright (c) 2001 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Notation

Scoped notation shared by the whole formalization of `arXiv:math-ph/0106007v2`, chosen to match
the thesis:

* `π₁(X, x)` is the fundamental group `FundamentalGroup X x` of `X` at the basepoint `x`.
* `H¹(M; A)` is the first singular cohomology group of `M` with coefficients in the abelian
  group `A`, as in Proposition 7.15. It is a `ℤ`-module: Mathlib and TauCeti define singular
  cohomology with coefficients in a module over a commutative ring, and we take that ring to
  be `ℤ`.
-/

public section

namespace Papers.arxiv_math_ph_0106007

/-- `π₁(X, x)` is the fundamental group of the space `X` at the basepoint `x`. -/
scoped notation "π₁(" X ", " x ")" => FundamentalGroup X x

/-- `H¹(M; A)` is the first singular cohomology group of the space `M` with coefficients in the
abelian group `A`. -/
scoped notation "H¹(" M "; " A ")" =>
  TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ A) (TopCat.of M) 1

end Papers.arxiv_math_ph_0106007
