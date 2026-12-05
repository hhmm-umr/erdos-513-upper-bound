/-
Copyright 2026 The Erdos513UpperBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Pi

/-!
# Palomar Challenge: Certified Upper Bound of 31/50 = 0.62000 for Erdős Problem #513

Reproduces verbatim the `Polynomial.instAlgebraPi` instance from
`FormalConjecturesForMathlib/Algebra/Polynomial/Algebra.lean` and the definitions
`Erdos513.ratio` and `Erdos513.maxTermConstant` from
`FormalConjectures/ErdosProblems/513.lean`, together with the four target theorem statements:

- `Erdos513.liminf_ratio_le`
- `Erdos513.maxTermConstant_le`
- `Erdos513.erdos_513.variants.upper_bound`
- `Erdos513.maxTermConstant_lt_tomar`
-/

@[expose] public section

open scoped Nat
open Filter Polynomial

namespace Polynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

noncomputable instance instAlgebraPi : Algebra R[X] (S → S) :=
  (RingHom.pi fun s ↦ (Polynomial.aeval s).toRingHom).toAlgebra

end Polynomial

namespace Erdos513

/-- The ratio $\mu(r, f) / M(r, f)$ of the maximum power-series term at the origin
to the maximum modulus on the circle $|z| = r$. -/
noncomputable def ratio (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (⨆ n, ‖iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * r ^ n‖) / (⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖)

/-- The **Erdős maximum term constant** $B$: the supremum, over all transcendental entire
functions $f$, of $\liminf_{r \to \infty} \mu(r, f) / M(r, f)$. -/
noncomputable def maxTermConstant : ℝ :=
  ⨆ f : {f : ℂ → ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f},
    liminf (fun r : ℝ => ratio r f) atTop

/-- **Headline Theorem 1**: For every transcendental entire function $f$,
$$\liminf_{r \to \infty} \frac{\mu(r, f)}{M(r, f)} \le \frac{31}{50} = 0.62.$$ -/
theorem liminf_ratio_le (f : ℂ → ℂ)
    (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f) :
    Filter.liminf (fun r : ℝ => Erdos513.ratio r f) Filter.atTop ≤ (31 : ℝ) / 50 := by
  sorry

/-- **Headline Theorem 2**: The Erdős Problem #513 maximum term constant satisfies
`Erdos513.maxTermConstant ≤ 31 / 50`. -/
theorem maxTermConstant_le : Erdos513.maxTermConstant ≤ (31 : ℝ) / 50 := by
  sorry

/-- **Headline Theorem 3**: There is $c > 0$ such that
`Erdos513.maxTermConstant ≤ 2 / Real.pi - c`
(exact verbatim match to `FormalConjectures/ErdosProblems/513.lean`). -/
theorem erdos_513.variants.upper_bound :
    ∃ c > (0 : ℝ), Erdos513.maxTermConstant ≤ 2 / Real.pi - c := by
  sorry

/-- **Headline Theorem 4**: Strict improvement over Tomar (2026, $0.63005$). -/
theorem maxTermConstant_lt_tomar : Erdos513.maxTermConstant < 0.63005 := by
  sorry

end Erdos513
