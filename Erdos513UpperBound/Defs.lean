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
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Pi

/-!
# Core Definitions for Erdős Problem #513

Reproduces verbatim the `Polynomial.instAlgebraPi` instance from
`FormalConjecturesForMathlib/Algebra/Polynomial/Algebra.lean` and the definitions
`Erdos513.ratio` and `Erdos513.maxTermConstant` from
`FormalConjectures/ErdosProblems/513.lean`.
-/

@[expose] public section

open scoped Nat
open Filter Polynomial

namespace Polynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

noncomputable instance instAlgebraPi : Algebra R[X] (S → S) :=
  (RingHom.pi fun s ↦ (Polynomial.aeval s).toRingHom).toAlgebra

@[simp]
lemma algebraMap_algebraPi (p : R[X]) (s : S) :
    algebraMap R[X] (S → S) p s = aeval s p := rfl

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

/-- Target upper bound $\beta_0 = 31/50 = 0.62$. -/
noncomputable def beta0 : ℝ := (31 : ℝ) / 50

/-- Reciprocal bound $\gamma_0 = 1/\beta_0 = 50/31$. -/
noncomputable def gamma0 : ℝ := (50 : ℝ) / 31

/-- Non-equal step bound for $p < q$: $M_> = 29/200$. -/
noncomputable def Mgt : ℝ := (29 : ℝ) / 200

/-- Non-equal step bound for $p \ne q$: $M_{\ne} = 43/200$. -/
noncomputable def Mneq : ℝ := (43 : ℝ) / 200

/-- Parseval radius squared limit $\gamma_0^2 - 2 = 578/961$. -/
noncomputable def r2Lim : ℝ := (578 : ℝ) / 961

end Erdos513
