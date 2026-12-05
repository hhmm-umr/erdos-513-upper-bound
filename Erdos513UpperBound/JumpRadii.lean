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

public import Erdos513UpperBound.Defs
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Compact

/-!
# Jump Radii, Fourier Duality, Parseval, and Step-Transition Identities (Lemmas 1–2)

For any transcendental entire function $f : \mathbb{C} \to \mathbb{C}$ satisfying
$\liminf_{r \to \infty} \mu(r, f) / M(r, f) > \beta_0 = 31/50$, we construct a strictly
increasing sequence of jump radii $R_0 < r_0 < r_1 < \cdots$ and central indices
$n_0 < n_1 < n_2 < \cdots$ with steps $m_k := n_{k+1} - n_k \ge 1$, together with
normalized Fourier coefficient sequences $c_k : \mathbb{Z} \to \mathbb{C}$ and
$b_k(j) := c_k(j m_k)$ satisfying:
- $c_k(0) = c_k(m_k) = 1$,
- $L^1$–$L^\infty$ duality with constant $\gamma_0 = 50/31$,
- Parseval's inequality $|b_k(-1)|^2 + |b_k(2)|^2 \le \gamma_0^2 - 2 = 578/961$,
- the exact master transition identity $c_{k+1}(t) = c_k(m_k + t)\,\tau_k^t$ ($\tau_k \ne 0$),
  yielding both the general-step product formulas and the equal-step identities
  $b_{k+1}(-1) = z_k$, $b_k(3) = z_k^2 b_{k+1}(2)$, and $b_{k+1}(-2) = z_k^2 b_k(-1)$
  where $z_k := b_k(2)$.
-/

@[expose] public section

open scoped Nat Real
open Filter MeasureTheory Polynomial Set

namespace Erdos513.JumpRadii

/-! ### 1. Trigonometric Polynomials, Orthogonality, and $L^1$–$L^\infty$ Duality -/

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] {E : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (S : Finset ι) {g : ι → ℝ → E} (hg : ∀ i ∈ S, Continuous (g i)) :
    Continuous (fun θ : ℝ => ∑ i ∈ S, g i θ) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun θ : ℝ => ∑ i ∈ insert a s, g i θ) =
        fun θ => g a θ + ∑ i ∈ s, g i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {g : ι → ℝ → E} {a b : ℝ}
    (hg : ∀ i ∈ S, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun θ => ∑ i ∈ S, g i θ) volume a b := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun θ : ℝ => ∑ i ∈ insert x s, g i θ) =
        fun θ => g x θ + ∑ i ∈ s, g i θ := by
      ext θ; exact Finset.sum_insert hx
    rw [hfun]
    exact (hg x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {g : ι → ℝ → E} {a b : ℝ}
    (hg : ∀ i ∈ S, IntervalIntegrable (g i) volume a b) :
    ∫ θ in a..b, (∑ i ∈ S, g i θ) = ∑ i ∈ S, ∫ θ in a..b, g i θ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun θ : ℝ => ∑ i ∈ insert x s, g i θ) =
        fun θ => g x θ + ∑ i ∈ s, g i θ := by
      ext θ; exact Finset.sum_insert hx
    have hsum_int : IntervalIntegrable (fun θ => ∑ i ∈ s, g i θ) volume a b :=
      intervalIntegrable_sum_finset s fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [hfun, intervalIntegral.integral_add (hg x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert hx]

/-- Trigonometric polynomial $\sum_{s \in S} t_s e^{-i s \theta}$. -/
noncomputable def trigEval (S : Finset ℤ) (coeff : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ s ∈ S, coeff s * Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I)

/-- $L^1$–$L^\infty$ duality bound for a coefficient sequence $c : \mathbb{Z} \to \mathbb{C}$
with modulus constant $\gamma$. -/
def HasDualBound (γ : ℝ) (c : ℤ → ℂ) : Prop :=
  ∀ (S : Finset ℤ) (coeff : ℤ → ℂ),
    (∑ s ∈ S, coeff s * c s).re ≤
      γ * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S coeff θ‖)

lemma continuous_exp_int_mul_I (k : ℤ) :
    Continuous (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := by
  have h : Continuous (fun θ : ℝ => (k : ℂ) * (θ : ℂ) * Complex.I) :=
    (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
  exact Complex.continuous_exp.comp h

lemma continuous_trigEval (S : Finset ℤ) (coeff : ℤ → ℂ) :
    Continuous (trigEval S coeff) := by
  unfold trigEval
  refine continuous_sum_finset S fun s _ => continuous_const.mul ?_
  have h : Continuous (fun θ : ℝ => -(s : ℂ) * (θ : ℂ) * Complex.I) :=
    (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
  exact Complex.continuous_exp.comp h

lemma periodic_exp_int_mul_I (k : ℤ) :
    Function.Periodic (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) (2 * Real.pi) := by
  intro θ
  dsimp only
  have h : (k : ℂ) * (((θ + 2 * Real.pi : ℝ) : ℂ)) * Complex.I =
      (k : ℂ) * (θ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma periodic_trigEval (S : Finset ℤ) (coeff : ℤ → ℂ) :
    Function.Periodic (trigEval S coeff) (2 * Real.pi) := by
  intro θ
  unfold trigEval
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have h := periodic_exp_int_mul_I (-s) θ
  simpa [Int.cast_neg] using h

lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hk]
    have hc : ((k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) / ((k : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => ((k : ℂ) * Complex.I) * (t : ℂ))
          ((k : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((k : ℂ) * Complex.I)
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)))
          (Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) * ((k : ℂ) * Complex.I)) θ :=
        h1.cexp
      have h3 := h2.div_const ((k : ℂ) * Complex.I)
      have hfun : (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) / ((k : ℂ) * Complex.I)) =
          (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) / ((k : ℂ) * Complex.I)) := by
        ext t; congr 2; ring
      rw [hfun] at h3
      have hval : Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) * ((k : ℂ) * Complex.I) /
          ((k : ℂ) * Complex.I) = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hc]
        congr 1; ring
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_exp_int_mul_I k).intervalIntegrable _ _)]
    have h2pi : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hzero : Complex.exp ((k : ℂ) * ((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    rw [h2pi, hzero, sub_self]

lemma HasDualBound.of_fourier {F : ℝ → ℂ} {c : ℤ → ℂ} {γ : ℝ}
    (hFcont : Continuous F) (hFbd : ∀ θ : ℝ, ‖F θ‖ ≤ γ)
    (hc : ∀ s : ℤ,
      c s = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I)) :
    HasDualBound γ c := by
  intro S coeff
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsum : ∑ s ∈ S, coeff s * c s =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * trigEval S coeff θ := by
    have h1 : ∑ s ∈ S, coeff s * c s =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∑ s ∈ S, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            coeff s * (F θ * Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hc s, intervalIntegral.integral_const_mul]
      ring
    rw [h1]
    congr 1
    rw [← intervalIntegral_sum_finset]
    · refine intervalIntegral.integral_congr fun θ _ => ?_
      unfold trigEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    · intro s _
      refine (continuous_const.mul (hFcont.mul ?_)).intervalIntegrable _ _
      simpa [Int.cast_neg] using continuous_exp_int_mul_I (-s)
  rw [hsum]
  have hre : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * trigEval S coeff θ).re ≤
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * trigEval S coeff θ‖ := Complex.re_le_norm _
  refine hre.trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have hint_norm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * trigEval S coeff θ‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ * trigEval S coeff θ‖ :=
    intervalIntegral.norm_integral_le_integral_norm (le_of_lt hpi)
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ * trigEval S coeff θ‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), γ * ‖trigEval S coeff θ‖ := by
    refine intervalIntegral.integral_mono_on (le_of_lt hpi)
      ((hFcont.mul (continuous_trigEval S coeff)).norm.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_trigEval S coeff).norm).intervalIntegrable _ _) ?_
    intro θ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hFbd θ) (norm_nonneg _)
  have hint_mul : ∫ θ in (0 : ℝ)..(2 * Real.pi), γ * ‖trigEval S coeff θ‖ =
      γ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S coeff θ‖ :=
    intervalIntegral.integral_const_mul γ _
  have hstep := hint_norm.trans (hint_le.trans_eq hint_mul)
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  calc
    1 / (2 * Real.pi) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * trigEval S coeff θ‖
      ≤ 1 / (2 * Real.pi) * (γ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S coeff θ‖) :=
        mul_le_mul_of_nonneg_left hstep hpos
    _ = γ * (1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S coeff θ‖) := by ring

lemma integral_periodic_mul_nat {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) {d : ℕ} (hd : 0 < d) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((d : ℝ) * θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := g) hd_ne
  simp only [mul_zero, smul_eq_mul] at h1
  rw [h1]
  have hper := hg_per.intervalIntegral_add_zsmul_eq (d : ℤ) 0
    (fun t₁ t₂ => hg_cont.intervalIntegrable t₁ t₂)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hper
  rw [hper]
  field_simp

lemma integral_periodic_neg {g : ℝ → ℝ} (hg_per : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (-θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  rw [intervalIntegral.integral_comp_neg]
  simp only [neg_zero]
  have h := hg_per.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  have h1 : -(2 * Real.pi) + 2 * Real.pi = 0 := by ring
  rw [h1, zero_add] at h
  exact h

lemma HasDualBound.scale {γ : ℝ} {c : ℤ → ℂ} (hc : HasDualBound γ c) {d : ℕ} (hd : 0 < d) :
    HasDualBound γ (fun j => c (j * (d : ℤ))) := by
  classical
  intro S coeff
  let idxMap : ℤ → ℤ := fun j => j * (d : ℤ)
  have hidx_inj : Function.Injective idxMap := fun j₁ j₂ h =>
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') h
  let S' : Finset ℤ := S.image idxMap
  let coeff' : ℤ → ℂ := fun s => if s % (d : ℤ) = 0 then coeff (s / (d : ℤ)) else 0
  have hcoeff' : ∀ j : ℤ, coeff' (idxMap j) = coeff j := by
    intro j
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
    simp [coeff', idxMap, Int.mul_ediv_cancel j hd_ne]
  have hsum : ∑ s ∈ S', coeff' s * c s = ∑ j ∈ S, coeff j * c (j * (d : ℤ)) := by
    rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    refine Finset.sum_congr rfl fun j _ => by rw [hcoeff' j]
  have htrig : ∀ θ : ℝ, trigEval S' coeff' θ = trigEval S coeff ((d : ℝ) * θ) := by
    intro θ
    unfold trigEval
    rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff' j]
    congr 2
    simp only [idxMap]
    push_cast
    ring
  have hbound := hc S' coeff'
  rw [hsum] at hbound
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S' coeff' θ‖ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S coeff θ‖ := by
    have heq : (fun θ => ‖trigEval S' coeff' θ‖) = (fun θ => ‖trigEval S coeff ((d : ℝ) * θ)‖) := by
      ext θ; rw [htrig θ]
    rw [heq]
    exact integral_periodic_mul_nat (continuous_trigEval S coeff).norm
      ((periodic_trigEval S coeff).comp norm) hd
  rwa [hint] at hbound

lemma HasDualBound.reverseShift {γ : ℝ} {c : ℤ → ℂ} (hc : HasDualBound γ c) (m : ℤ) :
    HasDualBound γ (fun s => c (m - s)) := by
  classical
  intro S coeff
  let idxMap : ℤ → ℤ := fun s => m - s
  have hidx_inj : Function.Injective idxMap := fun a b h => by dsimp [idxMap] at h; omega
  let S' : Finset ℤ := S.image idxMap
  let coeff' : ℤ → ℂ := fun t => coeff (m - t)
  have hsum : ∑ t ∈ S', coeff' t * c t = ∑ s ∈ S, coeff s * c (m - s) := by
    rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    refine Finset.sum_congr rfl fun s _ => by simp [coeff', idxMap]
  have htrig : ∀ θ : ℝ, ‖trigEval S' coeff' θ‖ = ‖trigEval S coeff (-θ)‖ := by
    intro θ
    have heq : trigEval S' coeff' θ =
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) * trigEval S coeff (-θ) := by
      unfold trigEval
      rw [Finset.sum_image (fun a _ b _ h => hidx_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [coeff', idxMap, sub_sub_cancel]
      rw [mul_comm (Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) (coeff s * _),
        mul_assoc (coeff s), ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [heq, norm_mul]
    have hnorm : ‖Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(m : ℂ) * (θ : ℂ) * Complex.I = (((-(m : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, one_mul]
  have hbound := hc S' coeff'
  rw [hsum] at hbound
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S' coeff' θ‖ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval S coeff θ‖ := by
    have heq : (fun θ => ‖trigEval S' coeff' θ‖) = (fun θ => ‖trigEval S coeff (-θ)‖) := by
      ext θ; exact htrig θ
    rw [heq]
    exact integral_periodic_neg ((periodic_trigEval S coeff).comp norm)
  rwa [hint] at hbound

lemma parseval_of_fourier {F : ℝ → ℂ} {c : ℤ → ℂ} {γ : ℝ}
    (hFcont : Continuous F) (hFbd : ∀ θ : ℝ, ‖F θ‖ ≤ γ)
    (hc : ∀ s : ℤ,
      c s = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I))
    (S : Finset ℤ) :
    ∑ s ∈ S, ‖c s‖ ^ 2 ≤ γ ^ 2 := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let P : ℝ → ℂ := fun θ => ∑ s ∈ S, c s * Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I)
  have hPcont : Continuous P :=
    continuous_sum_finset S fun s _ => continuous_const.mul (continuous_exp_int_mul_I s)
  have hnonneg : (0 : ℝ) ≤
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ - P θ‖ ^ 2 := by
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg (le_of_lt hpi) fun θ _ => sq_nonneg _
  have hnorm_sq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := fun w => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_sq_re : ∀ w : ℂ, (w * starRingEnd ℂ w).re = ‖w‖ ^ 2 := fun w => by
    rw [← hnorm_sq w, Complex.ofReal_re]
  have hexpand : ∀ θ : ℝ, ‖F θ - P θ‖ ^ 2 =
      ‖F θ‖ ^ 2 - 2 * (F θ * starRingEnd ℂ (P θ)).re + ‖P θ‖ ^ 2 := by
    intro θ
    have h1 := congr_arg Complex.re (hnorm_sq (F θ - P θ))
    simp only [Complex.ofReal_re, map_sub, sub_mul, mul_sub] at h1
    have h2 : (F θ * starRingEnd ℂ (F θ)).re = ‖F θ‖ ^ 2 := hnorm_sq_re (F θ)
    have h3 : (P θ * starRingEnd ℂ (P θ)).re = ‖P θ‖ ^ 2 := hnorm_sq_re (P θ)
    have h4 : (P θ * starRingEnd ℂ (F θ)).re = (F θ * starRingEnd ℂ (P θ)).re := by
      have := Complex.conj_re (F θ * starRingEnd ℂ (P θ))
      simp only [map_mul, Complex.conj_conj] at this
      rw [mul_comm] at this
      exact this
    simp only [Complex.sub_re, h2, h3, h4] at h1
    linarith
  have hint_cross : (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ * starRingEnd ℂ (P θ)).re =
      ∑ s ∈ S, ‖c s‖ ^ 2 := by
    have hstar : ∀ θ : ℝ, starRingEnd ℂ (P θ) =
        ∑ s ∈ S, starRingEnd ℂ (c s) * Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) := by
      intro θ
      simp only [P, map_sum, map_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; rw [← Complex.exp_conj]; congr 1; simp
    have hC : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * starRingEnd ℂ (P θ) =
        ∑ s ∈ S, ((‖c s‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : (fun θ : ℝ => F θ * starRingEnd ℂ (P θ)) =
          fun θ => ∑ s ∈ S, starRingEnd ℂ (c s) *
            (F θ * Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I)) := by
        ext θ; rw [hstar θ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hterm, intervalIntegral_sum_finset]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [intervalIntegral.integral_const_mul, ← mul_assoc,
          mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ) (starRingEnd ℂ (c s)), mul_assoc, ← hc s]
        rw [mul_comm, ← hnorm_sq]
      · intro s _
        refine (continuous_const.mul (hFcont.mul ?_)).intervalIntegrable _ _
        simpa [Int.cast_neg] using continuous_exp_int_mul_I (-s)
    have hre := congr_arg Complex.re hC
    have hint_re : (∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ * starRingEnd ℂ (P θ)).re) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * starRingEnd ℂ (P θ)).re := by
      have hcont : Continuous (fun θ => F θ * starRingEnd ℂ (P θ)) :=
        hFcont.mul (Complex.continuous_conj.comp hPcont)
      simpa [Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (2 * Real.pi)))
    rw [hint_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum] at hre
    exact hre
  have hint_P : (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ ^ 2 = ∑ s ∈ S, ‖c s‖ ^ 2 := by
    have hC : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * starRingEnd ℂ (P θ) =
        ∑ s ∈ S, ((‖c s‖ ^ 2 : ℝ) : ℂ) := by
      have hstar : ∀ θ : ℝ, starRingEnd ℂ (P θ) =
          ∑ t ∈ S, starRingEnd ℂ (c t) * Complex.exp (-(t : ℂ) * (θ : ℂ) * Complex.I) := by
        intro θ
        simp only [P, map_sum, map_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1; rw [← Complex.exp_conj]; congr 1; simp
      have hterm : (fun θ : ℝ => P θ * starRingEnd ℂ (P θ)) =
          fun θ : ℝ => ∑ s ∈ S, ∑ t ∈ S, (c s * starRingEnd ℂ (c t)) *
            Complex.exp (((s - t : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        ext θ
        rw [hstar θ]
        dsimp only [P]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hexp : Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-(t : ℂ) * (θ : ℂ) * Complex.I) =
            Complex.exp (((s - t : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring
      rw [hterm, intervalIntegral_sum_finset]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [intervalIntegral_sum_finset]
        · rw [Finset.mul_sum]
          have hinner : ∑ t ∈ S, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), (c s * starRingEnd ℂ (c t)) *
                Complex.exp (((s - t : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
              ∑ t ∈ S, if s = t then ((‖c s‖ ^ 2 : ℝ) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I (s - t)]
            by_cases hst : s = t
            · subst hst
              simp only [sub_self, ↓reduceIte]
              rw [← hnorm_sq]
              push_cast
              field_simp
            · have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
              simp [hne, hst]
          rw [hinner, Finset.sum_ite_eq S s, ite_eq_left_iff.mpr fun h => absurd hs h]
        · intro t _
          exact (continuous_const.mul (continuous_exp_int_mul_I (s - t))).intervalIntegrable _ _
      · intro s _
        refine (continuous_sum_finset S fun t _ =>
          continuous_const.mul (continuous_exp_int_mul_I (s - t))).intervalIntegrable _ _
    have hre := congr_arg Complex.re hC
    have hPnorm : (fun θ : ℝ => ‖P θ‖ ^ 2) = fun θ => (P θ * starRingEnd ℂ (P θ)).re := by
      ext θ; exact (hnorm_sq_re (P θ)).symm
    rw [hPnorm]
    have hint_re : (∫ θ in (0 : ℝ)..(2 * Real.pi), (P θ * starRingEnd ℂ (P θ)).re) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * starRingEnd ℂ (P θ)).re := by
      have hcont : Continuous (fun θ => P θ * starRingEnd ℂ (P θ)) :=
        hPcont.mul (Complex.continuous_conj.comp hPcont)
      simpa [Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (2 * Real.pi)))
    rw [hint_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum] at hre
    exact hre
  have hint_F : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2 ≤ γ ^ 2 := by
    have hle : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), γ ^ 2 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hpi)
        ((hFcont.norm.pow 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun θ _ => ?_
      exact sq_le_sq' (by linarith [norm_nonneg (F θ), hFbd θ]) (hFbd θ)
    have hconst : ∫ θ in (0 : ℝ)..(2 * Real.pi), (γ ^ 2 : ℝ) = (2 * Real.pi) * γ ^ 2 := by
      simp [intervalIntegral.integral_const]
    have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
    calc
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2
        ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * γ ^ 2) := by
          rw [← hconst]; exact mul_le_mul_of_nonneg_left hle hpos
      _ = γ ^ 2 := by field_simp
  have h1 : IntervalIntegrable (fun θ => ‖F θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hFcont.norm.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => 2 * (F θ * starRingEnd ℂ (P θ)).re) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_re.comp
      (hFcont.mul (Complex.continuous_conj.comp hPcont)))).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ => ‖P θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hPcont.norm.pow 2).intervalIntegrable _ _
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ - P θ‖ ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2) -
        2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ * starRingEnd ℂ (P θ)).re) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ ^ 2) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  rw [hsplit] at hnonneg
  linarith

/-! ### 2. Entire Transcendental Power Series, Maximum Term, and Maximum Modulus -/

/-- The $n$-th Taylor coefficient $a_n = f^{(n)}(0) / n!$ of $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 * ((n ! : ℝ)⁻¹ : ℂ)

/-- The maximum term $\mu(r, f) = \sup_n |a_n| r^n$. -/
noncomputable def muTerm (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ n : ℕ, ‖iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * r ^ n‖

/-- The maximum modulus $M(r, f) = \sup_{|z| = r} |f(z)|$. -/
noncomputable def maxMod (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

lemma ratio_eq_muTerm_div_maxMod (f : ℂ → ℂ) (r : ℝ) :
    Erdos513.ratio r f = muTerm f r / maxMod f r := rfl

lemma term_norm_eq (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * r ^ n‖ = ‖taylorCoeff f n‖ * r ^ n := by
  unfold taylorCoeff
  rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast]

lemma hasSum_taylorCoeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n : ℕ => taylorCoeff f n * z ^ n) (f z) := by
  have h := Complex.hasSum_taylorSeries_of_entire hf 0 z
  convert h using 1
  ext n
  unfold taylorCoeff
  simp only [sub_zero, smul_eq_mul]
  push_cast
  ring

lemma infinitely_many_nonzero_taylorCoeff {f : ℂ → ℂ}
    (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f) (N : ℕ) :
    ∃ n ≥ N, taylorCoeff f n ≠ 0 := by
  by_contra h
  push Not at h
  let p : ℂ[X] := ∑ n ∈ Finset.range N, Polynomial.C (taylorCoeff f n) * Polynomial.X ^ n
  have hfeq : algebraMap ℂ[X] (ℂ → ℂ) p = f := by
    ext z
    rw [Polynomial.algebraMap_algebraPi]
    have hsum := (hasSum_taylorCoeff hf z).tsum_eq
    rw [← hsum, tsum_eq_sum (s := Finset.range N)]
    · simp only [p, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Algebra.algebraMap_self, RingHom.id_apply]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      simp [h n hn]
  have halg : IsAlgebraic ℂ[X] f := by
    refine ⟨Polynomial.X - Polynomial.C p, ?_, ?_⟩
    · intro hzero
      have h1 : (Polynomial.X - Polynomial.C p).coeff 1 = 0 := by rw [hzero]; simp
      simp [Polynomial.coeff_X] at h1
    · simp [Polynomial.aeval_X, Polynomial.aeval_C, hfeq]
  exact htrans halg

lemma summable_norm_taylorCoeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => ‖taylorCoeff f n‖ * r ^ n) := by
  let R : ℝ := 2 * r + 1
  have hR_pos : 0 < R := by positivity
  have hsumR : Summable (fun n : ℕ => taylorCoeff f n * ((R : ℂ) ^ n)) :=
    (hasSum_taylorCoeff hf (R : ℂ)).summable
  have htend : Tendsto (fun n : ℕ => ‖taylorCoeff f n * ((R : ℂ) ^ n)‖) atTop (nhds 0) := by
    simpa [norm_zero] using hsumR.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖taylorCoeff f k‖ * R ^ k
  have hC : ∀ n : ℕ, ‖taylorCoeff f n‖ * R ^ n ≤ C := by
    intro n
    by_cases hn : n < N
    · have hle : ‖taylorCoeff f n‖ * R ^ n ≤ ∑ k ∈ Finset.range N, ‖taylorCoeff f k‖ * R ^ k :=
        Finset.single_le_sum (f := fun k => ‖taylorCoeff f k‖ * R ^ k)
          (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hR_pos) _))
          (Finset.mem_range.mpr hn)
      linarith
    · push Not at hn
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at h1
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖taylorCoeff f k‖ * R ^ k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hR_pos) _)
      linarith
  have hgeom : Summable (fun n : ℕ => C * (r / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr (le_of_lt hR_pos))
      ((div_lt_one hR_pos).mpr (by dsimp [R]; linarith))).mul_left C
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (fun n => ?_) hgeom
  have hpow : r ^ n = R ^ n * (r / R) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hR_pos.ne')]
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (div_nonneg hr (le_of_lt hR_pos)) n)

lemma tendsto_zero_taylor_term {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => ‖taylorCoeff f n‖ * r ^ n) atTop (nhds 0) :=
  (summable_norm_taylorCoeff hf hr).tendsto_atTop_zero

lemma fourier_taylorCoeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (r psi : ℝ) (hr : 0 ≤ r)
    (n₀ : ℕ) (ζ : ℂ) (s : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ζ * Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
          f ((r : ℂ) * Complex.exp (((θ + psi : ℝ) : ℂ) * Complex.I))) *
          Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) =
      if 0 ≤ (n₀ : ℤ) + s then
        ζ * taylorCoeff f ((n₀ : ℤ) + s).toNat * ((r : ℂ) ^ ((n₀ : ℤ) + s).toNat) *
          Complex.exp ((((n₀ : ℤ) + s).toNat : ℂ) * (psi : ℂ) * Complex.I)
      else 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let G : ℕ → ℝ → ℂ := fun n θ =>
    ζ * taylorCoeff f n * ((r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (psi : ℂ) * Complex.I) *
      Complex.exp ((((n : ℤ) - (n₀ : ℤ) - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  have hGcont : ∀ n : ℕ, Continuous (G n) := fun n =>
    continuous_const.mul (continuous_exp_int_mul_I ((n : ℤ) - (n₀ : ℤ) - s))
  have hGsum : ∀ θ : ℝ, HasSum (fun n => G n θ)
      ((ζ * Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
        f ((r : ℂ) * Complex.exp (((θ + psi : ℝ) : ℂ) * Complex.I))) *
        Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I)) := by
    intro θ
    have h0 := hasSum_taylorCoeff hf ((r : ℂ) * Complex.exp (((θ + psi : ℝ) : ℂ) * Complex.I))
    have h1 := h0.mul_left (ζ * Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
      Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I))
    have htarget : ζ * Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
        f ((r : ℂ) * Complex.exp (((θ + psi : ℝ) : ℂ) * Complex.I)) =
        (ζ * Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
          f ((r : ℂ) * Complex.exp (((θ + psi : ℝ) : ℂ) * Complex.I))) *
          Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) := by ring
    rw [htarget] at h1
    convert h1 using 1
    ext n
    dsimp [G]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((n : ℂ) * (((θ + psi : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((n : ℂ) * (psi : ℂ) * Complex.I) *
          Complex.exp ((((n : ℤ) - (n₀ : ℤ) - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      ζ * taylorCoeff f n * (r : ℂ) ^ n * Complex.exp ((n : ℂ) * (psi : ℂ) * Complex.I) *
          Complex.exp ((((n : ℤ) - (n₀ : ℤ) - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
        = ζ * taylorCoeff f n * (r : ℂ) ^ n *
          (Complex.exp ((n : ℂ) * (psi : ℂ) * Complex.I) *
            Complex.exp ((((n : ℤ) - (n₀ : ℤ) - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = ζ * taylorCoeff f n * (r : ℂ) ^ n *
          (Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((n : ℂ) * (((θ + psi : ℝ) : ℂ) * Complex.I))) := by rw [hexp]
      _ = ζ * Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
          (taylorCoeff f n * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * (((θ + psi : ℝ) : ℂ) * Complex.I)))) := by
        ring
  let bound : ℕ → ℝ := fun n => ‖ζ‖ * (‖taylorCoeff f n‖ * r ^ n)
  have hbound_sum : Summable bound := (summable_norm_taylorCoeff hf hr).mul_left ‖ζ‖
  have hGbd : ∀ n : ℕ, ∀ θ : ℝ, ‖G n θ‖ ≤ bound n := by
    intro n θ
    dsimp [G, bound]
    have hnorm1 : ‖Complex.exp ((n : ℂ) * (psi : ℂ) * Complex.I)‖ = 1 := by
      have : (n : ℂ) * (psi : ℂ) * Complex.I = (((n : ℝ) * psi : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm2 : ‖Complex.exp ((((n : ℤ) - (n₀ : ℤ) - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : (((n : ℤ) - (n₀ : ℤ) - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          (((((n : ℤ) - (n₀ : ℤ) - s : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm1, hnorm2, mul_one, mul_one,
      Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hr, mul_assoc]
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
    (bound := fun n _ => bound n) (F := G)
    (f := fun θ => (ζ * Complex.exp (-(n₀ : ℂ) * (θ : ℂ) * Complex.I) *
      f ((r : ℂ) * Complex.exp (((θ + psi : ℝ) : ℂ) * Complex.I))) *
      Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I))
    (fun n => (hGcont n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun θ _ => hGbd n θ)
    (Filter.Eventually.of_forall fun _ _ => hbound_sum)
    (by simp [intervalIntegrable_const])
    (Filter.Eventually.of_forall fun θ _ => hGsum θ)
  have hscaled := hdom.mul_left ((1 / (2 * Real.pi) : ℝ) : ℂ)
  rw [← hscaled.tsum_eq]
  have hterm : ∀ n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), G n θ =
      if (n : ℤ) = (n₀ : ℤ) + s then
        ζ * taylorCoeff f n * ((r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (psi : ℂ) * Complex.I)
      else 0 := by
    intro n
    dsimp [G]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hns : (n : ℤ) = (n₀ : ℤ) + s
    · have h0 : (n : ℤ) - (n₀ : ℤ) - s = 0 := by omega
      simp only [h0, ↓reduceIte]
      simp only [hns, ↓reduceIte]
      push_cast
      have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      field_simp
    · have h0 : (n : ℤ) - (n₀ : ℤ) - s ≠ 0 := by omega
      simp [h0, hns]
  simp_rw [hterm]
  by_cases hpos : 0 ≤ (n₀ : ℤ) + s
  · simp only [hpos, ↓reduceIte]
    let k : ℕ := ((n₀ : ℤ) + s).toNat
    have hk : (k : ℤ) = (n₀ : ℤ) + s := Int.toNat_of_nonneg hpos
    rw [tsum_eq_single k]
    · simp only [hk, ↓reduceIte]; rfl
    · intro n hn
      have hne : (n : ℤ) ≠ (n₀ : ℤ) + s := by omega
      simp [hne]
  · simp only [hpos, ↓reduceIte]
    have hall : ∀ n : ℕ, (n : ℤ) ≠ (n₀ : ℤ) + s := fun n => by omega
    simp [hall]

lemma bddAbove_taylor_terms {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r) :
    BddAbove (Set.range (fun n : ℕ => ‖taylorCoeff f n‖ * r ^ n)) := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_taylor_term hf hr)) 1 zero_lt_one
  refine ⟨1 + ∑ k ∈ Finset.range N, ‖taylorCoeff f k‖ * r ^ k, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · have hle : ‖taylorCoeff f n‖ * r ^ n ≤ ∑ k ∈ Finset.range N, ‖taylorCoeff f k‖ * r ^ k :=
      Finset.single_le_sum (f := fun k => ‖taylorCoeff f k‖ * r ^ k)
        (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
        (Finset.mem_range.mpr hn)
    linarith
  · push Not at hn
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))] at h1
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖taylorCoeff f k‖ * r ^ k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
    linarith

lemma muTerm_eq_iSup {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    muTerm f r = ⨆ n : ℕ, ‖taylorCoeff f n‖ * r ^ n := by
  unfold muTerm
  refine iSup_congr fun n => term_norm_eq f hr n

lemma term_le_muTerm {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖taylorCoeff f n‖ * r ^ n ≤ muTerm f r := by
  rw [muTerm_eq_iSup hr]
  exact le_ciSup (bddAbove_taylor_terms hf hr) n

lemma exists_attaining_muTerm {f : ℂ → ℂ}
    (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ‖taylorCoeff f n‖ * r ^ n = muTerm f r ∧
      ∀ k : ℕ, ‖taylorCoeff f k‖ * r ^ k = muTerm f r → k ≤ n := by
  obtain ⟨n₀, _, hn₀⟩ := infinitely_many_nonzero_taylorCoeff htrans hf 0
  have hv_pos : 0 < ‖taylorCoeff f n₀‖ * r ^ n₀ :=
    mul_pos (norm_pos_iff.mpr hn₀) (pow_pos hr n₀)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_taylor_term hf (le_of_lt hr)))
    (‖taylorCoeff f n₀‖ * r ^ n₀) hv_pos
  have hlt : ∀ k ≥ N, ‖taylorCoeff f k‖ * r ^ k < ‖taylorCoeff f n₀‖ * r ^ n₀ := by
    intro k hk
    have h := hN k hk
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hr) _))] at h
  have hn₀_lt : n₀ < N := by
    by_contra h
    push Not at h
    exact lt_irrefl _ (hlt n₀ h)
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le n₀) hn₀_lt
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN_pos⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image (Finset.range N) (fun k => ‖taylorCoeff f k‖ * r ^ k) hne
  have hm_ge_all : ∀ k : ℕ, ‖taylorCoeff f k‖ * r ^ k ≤ ‖taylorCoeff f m‖ * r ^ m := by
    intro k
    by_cases hk : k < N
    · exact hm_max k (Finset.mem_range.mpr hk)
    · push Not at hk
      exact (le_of_lt (hlt k hk)).trans (hm_max n₀ (Finset.mem_range.mpr hn₀_lt))
  have hmu_eq : muTerm f r = ‖taylorCoeff f m‖ * r ^ m := by
    apply le_antisymm
    · rw [muTerm_eq_iSup (le_of_lt hr)]
      exact ciSup_le hm_ge_all
    · exact term_le_muTerm hf (le_of_lt hr) m
  let S : Finset ℕ := (Finset.range N).filter (fun k => ‖taylorCoeff f k‖ * r ^ k = muTerm f r)
  have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hmu_eq.symm⟩⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
  intro k hk
  have hk_lt : k < N := by
    by_contra h
    push Not at h
    have h1 := hlt k h
    have h2 : ‖taylorCoeff f n₀‖ * r ^ n₀ ≤ muTerm f r := term_le_muTerm hf (le_of_lt hr) n₀
    linarith
  exact Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk⟩)

lemma muTerm_pos {f : ℂ → ℂ} (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) : 0 < muTerm f r := by
  obtain ⟨n₀, _, hn₀⟩ := infinitely_many_nonzero_taylorCoeff htrans hf 0
  exact (mul_pos (norm_pos_iff.mpr hn₀) (pow_pos hr n₀)).trans_le
    (term_le_muTerm hf (le_of_lt hr) n₀)

lemma bddAbove_sphere_norm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (r : ℝ) :
    BddAbove (Set.range (fun z : {z : ℂ // ‖z‖ = r} => ‖f z‖)) := by
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
  have himg : IsCompact ((fun z : ℂ => ‖f z‖) '' Metric.sphere (0 : ℂ) r) :=
    hcomp.image hf.continuous.norm
  obtain ⟨B, hB⟩ := himg.bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  exact hB ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz, rfl⟩

lemma norm_le_maxMod {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) :
    ‖f z‖ ≤ maxMod f r := by
  unfold maxMod
  exact le_ciSup (bddAbove_sphere_norm hf r) ⟨z, hz⟩

lemma muTerm_le_maxMod {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    muTerm f r ≤ maxMod f r := by
  rw [muTerm_eq_iSup (le_of_lt hr)]
  refine ciSup_le fun n => ?_
  have hfour := fourier_taylorCoeff hf r 0 (le_of_lt hr) 0 1 (n : ℤ)
  simp only [Nat.cast_zero, zero_add, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, neg_zero,
    zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero, mul_one] at hfour
  have hnorm_lhs : ‖taylorCoeff f n‖ * r ^ n =
      ‖taylorCoeff f n * (r : ℂ) ^ n‖ := by
    rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
  rw [hnorm_lhs, ← hfour, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_norm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (le_of_lt hpi)
  have hcont : Continuous (fun θ : ℝ =>
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := by
    refine (hf.continuous.comp (continuous_const.mul ?_)).mul ?_
    · exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    · simpa [Int.cast_neg] using continuous_exp_int_mul_I (-(n : ℤ))
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), maxMod f r := by
    refine intervalIntegral.integral_mono_on (le_of_lt hpi)
      (hcont.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun θ _ => ?_
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
    refine norm_le_maxMod hf ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hconst : ∫ θ in (0 : ℝ)..(2 * Real.pi), maxMod f r = (2 * Real.pi) * maxMod f r := by
    simp [intervalIntegral.integral_const]
  have hstep := hint_norm.trans (hint_le.trans_eq hconst)
  calc
    1 / (2 * Real.pi) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖
      ≤ 1 / (2 * Real.pi) * ((2 * Real.pi) * maxMod f r) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = maxMod f r := by field_simp

lemma ratio_le_one {f : ℂ → ℂ} (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) : Erdos513.ratio r f ≤ 1 := by
  rw [ratio_eq_muTerm_div_maxMod]
  have hmu := muTerm_pos htrans hf hr
  have hle := muTerm_le_maxMod hf hr
  exact (div_le_one (hmu.trans_le hle)).mpr hle

/-! ### 3. Central Index and Inductive Jump Radii -/

/-- Predicate saying `n` is the central index $\nu(r, f) = \max \{k : |a_k| r^k = \mu(r, f)\}$. -/
def IsCentralIndex (f : ℂ → ℂ) (r : ℝ) (n : ℕ) : Prop :=
  ‖taylorCoeff f n‖ * r ^ n = muTerm f r ∧
    ∀ k : ℕ, ‖taylorCoeff f k‖ * r ^ k = muTerm f r → k ≤ n

lemma exists_next_jump {f : ℂ → ℂ} (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : IsCentralIndex f r n) :
    ∃ (r' : ℝ) (n' : ℕ), r < r' ∧ n < n' ∧
      ‖taylorCoeff f n‖ * r' ^ n = muTerm f r' ∧
      IsCentralIndex f r' n' := by
  have han_pos : 0 < ‖taylorCoeff f n‖ := by
    have hmu := muTerm_pos htrans hf hr
    have hmul : 0 < ‖taylorCoeff f n‖ * r ^ n := hn.1.symm ▸ hmu
    exact pos_of_mul_pos_left hmul (pow_nonneg (le_of_lt hr) n)
  have hgt_lt : ∀ j > n, ‖taylorCoeff f j‖ * r ^ j < ‖taylorCoeff f n‖ * r ^ n := by
    intro j hj
    have hle : ‖taylorCoeff f j‖ * r ^ j ≤ ‖taylorCoeff f n‖ * r ^ n :=
      (term_le_muTerm hf (le_of_lt hr) j).trans_eq hn.1.symm
    refine lt_of_le_of_ne hle fun heq => ?_
    have := hn.2 j (heq.trans hn.1)
    omega
  let ρ : ℕ → ℝ := fun j =>
    (‖taylorCoeff f n‖ / ‖taylorCoeff f j‖) ^ ((1 : ℝ) / ((j - n : ℕ) : ℝ))
  have hpow_split : ∀ {j : ℕ}, n < j → ∀ x : ℝ, x ^ j = x ^ n * x ^ (j - n) := by
    intro j hj x
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj)]
  have hρ_pow : ∀ j > n, taylorCoeff f j ≠ 0 →
      ‖taylorCoeff f j‖ * (ρ j) ^ (j - n) = ‖taylorCoeff f n‖ := by
    intro j hj haj
    have haj_pos : 0 < ‖taylorCoeff f j‖ := norm_pos_iff.mpr haj
    have hdiff_pos : 0 < j - n := Nat.sub_pos_of_lt hj
    have hdiff_ne : ((j - n : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : (ρ j) ^ (j - n) = ‖taylorCoeff f n‖ / ‖taylorCoeff f j‖ := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (le_of_lt han_pos) (le_of_lt haj_pos))]
      rw [one_div_mul_cancel hdiff_ne, Real.rpow_one]
    rw [hpow]
    field_simp
  have hρ_eq : ∀ j > n, taylorCoeff f j ≠ 0 →
      ‖taylorCoeff f j‖ * (ρ j) ^ j = ‖taylorCoeff f n‖ * (ρ j) ^ n := by
    intro j hj haj
    rw [hpow_split hj (ρ j), mul_comm ((ρ j) ^ n), ← mul_assoc, hρ_pow j hj haj]
  have hρ_gt : ∀ j > n, taylorCoeff f j ≠ 0 → r < ρ j := by
    intro j hj haj
    have haj_pos : 0 < ‖taylorCoeff f j‖ := norm_pos_iff.mpr haj
    have hρ_pos : 0 < ρ j := Real.rpow_pos_of_pos (div_pos han_pos haj_pos) _
    by_contra hle
    push Not at hle
    have hpow_le : (ρ j) ^ (j - n) ≤ r ^ (j - n) := pow_le_pow_left₀ (le_of_lt hρ_pos) hle _
    have hlt := hgt_lt j hj
    rw [hpow_split hj r] at hlt
    have hcancel_r : ‖taylorCoeff f j‖ * r ^ (j - n) < ‖taylorCoeff f n‖ := by
      refine lt_of_mul_lt_mul_right ?_ (pow_nonneg (le_of_lt hr) n)
      linarith
    have hcancel_ρ := hρ_pow j hj haj
    have hmono : ‖taylorCoeff f j‖ * (ρ j) ^ (j - n) ≤ ‖taylorCoeff f j‖ * r ^ (j - n) :=
      mul_le_mul_of_nonneg_left hpow_le (le_of_lt haj_pos)
    linarith
  obtain ⟨j₁, hj₁_ge, hj₁_ne⟩ := infinitely_many_nonzero_taylorCoeff htrans hf (n + 1)
  have hj₁_gt : j₁ > n := by omega
  let R₁ : ℝ := ρ j₁
  have hR₁_gt : r < R₁ := hρ_gt j₁ hj₁_gt hj₁_ne
  have hR₁_pos : 0 < R₁ := hr.trans hR₁_gt
  have hterm_pos : 0 < ‖taylorCoeff f n‖ * R₁ ^ n := mul_pos han_pos (pow_pos hR₁_pos n)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_taylor_term hf (le_of_lt hR₁_pos)))
    (‖taylorCoeff f n‖ * R₁ ^ n) hterm_pos
  have hbig : ∀ j ≥ J, j > n → taylorCoeff f j ≠ 0 → R₁ < ρ j := by
    intro j hjJ hjn haj
    have hlt : ‖taylorCoeff f j‖ * R₁ ^ j < ‖taylorCoeff f n‖ * R₁ ^ n := by
      have h := hJ j hjJ
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hR₁_pos) _))] at h
    have haj_pos : 0 < ‖taylorCoeff f j‖ := norm_pos_iff.mpr haj
    have hρ_pos : 0 < ρ j := Real.rpow_pos_of_pos (div_pos han_pos haj_pos) _
    by_contra hle
    push Not at hle
    have hpow_le : (ρ j) ^ (j - n) ≤ R₁ ^ (j - n) := pow_le_pow_left₀ (le_of_lt hρ_pos) hle _
    rw [hpow_split hjn R₁] at hlt
    have hcancel_R : ‖taylorCoeff f j‖ * R₁ ^ (j - n) < ‖taylorCoeff f n‖ := by
      refine lt_of_mul_lt_mul_right ?_ (pow_nonneg (le_of_lt hR₁_pos) n)
      linarith
    have hcancel_ρ := hρ_pow j hjn haj
    have hmono : ‖taylorCoeff f j‖ * (ρ j) ^ (j - n) ≤ ‖taylorCoeff f j‖ * R₁ ^ (j - n) :=
      mul_le_mul_of_nonneg_left hpow_le (le_of_lt haj_pos)
    linarith
  let M_fin : ℕ := max J (j₁ + 1)
  classical
  let Cands : Finset ℕ := (Finset.range M_fin).filter (fun j => n < j ∧ taylorCoeff f j ≠ 0)
  have hCne : Cands.Nonempty := ⟨j₁, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j₁) (le_max_right _ _)),
     hj₁_gt, hj₁_ne⟩⟩
  obtain ⟨jstar, hjstar_mem, hjstar_min⟩ := Finset.exists_min_image Cands ρ hCne
  have hjstar_gt : n < jstar := (Finset.mem_filter.mp hjstar_mem).2.1
  have hjstar_ne : taylorCoeff f jstar ≠ 0 := (Finset.mem_filter.mp hjstar_mem).2.2
  let r' : ℝ := ρ jstar
  have hr'_gt : r < r' := hρ_gt jstar hjstar_gt hjstar_ne
  have hr'_pos : 0 < r' := hr.trans hr'_gt
  have hr'_le_R₁ : r' ≤ R₁ := hjstar_min j₁ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j₁) (le_max_right _ _)),
     hj₁_gt, hj₁_ne⟩)
  have hr'_le_all : ∀ j > n, taylorCoeff f j ≠ 0 → r' ≤ ρ j := by
    intro j hjn haj
    by_cases hjM : j < M_fin
    · exact hjstar_min j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjM, hjn, haj⟩)
    · push Not at hjM
      exact hr'_le_R₁.trans (le_of_lt (hbig j ((le_max_left J (j₁ + 1)).trans hjM) hjn haj))
  have hall_le : ∀ k : ℕ, ‖taylorCoeff f k‖ * r' ^ k ≤ ‖taylorCoeff f n‖ * r' ^ n := by
    intro k
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · have h1 : ‖taylorCoeff f k‖ * r ^ k ≤ ‖taylorCoeff f n‖ * r ^ n :=
        (term_le_muTerm hf (le_of_lt hr) k).trans_eq hn.1.symm
      have hratio_gt : (1 : ℝ) < r' / r := (one_lt_div hr).mpr hr'_gt
      have hpow_le : (r' / r) ^ k ≤ (r' / r) ^ n :=
        pow_le_pow_right₀ (le_of_lt hratio_gt) (le_of_lt hkn)
      have hre : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hr.ne')]
      rw [hre k, hre n, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul h1 hpow_le (pow_nonneg (div_nonneg (le_of_lt hr'_pos) (le_of_lt hr)) k)
        (mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hr) n))
    · exact le_rfl
    · by_cases hak : taylorCoeff f k = 0
      · simp only [hak, norm_zero, zero_mul]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hr'_pos) n)
      · have hle := hr'_le_all k hnk hak
        have hak_pos : 0 < ‖taylorCoeff f k‖ := norm_pos_iff.mpr hak
        have hcancel_ρ := hρ_pow k hnk hak
        have hpow_le : r' ^ (k - n) ≤ (ρ k) ^ (k - n) :=
          pow_le_pow_left₀ (le_of_lt hr'_pos) hle _
        have hstep : ‖taylorCoeff f k‖ * r' ^ (k - n) ≤ ‖taylorCoeff f n‖ := by
          calc
            ‖taylorCoeff f k‖ * r' ^ (k - n) ≤ ‖taylorCoeff f k‖ * (ρ k) ^ (k - n) :=
              mul_le_mul_of_nonneg_left hpow_le (le_of_lt hak_pos)
            _ = ‖taylorCoeff f n‖ := hcancel_ρ
        rw [hpow_split hnk r']
        calc
          ‖taylorCoeff f k‖ * (r' ^ n * r' ^ (k - n))
            = (‖taylorCoeff f k‖ * r' ^ (k - n)) * r' ^ n := by ring
          _ ≤ ‖taylorCoeff f n‖ * r' ^ n :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg (le_of_lt hr'_pos) n)
  have hmu_eq : ‖taylorCoeff f n‖ * r' ^ n = muTerm f r' := by
    apply le_antisymm
    · exact term_le_muTerm hf (le_of_lt hr'_pos) n
    · rw [muTerm_eq_iSup (le_of_lt hr'_pos)]
      exact ciSup_le hall_le
  obtain ⟨n', hn'_att, hn'_max⟩ := exists_attaining_muTerm htrans hf hr'_pos
  have hjstar_att : ‖taylorCoeff f jstar‖ * r' ^ jstar = muTerm f r' := by
    rw [← hmu_eq]
    exact hρ_eq jstar hjstar_gt hjstar_ne
  have hn'_gt : n < n' := lt_of_lt_of_le hjstar_gt (hn'_max jstar hjstar_att)
  exact ⟨r', n', hr'_gt, hn'_gt, hmu_eq, hn'_att, hn'_max⟩

/-! ### 4. JumpData Structure and Exact Step-Transition Identities (Lemmas 1–2) -/

/-- Complete jump-radius Fourier data extracted from a transcendental entire function
violating `liminf (ratio · f) atTop ≤ 31/50`. -/
structure JumpData (γ : ℝ) where
  /-- Step sizes $m_k = n_{k+1} - n_k \ge 1$. -/
  m : ℕ → ℕ
  /-- Every step is strictly positive. -/
  m_pos : ∀ k : ℕ, 0 < m k
  /-- Normalized Fourier coefficient sequences $c_k : \mathbb{Z} \to \mathbb{C}$. -/
  c : ℕ → ℤ → ℂ
  /-- Normalization $c_k(0) = 1$. -/
  c_zero : ∀ k : ℕ, c k 0 = 1
  /-- Normalization $c_k(m_k) = 1$. -/
  c_step : ∀ k : ℕ, c k (m k : ℤ) = 1
  /-- $L^1$–$L^\infty$ duality for every $c_k$. -/
  c_dual : ∀ k : ℕ, HasDualBound γ (c k)
  /-- Parseval inequality on the residue-class projection $b_k(j) = c_k(j m_k)$. -/
  b_parseval : ∀ k : ℕ, ‖c k (-(m k : ℤ))‖ ^ 2 + ‖c k (2 * (m k : ℤ))‖ ^ 2 ≤ γ ^ 2 - 2
  /-- Exact master transition identity between consecutive jump radii. -/
  master_transition : ∀ k : ℕ, ∃ τ : ℂ, τ ≠ 0 ∧
    ∀ t : ℤ, c (k + 1) t = c k ((m k : ℤ) + t) * τ ^ t

namespace JumpData

variable {γ : ℝ} (D : JumpData γ)

/-- Residue-class coefficients $b_k(j) := c_k(j m_k)$. -/
def b (k : ℕ) (j : ℤ) : ℂ := D.c k (j * (D.m k : ℤ))

lemma b_zero (k : ℕ) : D.b k 0 = 1 := by
  simp [b, D.c_zero]

lemma b_one (k : ℕ) : D.b k 1 = 1 := by
  simp [b, D.c_step]

lemma b_dual (k : ℕ) : HasDualBound γ (D.b k) :=
  (D.c_dual k).scale (D.m_pos k)

lemma b_parseval' (k : ℕ) : ‖D.b k (-1)‖ ^ 2 + ‖D.b k 2‖ ^ 2 ≤ γ ^ 2 - 2 := by
  simpa [b] using D.b_parseval k

/-- General-step product identity at the right endpoint:
$b_k(2) = c_{k+1}(-m_k) \cdot c_{k+1}(m_k)$. -/
lemma b_two_eq_prod (k : ℕ) :
    D.b k 2 = D.c (k + 1) (-(D.m k : ℤ)) * D.c (k + 1) (D.m k : ℤ) := by
  obtain ⟨τ, hτ, htrans⟩ := D.master_transition k
  have hneg := htrans (-(D.m k : ℤ))
  have hpos := htrans (D.m k : ℤ)
  have h0 : (D.m k : ℤ) + -(D.m k : ℤ) = 0 := by ring
  have h2 : (D.m k : ℤ) + (D.m k : ℤ) = 2 * (D.m k : ℤ) := by ring
  rw [h0, D.c_zero k, one_mul] at hneg
  rw [h2] at hpos
  rw [hneg, hpos]
  dsimp [b]
  have hinv : τ ^ (-(D.m k : ℤ)) * τ ^ (D.m k : ℤ) = 1 := by
    rw [← zpow_add₀ hτ, neg_add_cancel, zpow_zero]
  calc
    D.c k (2 * (D.m k : ℤ)) = D.c k (2 * (D.m k : ℤ)) * 1 := (mul_one _).symm
    _ = D.c k (2 * (D.m k : ℤ)) * (τ ^ (-(D.m k : ℤ)) * τ ^ (D.m k : ℤ)) := by rw [hinv]
    _ = τ ^ (-(D.m k : ℤ)) * (D.c k (2 * (D.m k : ℤ)) * τ ^ (D.m k : ℤ)) := by ring

/-- General-step product identity at the left endpoint:
$b_{k+1}(-1) = c_k(m_k - m_{k+1}) \cdot c_k(m_k + m_{k+1})$. -/
lemma b_neg_one_succ_eq_prod (k : ℕ) :
    D.b (k + 1) (-1) =
      D.c k ((D.m k : ℤ) - (D.m (k + 1) : ℤ)) * D.c k ((D.m k : ℤ) + (D.m (k + 1) : ℤ)) := by
  obtain ⟨τ, hτ, htrans⟩ := D.master_transition k
  have hneg := htrans (-(D.m (k + 1) : ℤ))
  have hpos := htrans (D.m (k + 1) : ℤ)
  rw [D.c_step (k + 1)] at hpos
  have hsub : (D.m k : ℤ) + -(D.m (k + 1) : ℤ) = (D.m k : ℤ) - (D.m (k + 1) : ℤ) := by ring
  rw [hsub] at hneg
  dsimp [b]
  rw [neg_one_mul]
  have hinv : τ ^ (-(D.m (k + 1) : ℤ)) * τ ^ (D.m (k + 1) : ℤ) = 1 := by
    rw [← zpow_add₀ hτ, neg_add_cancel, zpow_zero]
  calc
    D.c (k + 1) (-(D.m (k + 1) : ℤ))
      = D.c (k + 1) (-(D.m (k + 1) : ℤ)) * 1 := (mul_one _).symm
    _ = (D.c k ((D.m k : ℤ) - (D.m (k + 1) : ℤ)) * τ ^ (-(D.m (k + 1) : ℤ))) *
        (D.c k ((D.m k : ℤ) + (D.m (k + 1) : ℤ)) * τ ^ (D.m (k + 1) : ℤ)) := by
      rw [← hneg, ← hpos]
    _ = D.c k ((D.m k : ℤ) - (D.m (k + 1) : ℤ)) * D.c k ((D.m k : ℤ) + (D.m (k + 1) : ℤ)) *
        (τ ^ (-(D.m (k + 1) : ℤ)) * τ ^ (D.m (k + 1) : ℤ)) := by ring
    _ = D.c k ((D.m k : ℤ) - (D.m (k + 1) : ℤ)) * D.c k ((D.m k : ℤ) + (D.m (k + 1) : ℤ)) := by
      rw [hinv, mul_one]

/-- Exact equal-step transition identities (Lemma 2b):
when $m_k = m_{k+1}$, letting $z := b_k(2)$ gives
$b_{k+1}(-1) = z$, $b_k(3) = z^2 b_{k+1}(2)$, and $b_{k+1}(-2) = z^2 b_k(-1)$. -/
lemma equal_step_identities {k : ℕ} (hm : D.m k = D.m (k + 1)) :
    D.b (k + 1) (-1) = D.b k 2 ∧
    D.b k 3 = (D.b k 2) ^ 2 * D.b (k + 1) 2 ∧
    D.b (k + 1) (-2) = (D.b k 2) ^ 2 * D.b k (-1) := by
  obtain ⟨τ, hτ, htrans⟩ := D.master_transition k
  let m : ℤ := (D.m k : ℤ)
  have hmZ : (D.m (k + 1) : ℤ) = m := by dsimp [m]; exact_mod_cast hm.symm
  have h1 := htrans m
  have h1' : (1 : ℂ) = D.b k 2 * τ ^ m := by
    have hstep : D.c (k + 1) m = 1 := by rw [← hmZ]; exact D.c_step (k + 1)
    have hadd : (D.m k : ℤ) + m = 2 * (D.m k : ℤ) := by dsimp [m]; ring
    rw [hstep, hadd] at h1
    simpa [b] using h1
  have hz_ne : D.b k 2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1'; exact one_ne_zero h1'
  have hτm : τ ^ m = (D.b k 2)⁻¹ := by
    have := congr_arg (fun x => (D.b k 2)⁻¹ * x) h1'
    simp only [mul_one, ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul] at this
    exact this.symm
  have hτ_neg_m : τ ^ (-m) = D.b k 2 := by
    rw [zpow_neg, hτm, inv_inv]
  have hb_neg1 : D.b (k + 1) (-1) = D.b k 2 := by
    have h := htrans (-m)
    have h0 : (D.m k : ℤ) + (-m) = 0 := by dsimp [m]; ring
    rw [h0, D.c_zero k, one_mul, hτ_neg_m] at h
    simpa [b, hmZ] using h
  have hb_3 : D.b k 3 = (D.b k 2) ^ 2 * D.b (k + 1) 2 := by
    have h := htrans (2 * m)
    have hadd : (D.m k : ℤ) + 2 * m = 3 * (D.m k : ℤ) := by dsimp [m]; ring
    have hpow : τ ^ (2 * m) = ((D.b k 2) ^ 2)⁻¹ := by
      have : (2 : ℤ) * m = m * (2 : ℤ) := mul_comm 2 m
      rw [this, zpow_mul, hτm, zpow_two, ← mul_inv, ← sq]
    rw [hadd, hpow] at h
    have hb2 : D.c (k + 1) (2 * m) = D.b (k + 1) 2 := by simp [b, hmZ]
    have hb3 : D.c k (3 * (D.m k : ℤ)) = D.b k 3 := rfl
    rw [hb2, hb3] at h
    calc
      D.b k 3 = (D.b k 2) ^ 2 * (D.b k 3 * ((D.b k 2) ^ 2)⁻¹) := by
        rw [mul_comm (D.b k 3), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hz_ne), one_mul]
      _ = (D.b k 2) ^ 2 * D.b (k + 1) 2 := by rw [← h]
  have hb_neg2 : D.b (k + 1) (-2) = (D.b k 2) ^ 2 * D.b k (-1) := by
    have h := htrans (-(2 * m))
    have hadd : (D.m k : ℤ) + -(2 * m) = -1 * (D.m k : ℤ) := by dsimp [m]; ring
    have hpow : τ ^ (-(2 * m)) = (D.b k 2) ^ 2 := by
      have : -(2 * m) = (-m) * (2 : ℤ) := by ring
      rw [this, zpow_mul, hτ_neg_m, zpow_two, ← sq]
    rw [hadd, hpow] at h
    have hbm2 : D.c (k + 1) (-(2 * m)) = D.b (k + 1) (-2) := by
      dsimp [b]; rw [hmZ]; ring_nf
    rw [hbm2] at h
    dsimp [b] at h ⊢
    rw [h, mul_comm]
  exact ⟨hb_neg1, hb_3, hb_neg2⟩

end JumpData

/-- Main construction of `JumpData gamma0` from `beta0 < liminf (ratio · f) atTop`
for any transcendental entire function `f`. -/
theorem exists_jumpData_of_lt_liminf {f : ℂ → ℂ}
    (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    (hlim : Erdos513.beta0 < liminf (fun r : ℝ => Erdos513.ratio r f) atTop) :
    Nonempty (JumpData Erdos513.gamma0) := by
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) (fun r : ℝ => Erdos513.ratio r f) := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [ratio_eq_muTerm_div_maxMod]
    have hmu := muTerm_pos htrans hf hr
    have hM := hmu.trans_le (muTerm_le_maxMod hf hr)
    exact div_nonneg (le_of_lt hmu) (le_of_lt hM)
  have hev := Filter.eventually_lt_of_lt_liminf hlim hbdd
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev
  let R₀ : ℝ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le : ∀ r ≥ R₀, maxMod f r ≤ Erdos513.gamma0 * muTerm f r := by
    intro r hr
    have hr_pos : 0 < r := hR₀_pos.trans_le hr
    have hrat : Erdos513.beta0 < Erdos513.ratio r f := hR₁ r ((le_max_left R₁ 1).trans hr)
    rw [ratio_eq_muTerm_div_maxMod] at hrat
    have hmu_pos : 0 < muTerm f r := muTerm_pos htrans hf hr_pos
    have hM_pos : 0 < maxMod f r := hmu_pos.trans_le (muTerm_le_maxMod hf hr_pos)
    have h1 : Erdos513.beta0 * maxMod f r < muTerm f r := (lt_div_iff₀ hM_pos).mp hrat
    unfold Erdos513.beta0 at h1
    unfold Erdos513.gamma0
    linarith
  obtain ⟨nInit, hnInit_att, hnInit_max⟩ := exists_attaining_muTerm htrans hf hR₀_pos
  let State := {p : ℝ × ℕ // R₀ ≤ p.1 ∧ IsCentralIndex f p.1 p.2}
  let nextState : State → State := fun s =>
    let h := exists_next_jump htrans hf (hR₀_pos.trans_le s.2.1) s.2.2
    ⟨(h.choose, h.choose_spec.choose),
      s.2.1.trans (le_of_lt h.choose_spec.choose_spec.1),
      h.choose_spec.choose_spec.2.2.2⟩
  let seq : ℕ → State := fun k => Nat.rec ⟨(R₀, nInit), le_rfl, hnInit_att, hnInit_max⟩
    (fun _ s => nextState s) k
  have hstep_props : ∀ k : ℕ,
      (seq k).1.1 < (seq (k + 1)).1.1 ∧
      (seq k).1.2 < (seq (k + 1)).1.2 ∧
      ‖taylorCoeff f (seq k).1.2‖ * (seq (k + 1)).1.1 ^ (seq k).1.2 =
        muTerm f (seq (k + 1)).1.1 := by
    intro k
    have hspec :=
      (exists_next_jump htrans hf (hR₀_pos.trans_le (seq k).2.1) (seq k).2.2).choose_spec.choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  let nSeq : ℕ → ℕ := fun k => (seq k).1.2
  let rSeq : ℕ → ℝ := fun k => (seq (k + 1)).1.1
  let mSeq : ℕ → ℕ := fun k => nSeq (k + 1) - nSeq k
  have hm_pos : ∀ k : ℕ, 0 < mSeq k := fun k => Nat.sub_pos_of_lt (hstep_props k).2.1
  have hr_ge : ∀ k : ℕ, R₀ ≤ rSeq k := fun k => (seq (k + 1)).2.1
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k => hR₀_pos.trans_le (hr_ge k)
  have hatt_left : ∀ k : ℕ, ‖taylorCoeff f (nSeq k)‖ * (rSeq k) ^ (nSeq k) = muTerm f (rSeq k) :=
    fun k => (hstep_props k).2.2
  have hatt_right : ∀ k : ℕ,
      ‖taylorCoeff f (nSeq (k + 1))‖ * (rSeq k) ^ (nSeq (k + 1)) = muTerm f (rSeq k) :=
    fun k => (seq (k + 1)).2.2.1
  let uTerm : ℕ → ℕ → ℂ := fun k j =>
    taylorCoeff f j * ((rSeq k : ℂ) ^ j) / ((muTerm f (rSeq k) : ℝ) : ℂ)
  have hu_norm_left : ∀ k : ℕ, ‖uTerm k (nSeq k)‖ = 1 := by
    intro k
    have hmu_pos := muTerm_pos htrans hf (hr_pos k)
    dsimp [uTerm]
    rw [norm_div, norm_mul, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (hr_pos k)), Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hmu_pos), hatt_left k, div_self hmu_pos.ne']
  have hu_norm_right : ∀ k : ℕ, ‖uTerm k (nSeq (k + 1))‖ = 1 := by
    intro k
    have hmu_pos := muTerm_pos htrans hf (hr_pos k)
    dsimp [uTerm]
    rw [norm_div, norm_mul, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (hr_pos k)), Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hmu_pos), hatt_right k, div_self hmu_pos.ne']
  let psiSeq : ℕ → ℝ := fun k =>
    Complex.arg (uTerm k (nSeq k) / uTerm k (nSeq (k + 1))) / (mSeq k : ℝ)
  have hexp_psi : ∀ k : ℕ,
      Complex.exp ((mSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I) =
        uTerm k (nSeq k) / uTerm k (nSeq (k + 1)) := by
    intro k
    have hm_ne : (mSeq k : ℝ) ≠ 0 := by exact_mod_cast (hm_pos k).ne'
    have harg : (mSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I =
        (Complex.arg (uTerm k (nSeq k) / uTerm k (nSeq (k + 1))) : ℂ) * Complex.I := by
      dsimp [psiSeq]
      push_cast
      have hm_neC : (mSeq k : ℂ) ≠ 0 := by exact_mod_cast hm_ne
      field_simp
    rw [harg]
    have hnorm : ‖uTerm k (nSeq k) / uTerm k (nSeq (k + 1))‖ = 1 := by
      rw [norm_div, hu_norm_left k, hu_norm_right k, div_one]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (uTerm k (nSeq k) / uTerm k (nSeq (k + 1)))
    rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  let ζSeq : ℕ → ℂ := fun k =>
    (uTerm k (nSeq k) * Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I))⁻¹
  have hζ_norm : ∀ k : ℕ, ‖ζSeq k‖ = 1 := by
    intro k
    dsimp [ζSeq]
    rw [norm_inv, norm_mul, hu_norm_left k, one_mul]
    have hexp1 : ‖Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I)‖ = 1 := by
      have : (nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I =
          (((nSeq k : ℝ) * psiSeq k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, inv_one]
  let cSeq : ℕ → ℤ → ℂ := fun k s =>
    if 0 ≤ (nSeq k : ℤ) + s then
      ζSeq k * uTerm k ((nSeq k : ℤ) + s).toNat *
        Complex.exp ((((nSeq k : ℤ) + s).toNat : ℂ) * (psiSeq k : ℂ) * Complex.I)
    else 0
  let FSeq : ℕ → ℝ → ℂ := fun k θ =>
    (ζSeq k / ((muTerm f (rSeq k) : ℝ) : ℂ)) *
      Complex.exp (-(nSeq k : ℂ) * (θ : ℂ) * Complex.I) *
      f ((rSeq k : ℂ) * Complex.exp (((θ + psiSeq k : ℝ) : ℂ) * Complex.I))
  have hFcont : ∀ k : ℕ, Continuous (FSeq k) := fun k => by
    dsimp [FSeq]
    refine (continuous_const.mul ?_).mul (hf.continuous.comp (continuous_const.mul ?_))
    · simpa [Int.cast_neg] using continuous_exp_int_mul_I (-(nSeq k : ℤ))
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul continuous_const)
  have hFbd : ∀ k : ℕ, ∀ θ : ℝ, ‖FSeq k θ‖ ≤ Erdos513.gamma0 := by
    intro k θ
    dsimp [FSeq]
    have hmu_pos := muTerm_pos htrans hf (hr_pos k)
    have hnorm1 : ‖Complex.exp (-(nSeq k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(nSeq k : ℂ) * (θ : ℂ) * Complex.I =
          (((-(nSeq k : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_div, hζ_norm k, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hmu_pos), hnorm1, mul_one]
    have hf_le : ‖f ((rSeq k : ℂ) * Complex.exp (((θ + psiSeq k : ℝ) : ℂ) * Complex.I))‖ ≤
        maxMod f (rSeq k) := by
      refine norm_le_maxMod hf ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hr_pos k)),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hM := hM_le (rSeq k) (hr_ge k)
    have h1 := hf_le.trans hM
    calc
      1 / muTerm f (rSeq k) *
          ‖f ((rSeq k : ℂ) * Complex.exp (((θ + psiSeq k : ℝ) : ℂ) * Complex.I))‖
        ≤ 1 / muTerm f (rSeq k) * (Erdos513.gamma0 * muTerm f (rSeq k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Erdos513.gamma0 := by field_simp
  have hc_four : ∀ k : ℕ, ∀ s : ℤ,
      cSeq k s = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          FSeq k θ * Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) := by
    intro k s
    have hfour := fourier_taylorCoeff hf (rSeq k) (psiSeq k) (le_of_lt (hr_pos k))
      (nSeq k) (ζSeq k / ((muTerm f (rSeq k) : ℝ) : ℂ)) s
    rw [hfour]
    dsimp [cSeq, uTerm]
    split_ifs <;> ring
  have hc_zero : ∀ k : ℕ, cSeq k 0 = 1 := by
    intro k
    dsimp [cSeq, ζSeq]
    simp only [add_zero, Int.toNat_natCast]
    have hne : uTerm k (nSeq k) * Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (norm_ne_zero_iff.mp (by rw [hu_norm_left k]; exact one_ne_zero))
        (Complex.exp_ne_zero _)
    calc
      (uTerm k (nSeq k) * Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I))⁻¹ *
          uTerm k (nSeq k) * Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I)
        = (uTerm k (nSeq k) * Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I))⁻¹ *
          (uTerm k (nSeq k) * Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I)) := by ring
      _ = 1 := inv_mul_cancel₀ hne
  have hc_step : ∀ k : ℕ, cSeq k (mSeq k : ℤ) = 1 := by
    intro k
    have hn_add : nSeq k + mSeq k = nSeq (k + 1) :=
      Nat.add_sub_cancel' (le_of_lt (hstep_props k).2.1)
    dsimp [cSeq, ζSeq]
    have hnonneg : (0 : ℤ) ≤ (nSeq k : ℤ) + (mSeq k : ℤ) := by omega
    simp only [hnonneg, ↓reduceIte]
    have htoNat : ((nSeq k : ℤ) + (mSeq k : ℤ)).toNat = nSeq (k + 1) := by omega
    rw [htoNat]
    have huL_ne : uTerm k (nSeq k) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hu_norm_left k]; exact one_ne_zero)
    have huR_ne : uTerm k (nSeq (k + 1)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hu_norm_right k]; exact one_ne_zero)
    have hexp_split : Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq k : ℂ) * Complex.I) =
        Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I) *
          Complex.exp ((mSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have : (nSeq (k + 1) : ℂ) = (nSeq k : ℂ) + (mSeq k : ℂ) := by exact_mod_cast hn_add.symm
      rw [this]; ring
    rw [hexp_split, hexp_psi k]
    have hexp_ne : Complex.exp ((nSeq k : ℂ) * (psiSeq k : ℂ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    field_simp
  have hmaster : ∀ k : ℕ, ∃ τ : ℂ, τ ≠ 0 ∧
      ∀ t : ℤ, cSeq (k + 1) t = cSeq k ((mSeq k : ℤ) + t) * τ ^ t := by
    intro k
    let τ : ℂ := ((rSeq (k + 1) / rSeq k : ℝ) : ℂ) *
      Complex.exp (((psiSeq (k + 1) - psiSeq k : ℝ) : ℂ) * Complex.I)
    have hτ_ne : τ ≠ 0 := by
      dsimp [τ]
      refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
      exact_mod_cast (div_pos (hr_pos (k + 1)) (hr_pos k)).ne'
    refine ⟨τ, hτ_ne, fun t => ?_⟩
    have hn_add : nSeq k + mSeq k = nSeq (k + 1) :=
      Nat.add_sub_cancel' (le_of_lt (hstep_props k).2.1)
    have hidx_eq : (nSeq (k + 1) : ℤ) + t = (nSeq k : ℤ) + ((mSeq k : ℤ) + t) := by omega
    by_cases hpos : 0 ≤ (nSeq (k + 1) : ℤ) + t
    · have hpos' : 0 ≤ (nSeq k : ℤ) + ((mSeq k : ℤ) + t) := by omega
      let idx : ℕ := ((nSeq (k + 1) : ℤ) + t).toNat
      have hidx_nat : ((nSeq k : ℤ) + ((mSeq k : ℤ) + t)).toNat = idx := by
        dsimp [idx]; rw [hidx_eq]
      have hidx_int : (idx : ℤ) = (nSeq (k + 1) : ℤ) + t := Int.toNat_of_nonneg hpos
      have ha_ne : taylorCoeff f (nSeq (k + 1)) ≠ 0 := by
        intro h0
        have h := hatt_right k
        rw [h0, norm_zero, zero_mul] at h
        exact (muTerm_pos htrans hf (hr_pos k)).ne h
      have hmu_k_ne : ((muTerm f (rSeq k) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (muTerm_pos htrans hf (hr_pos k)).ne'
      have hmu_k1_ne : ((muTerm f (rSeq (k + 1)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (muTerm_pos htrans hf (hr_pos (k + 1))).ne'
      have hrk_ne : (rSeq k : ℂ) ≠ 0 := by exact_mod_cast (hr_pos k).ne'
      have hrk1_ne : (rSeq (k + 1) : ℂ) ≠ 0 := by exact_mod_cast (hr_pos (k + 1)).ne'
      have hnorm_k : ζSeq k * uTerm k (nSeq (k + 1)) *
          Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq k : ℂ) * Complex.I) = 1 := by
        have h := hc_step k
        dsimp [cSeq] at h
        have hnn : (0 : ℤ) ≤ (nSeq k : ℤ) + (mSeq k : ℤ) := by omega
        simp only [hnn, ↓reduceIte] at h
        have hto : ((nSeq k : ℤ) + (mSeq k : ℤ)).toNat = nSeq (k + 1) := by omega
        rwa [hto] at h
      have hnorm_k1 : ζSeq (k + 1) * uTerm (k + 1) (nSeq (k + 1)) *
          Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I) = 1 := by
        have h := hc_zero (k + 1)
        dsimp [cSeq] at h
        simpa using h
      have hck_val : cSeq k ((mSeq k : ℤ) + t) =
          (taylorCoeff f idx / taylorCoeff f (nSeq (k + 1))) *
            (rSeq k : ℂ) ^ t * Complex.exp ((t : ℂ) * (psiSeq k : ℂ) * Complex.I) := by
        dsimp [cSeq]
        simp only [hpos', ↓reduceIte, hidx_nat]
        have hr_pow : (rSeq k : ℂ) ^ idx = (rSeq k : ℂ) ^ (nSeq (k + 1)) * (rSeq k : ℂ) ^ t := by
          rw [← zpow_natCast (rSeq k : ℂ) idx, ← zpow_natCast (rSeq k : ℂ) (nSeq (k + 1)),
            ← zpow_add₀ hrk_ne, hidx_int]
        have hexp_pow : Complex.exp ((idx : ℂ) * (psiSeq k : ℂ) * Complex.I) =
            Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq k : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * (psiSeq k : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          have : (idx : ℂ) = (nSeq (k + 1) : ℂ) + (t : ℂ) := by exact_mod_cast hidx_int
          rw [this]; ring
        dsimp [uTerm] at hnorm_k ⊢
        rw [hr_pow, hexp_pow]
        have h1 : ζSeq k * (taylorCoeff f idx * ((rSeq k : ℂ) ^ nSeq (k + 1) * (rSeq k : ℂ) ^ t) /
            ((muTerm f (rSeq k) : ℝ) : ℂ)) *
            (Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq k : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * (psiSeq k : ℂ) * Complex.I)) =
            (ζSeq k * (taylorCoeff f (nSeq (k + 1)) * (rSeq k : ℂ) ^ nSeq (k + 1) /
              ((muTerm f (rSeq k) : ℝ) : ℂ)) *
              Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq k : ℂ) * Complex.I)) *
            ((taylorCoeff f idx / taylorCoeff f (nSeq (k + 1))) *
              (rSeq k : ℂ) ^ t * Complex.exp ((t : ℂ) * (psiSeq k : ℂ) * Complex.I)) := by
          field_simp
        rw [h1, hnorm_k, one_mul]
      have hck1_val : cSeq (k + 1) t =
          (taylorCoeff f idx / taylorCoeff f (nSeq (k + 1))) *
            (rSeq (k + 1) : ℂ) ^ t * Complex.exp ((t : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I) := by
        dsimp [cSeq]
        simp only [hpos, ↓reduceIte]
        have hr_pow : (rSeq (k + 1) : ℂ) ^ idx =
            (rSeq (k + 1) : ℂ) ^ (nSeq (k + 1)) * (rSeq (k + 1) : ℂ) ^ t := by
          rw [← zpow_natCast (rSeq (k + 1) : ℂ) idx,
            ← zpow_natCast (rSeq (k + 1) : ℂ) (nSeq (k + 1)),
            ← zpow_add₀ hrk1_ne, hidx_int]
        have hexp_pow : Complex.exp ((idx : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I) =
            Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          have : (idx : ℂ) = (nSeq (k + 1) : ℂ) + (t : ℂ) := by exact_mod_cast hidx_int
          rw [this]; ring
        dsimp [uTerm] at hnorm_k1 ⊢
        rw [hr_pow, hexp_pow]
        have h1 : ζSeq (k + 1) * (taylorCoeff f idx *
            ((rSeq (k + 1) : ℂ) ^ nSeq (k + 1) * (rSeq (k + 1) : ℂ) ^ t) /
            ((muTerm f (rSeq (k + 1)) : ℝ) : ℂ)) *
            (Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I)) =
            (ζSeq (k + 1) * (taylorCoeff f (nSeq (k + 1)) * (rSeq (k + 1) : ℂ) ^ nSeq (k + 1) /
              ((muTerm f (rSeq (k + 1)) : ℝ) : ℂ)) *
              Complex.exp ((nSeq (k + 1) : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I)) *
            ((taylorCoeff f idx / taylorCoeff f (nSeq (k + 1))) *
              (rSeq (k + 1) : ℂ) ^ t * Complex.exp ((t : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I)) := by
          field_simp
        rw [h1, hnorm_k1, one_mul]
      rw [hck1_val, hck_val]
      have hτ_pow : τ ^ t = ((rSeq (k + 1) : ℂ) ^ t / (rSeq k : ℂ) ^ t) *
          Complex.exp ((t : ℂ) * (((psiSeq (k + 1) - psiSeq k : ℝ) : ℂ)) * Complex.I) := by
        dsimp [τ]
        rw [mul_zpow, Complex.ofReal_div, div_zpow, ← Complex.exp_int_mul]
        congr 2; ring
      rw [hτ_pow]
      have hexp_mul : Complex.exp ((t : ℂ) * (psiSeq k : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * (((psiSeq (k + 1) - psiSeq k : ℝ) : ℂ)) * Complex.I) =
          Complex.exp ((t : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have hr_ne_z : (rSeq k : ℂ) ^ t ≠ 0 := zpow_ne_zero t hrk_ne
      calc
        taylorCoeff f idx / taylorCoeff f (nSeq (k + 1)) * (rSeq (k + 1) : ℂ) ^ t *
            Complex.exp ((t : ℂ) * (psiSeq (k + 1) : ℂ) * Complex.I)
          = taylorCoeff f idx / taylorCoeff f (nSeq (k + 1)) * (rSeq (k + 1) : ℂ) ^ t *
            (Complex.exp ((t : ℂ) * (psiSeq k : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * (((psiSeq (k + 1) - psiSeq k : ℝ) : ℂ)) * Complex.I)) := by
          rw [hexp_mul]
        _ = taylorCoeff f idx / taylorCoeff f (nSeq (k + 1)) * (rSeq k : ℂ) ^ t *
            Complex.exp ((t : ℂ) * (psiSeq k : ℂ) * Complex.I) *
            ((rSeq (k + 1) : ℂ) ^ t / (rSeq k : ℂ) ^ t *
              Complex.exp ((t : ℂ) * (((psiSeq (k + 1) - psiSeq k : ℝ) : ℂ)) * Complex.I)) := by
          field_simp
    · have hpos' : ¬ (0 ≤ (nSeq k : ℤ) + ((mSeq k : ℤ) + t)) := by omega
      dsimp [cSeq]
      simp [hpos, hpos']
  have hparseval : ∀ k : ℕ,
      ‖cSeq k (-(mSeq k : ℤ))‖ ^ 2 + ‖cSeq k (2 * (mSeq k : ℤ))‖ ^ 2 ≤
        Erdos513.gamma0 ^ 2 - 2 := by
    intro k
    have hm_gt : (0 : ℤ) < (mSeq k : ℤ) := by exact_mod_cast hm_pos k
    let S : Finset ℤ := {-(mSeq k : ℤ), 0, (mSeq k : ℤ), 2 * (mSeq k : ℤ)}
    have hpar := parseval_of_fourier (hFcont k) (hFbd k) (hc_four k) S
    have h1 : -(mSeq k : ℤ) ∉ ({0, (mSeq k : ℤ), 2 * (mSeq k : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : (0 : ℤ) ∉ ({(mSeq k : ℤ), 2 * (mSeq k : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h3 : (mSeq k : ℤ) ∉ ({2 * (mSeq k : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_singleton]; omega
    have hsum_eval : ∑ s ∈ S, ‖cSeq k s‖ ^ 2 =
        ‖cSeq k (-(mSeq k : ℤ))‖ ^ 2 + 1 + 1 + ‖cSeq k (2 * (mSeq k : ℤ))‖ ^ 2 := by
      dsimp [S]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_singleton, hc_zero k, hc_step k]
      norm_num
      ring
    linarith
  exact ⟨{
    m := mSeq
    m_pos := hm_pos
    c := cSeq
    c_zero := hc_zero
    c_step := hc_step
    c_dual := fun k => HasDualBound.of_fourier (hFcont k) (hFbd k) (hc_four k)
    b_parseval := hparseval
    master_transition := hmaster
  }⟩

end Erdos513.JumpRadii
