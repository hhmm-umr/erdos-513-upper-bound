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
public import Erdos513UpperBound.JumpRadii
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Non-Equal Step Product Bounds via Quartic Polynomial $Q_4$ (Lemma 3A)

Establishes the shared AM–GM duality reduction `prod_bound_of_L1_bound` and phase-symmetry
reduction `L1_Tparam_le_of_fund_domain` for the 4-term trigonometric test polynomial
$$T_{u,w,p,q}(\varphi_1, \varphi_2; \theta)
  = u(1 + e^{-iq\theta}) + w e^{i\varphi_1} e^{ip\theta} + w^{-1} e^{i\varphi_2} e^{-ip\theta}.$$
Using the exact quartic polynomial $Q_4(x) \ge \sqrt{x}$ on $[0, 64]$ and its exact 3-variable
Laurent polynomial expansion (via Horner multiplication on depth-0 fixed-size `Arr9` tables),
we prove `‖c (-p) * c p‖ ≤ if p < q then Mgt else Mneq` for:
- ALL coprime pairs $(p, q)$ with $p > 4$ or $p + q > 8$ (the universal $\mathbb{T}^2$ bound), and
- all 10 non-special small coprime pairs
  $(1,5), (1,6), (1,7), (2,5), (3,1), (3,2), (3,4), (3,5), (4,1), (4,3)$.
-/

@[expose] public section

open scoped Real
open MeasureTheory

namespace Erdos513.NonEqualStep

/-! ### 1. Shared 4-Term Test Polynomial, Duality Reduction, and Phase Symmetry -/

/-- The 4-term non-equal-step trigonometric test polynomial
$u(1 + e^{-iq\theta}) + w e^{i\varphi_1} e^{ip\theta} + w^{-1} e^{i\varphi_2} e^{-ip\theta}$. -/
noncomputable def Tparam (u w : ℝ) (p q : ℕ) (φ₁ φ₂ θ : ℝ) : ℂ :=
  (u : ℂ) * (1 + Complex.exp (-(q : ℂ) * (θ : ℂ) * Complex.I)) +
  (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I) +
  (w⁻¹ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I)

/-- Normalized $L^1$ norm $\frac{1}{2\pi}\int_0^{2\pi} |T_{u,w,p,q}(\varphi_1,\varphi_2;\theta)|\,d\theta$. -/
noncomputable def L1_Tparam (u w : ℝ) (p q : ℕ) (φ₁ φ₂ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Tparam u w p q φ₁ φ₂ θ‖

lemma continuous_Tparam (u w : ℝ) (p q : ℕ) (φ₁ φ₂ : ℝ) :
    Continuous (Tparam u w p q φ₁ φ₂) := by
  unfold Tparam
  have hq : Continuous (fun θ : ℝ => Complex.exp (-(q : ℂ) * (θ : ℂ) * Complex.I)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using JumpRadii.continuous_exp_int_mul_I (-(q : ℤ))
  have hp : Continuous (fun θ : ℝ => Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I)) := by
    simpa [Int.cast_natCast] using JumpRadii.continuous_exp_int_mul_I (p : ℤ)
  have hmp : Continuous (fun θ : ℝ => Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using JumpRadii.continuous_exp_int_mul_I (-(p : ℤ))
  exact ((continuous_const.mul (continuous_const.add hq)).add (continuous_const.mul hp)).add
    (continuous_const.mul hmp)

lemma periodic_Tparam (u w : ℝ) (p q : ℕ) (φ₁ φ₂ : ℝ) :
    Function.Periodic (Tparam u w p q φ₁ φ₂) (2 * Real.pi) := by
  intro θ
  unfold Tparam
  have hq := JumpRadii.periodic_exp_int_mul_I (-(q : ℤ)) θ
  have hp := JumpRadii.periodic_exp_int_mul_I (p : ℤ) θ
  have hmp := JumpRadii.periodic_exp_int_mul_I (-(p : ℤ)) θ
  simp only [Int.cast_neg, Int.cast_natCast] at hq hp hmp
  rw [hq, hp, hmp]

private lemma exists_phase_mul_re (z : ℂ) :
    ∃ φ : ℝ, (Complex.exp ((φ : ℂ) * Complex.I) * z).re = ‖z‖ := by
  refine ⟨-z.arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  have h1 : Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
    calc
      Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) * z
        = Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) *
            ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by rw [h]
      _ = (‖z‖ : ℂ) * Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I + (z.arg : ℂ) * Complex.I) := by
            rw [Complex.exp_add]; ring
      _ = (‖z‖ : ℂ) := by
            have h0 : ((-z.arg : ℝ) : ℂ) * Complex.I + (z.arg : ℂ) * Complex.I = 0 := by
              push_cast; ring
            rw [h0, Complex.exp_zero, mul_one]
  rw [h1, Complex.ofReal_re]

/-- Core AM–GM duality reduction: a uniform $L^1$ bound $B$ on $T_{u,w,p,q}$ implies
$\|c(-p) c(p)\| \le \mathrm{target}$ whenever $(\gamma_0 B - 2u)_+^2 \le 4\,\mathrm{target}$. -/
theorem prod_bound_of_L1_bound {c : ℤ → ℂ} {p q : ℕ} {u w B target : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hw : 0 < w) (htarget : 0 ≤ target)
    (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c (q : ℤ) = 1)
    (hL1 : ∀ φ₁ φ₂ : ℝ, L1_Tparam u w p q φ₁ φ₂ ≤ B)
    (hB : Erdos513.gamma0 * B - 2 * u ≤ 0 ∨ (Erdos513.gamma0 * B - 2 * u) ^ 2 ≤ 4 * target) :
    ‖c (-(p : ℤ)) * c (p : ℤ)‖ ≤ target := by
  classical
  obtain ⟨φ₁, hφ₁⟩ := exists_phase_mul_re (c (-(p : ℤ)))
  obtain ⟨φ₂, hφ₂⟩ := exists_phase_mul_re (c (p : ℤ))
  let S : Finset ℤ := {0, (q : ℤ), -(p : ℤ), (p : ℤ)}
  let coeff : ℤ → ℂ := fun s =>
    if s = 0 then (u : ℂ)
    else if s = (q : ℤ) then (u : ℂ)
    else if s = -(p : ℤ) then (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)
    else if s = (p : ℤ) then (w⁻¹ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)
    else 0
  have h0_not : (0 : ℤ) ∉ ({(q : ℤ), -(p : ℤ), (p : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hq_not : (q : ℤ) ∉ ({-(p : ℤ), (p : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hmp_not : -(p : ℤ) ∉ ({(p : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]; omega
  have hcoeff0 : coeff 0 = (u : ℂ) := by simp [coeff]
  have hcoeffq : coeff (q : ℤ) = (u : ℂ) := by
    simp [coeff]
  have hcoeffmp : coeff (-(p : ℤ)) = (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    have h1 : -(p : ℤ) ≠ 0 := by omega
    have h2 : -(p : ℤ) ≠ (q : ℤ) := by omega
    dsimp only [coeff]
    simp only [h1, h2, ↓reduceIte]
  have hcoeffp : coeff (p : ℤ) = (w⁻¹ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    have h1 : (p : ℤ) ≠ 0 := by omega
    have h2 : (p : ℤ) ≠ (q : ℤ) := by omega
    have h3 : (p : ℤ) ≠ -(p : ℤ) := by omega
    dsimp only [coeff]
    simp only [h1, h2, h3, ↓reduceIte]
  have htrig : ∀ θ : ℝ, JumpRadii.trigEval S coeff θ = Tparam u w p q φ₁ φ₂ θ := by
    intro θ
    unfold JumpRadii.trigEval Tparam
    dsimp only [S]
    rw [Finset.sum_insert h0_not, Finset.sum_insert hq_not, Finset.sum_insert hmp_not,
      Finset.sum_singleton, hcoeff0, hcoeffq, hcoeffmp, hcoeffp]
    simp only [Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
      Int.cast_natCast, Int.cast_neg, neg_neg]
    ring
  have hsum : (∑ s ∈ S, coeff s * c s).re =
      2 * u + w * ‖c (-(p : ℤ))‖ + w⁻¹ * ‖c (p : ℤ)‖ := by
    dsimp only [S]
    rw [Finset.sum_insert h0_not, Finset.sum_insert hq_not, Finset.sum_insert hmp_not,
      Finset.sum_singleton, hcoeff0, hcoeffq, hcoeffmp, hcoeffp, hc0, hcq]
    simp only [mul_one, Complex.add_re, Complex.ofReal_re]
    have hre1 : ((w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) * c (-(p : ℤ))).re =
        w * ‖c (-(p : ℤ))‖ := by
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hφ₁]
    have hre2 : ((w⁻¹ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * c (p : ℤ)).re =
        w⁻¹ * ‖c (p : ℤ)‖ := by
      rw [← Complex.ofReal_inv, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hφ₂]
    rw [hre1, hre2]
    ring
  have hd := hdual S coeff
  rw [hsum] at hd
  have hint_eq : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖JumpRadii.trigEval S coeff θ‖ =
      L1_Tparam u w p q φ₁ φ₂ := by
    unfold L1_Tparam
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [htrig θ]
  rw [hint_eq] at hd
  have hγ_nn : (0 : ℝ) ≤ Erdos513.gamma0 := by unfold Erdos513.gamma0; norm_num
  have hbound : 2 * u + w * ‖c (-(p : ℤ))‖ + w⁻¹ * ‖c (p : ℤ)‖ ≤ Erdos513.gamma0 * B :=
    hd.trans (mul_le_mul_of_nonneg_left (hL1 φ₁ φ₂) hγ_nn)
  set x := w * ‖c (-(p : ℤ))‖
  set y := w⁻¹ * ‖c (p : ℤ)‖
  have hx_nn : 0 ≤ x := mul_nonneg (le_of_lt hw) (norm_nonneg _)
  have hy_nn : 0 ≤ y := mul_nonneg (inv_nonneg.mpr (le_of_lt hw)) (norm_nonneg _)
  have hxy : x * y = ‖c (-(p : ℤ)) * c (p : ℤ)‖ := by
    rw [norm_mul]
    dsimp only [x, y]
    have hw_ne : w ≠ 0 := hw.ne'
    field_simp
  have hsum_le : x + y ≤ Erdos513.gamma0 * B - 2 * u := by linarith
  have hamgm : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  rw [← hxy]
  rcases hB with hneg | hsq
  · have hxy0 : x + y = 0 := by linarith
    have hx0 : x = 0 := by linarith
    rw [hx0, zero_mul]
    exact htarget
  · have hsq1 : (x + y) ^ 2 ≤ (Erdos513.gamma0 * B - 2 * u) ^ 2 := by
      nlinarith
    linarith

lemma L1_Tparam_periodic_left (u w : ℝ) (p q : ℕ) (φ₁ φ₂ : ℝ) (k : ℤ) :
    L1_Tparam u w p q (φ₁ + 2 * Real.pi * (k : ℝ)) φ₂ = L1_Tparam u w p q φ₁ φ₂ := by
  unfold L1_Tparam
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  unfold Tparam
  have hexp : Complex.exp ((((φ₁ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * Complex.I) =
      Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    have h1 : (((φ₁ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * Complex.I =
        (φ₁ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

lemma L1_Tparam_periodic_right (u w : ℝ) (p q : ℕ) (φ₁ φ₂ : ℝ) (k : ℤ) :
    L1_Tparam u w p q φ₁ (φ₂ + 2 * Real.pi * (k : ℝ)) = L1_Tparam u w p q φ₁ φ₂ := by
  unfold L1_Tparam
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  unfold Tparam
  have hexp : Complex.exp ((((φ₂ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * Complex.I) =
      Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    have h1 : (((φ₂ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * Complex.I =
        (φ₂ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

lemma L1_Tparam_neg (u w : ℝ) (p q : ℕ) (φ₁ φ₂ : ℝ) :
    L1_Tparam u w p q (-φ₁) (-φ₂) = L1_Tparam u w p q φ₁ φ₂ := by
  unfold L1_Tparam
  congr 1
  have hconj : ∀ θ : ℝ, ‖Tparam u w p q (-φ₁) (-φ₂) θ‖ = ‖Tparam u w p q φ₁ φ₂ (-θ)‖ := by
    intro θ
    rw [← Complex.norm_conj (Tparam u w p q φ₁ φ₂ (-θ))]
    congr 1
    unfold Tparam
    simp only [map_add, map_mul, map_inv₀, map_one, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_neg, Complex.conj_natCast, Complex.conj_I]
    push_cast
    ring_nf
  have heq : (fun θ : ℝ => ‖Tparam u w p q (-φ₁) (-φ₂) θ‖) =
      (fun θ : ℝ => ‖Tparam u w p q φ₁ φ₂ (-θ)‖) := funext hconj
  rw [heq]
  exact JumpRadii.integral_periodic_neg ((periodic_Tparam u w p q φ₁ φ₂).comp norm)

/-- Phase symmetry reduces uniform $L^1$ bounds on $T_{u,w,p,q}$ to the half-torus
$[0, \pi] \times [0, 2\pi]$. -/
theorem L1_Tparam_le_of_fund_domain {u w B : ℝ} {p q : ℕ}
    (h : ∀ φ₁ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      L1_Tparam u w p q φ₁ φ₂ ≤ B) :
    ∀ φ₁ φ₂ : ℝ, L1_Tparam u w p q φ₁ φ₂ ≤ B := by
  intro φ₁ φ₂
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let k₁ : ℤ := ⌊φ₁ / (2 * Real.pi)⌋
  let ψ₁ : ℝ := φ₁ - 2 * Real.pi * (k₁ : ℝ)
  have hψ₁_lo : 0 ≤ ψ₁ := by
    have hfl : (k₁ : ℝ) ≤ φ₁ / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi_pos).mp hfl
    dsimp [ψ₁]; linarith
  have hψ₁_hi : ψ₁ < 2 * Real.pi := by
    have hfl : φ₁ / (2 * Real.pi) < (k₁ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi_pos).mp hfl
    dsimp [ψ₁]; linarith
  have hred1 : L1_Tparam u w p q φ₁ φ₂ = L1_Tparam u w p q ψ₁ φ₂ := by
    have heq : φ₁ = ψ₁ + 2 * Real.pi * (k₁ : ℝ) := by dsimp [ψ₁]; ring
    conv_lhs => rw [heq]
    exact L1_Tparam_periodic_left u w p q ψ₁ φ₂ k₁
  rw [hred1]
  have reduce2 : ∀ a ∈ Set.Icc (0 : ℝ) Real.pi, ∀ b : ℝ, L1_Tparam u w p q a b ≤ B := by
    intro a ha b
    let k₂ : ℤ := ⌊b / (2 * Real.pi)⌋
    let ψ₂ : ℝ := b - 2 * Real.pi * (k₂ : ℝ)
    have hψ₂_lo : 0 ≤ ψ₂ := by
      have hfl : (k₂ : ℝ) ≤ b / (2 * Real.pi) := Int.floor_le _
      have := (le_div_iff₀ h2pi_pos).mp hfl
      dsimp [ψ₂]; linarith
    have hψ₂_hi : ψ₂ ≤ 2 * Real.pi := by
      have hfl : b / (2 * Real.pi) < (k₂ : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ h2pi_pos).mp hfl
      dsimp [ψ₂]; linarith
    have hred2 : L1_Tparam u w p q a b = L1_Tparam u w p q a ψ₂ := by
      have heq : b = ψ₂ + 2 * Real.pi * (k₂ : ℝ) := by dsimp [ψ₂]; ring
      conv_lhs => rw [heq]
      exact L1_Tparam_periodic_right u w p q a ψ₂ k₂
    rw [hred2]
    exact h a ha ψ₂ ⟨hψ₂_lo, hψ₂_hi⟩
  by_cases hle : ψ₁ ≤ Real.pi
  · exact reduce2 ψ₁ ⟨hψ₁_lo, hle⟩ φ₂
  · rw [← L1_Tparam_neg u w p q ψ₁ φ₂]
    have hshift : L1_Tparam u w p q (-ψ₁) (-φ₂) =
        L1_Tparam u w p q (2 * Real.pi - ψ₁) (-φ₂) := by
      have h1 := L1_Tparam_periodic_left u w p q (-ψ₁) (-φ₂) 1
      have heq : -ψ₁ + 2 * Real.pi * ((1 : ℤ) : ℝ) = 2 * Real.pi - ψ₁ := by push_cast; ring
      rw [heq] at h1
      exact h1.symm
    rw [hshift]
    exact reduce2 (2 * Real.pi - ψ₁) ⟨by linarith, by linarith⟩ (-φ₂)

/-! ### 2. Exact Quartic Majorant $Q_4(x) \ge \sqrt{x}$ on $[0, 64]$ -/

/-- The quartic upper-bound polynomial $Q_4(x) = \sum_{k=0}^4 c_k (x/64)^k$. -/
noncomputable def Q4 (x : ℝ) : ℝ :=
  (9435 : ℝ) / 10000 +
  (187655 : ℝ) / 10000 * (x / 64) +
  (-303169 : ℝ) / 10000 * (x / 64) ^ 2 +
  (299719 : ℝ) / 10000 * (x / 64) ^ 3 +
  (-112498 : ℝ) / 10000 * (x / 64) ^ 4

/-- Exact factorization proof that $\|z\| \le Q_4(\|z\|^2)$ for all $z \in \mathbb{C}$ with $\|z\| \le 8$. -/
theorem norm_le_Q4_sq {z : ℂ} (hz : ‖z‖ ≤ 8) : ‖z‖ ≤ Q4 (‖z‖ ^ 2) := by
  set s : ℝ := ‖z‖ / 8
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg z) (by norm_num)
  have hs1 : s ≤ 1 := by
    dsimp [s]; linarith
  have hz_eq : ‖z‖ = 8 * s := by dsimp [s]; ring
  have hsq_eq : ‖z‖ ^ 2 / 64 = s ^ 2 := by rw [hz_eq]; ring
  have hdiff : Q4 (‖z‖ ^ 2) - ‖z‖ =
      ((112498 : ℝ) / 10000 * ((13643 : ℝ) / 10000 + s) * ((25903 : ℝ) / 25000 - s) *
        ((s + (45861 : ℝ) / 50000) ^ 2 + ((29827 : ℝ) / 50000) ^ 2) *
        ((s - (844 : ℝ) / 3125) ^ 2 + ((257 : ℝ) / 20000) ^ 2) *
        ((s - (81123 : ℝ) / 100000) ^ 2 + ((3491 : ℝ) / 25000) ^ 2)) +
      ((832482400764433196004096941145007 : ℝ) / 2000000000000000000000000000000000000 +
       (-11948363838417357758233539211861 : ℝ) / 250000000000000000000000000000000000 * s +
       (-9181525143422272014804945179 : ℝ) / 125000000000000000000000000000000 * s ^ 2 +
       (340868573537972095936979 : ℝ) / 25000000000000000000000000000 * s ^ 3 +
       (136936414005026912373 : ℝ) / 500000000000000000000000 * s ^ 4 +
       (51431413266259 : ℝ) / 2500000000000000000 * s ^ 5 +
       (-5271506269 : ℝ) / 25000000000000 * s ^ 6) := by
    unfold Q4
    rw [hsq_eq, hz_eq]
    ring
  have hF_nn : 0 ≤ (112498 : ℝ) / 10000 * ((13643 : ℝ) / 10000 + s) *
      ((25903 : ℝ) / 25000 - s) *
      ((s + (45861 : ℝ) / 50000) ^ 2 + ((29827 : ℝ) / 50000) ^ 2) *
      ((s - (844 : ℝ) / 3125) ^ 2 + ((257 : ℝ) / 20000) ^ 2) *
      ((s - (81123 : ℝ) / 100000) ^ 2 + ((3491 : ℝ) / 25000) ^ 2) := by
    have h1 : (0 : ℝ) ≤ (13643 : ℝ) / 10000 + s := by linarith
    have h2 : (0 : ℝ) ≤ (25903 : ℝ) / 25000 - s := by linarith
    positivity
  have hs2_le : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have hs6_le : s ^ 6 ≤ 1 := pow_le_one₀ hs0 hs1
  have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hs4_nn : 0 ≤ s ^ 4 := pow_nonneg hs0 4
  have hs5_nn : 0 ≤ s ^ 5 := pow_nonneg hs0 5
  have hE_nn : 0 ≤
      (832482400764433196004096941145007 : ℝ) / 2000000000000000000000000000000000000 +
       (-11948363838417357758233539211861 : ℝ) / 250000000000000000000000000000000000 * s +
       (-9181525143422272014804945179 : ℝ) / 125000000000000000000000000000000 * s ^ 2 +
       (340868573537972095936979 : ℝ) / 25000000000000000000000000000 * s ^ 3 +
       (136936414005026912373 : ℝ) / 500000000000000000000000 * s ^ 4 +
       (51431413266259 : ℝ) / 2500000000000000000 * s ^ 5 +
       (-5271506269 : ℝ) / 25000000000000 * s ^ 6 := by
    linarith
  linarith

lemma norm_Tparam_31_le_eight (p q : ℕ) (φ₁ φ₂ θ : ℝ) :
    ‖Tparam 3 1 p q φ₁ φ₂ θ‖ ≤ 8 := by
  unfold Tparam
  have he1 : ‖Complex.exp (-(q : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    have : -(q : ℂ) * (θ : ℂ) * Complex.I = (((-(q : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he2 : ‖Complex.exp ((φ₁ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ₁
  have he3 : ‖Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    have : (p : ℂ) * (θ : ℂ) * Complex.I = ((((p : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he4 : ‖Complex.exp ((φ₂ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ₂
  have he5 : ‖Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    have : -(p : ℂ) * (θ : ℂ) * Complex.I = (((-(p : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h1 := norm_add_le
    ((3 : ℂ) * (1 + Complex.exp (-(q : ℂ) * (θ : ℂ) * Complex.I)) +
      (1 : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I))
    (((1 : ℝ)⁻¹ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) *
      Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I))
  have h2 := norm_add_le
    ((3 : ℂ) * (1 + Complex.exp (-(q : ℂ) * (θ : ℂ) * Complex.I)))
    ((1 : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I))
  have h3 := norm_add_le (1 : ℂ) (Complex.exp (-(q : ℂ) * (θ : ℂ) * Complex.I))
  simp only [Complex.ofReal_ofNat, Complex.ofReal_one, inv_one, one_mul, norm_mul,
    Complex.norm_ofNat, norm_one, he1, he2, he3, he4, he5, mul_one] at h1 h2 h3 ⊢
  linarith

/-! ### 3. Depth-0 Fixed-Size 3-Variable Laurent Polynomial Arithmetic (`Arr9` / `Poly3`) -/

/-- Fixed 9-element array indexed by exponents $\{-4, -3, -2, -1, 0, 1, 2, 3, 4\}$
with recursion depth 0 for fast pure-kernel `decide` reduction. -/
structure Arr9 (α : Type) where
  m4 : α
  m3 : α
  m2 : α
  m1 : α
  z0 : α
  p1 : α
  p2 : α
  p3 : α
  p4 : α
  deriving DecidableEq

def Arr9.zero1 : Arr9 ℤ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def Arr9.zero2 : Arr9 (Arr9 ℤ) :=
  ⟨zero1, zero1, zero1, zero1, zero1, zero1, zero1, zero1, zero1⟩

/-- A 3-variable integer Laurent polynomial with exponents $(j_1, a_1, a_2) \in [-4, 4]^3$. -/
abbrev Poly3 := Arr9 (Arr9 (Arr9 ℤ))

def Arr9.getZ {α : Type} (d : α) (a : Arr9 α) : ℤ → α
  | -4 => a.m4
  | -3 => a.m3
  | -2 => a.m2
  | -1 => a.m1
  | 0  => a.z0
  | 1  => a.p1
  | 2  => a.p2
  | 3  => a.p3
  | 4  => a.p4
  | _  => d

def Arr9.mkBy {α : Type} (f : ℤ → α) : Arr9 α :=
  ⟨f (-4), f (-3), f (-2), f (-1), f 0, f 1, f 2, f 3, f 4⟩

def Arr9.all {α : Type} (a : Arr9 α) (f : ℤ → α → Bool) : Bool :=
  f (-4) a.m4 && f (-3) a.m3 && f (-2) a.m2 && f (-1) a.m1 &&
  f 0 a.z0 && f 1 a.p1 && f 2 a.p2 && f 3 a.p3 && f 4 a.p4

def Arr9.sumZ {α : Type} (a : Arr9 α) (f : ℤ → α → ℤ) : ℤ :=
  f (-4) a.m4 + f (-3) a.m3 + f (-2) a.m2 + f (-1) a.m1 +
  f 0 a.z0 + f 1 a.p1 + f 2 a.p2 + f 3 a.p3 + f 4 a.p4

def Poly3.coeff (P : Poly3) (j1 a1 a2 : ℤ) : ℤ :=
  ((P.getZ Arr9.zero2 j1).getZ Arr9.zero1 a1).getZ 0 a2

def Poly3.mkBy (f : ℤ → ℤ → ℤ → ℤ) : Poly3 :=
  Arr9.mkBy fun j1 => Arr9.mkBy fun a1 => Arr9.mkBy fun a2 => f j1 a1 a2

def Poly3.allCoeff (P : Poly3) (f : ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  P.all fun j1 s1 => s1.all fun a1 s2 => s2.all fun a2 v => f j1 a1 a2 v

def Poly3.inInterior (P : Poly3) : Bool :=
  P.allCoeff fun j1 a1 a2 v =>
    v == 0 || (-3 ≤ j1 && j1 ≤ 3 && -3 ≤ a1 && a1 ≤ 3 && -3 ≤ a2 && a2 ≤ 3)

def Poly3.resSum (P : Poly3) (p q : ℕ) : ℤ :=
  P.sumZ fun j1 s1 => s1.sumZ fun a1 s2 => s2.sumZ fun a2 v =>
    if (j1 ≠ 0 ∨ a1 ≠ a2) ∧ j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) = 0 then |v| else 0

/-- Multiply a 3-variable Laurent polynomial $P$ (supported in $[-3, 3]^3$) by
$X = |3 + 3 z_1^{-1} + z_2 + z_3|^2$. -/
def Poly3.mulX (P : Poly3) : Poly3 :=
  Poly3.mkBy fun j1 a1 a2 =>
    20 * P.coeff j1 a1 a2 +
    9 * P.coeff (j1 - 1) a1 a2 +
    9 * P.coeff (j1 + 1) a1 a2 +
    3 * P.coeff j1 (a1 - 1) a2 +
    3 * P.coeff j1 (a1 + 1) a2 +
    3 * P.coeff j1 a1 (a2 - 1) +
    3 * P.coeff j1 a1 (a2 + 1) +
    3 * P.coeff (j1 + 1) (a1 + 1) a2 +
    3 * P.coeff (j1 - 1) (a1 - 1) a2 +
    3 * P.coeff (j1 + 1) a1 (a2 + 1) +
    3 * P.coeff (j1 - 1) a1 (a2 - 1) +
    P.coeff j1 (a1 - 1) (a2 + 1) +
    P.coeff j1 (a1 + 1) (a2 - 1)

def Poly3.addConst (c : ℤ) (P : Poly3) : Poly3 :=
  Poly3.mkBy fun j1 a1 a2 => P.coeff j1 a1 a2 + if j1 = 0 ∧ a1 = 0 ∧ a2 = 0 then c else 0

def I4 : Finset ℤ := Finset.Icc (-4 : ℤ) 4

private lemma I4_eq : I4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide

private lemma Arr9.getZ_mkBy {α : Type} (d : α) (f : ℤ → α) {k : ℤ} (hk : k ∈ I4) :
    (Arr9.mkBy f).getZ d k = f k := by
  rw [I4_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma Poly3.coeff_mkBy (f : ℤ → ℤ → ℤ → ℤ) {j1 a1 a2 : ℤ}
    (hj1 : j1 ∈ I4) (ha1 : a1 ∈ I4) (ha2 : a2 ∈ I4) :
    (Poly3.mkBy f).coeff j1 a1 a2 = f j1 a1 a2 := by
  unfold Poly3.coeff Poly3.mkBy
  rw [Arr9.getZ_mkBy _ _ hj1, Arr9.getZ_mkBy _ _ ha1, Arr9.getZ_mkBy _ _ ha2]

private lemma Poly3.coeff_eq_zero_of_not_mem (P : Poly3) {j1 a1 a2 : ℤ}
    (h : j1 ∉ I4 ∨ a1 ∉ I4 ∨ a2 ∉ I4) : P.coeff j1 a1 a2 = 0 := by
  have hzero1 : ∀ k : ℤ, Arr9.zero1.getZ 0 k = 0 := by
    intro k
    match k with
    | -4 | -3 | -2 | -1 | 0 | 1 | 2 | 3 | 4 => rfl
    | Int.ofNat (n + 5) => rfl
    | Int.negSucc (n + 4) => rfl
  have hzero2 : ∀ k1 k2 : ℤ, (Arr9.zero2.getZ Arr9.zero1 k1).getZ 0 k2 = 0 := by
    intro k1 k2
    match k1 with
    | -4 | -3 | -2 | -1 | 0 | 1 | 2 | 3 | 4 => exact hzero1 k2
    | Int.ofNat (n + 5) => exact hzero1 k2
    | Int.negSucc (n + 4) => exact hzero1 k2
  have hout : ∀ {α : Type} (d : α) (a : Arr9 α) (k : ℤ), k ∉ I4 → a.getZ d k = d := by
    intro α d a k hk
    have hlt : k < -4 ∨ 4 < k := by
      unfold I4 at hk
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      exact hk
    match k with
    | -4 | -3 | -2 | -1 | 0 | 1 | 2 | 3 | 4 => omega
    | Int.ofNat (n + 5) => rfl
    | Int.negSucc (n + 4) => rfl
  unfold Poly3.coeff
  rcases h with hj1 | ha1 | ha2
  · rw [hout Arr9.zero2 P j1 hj1]; exact hzero2 a1 a2
  · rw [hout Arr9.zero1 _ a1 ha1]; exact hzero1 a2
  · exact hout 0 _ a2 ha2

private lemma Arr9.all_eq_true_iff {α : Type} (d : α) (a : Arr9 α) (f : ℤ → α → Bool) :
    a.all f = true ↔ ∀ k ∈ I4, f k (a.getZ d k) = true := by
  rw [I4_eq]
  unfold Arr9.all
  simp only [Bool.and_eq_true, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, Arr9.getZ, and_assoc]

private lemma Arr9.sumZ_eq_finset {α : Type} (d : α) (a : Arr9 α) (f : ℤ → α → ℤ) :
    a.sumZ f = ∑ k ∈ I4, f k (a.getZ d k) := by
  rw [I4_eq]
  unfold Arr9.sumZ
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true, Arr9.getZ]
  ring

private lemma Poly3.allCoeff_eq_true_iff (P : Poly3) (f : ℤ → ℤ → ℤ → ℤ → Bool) :
    P.allCoeff f = true ↔ ∀ j1 ∈ I4, ∀ a1 ∈ I4, ∀ a2 ∈ I4, f j1 a1 a2 (P.coeff j1 a1 a2) = true := by
  unfold Poly3.allCoeff Poly3.coeff
  rw [Arr9.all_eq_true_iff Arr9.zero2]
  refine forall₂_congr fun j1 _ => ?_
  rw [Arr9.all_eq_true_iff Arr9.zero1]
  refine forall₂_congr fun a1 _ => ?_
  exact Arr9.all_eq_true_iff 0 _ _

private lemma Poly3.resSum_eq_finset (P : Poly3) (p q : ℕ) :
    P.resSum p q = ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
      if (j1 ≠ 0 ∨ a1 ≠ a2) ∧ j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) = 0 then
        |P.coeff j1 a1 a2| else 0 := by
  unfold Poly3.resSum Poly3.coeff
  rw [Arr9.sumZ_eq_finset Arr9.zero2]
  refine Finset.sum_congr rfl fun j1 _ => ?_
  rw [Arr9.sumZ_eq_finset Arr9.zero1]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  exact Arr9.sumZ_eq_finset 0 _ _

private lemma Poly3.coeff_eq_zero_of_inInterior {P : Poly3} (hP : P.inInterior = true)
    {j1 a1 a2 : ℤ} (h : ¬ (-3 ≤ j1 ∧ j1 ≤ 3 ∧ -3 ≤ a1 ∧ a1 ≤ 3 ∧ -3 ≤ a2 ∧ a2 ≤ 3)) :
    P.coeff j1 a1 a2 = 0 := by
  by_cases hm : j1 ∈ I4 ∧ a1 ∈ I4 ∧ a2 ∈ I4
  · rcases hm with ⟨hj1, ha1, ha2⟩
    unfold Poly3.inInterior at hP
    rw [Poly3.allCoeff_eq_true_iff] at hP
    have h1 := hP j1 hj1 a1 ha1 a2 ha2
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h0 | hin
    · exact h0
    · exfalso; exact h ⟨hin.1.1.1.1.1, hin.1.1.1.1.2, hin.1.1.1.2, hin.1.1.2, hin.1.2, hin.2⟩
  · exact Poly3.coeff_eq_zero_of_not_mem P (by tauto)

/-- Evaluation of a 3-variable Laurent polynomial at $(z_1, z_2, z_3) \in \mathbb{C}^3$. -/
noncomputable def Poly3.eval (P : Poly3) (z1 z2 z3 : ℂ) : ℂ :=
  ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
    (P.coeff j1 a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2

private lemma sum_I4_shift {g : ℤ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hg : ∀ k : ℤ, ¬ (-3 ≤ k ∧ k ≤ 3) → g k = 0)
    {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    ∑ k ∈ I4, g (k - d) * z ^ k = z ^ d * ∑ k ∈ I4, g k * z ^ k := by
  rw [I4_eq]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true]
  have hm5 : g (-5) = 0 := hg (-5) (by omega)
  have hm4 : g (-4) = 0 := hg (-4) (by omega)
  have hp4 : g 4 = 0 := hg 4 (by omega)
  have hp5 : g 5 = 0 := hg 5 (by omega)
  rcases hd with rfl | rfl | rfl
  · simp only [sub_neg_eq_add, Int.reduceAdd, hm4, hp4, hp5, zero_mul, add_zero, zero_add,
      zpow_neg, zpow_ofNat]
    field_simp
  · simp only [sub_zero, zpow_zero, one_mul]
  · simp only [Int.reduceSub, hm5, hm4, hp4, zero_mul, add_zero, zero_add,
      zpow_neg, zpow_ofNat]
    field_simp

private lemma eval_shift_term {P : Poly3} (hP : P.inInterior = true)
    {z1 z2 z3 : ℂ} (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) (hz3 : z3 ≠ 0)
    {dj1 da1 da2 : ℤ}
    (hd1 : dj1 = -1 ∨ dj1 = 0 ∨ dj1 = 1)
    (hd2 : da1 = -1 ∨ da1 = 0 ∨ da1 = 1)
    (hd3 : da2 = -1 ∨ da2 = 0 ∨ da2 = 1) :
    (∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
      (P.coeff (j1 - dj1) (a1 - da1) (a2 - da2) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) =
    (z1 ^ dj1 * z2 ^ da1 * z3 ^ da2) * P.eval z1 z2 z3 := by
  have hstep3 : ∀ j1 a1 : ℤ,
      ∑ a2 ∈ I4, (P.coeff (j1 - dj1) (a1 - da1) (a2 - da2) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2 =
      (z3 ^ da2 * ∑ a2 ∈ I4, (P.coeff (j1 - dj1) (a1 - da1) a2 : ℂ) * z3 ^ a2) *
        (z1 ^ j1 * z2 ^ a1) := by
    intro j1 a1
    have h1 := sum_I4_shift (g := fun k => (P.coeff (j1 - dj1) (a1 - da1) k : ℂ)) hz3
      (fun k hk => by
        rw [Poly3.coeff_eq_zero_of_inInterior hP (by tauto), Int.cast_zero]) hd3
    calc
      ∑ a2 ∈ I4, (P.coeff (j1 - dj1) (a1 - da1) (a2 - da2) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2
        = (∑ a2 ∈ I4, (P.coeff (j1 - dj1) (a1 - da1) (a2 - da2) : ℂ) * z3 ^ a2) *
            (z1 ^ j1 * z2 ^ a1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a2 _ => by ring
      _ = (z3 ^ da2 * ∑ a2 ∈ I4, (P.coeff (j1 - dj1) (a1 - da1) a2 : ℂ) * z3 ^ a2) *
            (z1 ^ j1 * z2 ^ a1) := by rw [h1]
  simp_rw [hstep3]
  have hstep2 : ∀ j1 : ℤ,
      ∑ a1 ∈ I4, (z3 ^ da2 * ∑ a2 ∈ I4, (P.coeff (j1 - dj1) (a1 - da1) a2 : ℂ) * z3 ^ a2) *
        (z1 ^ j1 * z2 ^ a1) =
      (z2 ^ da1 * z3 ^ da2 *
        ∑ a1 ∈ I4, (∑ a2 ∈ I4, (P.coeff (j1 - dj1) a1 a2 : ℂ) * z3 ^ a2) * z2 ^ a1) *
        z1 ^ j1 := by
    intro j1
    let g2 : ℤ → ℂ := fun k => ∑ a2 ∈ I4, (P.coeff (j1 - dj1) k a2 : ℂ) * z3 ^ a2
    have hg2 : ∀ k : ℤ, ¬ (-3 ≤ k ∧ k ≤ 3) → g2 k = 0 := by
      intro k hk
      dsimp [g2]
      refine Finset.sum_eq_zero fun a2 _ => ?_
      rw [Poly3.coeff_eq_zero_of_inInterior hP (by tauto), Int.cast_zero, zero_mul]
    have h2 := sum_I4_shift (g := g2) hz2 hg2 hd2
    calc
      ∑ a1 ∈ I4, (z3 ^ da2 * ∑ a2 ∈ I4, (P.coeff (j1 - dj1) (a1 - da1) a2 : ℂ) * z3 ^ a2) *
          (z1 ^ j1 * z2 ^ a1)
        = (z3 ^ da2 * ∑ a1 ∈ I4, g2 (a1 - da1) * z2 ^ a1) * z1 ^ j1 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a1 _ => by dsimp [g2]; ring
      _ = (z3 ^ da2 * (z2 ^ da1 * ∑ a1 ∈ I4, g2 a1 * z2 ^ a1)) * z1 ^ j1 := by rw [h2]
      _ = (z2 ^ da1 * z3 ^ da2 * ∑ a1 ∈ I4, g2 a1 * z2 ^ a1) * z1 ^ j1 := by ring
  simp_rw [hstep2]
  let g1 : ℤ → ℂ := fun k =>
    ∑ a1 ∈ I4, (∑ a2 ∈ I4, (P.coeff k a1 a2 : ℂ) * z3 ^ a2) * z2 ^ a1
  have hg1 : ∀ k : ℤ, ¬ (-3 ≤ k ∧ k ≤ 3) → g1 k = 0 := by
    intro k hk
    dsimp [g1]
    refine Finset.sum_eq_zero fun a1 _ => ?_
    rw [Finset.sum_eq_zero fun a2 _ => by
      rw [Poly3.coeff_eq_zero_of_inInterior hP (by tauto), Int.cast_zero, zero_mul], zero_mul]
  have h1 := sum_I4_shift (g := g1) hz1 hg1 hd1
  have hfinal : P.eval z1 z2 z3 = ∑ j1 ∈ I4, g1 j1 * z1 ^ j1 := by
    unfold Poly3.eval
    refine Finset.sum_congr rfl fun j1 _ => ?_
    dsimp [g1]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a2 _ => by ring
  calc
    ∑ j1 ∈ I4, (z2 ^ da1 * z3 ^ da2 * g1 (j1 - dj1)) * z1 ^ j1
      = (z2 ^ da1 * z3 ^ da2) * ∑ j1 ∈ I4, g1 (j1 - dj1) * z1 ^ j1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ => by ring
    _ = (z2 ^ da1 * z3 ^ da2) * (z1 ^ dj1 * ∑ j1 ∈ I4, g1 j1 * z1 ^ j1) := by rw [h1]
    _ = (z1 ^ dj1 * z2 ^ da1 * z3 ^ da2) * P.eval z1 z2 z3 := by rw [hfinal]; ring

lemma Poly3.eval_addConst (P : Poly3) (c : ℤ) (z1 z2 z3 : ℂ) :
    (P.addConst c).eval z1 z2 z3 = P.eval z1 z2 z3 + (c : ℂ) := by
  unfold Poly3.eval
  have hsplit : ∀ j1 ∈ I4, ∀ a1 ∈ I4, ∀ a2 ∈ I4,
      ((P.addConst c).coeff j1 a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2 =
      (P.coeff j1 a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2 +
      (if j1 = 0 ∧ a1 = 0 ∧ a2 = 0 then (c : ℂ) else 0) := by
    intro j1 hj1 a1 ha1 a2 ha2
    unfold Poly3.addConst
    rw [Poly3.coeff_mkBy _ hj1 ha1 ha2]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp only [Int.cast_add, zpow_zero, mul_one]
    · simp only [add_zero]
  have h1 : ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
      ((P.addConst c).coeff j1 a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2 =
      ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
        ((P.coeff j1 a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2 +
         if j1 = 0 ∧ a1 = 0 ∧ a2 = 0 then (c : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun a1 ha1 =>
      Finset.sum_congr rfl fun a2 ha2 => hsplit j1 hj1 a1 ha1 a2 ha2
  rw [h1]
  simp only [Finset.sum_add_distrib]
  congr 1
  have h0I : (0 : ℤ) ∈ I4 := by decide
  have hsum0 : ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
      (if j1 = 0 ∧ a1 = 0 ∧ a2 = 0 then (c : ℂ) else 0) = (c : ℂ) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [Finset.sum_eq_single (0 : ℤ)]
        · simp
        · intro a2 _ ha2; simp [ha2]
        · intro h; exact absurd h0I h
      · intro a1 _ ha1
        exact Finset.sum_eq_zero fun a2 _ => by simp [ha1]
      · intro h; exact absurd h0I h
    · intro j1 _ hj1
      exact Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => by simp [hj1]
    · intro h; exact absurd h0I h
  exact hsum0

lemma Poly3.eval_mulX {P : Poly3} (hP : P.inInterior = true)
    {z1 z2 z3 : ℂ} (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) (hz3 : z3 ≠ 0) :
    P.mulX.eval z1 z2 z3 = P.eval z1 z2 z3 *
      (20 + 9 * z1 + 9 * z1⁻¹ + 3 * z2 + 3 * z2⁻¹ + 3 * z3 + 3 * z3⁻¹ +
       3 * z1⁻¹ * z2⁻¹ + 3 * z1 * z2 + 3 * z1⁻¹ * z3⁻¹ + 3 * z1 * z3 +
       z2 * z3⁻¹ + z2⁻¹ * z3) := by
  unfold Poly3.eval
  have hrew : ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
      (P.mulX.coeff j1 a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2 =
      ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
        ((20 : ℂ) * ((P.coeff j1 a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (9 : ℂ) * ((P.coeff (j1 - 1) a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (9 : ℂ) * ((P.coeff (j1 + 1) a1 a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff j1 (a1 - 1) a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff j1 (a1 + 1) a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff j1 a1 (a2 - 1) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff j1 a1 (a2 + 1) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff (j1 + 1) (a1 + 1) a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff (j1 - 1) (a1 - 1) a2 : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff (j1 + 1) a1 (a2 + 1) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         (3 : ℂ) * ((P.coeff (j1 - 1) a1 (a2 - 1) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         ((P.coeff j1 (a1 - 1) (a2 + 1) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2) +
         ((P.coeff j1 (a1 + 1) (a2 - 1) : ℂ) * z1 ^ j1 * z2 ^ a1 * z3 ^ a2)) := by
    refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun a1 ha1 =>
      Finset.sum_congr rfl fun a2 ha2 => ?_
    unfold Poly3.mulX
    rw [Poly3.coeff_mkBy _ hj1 ha1 ha2]
    push_cast; ring
  rw [hrew]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsh := fun dj1 da1 da2 hd1 hd2 hd3 =>
    eval_shift_term hP hz1 hz2 hz3 (dj1 := dj1) (da1 := da1) (da2 := da2) hd1 hd2 hd3
  have t00 := hsh 0 0 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have t10 := hsh 1 0 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have tm10 := hsh (-1) 0 0 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have t01 := hsh 0 1 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  have t0m1 := hsh 0 (-1) 0 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
  have t001 := hsh 0 0 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have t00m1 := hsh 0 0 (-1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have tm1m1 := hsh (-1) (-1) 0 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
  have t11 := hsh 1 1 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  have tm10m1 := hsh (-1) 0 (-1) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have t101 := hsh 1 0 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have t01m1 := hsh 0 1 (-1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
  have t0m11 := hsh 0 (-1) 1 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
  simp only [sub_zero, sub_neg_eq_add, zpow_zero, zpow_one, zpow_neg_one] at t00 t10 tm10 t01 t0m1 t001 t00m1 tm1m1 t11 tm10m1 t101 t01m1 t0m11
  rw [t00, t10, tm10, t01, t0m1, t001, t00m1, tm1m1, t11, tm10m1, t101, t01m1, t0m11]
  ring

/-! ### 4. Certified Exact Horner Tables for $D_Q \cdot Q_4(\|T_{3,1,p,q}\|^2)$ -/

def D_Q : ℤ := 167772160000
def a0_Q : ℤ := 158293032960
def a1_Q : ℤ := 49192632320
def a2_Q : ℤ := -1241780224
def a3_Q : ℤ := 19182016
def a4_Q : ℤ := -112498

def P0_tbl : Poly3 :=
  (Poly3.mkBy fun _ _ _ => 0).addConst a4_Q

def P1_tbl : Poly3 := ⟨
  Arr9.zero2,
  Arr9.zero2,
  Arr9.zero2,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -337494, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, -337494, -1012482, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -337494, -112498, 0, 0, 0⟩,
    ⟨0, 0, 0, -337494, 16932056, -337494, 0, 0, 0⟩,
    ⟨0, 0, 0, -112498, -337494, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -1012482, -337494, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, -337494, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  Arr9.zero2,
  Arr9.zero2,
  Arr9.zero2
⟩

def P2_tbl : Poly3 := ⟨
  Arr9.zero2,
  Arr9.zero2,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -1012482, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, -2024964, -6074892, 0, 0, 0, 0⟩,
    ⟨0, 0, -1012482, -6074892, -9112338, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -2024964, -674988, 0, 0, 0⟩,
    ⟨0, 0, 0, -4049928, 37296408, -4049928, 0, 0, 0⟩,
    ⟨0, 0, -2024964, 37296408, 128088936, -6074892, 0, 0, 0⟩,
    ⟨0, 0, -674988, -4049928, -6074892, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -1012482, -674988, -112498, 0, 0⟩,
    ⟨0, 0, 0, -2024964, 37296408, 10632168, -674988, 0, 0⟩,
    ⟨0, 0, -1012482, 37296408, -929688632, 37296408, -1012482, 0, 0⟩,
    ⟨0, 0, -674988, 10632168, 37296408, -2024964, 0, 0, 0⟩,
    ⟨0, 0, -112498, -674988, -1012482, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -6074892, -4049928, -674988, 0, 0⟩,
    ⟨0, 0, 0, -6074892, 128088936, 37296408, -2024964, 0, 0⟩,
    ⟨0, 0, 0, -4049928, 37296408, -4049928, 0, 0, 0⟩,
    ⟨0, 0, 0, -674988, -2024964, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -9112338, -6074892, -1012482, 0, 0⟩,
    ⟨0, 0, 0, 0, -6074892, -2024964, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, -1012482, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  Arr9.zero2,
  Arr9.zero2
⟩

def P3_tbl : Poly3 := ⟨
  Arr9.zero2,
  ⟨
    Arr9.zero1,
    ⟨0, 0, 0, 0, -3037446, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, -9112338, -27337014, 0, 0, 0, 0⟩,
    ⟨0, 0, -9112338, -54674028, -82011042, 0, 0, 0, 0⟩,
    ⟨0, -3037446, -27337014, -82011042, -82011042, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    ⟨0, 0, 0, 0, -9112338, -3037446, 0, 0, 0⟩,
    ⟨0, 0, 0, -27337014, 51140304, -27337014, 0, 0, 0⟩,
    ⟨0, 0, -27337014, 108355500, 543762612, -82011042, 0, 0, 0⟩,
    ⟨0, -9112338, 51140304, 543762612, 897654960, -82011042, 0, 0, 0⟩,
    ⟨0, -3037446, -27337014, -82011042, -82011042, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    ⟨0, 0, 0, 0, -9112338, -6074892, -1012482, 0, 0⟩,
    ⟨0, 0, 0, -27337014, 156954636, 28018644, -9112338, 0, 0⟩,
    ⟨0, 0, -27337014, 326059056, -1348846158, 326059056, -27337014, 0, 0⟩,
    ⟨0, -9112338, 156954636, -1348846158, -5520871674, 543762612, -27337014, 0, 0⟩,
    ⟨0, -6074892, 28018644, 326059056, 543762612, -54674028, 0, 0, 0⟩,
    ⟨0, -1012482, -9112338, -27337014, -27337014, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    ⟨0, 0, 0, 0, -3037446, -3037446, -1012482, -112498, 0⟩,
    ⟨0, 0, 0, -9112338, 51140304, 28018644, 282352, -1012482, 0⟩,
    ⟨0, 0, -9112338, 108355500, -1348846158, -350599434, 28018644, -3037446, 0⟩,
    ⟨0, -3037446, 51140304, -1348846158, 33820838656, -1348846158, 51140304, -3037446, 0⟩,
    ⟨0, -3037446, 28018644, -350599434, -1348846158, 108355500, -9112338, 0, 0⟩,
    ⟨0, -1012482, 282352, 28018644, 51140304, -9112338, 0, 0, 0⟩,
    ⟨0, -112498, -1012482, -3037446, -3037446, 0, 0, 0, 0⟩,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -27337014, -27337014, -9112338, -1012482, 0⟩,
    ⟨0, 0, 0, -54674028, 543762612, 326059056, 28018644, -6074892, 0⟩,
    ⟨0, 0, -27337014, 543762612, -5520871674, -1348846158, 156954636, -9112338, 0⟩,
    ⟨0, 0, -27337014, 326059056, -1348846158, 326059056, -27337014, 0, 0⟩,
    ⟨0, 0, -9112338, 28018644, 156954636, -27337014, 0, 0, 0⟩,
    ⟨0, 0, -1012482, -6074892, -9112338, 0, 0, 0, 0⟩,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -82011042, -82011042, -27337014, -3037446, 0⟩,
    ⟨0, 0, 0, -82011042, 897654960, 543762612, 51140304, -9112338, 0⟩,
    ⟨0, 0, 0, -82011042, 543762612, 108355500, -27337014, 0, 0⟩,
    ⟨0, 0, 0, -27337014, 51140304, -27337014, 0, 0, 0⟩,
    ⟨0, 0, 0, -3037446, -9112338, 0, 0, 0, 0⟩,
    Arr9.zero1
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -82011042, -82011042, -27337014, -3037446, 0⟩,
    ⟨0, 0, 0, 0, -82011042, -54674028, -9112338, 0, 0⟩,
    ⟨0, 0, 0, 0, -27337014, -9112338, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, -3037446, 0, 0, 0, 0⟩,
    Arr9.zero1
  ⟩,
  Arr9.zero2
⟩

def P4_tbl : Poly3 := ⟨
  ⟨
    ⟨0, 0, 0, 0, -9112338, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, -36449352, -109348056, 0, 0, 0, 0⟩,
    ⟨0, 0, -54674028, -328044168, -492066252, 0, 0, 0, 0⟩,
    ⟨0, -36449352, -328044168, -984132504, -984132504, 0, 0, 0, 0⟩,
    ⟨-9112338, -109348056, -492066252, -984132504, -738099378, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    ⟨0, 0, 0, 0, -36449352, -12149784, 0, 0, 0⟩,
    ⟨0, 0, 0, -145797408, -89574768, -145797408, 0, 0, 0⟩,
    ⟨0, 0, -218696112, -207975384, 1125642744, -656088336, 0, 0, 0⟩,
    ⟨0, -145797408, -207975384, 2542880304, 5126497128, -1312176672, 0, 0, 0⟩,
    ⟨-36449352, -89574768, 1125642744, 5126497128, 5454541296, -984132504, 0, 0, 0⟩,
    ⟨-12149784, -145797408, -656088336, -1312176672, -984132504, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    ⟨0, 0, 0, 0, -54674028, -36449352, -6074892, 0, 0⟩,
    ⟨0, 0, 0, -218696112, 278015976, -101724552, -72898704, 0, 0⟩,
    ⟨0, 0, -328044168, 1016294688, -264320424, 1016294688, -328044168, 0, 0⟩,
    ⟨0, -218696112, 1016294688, -337341528, -14391088776, 4798452960, -656088336, 0, 0⟩,
    ⟨-54674028, 278015976, -264320424, -14391088776, -27095848488, 5126497128, -492066252, 0, 0⟩,
    ⟨-36449352, -101724552, 1016294688, 4798452960, 5126497128, -984132504, 0, 0, 0⟩,
    ⟨-6074892, -72898704, -328044168, -656088336, -492066252, 0, 0, 0, 0⟩,
    Arr9.zero1,
    Arr9.zero1
  ⟩,
  ⟨
    ⟨0, 0, 0, 0, -36449352, -36449352, -12149784, -1349976, 0⟩,
    ⟨0, 0, 0, -145797408, 278015976, 88145712, -55507800, -16199712, 0⟩,
    ⟨0, 0, -218696112, 1016294688, -3764058840, -286514376, 144368352, -72898704, 0⟩,
    ⟨0, -145797408, 1016294688, -7728708672, 51210305712, -7728708672, 1016294688, -145797408, 0⟩,
    ⟨-36449352, 278015976, -3764058840, 51210305712, 193040124624, -14391088776, 1125642744, -109348056, 0⟩,
    ⟨-36449352, 88145712, -286514376, -7728708672, -14391088776, 2542880304, -328044168, 0, 0⟩,
    ⟨-12149784, -55507800, 144368352, 1016294688, 1125642744, -328044168, 0, 0, 0⟩,
    ⟨-1349976, -16199712, -72898704, -145797408, -109348056, 0, 0, 0, 0⟩,
    Arr9.zero1
  ⟩,
  ⟨
    ⟨0, 0, 0, 0, -9112338, -12149784, -6074892, -1349976, -112498⟩,
    ⟨0, 0, 0, -36449352, -89574768, -101724552, -55507800, -14117392, -1349976⟩,
    ⟨0, 0, -54674028, -207975384, -264320424, -286514376, -185013032, -55507800, -6074892⟩,
    ⟨0, -36449352, -207975384, -337341528, 51210305712, 16828265168, -286514376, -101724552, -12149784⟩,
    ⟨-9112338, -89574768, -264320424, 51210305712, 702260609288, 51210305712, -264320424, -89574768, -9112338⟩,
    ⟨-12149784, -101724552, -286514376, 16828265168, 51210305712, -337341528, -207975384, -36449352, 0⟩,
    ⟨-6074892, -55507800, -185013032, -286514376, -264320424, -207975384, -54674028, 0, 0⟩,
    ⟨-1349976, -14117392, -55507800, -101724552, -89574768, -36449352, 0, 0, 0⟩,
    ⟨-112498, -1349976, -6074892, -12149784, -9112338, 0, 0, 0, 0⟩
  ⟩,
  ⟨
    Arr9.zero1,
    ⟨0, 0, 0, 0, -109348056, -145797408, -72898704, -16199712, -1349976⟩,
    ⟨0, 0, 0, -328044168, 1125642744, 1016294688, 144368352, -55507800, -12149784⟩,
    ⟨0, 0, -328044168, 2542880304, -14391088776, -7728708672, -286514376, 88145712, -36449352⟩,
    ⟨0, -109348056, 1125642744, -14391088776, 193040124624, 51210305712, -3764058840, 278015976, -36449352⟩,
    ⟨0, -145797408, 1016294688, -7728708672, 51210305712, -7728708672, 1016294688, -145797408, 0⟩,
    ⟨0, -72898704, 144368352, -286514376, -3764058840, 1016294688, -218696112, 0, 0⟩,
    ⟨0, -16199712, -55507800, 88145712, 278015976, -145797408, 0, 0, 0⟩,
    ⟨0, -1349976, -12149784, -36449352, -36449352, 0, 0, 0, 0⟩
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -492066252, -656088336, -328044168, -72898704, -6074892⟩,
    ⟨0, 0, 0, -984132504, 5126497128, 4798452960, 1016294688, -101724552, -36449352⟩,
    ⟨0, 0, -492066252, 5126497128, -27095848488, -14391088776, -264320424, 278015976, -54674028⟩,
    ⟨0, 0, -656088336, 4798452960, -14391088776, -337341528, 1016294688, -218696112, 0⟩,
    ⟨0, 0, -328044168, 1016294688, -264320424, 1016294688, -328044168, 0, 0⟩,
    ⟨0, 0, -72898704, -101724552, 278015976, -218696112, 0, 0, 0⟩,
    ⟨0, 0, -6074892, -36449352, -54674028, 0, 0, 0, 0⟩
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -984132504, -1312176672, -656088336, -145797408, -12149784⟩,
    ⟨0, 0, 0, -984132504, 5454541296, 5126497128, 1125642744, -89574768, -36449352⟩,
    ⟨0, 0, 0, -1312176672, 5126497128, 2542880304, -207975384, -145797408, 0⟩,
    ⟨0, 0, 0, -656088336, 1125642744, -207975384, -218696112, 0, 0⟩,
    ⟨0, 0, 0, -145797408, -89574768, -145797408, 0, 0, 0⟩,
    ⟨0, 0, 0, -12149784, -36449352, 0, 0, 0, 0⟩
  ⟩,
  ⟨
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    Arr9.zero1,
    ⟨0, 0, 0, 0, -738099378, -984132504, -492066252, -109348056, -9112338⟩,
    ⟨0, 0, 0, 0, -984132504, -984132504, -328044168, -36449352, 0⟩,
    ⟨0, 0, 0, 0, -492066252, -328044168, -54674028, 0, 0⟩,
    ⟨0, 0, 0, 0, -109348056, -36449352, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, -9112338, 0, 0, 0, 0⟩
  ⟩
⟩

private theorem check_P1 : P1_tbl = P0_tbl.mulX.addConst a3_Q := by decide
private theorem check_P2 : P2_tbl = P1_tbl.mulX.addConst a2_Q := by decide
private theorem check_P3 : P3_tbl = P2_tbl.mulX.addConst a1_Q := by decide
private theorem check_P4 : P4_tbl = P3_tbl.mulX.addConst a0_Q := by decide

private theorem check_int0 : P0_tbl.inInterior = true := by decide
private theorem check_int1 : P1_tbl.inInterior = true := by decide
private theorem check_int2 : P2_tbl.inInterior = true := by decide
private theorem check_int3 : P3_tbl.inInterior = true := by decide

private theorem check_P4_support :
    P4_tbl.allCoeff (fun j1 a1 a2 v =>
      v == 0 || decide (j1.natAbs + (a1 - a2).natAbs ≤ 8)) = true := by decide

private theorem check_P4_diag :
    P4_tbl.coeff 0 (-4) (-4) = 0 ∧ P4_tbl.coeff 0 (-3) (-3) = 0 ∧
    P4_tbl.coeff 0 (-2) (-2) = -54674028 ∧ P4_tbl.coeff 0 (-1) (-1) = -337341528 ∧
    P4_tbl.coeff 0 0 0 = 702260609288 ∧
    P4_tbl.coeff 0 1 1 = -337341528 ∧ P4_tbl.coeff 0 2 2 = -54674028 ∧
    P4_tbl.coeff 0 3 3 = 0 ∧ P4_tbl.coeff 0 4 4 = 0 := by decide

/-- Clean integer ceiling on the $\mathbb{T}^2$ constant term $C_0(\varphi_1 + \varphi_2)$
scaled by $D_Q = 10000 \cdot 64^4$. -/
def c0MaxInt : ℤ := 702890310932

def checkPairQ4 (p q tnum : ℕ) : Bool :=
  let v := 50 * (c0MaxInt + P4_tbl.resSum p q) - 6 * 31 * D_Q
  decide (v ≤ 0 ∨ v * v * 200 ≤ 4 * (tnum : ℤ) * (31 * D_Q) * (31 * D_Q))

private theorem check_small_10_pairs :
    checkPairQ4 1 5 29 = true ∧ checkPairQ4 1 6 29 = true ∧ checkPairQ4 1 7 29 = true ∧
    checkPairQ4 2 5 29 = true ∧ checkPairQ4 3 4 29 = true ∧ checkPairQ4 3 5 29 = true ∧
    checkPairQ4 3 1 43 = true ∧ checkPairQ4 3 2 43 = true ∧
    checkPairQ4 4 1 43 = true ∧ checkPairQ4 4 3 43 = true := by decide

/-! ### 5. Exact Integral of $Q_4(\|T_{3,1,p,q}\|^2)$ and Proof of Lemma 3A -/

private lemma norm_sq_Tparam_31_eq (p q : ℕ) (φ₁ φ₂ θ : ℝ) :
    let z1 : ℂ := Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I)
    let z2 : ℂ := Complex.exp (((p : ℂ) * (θ : ℂ) + (φ₁ : ℂ)) * Complex.I)
    let z3 : ℂ := Complex.exp ((-(p : ℂ) * (θ : ℂ) + (φ₂ : ℂ)) * Complex.I)
    ((‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2 : ℝ) : ℂ) =
      20 + 9 * z1 + 9 * z1⁻¹ + 3 * z2 + 3 * z2⁻¹ + 3 * z3 + 3 * z3⁻¹ +
      3 * z1⁻¹ * z2⁻¹ + 3 * z1 * z2 + 3 * z1⁻¹ * z3⁻¹ + 3 * z1 * z3 +
      z2 * z3⁻¹ + z2⁻¹ * z3 := by
  intro z1 z2 z3
  have hz1_inv : starRingEnd ℂ z1 = z1⁻¹ := by
    dsimp [z1]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp [mul_comm]
  have hz2_inv : starRingEnd ℂ z2 = z2⁻¹ := by
    dsimp [z2]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp
  have hz3_inv : starRingEnd ℂ z3 = z3⁻¹ := by
    dsimp [z3]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp
  have hT : Tparam 3 1 p q φ₁ φ₂ θ = 3 + 3 * z1⁻¹ + z2 + z3 := by
    unfold Tparam
    dsimp [z1, z2, z3]
    rw [← Complex.exp_neg]
    have h2 : Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((p : ℂ) * (θ : ℂ) + (φ₁ : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.exp (-(p : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((-(p : ℂ) * (θ : ℂ) + (φ₂ : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h1 : -((q : ℂ) * (θ : ℂ) * Complex.I) = -(q : ℂ) * (θ : ℂ) * Complex.I := by ring
    simp only [inv_one, one_mul, h1, h2, h3]
    ring
  have hTbar : starRingEnd ℂ (Tparam 3 1 p q φ₁ φ₂ θ) = 3 + 3 * z1 + z2⁻¹ + z3⁻¹ := by
    rw [hT]
    simp only [map_add, map_mul, map_inv₀, map_ofNat, hz1_inv, hz2_inv, hz3_inv, inv_inv]
  have hz1_ne : z1 ≠ 0 := Complex.exp_ne_zero _
  have hz2_ne : z2 ≠ 0 := Complex.exp_ne_zero _
  have hz3_ne : z3 ≠ 0 := Complex.exp_ne_zero _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hTbar, hT]
  field_simp
  ring

private lemma Q4_Tparam_31_eq_P4 (p q : ℕ) (φ₁ φ₂ θ : ℝ) :
    ((D_Q : ℂ) * (Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2) : ℂ)) =
      P4_tbl.eval
        (Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I))
        (Complex.exp (((p : ℂ) * (θ : ℂ) + (φ₁ : ℂ)) * Complex.I))
        (Complex.exp ((-(p : ℂ) * (θ : ℂ) + (φ₂ : ℂ)) * Complex.I)) := by
  set z1 : ℂ := Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I)
  set z2 : ℂ := Complex.exp (((p : ℂ) * (θ : ℂ) + (φ₁ : ℂ)) * Complex.I)
  set z3 : ℂ := Complex.exp ((-(p : ℂ) * (θ : ℂ) + (φ₂ : ℂ)) * Complex.I)
  have hz1 : z1 ≠ 0 := Complex.exp_ne_zero _
  have hz2 : z2 ≠ 0 := Complex.exp_ne_zero _
  have hz3 : z3 ≠ 0 := Complex.exp_ne_zero _
  set X : ℂ := ((‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2 : ℝ) : ℂ)
  have hX : X = 20 + 9 * z1 + 9 * z1⁻¹ + 3 * z2 + 3 * z2⁻¹ + 3 * z3 + 3 * z3⁻¹ +
      3 * z1⁻¹ * z2⁻¹ + 3 * z1 * z2 + 3 * z1⁻¹ * z3⁻¹ + 3 * z1 * z3 +
      z2 * z3⁻¹ + z2⁻¹ * z3 := norm_sq_Tparam_31_eq p q φ₁ φ₂ θ
  have h0 : P0_tbl.eval z1 z2 z3 = (a4_Q : ℂ) := by
    unfold P0_tbl
    rw [Poly3.eval_addConst]
    have hzero : (Poly3.mkBy fun _ _ _ => 0).eval z1 z2 z3 = 0 := by
      unfold Poly3.eval
      refine Finset.sum_eq_zero fun j1 hj1 => Finset.sum_eq_zero fun a1 ha1 =>
        Finset.sum_eq_zero fun a2 ha2 => ?_
      rw [Poly3.coeff_mkBy _ hj1 ha1 ha2]; simp
    rw [hzero, zero_add]
  have h1 : P1_tbl.eval z1 z2 z3 = P0_tbl.eval z1 z2 z3 * X + (a3_Q : ℂ) := by
    rw [check_P1, Poly3.eval_addConst, Poly3.eval_mulX check_int0 hz1 hz2 hz3, ← hX]
  have h2 : P2_tbl.eval z1 z2 z3 = P1_tbl.eval z1 z2 z3 * X + (a2_Q : ℂ) := by
    rw [check_P2, Poly3.eval_addConst, Poly3.eval_mulX check_int1 hz1 hz2 hz3, ← hX]
  have h3 : P3_tbl.eval z1 z2 z3 = P2_tbl.eval z1 z2 z3 * X + (a1_Q : ℂ) := by
    rw [check_P3, Poly3.eval_addConst, Poly3.eval_mulX check_int2 hz1 hz2 hz3, ← hX]
  have h4 : P4_tbl.eval z1 z2 z3 = P3_tbl.eval z1 z2 z3 * X + (a0_Q : ℂ) := by
    rw [check_P4, Poly3.eval_addConst, Poly3.eval_mulX check_int3 hz1 hz2 hz3, ← hX]
  rw [h4, h3, h2, h1, h0]
  unfold Q4 D_Q a0_Q a1_Q a2_Q a3_Q a4_Q
  dsimp [X]
  push_cast
  ring

private lemma diag_part_le_c0MaxInt (φ₁ φ₂ : ℝ) :
    (∑ a ∈ I4, (P4_tbl.coeff 0 a a : ℂ) *
      Complex.exp (((a : ℂ) * (φ₁ : ℂ) + (a : ℂ) * (φ₂ : ℂ)) * Complex.I)).re ≤
      (c0MaxInt : ℝ) := by
  rw [I4_eq]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true]
  rcases check_P4_diag with ⟨hm4, hm3, hm2, hm1, hz0, hp1, hp2, hp3, hp4⟩
  rw [hm4, hm3, hm2, hm1, hz0, hp1, hp2, hp3, hp4]
  simp only [Int.cast_zero, zero_mul, zero_add, add_zero, Complex.exp_zero, mul_one]
  set ψ : ℝ := φ₁ + φ₂
  have hpair : ∀ (k : ℤ) (c : ℤ),
      ((c : ℂ) * Complex.exp (((-k : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I) +
       (c : ℂ) * Complex.exp (((k : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((k : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I)).re =
      2 * (c : ℝ) * Real.cos ((k : ℝ) * ψ) := by
    intro k c
    have ha : ((-k : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I =
        (((-(k : ℝ) * ψ : ℝ) : ℂ)) * Complex.I := by dsimp [ψ]; push_cast; ring
    have hb : ((k : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((k : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I =
        ((((k : ℝ) * ψ : ℝ) : ℂ)) * Complex.I := by dsimp [ψ]; push_cast; ring
    rw [ha, hb]
    simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, neg_mul, Real.cos_neg]
    ring
  have h1 := hpair 1 (-337341528)
  have h2 := hpair 2 (-54674028)
  have hsum_re :
      (((-54674028 : ℤ) : ℂ) * Complex.exp ((((-2 : ℤ) : ℂ) * (φ₁ : ℂ) + ((-2 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I) +
       (((-337341528 : ℤ) : ℂ) * Complex.exp ((((-1 : ℤ) : ℂ) * (φ₁ : ℂ) + ((-1 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I) +
        (((702260609288 : ℤ) : ℂ) +
         (((-337341528 : ℤ) : ℂ) * Complex.exp ((((1 : ℤ) : ℂ) * (φ₁ : ℂ) + ((1 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I) +
          ((-54674028 : ℤ) : ℂ) * Complex.exp ((((2 : ℤ) : ℂ) * (φ₁ : ℂ) + ((2 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I))))).re =
      (702260609288 : ℝ) +
      2 * (-337341528 : ℝ) * Real.cos (1 * ψ) +
      2 * (-54674028 : ℝ) * Real.cos (2 * ψ) := by
    have ha1 : (((-1 : ℤ) : ℂ) * (φ₁ : ℂ) + ((-1 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I =
        ((-1 : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I := by ring
    have hb1 : (((1 : ℤ) : ℂ) * (φ₁ : ℂ) + ((1 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I =
        ((1 : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((1 : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I := by ring
    have ha2 : (((-2 : ℤ) : ℂ) * (φ₁ : ℂ) + ((-2 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I =
        ((-2 : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((-2 : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I := by ring
    have hb2 : (((2 : ℤ) : ℂ) * (φ₁ : ℂ) + ((2 : ℤ) : ℂ) * (φ₂ : ℂ)) * Complex.I =
        ((2 : ℤ) : ℂ) * (φ₁ : ℂ) * Complex.I + ((2 : ℤ) : ℂ) * (φ₂ : ℂ) * Complex.I := by ring
    rw [ha1, hb1, ha2, hb2]
    simp only [Complex.add_re, Complex.intCast_re] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    linarith
  rw [hsum_re]
  have hcos2 : Real.cos (2 * ψ) = 2 * Real.cos ψ ^ 2 - 1 := Real.cos_two_mul ψ
  rw [one_mul, hcos2]
  unfold c0MaxInt
  push_cast
  nlinarith [sq_nonneg ((437392224 : ℝ) * Real.cos ψ + 674683056)]

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] {E : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (S : Finset ι) {g : ι → ℝ → E} (hg : ∀ i ∈ S, Continuous (g i)) :
    Continuous (fun θ : ℝ => ∑ i ∈ S, g i θ) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun θ : ℝ => ∑ i ∈ insert a s, g i θ) = fun θ => g a θ + ∑ i ∈ s, g i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {g : ι → ℝ → E} {a b : ℝ}
    (hg : ∀ i ∈ S, Continuous (g i)) :
    ∫ θ in a..b, (∑ i ∈ S, g i θ) = ∑ i ∈ S, ∫ θ in a..b, g i θ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun θ : ℝ => ∑ i ∈ insert x s, g i θ) = fun θ => g x θ + ∑ i ∈ s, g i θ := by
      ext θ; exact Finset.sum_insert hx
    have hscont : Continuous (fun θ : ℝ => ∑ i ∈ s, g i θ) :=
      continuous_sum_finset s fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [hfun, intervalIntegral.integral_add
      ((hg x (Finset.mem_insert_self x s)).intervalIntegrable a b)
      (hscont.intervalIntegrable a b),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert hx]

/-- Master $L^1$ bound from $Q_4$: for any $p, q \in \mathbb{N}$ and $\varphi_1, \varphi_2 \in \mathbb{R}$,
$$L^1(T_{3,1,p,q}(\varphi_1, \varphi_2)) \le \frac{c_{0,\max} + \mathrm{resSum}(P_4, p, q)}{D_Q}.$$ -/
theorem L1_Tparam_31_le_Q4 (p q : ℕ) (φ₁ φ₂ : ℝ) :
    L1_Tparam 3 1 p q φ₁ φ₂ ≤
      ((c0MaxInt : ℝ) + (P4_tbl.resSum p q : ℝ)) / (D_Q : ℝ) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hDQ_pos : (0 : ℝ) < (D_Q : ℝ) := by unfold D_Q; norm_num
  have hle_Q4 : L1_Tparam 3 1 p q φ₁ φ₂ ≤
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2) := by
    unfold L1_Tparam
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcontT := continuous_Tparam 3 1 p q φ₁ φ₂
    have hcontQ : Continuous (fun θ : ℝ => Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2)) := by
      unfold Q4
      have hsq : Continuous (fun θ : ℝ => ‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2 / 64) :=
        (hcontT.norm.pow 2).div_const 64
      exact ((((continuous_const.add (continuous_const.mul hsq)).add
        (continuous_const.mul (hsq.pow 2))).add
        (continuous_const.mul (hsq.pow 3))).add
        (continuous_const.mul (hsq.pow 4)))
    refine intervalIntegral.integral_mono_on (le_of_lt hpi)
      (hcontT.norm.intervalIntegrable _ _) (hcontQ.intervalIntegrable _ _) ?_
    intro θ _
    exact norm_le_Q4_sq (norm_Tparam_31_le_eight p q φ₁ φ₂ θ)
  refine hle_Q4.trans ?_
  rw [le_div_iff₀ hDQ_pos]
  let z1 : ℝ → ℂ := fun θ => Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I)
  let z2 : ℝ → ℂ := fun θ => Complex.exp (((p : ℂ) * (θ : ℂ) + (φ₁ : ℂ)) * Complex.I)
  let z3 : ℝ → ℂ := fun θ => Complex.exp ((-(p : ℂ) * (θ : ℂ) + (φ₂ : ℂ)) * Complex.I)
  have hterm : ∀ (j1 a1 a2 : ℤ) (θ : ℝ),
      (P4_tbl.coeff j1 a1 a2 : ℂ) * (z1 θ) ^ j1 * (z2 θ) ^ a1 * (z3 θ) ^ a2 =
      ((P4_tbl.coeff j1 a1 a2 : ℂ) *
        Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)) *
        Complex.exp (((j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro j1 a1 a2 θ
    dsimp [z1, z2, z3]
    rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    rw [mul_assoc (P4_tbl.coeff j1 a1 a2 : ℂ) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    rw [mul_assoc (P4_tbl.coeff j1 a1 a2 : ℂ) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    rw [mul_assoc (P4_tbl.coeff j1 a1 a2 : ℂ) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint_term : ∀ j1 a1 a2 : ℤ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (P4_tbl.coeff j1 a1 a2 : ℂ) * (z1 θ) ^ j1 * (z2 θ) ^ a1 * (z3 θ) ^ a2 =
      if j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) = 0 then
        (P4_tbl.coeff j1 a1 a2 : ℂ) *
          Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)
      else 0 := by
    intro j1 a1 a2
    have hfun : (fun θ : ℝ => (P4_tbl.coeff j1 a1 a2 : ℂ) * (z1 θ) ^ j1 * (z2 θ) ^ a1 * (z3 θ) ^ a2) =
        fun θ : ℝ => ((P4_tbl.coeff j1 a1 a2 : ℂ) *
          Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)) *
          Complex.exp (((j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
      funext (hterm j1 a1 a2)
    rw [hfun, intervalIntegral.integral_const_mul, JumpRadii.integral_exp_int_mul_I]
    split_ifs with h0
    · have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast; field_simp
    · ring
  have hcont_term : ∀ j1 a1 a2 : ℤ,
      Continuous (fun θ : ℝ => (P4_tbl.coeff j1 a1 a2 : ℂ) * (z1 θ) ^ j1 * (z2 θ) ^ a1 * (z3 θ) ^ a2) := by
    intro j1 a1 a2
    have hfun : (fun θ : ℝ => (P4_tbl.coeff j1 a1 a2 : ℂ) * (z1 θ) ^ j1 * (z2 θ) ^ a1 * (z3 θ) ^ a2) =
        fun θ : ℝ => ((P4_tbl.coeff j1 a1 a2 : ℂ) *
          Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)) *
          Complex.exp (((j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
      funext (hterm j1 a1 a2)
    rw [hfun]
    exact continuous_const.mul (JumpRadii.continuous_exp_int_mul_I _)
  have hint_C : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((D_Q : ℂ) * (Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2) : ℂ)) =
      ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
        if j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) = 0 then
          (P4_tbl.coeff j1 a1 a2 : ℂ) *
            Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)
        else 0 := by
    have hfun : (fun θ : ℝ => ((D_Q : ℂ) * (Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2) : ℂ))) =
        fun θ => P4_tbl.eval (z1 θ) (z2 θ) (z3 θ) := funext fun θ => Q4_Tparam_31_eq_P4 p q φ₁ φ₂ θ
    rw [hfun]
    unfold Poly3.eval
    rw [integral_sum_finset I4 fun j1 _ =>
      continuous_sum_finset I4 fun a1 _ => continuous_sum_finset I4 fun a2 _ => hcont_term j1 a1 a2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [integral_sum_finset I4 fun a1 _ => continuous_sum_finset I4 fun a2 _ => hcont_term j1 a1 a2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [integral_sum_finset I4 fun a2 _ => hcont_term j1 a1 a2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => hint_term j1 a1 a2
  have hLHS_re : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((D_Q : ℂ) * (Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2) : ℂ))).re =
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2)) *
        (D_Q : ℝ) := by
    have hpull : (fun θ : ℝ => ((D_Q : ℂ) * (Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2) : ℂ))) =
        fun θ => (((D_Q : ℝ) * Q4 (‖Tparam 3 1 p q φ₁ φ₂ θ‖ ^ 2) : ℝ) : ℂ) := by
      ext θ; push_cast; rfl
    rw [hpull, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      intervalIntegral.integral_const_mul]
    ring
  rw [← hLHS_re, hint_C]
  -- Split RHS into diagonal (j1 = 0 ∧ a1 = a2) and off-diagonal (j1 ≠ 0 ∨ a1 ≠ a2)
  have hsplit :
      (∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
        if j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) = 0 then
          (P4_tbl.coeff j1 a1 a2 : ℂ) *
            Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)
        else 0) =
      (∑ a ∈ I4, (P4_tbl.coeff 0 a a : ℂ) *
        Complex.exp (((a : ℂ) * (φ₁ : ℂ) + (a : ℂ) * (φ₂ : ℂ)) * Complex.I)) +
      (∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
        if (j1 ≠ 0 ∨ a1 ≠ a2) ∧ j1 * (q : ℤ) + (a1 - a2) * (p : ℤ) = 0 then
          (P4_tbl.coeff j1 a1 a2 : ℂ) *
            Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)
        else 0) := by
    have hdiag :
        ∑ a ∈ I4, (P4_tbl.coeff 0 a a : ℂ) *
          Complex.exp (((a : ℂ) * (φ₁ : ℂ) + (a : ℂ) * (φ₂ : ℂ)) * Complex.I) =
        ∑ j1 ∈ I4, ∑ a1 ∈ I4, ∑ a2 ∈ I4,
          if j1 = 0 ∧ a1 = a2 then
            (P4_tbl.coeff j1 a1 a2 : ℂ) *
              Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)
          else 0 := by
      have h0I : (0 : ℤ) ∈ I4 := by decide
      symm
      rw [Finset.sum_eq_single (0 : ℤ)]
      · refine Finset.sum_congr rfl fun a1 ha1 => ?_
        rw [Finset.sum_eq_single a1]
        · simp
        · intro a2 _ ha2; simp [Ne.symm ha2]
        · intro h; exact absurd ha1 h
      · intro j1 _ hj1
        exact Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => by simp [hj1]
      · intro h; exact absurd h0I h
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    by_cases h0 : j1 = 0 ∧ a1 = a2
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · have hnot : j1 ≠ 0 ∨ a1 ≠ a2 := by tauto
      simp only [h0, hnot, true_and, ↓reduceIte, zero_add]
  rw [hsplit, Complex.add_re]
  refine add_le_add (diag_part_le_c0MaxInt φ₁ φ₂) ?_
  rw [Poly3.resSum_eq_finset]
  simp only [Complex.re_sum, Int.cast_sum]
  refine Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun a1 _ => Finset.sum_le_sum fun a2 _ => ?_
  split_ifs with h
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_intCast]
    have hexp : ‖Complex.exp (((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I)‖ = 1 := by
      have : ((a1 : ℂ) * (φ₁ : ℂ) + (a2 : ℂ) * (φ₂ : ℂ)) * Complex.I =
          ((((a1 : ℝ) * φ₁ + (a2 : ℝ) * φ₂ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    exact_mod_cast le_refl (|P4_tbl.coeff j1 a1 a2|)
  · simp

private lemma resSum_eq_zero_of_large {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hlarge : 4 < p ∨ 8 < p + q) :
    P4_tbl.resSum p q = 0 := by
  rw [Poly3.resSum_eq_finset]
  refine Finset.sum_eq_zero fun j1 hj1 => Finset.sum_eq_zero fun a1 ha1 =>
    Finset.sum_eq_zero fun a2 ha2 => ?_
  split_ifs with h
  · rcases h with ⟨hne, heq⟩
    by_cases hv : P4_tbl.coeff j1 a1 a2 = 0
    · simp [hv]
    · exfalso
      have hsupp := (Poly3.allCoeff_eq_true_iff P4_tbl _).mp check_P4_support j1 hj1 a1 ha1 a2 ha2
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsupp
      have hle8 : j1.natAbs + (a1 - a2).natAbs ≤ 8 := hsupp.resolve_left hv
      have hj1_le4 : j1.natAbs ≤ 4 := by
        unfold I4 at hj1; simp only [Finset.mem_Icc] at hj1; omega
      set j2 : ℤ := a1 - a2
      have heq' : j1 * (q : ℤ) = -j2 * (p : ℤ) := by linarith
      have habs : j1.natAbs * q = j2.natAbs * p := by
        have h1 := congr_arg Int.natAbs heq'
        simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h1
        exact h1
      have hj1_ne : j1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at heq
        have hj2_0 : j2 = 0 := by
          have hp_ne : (p : ℤ) ≠ 0 := by omega
          exact (mul_eq_zero.mp (by linarith : j2 * (p : ℤ) = 0)).resolve_right hp_ne
        rcases hne with h1 | h2
        · exact h1 h0
        · exact h2 (sub_eq_zero.mp hj2_0)
      have hj2_ne : j2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at heq
        have hq_ne : (q : ℤ) ≠ 0 := by omega
        exact hj1_ne ((mul_eq_zero.mp heq).resolve_right hq_ne)
      have hp_dvd : p ∣ j1.natAbs := by
        have h1 : p ∣ j1.natAbs * q := ⟨j2.natAbs, by linarith⟩
        exact hcop.dvd_of_dvd_mul_right h1
      have hq_dvd : q ∣ j2.natAbs := by
        have h1 : q ∣ j2.natAbs * p := ⟨j1.natAbs, by linarith⟩
        exact hcop.symm.dvd_of_dvd_mul_right h1
      have hj1_pos : 0 < j1.natAbs := Int.natAbs_pos.mpr hj1_ne
      have hj2_pos : 0 < j2.natAbs := Int.natAbs_pos.mpr hj2_ne
      have hp_le : p ≤ j1.natAbs := Nat.le_of_dvd hj1_pos hp_dvd
      have hq_le : q ≤ j2.natAbs := Nat.le_of_dvd hj2_pos hq_dvd
      omega
  · rfl

/-- Universal $\mathbb{T}^2$ bound (Lemma 3A, part 1): for ALL coprime $(p, q)$ with
$p > 4$ or $p + q > 8$, $\|c(-p) c(p)\| \le M_> = 29/200$ (and hence also $\le M_{\ne}$). -/
theorem bound_of_large {c : ℤ → ℂ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hcop : Nat.Coprime p q)
    (hlarge : 4 < p ∨ 8 < p + q)
    (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c (q : ℤ) = 1) :
    ‖c (-(p : ℤ)) * c (p : ℤ)‖ ≤ Erdos513.Mgt := by
  refine prod_bound_of_L1_bound hp hq hpq (u := 3) (w := 1)
    (B := (c0MaxInt : ℝ) / (D_Q : ℝ)) (target := Erdos513.Mgt)
    (by norm_num) (by unfold Erdos513.Mgt; norm_num) hdual hc0 hcq ?_ ?_
  · intro φ₁ φ₂
    have h := L1_Tparam_31_le_Q4 p q φ₁ φ₂
    rw [resSum_eq_zero_of_large hp hq hcop hlarge, Int.cast_zero, add_zero] at h
    exact h
  · right
    unfold Erdos513.gamma0 Erdos513.Mgt c0MaxInt D_Q
    norm_num

private theorem bound_of_checkPairQ4 {c : ℤ → ℂ} {p q tnum : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hchk : checkPairQ4 p q tnum = true)
    (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c (q : ℤ) = 1) :
    ‖c (-(p : ℤ)) * c (p : ℤ)‖ ≤ (tnum : ℝ) / 200 := by
  refine prod_bound_of_L1_bound hp hq hpq (u := 3) (w := 1)
    (B := ((c0MaxInt : ℝ) + (P4_tbl.resSum p q : ℝ)) / (D_Q : ℝ))
    (target := (tnum : ℝ) / 200)
    (by norm_num) (by positivity) hdual hc0 hcq (L1_Tparam_31_le_Q4 p q) ?_
  unfold checkPairQ4 at hchk
  simp only [decide_eq_true_eq] at hchk
  have hDQ_pos : (0 : ℝ) < (D_Q : ℝ) := by unfold D_Q; norm_num
  have h31DQ_pos : (0 : ℝ) < 31 * (D_Q : ℝ) := by positivity
  set v : ℤ := 50 * (c0MaxInt + P4_tbl.resSum p q) - 6 * 31 * D_Q
  have hv_eq : Erdos513.gamma0 * (((c0MaxInt : ℝ) + (P4_tbl.resSum p q : ℝ)) / (D_Q : ℝ)) - 2 * 3 =
      (v : ℝ) / (31 * (D_Q : ℝ)) := by
    unfold Erdos513.gamma0
    dsimp [v]; push_cast; field_simp; ring
  rw [hv_eq]
  rcases hchk with hle | hsq
  · left
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (le_of_lt h31DQ_pos)
  · right
    have hsqR : ((v : ℝ) * (v : ℝ)) * 200 ≤
        4 * (tnum : ℝ) * (31 * (D_Q : ℝ)) * (31 * (D_Q : ℝ)) := by
      exact_mod_cast hsq
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos h31DQ_pos)]
    linarith

/-- Non-special small pairs bound (Lemma 3A, part 2): covers all 10 small coprime pairs
not in the 5-pair special set $\{(1,2), (1,3), (1,4), (2,1), (2,3)\}$. -/
theorem bound_of_non_special {c : ℤ → ℂ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hcop : Nat.Coprime p q)
    (hnot_spec : (p, q) ≠ (1, 2) ∧ (p, q) ≠ (1, 3) ∧ (p, q) ≠ (1, 4) ∧
      (p, q) ≠ (2, 1) ∧ (p, q) ≠ (2, 3))
    (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c (q : ℤ) = 1) :
    ‖c (-(p : ℤ)) * c (p : ℤ)‖ ≤ if p < q then Erdos513.Mgt else Erdos513.Mneq := by
  by_cases hlarge : 4 < p ∨ 8 < p + q
  · have h := bound_of_large hp hq hpq hcop hlarge hdual hc0 hcq
    split_ifs
    · exact h
    · exact h.trans (by unfold Erdos513.Mgt Erdos513.Mneq; norm_num)
  · have hp_le : p ≤ 4 := by omega
    have hpq_le : p + q ≤ 8 := by omega
    rcases check_small_10_pairs with ⟨h15, h16, h17, h25, h34, h35, h31, h32, h41, h43⟩
    have hcases :
        (p = 1 ∧ q = 5) ∨ (p = 1 ∧ q = 6) ∨ (p = 1 ∧ q = 7) ∨
        (p = 2 ∧ q = 5) ∨ (p = 3 ∧ q = 4) ∨ (p = 3 ∧ q = 5) ∨
        (p = 3 ∧ q = 1) ∨ (p = 3 ∧ q = 2) ∨ (p = 4 ∧ q = 1) ∨ (p = 4 ∧ q = 3) := by
      have hc : ∀ a b : ℕ, a ≤ 4 → b ≤ 7 → a > 0 → b > 0 → a ≠ b → a + b ≤ 8 →
          Nat.Coprime a b →
          (a, b) ≠ (1, 2) → (a, b) ≠ (1, 3) → (a, b) ≠ (1, 4) →
          (a, b) ≠ (2, 1) → (a, b) ≠ (2, 3) →
          (a = 1 ∧ b = 5) ∨ (a = 1 ∧ b = 6) ∨ (a = 1 ∧ b = 7) ∨
          (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 5) ∨
          (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) ∨ (a = 4 ∧ b = 3) := by
        intro a b ha hb ha0 hb0 hab hsum hcp h1 h2 h3 h4 h5
        interval_cases a <;> interval_cases b <;>
          first | omega | (exfalso; revert hcp; decide) | simp_all
      exact hc p q hp_le (by omega) hp hq hpq hpq_le hcop
        hnot_spec.1 hnot_spec.2.1 hnot_spec.2.2.1 hnot_spec.2.2.2.1 hnot_spec.2.2.2.2
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Erdos513.Mgt] using bound_of_checkPairQ4 hp hq hpq h15 hdual hc0 hcq
    · simpa [Erdos513.Mgt] using bound_of_checkPairQ4 hp hq hpq h16 hdual hc0 hcq
    · simpa [Erdos513.Mgt] using bound_of_checkPairQ4 hp hq hpq h17 hdual hc0 hcq
    · simpa [Erdos513.Mgt] using bound_of_checkPairQ4 hp hq hpq h25 hdual hc0 hcq
    · simpa [Erdos513.Mgt] using bound_of_checkPairQ4 hp hq hpq h34 hdual hc0 hcq
    · simpa [Erdos513.Mgt] using bound_of_checkPairQ4 hp hq hpq h35 hdual hc0 hcq
    · simpa [Erdos513.Mneq] using bound_of_checkPairQ4 hp hq hpq h31 hdual hc0 hcq
    · simpa [Erdos513.Mneq] using bound_of_checkPairQ4 hp hq hpq h32 hdual hc0 hcq
    · simpa [Erdos513.Mneq] using bound_of_checkPairQ4 hp hq hpq h41 hdual hc0 hcq
    · simpa [Erdos513.Mneq] using bound_of_checkPairQ4 hp hq hpq h43 hdual hc0 hcq

end Erdos513.NonEqualStep
