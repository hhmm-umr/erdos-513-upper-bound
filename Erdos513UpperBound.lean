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

public import Erdos513UpperBound.AmGmL1
public import Erdos513UpperBound.BoxElimCert
public import Erdos513UpperBound.Defs
public import Erdos513UpperBound.JumpRadii
public import Erdos513UpperBound.SpecialPairsCert
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# New Upper Bound `Erdos513.maxTermConstant ≤ 31 / 50` for Erdős Problem #513

Assembles Lemmas 1–5 to prove the upper bound
$$\mathrm{maxTermConstant} \le \frac{31}{50} = 0.62000$$
for Erdős Problem #513 (Tao Optimization Constant `51a`), improving on Clunie (in Gray–Shah 1963, $2/\pi$)
and Tomar (2026, $0.63005$).

## Headline Exports
- `Erdos513.liminf_ratio_le`
- `Erdos513.maxTermConstant_le`
- `Erdos513.erdos_513.variants.upper_bound`
- `Erdos513.maxTermConstant_lt_tomar`
-/

@[expose] public section

open Filter Polynomial

namespace Erdos513

/-- **Lemma 4a (isolated step elimination, $L = 1$)**: no jump index can simultaneously satisfy
$\|b_k(-1)\| \le M_{\ne} = 43/200$ and $\|b_k(2)\| \le M_> = 29/200$. -/
private theorem no_isolated_step (D : JumpRadii.JumpData Erdos513.gamma0) (k : ℕ)
    (hleft : ‖D.b k (-1)‖ ≤ Erdos513.Mneq) (hright : ‖D.b k 2‖ ≤ Erdos513.Mgt) : False := by
  have hnodup : (AmGmL1.termsSym.map Prod.fst).Nodup := by decide
  have hd := AmGmL1.dual_bound_polyTrigEval (D.b_dual k) 3 AmGmL1.termsSym hnodup
  have hL1 := AmGmL1.L1_T_sym_le
  have hγ_nn : (0 : ℝ) ≤ Erdos513.gamma0 := by unfold Erdos513.gamma0; norm_num
  have hbd := hd.trans (mul_le_mul_of_nonneg_left hL1 hγ_nn)
  unfold AmGmL1.termsSym at hbd
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Complex.add_re, D.b_zero k, D.b_one k] at hbd
  have hc10 : AmGmL1.termCoeffC 3 1 0 = ((1 / 3 : ℝ) : ℂ) := by
    unfold AmGmL1.termCoeffC; norm_num
  have hc30 : AmGmL1.termCoeffC 3 3 0 = 1 := by
    unfold AmGmL1.termCoeffC; norm_num
  rw [hc10, hc30, mul_one] at hbd
  have hre_m1 : -Erdos513.Mneq ≤ (D.b k (-1)).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (D.b k (-1)))).1
    linarith
  have hre_2 : -Erdos513.Mgt ≤ (D.b k 2).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (D.b k 2))).1
    linarith
  have hm1 : (((1 / 3 : ℝ) : ℂ) * D.b k (-1)).re = (1 / 3 : ℝ) * (D.b k (-1)).re := by
    rw [Complex.mul_re]; simp
  have h2 : (((1 / 3 : ℝ) : ℂ) * D.b k 2).re = (1 / 3 : ℝ) * (D.b k 2).re := by
    rw [Complex.mul_re]; simp
  rw [hm1, h2, Complex.one_re] at hbd
  unfold Erdos513.gamma0 at hbd
  unfold Erdos513.Mneq at hre_m1
  unfold Erdos513.Mgt at hre_2
  have hlo : (47 : ℝ) / 25 ≤ 1 / 3 * (D.b k (-1)).re + (1 + (1 + 1 / 3 * (D.b k 2).re)) := by
    linarith
  have hcontra : (47 : ℝ) / 25 ≤ 50 / 31 * (1132279 / 1000000) := hlo.trans hbd
  norm_num at hcontra

/-- Left-boundary bound at any step change $m_k \ne m_{k+1}$:
$\|b_{k+1}(-1)\| \le M_{\ne} = 43/200$, via reversal symmetry and Lemma 3. -/
private lemma left_boundary_le (D : JumpRadii.JumpData Erdos513.gamma0) {k : ℕ}
    (hne : D.m k ≠ D.m (k + 1)) :
    ‖D.b (k + 1) (-1)‖ ≤ Erdos513.Mneq := by
  rw [D.b_neg_one_succ_eq_prod k]
  let c' : ℤ → ℂ := fun s => D.c k ((D.m k : ℤ) - s)
  have hc'_dual : JumpRadii.HasDualBound Erdos513.gamma0 c' :=
    (D.c_dual k).reverseShift (D.m k : ℤ)
  have hc'_0 : c' 0 = 1 := by simp [c', D.c_step k]
  have hc'_q : c' (D.m k : ℤ) = 1 := by simp [c', D.c_zero k]
  have hbd := SpecialPairsCert.non_equal_step_bound_general
    (D.m_pos (k + 1)) (D.m_pos k) hne.symm hc'_dual hc'_0 hc'_q
  have hprod : c' (-(D.m (k + 1) : ℤ)) * c' (D.m (k + 1) : ℤ) =
      D.c k ((D.m k : ℤ) - (D.m (k + 1) : ℤ)) * D.c k ((D.m k : ℤ) + (D.m (k + 1) : ℤ)) := by
    dsimp [c']; rw [sub_neg_eq_add, mul_comm]
  rw [hprod] at hbd
  have hle : (if D.m (k + 1) < D.m k then Erdos513.Mgt else Erdos513.Mneq) ≤ Erdos513.Mneq := by
    split_ifs
    · unfold Erdos513.Mgt Erdos513.Mneq; norm_num
    · exact le_rfl
  exact hbd.trans hle

/-- Right-boundary bound at any step increase $m_k < m_{k+1}$:
$\|b_k(2)\| \le M_> = 29/200$, via Lemma 3. -/
private lemma right_boundary_le (D : JumpRadii.JumpData Erdos513.gamma0) {k : ℕ}
    (hlt : D.m k < D.m (k + 1)) :
    ‖D.b k 2‖ ≤ Erdos513.Mgt := by
  rw [D.b_two_eq_prod k]
  have hbd := SpecialPairsCert.non_equal_step_bound_general
    (D.m_pos k) (D.m_pos (k + 1)) (Nat.ne_of_lt hlt)
    (D.c_dual (k + 1)) (D.c_zero (k + 1)) (D.c_step (k + 1))
  simpa [hlt] using hbd

/-- **Lemma 4 (minimal-step decomposition)**: no `JumpData gamma0` exists.
Every sequence of positive integer steps is either constant (eliminated by Lemma 5),
or achieves a minimal tail value $m^*$ at an entry index $k_0 \ge 1$ with $m_{k_0 - 1} \ne m^*$,
producing either an infinite constant run, an isolated step ($L = 1$, eliminated by $T_{\mathrm{sym}}$),
or a finite equal-step run of length $L \ge 2$ with $m_{k_0 + L - 1} < m_{k_0 + L}$
(eliminated by Lemma 5). -/
private theorem no_jumpData_gamma0 (D : JumpRadii.JumpData Erdos513.gamma0) : False := by
  classical
  by_cases hconst : ∀ k : ℕ, D.m k = D.m 0
  · exact BoxElimCert.no_infinite_equal_run D 0 (fun j => by simpa using hconst j)
  · push Not at hconst
    let N : ℕ := Nat.find hconst
    have hN_ne : D.m N ≠ D.m 0 := Nat.find_spec hconst
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      exact hN_ne (by rw [hN0])
    have hex_val : ∃ v : ℕ, ∃ k : ℕ, N ≤ k ∧ D.m k = v := ⟨D.m N, N, le_rfl, rfl⟩
    let mStar : ℕ := Nat.find hex_val
    have hmStar_ex : ∃ k : ℕ, N ≤ k ∧ D.m k = mStar := Nat.find_spec hex_val
    have hmStar_min : ∀ k : ℕ, N ≤ k → mStar ≤ D.m k := by
      intro k hk
      by_contra hlt
      exact Nat.find_min hex_val (by omega) ⟨k, hk, rfl⟩
    let k₀ : ℕ := Nat.find hmStar_ex
    have hk₀_spec : N ≤ k₀ ∧ D.m k₀ = mStar := Nat.find_spec hmStar_ex
    have hk₀_pos : 0 < k₀ := lt_of_lt_of_le hN_pos hk₀_spec.1
    have hpred_ne : D.m (k₀ - 1) ≠ D.m k₀ := by
      by_cases heqN : k₀ = N
      · have hprev0 : D.m (N - 1) = D.m 0 := by
          by_contra hne
          exact Nat.find_min hconst (by omega : N - 1 < N) hne
        rw [heqN, hprev0]
        exact hN_ne.symm
      · intro heq
        have hlt : k₀ - 1 < k₀ := by omega
        exact Nat.find_min hmStar_ex hlt ⟨by omega, heq.trans hk₀_spec.2⟩
    have hleft : ‖D.b k₀ (-1)‖ ≤ Erdos513.Mneq := by
      have h := left_boundary_le D (k := k₀ - 1) (by
        have hidx : k₀ - 1 + 1 = k₀ := by omega
        rw [hidx]; exact hpred_ne)
      have hidx : k₀ - 1 + 1 = k₀ := by omega
      rwa [hidx] at h
    by_cases htail : ∀ j : ℕ, D.m (k₀ + j) = D.m k₀
    · exact BoxElimCert.no_infinite_equal_run D k₀ htail
    · push Not at htail
      let L : ℕ := Nat.find htail
      have hL_ne : D.m (k₀ + L) ≠ D.m k₀ := Nat.find_spec htail
      have hL_pos : 0 < L := by
        by_contra h0
        have hL0 : L = 0 := by omega
        exact hL_ne (by rw [hL0, add_zero])
      have hrun : ∀ j < L, D.m (k₀ + j) = D.m k₀ := by
        intro j hj
        by_contra hne
        exact Nat.find_min htail hj hne
      have hge : mStar ≤ D.m (k₀ + L) := hmStar_min (k₀ + L) (by omega)
      have hlast_eq : D.m (k₀ + (L - 1)) = mStar := by
        rw [hrun (L - 1) (by omega), hk₀_spec.2]
      have hlast_lt : D.m (k₀ + (L - 1)) < D.m (k₀ + (L - 1) + 1) := by
        have hidx : k₀ + (L - 1) + 1 = k₀ + L := by omega
        rw [hidx, hlast_eq]
        have hne' : D.m (k₀ + L) ≠ mStar := by rwa [hk₀_spec.2] at hL_ne
        omega
      have hright : ‖D.b (k₀ + (L - 1)) 2‖ ≤ Erdos513.Mgt :=
        right_boundary_le D hlast_lt
      by_cases hL1 : L = 1
      · rw [hL1] at hright
        simp only [Nat.sub_self, add_zero] at hright
        exact no_isolated_step D k₀ hleft hright
      · exact BoxElimCert.no_finite_equal_run D k₀ L (by omega) hrun hleft hright

/-- **Headline Theorem 1**: For every transcendental entire function $f$,
$$\liminf_{r \to \infty} \frac{\mu(r, f)}{M(r, f)} \le \frac{31}{50} = 0.62.$$ -/
theorem liminf_ratio_le (f : ℂ → ℂ)
    (htrans : Transcendental ℂ[X] f) (hf : Differentiable ℂ f) :
    Filter.liminf (fun r : ℝ => Erdos513.ratio r f) Filter.atTop ≤ (31 : ℝ) / 50 := by
  by_contra hgt
  push Not at hgt
  have hlim : Erdos513.beta0 < Filter.liminf (fun r : ℝ => Erdos513.ratio r f) Filter.atTop := by
    unfold Erdos513.beta0; exact hgt
  obtain ⟨D⟩ := JumpRadii.exists_jumpData_of_lt_liminf htrans hf hlim
  exact no_jumpData_gamma0 D

/-- **Headline Theorem 2**: The Erdős Problem #513 maximum term constant satisfies
`Erdos513.maxTermConstant ≤ 31 / 50`. -/
theorem maxTermConstant_le : Erdos513.maxTermConstant ≤ (31 : ℝ) / 50 := by
  unfold Erdos513.maxTermConstant
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨⟨f, htrans, hf⟩, rfl⟩
  exact liminf_ratio_le f htrans hf

/-- **Headline Theorem 3**: There is $c > 0$ such that
`Erdos513.maxTermConstant ≤ 2 / Real.pi - c`
(exact verbatim match to `FormalConjectures/ErdosProblems/513.lean`). -/
theorem erdos_513.variants.upper_bound :
    ∃ c > (0 : ℝ), Erdos513.maxTermConstant ≤ 2 / Real.pi - c := by
  refine ⟨2 / Real.pi - (31 : ℝ) / 50, ?_, ?_⟩
  · have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < (100 : ℝ) / 31 := by
      have := Real.pi_lt_d2
      linarith
    have h1 : (31 : ℝ) / 50 < 2 / Real.pi := by
      rw [lt_div_iff₀ hpi_pos]
      linarith
    linarith
  · linarith [maxTermConstant_le]

/-- **Headline Theorem 4**: Strict improvement over Tomar (2026, $0.63005$). -/
theorem maxTermConstant_lt_tomar : Erdos513.maxTermConstant < 0.63005 := by
  linarith [maxTermConstant_le]

end Erdos513
