# Upper Bound 31/50 for Erdős Problem #513

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--05--000047-brightgreen)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000047&version=1)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24860775.svg)](https://doi.org/10.5281/zenodo.24860775)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

A complete, self-contained Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization proving the new upper bound

```math
B = \sup_{f} \liminf_{r \to \infty} \frac{\mu(r, f)}{M(r, f)} \le \frac{31}{50} = 0.62000
```

for **Erdős Problem #513** (also tracked as [Tao Optimization Constant `51a`](https://teorth.github.io/optimizationproblems/constants/51a.html) and in [`FormalConjectures/ErdosProblems/513.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/513.lean)), where the supremum ranges over all transcendental entire functions $`f : \mathbb{C} \to \mathbb{C}`$, $`\mu(r, f) = \sup_n |a_n| r^n`$ is the maximum power-series term at the origin, and $`M(r, f) = \sup_{|z| = r} |f(z)|`$ is the maximum modulus on the circle of radius $`r`$.

Every computational certificate is verified strictly inside Lean's kernel via pure `decide` using exact integer arithmetic—with **zero** `sorry`, **zero** `admit`, **zero** `axiom`, **zero** `native_decide`, **zero** `set_option` overrides, and **zero** floating-point arithmetic.

---

## Headline Theorems

The root module [`Erdos513UpperBound.lean`](Erdos513UpperBound.lean) exports four headline theorems against the verbatim upstream definitions of `Polynomial.instAlgebraPi`, `Erdos513.ratio`, and `Erdos513.maxTermConstant` from `FormalConjectures/ErdosProblems/513.lean`:

| Theorem | Statement |
| :--- | :--- |
| `Erdos513.liminf_ratio_le` | `∀ (f : ℂ → ℂ), Transcendental ℂ[X] f → Differentiable ℂ f → Filter.liminf (fun r : ℝ => Erdos513.ratio r f) Filter.atTop ≤ (31 : ℝ) / 50` |
| `Erdos513.maxTermConstant_le` | `Erdos513.maxTermConstant ≤ (31 : ℝ) / 50` |
| `Erdos513.erdos_513.variants.upper_bound` | `∃ c > (0 : ℝ), Erdos513.maxTermConstant ≤ 2 / Real.pi - c` |
| `Erdos513.maxTermConstant_lt_tomar` | `Erdos513.maxTermConstant < 0.63005` |

---

## Historical Bounds on the Erdős Maximum Term Constant

| Year | Reference | Direction | Bound | Decimal Value |
| :--- | :--- | :--- | :--- | :--- |
| 1961 | Erdős | Lower | $`B \ge 1/2`$ | $`0.5000000`$ |
| 1961 | Kövári (unpublished, cited in Clunie–Hayman 1964) | Lower | $`B > 1/2`$ | $`> 0.5000000`$ |
| 1963 | Clunie; Gray & Shah (*Bull. AMS* 69, 573–577) | Upper | $`B \le 2/\pi`$ | $`\approx 0.6366198`$ |
| 1964 | Clunie & Hayman (*J. Analyse Math.* 12, 143–186) | Lower | $`B > 4/7`$ | $`\approx 0.5714286`$ |
| 1964 | Clunie & Hayman (*J. Analyse Math.* 12, 143–186) | Upper | $`B \le 2/\pi - c`$ ($`c > 0`$) | $`< 0.6366198`$ |
| 2026 | He & Tang | Lower | $`B \ge 0.5850724`$ | $`0.5850724`$ |
| 2026 | Sothanaphan | Lower | $`B \ge 0.5850788`$ | $`0.5850788`$ |
| 2026 | Tejasvi Singh Tomar | Upper | $`B \le 0.63005`$ | $`0.6300500`$ |
| **2026** | **This work** | **Upper** | **$`B \le 31/50`$** | **$`0.6200000`$** |

This bound improves on Tomar (2026) by $`0.01005`$, bringing the total margin below $`2/\pi`$ to $`\approx 0.01662`$ (more than $`2.5\times`$ the previous margin of $`\approx 0.00657`$), closing $`22.3\%`$ of the remaining gap $`[0.5850788, 0.63005]`$ (and $`32.2\%`$ of the gap $`[0.5850788, 2/\pi]`$).

---

## Proof Overview (Lemmas 1–5)

Set $`\beta_0 = 31/50`$, $`\gamma_0 = 1/\beta_0 = 50/31`$, $`M_> = 29/200`$, and $`M_{\neq} = 43/200`$. Assume for contradiction that a transcendental entire function $`f(z) = \sum_{n \ge 0} a_n z^n`$ satisfies $`\liminf_{r \to \infty} \mu(r, f)/M(r, f) > \beta_0`$, so that $`M(r, f) \le \gamma_0 \mu(r, f)`$ for all $`r \ge R_0`$.

### Lemma 1 — Jump Radii, Fourier Duality, and Parseval (`JumpRadii.lean`)

Inductively construct strictly increasing jump radii $`R_0 < r_0 < r_1 < \cdots`$ and strictly increasing central indices $`0 \le n_0 < n_1 < \cdots`$ with positive steps $`m_k := n_{k+1} - n_k \ge 1`$ such that at each jump radius $`r_k`$, both $`n_k`$ and $`n_{k+1}`$ attain $`\mu(r_k, f)`$. Normalizing on the circle $`|z| = r_k`$ by phase rotation so that $`c_k(0) = c_k(m_k) = 1`$ yields a bounded periodic function $`\|F_k\|_\infty \le \gamma_0`$ whose Fourier coefficients $`c_k(s)`$ (and step-scaled projections $`b_k(j) := c_k(j m_k)`$) satisfy:

1. **$`L^1`$–$`L^\infty`$ duality**: for every finite trigonometric polynomial $`T(\theta) = \sum_{s \in S} t_s e^{-is\theta}`$,

```math
\mathrm{Re}\!\left(\sum_{s \in S} t_s c_k(s)\right) \le \gamma_0 \cdot \frac{1}{2\pi}\int_0^{2\pi} |T(\theta)|\,d\theta.
```

2. **Parseval bound**:

```math
|b_k(-1)|^2 + |b_k(2)|^2 \le \gamma_0^2 - 2 = \frac{578}{961}.
```

### Lemma 2 — Exact Step-Transition Identities (`JumpRadii.lean`)

Comparing normalized series across consecutive jump radii $`r_k < r_{k+1}`$ yields a nonzero transition factor $`\tau_k \in \mathbb{C}`$ with $`c_{k+1}(s) = c_k(m_k + s)\,\tau_k^s`$, giving:

- **General step**: $`b_k(2) = c_{k+1}(-m_k)\,c_{k+1}(m_k)`$ and $`b_{k+1}(-1) = c_k(m_k - m_{k+1})\,c_k(m_k + m_{k+1})`$.
- **Equal step ($`m_k = m_{k+1}`$)**: letting $`z_k := b_k(2)`$, exact cancellation yields

```math
b_{k+1}(-1) = z_k, \qquad b_k(3) = z_k^2\,b_{k+1}(2), \qquad b_{k+1}(-2) = z_k^2\,b_k(-1).
```

### Lemma 3 — Universal Non-Equal Step Product Bounds (`NonEqualStep.lean`, `SpecialPairsCert.lean`)

For all positive integers $`p \neq q`$ (reducing to coprime $`p' = p/d, q' = q/d`$ via sublattice scaling `HasDualBound.scale`) and any coefficient sequence $`c`$ with `HasDualBound gamma0 c`, $`c(0) = c(q) = 1`$:

```math
|c(-p)\,c(p)| \le \begin{cases} M_> = 29/200 & \text{if } p < q, \\ M_{\neq} = 43/200 & \text{if } p > q. \end{cases}
```

- **Algebraic degree-4 polynomial bound (`NonEqualStep.lean`)**: The explicit quartic polynomial

```math
Q_4(64 y) = \frac{9435 + 187655 y - 303169 y^2 + 299719 y^3 - 112498 y^4}{10000}
```

satisfies $`Q_4(64 s^2) \ge 8 s`$ on $`[0, 1]`$ via an explicit factored polynomial identity. Evaluating the exact Fourier integral of $`Q_4(|3(1 + e^{-iq\theta}) + e^{i\phi_1} e^{ip\theta} + e^{i\phi_2} e^{-ip\theta}|^2)`$ eliminates **all** infinitely many coprime pairs with $`p > 4`$ or $`p + q > 8`$ (uniformly yielding $`< 0.1434 < 29/200`$ via the certified quadratic ceiling `c0MaxInt`) as well as 10 of the 15 remaining small coprime pairs (`(1,5), (1,6), (1,7), (2,5), (3,4), (3,5), (3,1), (3,2), (4,1), (4,3)`).
- **Special-pair AM–GM certificates (`SpecialPairsCert.lean`)**: The remaining 5 coprime pairs `(1,2), (1,3), (1,4), (2,1), (2,3)` are certified via piecewise AM–GM $`L^1`$ bounds (`subint_amgm_bound`, built on fixed-point Fourier enclosures from `TrigBounds.lean`) over 187 dyadic phase cells (`98 + 17 + 8 + 41 + 23 = 187`) using exact integer enclosures and second-order Taylor remainders, verified in Lean's kernel by `decide`.

### Lemma 4 — Minimal-Step Decomposition and Isolated-Step Elimination (`Erdos513UpperBound.lean`, `AmGmL1.lean`)

Given any `JumpData gamma0`, either the step sequence $`(m_k)`$ is constant (an infinite equal-step run), or letting $`N \ge 1`$ be the first index with $`m_N \neq m_0`$, $`m^* := \min_{k \ge N} m_k`$, and $`k_0 := \min\{k \ge N : m_k = m^*\}`$, we automatically have $`m_{k_0 - 1} \neq m^*`$, so reversal symmetry (`HasDualBound.reverseShift`) and Lemma 3 force $`|b_{k_0}(-1)| \le M_{\neq}`$.

- If the run starting at $`k_0`$ has length $`L = 1`$, then $`m_{k_0} = m^* < m_{k_0 + 1}`$, so Lemma 3 also forces $`|b_{k_0}(2)| \le M_>`$. Testing against the 4-term symmetric polynomial $`T_{\mathrm{sym}}(\theta) = 1 + e^{-i\theta} + \frac{1}{3}(e^{i\theta} + e^{-2i\theta})`$ (whose $`L^1`$ norm is certified $`\le 1132279/10^6`$ in `AmGmL1.lean`) yields the immediate contradiction $`47/25 = 1.88 \le \frac{50}{31} \cdot \frac{1132279}{10^6} \approx 1.8263`$.
- Otherwise, the run starting at $`k_0`$ is either an infinite equal-step run or a finite equal-step run of length $`L \ge 2`$ with $`|b_{k_0}(-1)| \le M_{\neq}`$ and $`|b_{k_0 + L - 1}(2)| \le M_>`$.

### Lemma 5 — 228-Box Quadtree Elimination (`BoxElimCert.lean`, `AmGmL1.lean`)

A 349-node dyadic quadtree (`87` internal splits, `228` box leaves on grid $`\mathbb{Z}/32`$, `34` exterior leaves) certifies a complete partition of the Parseval disc $`\{z \in \mathbb{C} : |z|^2 \le 578/961\}`$. Using 7 five-term polynomials `P5R` (and their reversals `P5L` with identical $`L^1`$ norm) and 11 six-term polynomials `P6` (all with denominator `64` and piecewise AM–GM $`M = 128`$ $`L^1`$ bounds certified in `AmGmL1.lean`), 11 rounds of exact integer elimination at scale $`S_B = 10^9`$ with fan-triangulated convex hulls reduce the set of surviving boxes to the empty set:

```math
228 \to 176 \to 120 \to 104 \to 93 \to 78 \to 68 \to 45 \to 39 \to 13 \to 3 \to 0.
```

Induction across the 11 rounds contradicts both finite equal-step runs ($`L \ge 2`$) and infinite equal-step runs (shifting the tail index by $`2t`$ at round $`t`$), completing the proof.

---

## Module Architecture

The formalization comprises 8 Lean 4 modules totaling 12,302 lines, with zero circular dependencies and strictly targeted Mathlib imports:

```mermaid
graph TD
    Defs["Erdos513UpperBound.Defs (83 LOC)"]
    TrigBounds["Erdos513UpperBound.TrigBounds (931 LOC)"]
    JumpRadii["Erdos513UpperBound.JumpRadii (1,527 LOC)"]
    AmGmL1["Erdos513UpperBound.AmGmL1 (1,456 LOC)"]
    NonEqualStep["Erdos513UpperBound.NonEqualStep (1,570 LOC)"]
    SpecialPairsCert["Erdos513UpperBound.SpecialPairsCert (2,918 LOC)"]
    BoxElimCert["Erdos513UpperBound.BoxElimCert (3,585 LOC)"]
    Main["Erdos513UpperBound (232 LOC)"]

    Defs --> JumpRadii
    JumpRadii --> AmGmL1
    TrigBounds --> AmGmL1
    Defs --> NonEqualStep
    JumpRadii --> NonEqualStep
    Defs --> SpecialPairsCert
    JumpRadii --> SpecialPairsCert
    NonEqualStep --> SpecialPairsCert
    TrigBounds --> SpecialPairsCert
    AmGmL1 --> BoxElimCert
    Defs --> BoxElimCert
    JumpRadii --> BoxElimCert
    TrigBounds --> BoxElimCert
    AmGmL1 --> Main
    BoxElimCert --> Main
    Defs --> Main
    JumpRadii --> Main
    SpecialPairsCert --> Main
```

| Module | Lines | Role |
| :--- | ---: | :--- |
| [`Erdos513UpperBound/Defs.lean`](Erdos513UpperBound/Defs.lean) | 83 | Verbatim `Polynomial.instAlgebraPi`, `Erdos513.ratio`, `Erdos513.maxTermConstant`, and constants `beta0`, `gamma0`, `Mgt`, `Mneq`, `r2Lim`. |
| [`Erdos513UpperBound/TrigBounds.lean`](Erdos513UpperBound/TrigBounds.lean) | 931 | Fixed-point interval arithmetic at scale $`S = 2^{36}`$, Taylor bounds for `Real.sin`/`Real.cos` on $`n\pi/64`$, and Fourier exponential integral enclosures. |
| [`Erdos513UpperBound/JumpRadii.lean`](Erdos513UpperBound/JumpRadii.lean) | 1,527 | Lemmas 1–2: entire Taylor series, inductive jump radii, Fourier duality, Parseval inequality, sublattice scaling, reversal shift, and exact step-transition identities. |
| [`Erdos513UpperBound/AmGmL1.lean`](Erdos513UpperBound/AmGmL1.lean) | 1,456 | Piecewise AM–GM $`L^1`$ integral framework, conjugation/reversal invariance, and pure-kernel `decide` $`L^1`$ bounds for $`T_{\mathrm{sym}}`$, 7 `P5R`/`P5L`, and 11 `P6` polynomials. |
| [`Erdos513UpperBound/NonEqualStep.lean`](Erdos513UpperBound/NonEqualStep.lean) | 1,570 | Lemma 3A: quartic polynomial $`Q_4(64s^2) \ge 8s`$, exact Laurent coefficient analysis for all large coprime pairs, and 10 small non-special coprime pairs. |
| [`Erdos513UpperBound/SpecialPairsCert.lean`](Erdos513UpperBound/SpecialPairsCert.lean) | 2,918 | Lemma 3B + unified Lemma 3: 187-cell dyadic phase certificates for `(1,2), (1,3), (1,4), (2,1), (2,3)` and general non-coprime reduction (`non_equal_step_bound_general`). |
| [`Erdos513UpperBound/BoxElimCert.lean`](Erdos513UpperBound/BoxElimCert.lean) | 3,585 | Lemma 5: 349-node quadtree cover of the Parseval disc and 11-round integer elimination certificate eliminating all finite ($`L \ge 2`$) and infinite equal-step runs. |
| [`Erdos513UpperBound.lean`](Erdos513UpperBound.lean) | 232 | Lemma 4 (`no_isolated_step`, minimal-step decomposition) and the four headline theorems. |

---

## Building and Verification

Requires Lean `v4.36.0` (managed automatically via `elan` and `lean-toolchain`):

```bash
lake --wfail build
```

All 8 modules compile with zero errors and zero warnings under `autoImplicit = false`, `relaxedAutoImplicit = false`, and `--wfail`.

### Axiom Verification

Running `#print axioms` on all four headline theorems confirms they depend strictly on the three standard Lean/Mathlib foundational axioms (with zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero `sorryAx`):

```text
'Erdos513.liminf_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos513.maxTermConstant_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos513.erdos_513.variants.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos513.maxTermConstant_lt_tomar' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A programmatic audit over all 567 non-internal declarations across all 8 modules confirms `bad = 0` (every declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`).

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
