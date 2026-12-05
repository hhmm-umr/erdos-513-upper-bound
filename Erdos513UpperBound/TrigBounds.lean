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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rigorous Fixed-Point Trigonometric Enclosures & Exponential Interval Integrals

Provides pure-kernel fixed-point interval arithmetic at scale $S = 2^{36}$, alternating
degree-11/12 Taylor bounds for `Real.sin` and `Real.cos`, a 17-entry verified table for
$j\pi/64$ ($0 \le j \le 16$) extended to all $n\pi/64$ ($n \in \mathbb{Z}$) by quadrant and
$\pi/4$ symmetries, and rigorous enclosures of the subinterval Fourier integrals
$\frac{1}{2\pi}\int_{2\pi m/M}^{2\pi(m+1)/M} \cos(kt)\,dt$ and
$\frac{1}{2\pi}\int_{2\pi m/M}^{2\pi(m+1)/M} \sin(kt)\,dt$ for all $M \mid 128$.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos513.TrigBounds

/-! ### 1. Fixed-Point Scale and Interval Arithmetic -/

/-- Fixed-point scale $S = 2^{36} = 68{,}719{,}476{,}736$. -/
def S : ℤ := 68719476736

/-- Lower fixed-point bracket for $\pi$: $\mathrm{PI\_LO} / S \le \pi$. -/
def PI_LO : ℤ := 215888603272

/-- Upper fixed-point bracket for $\pi$: $\pi \le \mathrm{PI\_HI} / S$. -/
def PI_HI : ℤ := 215888603273

lemma S_pos : (0 : ℤ) < S := by decide
lemma S_posR : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
lemma S_neR : (S : ℝ) ≠ 0 := S_posR.ne'

lemma pi_bounds : (PI_LO : ℝ) / (S : ℝ) ≤ Real.pi ∧ Real.pi ≤ (PI_HI : ℝ) / (S : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold PI_LO PI_HI S
  constructor <;> linarith

/-- Floor division $\lfloor a / b \rfloor$ for $b > 0$ (Euclidean division `Int.ediv`). -/
def fdiv (a b : ℤ) : ℤ := a / b

/-- Ceiling division $\lceil a / b \rceil = -\lfloor (-a) / b \rfloor$ for $b > 0$. -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

lemma fdiv_mul_le {a b : ℤ} (hb : 0 < b) : fdiv a b * b ≤ a := by
  unfold fdiv
  have h := Int.mul_ediv_add_emod a b
  have hmod : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
  linarith

lemma le_cdiv_mul {a b : ℤ} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h := fdiv_mul_le (a := -a) hb
  unfold fdiv at h
  linarith

lemma fdiv_le_divR {a b : ℤ} (hb : 0 < b) : (fdiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast fdiv_mul_le hb

lemma divR_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast le_cdiv_mul hb

/-- Closed fixed-point interval $[\mathrm{lo}/S, \mathrm{hi}/S]$. -/
structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

/-- Membership $x \in [\mathrm{lo}/S, \mathrm{hi}/S]$. -/
def Iv.mem (iv : Iv) (x : ℝ) : Prop :=
  (iv.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (iv.hi : ℝ) / (S : ℝ)

def Iv.zero : Iv := ⟨0, 0⟩
def Iv.one : Iv := ⟨S, S⟩
def Iv.add (A B : Iv) : Iv := ⟨A.lo + B.lo, A.hi + B.hi⟩
def Iv.sub (A B : Iv) : Iv := ⟨A.lo - B.hi, A.hi - B.lo⟩
def Iv.neg (A : Iv) : Iv := ⟨-A.hi, -A.lo⟩

def Iv.mul (A B : Iv) : Iv :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) S, cdiv (max (max p1 p2) (max p3 p4)) S⟩

def Iv.scaleQ (num den : ℤ) (A : Iv) : Iv :=
  if 0 ≤ num then ⟨fdiv (num * A.lo) den, cdiv (num * A.hi) den⟩
  else ⟨fdiv (num * A.hi) den, cdiv (num * A.lo) den⟩

def Iv.constQ (num den : ℤ) : Iv := ⟨fdiv (num * S) den, cdiv (num * S) den⟩

def Iv.pow (A : Iv) : ℕ → Iv
  | 0 => Iv.one
  | n + 1 => Iv.mul (Iv.pow A n) A

def Iv.absHi (A : Iv) : ℤ := max (Int.natAbs A.lo : ℤ) (Int.natAbs A.hi : ℤ)

lemma Iv.mem_zero : Iv.zero.mem 0 := by
  unfold Iv.mem Iv.zero; norm_num

lemma Iv.mem_one : Iv.one.mem 1 := by
  unfold Iv.mem Iv.one
  rw [div_self S_neR]
  exact ⟨le_rfl, le_rfl⟩

lemma Iv.mem_add {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (A.add B).mem (x + y) := by
  unfold Iv.mem Iv.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma Iv.mem_sub {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (A.sub B).mem (x - y) := by
  unfold Iv.mem Iv.sub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma Iv.mem_neg {A : Iv} {x : ℝ} (hx : A.mem x) : (A.neg).mem (-x) := by
  unfold Iv.mem Iv.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private lemma prod_in_corners {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b)
    (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
    rcases le_total 0 x with hx | hx
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hx),
        (mul_le_mul_of_nonneg_left hy2 hx).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hx),
        (mul_le_mul_of_nonpos_left hy1 hx).trans (le_max_left _ _)⟩
  have h2 : min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
    rcases le_total 0 c with hc | hc
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hc),
        (mul_le_mul_of_nonneg_right hx2 hc).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hc),
        (mul_le_mul_of_nonpos_right hx1 hc).trans (le_max_left _ _)⟩
  have h3 : min (a * d) (b * d) ≤ x * d ∧ x * d ≤ max (a * d) (b * d) := by
    rcases le_total 0 d with hd | hd
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hd),
        (mul_le_mul_of_nonneg_right hx2 hd).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hd),
        (mul_le_mul_of_nonpos_right hx1 hd).trans (le_max_left _ _)⟩
  constructor
  · exact le_trans (le_min
      (le_min ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)) |>.trans h2.1)
      (le_min ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)) |>.trans h3.1)) h1.1
  · exact le_trans h1.2 (max_le
      (h2.2.trans (max_le ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))))
      (h3.2.trans (max_le ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _)))))

lemma Iv.mem_mul {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (A.mul B).mem (x * y) := by
  have hS := S_posR
  have hxS : (A.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have hyS : (B.lo : ℝ) ≤ y * (S : ℝ) ∧ y * (S : ℝ) ≤ (B.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  have hpc := prod_in_corners hxS.1 hxS.2 hyS.1 hyS.2
  have hprod_eq : (x * (S : ℝ)) * (y * (S : ℝ)) = (x * y) * ((S : ℝ) * (S : ℝ)) := by ring
  rw [hprod_eq] at hpc
  unfold Iv.mem Iv.mul
  dsimp only
  constructor
  · have hfd : (fdiv (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))) S : ℝ) *
        (S : ℝ) ≤ ((min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) := by
      exact_mod_cast fdiv_mul_le S_pos
    have hcast : ((min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) =
        min (min ((A.lo : ℝ) * (B.lo : ℝ)) ((A.lo : ℝ) * (B.hi : ℝ)))
            (min ((A.hi : ℝ) * (B.lo : ℝ)) ((A.hi : ℝ) * (B.hi : ℝ))) := by
      push_cast; rfl
    rw [hcast] at hfd
    have hle : (fdiv (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))) S : ℝ) *
        (S : ℝ) ≤ (x * y) * ((S : ℝ) * (S : ℝ)) := hfd.trans hpc.1
    rw [div_le_iff₀ hS]
    nlinarith
  · have hcd : ((max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) ≤
        (cdiv (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) S : ℝ) * (S : ℝ) := by
      exact_mod_cast le_cdiv_mul S_pos
    have hcast : ((max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) =
        max (max ((A.lo : ℝ) * (B.lo : ℝ)) ((A.lo : ℝ) * (B.hi : ℝ)))
            (max ((A.hi : ℝ) * (B.lo : ℝ)) ((A.hi : ℝ) * (B.hi : ℝ))) := by
      push_cast; rfl
    rw [hcast] at hcd
    have hle : (x * y) * ((S : ℝ) * (S : ℝ)) ≤
        (cdiv (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) S : ℝ) * (S : ℝ) :=
      hpc.2.trans hcd
    rw [le_div_iff₀ hS]
    nlinarith

lemma Iv.mem_pow {A : Iv} {x : ℝ} (hx : A.mem x) : ∀ n : ℕ, (A.pow n).mem (x ^ n)
  | 0 => by simpa [Iv.pow] using Iv.mem_one
  | n + 1 => by
    rw [pow_succ]
    exact Iv.mem_mul (Iv.mem_pow hx n) hx

lemma Iv.mem_scaleQ {num den : ℤ} (hden : 0 < den) {A : Iv} {x : ℝ} (hx : A.mem x) :
    (A.scaleQ num den).mem (((num : ℝ) / (den : ℝ)) * x) := by
  have hS := S_posR
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold Iv.scaleQ Iv.mem
  split_ifs with hnum
  · have hnR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
    constructor
    · have h1 : (fdiv (num * A.lo) den : ℝ) ≤ ((num : ℝ) * (A.lo : ℝ)) / (den : ℝ) := by
        simpa using fdiv_le_divR (a := num * A.lo) hden
      have h2 : ((num : ℝ) / (den : ℝ)) * ((A.lo : ℝ) / (S : ℝ)) ≤ ((num : ℝ) / (den : ℝ)) * x :=
        mul_le_mul_of_nonneg_left hx.1 (div_nonneg hnR (le_of_lt hdR))
      have h3 : (fdiv (num * A.lo) den : ℝ) / (S : ℝ) ≤ ((num : ℝ) / (den : ℝ)) * ((A.lo : ℝ) / (S : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hS)
        have heq : (num : ℝ) * (A.lo : ℝ) / (den : ℝ) / (S : ℝ) =
            ((num : ℝ) / (den : ℝ)) * ((A.lo : ℝ) / (S : ℝ)) := by ring
        exact hdiv.trans_eq heq
      exact h3.trans h2
    · have h1 : ((num : ℝ) * (A.hi : ℝ)) / (den : ℝ) ≤ (cdiv (num * A.hi) den : ℝ) := by
        simpa using divR_le_cdiv (a := num * A.hi) hden
      have h2 : ((num : ℝ) / (den : ℝ)) * x ≤ ((num : ℝ) / (den : ℝ)) * ((A.hi : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hx.2 (div_nonneg hnR (le_of_lt hdR))
      have h3 : ((num : ℝ) / (den : ℝ)) * ((A.hi : ℝ) / (S : ℝ)) ≤ (cdiv (num * A.hi) den : ℝ) / (S : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hS)
        have heq : ((num : ℝ) / (den : ℝ)) * ((A.hi : ℝ) / (S : ℝ)) =
            (num : ℝ) * (A.hi : ℝ) / (den : ℝ) / (S : ℝ) := by ring
        exact heq.trans_le hdiv
      exact h2.trans h3
  · have hnR : (num : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hnum
    constructor
    · have h1 : (fdiv (num * A.hi) den : ℝ) ≤ ((num : ℝ) * (A.hi : ℝ)) / (den : ℝ) := by
        simpa using fdiv_le_divR (a := num * A.hi) hden
      have h2 : ((num : ℝ) / (den : ℝ)) * ((A.hi : ℝ) / (S : ℝ)) ≤ ((num : ℝ) / (den : ℝ)) * x :=
        mul_le_mul_of_nonpos_left hx.2 (div_nonpos_of_nonpos_of_nonneg hnR (le_of_lt hdR))
      have h3 : (fdiv (num * A.hi) den : ℝ) / (S : ℝ) ≤ ((num : ℝ) / (den : ℝ)) * ((A.hi : ℝ) / (S : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hS)
        have heq : (num : ℝ) * (A.hi : ℝ) / (den : ℝ) / (S : ℝ) =
            ((num : ℝ) / (den : ℝ)) * ((A.hi : ℝ) / (S : ℝ)) := by ring
        exact hdiv.trans_eq heq
      exact h3.trans h2
    · have h1 : ((num : ℝ) * (A.lo : ℝ)) / (den : ℝ) ≤ (cdiv (num * A.lo) den : ℝ) := by
        simpa using divR_le_cdiv (a := num * A.lo) hden
      have h2 : ((num : ℝ) / (den : ℝ)) * x ≤ ((num : ℝ) / (den : ℝ)) * ((A.lo : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonpos_left hx.1 (div_nonpos_of_nonpos_of_nonneg hnR (le_of_lt hdR))
      have h3 : ((num : ℝ) / (den : ℝ)) * ((A.lo : ℝ) / (S : ℝ)) ≤ (cdiv (num * A.lo) den : ℝ) / (S : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hS)
        have heq : ((num : ℝ) / (den : ℝ)) * ((A.lo : ℝ) / (S : ℝ)) =
            (num : ℝ) * (A.lo : ℝ) / (den : ℝ) / (S : ℝ) := by ring
        exact heq.trans_le hdiv
      exact h2.trans h3

lemma Iv.mem_constQ {num den : ℤ} (hden : 0 < den) :
    (Iv.constQ num den).mem ((num : ℝ) / (den : ℝ)) := by
  have hS := S_posR
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold Iv.constQ Iv.mem
  constructor
  · have h1 : (fdiv (num * S) den : ℝ) ≤ ((num : ℝ) * (S : ℝ)) / (den : ℝ) := by
      simpa using fdiv_le_divR (a := num * S) hden
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have h3 : ((num : ℝ) * (S : ℝ)) / (den : ℝ) / (S : ℝ) = (num : ℝ) / (den : ℝ) := by
      field_simp
    rwa [h3] at h2
  · have h1 : ((num : ℝ) * (S : ℝ)) / (den : ℝ) ≤ (cdiv (num * S) den : ℝ) := by
      simpa using divR_le_cdiv (a := num * S) hden
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have h3 : ((num : ℝ) * (S : ℝ)) / (den : ℝ) / (S : ℝ) = (num : ℝ) / (den : ℝ) := by
      field_simp
    rwa [h3] at h2

lemma Iv.abs_le_absHi {A : Iv} {x : ℝ} (hx : A.mem x) :
    |x| ≤ (A.absHi : ℝ) / (S : ℝ) := by
  have hS := S_posR
  unfold Iv.absHi
  rw [abs_le]
  have hlo_le : -((max (A.lo.natAbs : ℤ) (A.hi.natAbs : ℤ) : ℤ) : ℝ) ≤ (A.lo : ℝ) := by
    have h1 : -(A.lo.natAbs : ℤ) ≤ A.lo := by omega
    have h2 : (A.lo.natAbs : ℤ) ≤ max (A.lo.natAbs : ℤ) (A.hi.natAbs : ℤ) := le_max_left _ _
    exact_mod_cast (show -(max (A.lo.natAbs : ℤ) (A.hi.natAbs : ℤ)) ≤ A.lo by omega)
  have hhi_le : (A.hi : ℝ) ≤ ((max (A.lo.natAbs : ℤ) (A.hi.natAbs : ℤ) : ℤ) : ℝ) := by
    have h1 : A.hi ≤ (A.hi.natAbs : ℤ) := by omega
    have h2 : (A.hi.natAbs : ℤ) ≤ max (A.lo.natAbs : ℤ) (A.hi.natAbs : ℤ) := le_max_right _ _
    exact_mod_cast (show A.hi ≤ max (A.lo.natAbs : ℤ) (A.hi.natAbs : ℤ) by omega)
  constructor
  · rw [← neg_div]
    exact (div_le_div_of_nonneg_right hlo_le (le_of_lt hS)).trans hx.1
  · exact hx.2.trans (div_le_div_of_nonneg_right hhi_le (le_of_lt hS))

lemma Iv.absHi_nonneg (A : Iv) : (0 : ℤ) ≤ A.absHi := by
  unfold Iv.absHi
  exact le_trans (Int.natCast_nonneg _) (le_max_left _ _)

/-! ### 2. Alternating Degree-11/12 Taylor Bounds for `Real.sin` and `Real.cos` -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t).deriv]
        exact hf' t (le_of_lt (by simpa [interior_Ici] using ht)))
  exact h0.trans (hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy)

/-- Alternating Taylor polynomial remainder bounds for `Real.sin` and `Real.cos` on $y \ge 0$. -/
lemma sin_cos_taylor_bounds {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800 ≤ Real.sin y ∧
    Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800 +
      y ^ 13 / 6227020800 ∧
    1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 ≤ Real.cos y ∧
    Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 +
      y ^ 12 / 479001600 := by
  have hp : ∀ (k : ℕ) (c : ℝ) (x : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (k + 1) / c) (((k + 1 : ℕ) : ℝ) * x ^ k / c) x := fun k c x => by
    simpa [Nat.add_sub_cancel] using ((HasDerivAt.pow (hasDerivAt_id' x) (k + 1)).div_const c)
  have h0 : ∀ t, 0 ≤ t → 0 ≤ 1 - Real.cos t := fun t _ => sub_nonneg.mpr (Real.cos_le_one t)
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => x - Real.sin x) (f' := fun x => 1 - Real.cos x)
      (fun x => (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_sin x)) (by simp) h0 ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2)) (f' := fun x => x - Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).fun_sub ((hasDerivAt_const x (1 : ℝ)).fun_sub (hp 1 2 x))
        convert hd using 1; push_cast; ring) (by simp) h1 ht
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6))
      (f' := fun x => Real.cos x - (1 - x ^ 2 / 2))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_sub (hp 2 6 x))
        convert hd using 1; push_cast; ring) (by simp) h2 ht
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (f' := fun x => Real.sin x - (x - x ^ 3 / 6))
      (fun x => by
        have hd := (((hasDerivAt_const x (1 : ℝ)).fun_sub (hp 1 2 x)).fun_add (hp 3 24 x)).fun_sub
          (Real.hasDerivAt_cos x)
        convert hd using 1; push_cast; ring) (by simp) h3 ht
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (fun x => by
        have hd := (((hasDerivAt_id' x).fun_sub (hp 2 6 x)).fun_add (hp 4 120 x)).fun_sub
          (Real.hasDerivAt_sin x)
        convert hd using 1; push_cast; ring) (by simp) h4 ht
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).fun_sub
          ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hp 1 2 x)).fun_add (hp 3 24 x)).fun_sub (hp 5 720 x))
        convert hd using 1; push_cast; ring) (by simp) h5 ht
  have h7 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).fun_sub
          ((((hasDerivAt_id' x).fun_sub (hp 2 6 x)).fun_add (hp 4 120 x)).fun_sub (hp 6 5040 x))
        convert hd using 1; push_cast; ring) (by simp) h6 ht
  have h8 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (fun x => by
        have hd := (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hp 1 2 x)).fun_add (hp 3 24 x)).fun_sub
          (hp 5 720 x)).fun_add (hp 7 40320 x)).fun_sub (Real.hasDerivAt_cos x)
        convert hd using 1; push_cast; ring) (by simp) h7 ht
  have h9 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
      (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (fun x => by
        have hd := (((((hasDerivAt_id' x).fun_sub (hp 2 6 x)).fun_add (hp 4 120 x)).fun_sub
          (hp 6 5040 x)).fun_add (hp 8 362880 x)).fun_sub (Real.hasDerivAt_sin x)
        convert hd using 1; push_cast; ring) (by simp) h8 ht
  have h10 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
      (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).fun_sub
          ((((((hasDerivAt_const x (1 : ℝ)).fun_sub (hp 1 2 x)).fun_add (hp 3 24 x)).fun_sub
            (hp 5 720 x)).fun_add (hp 7 40320 x)).fun_sub (hp 9 3628800 x))
        convert hd using 1; push_cast; ring) (by simp) h9 ht
  have h11 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
      (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).fun_sub
          ((((((hasDerivAt_id' x).fun_sub (hp 2 6 x)).fun_add (hp 4 120 x)).fun_sub
            (hp 6 5040 x)).fun_add (hp 8 362880 x)).fun_sub (hp 10 39916800 x))
        convert hd using 1; push_cast; ring) (by simp) h10 ht
  have h12 : ∀ t, 0 ≤ t → 0 ≤
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 + t ^ 12 / 479001600) -
        Real.cos t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600) - Real.cos x)
      (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
      (fun x => by
        have hd := (((((((hasDerivAt_const x (1 : ℝ)).fun_sub (hp 1 2 x)).fun_add (hp 3 24 x)).fun_sub
          (hp 5 720 x)).fun_add (hp 7 40320 x)).fun_sub (hp 9 3628800 x)).fun_add
          (hp 11 479001600 x)).fun_sub (Real.hasDerivAt_cos x)
        convert hd using 1; push_cast; ring) (by simp) h11 ht
  have h13 : ∀ t, 0 ≤ t → 0 ≤
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 + t ^ 13 / 6227020800) -
        Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800) - Real.sin x)
      (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600) - Real.cos x)
      (fun x => by
        have hd := (((((((hasDerivAt_id' x).fun_sub (hp 2 6 x)).fun_add (hp 4 120 x)).fun_sub
          (hp 6 5040 x)).fun_add (hp 8 362880 x)).fun_sub (hp 10 39916800 x)).fun_add
          (hp 12 6227020800 x)).fun_sub (Real.hasDerivAt_sin x)
        convert hd using 1; push_cast; ring) (by simp) h12 ht
  refine ⟨sub_nonneg.mp (h11 y hy), sub_nonneg.mp (h13 y hy),
    sub_nonneg.mp (h10 y hy), sub_nonneg.mp (h12 y hy)⟩

/-! ### 3. 17-Entry Fixed-Point Table for $j\pi/64$ ($0 \le j \le 16$) -/

def taylorSinLoIv (y : ℤ) : Iv :=
  let Y : Iv := ⟨y, y⟩
  let r := Y
  let r := r.sub ((Y.pow 3).scaleQ 1 6)
  let r := r.add ((Y.pow 5).scaleQ 1 120)
  let r := r.sub ((Y.pow 7).scaleQ 1 5040)
  let r := r.add ((Y.pow 9).scaleQ 1 362880)
  r.sub ((Y.pow 11).scaleQ 1 39916800)

def taylorSinHiIv (y : ℤ) : Iv :=
  let Y : Iv := ⟨y, y⟩
  (taylorSinLoIv y).add ((Y.pow 13).scaleQ 1 6227020800)

def taylorCosLoIv (y : ℤ) : Iv :=
  let Y : Iv := ⟨y, y⟩
  let r := Iv.one
  let r := r.sub ((Y.pow 2).scaleQ 1 2)
  let r := r.add ((Y.pow 4).scaleQ 1 24)
  let r := r.sub ((Y.pow 6).scaleQ 1 720)
  let r := r.add ((Y.pow 8).scaleQ 1 40320)
  r.sub ((Y.pow 10).scaleQ 1 3628800)

def taylorCosHiIv (y : ℤ) : Iv :=
  let Y : Iv := ⟨y, y⟩
  (taylorCosLoIv y).add ((Y.pow 12).scaleQ 1 479001600)

private lemma mem_taylorSinLoIv (y : ℤ) :
    let yr : ℝ := (y : ℝ) / (S : ℝ)
    (taylorSinLoIv y).mem
      (yr - yr ^ 3 / 6 + yr ^ 5 / 120 - yr ^ 7 / 5040 + yr ^ 9 / 362880 - yr ^ 11 / 39916800) := by
  intro yr
  have hY : (⟨y, y⟩ : Iv).mem yr := ⟨le_rfl, le_rfl⟩
  have h3 := Iv.mem_scaleQ (num := 1) (den := 6) (by decide) (Iv.mem_pow hY 3)
  have h5 := Iv.mem_scaleQ (num := 1) (den := 120) (by decide) (Iv.mem_pow hY 5)
  have h7 := Iv.mem_scaleQ (num := 1) (den := 5040) (by decide) (Iv.mem_pow hY 7)
  have h9 := Iv.mem_scaleQ (num := 1) (den := 362880) (by decide) (Iv.mem_pow hY 9)
  have h11 := Iv.mem_scaleQ (num := 1) (den := 39916800) (by decide) (Iv.mem_pow hY 11)
  have hcomb := Iv.mem_sub (Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_sub hY h3) h5) h7) h9) h11
  unfold taylorSinLoIv
  dsimp only
  convert hcomb using 1
  push_cast; ring

private lemma mem_taylorSinHiIv (y : ℤ) :
    let yr : ℝ := (y : ℝ) / (S : ℝ)
    (taylorSinHiIv y).mem
      (yr - yr ^ 3 / 6 + yr ^ 5 / 120 - yr ^ 7 / 5040 + yr ^ 9 / 362880 - yr ^ 11 / 39916800 +
        yr ^ 13 / 6227020800) := by
  intro yr
  have hY : (⟨y, y⟩ : Iv).mem yr := ⟨le_rfl, le_rfl⟩
  have h13 := Iv.mem_scaleQ (num := 1) (den := 6227020800) (by decide) (Iv.mem_pow hY 13)
  have hcomb := Iv.mem_add (mem_taylorSinLoIv y) h13
  unfold taylorSinHiIv
  dsimp only
  convert hcomb using 1
  push_cast; ring

private lemma mem_taylorCosLoIv (y : ℤ) :
    let yr : ℝ := (y : ℝ) / (S : ℝ)
    (taylorCosLoIv y).mem
      (1 - yr ^ 2 / 2 + yr ^ 4 / 24 - yr ^ 6 / 720 + yr ^ 8 / 40320 - yr ^ 10 / 3628800) := by
  intro yr
  have hY : (⟨y, y⟩ : Iv).mem yr := ⟨le_rfl, le_rfl⟩
  have h2 := Iv.mem_scaleQ (num := 1) (den := 2) (by decide) (Iv.mem_pow hY 2)
  have h4 := Iv.mem_scaleQ (num := 1) (den := 24) (by decide) (Iv.mem_pow hY 4)
  have h6 := Iv.mem_scaleQ (num := 1) (den := 720) (by decide) (Iv.mem_pow hY 6)
  have h8 := Iv.mem_scaleQ (num := 1) (den := 40320) (by decide) (Iv.mem_pow hY 8)
  have h10 := Iv.mem_scaleQ (num := 1) (den := 3628800) (by decide) (Iv.mem_pow hY 10)
  have hcomb := Iv.mem_sub (Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_sub Iv.mem_one h2) h4) h6) h8) h10
  unfold taylorCosLoIv
  dsimp only
  convert hcomb using 1
  push_cast; ring

private lemma mem_taylorCosHiIv (y : ℤ) :
    let yr : ℝ := (y : ℝ) / (S : ℝ)
    (taylorCosHiIv y).mem
      (1 - yr ^ 2 / 2 + yr ^ 4 / 24 - yr ^ 6 / 720 + yr ^ 8 / 40320 - yr ^ 10 / 3628800 +
        yr ^ 12 / 479001600) := by
  intro yr
  have hY : (⟨y, y⟩ : Iv).mem yr := ⟨le_rfl, le_rfl⟩
  have h12 := Iv.mem_scaleQ (num := 1) (den := 479001600) (by decide) (Iv.mem_pow hY 12)
  have hcomb := Iv.mem_add (mem_taylorCosLoIv y) h12
  unfold taylorCosHiIv
  dsimp only
  convert hcomb using 1
  push_cast; ring

/-- Precomputed 17-entry fixed-point table for $(\sin(j\pi/64), \cos(j\pi/64))$, $0 \le j \le 16$. -/
def sinCosTbl17 : ℕ → Iv × Iv
  | 0 => (⟨0, 0⟩, ⟨68719476736, 68719476736⟩)
  | 1 => (⟨3371904902, 3371904909⟩, ⟨68636701114, 68636701120⟩)
  | 2 => (⟨6735686591, 6735686598⟩, ⟨68388573670, 68388573676⟩)
  | 3 => (⟨10083241423, 10083241430⟩, ⟨67975692161, 67975692168⟩)
  | 4 => (⟨13406504842, 13406504849⟩, ⟨67399051256, 67399051263⟩)
  | 5 => (⟨16697470816, 16697470823⟩, ⟨66660040135, 66660040141⟩)
  | 6 => (⟨19948211121, 19948211128⟩, ⟨65760439136, 65760439142⟩)
  | 7 => (⟨23150894438, 23150894445⟩, ⟨64702415481, 64702415487⟩)
  | 8 => (⟨26297805225, 26297805232⟩, ⟨63488518038, 63488518045⟩)
  | 9 => (⟨29381362293, 29381362300⟩, ⟨62121671196, 62121671202⟩)
  | 10 => (⟨32394137087, 32394137093⟩, ⟨60605167806, 60605167812⟩)
  | 11 => (⟨35328871566, 35328871574⟩, ⟨58942661257, 58942661264⟩)
  | 12 => (⟨38178495699, 38178495706⟩, ⟨57138156676, 57138156683⟩)
  | 13 => (⟨40936144493, 40936144500⟩, ⟨55196001270, 55196001276⟩)
  | 14 => (⟨43595174530, 43595174537⟩, ⟨53120873862, 53120873870⟩)
  | 15 => (⟨46149179971, 46149179978⟩, ⟨50917773614, 50917773624⟩)
  | 16 => (⟨48592007997, 48592008004⟩, ⟨48592007989, 48592008003⟩)
  | _ => (⟨0, 0⟩, ⟨0, 0⟩)

def checkTbl17Entry (j : ℕ) : Bool :=
  let (sIv, cIv) := sinCosTbl17 j
  let yLo := fdiv ((j : ℤ) * PI_LO) 64
  let yHi := cdiv ((j : ℤ) * PI_HI) 64
  decide (0 ≤ yLo ∧ yHi ≤ S ∧
    sIv.lo ≤ (taylorSinLoIv yLo).lo ∧ (taylorSinHiIv yHi).hi ≤ sIv.hi ∧
    cIv.lo ≤ (taylorCosLoIv yHi).lo ∧ (taylorCosHiIv yLo).hi ≤ cIv.hi)

private theorem tbl17_valid : ∀ j : Fin 17, j.1 = 0 ∨ checkTbl17Entry j.1 = true := by
  decide

lemma sinCosTbl17_mem {j : ℕ} (hj : j ≤ 16) :
    (sinCosTbl17 j).1.mem (Real.sin ((j : ℝ) * Real.pi / 64)) ∧
    (sinCosTbl17 j).2.mem (Real.cos ((j : ℝ) * Real.pi / 64)) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [sinCosTbl17, Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero]
    exact ⟨Iv.mem_zero, Iv.mem_one⟩
  · have hchk := (tbl17_valid ⟨j, by omega⟩).resolve_left hj0
    unfold checkTbl17Entry at hchk
    simp only [decide_eq_true_eq] at hchk
    rcases hchk with ⟨hyLo_nn, hyHi_leS, hsLo, hsHi, hcLo, hcHi⟩
    let yLo : ℤ := fdiv ((j : ℤ) * PI_LO) 64
    let yHi : ℤ := cdiv ((j : ℤ) * PI_HI) 64
    let yLoR : ℝ := (yLo : ℝ) / (S : ℝ)
    let yHiR : ℝ := (yHi : ℝ) / (S : ℝ)
    let θ : ℝ := (j : ℝ) * Real.pi / 64
    have hS := S_posR
    have hyLo_nnR : 0 ≤ yLoR := div_nonneg (by exact_mod_cast hyLo_nn) (le_of_lt hS)
    have hθ_lo : yLoR ≤ θ := by
      have h1 : (yLo : ℝ) ≤ ((j : ℝ) * (PI_LO : ℝ)) / 64 := by
        simpa [yLo] using fdiv_le_divR (a := (j : ℤ) * PI_LO) (b := 64) (by decide)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      have hpi := pi_bounds.1
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      calc
        yLoR ≤ ((j : ℝ) * (PI_LO : ℝ)) / 64 / (S : ℝ) := h2
        _ = (j : ℝ) * ((PI_LO : ℝ) / (S : ℝ)) / 64 := by ring
        _ ≤ (j : ℝ) * Real.pi / 64 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi hj_nn) (by norm_num)
    have hθ_hi : θ ≤ yHiR := by
      have h1 : ((j : ℝ) * (PI_HI : ℝ)) / 64 ≤ (yHi : ℝ) := by
        simpa [yHi] using divR_le_cdiv (a := (j : ℤ) * PI_HI) (b := 64) (by decide)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      have hpi := pi_bounds.2
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      calc
        θ = (j : ℝ) * Real.pi / 64 := rfl
        _ ≤ (j : ℝ) * ((PI_HI : ℝ) / (S : ℝ)) / 64 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi hj_nn) (by norm_num)
        _ = ((j : ℝ) * (PI_HI : ℝ)) / 64 / (S : ℝ) := by ring
        _ ≤ yHiR := h2
    have hyHi_le1 : yHiR ≤ 1 := by
      rw [div_le_one hS]
      exact_mod_cast hyHi_leS
    have hyHi_lt_pi2 : yHiR ≤ Real.pi / 2 := by
      have := Real.pi_gt_three; linarith
    have hyHi_nnR : 0 ≤ yHiR := hyLo_nnR.trans (hθ_lo.trans hθ_hi)
    have hsin_mono_lo : Real.sin yLoR ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (hθ_hi.trans hyHi_lt_pi2) hθ_lo
    have hsin_mono_hi : Real.sin θ ≤ Real.sin yHiR :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hyHi_lt_pi2 hθ_hi
    have hcos_anti_lo : Real.cos yHiR ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi (hyLo_nnR.trans hθ_lo) (by linarith [Real.pi_pos]) hθ_hi
    have hcos_anti_hi : Real.cos θ ≤ Real.cos yLoR :=
      Real.cos_le_cos_of_nonneg_of_le_pi hyLo_nnR (by linarith [Real.pi_pos]) hθ_lo
    have htLo := sin_cos_taylor_bounds hyLo_nnR
    have htHi := sin_cos_taylor_bounds hyHi_nnR
    have hmSLo := mem_taylorSinLoIv yLo
    have hmSHi := mem_taylorSinHiIv yHi
    have hmCLo := mem_taylorCosLoIv yHi
    have hmCHi := mem_taylorCosHiIv yLo
    constructor
    · constructor
      · have hcast : ((sinCosTbl17 j).1.lo : ℝ) / (S : ℝ) ≤ ((taylorSinLoIv yLo).lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hsLo) (le_of_lt hS)
        exact hcast.trans (hmSLo.1.trans (htLo.1.trans hsin_mono_lo))
      · have hcast : ((taylorSinHiIv yHi).hi : ℝ) / (S : ℝ) ≤ ((sinCosTbl17 j).1.hi : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hsHi) (le_of_lt hS)
        exact hsin_mono_hi.trans (htHi.2.1.trans (hmSHi.2.trans hcast))
    · constructor
      · have hcast : ((sinCosTbl17 j).2.lo : ℝ) / (S : ℝ) ≤ ((taylorCosLoIv yHi).lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcLo) (le_of_lt hS)
        exact hcast.trans (hmCLo.1.trans (htHi.2.2.1.trans hcos_anti_lo))
      · have hcast : ((taylorCosHiIv yLo).hi : ℝ) / (S : ℝ) ≤ ((sinCosTbl17 j).2.hi : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcHi) (le_of_lt hS)
        exact hcos_anti_hi.trans (htLo.2.2.2.trans (hmCHi.2.trans hcast))

/-! ### 4. Extension to ALL Integer Multiples $n\pi/64$ via Quadrant & $\pi/4$ Symmetry -/

def sinCosQ0 (rem : ℕ) : Iv × Iv :=
  if rem ≤ 16 then sinCosTbl17 rem
  else ((sinCosTbl17 (32 - rem)).2, (sinCosTbl17 (32 - rem)).1)

/-- Encloses $(\sin(n\pi/64), \cos(n\pi/64))$ for ANY integer $n \in \mathbb{Z}$ in $O(1)$. -/
def sinCosPi64 (n : ℤ) : Iv × Iv :=
  let r : ℕ := (n.emod 128).toNat
  let q : ℕ := r / 32
  let rem : ℕ := r % 32
  let p := sinCosQ0 rem
  match q with
  | 0 => (p.1, p.2)
  | 1 => (p.2, p.1.neg)
  | 2 => (p.1.neg, p.2.neg)
  | _ => (p.2.neg, p.1)

private lemma sinCosQ0_mem {rem : ℕ} (hrem : rem < 32) :
    (sinCosQ0 rem).1.mem (Real.sin ((rem : ℝ) * Real.pi / 64)) ∧
    (sinCosQ0 rem).2.mem (Real.cos ((rem : ℝ) * Real.pi / 64)) := by
  unfold sinCosQ0
  split_ifs with h16
  · exact sinCosTbl17_mem h16
  · have h32 : 32 - rem ≤ 16 := by omega
    have hm := sinCosTbl17_mem h32
    have hcomp : (rem : ℝ) * Real.pi / 64 = Real.pi / 2 - ((32 - rem : ℕ) : ℝ) * Real.pi / 64 := by
      have hsub : ((32 - rem : ℕ) : ℝ) = 32 - (rem : ℝ) := Nat.cast_sub (by omega)
      rw [hsub]; ring
    rw [hcomp, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    exact ⟨hm.2, hm.1⟩

lemma sinCosPi64_mem (n : ℤ) :
    (sinCosPi64 n).1.mem (Real.sin ((n : ℝ) * Real.pi / 64)) ∧
    (sinCosPi64 n).2.mem (Real.cos ((n : ℝ) * Real.pi / 64)) := by
  let r : ℕ := (n.emod 128).toNat
  have hr_nonneg : (0 : ℤ) ≤ n.emod 128 := Int.emod_nonneg n (by decide)
  have hr_lt_Z : n.emod 128 < 128 := Int.emod_lt_of_pos n (by decide)
  have hr_cast : (r : ℤ) = n.emod 128 := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < 128 := by omega
  let k : ℤ := n / 128
  have hn_eq : n = 128 * k + (r : ℤ) := by
    have h := Int.mul_ediv_add_emod n 128
    have hmod : n % 128 = n.emod 128 := rfl
    rw [hmod, ← hr_cast] at h
    dsimp [k]
    linarith
  have hangle_shift : (n : ℝ) * Real.pi / 64 = (r : ℝ) * Real.pi / 64 + (k : ℝ) * (2 * Real.pi) := by
    have hnR : (n : ℝ) = 128 * (k : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
    rw [hnR]; ring
  rw [hangle_shift, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hrem_lt : r % 32 < 32 := Nat.mod_lt r (by decide)
  have hbase := sinCosQ0_mem hrem_lt
  have hq_lt : r / 32 < 4 := by omega
  have hr_split : (r : ℝ) * Real.pi / 64 =
      ((r % 32 : ℕ) : ℝ) * Real.pi / 64 + ((r / 32 : ℕ) : ℝ) * (Real.pi / 2) := by
    have hqr : r = 32 * (r / 32) + r % 32 := by omega
    have hqrR : (r : ℝ) = 32 * ((r / 32 : ℕ) : ℝ) + ((r % 32 : ℕ) : ℝ) := by exact_mod_cast hqr
    rw [hqrR]; ring
  rw [hr_split]
  unfold sinCosPi64
  dsimp only
  change (match r / 32 with
    | 0 => ((sinCosQ0 (r % 32)).1, (sinCosQ0 (r % 32)).2)
    | 1 => ((sinCosQ0 (r % 32)).2, (sinCosQ0 (r % 32)).1.neg)
    | 2 => ((sinCosQ0 (r % 32)).1.neg, (sinCosQ0 (r % 32)).2.neg)
    | _ => ((sinCosQ0 (r % 32)).2.neg, (sinCosQ0 (r % 32)).1)).1.mem _ ∧
    (match r / 32 with
    | 0 => ((sinCosQ0 (r % 32)).1, (sinCosQ0 (r % 32)).2)
    | 1 => ((sinCosQ0 (r % 32)).2, (sinCosQ0 (r % 32)).1.neg)
    | 2 => ((sinCosQ0 (r % 32)).1.neg, (sinCosQ0 (r % 32)).2.neg)
    | _ => ((sinCosQ0 (r % 32)).2.neg, (sinCosQ0 (r % 32)).1)).2.mem _
  generalize hq : r / 32 = q at hq_lt ⊢
  rcases q with _ | _ | _ | _ | q'
  · simp only [Nat.cast_zero, zero_mul, add_zero]
    exact hbase
  · have h1 : ((0 + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 := by norm_num
    rw [h1, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    exact ⟨hbase.2, Iv.mem_neg hbase.1⟩
  · have hpi2 : ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi := by norm_num; ring
    rw [hpi2, Real.sin_add_pi, Real.cos_add_pi]
    exact ⟨Iv.mem_neg hbase.1, Iv.mem_neg hbase.2⟩
  · have h3pi2 : ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 := by norm_num; ring
    rw [h3pi2, ← add_assoc, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      Real.cos_add_pi, Real.sin_add_pi, neg_neg]
    exact ⟨Iv.mem_neg hbase.2, hbase.1⟩
  · omega

/-! ### 5. Exact Subinterval Enclosures of $\frac{1}{2\pi}\int_{I_m} \cos(kt)\,dt$ and $\sin(kt)\,dt$ -/

/-- Encloses $\left(\frac{1}{2\pi}\int_{2\pi m/M}^{2\pi(m+1)/M} \cos(kt)\,dt,\;
\frac{1}{2\pi}\int_{2\pi m/M}^{2\pi(m+1)/M} \sin(kt)\,dt\right)$ for any $M \mid 128$. -/
def intExpIv (k : ℤ) (M m : ℕ) : Iv × Iv :=
  if k = 0 then
    let v : ℤ := fdiv S (M : ℤ)
    (⟨v, v⟩, Iv.zero)
  else
    let step : ℕ := 128 / M
    let (s0, c0) := sinCosPi64 (k * (m : ℤ) * (step : ℤ))
    let (s1, c1) := sinCosPi64 (k * ((m + 1 : ℕ) : ℤ) * (step : ℤ))
    let ak : ℤ := (Int.natAbs k : ℤ)
    let invPos : Iv := ⟨fdiv (S * S) (2 * ak * PI_HI), cdiv (S * S) (2 * ak * PI_LO)⟩
    let invIv : Iv := if 0 < k then invPos else invPos.neg
    ((s1.sub s0).mul invIv, (c0.sub c1).mul invIv)

private lemma inv_two_pi_k_mem {k : ℤ} (hk : k ≠ 0) :
    let ak : ℤ := (Int.natAbs k : ℤ)
    let invPos : Iv := ⟨fdiv (S * S) (2 * ak * PI_HI), cdiv (S * S) (2 * ak * PI_LO)⟩
    (if 0 < k then invPos else invPos.neg).mem (1 / (2 * Real.pi * (k : ℝ))) := by
  intro ak invPos
  have hS := S_posR
  have hak_pos : (0 : ℤ) < ak := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hk)
  have hakR : (0 : ℝ) < (ak : ℝ) := by exact_mod_cast hak_pos
  have hPI_LO_pos : (0 : ℤ) < PI_LO := by decide
  have hPI_HI_pos : (0 : ℤ) < PI_HI := by decide
  have hdenLo : (0 : ℤ) < 2 * ak * PI_LO := by positivity
  have hdenHi : (0 : ℤ) < 2 * ak * PI_HI := by positivity
  have hinvPos : invPos.mem (1 / (2 * Real.pi * (ak : ℝ))) := by
    unfold Iv.mem
    dsimp only [invPos]
    constructor
    · have h1 := fdiv_le_divR (a := S * S) hdenHi
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      have hpi := pi_bounds.2
      have hPI_HI_R : (0 : ℝ) < (PI_HI : ℝ) := by exact_mod_cast hPI_HI_pos
      have hstep : ((S * S : ℤ) : ℝ) / ((2 * ak * PI_HI : ℤ) : ℝ) / (S : ℝ) =
          1 / (2 * ((PI_HI : ℝ) / (S : ℝ)) * (ak : ℝ)) := by
        push_cast; field_simp
      rw [hstep] at h2
      have h3 : 1 / (2 * ((PI_HI : ℝ) / (S : ℝ)) * (ak : ℝ)) ≤ 1 / (2 * Real.pi * (ak : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact h2.trans h3
    · have h1 := divR_le_cdiv (a := S * S) hdenLo
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      have hpi := pi_bounds.1
      have hPI_LO_R : (0 : ℝ) < (PI_LO : ℝ) := by exact_mod_cast hPI_LO_pos
      have hstep : ((S * S : ℤ) : ℝ) / ((2 * ak * PI_LO : ℤ) : ℝ) / (S : ℝ) =
          1 / (2 * ((PI_LO : ℝ) / (S : ℝ)) * (ak : ℝ)) := by
        push_cast; field_simp
      rw [hstep] at h2
      have h3 : 1 / (2 * Real.pi * (ak : ℝ)) ≤ 1 / (2 * ((PI_LO : ℝ) / (S : ℝ)) * (ak : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact h3.trans h2
  split_ifs with hkpos
  · have hkeqZ : k = ak := by dsimp [ak]; omega
    have hkeq : (k : ℝ) = (ak : ℝ) := by exact_mod_cast hkeqZ
    rwa [hkeq]
  · have hkeqZ : (ak : ℤ) = -k := by dsimp [ak]; omega
    have hkeq : (k : ℝ) = -(ak : ℝ) := by
      have hR : (ak : ℝ) = -(k : ℝ) := by exact_mod_cast hkeqZ
      linarith
    rw [hkeq]
    have hval : 1 / (2 * Real.pi * -(ak : ℝ)) = -(1 / (2 * Real.pi * (ak : ℝ))) := by ring
    rw [hval]
    exact Iv.mem_neg hinvPos

private lemma integral_cos_mul_int {k : ℤ} (hk : k ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.cos ((k : ℝ) * t) =
      (Real.sin ((k : ℝ) * b) - Real.sin ((k : ℝ) * a)) / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) t := by
      simpa using (hasDerivAt_id' t).const_mul (k : ℝ)
    have h2 := ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t h1).div_const (k : ℝ)
    have hval : Real.cos ((k : ℝ) * t) * (k : ℝ) / (k : ℝ) = Real.cos ((k : ℝ) * t) :=
      mul_div_cancel_right₀ _ hkR
    rwa [hval] at h2
  have hcont : Continuous (fun t : ℝ => Real.cos ((k : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b), sub_div]

private lemma integral_sin_mul_int {k : ℤ} (hk : k ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.sin ((k : ℝ) * t) =
      (Real.cos ((k : ℝ) * a) - Real.cos ((k : ℝ) * b)) / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.cos ((k : ℝ) * x) / (k : ℝ))) (Real.sin ((k : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) t := by
      simpa using (hasDerivAt_id' t).const_mul (k : ℝ)
    have h2 := (((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t h1).div_const (k : ℝ)).neg
    have hval : -(-Real.sin ((k : ℝ) * t) * (k : ℝ) / (k : ℝ)) = Real.sin ((k : ℝ) * t) := by
      field_simp
    rwa [hval] at h2
  have hcont : Continuous (fun t : ℝ => Real.sin ((k : ℝ) * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

/-- Soundness of `intExpIv` for any $k \in \mathbb{Z}$, $M \mid 128$ ($M > 0$), and $m \in \mathbb{N}$. -/
lemma intExpIv_mem (k : ℤ) {M : ℕ} (hM_pos : 0 < M) (hM_div : M ∣ 128) (m : ℕ) :
    (intExpIv k M m).1.mem
      ((1 / (2 * Real.pi)) *
        ∫ t in (2 * Real.pi * (m : ℝ) / (M : ℝ))..(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)),
          Real.cos ((k : ℝ) * t)) ∧
    (intExpIv k M m).2.mem
      ((1 / (2 * Real.pi)) *
        ∫ t in (2 * Real.pi * (m : ℝ) / (M : ℝ))..(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)),
          Real.sin ((k : ℝ) * t)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold intExpIv
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_zero]
    have hdiff : (1 / (2 * Real.pi)) *
        (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ) - 2 * Real.pi * (m : ℝ) / (M : ℝ)) =
        1 / (M : ℝ) := by
      push_cast; field_simp; ring
    rw [hdiff]
    have hdivS : (M : ℤ) ∣ S := by
      have h1 : (M : ℤ) ∣ 128 := by exact_mod_cast hM_div
      exact dvd_trans h1 (by decide : (128 : ℤ) ∣ S)
    obtain ⟨q, hq⟩ := hdivS
    have hfq : fdiv S (M : ℤ) = q := by
      unfold fdiv
      rw [hq, Int.mul_ediv_cancel_left q (by exact_mod_cast hM_pos.ne')]
    have hS_eq : (S : ℝ) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hq_ne : (q : ℝ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hS_eq; exact S_neR hS_eq
    have hqR : (q : ℝ) / (S : ℝ) = 1 / (M : ℝ) := by
      rw [hS_eq]; field_simp
    refine ⟨?_, Iv.mem_zero⟩
    unfold Iv.mem
    dsimp only
    rw [hfq, hqR]
    exact ⟨le_rfl, le_rfl⟩
  · simp only [hk0, ↓reduceIte]
    let step : ℕ := 128 / M
    have hstep_mul : M * step = 128 := Nat.mul_div_cancel' hM_div
    have h128 : (M : ℝ) * (step : ℝ) = 128 := by exact_mod_cast hstep_mul
    have hM_ne : (M : ℝ) ≠ 0 := hMR.ne'
    have ha_eq : (k : ℝ) * (2 * Real.pi * (m : ℝ) / (M : ℝ)) =
        ((k * (m : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64 := by
      push_cast
      have hdiv : (step : ℝ) / 64 = 2 / (M : ℝ) := by
        field_simp; linarith
      calc
        (k : ℝ) * (2 * Real.pi * (m : ℝ) / (M : ℝ))
          = (k : ℝ) * (m : ℝ) * Real.pi * (2 / (M : ℝ)) := by ring
        _ = (k : ℝ) * (m : ℝ) * Real.pi * ((step : ℝ) / 64) := by rw [← hdiv]
        _ = (k : ℝ) * (m : ℝ) * (step : ℝ) * Real.pi / 64 := by ring
    have hb_eq : (k : ℝ) * (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)) =
        ((k * ((m + 1 : ℕ) : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64 := by
      push_cast
      have hdiv : (step : ℝ) / 64 = 2 / (M : ℝ) := by
        field_simp; linarith
      calc
        (k : ℝ) * (2 * Real.pi * ((m : ℝ) + 1) / (M : ℝ))
          = (k : ℝ) * ((m : ℝ) + 1) * Real.pi * (2 / (M : ℝ)) := by ring
        _ = (k : ℝ) * ((m : ℝ) + 1) * Real.pi * ((step : ℝ) / 64) := by rw [← hdiv]
        _ = (k : ℝ) * ((m : ℝ) + 1) * (step : ℝ) * Real.pi / 64 := by ring
    rw [integral_cos_mul_int hk0, integral_sin_mul_int hk0, ha_eq, hb_eq]
    have hsc0 := sinCosPi64_mem (k * (m : ℤ) * (step : ℤ))
    have hsc1 := sinCosPi64_mem (k * ((m + 1 : ℕ) : ℤ) * (step : ℤ))
    have hinv := inv_two_pi_k_mem hk0
    have hre_eq : (1 / (2 * Real.pi)) *
        ((Real.sin (((k * ((m + 1 : ℕ) : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64) -
          Real.sin (((k * (m : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64)) / (k : ℝ)) =
        (Real.sin (((k * ((m + 1 : ℕ) : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64) -
          Real.sin (((k * (m : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64)) *
        (1 / (2 * Real.pi * (k : ℝ))) := by ring
    have him_eq : (1 / (2 * Real.pi)) *
        ((Real.cos (((k * (m : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64) -
          Real.cos (((k * ((m + 1 : ℕ) : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64)) / (k : ℝ)) =
        (Real.cos (((k * (m : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64) -
          Real.cos (((k * ((m + 1 : ℕ) : ℤ) * (step : ℤ) : ℤ) : ℝ) * Real.pi / 64)) *
        (1 / (2 * Real.pi * (k : ℝ))) := by ring
    rw [hre_eq, him_eq]
    exact ⟨Iv.mem_mul (Iv.mem_sub hsc1.1 hsc0.1) hinv, Iv.mem_mul (Iv.mem_sub hsc0.2 hsc1.2) hinv⟩

end Erdos513.TrigBounds
