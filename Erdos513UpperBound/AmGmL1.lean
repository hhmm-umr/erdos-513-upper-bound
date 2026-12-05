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

public import Erdos513UpperBound.JumpRadii
public import Erdos513UpperBound.TrigBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Piecewise AM–GM $L^1$ Norm Upper Bounds for Trigonometric Polynomials

Proves the piecewise AM–GM integral inequality
$$\frac{1}{2\pi}\int_0^{2\pi} \|T(t)\|\,dt \le
  \sum_{m=0}^{M-1}\left(\frac{1}{2 r_m}\cdot\frac{1}{2\pi}\int_{I_m} \|T(t)\|^2\,dt
  + \frac{r_m}{2 M}\right),$$
bridges it to the fixed-point integral bounds in `Erdos513UpperBound.TrigBounds`,
proves reversal and conjugation $L^1$ invariance, and certifies by pure-kernel `decide`
all 19 trigonometric polynomials used in Lemmas 4 and 5:
- $T_{\mathrm{sym}}$ (`L = 1` isolated-step elimination),
- all 7 polynomials `P5R` (and reversed `P5L`),
- all 11 polynomials `P6`.
-/

@[expose] public section

open MeasureTheory Set
open Erdos513.TrigBounds Erdos513.JumpRadii

namespace Erdos513.AmGmL1

/-! ### 1. General Piecewise AM–GM $L^1$ Integral Bound -/

/-- Piecewise AM–GM inequality on $[0, 2\pi]$ partitioned into $M$ equal subintervals. -/
theorem amgm_subinterval_integral_le {T : ℝ → ℂ} (hT : Continuous T)
    {M : ℕ} (hM : 0 < M) (r : ℕ → ℝ) (hr : ∀ m < M, 0 < r m) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖T t‖ ≤
      ∑ m ∈ Finset.range M,
        ((1 / (2 * r m)) *
          ((1 / (2 * Real.pi)) *
            ∫ t in (2 * Real.pi * (m : ℝ) / (M : ℝ))..(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)),
              ‖T t‖ ^ 2) +
          r m / (2 * (M : ℝ))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let pts : ℕ → ℝ := fun m => 2 * Real.pi * (m : ℝ) / (M : ℝ)
  have hsplit : ∑ m ∈ Finset.range M, ∫ t in pts m..pts (m + 1), ‖T t‖ =
      ∫ t in pts 0..pts M, ‖T t‖ :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hT.norm.intervalIntegrable _ _
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsM : pts M = 2 * Real.pi := by
    dsimp [pts]; field_simp
  rw [hpts0, hptsM] at hsplit
  rw [← hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_lt : m < M := Finset.mem_range.mp hm
  have hrm : 0 < r m := hr m hm_lt
  have hle_ab : pts m ≤ pts (m + 1) := by
    dsimp [pts]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (le_of_lt hpi)) (le_of_lt hMR)
    exact_mod_cast Nat.le_succ m
  have hpt : ∀ t ∈ Set.Icc (pts m) (pts (m + 1)),
      ‖T t‖ ≤ (1 / (2 * r m)) * ‖T t‖ ^ 2 + r m / 2 := by
    intro t _
    have hsq : 0 ≤ (‖T t‖ - r m) ^ 2 := sq_nonneg _
    have h2r : 0 < 2 * r m := by positivity
    rw [← mul_le_mul_iff_of_pos_left h2r]
    have hlhs : 2 * r m * ((1 / (2 * r m)) * ‖T t‖ ^ 2 + r m / 2) = ‖T t‖ ^ 2 + (r m) ^ 2 := by
      field_simp
    rw [hlhs]
    nlinarith
  have hint_le : ∫ t in pts m..pts (m + 1), ‖T t‖ ≤
      ∫ t in pts m..pts (m + 1), ((1 / (2 * r m)) * ‖T t‖ ^ 2 + r m / 2) :=
    intervalIntegral.integral_mono_on hle_ab (hT.norm.intervalIntegrable _ _)
      (((continuous_const.mul (hT.norm.pow 2)).add continuous_const).intervalIntegrable _ _) hpt
  have hint_eval : ∫ t in pts m..pts (m + 1), ((1 / (2 * r m)) * ‖T t‖ ^ 2 + r m / 2) =
      (1 / (2 * r m)) * (∫ t in pts m..pts (m + 1), ‖T t‖ ^ 2) +
        (r m / 2) * (2 * Real.pi / (M : ℝ)) := by
    have hia : IntervalIntegrable (fun t => (1 / (2 * r m)) * ‖T t‖ ^ 2) volume (pts m) (pts (m + 1)) :=
      (continuous_const.mul (hT.norm.pow 2)).intervalIntegrable _ _
    have hib : IntervalIntegrable (fun _ : ℝ => r m / 2) volume (pts m) (pts (m + 1)) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hia hib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hlen : pts (m + 1) - pts m = 2 * Real.pi / (M : ℝ) := by
      dsimp [pts]; push_cast; field_simp; ring
    rw [hlen]; ring
  rw [hint_eval] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  have hrhs_eq : 1 / (2 * Real.pi) *
      ((1 / (2 * r m)) * (∫ t in pts m..pts (m + 1), ‖T t‖ ^ 2) +
        (r m / 2) * (2 * Real.pi / (M : ℝ))) =
      (1 / (2 * r m)) * ((1 / (2 * Real.pi)) * ∫ t in pts m..pts (m + 1), ‖T t‖ ^ 2) +
        r m / (2 * (M : ℝ)) := by
    field_simp
  exact hmul.trans_eq hrhs_eq

/-! ### 2. Rational-Coefficient Trigonometric Polynomials & Exact $|T|^2$ Expansion -/

/-- A trigonometric polynomial term $(f, a, b)$ representing $\frac{a + b i}{\mathrm{cden}} e^{-i f t}$. -/
abbrev PolyTerm := ℤ × ℤ × ℤ

/-- Evaluate $\sum_{(f,a,b) \in \mathrm{terms}} \frac{a + b i}{\mathrm{cden}} e^{-i f t}$. -/
noncomputable def polyTrigEval (cden : ℤ) (terms : List PolyTerm) (t : ℝ) : ℂ :=
  terms.foldr (fun p acc =>
    ((((p.2.1 : ℝ) / (cden : ℝ) : ℂ) + (((p.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I)) + acc) 0

private lemma polyTrigEval_nil (cden : ℤ) (t : ℝ) : polyTrigEval cden [] t = 0 := rfl

private lemma polyTrigEval_cons (cden : ℤ) (p : PolyTerm) (rest : List PolyTerm) (t : ℝ) :
    polyTrigEval cden (p :: rest) t =
      ((((p.2.1 : ℝ) / (cden : ℝ) : ℂ) + (((p.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I)) + polyTrigEval cden rest t := rfl

lemma continuous_polyTrigEval (cden : ℤ) (terms : List PolyTerm) :
    Continuous (polyTrigEval cden terms) := by
  induction terms with
  | nil => exact continuous_const
  | cons p rest ih =>
    have hfun : polyTrigEval cden (p :: rest) = fun (t : ℝ) =>
        ((((p.2.1 : ℝ) / (cden : ℝ) : ℂ) + (((p.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I)) + polyTrigEval cden rest t := by
      ext (t : ℝ); exact polyTrigEval_cons cden p rest t
    rw [hfun]
    refine (continuous_const.mul ?_).add ih
    simpa [Int.cast_neg] using continuous_exp_int_mul_I (-p.1)

lemma periodic_polyTrigEval (cden : ℤ) (terms : List PolyTerm) :
    Function.Periodic (polyTrigEval cden terms) (2 * Real.pi) := by
  intro t
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    rw [polyTrigEval_cons, polyTrigEval_cons, ih]
    congr 2
    have h := periodic_exp_int_mul_I (-p.1) t
    simpa [Int.cast_neg] using h

/-- Complex coefficient $(a + bi)/\mathrm{cden}$ of a `PolyTerm`. -/
noncomputable def termCoeffC (cden : ℤ) (a b : ℤ) : ℂ :=
  (((a : ℝ) / (cden : ℝ) : ℂ) + (((b : ℝ) / (cden : ℝ) : ℂ) * Complex.I))

private lemma polyTrigEval_eq_list_sum (cden : ℤ) (terms : List PolyTerm) (t : ℝ) :
    polyTrigEval cden terms t =
      (terms.map fun p =>
        termCoeffC cden p.2.1 p.2.2 * Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I)).sum := by
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    rw [polyTrigEval_cons, ih]
    rfl

private lemma list_sum_conj (L : List ℂ) :
    starRingEnd ℂ L.sum = (L.map (starRingEnd ℂ)).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma list_sum_mul_conj (L M : List ℂ) :
    L.sum * (M.map (starRingEnd ℂ)).sum =
      (L.map fun w => (M.map fun z => w * starRingEnd ℂ z).sum).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, add_mul, List.map_cons]
    rw [ih]
    congr 1
    clear ih
    induction M with
    | nil => simp
    | cons b m ihm => simp [mul_add, ihm]

private lemma norm_sq_list_sum (L : List ℂ) :
    ‖L.sum‖ ^ 2 = (L.map fun w => (L.map fun z => (w * starRingEnd ℂ z).re).sum).sum := by
  have h1 : ((‖L.sum‖ ^ 2 : ℝ) : ℂ) = L.sum * starRingEnd ℂ L.sum := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hmul : L.sum * starRingEnd ℂ L.sum =
      (L.map fun w => (L.map fun z => w * starRingEnd ℂ z).sum).sum := by
    rw [list_sum_conj, list_sum_mul_conj]
  have hre := congr_arg Complex.re (h1.trans hmul)
  rw [Complex.ofReal_re] at hre
  have hsum_re : ∀ xs : List ℂ, xs.sum.re = (xs.map Complex.re).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [hre, hsum_re]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun w _ => ?_
  dsimp only [Function.comp_def]
  rw [hsum_re, List.map_map]
  rfl

/-- Exact cosine coefficient of $|T(t)|^2$ (scaled by `cden^2`) at integer frequency $k \ge 0$. -/
def sqCosCoeff (terms : List PolyTerm) (k : ℕ) : ℤ :=
  terms.foldl (fun acc p =>
    terms.foldl (fun acc' q =>
      if (q.1 - p.1).natAbs = k then acc' + (p.2.1 * q.2.1 + p.2.2 * q.2.2) else acc') acc) 0

/-- Exact sine coefficient of $|T(t)|^2$ (scaled by `cden^2`) at integer frequency $k \ge 1$. -/
def sqSinCoeff (terms : List PolyTerm) (k : ℕ) : ℤ :=
  terms.foldl (fun acc p =>
    terms.foldl (fun acc' q =>
      if (q.1 - p.1).natAbs = k then
        let pi := p.2.2 * q.2.1 - p.2.1 * q.2.2
        if 0 < q.1 - p.1 then acc' - pi else acc' + pi
      else acc') acc) 0

private lemma foldl_add_shift {α : Type*} (L : List α) (f : α → ℤ) (init : ℤ) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ring

private lemma sqCosCoeff_eq_sum (terms : List PolyTerm) (k : ℕ) :
    sqCosCoeff terms k =
      (terms.map fun p => (terms.map fun q =>
        if (q.1 - p.1).natAbs = k then p.2.1 * q.2.1 + p.2.2 * q.2.2 else 0).sum).sum := by
  unfold sqCosCoeff
  have hinner : ∀ (p : PolyTerm) (init : ℤ),
      terms.foldl (fun acc' (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then acc' + (p.2.1 * q.2.1 + p.2.2 * q.2.2) else acc') init =
      init + (terms.map fun (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then p.2.1 * q.2.1 + p.2.2 * q.2.2 else 0).sum := by
    intro p init
    have hstep : (fun (acc' : ℤ) (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then acc' + (p.2.1 * q.2.1 + p.2.2 * q.2.2) else acc') =
        fun (acc' : ℤ) (q : PolyTerm) => acc' + (if (q.1 - p.1).natAbs = k then p.2.1 * q.2.1 + p.2.2 * q.2.2 else 0) := by
      ext acc' q; split_ifs <;> ring
    rw [hstep]
    exact foldl_add_shift terms _ init
  have houter : (fun (acc : ℤ) (p : PolyTerm) =>
      terms.foldl (fun acc' (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then acc' + (p.2.1 * q.2.1 + p.2.2 * q.2.2) else acc') acc) =
      fun (acc : ℤ) (p : PolyTerm) => acc + (terms.map fun (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then p.2.1 * q.2.1 + p.2.2 * q.2.2 else 0).sum := by
    ext acc p; exact hinner p acc
  rw [houter, foldl_add_shift, zero_add]

private lemma sqSinCoeff_eq_sum (terms : List PolyTerm) (k : ℕ) :
    sqSinCoeff terms k =
      (terms.map fun p => (terms.map fun q =>
        if (q.1 - p.1).natAbs = k then
          if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
          else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
        else 0).sum).sum := by
  unfold sqSinCoeff
  have hinner : ∀ (p : PolyTerm) (init : ℤ),
      terms.foldl (fun acc' (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then
          let pi := p.2.2 * q.2.1 - p.2.1 * q.2.2
          if 0 < q.1 - p.1 then acc' - pi else acc' + pi
        else acc') init =
      init + (terms.map fun (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then
          if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
          else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
        else 0).sum := by
    intro p init
    have hstep : (fun (acc' : ℤ) (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then
          let pi := p.2.2 * q.2.1 - p.2.1 * q.2.2
          if 0 < q.1 - p.1 then acc' - pi else acc' + pi
        else acc') =
        fun (acc' : ℤ) (q : PolyTerm) => acc' + (if (q.1 - p.1).natAbs = k then
          if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
          else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
        else 0) := by
      ext acc' q; split_ifs <;> ring
    rw [hstep]
    exact foldl_add_shift terms _ init
  have houter : (fun (acc : ℤ) (p : PolyTerm) =>
      terms.foldl (fun acc' (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then
          let pi := p.2.2 * q.2.1 - p.2.1 * q.2.2
          if 0 < q.1 - p.1 then acc' - pi else acc' + pi
        else acc') acc) =
      fun (acc : ℤ) (p : PolyTerm) => acc + (terms.map fun (q : PolyTerm) =>
        if (q.1 - p.1).natAbs = k then
          if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
          else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
        else 0).sum := by
    ext acc p; exact hinner p acc
  rw [houter, foldl_add_shift, zero_add]

private lemma pair_re_eq (cden : ℤ) (p q : PolyTerm) (t : ℝ)
    (hspan : (q.1 - p.1).natAbs ≤ 5) :
    ((termCoeffC cden p.2.1 p.2.2 * Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I)) *
      starRingEnd ℂ (termCoeffC cden q.2.1 q.2.2 * Complex.exp (-(q.1 : ℂ) * (t : ℂ) * Complex.I))).re =
    ((1 : ℝ) / ((cden : ℝ) * (cden : ℝ))) *
      (((if (q.1 - p.1).natAbs = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) +
       ∑ k ∈ Finset.Icc 1 5,
         (((if (q.1 - p.1).natAbs = k then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) *
            Real.cos ((k : ℝ) * t) +
          ((if (q.1 - p.1).natAbs = k then
              if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
              else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
            else 0 : ℤ) : ℝ) * Real.sin ((k : ℝ) * t))) := by
  have hstar : starRingEnd ℂ (termCoeffC cden q.2.1 q.2.2 * Complex.exp (-(q.1 : ℂ) * (t : ℂ) * Complex.I)) =
      (((q.2.1 : ℝ) / (cden : ℝ) : ℂ) - (((q.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((q.1 : ℂ) * (t : ℂ) * Complex.I) := by
    unfold termCoeffC
    rw [map_mul, map_add, map_mul, Complex.conj_I, ← Complex.exp_conj]
    simp only [Complex.conj_ofReal, map_div₀, map_neg, map_mul, map_intCast, Complex.conj_I]
    congr 1
    · ring
    · congr 1; ring
  rw [hstar]
  have hexp : Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I) *
      Complex.exp ((q.1 : ℂ) * (t : ℂ) * Complex.I) =
      Complex.exp (((((q.1 - p.1 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hprod : (termCoeffC cden p.2.1 p.2.2 * Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I)) *
      ((((q.2.1 : ℝ) / (cden : ℝ) : ℂ) - (((q.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((q.1 : ℂ) * (t : ℂ) * Complex.I)) =
      (termCoeffC cden p.2.1 p.2.2 *
        (((q.2.1 : ℝ) / (cden : ℝ) : ℂ) - (((q.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I))) *
        Complex.exp (((((q.1 - p.1 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← hexp]; ring
  rw [hprod, Complex.exp_mul_I]
  unfold termCoeffC
  have hre_lhs : (((((p.2.1 : ℝ) / (cden : ℝ) : ℂ) + ((p.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I) *
        (((q.2.1 : ℝ) / (cden : ℝ) : ℂ) - ((q.2.2 : ℝ) / (cden : ℝ) : ℂ) * Complex.I)) *
        (Complex.cos (((((q.1 - p.1 : ℤ) : ℝ) * t : ℝ) : ℂ)) +
          Complex.sin (((((q.1 - p.1 : ℤ) : ℝ) * t : ℝ) : ℂ)) * Complex.I)).re =
      (1 / ((cden : ℝ) * (cden : ℝ))) *
        (((p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) : ℝ) * Real.cos (((q.1 - p.1 : ℤ) : ℝ) * t) -
         ((p.2.2 * q.2.1 - p.2.1 * q.2.2 : ℤ) : ℝ) * Real.sin (((q.1 - p.1 : ℤ) : ℝ) * t)) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
    push_cast
    ring
  rw [hre_lhs]
  congr 1
  let d : ℤ := q.1 - p.1
  let k0 : ℕ := d.natAbs
  have hk0_le : k0 ≤ 5 := hspan
  by_cases hd0 : k0 = 0
  · have hd_zero : d = 0 := Int.natAbs_eq_zero.mp hd0
    have hsum0 : ∑ k ∈ Finset.Icc 1 5,
        (((if k0 = k then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) * Real.cos ((k : ℝ) * t) +
         ((if k0 = k then if 0 < d then -(p.2.2 * q.2.1 - p.2.1 * q.2.2) else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
           else 0 : ℤ) : ℝ) * Real.sin ((k : ℝ) * t)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k0 ≠ k := by rw [Finset.mem_Icc] at hk; omega
      simp [hne]
    change _ = (((if k0 = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) + _)
    rw [hsum0, ite_eq_left_iff.mpr (fun h => absurd hd0 h), add_zero]
    have hdR : ((q.1 - p.1 : ℤ) : ℝ) = 0 := by exact_mod_cast hd_zero
    rw [hdR, zero_mul, Real.cos_zero, Real.sin_zero]
    ring
  · have hk0_mem : k0 ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨by omega, hk0_le⟩
    change _ = (((if k0 = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) +
      ∑ k ∈ Finset.Icc 1 5,
        (((if k0 = k then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) * Real.cos ((k : ℝ) * t) +
         ((if k0 = k then if 0 < d then -(p.2.2 * q.2.1 - p.2.1 * q.2.2) else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
           else 0 : ℤ) : ℝ) * Real.sin ((k : ℝ) * t)))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hd0), Int.cast_zero, zero_add]
    rw [Finset.sum_eq_single k0]
    · simp only [↓reduceIte]
      by_cases hdp : 0 < d
      · simp only [hdp, ↓reduceIte]
        have hd_eq : (q.1 - p.1 : ℤ) = (k0 : ℤ) := by dsimp [k0, d]; omega
        have hdR : ((q.1 - p.1 : ℤ) : ℝ) = (k0 : ℝ) := by exact_mod_cast hd_eq
        rw [hdR]; push_cast; ring
      · simp only [hdp, ↓reduceIte]
        have hd_eq : (q.1 - p.1 : ℤ) = -(k0 : ℤ) := by dsimp [k0, d]; omega
        have hdR : ((q.1 - p.1 : ℤ) : ℝ) = -(k0 : ℝ) := by exact_mod_cast hd_eq
        rw [hdR, neg_mul, Real.cos_neg, Real.sin_neg]; push_cast; ring
    · intro k _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd hk0_mem hnot

private lemma list_sum_cast_int (L : List ℤ) : ((L.sum : ℤ) : ℝ) = (L.map (fun x : ℤ => (x : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma list_sum_finset_sum {α β : Type*} (L : List α) (S : Finset β) (f : α → β → ℝ) :
    (L.map fun a => ∑ b ∈ S, f a b).sum = ∑ b ∈ S, (L.map fun a => f a b).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun a => c * f a).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_mul_right {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun a => f a * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Exact Fourier expansion of $\|T(t)\|^2$ for any polynomial with frequency span $\le 5$. -/
lemma norm_sq_polyTrigEval {cden : ℤ} {terms : List PolyTerm}
    (hspan : ∀ p ∈ terms, ∀ q ∈ terms, (q.1 - p.1).natAbs ≤ 5) (t : ℝ) :
    ‖polyTrigEval cden terms t‖ ^ 2 =
      ((sqCosCoeff terms 0 : ℝ) / ((cden : ℝ) * (cden : ℝ))) +
        ∑ k ∈ Finset.Icc 1 5,
          (((sqCosCoeff terms k : ℝ) / ((cden : ℝ) * (cden : ℝ))) * Real.cos ((k : ℝ) * t) +
           ((sqSinCoeff terms k : ℝ) / ((cden : ℝ) * (cden : ℝ))) * Real.sin ((k : ℝ) * t)) := by
  rw [polyTrigEval_eq_list_sum, norm_sq_list_sum]
  rw [List.map_map]
  have h1 : (terms.map ((fun w => ((terms.map fun p =>
      termCoeffC cden p.2.1 p.2.2 * Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I)).map
        fun z => (w * starRingEnd ℂ z).re).sum) ∘
      fun p => termCoeffC cden p.2.1 p.2.2 * Complex.exp (-(p.1 : ℂ) * (t : ℂ) * Complex.I))).sum =
      (terms.map fun p => (terms.map fun q =>
        ((1 : ℝ) / ((cden : ℝ) * (cden : ℝ))) *
          (((if (q.1 - p.1).natAbs = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) +
           ∑ k ∈ Finset.Icc (1 : ℕ) 5,
             (((if (q.1 - p.1).natAbs = k then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) *
                Real.cos ((k : ℝ) * t) +
              ((if (q.1 - p.1).natAbs = k then
                  if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
                  else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
                else 0 : ℤ) : ℝ) * Real.sin ((k : ℝ) * t)))).sum).sum := by
    congr 1
    refine List.map_congr_left fun p hp => ?_
    dsimp only [Function.comp_def]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    exact pair_re_eq cden p q t (hspan p hp q hq)
  rw [h1]
  have hpull1 : ∀ (L : List PolyTerm),
      (L.map fun p => (terms.map fun q =>
        ((1 : ℝ) / ((cden : ℝ) * (cden : ℝ))) *
          (((if (q.1 - p.1).natAbs = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) +
           ∑ k ∈ Finset.Icc (1 : ℕ) 5,
             (((if (q.1 - p.1).natAbs = k then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ) *
                Real.cos ((k : ℝ) * t) +
              ((if (q.1 - p.1).natAbs = k then
                  if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
                  else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
                else 0 : ℤ) : ℝ) * Real.sin ((k : ℝ) * t)))).sum).sum =
      ((1 : ℝ) / ((cden : ℝ) * (cden : ℝ))) *
        ((L.map fun p => (terms.map fun q =>
          ((if (q.1 - p.1).natAbs = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ)).sum).sum +
         ∑ k ∈ Finset.Icc (1 : ℕ) 5,
          ((L.map fun p => (terms.map fun q =>
            ((if (q.1 - p.1).natAbs = k then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ)).sum).sum *
              Real.cos ((k : ℝ) * t) +
           (L.map fun p => (terms.map fun q =>
            ((if (q.1 - p.1).natAbs = k then
                if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
                else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
              else 0 : ℤ) : ℝ)).sum).sum * Real.sin ((k : ℝ) * t))) := by
    intro L
    simp_rw [list_sum_mul_left]
    congr 1
    simp_rw [list_sum_add, list_sum_finset_sum, list_sum_add, list_sum_mul_right]
  rw [hpull1 terms]
  have hcos : ∀ k : ℕ, (sqCosCoeff terms k : ℝ) =
      (terms.map fun p => (terms.map fun q =>
        ((if (q.1 - p.1).natAbs = k then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ)).sum).sum := by
    intro k
    rw [sqCosCoeff_eq_sum, list_sum_cast_int, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp_def]
    rw [list_sum_cast_int, List.map_map]
    rfl
  have hsin : ∀ k : ℕ, (sqSinCoeff terms k : ℝ) =
      (terms.map fun p => (terms.map fun q =>
        ((if (q.1 - p.1).natAbs = k then
            if 0 < q.1 - p.1 then -(p.2.2 * q.2.1 - p.2.1 * q.2.2)
            else (p.2.2 * q.2.1 - p.2.1 * q.2.2)
          else 0 : ℤ) : ℝ)).sum).sum := by
    intro k
    rw [sqSinCoeff_eq_sum, list_sum_cast_int, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp_def]
    rw [list_sum_cast_int, List.map_map]
    rfl
  rw [hcos 0]
  have hfirst : 1 / ((cden : ℝ) * (cden : ℝ)) *
      (terms.map fun p => (terms.map fun q =>
        ((if (q.1 - p.1).natAbs = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ)).sum).sum =
      (terms.map fun p => (terms.map fun q =>
        ((if (q.1 - p.1).natAbs = 0 then (p.2.1 * q.2.1 + p.2.2 * q.2.2 : ℤ) else 0 : ℤ) : ℝ)).sum).sum /
        ((cden : ℝ) * (cden : ℝ)) := by ring
  rw [mul_add, hfirst]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcos k, hsin k]
  ring

/-! ### 3. Pure-Integer AM–GM Upper Bound Evaluator & Soundness Theorem -/

/-- Fixed-point interval enclosing $\frac{1}{2\pi}\int_{I_m} \|T(t)\|^2\,dt$ on subinterval $m$. -/
def subintervalSqIv (cden : ℤ) (terms : List PolyTerm) (M m : ℕ) : Iv :=
  let c0 := sqCosCoeff terms 0
  let d2 := cden * cden
  let baseIv := Iv.constQ c0 (d2 * (M : ℤ))
  let e1 := intExpIv 1 M m
  let e2 := intExpIv 2 M m
  let e3 := intExpIv 3 M m
  let e4 := intExpIv 4 M m
  let e5 := intExpIv 5 M m
  baseIv
    |>.add ((e1.1.scaleQ (sqCosCoeff terms 1) d2).add (e1.2.scaleQ (sqSinCoeff terms 1) d2))
    |>.add ((e2.1.scaleQ (sqCosCoeff terms 2) d2).add (e2.2.scaleQ (sqSinCoeff terms 2) d2))
    |>.add ((e3.1.scaleQ (sqCosCoeff terms 3) d2).add (e3.2.scaleQ (sqSinCoeff terms 3) d2))
    |>.add ((e4.1.scaleQ (sqCosCoeff terms 4) d2).add (e4.2.scaleQ (sqSinCoeff terms 4) d2))
    |>.add ((e5.1.scaleQ (sqCosCoeff terms 5) d2).add (e5.2.scaleQ (sqSinCoeff terms 5) d2))

/-- Exact fixed-point upper bound (at scale $S = 2^{36}$) on
$\frac{1}{2\pi}\int_0^{2\pi} \|T(t)\|\,dt$ using AM–GM weights `rms` (scaled by 10000). -/
def amgmUpperBound (cden : ℤ) (terms : List PolyTerm) (M : ℕ) (rms : List ℤ) : ℤ :=
  let c0 := sqCosCoeff terms 0
  let c1c := sqCosCoeff terms 1; let c1s := sqSinCoeff terms 1
  let c2c := sqCosCoeff terms 2; let c2s := sqSinCoeff terms 2
  let c3c := sqCosCoeff terms 3; let c3s := sqSinCoeff terms 3
  let c4c := sqCosCoeff terms 4; let c4s := sqSinCoeff terms 4
  let c5c := sqCosCoeff terms 5; let c5s := sqSinCoeff terms 5
  let d2 := cden * cden
  let baseIv := Iv.constQ c0 (d2 * (M : ℤ))
  (List.range M).foldl (fun acc m =>
    let e1 := intExpIv 1 M m
    let e2 := intExpIv 2 M m
    let e3 := intExpIv 3 M m
    let e4 := intExpIv 4 M m
    let e5 := intExpIv 5 M m
    let iv := baseIv
      |>.add ((e1.1.scaleQ c1c d2).add (e1.2.scaleQ c1s d2))
      |>.add ((e2.1.scaleQ c2c d2).add (e2.2.scaleQ c2s d2))
      |>.add ((e3.1.scaleQ c3c d2).add (e3.2.scaleQ c3s d2))
      |>.add ((e4.1.scaleQ c4c d2).add (e4.2.scaleQ c4s d2))
      |>.add ((e5.1.scaleQ c5c d2).add (e5.2.scaleQ c5s d2))
    let rm := rms.getD m 1
    acc + (cdiv (iv.hi * 10000) (2 * rm) + cdiv (rm * S) (2 * (M : ℤ) * 10000))) 0

private lemma subinterval_sq_mem {cden : ℤ} (hcden : 0 < cden) {terms : List PolyTerm}
    (hspan : ∀ p ∈ terms, ∀ q ∈ terms, (q.1 - p.1).natAbs ≤ 5)
    {M : ℕ} (hM_pos : 0 < M) (hM_div : M ∣ 128) (m : ℕ) :
    (subintervalSqIv cden terms M m).mem ((1 / (2 * Real.pi)) *
      ∫ t in (2 * Real.pi * (m : ℝ) / (M : ℝ))..(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)),
        ‖polyTrigEval cden terms t‖ ^ 2) := by
  let c0 := sqCosCoeff terms 0
  let d2 := cden * cden
  have hd2_pos : (0 : ℤ) < d2 := by dsimp [d2]; positivity
  have hd2M_pos : (0 : ℤ) < d2 * (M : ℤ) := mul_pos hd2_pos (Int.natCast_pos.mpr hM_pos)
  let a : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
  let b : ℝ := 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)
  have hint_expand : (1 / (2 * Real.pi)) * ∫ t in a..b, ‖polyTrigEval cden terms t‖ ^ 2 =
      ((c0 : ℝ) / ((d2 * (M : ℤ) : ℤ) : ℝ)) +
        ∑ k ∈ Finset.Icc (1 : ℕ) 5,
          ((((sqCosCoeff terms k : ℝ) / (d2 : ℝ)) *
              ((1 / (2 * Real.pi)) * ∫ t in a..b, Real.cos ((k : ℝ) * t))) +
           (((sqSinCoeff terms k : ℝ) / (d2 : ℝ)) *
              ((1 / (2 * Real.pi)) * ∫ t in a..b, Real.sin ((k : ℝ) * t)))) := by
    have hfun : (fun t : ℝ => ‖polyTrigEval cden terms t‖ ^ 2) = fun t =>
        ((c0 : ℝ) / (d2 : ℝ)) +
          ∑ k ∈ Finset.Icc (1 : ℕ) 5,
            (((sqCosCoeff terms k : ℝ) / (d2 : ℝ)) * Real.cos ((k : ℝ) * t) +
             ((sqSinCoeff terms k : ℝ) / (d2 : ℝ)) * Real.sin ((k : ℝ) * t)) := by
      ext t
      rw [norm_sq_polyTrigEval hspan t]
      dsimp [c0, d2]; push_cast; rfl
    rw [hfun]
    have hcont_k : ∀ k ∈ Finset.Icc (1 : ℕ) 5,
        IntervalIntegrable (fun t : ℝ =>
          ((sqCosCoeff terms k : ℝ) / (d2 : ℝ)) * Real.cos ((k : ℝ) * t) +
          ((sqSinCoeff terms k : ℝ) / (d2 : ℝ)) * Real.sin ((k : ℝ) * t)) volume a b := by
      intro k _
      exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable a b
    have hsum_int : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (((sqCosCoeff terms k : ℝ) / (d2 : ℝ)) * Real.cos ((k : ℝ) * t) +
         ((sqSinCoeff terms k : ℝ) / (d2 : ℝ)) * Real.sin ((k : ℝ) * t))) volume a b := by
      have h5 : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
      rw [h5]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      exact (hcont_k 1 (by decide)).add ((hcont_k 2 (by decide)).add
        ((hcont_k 3 (by decide)).add ((hcont_k 4 (by decide)).add (hcont_k 5 (by decide)))))
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable a b) hsum_int]
    have hconst : (1 / (2 * Real.pi)) * ∫ t in a..b, ((c0 : ℝ) / (d2 : ℝ)) =
        (c0 : ℝ) / ((d2 * (M : ℤ) : ℤ) : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : b - a = 2 * Real.pi / (M : ℝ) := by
        dsimp [a, b]; push_cast; have : (M : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [hlen]; push_cast
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      have hd2_ne : (d2 : ℝ) ≠ 0 := by exact_mod_cast hd2_pos.ne'
      field_simp
    rw [mul_add, hconst]
    congr 1
    have h5 : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
    rw [h5]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hstep : ∀ k : ℕ,
        (1 / (2 * Real.pi)) * ∫ t in a..b,
          (((sqCosCoeff terms k : ℝ) / (d2 : ℝ)) * Real.cos ((k : ℝ) * t) +
           ((sqSinCoeff terms k : ℝ) / (d2 : ℝ)) * Real.sin ((k : ℝ) * t)) =
        ((sqCosCoeff terms k : ℝ) / (d2 : ℝ)) *
            ((1 / (2 * Real.pi)) * ∫ t in a..b, Real.cos ((k : ℝ) * t)) +
        ((sqSinCoeff terms k : ℝ) / (d2 : ℝ)) *
            ((1 / (2 * Real.pi)) * ∫ t in a..b, Real.sin ((k : ℝ) * t)) := by
      intro k
      have hca : IntervalIntegrable (fun t : ℝ => ((sqCosCoeff terms k : ℝ) / (d2 : ℝ)) * Real.cos ((k : ℝ) * t)) volume a b :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
      have hsb : IntervalIntegrable (fun t : ℝ => ((sqSinCoeff terms k : ℝ) / (d2 : ℝ)) * Real.sin ((k : ℝ) * t)) volume a b :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
      rw [intervalIntegral.integral_add hca hsb,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [intervalIntegral.integral_add (hcont_k 1 (by decide))
      ((hcont_k 2 (by decide)).add ((hcont_k 3 (by decide)).add ((hcont_k 4 (by decide)).add (hcont_k 5 (by decide))))),
      intervalIntegral.integral_add (hcont_k 2 (by decide))
      ((hcont_k 3 (by decide)).add ((hcont_k 4 (by decide)).add (hcont_k 5 (by decide)))),
      intervalIntegral.integral_add (hcont_k 3 (by decide))
      ((hcont_k 4 (by decide)).add (hcont_k 5 (by decide))),
      intervalIntegral.integral_add (hcont_k 4 (by decide)) (hcont_k 5 (by decide))]
    simp only [mul_add, hstep]
  change (subintervalSqIv cden terms M m).mem ((1 / (2 * Real.pi)) * ∫ t in a..b, ‖polyTrigEval cden terms t‖ ^ 2)
  rw [hint_expand]
  have h5 : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  rw [h5]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Nat.cast_one, Nat.cast_ofNat]
  have h0 : (Iv.constQ c0 (d2 * (M : ℤ))).mem ((c0 : ℝ) / ((d2 * (M : ℤ) : ℤ) : ℝ)) :=
    Iv.mem_constQ hd2M_pos
  have he1 := intExpIv_mem 1 hM_pos hM_div m
  have he2 := intExpIv_mem 2 hM_pos hM_div m
  have he3 := intExpIv_mem 3 hM_pos hM_div m
  have he4 := intExpIv_mem 4 hM_pos hM_div m
  have he5 := intExpIv_mem 5 hM_pos hM_div m
  have ht1 := Iv.mem_add (Iv.mem_scaleQ (num := sqCosCoeff terms 1) hd2_pos he1.1)
    (Iv.mem_scaleQ (num := sqSinCoeff terms 1) hd2_pos he1.2)
  have ht2 := Iv.mem_add (Iv.mem_scaleQ (num := sqCosCoeff terms 2) hd2_pos he2.1)
    (Iv.mem_scaleQ (num := sqSinCoeff terms 2) hd2_pos he2.2)
  have ht3 := Iv.mem_add (Iv.mem_scaleQ (num := sqCosCoeff terms 3) hd2_pos he3.1)
    (Iv.mem_scaleQ (num := sqSinCoeff terms 3) hd2_pos he3.2)
  have ht4 := Iv.mem_add (Iv.mem_scaleQ (num := sqCosCoeff terms 4) hd2_pos he4.1)
    (Iv.mem_scaleQ (num := sqSinCoeff terms 4) hd2_pos he4.2)
  have ht5 := Iv.mem_add (Iv.mem_scaleQ (num := sqCosCoeff terms 5) hd2_pos he5.1)
    (Iv.mem_scaleQ (num := sqSinCoeff terms 5) hd2_pos he5.2)
  have hcomb := Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add h0 ht1) ht2) ht3) ht4) ht5
  unfold subintervalSqIv
  dsimp only
  have heq_rhs :
      (c0 : ℝ) / ((d2 * (M : ℤ) : ℤ) : ℝ) +
        (((sqCosCoeff terms 1 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos (1 * t)) +
          (sqSinCoeff terms 1 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin (1 * t))) +
        (((sqCosCoeff terms 2 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos (2 * t)) +
          (sqSinCoeff terms 2 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin (2 * t))) +
        (((sqCosCoeff terms 3 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos (3 * t)) +
          (sqSinCoeff terms 3 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin (3 * t))) +
        (((sqCosCoeff terms 4 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos (4 * t)) +
          (sqSinCoeff terms 4 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin (4 * t))) +
        ((sqCosCoeff terms 5 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos (5 * t)) +
          (sqSinCoeff terms 5 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin (5 * t))))))) =
      ((((((c0 : ℝ) / ((d2 * (M : ℤ) : ℤ) : ℝ) +
          ((sqCosCoeff terms 1 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos ((1 : ℤ) * t)) +
           (sqSinCoeff terms 1 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin ((1 : ℤ) * t)))) +
          ((sqCosCoeff terms 2 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos ((2 : ℤ) * t)) +
           (sqSinCoeff terms 2 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin ((2 : ℤ) * t)))) +
          ((sqCosCoeff terms 3 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos ((3 : ℤ) * t)) +
           (sqSinCoeff terms 3 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin ((3 : ℤ) * t)))) +
          ((sqCosCoeff terms 4 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos ((4 : ℤ) * t)) +
           (sqSinCoeff terms 4 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin ((4 : ℤ) * t)))) +
          ((sqCosCoeff terms 5 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.cos ((5 : ℤ) * t)) +
           (sqSinCoeff terms 5 : ℝ) / (d2 : ℝ) * (1 / (2 * Real.pi) * ∫ t in a..b, Real.sin ((5 : ℤ) * t)))) := by
    push_cast; ring
  rw [heq_rhs]
  exact hcomb

/-! ### 3b. Balanced Binary Tree for $O(\log M)$-Depth Pure-Kernel `decide` Reduction -/

/-- Complete binary tree of depth $d$ ($2^d$ leaves) for $O(d)$-depth kernel reduction. -/
inductive BinTree (α : Type) where
  | leaf (v : α)
  | node (l r : BinTree α)
  deriving DecidableEq

def BinTree.of8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : BinTree α :=
  .node (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
        (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))

def BinTree.of8T {α : Type} (t0 t1 t2 t3 t4 t5 t6 t7 : BinTree α) : BinTree α :=
  .node (.node (.node t0 t1) (.node t2 t3))
        (.node (.node t4 t5) (.node t6 t7))

def BinTree.isFull {α : Type} : ℕ → BinTree α → Bool
  | 0, .leaf _ => true
  | d + 1, .node l r => l.isFull d && r.isFull d
  | _, _ => false

def BinTree.allPred {α : Type} (p : α → Bool) : BinTree α → Bool
  | .leaf v => p v
  | .node l r => l.allPred p && r.allPred p

def BinTree.get : ℕ → ℕ → BinTree ℤ → ℤ
  | 0, _, .leaf v => v
  | d + 1, idx, .node l r =>
    if idx < 2 ^ d then l.get d idx else r.get d (idx - 2 ^ d)
  | _, _, _ => 1

def BinTree.sumWith (f : ℕ → ℤ → ℤ) : ℕ → ℕ → BinTree ℤ → ℤ
  | 0, a, .leaf v => f a v
  | d + 1, a, .node l r => l.sumWith f d a + r.sumWith f d (a + 2 ^ d)
  | _, _, _ => 0

lemma BinTree.sumWith_eq_finset_sum (f : ℕ → ℤ → ℤ) :
    ∀ (d a : ℕ) (t : BinTree ℤ), t.isFull d = true →
      t.sumWith f d a = ∑ m ∈ Finset.range (2 ^ d), f (a + m) (t.get d m)
  | 0, a, .leaf v, _ => by simp [BinTree.sumWith, BinTree.get]
  | d + 1, a, .node l r, h => by
    simp only [BinTree.isFull, Bool.and_eq_true] at h
    simp only [BinTree.sumWith]
    rw [BinTree.sumWith_eq_finset_sum f d a l h.1,
        BinTree.sumWith_eq_finset_sum f d (a + 2 ^ d) r h.2,
        pow_succ', two_mul, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hlt : m < 2 ^ d := Finset.mem_range.mp hm
      simp [BinTree.get, hlt]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hge : ¬ (2 ^ d + m < 2 ^ d) := by omega
      simp [BinTree.get, hge, add_assoc]
  | 0, _, .node _ _, h => by simp [BinTree.isFull] at h
  | _ + 1, _, .leaf _, h => by simp [BinTree.isFull] at h

lemma BinTree.get_pred_of_allPred {p : ℤ → Bool} :
    ∀ (d idx : ℕ) (t : BinTree ℤ), t.isFull d = true → t.allPred p = true →
      p (t.get d idx) = true
  | 0, _, .leaf v, _, hp => hp
  | d + 1, idx, .node l r, hf, hp => by
    simp only [BinTree.isFull, BinTree.allPred, Bool.and_eq_true] at hf hp
    unfold BinTree.get
    split_ifs
    · exact BinTree.get_pred_of_allPred d idx l hf.1 hp.1
    · exact BinTree.get_pred_of_allPred d (idx - 2 ^ d) r hf.2 hp.2
  | 0, _, .node _ _, hf, _ => by simp [BinTree.isFull] at hf
  | _ + 1, _, .leaf _, hf, _ => by simp [BinTree.isFull] at hf

/-- Balanced-tree AM–GM upper bound evaluator for $M = 2^d$ (recursion depth $d \le 7$). -/
def amgmUpperBoundTree (cden : ℤ) (terms : List PolyTerm) (d : ℕ) (rms : BinTree ℤ) : ℤ :=
  let M : ℕ := 2 ^ d
  let c0 := sqCosCoeff terms 0
  let c1c := sqCosCoeff terms 1; let c1s := sqSinCoeff terms 1
  let c2c := sqCosCoeff terms 2; let c2s := sqSinCoeff terms 2
  let c3c := sqCosCoeff terms 3; let c3s := sqSinCoeff terms 3
  let c4c := sqCosCoeff terms 4; let c4s := sqSinCoeff terms 4
  let c5c := sqCosCoeff terms 5; let c5s := sqSinCoeff terms 5
  let d2 := cden * cden
  let baseIv := Iv.constQ c0 (d2 * (M : ℤ))
  rms.sumWith (fun m rm =>
    let e1 := intExpIv 1 M m
    let e2 := intExpIv 2 M m
    let e3 := intExpIv 3 M m
    let e4 := intExpIv 4 M m
    let e5 := intExpIv 5 M m
    let iv := baseIv
      |>.add ((e1.1.scaleQ c1c d2).add (e1.2.scaleQ c1s d2))
      |>.add ((e2.1.scaleQ c2c d2).add (e2.2.scaleQ c2s d2))
      |>.add ((e3.1.scaleQ c3c d2).add (e3.2.scaleQ c3s d2))
      |>.add ((e4.1.scaleQ c4c d2).add (e4.2.scaleQ c4s d2))
      |>.add ((e5.1.scaleQ c5c d2).add (e5.2.scaleQ c5s d2))
    cdiv (iv.hi * 10000) (2 * rm) + cdiv (rm * S) (2 * (M : ℤ) * 10000)) d 0

/-- Master soundness theorem: a single $O(d)$-depth pure-kernel `decide` check on
`amgmUpperBoundTree` certifies $\frac{1}{2\pi}\int_0^{2\pi} \|T(t)\|\,dt \le U_{\mathrm{num}} / 10^6$. -/
theorem amgm_polyTrigEval_le {cden : ℤ} (hcden : 0 < cden) {terms : List PolyTerm}
    (hspan : ∀ p ∈ terms, ∀ q ∈ terms, (q.1 - p.1).natAbs ≤ 5)
    {d : ℕ} (hM_div : 2 ^ d ∣ 128)
    {rms : BinTree ℤ} (hfull : rms.isFull d = true)
    (hpos : rms.allPred (fun x => decide (0 < x)) = true)
    {U_num : ℤ} (hcheck : amgmUpperBoundTree cden terms d rms * 1000000 ≤ U_num * S) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval cden terms t‖ ≤
      (U_num : ℝ) / 1000000 := by
  let M : ℕ := 2 ^ d
  have hM_pos : 0 < M := Nat.two_pow_pos d
  have hrms : ∀ m : ℕ, 0 < rms.get d m := fun m =>
    of_decide_eq_true (BinTree.get_pred_of_allPred d m rms hfull hpos)
  let r : ℕ → ℝ := fun m => (rms.get d m : ℝ) / 10000
  have hr : ∀ m < M, 0 < r m := fun m _ => by
    dsimp [r]
    have hR : (0 : ℝ) < (rms.get d m : ℝ) := by exact_mod_cast hrms m
    positivity
  have hamgm := amgm_subinterval_integral_le (continuous_polyTrigEval cden terms) hM_pos r hr
  refine hamgm.trans ?_
  have hS := S_posR
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let fTerm : ℕ → ℤ → ℤ := fun m rm =>
    let iv := subintervalSqIv cden terms M m
    cdiv (iv.hi * 10000) (2 * rm) + cdiv (rm * S) (2 * (M : ℤ) * 10000)
  have hsum_le : ∑ m ∈ Finset.range M,
      ((1 / (2 * r m)) *
        ((1 / (2 * Real.pi)) *
          ∫ t in (2 * Real.pi * (m : ℝ) / (M : ℝ))..(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)),
            ‖polyTrigEval cden terms t‖ ^ 2) +
        r m / (2 * (M : ℝ))) ≤
      ∑ m ∈ Finset.range M, ((fTerm m (rms.get d m) : ℝ) / (S : ℝ)) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have hrm_pos : 0 < rms.get d m := hrms m
    have hrmR : (0 : ℝ) < (rms.get d m : ℝ) := by exact_mod_cast hrm_pos
    have hsub := subinterval_sq_mem hcden hspan hM_pos hM_div m
    have hpart1 : (1 / (2 * r m)) *
        ((1 / (2 * Real.pi)) *
          ∫ t in (2 * Real.pi * (m : ℝ) / (M : ℝ))..(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)),
            ‖polyTrigEval cden terms t‖ ^ 2) ≤
        (cdiv ((subintervalSqIv cden terms M m).hi * 10000) (2 * rms.get d m) : ℝ) / (S : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsub.2 (by dsimp [r]; positivity : (0 : ℝ) ≤ 1 / (2 * r m))
      have hcd := divR_le_cdiv (a := (subintervalSqIv cden terms M m).hi * 10000)
        (b := 2 * rms.get d m) (by omega)
      have hdivS := div_le_div_of_nonneg_right hcd (le_of_lt hS)
      refine hmul.trans (le_trans ?_ hdivS)
      dsimp [r]; push_cast; field_simp; exact le_rfl
    have hpart2 : r m / (2 * (M : ℝ)) ≤
        (cdiv (rms.get d m * S) (2 * (M : ℤ) * 10000) : ℝ) / (S : ℝ) := by
      have hcd := divR_le_cdiv (a := rms.get d m * S) (b := 2 * (M : ℤ) * 10000) (by omega)
      have hdivS := div_le_div_of_nonneg_right hcd (le_of_lt hS)
      refine le_trans ?_ hdivS
      dsimp [r]; push_cast; field_simp; exact le_rfl
    have hrhs_split : (fTerm m (rms.get d m) : ℝ) / (S : ℝ) =
        (cdiv ((subintervalSqIv cden terms M m).hi * 10000) (2 * rms.get d m) : ℝ) / (S : ℝ) +
        (cdiv (rms.get d m * S) (2 * (M : ℤ) * 10000) : ℝ) / (S : ℝ) := by
      dsimp [fTerm]; push_cast; rw [add_div]
    rw [hrhs_split]
    exact add_le_add hpart1 hpart2
  have htree : ∑ m ∈ Finset.range M, fTerm m (rms.get d m) = amgmUpperBoundTree cden terms d rms := by
    have h := BinTree.sumWith_eq_finset_sum fTerm d 0 rms hfull
    simp only [zero_add] at h
    exact h.symm
  refine hsum_le.trans ?_
  rw [← Finset.sum_div]
  have hcast_sum : (∑ m ∈ Finset.range M, (fTerm m (rms.get d m) : ℝ)) =
      (amgmUpperBoundTree cden terms d rms : ℝ) := by
    rw [← htree]; push_cast; rfl
  rw [hcast_sum]
  have hcheckR : (amgmUpperBoundTree cden terms d rms : ℝ) * 1000000 ≤ (U_num : ℝ) * (S : ℝ) := by
    exact_mod_cast hcheck
  rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 1000000)]
  exact hcheckR

/-! ### 4. Conjugation and Reversal $L^1$ Invariance -/

/-- Conjugate every coefficient of a `List PolyTerm`. -/
def conjTerms (terms : List PolyTerm) : List PolyTerm :=
  terms.map fun p => (p.1, p.2.1, -p.2.2)

lemma L1_conj_polyTrigEval (cden : ℤ) (terms : List PolyTerm) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval cden (conjTerms terms) t‖ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval cden terms t‖ := by
  have hpt : ∀ t : ℝ, polyTrigEval cden (conjTerms terms) t =
      starRingEnd ℂ (polyTrigEval cden terms (-t)) := by
    intro t
    induction terms with
    | nil => simp [conjTerms, polyTrigEval]
    | cons p rest ih =>
      simp only [conjTerms, List.map_cons, polyTrigEval_cons, map_add, map_mul, ← ih]
      congr 1
      rw [Complex.conj_I, ← Complex.exp_conj]
      simp only [Complex.conj_ofReal, map_div₀, map_neg, map_mul, map_intCast, Complex.conj_I]
      congr 1
      · push_cast; ring
      · congr 1; push_cast; ring
  have hnorm : (fun t : ℝ => ‖polyTrigEval cden (conjTerms terms) t‖) =
      fun t => ‖polyTrigEval cden terms (-t)‖ := by
    ext t; rw [hpt t, Complex.norm_conj]
  rw [hnorm]
  exact integral_periodic_neg ((periodic_polyTrigEval cden terms).comp norm)

/-- Reverse a 5-term `P5R` polynomial (on frequencies `[-1, 0, 1, 2, 3]`) into `P5L`
(on frequencies `[-2, -1, 0, 1, 2]`). -/
def revP5Terms (p0 p1 p2 p3 p4 : ℤ × ℤ) : List PolyTerm :=
  [(-2, p4), (-1, p3), (0, p2), (1, p1), (2, p0)]

def fwdP5Terms (p0 p1 p2 p3 p4 : ℤ × ℤ) : List PolyTerm :=
  [(-1, p0), (0, p1), (1, p2), (2, p3), (3, p4)]

lemma L1_revP5 (cden : ℤ) (p0 p1 p2 p3 p4 : ℤ × ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval cden (revP5Terms p0 p1 p2 p3 p4) t‖ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval cden (fwdP5Terms p0 p1 p2 p3 p4) t‖ := by
  have hpt : ∀ t : ℝ, polyTrigEval cden (revP5Terms p0 p1 p2 p3 p4) t =
      Complex.exp (-(t : ℂ) * Complex.I) *
        polyTrigEval cden (fwdP5Terms p0 p1 p2 p3 p4) (-t) := by
    intro t
    unfold revP5Terms fwdP5Terms polyTrigEval
    simp only [List.foldr_cons, List.foldr_nil, add_zero, mul_add]
    have he : ∀ (a : ℤ), Complex.exp (-(t : ℂ) * Complex.I) *
        Complex.exp (-(a : ℂ) * ((-t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((1 - a : ℤ) : ℂ) * (t : ℂ) * Complex.I) := fun a => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he' : ∀ (c : ℂ) (a : ℤ), Complex.exp (-(t : ℂ) * Complex.I) *
        (c * Complex.exp (-(a : ℂ) * ((-t : ℝ) : ℂ) * Complex.I)) =
        c * Complex.exp (-((1 - a : ℤ) : ℂ) * (t : ℂ) * Complex.I) := fun c a => by
      rw [mul_left_comm, he a]
    simp only [he']
    push_cast
    ring
  have hnorm : (fun t : ℝ => ‖polyTrigEval cden (revP5Terms p0 p1 p2 p3 p4) t‖) =
      fun t => ‖polyTrigEval cden (fwdP5Terms p0 p1 p2 p3 p4) (-t)‖ := by
    ext t
    rw [hpt t, norm_mul]
    have h1 : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
      have : -(t : ℂ) * Complex.I = (((-t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  rw [hnorm]
  exact integral_periodic_neg ((periodic_polyTrigEval cden (fwdP5Terms p0 p1 p2 p3 p4)).comp norm)

/-! ### 5. Bridge from `HasDualBound` to `polyTrigEval` -/

lemma dual_bound_polyTrigEval {γ : ℝ} {c : ℤ → ℂ} (hc : HasDualBound γ c)
    (cden : ℤ) (terms : List PolyTerm)
    (hnodup : (terms.map Prod.fst).Nodup) :
    ((terms.map fun p => termCoeffC cden p.2.1 p.2.2 * c p.1).sum).re ≤
      γ * ((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval cden terms t‖) := by
  classical
  let S : Finset ℤ := (terms.map Prod.fst).toFinset
  let coeff : ℤ → ℂ := fun s =>
    match terms.find? (fun p => p.1 == s) with
    | some p => termCoeffC cden p.2.1 p.2.2
    | none => 0
  have hfind : ∀ p ∈ terms, coeff p.1 = termCoeffC cden p.2.1 p.2.2 := by
    intro p hp
    dsimp [coeff]
    have hres : terms.find? (fun q => q.1 == p.1) = some p := by
      clear S coeff
      induction terms with
      | nil => cases hp
      | cons a l ih =>
        simp only [List.map_cons, List.nodup_cons] at hnodup
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · simp
        · have hne : a.1 ≠ p.1 := fun heq =>
            hnodup.1 (heq ▸ List.mem_map_of_mem hmem)
          have hbeq : (a.1 == p.1) = false := beq_false_of_ne hne
          simp only [List.find?_cons, hbeq]
          exact ih hnodup.2 hmem
    rw [hres]
  have hsum_eq : ∑ s ∈ S, coeff s * c s =
      (terms.map fun p => termCoeffC cden p.2.1 p.2.2 * c p.1).sum := by
    have h1 : ∑ s ∈ S, coeff s * c s = ((terms.map Prod.fst).map fun s => coeff s * c s).sum := by
      dsimp [S]; rw [List.sum_toFinset _ hnodup]
    rw [h1, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    dsimp only [Function.comp_def]
    rw [hfind p hp]
  have htrig_eq : ∀ t : ℝ, trigEval S coeff t = polyTrigEval cden terms t := by
    intro t
    unfold trigEval
    rw [polyTrigEval_eq_list_sum]
    have h1 : ∑ s ∈ S, coeff s * Complex.exp (-(s : ℂ) * (t : ℂ) * Complex.I) =
        ((terms.map Prod.fst).map fun s =>
          coeff s * Complex.exp (-(s : ℂ) * (t : ℂ) * Complex.I)).sum := by
      dsimp [S]; rw [List.sum_toFinset _ hnodup]
    rw [h1, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    dsimp only [Function.comp_def]
    rw [hfind p hp]
  have hd := hc S coeff
  rw [hsum_eq] at hd
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖trigEval S coeff t‖ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval cden terms t‖ := by
    refine intervalIntegral.integral_congr fun t _ => by rw [htrig_eq t]
  rwa [hint] at hd

/-! ### 6. Certified Polynomial Definitions & Pure-Kernel `decide` Bounds -/

/-- The 4-term polynomial $T_{\mathrm{sym}}$ eliminating isolated steps ($L = 1$). -/
def termsSym : List PolyTerm := [(-1, 1, 0), (0, 3, 0), (1, 3, 0), (2, 1, 0)]

private def rmSym : BinTree ℤ :=
  BinTree.of8T
    (BinTree.of8 26635 26443 26063 25500 24765 23869 22827 21656)
    (BinTree.of8 20376 19006 17569 16086 14581 13074 11588 10142)
    (BinTree.of8 8755 7444 6224 5105 4098 3208 2438 1788)
    (BinTree.of8 1256 835 516 289 140 54 14 2)
    (BinTree.of8 2 14 54 140 289 516 835 1256)
    (BinTree.of8 1788 2438 3208 4098 5105 6224 7444 8755)
    (BinTree.of8 10142 11588 13074 14581 16086 17569 19006 20376)
    (BinTree.of8 21656 22827 23869 24765 25500 26063 26443 26635)

/-- The 7 five-term polynomials `P5R` (scaled by 64) on frequencies `[-1, 0, 1, 2, 3]`. -/
def P5R_coeffs : Fin 7 → Fin 5 → ℤ × ℤ
  | 0 => ![(19, 0), (69, 0), (59, 0), (-6, 0), (-16, 0)]
  | 1 => ![(22, 0), (69, 0), (59, 0), (2, 0), (-11, 0)]
  | 2 => ![(0, 0), (67, 0), (61, 0), (-27, 0), (-21, 0)]
  | 3 => ![(17, 15), (65, 13), (62, -27), (4, -30), (-10, -4)]
  | 4 => ![(17, -15), (65, -13), (62, 27), (4, 30), (-10, 4)]
  | 5 => ![(17, 16), (62, 13), (66, -27), (17, -37), (-5, -10)]
  | 6 => ![(17, -16), (62, -13), (66, 27), (17, 37), (-5, 10)]

def P5R_U1e6 : Fin 7 → ℤ
  | 0 => 1231589
  | 1 => 1192983
  | 2 => 1364481
  | 3 => 1196229
  | 4 => 1196229
  | 5 => 1180882
  | 6 => 1180882

def P5R_terms (i : Fin 7) : List PolyTerm :=
  fwdP5Terms (P5R_coeffs i 0) (P5R_coeffs i 1) (P5R_coeffs i 2) (P5R_coeffs i 3) (P5R_coeffs i 4)

def P5L_terms (i : Fin 7) : List PolyTerm :=
  revP5Terms (P5R_coeffs i 0) (P5R_coeffs i 1) (P5R_coeffs i 2) (P5R_coeffs i 3) (P5R_coeffs i 4)

/-- The 11 six-term polynomials `P6` (scaled by 64) on frequencies `[-2, -1, 0, 1, 2, 3]`. -/
def P6_coeffs : Fin 11 → Fin 6 → ℤ × ℤ
  | 0 => ![(0, 0), (0, 0), (64, 0), (64, 0), (16, -24), (0, 0)]
  | 1 => ![(0, 0), (0, 0), (64, 0), (64, 0), (16, 24), (0, 0)]
  | 2 => ![(0, 0), (0, 0), (64, 0), (64, 0), (24, -12), (0, 0)]
  | 3 => ![(0, 0), (0, 0), (64, 0), (64, 0), (24, 12), (0, 0)]
  | 4 => ![(0, 0), (23, 0), (65, 0), (63, 0), (21, 0), (-1, 0)]
  | 5 => ![(-34, 0), (-37, 0), (55, 0), (73, 0), (-14, 0), (-30, 0)]
  | 6 => ![(-32, -4), (-28, -6), (64, 5), (64, 5), (-28, -6), (-32, -4)]
  | 7 => ![(-32, 4), (-28, 6), (64, -5), (64, -5), (-28, 6), (-32, 4)]
  | 8 => ![(-8, -11), (13, -43), (68, -30), (60, 20), (10, 20), (-2, 1)]
  | 9 => ![(-8, 11), (13, 43), (68, 30), (60, -20), (10, -20), (-2, -1)]
  | 10 => ![(-16, 10), (0, 48), (65, 33), (63, -36), (-3, -47), (-16, -9)]

def P6_U1e6 : Fin 11 → ℤ
  | 0 => 1301063
  | 1 => 1301063
  | 2 => 1266822
  | 3 => 1266822
  | 4 => 1129552
  | 5 => 1352517
  | 6 => 1348796
  | 7 => 1348796
  | 8 => 1209737
  | 9 => 1209737
  | 10 => 1236724

def P6_terms (i : Fin 11) : List PolyTerm :=
  [(-2, P6_coeffs i 0), (-1, P6_coeffs i 1), (0, P6_coeffs i 2),
   (1, P6_coeffs i 3), (2, P6_coeffs i 4), (3, P6_coeffs i 5)]

private def rmP5R_0 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 19538 19572 19640 19739 19864 20010 20172 20343)
      (BinTree.of8 20517 20686 20843 20983 21098 21184 21234 21245)
      (BinTree.of8 21213 21135 21007 20829 20600 20318 19985 19601)
      (BinTree.of8 19168 18688 18162 17596 16990 16350 15680 14983)
      (BinTree.of8 14264 13528 12780 12023 11263 10505 9752 9010)
      (BinTree.of8 8282 7572 6884 6221 5586 4981 4409 3871)
      (BinTree.of8 3369 2904 2475 2084 1729 1411 1129 883)
      (BinTree.of8 670 491 345 236 169 145 148 155)
    )
    (BinTree.of8T
      (BinTree.of8 155 148 145 169 236 345 491 670)
      (BinTree.of8 883 1129 1411 1729 2084 2475 2904 3369)
      (BinTree.of8 3871 4409 4981 5586 6221 6884 7572 8282)
      (BinTree.of8 9010 9752 10505 11263 12023 12780 13528 14264)
      (BinTree.of8 14983 15680 16350 16990 17596 18162 18688 19168)
      (BinTree.of8 19601 19985 20318 20600 20829 21007 21135 21213)
      (BinTree.of8 21245 21234 21184 21098 20983 20843 20686 20517)
      (BinTree.of8 20343 20172 20010 19864 19739 19640 19572 19538)
    )

private def rmP5R_1 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 22032 22036 22043 22052 22061 22067 22068 22061)
      (BinTree.of8 22042 22009 21956 21881 21781 21652 21491 21296)
      (BinTree.of8 21066 20797 20490 20143 19756 19329 18863 18359)
      (BinTree.of8 17820 17246 16640 16005 15345 14662 13960 13243)
      (BinTree.of8 12515 11779 11041 10304 9572 8849 8139 7445)
      (BinTree.of8 6772 6122 5498 4903 4340 3809 3314 2854)
      (BinTree.of8 2431 2046 1697 1385 1109 868 660 485)
      (BinTree.of8 340 226 145 106 108 128 146 155)
    )
    (BinTree.of8T
      (BinTree.of8 155 146 128 108 106 145 226 340)
      (BinTree.of8 485 660 868 1109 1385 1697 2046 2431)
      (BinTree.of8 2854 3314 3809 4340 4903 5498 6122 6772)
      (BinTree.of8 7445 8139 8849 9572 10304 11041 11779 12515)
      (BinTree.of8 13243 13960 14662 15345 16005 16640 17246 17820)
      (BinTree.of8 18359 18863 19329 19756 20143 20490 20797 21066)
      (BinTree.of8 21296 21491 21652 21781 21881 21956 22009 22042)
      (BinTree.of8 22061 22068 22067 22061 22052 22043 22036 22032)
    )

private def rmP5R_2 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 12518 12620 12821 13113 13484 13922 14414 14946)
      (BinTree.of8 15506 16080 16659 17233 17792 18328 18836 19308)
      (BinTree.of8 19739 20126 20463 20749 20980 21155 21272 21330)
      (BinTree.of8 21329 21268 21148 20970 20735 20445 20101 19706)
      (BinTree.of8 19262 18772 18239 17666 17058 16417 15748 15054)
      (BinTree.of8 14340 13610 12867 12117 11364 10611 9862 9122)
      (BinTree.of8 8394 7681 6987 6314 5665 5042 4446 3878)
      (BinTree.of8 3338 2827 2341 1880 1441 1019 613 231)
    )
    (BinTree.of8T
      (BinTree.of8 231 613 1019 1441 1880 2341 2827 3338)
      (BinTree.of8 3878 4446 5042 5665 6314 6987 7681 8394)
      (BinTree.of8 9122 9862 10611 11364 12117 12867 13610 14340)
      (BinTree.of8 15054 15748 16417 17058 17666 18239 18772 19262)
      (BinTree.of8 19706 20101 20445 20735 20970 21148 21268 21329)
      (BinTree.of8 21330 21272 21155 20980 20749 20463 20126 19739)
      (BinTree.of8 19308 18836 18328 17792 17233 16659 16080 15506)
      (BinTree.of8 14946 14414 13922 13484 13113 12821 12620 12518)
    )

private def rmP5R_3 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 21766 20950 20131 19315 18507 17711 16930 16170)
      (BinTree.of8 15432 14718 14032 13373 12743 12142 11568 11020)
      (BinTree.of8 10497 9997 9517 9055 8609 8176 7754 7340)
      (BinTree.of8 6934 6534 6139 5749 5363 4982 4606 4237)
      (BinTree.of8 3876 3524 3182 2852 2536 2236 1953 1689)
      (BinTree.of8 1445 1222 1022 845 692 563 457 372)
      (BinTree.of8 305 253 211 176 144 119 105 110)
      (BinTree.of8 132 162 192 216 231 232 216 181)
    )
    (BinTree.of8T
      (BinTree.of8 130 96 167 316 514 756 1043 1377)
      (BinTree.of8 1759 2189 2670 3202 3783 4415 5096 5824)
      (BinTree.of8 6598 7416 8274 9171 10101 11062 12050 13058)
      (BinTree.of8 14084 15121 16164 17209 18248 19277 20290 21281)
      (BinTree.of8 22245 23176 24068 24917 25718 26466 27156 27785)
      (BinTree.of8 28350 28846 29273 29626 29905 30109 30237 30289)
      (BinTree.of8 30265 30166 29994 29751 29439 29061 28620 28121)
      (BinTree.of8 27567 26963 26315 25626 24902 24148 23371 22575)
    )

private def rmP5R_5 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 25045 24070 23066 22038 20993 19937 18876 17816)
      (BinTree.of8 16763 15721 14697 13696 12721 11779 10871 10003)
      (BinTree.of8 9176 8393 7657 6969 6329 5738 5194 4698)
      (BinTree.of8 4247 3838 3469 3136 2835 2563 2314 2086)
      (BinTree.of8 1875 1677 1492 1316 1148 989 838 695)
      (BinTree.of8 560 436 323 223 140 86 82 111)
      (BinTree.of8 142 164 177 181 179 176 179 194)
      (BinTree.of8 223 263 310 359 406 447 477 493)
    )
    (BinTree.of8T
      (BinTree.of8 490 465 415 336 228 105 157 375)
      (BinTree.of8 649 973 1348 1775 2254 2787 3374 4014)
      (BinTree.of8 4708 5454 6251 7096 7988 8924 9900 10912)
      (BinTree.of8 11957 13029 14125 15238 16363 17495 18628 19755)
      (BinTree.of8 20871 21970 23044 24089 25098 26065 26984 27851)
      (BinTree.of8 28659 29405 30083 30689 31221 31674 32046 32334)
      (BinTree.of8 32538 32657 32688 32634 32494 32269 31961 31573)
      (BinTree.of8 31106 30565 29953 29274 28533 27734 26883 25984)
    )

private def rmP6_0 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 22686 22418 22125 21808 21469 21109 20728 20329)
      (BinTree.of8 19912 19480 19033 18574 18105 17626 17141 16650)
      (BinTree.of8 16157 15663 15170 14681 14197 13722 13257 12804)
      (BinTree.of8 12367 11947 11546 11166 10810 10478 10173 9894)
      (BinTree.of8 9642 9418 9221 9050 8902 8778 8673 8585)
      (BinTree.of8 8512 8449 8395 8344 8296 8245 8190 8128)
      (BinTree.of8 8056 7972 7873 7758 7626 7474 7301 7107)
      (BinTree.of8 6891 6651 6388 6101 5789 5454 5093 4709)
    )
    (BinTree.of8T
      (BinTree.of8 4301 3870 3416 2940 2444 1930 1402 874)
      (BinTree.of8 435 551 1081 1685 2317 2968 3632 4308)
      (BinTree.of8 4993 5686 6386 7090 7797 8506 9216 9923)
      (BinTree.of8 10628 11328 12022 12708 13385 14052 14707 15348)
      (BinTree.of8 15975 16585 17178 17753 18307 18840 19351 19839)
      (BinTree.of8 20302 20740 21152 21537 21894 22222 22522 22791)
      (BinTree.of8 23031 23240 23418 23565 23681 23765 23819 23841)
      (BinTree.of8 23831 23791 23721 23620 23490 23330 23143 22928)
    )

private def rmP6_2 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 23762 23616 23442 23240 23009 22752 22468 22159)
      (BinTree.of8 21826 21469 21089 20689 20268 19828 19371 18898)
      (BinTree.of8 18410 17909 17396 16874 16343 15805 15263 14718)
      (BinTree.of8 14172 13627 13085 12548 12018 11498 10989 10494)
      (BinTree.of8 10016 9555 9116 8699 8307 7942 7605 7298)
      (BinTree.of8 7022 6776 6560 6374 6216 6083 5972 5881)
      (BinTree.of8 5805 5741 5685 5633 5581 5527 5466 5397)
      (BinTree.of8 5316 5222 5113 4988 4844 4682 4501 4300)
    )
    (BinTree.of8T
      (BinTree.of8 4081 3843 3589 3321 3041 2757 2477 2214)
      (BinTree.of8 1991 1838 1789 1870 2079 2394 2790 3245)
      (BinTree.of8 3744 4277 4837 5418 6018 6632 7258 7894)
      (BinTree.of8 8537 9186 9839 10494 11149 11803 12454 13100)
      (BinTree.of8 13740 14372 14995 15607 16207 16794 17366 17921)
      (BinTree.of8 18459 18978 19477 19955 20411 20844 21253 21636)
      (BinTree.of8 21994 22324 22628 22903 23150 23367 23555 23713)
      (BinTree.of8 23840 23938 24004 24040 24045 24019 23963 23877)
    )

private def rmP6_4 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 26711 26665 26571 26431 26246 26015 25740 25422)
      (BinTree.of8 25062 24660 24220 23742 23228 22680 22101 21491)
      (BinTree.of8 20854 20192 19507 18802 18079 17342 16592 15834)
      (BinTree.of8 15068 14299 13530 12761 11998 11242 10496 9762)
      (BinTree.of8 9043 8342 7660 7000 6363 5752 5168 4612)
      (BinTree.of8 4087 3592 3128 2698 2300 1935 1603 1304)
      (BinTree.of8 1038 804 602 432 295 194 139 134)
      (BinTree.of8 153 173 185 187 182 173 164 158)
    )
    (BinTree.of8T
      (BinTree.of8 158 164 173 182 187 185 173 153)
      (BinTree.of8 134 139 194 295 432 602 804 1038)
      (BinTree.of8 1304 1603 1935 2300 2698 3128 3592 4087)
      (BinTree.of8 4612 5168 5752 6363 7000 7660 8342 9043)
      (BinTree.of8 9762 10496 11242 11998 12761 13530 14299 15068)
      (BinTree.of8 15834 16592 17342 18079 18802 19507 20192 20854)
      (BinTree.of8 21491 22101 22680 23228 23742 24220 24660 25062)
      (BinTree.of8 25422 25740 26015 26246 26431 26571 26665 26711)
    )

private def rmP6_5 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 2076 2330 2801 3448 4248 5185 6248 7426)
      (BinTree.of8 8707 10076 11517 13012 14542 16088 17630 19147)
      (BinTree.of8 20619 22027 23353 24579 25689 26668 27504 28186)
      (BinTree.of8 28705 29056 29234 29236 29065 28722 28213 27544)
      (BinTree.of8 26726 25768 24684 23489 22196 20824 19388 17906)
      (BinTree.of8 16397 14878 13365 11877 10429 9035 7709 6464)
      (BinTree.of8 5309 4252 3302 2462 1735 1123 626 254)
      (BinTree.of8 159 311 416 453 429 360 263 177)
    )
    (BinTree.of8T
      (BinTree.of8 177 263 360 429 453 416 311 159)
      (BinTree.of8 254 626 1123 1735 2462 3302 4252 5309)
      (BinTree.of8 6464 7709 9035 10429 11877 13365 14878 16397)
      (BinTree.of8 17906 19388 20824 22196 23489 24684 25768 26726)
      (BinTree.of8 27544 28213 28722 29065 29236 29234 29056 28705)
      (BinTree.of8 28186 27504 26668 25689 24579 23353 22027 20619)
      (BinTree.of8 19147 17630 16088 14542 13012 11517 10076 8707)
      (BinTree.of8 7426 6248 5185 4248 3448 2801 2330 2076)
    )

private def rmP6_6 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 2018 2121 2358 2764 3361 4148 5109 6227)
      (BinTree.of8 7480 8847 10306 11835 13413 15017 16625 18216)
      (BinTree.of8 19768 21260 22673 23988 25189 26260 27188 27961)
      (BinTree.of8 28570 29008 29271 29356 29264 28996 28557 27955)
      (BinTree.of8 27198 26297 25264 24114 22862 21524 20118 18660)
      (BinTree.of8 17169 15662 14157 12671 11219 9817 8479 7217)
      (BinTree.of8 6041 4959 3980 3108 2346 1696 1157 728)
      (BinTree.of8 414 232 203 232 236 201 136 54)
    )
    (BinTree.of8T
      (BinTree.of8 54 136 201 236 232 203 232 414)
      (BinTree.of8 728 1157 1696 2346 3108 3980 4959 6041)
      (BinTree.of8 7217 8479 9817 11219 12671 14157 15662 17169)
      (BinTree.of8 18660 20118 21524 22862 24114 25264 26297 27198)
      (BinTree.of8 27955 28557 28996 29264 29356 29271 29008 28570)
      (BinTree.of8 27961 27188 26260 25189 23988 22673 21260 19768)
      (BinTree.of8 18216 16625 15017 13413 11835 10306 8847 7480)
      (BinTree.of8 6227 5109 4148 3361 2764 2358 2121 2018)
    )

private def rmP6_8 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 23588 24679 25742 26772 27761 28703 29592 30421)
      (BinTree.of8 31184 31877 32493 33028 33478 33839 34107 34282)
      (BinTree.of8 34360 34340 34223 34008 33696 33290 32791 32203)
      (BinTree.of8 31529 30774 29942 29040 28073 27047 25970 24848)
      (BinTree.of8 23688 22498 21286 20059 18824 17589 16361 15147)
      (BinTree.of8 13953 12787 11652 10556 9503 8496 7540 6638)
      (BinTree.of8 5793 5005 4277 3609 3001 2453 1964 1532)
      (BinTree.of8 1155 831 557 330 149 41 119 193)
    )
    (BinTree.of8T
      (BinTree.of8 242 267 273 263 240 209 173 136)
      (BinTree.of8 100 71 57 62 79 99 123 151)
      (BinTree.of8 186 231 288 354 432 519 613 715)
      (BinTree.of8 822 932 1046 1160 1276 1391 1507 1624)
      (BinTree.of8 1744 1869 2002 2148 2312 2498 2714 2964)
      (BinTree.of8 3254 3588 3971 4404 4890 5430 6024 6672)
      (BinTree.of8 7374 8128 8932 9785 10684 11626 12607 13625)
      (BinTree.of8 14674 15750 16848 17964 19090 20222 21353 22478)
    )

private def rmP6_10 : BinTree ℤ :=
  .node
    (BinTree.of8T
      (BinTree.of8 13692 12042 10474 8997 7618 6344 5180 4128)
      (BinTree.of8 3192 2371 1665 1073 593 241 176 328)
      (BinTree.of8 432 467 438 356 231 105 190 394)
      (BinTree.of8 621 852 1080 1296 1495 1672 1821 1941)
      (BinTree.of8 2027 2080 2098 2082 2034 1955 1849 1720)
      (BinTree.of8 1571 1408 1235 1056 879 707 545 400)
      (BinTree.of8 275 177 117 99 105 113 124 156)
      (BinTree.of8 219 310 424 551 686 821 947 1058)
    )
    (BinTree.of8T
      (BinTree.of8 1144 1196 1206 1165 1064 894 650 332)
      (BinTree.of8 179 655 1271 1998 2835 3783 4841 6009)
      (BinTree.of8 7283 8659 10131 11692 13334 15048 16821 18642)
      (BinTree.of8 20499 22376 24260 26135 27985 29796 31552 33236)
      (BinTree.of8 34835 36332 37716 38972 40089 41056 41865 42506)
      (BinTree.of8 42975 43266 43377 43307 43055 42625 42021 41248)
      (BinTree.of8 40314 39228 38000 36641 35165 33584 31915 30170)
      (BinTree.of8 28367 26521 24648 22763 20882 19021 17193 15413)
    )

private theorem check_T_sym :
    amgmUpperBoundTree 3 termsSym 6 rmSym * 1000000 ≤ 1132279 * S := by decide
private theorem check_P5R_0 :
    amgmUpperBoundTree 64 (P5R_terms 0) 7 rmP5R_0 * 1000000 ≤ P5R_U1e6 0 * S := by decide
private theorem check_P5R_1 :
    amgmUpperBoundTree 64 (P5R_terms 1) 7 rmP5R_1 * 1000000 ≤ P5R_U1e6 1 * S := by decide
private theorem check_P5R_2 :
    amgmUpperBoundTree 64 (P5R_terms 2) 7 rmP5R_2 * 1000000 ≤ P5R_U1e6 2 * S := by decide
private theorem check_P5R_3 :
    amgmUpperBoundTree 64 (P5R_terms 3) 7 rmP5R_3 * 1000000 ≤ P5R_U1e6 3 * S := by decide
private theorem check_P5R_5 :
    amgmUpperBoundTree 64 (P5R_terms 5) 7 rmP5R_5 * 1000000 ≤ P5R_U1e6 5 * S := by decide

private theorem check_P6_0 :
    amgmUpperBoundTree 64 (P6_terms 0) 7 rmP6_0 * 1000000 ≤ P6_U1e6 0 * S := by decide
private theorem check_P6_2 :
    amgmUpperBoundTree 64 (P6_terms 2) 7 rmP6_2 * 1000000 ≤ P6_U1e6 2 * S := by decide
private theorem check_P6_4 :
    amgmUpperBoundTree 64 (P6_terms 4) 7 rmP6_4 * 1000000 ≤ P6_U1e6 4 * S := by decide
private theorem check_P6_5 :
    amgmUpperBoundTree 64 (P6_terms 5) 7 rmP6_5 * 1000000 ≤ P6_U1e6 5 * S := by decide
private theorem check_P6_6 :
    amgmUpperBoundTree 64 (P6_terms 6) 7 rmP6_6 * 1000000 ≤ P6_U1e6 6 * S := by decide
private theorem check_P6_8 :
    amgmUpperBoundTree 64 (P6_terms 8) 7 rmP6_8 * 1000000 ≤ P6_U1e6 8 * S := by decide
private theorem check_P6_10 :
    amgmUpperBoundTree 64 (P6_terms 10) 7 rmP6_10 * 1000000 ≤ P6_U1e6 10 * S := by decide

/-- Certified $L^1$ bound for $T_{\mathrm{sym}}$:
$\frac{1}{2\pi}\int_0^{2\pi} \|T_{\mathrm{sym}}(t)\|\,dt \le 1132279/10^6$. -/
theorem L1_T_sym_le :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 3 termsSym t‖ ≤
      (1132279 : ℝ) / 1000000 :=
  amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_T_sym

/-- Certified $L^1$ bound for all 7 `P5R` polynomials. -/
theorem L1_P5R_le (i : Fin 7) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P5R_terms i) t‖ ≤
      (P5R_U1e6 i : ℝ) / 1000000 := by
  fin_cases i
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P5R_0
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P5R_1
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P5R_2
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P5R_3
  · dsimp only
    have hconj : P5R_terms 4 = conjTerms (P5R_terms 3) := by decide
    change (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P5R_terms 4) t‖ ≤
      (P5R_U1e6 3 : ℝ) / 1000000
    rw [hconj, L1_conj_polyTrigEval]
    exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P5R_3
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P5R_5
  · dsimp only
    have hconj : P5R_terms 6 = conjTerms (P5R_terms 5) := by decide
    change (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P5R_terms 6) t‖ ≤
      (P5R_U1e6 5 : ℝ) / 1000000
    rw [hconj, L1_conj_polyTrigEval]
    exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P5R_5

/-- Certified $L^1$ bound for all 7 reversed `P5L` polynomials (identical bounds by reversal). -/
theorem L1_P5L_le (i : Fin 7) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P5L_terms i) t‖ ≤
      (P5R_U1e6 i : ℝ) / 1000000 := by
  unfold P5L_terms
  rw [L1_revP5]
  exact L1_P5R_le i

/-- Certified $L^1$ bound for all 11 `P6` polynomials. -/
theorem L1_P6_le (i : Fin 11) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P6_terms i) t‖ ≤
      (P6_U1e6 i : ℝ) / 1000000 := by
  fin_cases i
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_0
  · dsimp only
    have hconj : P6_terms 1 = conjTerms (P6_terms 0) := by decide
    change (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P6_terms 1) t‖ ≤
      (P6_U1e6 0 : ℝ) / 1000000
    rw [hconj, L1_conj_polyTrigEval]
    exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_0
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_2
  · dsimp only
    have hconj : P6_terms 3 = conjTerms (P6_terms 2) := by decide
    change (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P6_terms 3) t‖ ≤
      (P6_U1e6 2 : ℝ) / 1000000
    rw [hconj, L1_conj_polyTrigEval]
    exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_2
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_4
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_5
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_6
  · dsimp only
    have hconj : P6_terms 7 = conjTerms (P6_terms 6) := by decide
    change (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P6_terms 7) t‖ ≤
      (P6_U1e6 6 : ℝ) / 1000000
    rw [hconj, L1_conj_polyTrigEval]
    exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_6
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_8
  · dsimp only
    have hconj : P6_terms 9 = conjTerms (P6_terms 8) := by decide
    change (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖polyTrigEval 64 (P6_terms 9) t‖ ≤
      (P6_U1e6 8 : ℝ) / 1000000
    rw [hconj, L1_conj_polyTrigEval]
    exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_8
  · exact amgm_polyTrigEval_le (by decide) (by decide) (by decide) (by decide) (by decide) check_P6_10

end Erdos513.AmGmL1
